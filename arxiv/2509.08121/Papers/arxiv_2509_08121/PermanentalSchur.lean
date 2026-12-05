module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2509_08121.RowUncrossing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permanental Schur's Formula and Permanental Inverse Minor Inequalities

This module formalizes the permanental analogue of Schur's determinant formula, the
super-multiplicativity of the permanent on non-negative matrices, the permanental inverse minor
inequality and its illustrative specializations, and the top-left one-border permanent inequality
from Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for Permanents via a
Permanental Schur Inequality"* (`arXiv:2509.08121v1`).

## Main declarations

* `Papers.«arxiv-2509.08121».permanent_fromBlocks_le`,
  `Papers.«arxiv-2509.08121».permanent_fromBlocks_le_of_ne_zero`,
  `Papers.«arxiv-2509.08121».permanent_fromBlocks_finOne_eq`,
  `Papers.«arxiv-2509.08121».permanent_fromBlocks_le_witness`: the Permanental Schur Formula
  `(Matrix.fromBlocks B Y Xᵀ W).permanent ≤ B.permanent * (W + Xᵀ * permInv B * Y).permanent`
  for non-negative block matrices with `0 < B.permanent` (equivalently `B.permanent ≠ 0`), along
  with exact equality in the $k = 1$ border case and a concrete $4 \times 4$ witness.
* `Papers.«arxiv-2509.08121».permanent_mul_ge_mul_permanent`: super-multiplicativity
  `C.permanent * D.permanent ≤ (C * D).permanent` for entrywise non-negative square matrices.
* `Papers.«arxiv-2509.08121».permanent_complSubmatrix_div_le_permInv_submatrix`,
  `Papers.«arxiv-2509.08121».permanent_complSubmatrix_div_le_permInv_submatrix_of_card_eq`:
  normalized complementary minor bound $\mathrm{per}(B(-S, -T)) / \mathrm{per}(B) \le
  \mathrm{per}(B^*(T, S))$ for equicardinal index sets $S, T \subseteq \mathrm{Fin}\, d$.
* `Papers.«arxiv-2509.08121».inv_permanent_le_permanent_permInv`,
  `Papers.«arxiv-2509.08121».one_le_permanent_permInv_mul_permanent`,
  `Papers.«arxiv-2509.08121».permanent_permInv_mul_le_permanent_mul`,
  `Papers.«arxiv-2509.08121».permanent_permInv_mul_le_permanent_mul_right`,
  `Papers.«arxiv-2509.08121».permanent_submatrix_succAbove_div_eq_permInv`,
  `Papers.«arxiv-2509.08121».permanent_complSingleton_div_eq_permInv`: special cases $S = T = [d]$
  and $S = \{i\}, T = \{j\}$ of the minor inequality together with product permanent comparisons.
* `Papers.«arxiv-2509.08121».permanent_twoByTwo_border_mul_inv`,
  `Papers.«arxiv-2509.08121».permanent_oneBorder_div_le`,
  `Papers.«arxiv-2509.08121».permanent_fin_succ_nonneg_div_le`,
  `Papers.«arxiv-2509.08121».permanent_fin_succ_nonneg_le`: the one-border permanent
  inequality for arbitrary nonzero scalar corner $b \neq 0$ (both $b > 0$ and $b < 0$) and its
  `Fin (k + 1)` elimination-step specializations.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex`:

* `\label{thm:permanent-inequality}` / `\label{eqn:perm-inv-prop}`:
  `permanent_fromBlocks_le`, `permanent_fromBlocks_le_of_ne_zero`,
  `permanent_fromBlocks_finOne_eq`.
* Super-multiplicativity and `\label{eqn:perm-perm-inv-prod}`:
  `permanent_mul_ge_mul_permanent`, `permanent_permInv_mul_le_permanent_mul`,
  `permanent_permInv_mul_le_permanent_mul_right`.
* `\label{thm:inverse-property-perm}` and Cases 1–2:
  `permanent_complSubmatrix_div_le_permInv_submatrix`,
  `permanent_complSubmatrix_div_le_permInv_submatrix_of_card_eq`,
  `inv_permanent_le_permanent_permInv`, `one_le_permanent_permInv_mul_permanent`,
  `permanent_submatrix_succAbove_div_eq_permInv`, `permanent_complSingleton_div_eq_permInv`.
* `\label{lem:perm-ineq-2}` / `\label{eqn:ineq-2}`:
  `permanent_twoByTwo_border_mul_inv`, `permanent_oneBorder_div_le`,
  `permanent_fin_succ_nonneg_div_le`, `permanent_fin_succ_nonneg_le`.
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Permanental Schur's Formula -/

section PermanentalSchur

private lemma permanent_submatrix_equiv {α β R : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (M : Matrix β β R) (e₁ e₂ : α ≃ β) :
    (M.submatrix e₁ e₂).permanent = M.permanent := by
  simp only [Matrix.permanent, Matrix.submatrix_apply]
  refine Finset.sum_bij' (fun σ _ ↦ (e₂.symm.trans σ).trans e₁)
    (fun τ _ ↦ (e₂.trans τ).trans e₁.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by ext i; simp) (fun τ _ ↦ by ext j; simp)
    fun σ _ ↦ Fintype.prod_equiv e₂ (fun i ↦ M (e₁ (σ i)) (e₂ i))
      (fun j ↦ M (e₁ (σ (e₂.symm j))) j) fun i ↦ by simp

private lemma permanent_fromBlocks_finZero_right {d : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (Y : Matrix (Fin d) (Fin 0) R)
    (X : Matrix (Fin 0) (Fin d) R) (W : Matrix (Fin 0) (Fin 0) R) :
    (Matrix.fromBlocks B Y X W).permanent = B.permanent := by
  let e : Fin d ≃ Fin d ⊕ Fin 0 := ⟨Sum.inl, Sum.elim id Fin.elim0, fun _ ↦ rfl,
    fun x ↦ match x with | Sum.inl _ => rfl | Sum.inr a => a.elim0⟩
  rw [← permanent_submatrix_equiv (Matrix.fromBlocks B Y X W) e e]
  congr 1

private lemma permanent_laplace_row {m : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i₀ : Fin (m + 1)) :
    M.permanent =
      ∑ j : Fin (m + 1), M i₀ j * (M.submatrix i₀.succAbove j.succAbove).permanent := by
  rw [← Matrix.mul_permAdj_diag M i₀, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.permAdj_fin_succ_apply]

private lemma bilinear_apply_eq_dotProduct {d k : ℕ} {R : Type*} [CommSemiring R]
    (X Y : Matrix (Fin d) (Fin k) R) (P : Matrix (Fin d) (Fin d) R) (i j : Fin k) :
    (Xᵀ * P * Y) i j = dotProduct (fun r ↦ X r i) (P *ᵥ fun s ↦ Y s j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Exact equality in the Permanental Schur Formula when the border has width `1` (`Fin 1`) and
`B.permanent ≠ 0`. -/
theorem permanent_fromBlocks_finOne_eq {d : ℕ} {R : Type*} [Field R]
    (B : Matrix (Fin d) (Fin d) R) (X Y : Matrix (Fin d) (Fin 1) R)
    (W : Matrix (Fin 1) (Fin 1) R) (hBne : B.permanent ≠ 0) :
    (Matrix.fromBlocks B Y Xᵀ W).permanent =
      B.permanent * (W + Xᵀ * permInv B * Y).permanent := by
  have hblk : Matrix.fromBlocks B Y Xᵀ W =
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r 0)
        (Matrix.replicateRow (Fin 1) fun r ↦ X r 0) (Matrix.of fun _ _ ↦ W 0 0) := by
    ext (r | i) (s | j) <;> simp [Fin.eq_zero]
  rw [hblk, permanent_rankOneBorder_eq B _ _ _ hBne,
    Matrix.permanent_unique (W + Xᵀ * permInv B * Y)]
  simp only [Fin.default_eq_zero, Matrix.add_apply, bilinear_apply_eq_dotProduct]

/-- **Permanental Schur's Formula**: for non-negative matrices `B ∈ ℝ^{d×d}`, `X, Y ∈ ℝ^{d×k}`,
and `W ∈ ℝ^{k×k}` with `0 < B.permanent`, the permanent of the block matrix `[B, Y; Xᵀ, W]` is at
most `B.permanent * (W + Xᵀ * permInv B * Y).permanent`. -/
theorem permanent_fromBlocks_le {d k : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (X Y : Matrix (Fin d) (Fin k) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hW : ∀ i j, 0 ≤ W i j)
    (hBpos : 0 < B.permanent) :
    (Matrix.fromBlocks B Y Xᵀ W).permanent ≤
      B.permanent * (W + Xᵀ * permInv B * Y).permanent := by
  induction k with
  | zero =>
    rw [permanent_fromBlocks_finZero_right,
      Matrix.permanent_isEmpty (A := W + Xᵀ * permInv B * Y), mul_one]
  | succ m ih =>
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := W + Xᵀ * permInv B * Y
    have hP : ∀ r s, 0 ≤ permInv B r s := permInv_nonneg B hB hBpos
    have hC_nonneg : ∀ i j, 0 ≤ C i j := fun i j ↦
      add_nonneg (hW i j) <| by
        rw [bilinear_apply_eq_dotProduct, dotProduct]
        exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hX r i) <| by
          rw [Matrix.mulVec_apply]
          exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hP r s) (hY s j)
    have hrow := rowUncrossing_permanent_le B X Y W hB hX hY hW 0
    have hstep : ∑ j : Fin (m + 1),
          (Matrix.fromBlocks B (Y.submatrix id j.succAbove)
            (X.submatrix id (0 : Fin (m + 1)).succAbove)ᵀ
            (W.submatrix (0 : Fin (m + 1)).succAbove j.succAbove)).permanent *
          (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
            (Matrix.replicateRow (Fin 1) fun r ↦ X r 0)
            (Matrix.of fun _ _ ↦ W 0 j)).permanent ≤
        B.permanent * C.permanent * B.permanent := by
      rw [permanent_laplace_row C 0, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let X' := X.submatrix id (0 : Fin (m + 1)).succAbove
      let Y' := Y.submatrix id j.succAbove
      let W' := W.submatrix (0 : Fin (m + 1)).succAbove j.succAbove
      have hIH := ih X' Y' W' (fun _ _ ↦ hX _ _) (fun _ _ ↦ hY _ _) (fun _ _ ↦ hW _ _)
      have hsubC : W' + X'ᵀ * permInv B * Y' =
          C.submatrix (0 : Fin (m + 1)).succAbove j.succAbove := by
        ext a b
        simp [C, W', X', Y', Matrix.mul_apply]
      rw [hsubC] at hIH
      have hborder : (Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) fun r ↦ Y r j)
          (Matrix.replicateRow (Fin 1) fun r ↦ X r 0)
          (Matrix.of fun _ _ ↦ W 0 j)).permanent = B.permanent * C 0 j := by
        rw [permanent_rankOneBorder_eq B _ _ _ hBpos.ne']
        congr 1
        simp [C, bilinear_apply_eq_dotProduct]
      rw [hborder]
      have hmul := mul_le_mul_of_nonneg_right hIH (mul_nonneg hBpos.le (hC_nonneg 0 j))
      linarith
    exact le_of_mul_le_mul_right (hrow.trans hstep) hBpos

/-- **Permanental Schur's Formula** stated under `B.permanent ≠ 0`: for entrywise non-negative
real matrices, `B.permanent ≠ 0` is equivalent to `0 < B.permanent`. -/
theorem permanent_fromBlocks_le_of_ne_zero {d k : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (X Y : Matrix (Fin d) (Fin k) ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (hW : ∀ i j, 0 ≤ W i j)
    (hBne : B.permanent ≠ 0) :
    (Matrix.fromBlocks B Y Xᵀ W).permanent ≤
      B.permanent * (W + Xᵀ * permInv B * Y).permanent :=
  permanent_fromBlocks_le B X Y W hB hX hY hW
    (lt_of_le_of_ne (permanent_nonneg hB) hBne.symm)

/-- Concrete non-vacuity witness for `permanent_fromBlocks_le` on `2 × 2` all-ones blocks `J₂`:
all blocks are strictly positive, `J₂.permanent = 2`, `(fromBlocks J₂ J₂ J₂ᵀ J₂).permanent = 24`,
and `J₂.permanent * (J₂ + J₂ᵀ * permInv J₂ * J₂).permanent = 36`. -/
theorem permanent_fromBlocks_le_witness :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    (∀ i j, 0 < J₂ i j) ∧
      J₂.permanent = 2 ∧
      (Matrix.fromBlocks J₂ J₂ J₂ᵀ J₂).permanent = 24 ∧
      J₂.permanent * (J₂ + J₂ᵀ * permInv J₂ * J₂).permanent = 36 ∧
      (Matrix.fromBlocks J₂ J₂ J₂ᵀ J₂).permanent ≤
        J₂.permanent * (J₂ + J₂ᵀ * permInv J₂ * J₂).permanent := by
  intro J₂
  have hJ₂_pos : ∀ i j, 0 < J₂ i j := fun _ _ ↦ zero_lt_one
  have hJ₂_perm : J₂.permanent = 2 := by
    simp only [Matrix.permanent, J₂, Matrix.of_apply, Finset.prod_const_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [Nat.factorial]
  have hblk_one : ∀ x y : Fin 2 ⊕ Fin 2, Matrix.fromBlocks J₂ J₂ J₂ᵀ J₂ x y = 1 := by
    rintro (i | i) (j | j) <;> simp [J₂]
  have hblk_perm : (Matrix.fromBlocks J₂ J₂ J₂ᵀ J₂).permanent = 24 := by
    simp only [Matrix.permanent, hblk_one, Finset.prod_const_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    norm_num [Nat.factorial]
  have hinv : ∀ i j : Fin 2, permInv J₂ i j = 1 / 2 := by
    intro i j
    rw [permInv_fin_succ_apply, Matrix.permanent_unique, hJ₂_perm]
    simp [J₂]
  have hschur_eq : ∀ i j : Fin 2, (J₂ + J₂ᵀ * permInv J₂ * J₂) i j = 3 := by
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hinv]
    norm_num [J₂]
  have hschur_perm : (J₂ + J₂ᵀ * permInv J₂ * J₂).permanent = 18 := by
    simp only [Matrix.permanent, hschur_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
    norm_num [Nat.factorial]
  exact ⟨hJ₂_pos, hJ₂_perm, hblk_perm, by rw [hJ₂_perm, hschur_perm]; norm_num,
    permanent_fromBlocks_le J₂ J₂ J₂ J₂ (fun i j ↦ (hJ₂_pos i j).le)
      (fun i j ↦ (hJ₂_pos i j).le) (fun i j ↦ (hJ₂_pos i j).le) (fun i j ↦ (hJ₂_pos i j).le)
      (by rw [hJ₂_perm]; norm_num)⟩

end PermanentalSchur

/-! ### 2. Super-Multiplicativity and the Permanental Inverse Minor Inequality -/

section InverseMinorInequality

/-- Super-multiplicativity of the permanent on entrywise non-negative square matrices:
`C.permanent * D.permanent ≤ (C * D).permanent`. -/
theorem permanent_mul_ge_mul_permanent {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (C D : Matrix n n R) (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ i j, 0 ≤ D i j) :
    C.permanent * D.permanent ≤ (C * D).permanent := by
  classical
  have hexp : (C * D).permanent =
      ∑ f : n → n, ∑ σ : Equiv.Perm n, ∏ i : n, C (σ i) (f i) * D (f i) i := by
    rw [Matrix.permanent]
    simp_rw [Matrix.mul_apply, Fintype.prod_sum]
    exact Finset.sum_comm
  rw [hexp]
  let emb : Equiv.Perm n ↪ (n → n) := ⟨fun τ i ↦ τ i, fun τ₁ τ₂ h ↦ Equiv.Perm.ext (congrFun h)⟩
  have hsub : ∑ f ∈ Finset.univ.map emb,
        ∑ σ : Equiv.Perm n, ∏ i : n, C (σ i) (f i) * D (f i) i ≤
      ∑ f : n → n, ∑ σ : Equiv.Perm n, ∏ i : n, C (σ i) (f i) * D (f i) i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦
      Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ mul_nonneg (hC _ _) (hD _ _)
  refine le_trans ?_ hsub
  rw [Finset.sum_map]
  have hterm (τ : Equiv.Perm n) :
      (∑ σ : Equiv.Perm n, ∏ i : n, C (σ i) (emb τ i) * D (emb τ i) i) =
        C.permanent * ∏ i : n, D (τ i) i := by
    have hprod (σ : Equiv.Perm n) :
        (∏ i : n, C (σ i) (emb τ i) * D (emb τ i) i) =
          (∏ j : n, C ((σ * τ⁻¹) j) j) * ∏ i : n, D (τ i) i := by
      rw [Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv τ (fun i ↦ C (σ i) (τ i)) (fun j ↦ C ((σ * τ⁻¹) j) j)
        fun i ↦ by simp
    simp_rw [hprod, ← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ⁻¹)
      (fun σ ↦ ∏ j : n, C ((σ * τ⁻¹) j) j) (fun ρ ↦ ∏ j : n, C (ρ j) j) fun _ ↦ rfl
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

private def restrictPermLeftGen {α β : Type*}
    (σ : Equiv.Perm (α ⊕ β)) (hσ : ∀ b : β, σ (Sum.inr b) = Sum.inr b) : Equiv.Perm α where
  toFun a := Sum.elim id (fun _ ↦ a) (σ (Sum.inl a))
  invFun a := Sum.elim id (fun _ ↦ a) (σ.symm (Sum.inl a))
  left_inv a := by
    dsimp only; rcases h : σ (Sum.inl a) with a' | b
    · simp [σ.symm_apply_eq.mpr h.symm]
    · exact absurd (σ.injective (h.trans (hσ b).symm)) (by simp)
  right_inv a := by
    dsimp only; rcases h : σ.symm (Sum.inl a) with a' | b
    · simp [(σ.symm_apply_eq.mp h).symm]
    · exact absurd (σ.symm.injective (h.trans (σ.symm_apply_eq.mpr (hσ b).symm).symm)) (by simp)

private lemma restrictPermLeftGen_inl {α β : Type*}
    (σ : Equiv.Perm (α ⊕ β)) (hσ : ∀ b : β, σ (Sum.inr b) = Sum.inr b) (a : α) :
    Sum.inl (restrictPermLeftGen σ hσ a) = σ (Sum.inl a) := by
  dsimp [restrictPermLeftGen]; rcases h : σ (Sum.inl a) with a' | b
  · rfl
  · exact absurd (σ.injective (h.trans (hσ b).symm)) (by simp)

private lemma sumCongr_restrictPermLeftGen {α β : Type*}
    (σ : Equiv.Perm (α ⊕ β)) (hσ : ∀ b : β, σ (Sum.inr b) = Sum.inr b) :
    Equiv.sumCongr (restrictPermLeftGen σ hσ) (Equiv.refl β) = σ := by
  ext (a | b) <;> simp [restrictPermLeftGen_inl, hσ]

private lemma permanent_fromBlocks_zero_one {α β R : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (A : Matrix α α R) (C : Matrix α β R) :
    (Matrix.fromBlocks A C (0 : Matrix β α R) (1 : Matrix β β R)).permanent = A.permanent := by
  let M := Matrix.fromBlocks A C (0 : Matrix β α R) (1 : Matrix β β R)
  rw [Matrix.permanent, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (α ⊕ β) ↦ ∀ b : β, σ (Sum.inr b) = Sum.inr b)]
  have hvan : ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (α ⊕ β) ↦ ¬ ∀ b : β, σ (Sum.inr b) = Sum.inr b),
      ∏ z : α ⊕ β, M (σ z) z = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      obtain ⟨b, hb⟩ := not_forall.mp (Finset.mem_filter.mp hσ).2
      let z := σ.symm (Sum.inr b)
      have hz_ne : z ≠ Sum.inr b := fun h ↦ hb (by simpa [z] using congrArg σ h.symm)
      refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
      rw [σ.apply_symm_apply (Sum.inr b)]
      rcases z with a | b'
      · rfl
      · simp [M, Matrix.one_apply_ne (fun h : b = b' ↦ hz_ne (congrArg Sum.inr h.symm))]
  rw [hvan, add_zero]
  have hbij : ∑ τ : Equiv.Perm α,
        ∏ z : α ⊕ β, M ((Equiv.sumCongr τ (Equiv.refl β)) z) z =
      ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (α ⊕ β) ↦ ∀ b : β, σ (Sum.inr b) = Sum.inr b),
        ∏ z : α ⊕ β, M (σ z) z :=
    Finset.sum_bij' (fun τ _ ↦ Equiv.sumCongr τ (Equiv.refl β))
      (fun σ hσ ↦ restrictPermLeftGen σ (Finset.mem_filter.mp hσ).2)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun τ _ ↦ by ext a; rfl)
      (fun σ hσ ↦ sumCongr_restrictPermLeftGen σ (Finset.mem_filter.mp hσ).2) (fun _ _ ↦ rfl)
  rw [← hbij, Matrix.permanent]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [Fintype.prod_sum_type]; simp [M]

private lemma permanent_fromBlocks_one_right {α β R : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (A : Matrix α α R) (C : Matrix β α R) :
    (Matrix.fromBlocks A (0 : Matrix α β R) C (1 : Matrix β β R)).permanent = A.permanent := by
  rw [← Matrix.permanent_transpose,
    show (Matrix.fromBlocks A (0 : Matrix α β R) C (1 : Matrix β β R))ᵀ =
      Matrix.fromBlocks Aᵀ Cᵀ (0 : Matrix β α R) (1 : Matrix β β R) by
      ext (a₁ | b₁) (a₂ | b₂) <;> simp [Matrix.one_apply, eq_comm],
    permanent_fromBlocks_zero_one, Matrix.permanent_transpose]

private noncomputable def complOrderSumEquiv {d k : ℕ} (S : Finset (Fin d))
    (hS : S.card = k) (hSc : Sᶜ.card = d - k) : Fin (d - k) ⊕ Fin k ≃ Fin d := by
  let f : Fin (d - k) ⊕ Fin k → Fin d := Sum.elim (Sᶜ.orderEmbOfFin hSc) (S.orderEmbOfFin hS)
  have hkd : k ≤ d := by have hle := S.card_le_univ; rwa [Fintype.card_fin, hS] at hle
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro (a₁ | j₁) (a₂ | j₂) h <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl ((Sᶜ.orderEmbOfFin hSc).injective h)
    · exact absurd (h ▸ Finset.orderEmbOfFin_mem S hS j₂)
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc a₁))
    · exact absurd (h.symm ▸ Finset.orderEmbOfFin_mem S hS j₁)
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc a₂))
    · exact congrArg Sum.inr ((S.orderEmbOfFin hS).injective h)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega

private lemma permanent_fromBlocks_basis_eq {d k : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin d) (Fin d) R) (S T : Finset (Fin d))
    (hS : S.card = k) (hT : T.card = k) (hSc : Sᶜ.card = d - k) (hTc : Tᶜ.card = d - k) :
    (Matrix.fromBlocks B
      (Matrix.of fun r j ↦ if r = S.orderEmbOfFin hS j then (1 : R) else 0)
      (Matrix.of fun r i ↦ if r = T.orderEmbOfFin hT i then (1 : R) else 0)ᵀ
      (0 : Matrix (Fin k) (Fin k) R)).permanent =
      (B.submatrix (Sᶜ.orderEmbOfFin hSc) (Tᶜ.orderEmbOfFin hTc)).permanent := by
  let Y : Matrix (Fin d) (Fin k) R :=
    Matrix.of fun r j ↦ if r = S.orderEmbOfFin hS j then 1 else 0
  let X : Matrix (Fin d) (Fin k) R :=
    Matrix.of fun r i ↦ if r = T.orderEmbOfFin hT i then 1 else 0
  let M := Matrix.fromBlocks B Y Xᵀ (0 : Matrix (Fin k) (Fin k) R)
  let eRow := Equiv.sumCongr (complOrderSumEquiv S hS hSc) (Equiv.refl (Fin k))
  let eSwap : (Fin (d - k) ⊕ Fin k) ⊕ Fin k ≃ (Fin (d - k) ⊕ Fin k) ⊕ Fin k :=
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))).trans
      (Equiv.sumAssoc _ _ _).symm
  let eCol := eSwap.trans (Equiv.sumCongr (complOrderSumEquiv T hT hTc) (Equiv.refl (Fin k)))
  rw [← permanent_submatrix_equiv M eRow eCol]
  let Bsub := B.submatrix (Sᶜ.orderEmbOfFin hSc) (Tᶜ.orderEmbOfFin hTc)
  let C₂₁ : Matrix (Fin k) (Fin (d - k)) R :=
    Matrix.of fun j b ↦ B (S.orderEmbOfFin hS j) (Tᶜ.orderEmbOfFin hTc b)
  let C₁₂ : Matrix (Fin (d - k) ⊕ Fin k) (Fin k) R :=
    Matrix.of fun w i ↦ B (complOrderSumEquiv S hS hSc w) (T.orderEmbOfFin hT i)
  have hS_disj (a : Fin (d - k)) (j : Fin k) :
      Sᶜ.orderEmbOfFin hSc a ≠ S.orderEmbOfFin hS j := fun h ↦
    (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc a))
      (h ▸ Finset.orderEmbOfFin_mem S hS j)
  have hT_disj (b : Fin (d - k)) (i : Fin k) :
      Tᶜ.orderEmbOfFin hTc b ≠ T.orderEmbOfFin hT i := fun h ↦
    (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Tᶜ hTc b))
      (h ▸ Finset.orderEmbOfFin_mem T hT i)
  have hmat : M.submatrix eRow eCol =
      Matrix.fromBlocks
        (Matrix.fromBlocks Bsub (0 : Matrix (Fin (d - k)) (Fin k) R) C₂₁
          (1 : Matrix (Fin k) (Fin k) R))
        C₁₂ (0 : Matrix (Fin k) (Fin (d - k) ⊕ Fin k) R)
        (1 : Matrix (Fin k) (Fin k) R) := by
    ext ((a | j') | i) ((b | j) | i')
    · rfl
    · simp [M, Y, eRow, eCol, eSwap, complOrderSumEquiv, hS_disj a j]
    · rfl
    · rfl
    · simp [M, Y, eRow, eCol, eSwap, complOrderSumEquiv, Matrix.one_apply]
    · rfl
    · simp [M, X, eRow, eCol, eSwap, complOrderSumEquiv, hT_disj b i]
    · rfl
    · simp [M, X, eRow, eCol, eSwap, complOrderSumEquiv, Matrix.one_apply, eq_comm, Function.swap]
  rw [hmat, permanent_fromBlocks_zero_one, permanent_fromBlocks_one_right]

/-- **Permanental Inverse Minor Inequality**: for a non-negative matrix `B ∈ ℝ^{d×d}` with
`B.permanent ≠ 0` and index sets `S, T ⊆ Fin d` of equal cardinality `k`, the permanent of the
complementary submatrix `B(-S, -T)` divided by `B.permanent` is at most the permanent of the
submatrix `B*(T, S)` of `permInv B`. -/
theorem permanent_complSubmatrix_div_le_permInv_submatrix {d k : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBne : B.permanent ≠ 0)
    (S T : Finset (Fin d)) (hS : S.card = k) (hT : T.card = k) :
    (B.submatrix
      (Sᶜ.orderEmbOfFin (k := d - k) (by rw [Finset.card_compl, Fintype.card_fin, hS]))
      (Tᶜ.orderEmbOfFin (k := d - k)
        (by rw [Finset.card_compl, Fintype.card_fin, hT]))).permanent /
      B.permanent ≤
      ((permInv B).submatrix (T.orderEmbOfFin hT) (S.orderEmbOfFin hS)).permanent := by
  have hBpos : 0 < B.permanent := lt_of_le_of_ne (permanent_nonneg hB) hBne.symm
  let Y : Matrix (Fin d) (Fin k) ℝ :=
    Matrix.of fun r j ↦ if r = S.orderEmbOfFin hS j then 1 else 0
  let X : Matrix (Fin d) (Fin k) ℝ :=
    Matrix.of fun r i ↦ if r = T.orderEmbOfFin hT i then 1 else 0
  have hX : ∀ r i, 0 ≤ X r i := fun r i ↦ by dsimp [X]; split_ifs <;> norm_num
  have hY : ∀ r j, 0 ≤ Y r j := fun r j ↦ by dsimp [Y]; split_ifs <;> norm_num
  have hschur := permanent_fromBlocks_le B X Y (0 : Matrix (Fin k) (Fin k) ℝ)
    hB hX hY (fun _ _ ↦ le_rfl) hBpos
  rw [permanent_fromBlocks_basis_eq B S T hS hT
    (by rw [Finset.card_compl, Fintype.card_fin, hS])
    (by rw [Finset.card_compl, Fintype.card_fin, hT])] at hschur
  have hprod : (0 : Matrix (Fin k) (Fin k) ℝ) + Xᵀ * permInv B * Y =
      (permInv B).submatrix (T.orderEmbOfFin hT) (S.orderEmbOfFin hS) := by
    ext i j
    simp [X, Y, Matrix.mul_apply]
  rw [hprod] at hschur
  exact (div_le_iff₀ hBpos).mpr (by linarith)

/-- Equicardinal formulation of `permanent_complSubmatrix_div_le_permInv_submatrix` taking
`hST : S.card = T.card` directly without an auxiliary `k : ℕ` parameter. -/
theorem permanent_complSubmatrix_div_le_permInv_submatrix_of_card_eq {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBne : B.permanent ≠ 0)
    (S T : Finset (Fin d)) (hST : S.card = T.card) :
    (B.submatrix
      (Sᶜ.orderEmbOfFin (k := d - S.card) (by rw [Finset.card_compl, Fintype.card_fin]))
      (Tᶜ.orderEmbOfFin (k := d - S.card)
        (by rw [Finset.card_compl, Fintype.card_fin, hST]))).permanent /
      B.permanent ≤
      ((permInv B).submatrix (T.orderEmbOfFin hST.symm) (S.orderEmbOfFin rfl)).permanent :=
  permanent_complSubmatrix_div_le_permInv_submatrix B hB hBne S T rfl hST.symm

/-- Full-set specialization $S = T = \mathrm{Fin}\, d$ of the permanental inverse minor
inequality: `(B.permanent)⁻¹ ≤ (permInv B).permanent`. -/
theorem inv_permanent_le_permanent_permInv {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBne : B.permanent ≠ 0) :
    (B.permanent)⁻¹ ≤ (permInv B).permanent := by
  have h := permanent_complSubmatrix_div_le_permInv_submatrix B hB hBne
    Finset.univ Finset.univ (Fintype.card_fin d) (Fintype.card_fin d)
  have hemp : (B.submatrix
      ((Finset.univ : Finset (Fin d))ᶜ.orderEmbOfFin (k := d - d) (by simp))
      ((Finset.univ : Finset (Fin d))ᶜ.orderEmbOfFin (k := d - d) (by simp))).permanent = 1 :=
    Matrix.permanent_eq_one_of_card_eq_zero (by simp)
  have hid : ((Finset.univ : Finset (Fin d)).orderEmbOfFin (Fintype.card_fin d) :
      Fin d → Fin d) = id :=
    (Finset.orderEmbOfFin_unique (Fintype.card_fin d)
      (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
  rw [hemp, one_div] at h
  simpa [hid] using h

/-- Lower bound `1 ≤ (permInv B).permanent * B.permanent` for any entrywise non-negative real
matrix `B` with `B.permanent ≠ 0`. -/
theorem one_le_permanent_permInv_mul_permanent {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBne : B.permanent ≠ 0) :
    1 ≤ (permInv B).permanent * B.permanent := by
  have hBpos : 0 < B.permanent := lt_of_le_of_ne (permanent_nonneg hB) hBne.symm
  have h := mul_le_mul_of_nonneg_right (inv_permanent_le_permanent_permInv B hB hBne) hBpos.le
  rwa [inv_mul_cancel₀ hBne] at h

/-- Product permanent comparison `(permInv B).permanent * B.permanent ≤ (permInv B * B).permanent`
for a non-negative real matrix `B` with `B.permanent ≠ 0`. -/
theorem permanent_permInv_mul_le_permanent_mul {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBne : B.permanent ≠ 0) :
    (permInv B).permanent * B.permanent ≤ (permInv B * B).permanent :=
  permanent_mul_ge_mul_permanent (permInv B) B
    (permInv_nonneg B hB (lt_of_le_of_ne (permanent_nonneg hB) hBne.symm)) hB

/-- Product permanent comparison `(permInv B).permanent * B.permanent ≤ (B * permInv B).permanent`
for a non-negative real matrix `B` with `B.permanent ≠ 0`. -/
theorem permanent_permInv_mul_le_permanent_mul_right {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBne : B.permanent ≠ 0) :
    (permInv B).permanent * B.permanent ≤ (B * permInv B).permanent := by
  rw [mul_comm]
  exact permanent_mul_ge_mul_permanent B (permInv B) hB
    (permInv_nonneg B hB (lt_of_le_of_ne (permanent_nonneg hB) hBne.symm))

/-- Singleton specialization $S = \{i\}, T = \{j\}$ (`succAbove` form): removing row `i` and
column `j` from `B` and dividing its permanent by `B.permanent` equals `permInv B j i`. -/
theorem permanent_submatrix_succAbove_div_eq_permInv {d : ℕ} {R : Type*} [Field R]
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (i j : Fin (d + 1)) :
    (B.submatrix i.succAbove j.succAbove).permanent / B.permanent = permInv B j i :=
  (permInv_fin_succ_apply B j i).symm

/-- Singleton specialization $S = \{i\}, T = \{j\}$ (`orderEmbOfFin` form): the minor inequality
holds with exact equality when `S` and `T` are singletons. -/
theorem permanent_complSingleton_div_eq_permInv {d : ℕ} {R : Type*} [Field R]
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (i j : Fin (d + 1)) :
    (B.submatrix
      (({i}ᶜ : Finset (Fin (d + 1))).orderEmbOfFin (k := d) (by simp [Finset.card_compl]))
      (({j}ᶜ : Finset (Fin (d + 1))).orderEmbOfFin (k := d)
        (by simp [Finset.card_compl]))).permanent /
      B.permanent =
      ((permInv B).submatrix
        (({j} : Finset (Fin (d + 1))).orderEmbOfFin (Finset.card_singleton j))
        (({i} : Finset (Fin (d + 1))).orderEmbOfFin (Finset.card_singleton i))).permanent := by
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb i,
    Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb j,
    Matrix.permanent_unique ((permInv B).submatrix _ _)]
  simp only [Fin.coe_succAboveOrderEmb, Fin.default_eq_zero, Matrix.submatrix_apply,
    Finset.orderEmbOfFin_singleton]
  exact permanent_submatrix_succAbove_div_eq_permInv B i j

end InverseMinorInequality

/-! ### 3. Top-Left One-Border Permanent Inequality -/

section OneBorderInequality

/-- Two-by-two bordered permanent identity: for `b ≠ 0`, the permanent of `[b, y₀; x₀, w₀]`
multiplied by `b⁻¹` equals `w₀ + x₀ * y₀ / b`. -/
theorem permanent_twoByTwo_border_mul_inv (b x₀ y₀ w₀ : ℝ) (hb : b ≠ 0) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ b)
      (Matrix.of fun _ _ : Fin 1 ↦ y₀)
      (Matrix.of fun _ _ : Fin 1 ↦ x₀)
      (Matrix.of fun _ _ : Fin 1 ↦ w₀)).permanent * b⁻¹ = w₀ + x₀ * y₀ / b := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 1 ⊕ Fin 1 := Equiv.sumComm (Fin 1) (Fin 1)
  have hswap : Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ b)
      (Matrix.of fun _ _ : Fin 1 ↦ y₀)
      (Matrix.of fun _ _ : Fin 1 ↦ x₀)
      (Matrix.of fun _ _ : Fin 1 ↦ w₀) =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ w₀)
        (Matrix.replicateCol (Fin 1) fun _ ↦ x₀)
        (Matrix.replicateRow (Fin 1) fun _ ↦ y₀)
        (Matrix.of fun _ _ : Fin 1 ↦ b)).submatrix e e := by
    ext (i | i) (j | j) <;> rfl
  rw [hswap, permanent_submatrix_equiv, permanent_rankOneBorder_eq_cleared]
  simp only [Matrix.permanent_unique, Fin.default_eq_zero, Matrix.of_apply, dotProduct,
    Fin.sum_univ_one, Matrix.mulVec, Matrix.permAdj_fin_succ_apply,
    Matrix.permanent_isEmpty (A := Matrix.submatrix _ _ _)]
  field_simp [hb]

private lemma prod_add_le_prod_add_sum_erase {α : Type*} [DecidableEq α]
    (s : Finset α) (a d : α → ℝ)
    (ha : ∀ r ∈ s, 0 ≤ a r) (hd : ∀ r ∈ s, 0 ≤ d r) :
    ∏ r ∈ s, (a r + d r) ≤
      (∏ r ∈ s, a r) + ∑ i ∈ s, d i * ∏ r ∈ s.erase i, (a r + d r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have ha_s : ∀ r ∈ s, 0 ≤ a r := fun r hr ↦ ha r (Finset.mem_insert_of_mem hr)
    have hd_s : ∀ r ∈ s, 0 ≤ d r := fun r hr ↦ hd r (Finset.mem_insert_of_mem hr)
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hdx : 0 ≤ d x := hd x (Finset.mem_insert_self x s)
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx,
      Finset.erase_insert hx, add_mul]
    have hmul := mul_le_mul_of_nonneg_left (ih ha_s hd_s) hax
    rw [mul_add, Finset.mul_sum] at hmul
    have hsum : ∑ i ∈ s, a x * (d i * ∏ r ∈ s.erase i, (a r + d r)) ≤
        ∑ i ∈ s, d i * ∏ r ∈ (insert x s).erase i, (a r + d r) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hne : i ≠ x := fun h ↦ hx (h ▸ hi)
      have herase : (insert x s).erase i = insert x (s.erase i) := by
        ext y
        by_cases hyx : y = x
        · subst hyx; simp [hne.symm]
        · simp [hyx]
      rw [herase, Finset.prod_insert (fun h ↦ hx (Finset.mem_of_mem_erase h))]
      have hp_nonneg : 0 ≤ d i * ∏ r ∈ s.erase i, (a r + d r) :=
        mul_nonneg (hd_s i hi) (Finset.prod_nonneg fun r hr ↦
          add_nonneg (ha_s r (Finset.mem_of_mem_erase hr))
            (hd_s r (Finset.mem_of_mem_erase hr)))
      nlinarith
    linarith

/-- **One-Border Permanent Inequality**: for any non-negative matrix `W ∈ ℝ^{k×k}`, non-negative
vectors `x, y ∈ ℝ^k`, and nonzero scalar `b ≠ 0` such that `C_{i,j} = W_{i,j} + x_i y_j / b ≥ 0`
for all `i, j`, the permanent of `[b, yᵀ; x, W]` multiplied by `b⁻¹` is at most `C.permanent`. -/
theorem permanent_oneBorder_div_le {k : ℕ}
    (W : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) (b : ℝ)
    (hb : b ≠ 0) (hW : ∀ i j, 0 ≤ W i j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hC : ∀ i j, 0 ≤ W i j + x i * y j / b) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ b)
      (Matrix.replicateRow (Fin 1) y)
      (Matrix.replicateCol (Fin 1) x) W).permanent * b⁻¹ ≤
      (Matrix.of fun i j ↦ W i j + x i * y j / b).permanent := by
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ W i j + x i * y j / b
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · let e : Fin 1 ⊕ Fin k ≃ Fin k ⊕ Fin 1 := Equiv.sumComm (Fin 1) (Fin k)
    have hswap : Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ b)
        (Matrix.replicateRow (Fin 1) y) (Matrix.replicateCol (Fin 1) x) W =
        (Matrix.fromBlocks W (Matrix.replicateCol (Fin 1) x)
          (Matrix.replicateRow (Fin 1) y) (Matrix.of fun _ _ : Fin 1 ↦ b)).submatrix e e := by
      ext (z | i) (w | j) <;> rfl
    rw [hswap, permanent_submatrix_equiv, permanent_rankOneBorder_eq_cleared]
    let u : Fin k → ℝ := x
    let v : Fin k → ℝ := fun j ↦ (-b)⁻¹ * y j
    have hnb_pos : 0 < -b := neg_pos.mpr hb_neg
    have hv : ∀ j, 0 ≤ v j := fun j ↦ mul_nonneg (inv_nonneg.mpr hnb_pos.le) (hy j)
    have hW_eq (i j : Fin k) : W i j = C i j + u i * v j := by
      dsimp only [C, u, v, Matrix.of_apply]; field_simp [hb, hnb_pos.ne']; ring
    have hexp_lhs : (b * W.permanent + dotProduct y (W.permAdj *ᵥ x)) * b⁻¹ =
        W.permanent - ∑ i : Fin k, ∑ j : Fin k, u i * v j * W.permAdj j i := by
      have hdot : dotProduct y (W.permAdj *ᵥ x) * b⁻¹ =
          - ∑ i : Fin k, ∑ j : Fin k, u i * v j * W.permAdj j i := by
        simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, u, v]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hb, hnb_pos.ne']
      rw [add_mul, mul_comm b W.permanent, mul_assoc, mul_inv_cancel₀ hb, mul_one, hdot]; ring
    rw [hexp_lhs]
    have hfib_sum : (∑ i : Fin k, ∑ j : Fin k, u i * v j * W.permAdj j i) =
        ∑ σ : Equiv.Perm (Fin k), ∑ i : Fin k,
          (u i * v (σ i)) * ∏ r ∈ Finset.univ.erase i, W r (σ r) := by
      have hrow (i : Fin k) : (∑ j : Fin k, u i * v j * W.permAdj j i) =
          ∑ σ : Equiv.Perm (Fin k),
            (u i * v (σ i)) * ∏ r ∈ Finset.univ.erase i, W r (σ r) := by
        rw [← Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin k) ↦ σ i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.permAdj_apply_eq_sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      simp_rw [hrow]; exact Finset.sum_comm
    have hbound : W.permanent ≤
        C.permanent + ∑ i : Fin k, ∑ j : Fin k, u i * v j * W.permAdj j i := by
      rw [← Matrix.permanent_transpose W, ← Matrix.permanent_transpose C, hfib_sum]
      change ∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, W r (σ r) ≤
        (∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, C r (σ r)) + _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simpa only [← hW_eq] using prod_add_le_prod_add_sum_erase Finset.univ
        (fun r ↦ C r (σ r)) (fun r ↦ u r * v (σ r))
        (fun r _ ↦ hC r (σ r)) (fun r _ ↦ mul_nonneg (hx r) (hv (σ r)))
    linarith
  · let B₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ b
    let X₀ : Matrix (Fin 1) (Fin k) ℝ := Matrix.replicateRow (Fin 1) x
    let Y₀ : Matrix (Fin 1) (Fin k) ℝ := Matrix.replicateRow (Fin 1) y
    have hB₀_perm : B₀.permanent = b := by simp [B₀, Matrix.permanent_unique]
    have hB₀_inv : permInv B₀ 0 0 = b⁻¹ := by
      rw [permInv_apply, hB₀_perm, Matrix.permAdj_fin_succ_apply,
        Matrix.permanent_isEmpty (A := Matrix.submatrix _ _ _), mul_one]
    have hschur := permanent_fromBlocks_le B₀ X₀ Y₀ W
      (fun _ _ ↦ hb_pos.le) (fun _ i ↦ hx i) (fun _ j ↦ hy j) hW (by rwa [hB₀_perm])
    have hC_eq : W + X₀ᵀ * permInv B₀ * Y₀ = C := by
      ext i j
      simp only [C, X₀, Y₀, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.replicateRow_apply, Fin.sum_univ_one, hB₀_inv, Matrix.of_apply, div_eq_mul_inv]
      ring
    rw [hB₀_perm, hC_eq] at hschur
    have hmul := mul_le_mul_of_nonneg_right hschur (inv_nonneg.mpr hb_pos.le)
    rwa [mul_comm b C.permanent, mul_assoc, mul_inv_cancel₀ hb, mul_one] at hmul

private def finOneSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))

@[simp] private lemma finOneSumEquiv_inl (k : ℕ) (z : Fin 1) :
    finOneSumEquiv k (Sum.inl z) = 0 := by ext; simp [finOneSumEquiv, Fin.eq_zero z]

@[simp] private lemma finOneSumEquiv_inr (k : ℕ) (i : Fin k) :
    finOneSumEquiv k (Sum.inr i) = i.succ := by ext; simp [finOneSumEquiv]

/-- `Fin (k + 1)` formulation of `permanent_oneBorder_div_le`: for a matrix `M` on `Fin (k + 1)`
with nonzero top-left pivot `M 0 0 ≠ 0`, non-negative border and interior entries, and
non-negative Schur-type update `M i.succ j.succ + M i.succ 0 * M 0 j.succ / M 0 0 ≥ 0`,
`M.permanent * (M 0 0)⁻¹` is bounded above by the permanent of the updated `k × k` matrix. -/
theorem permanent_fin_succ_nonneg_div_le {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (h00 : M 0 0 ≠ 0)
    (hW : ∀ i j : Fin k, 0 ≤ M i.succ j.succ)
    (hx : ∀ i : Fin k, 0 ≤ M i.succ 0)
    (hy : ∀ j : Fin k, 0 ≤ M 0 j.succ)
    (hC : ∀ i j : Fin k, 0 ≤ M i.succ j.succ + M i.succ 0 * M 0 j.succ / M 0 0) :
    M.permanent * (M 0 0)⁻¹ ≤
      (Matrix.of fun i j : Fin k ↦
        M i.succ j.succ + M i.succ 0 * M 0 j.succ / M 0 0).permanent := by
  have hblk : M.submatrix (finOneSumEquiv k) (finOneSumEquiv k) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ M 0 0)
        (Matrix.replicateRow (Fin 1) fun j : Fin k ↦ M 0 j.succ)
        (Matrix.replicateCol (Fin 1) fun i : Fin k ↦ M i.succ 0)
        (Matrix.of fun i j : Fin k ↦ M i.succ j.succ) := by
    ext (z | i) (w | j) <;> simp
  rw [← permanent_submatrix_equiv M (finOneSumEquiv k) (finOneSumEquiv k), hblk]
  exact permanent_oneBorder_div_le
    (Matrix.of fun i j : Fin k ↦ M i.succ j.succ)
    (fun i : Fin k ↦ M i.succ 0) (fun j : Fin k ↦ M 0 j.succ) (M 0 0) h00 hW hx hy hC

/-- Cleared-denominator `Fin (k + 1)` elimination bound for entrywise non-negative matrices with
positive top-left pivot `0 < M 0 0`. -/
theorem permanent_fin_succ_nonneg_le {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hM : ∀ i j : Fin (k + 1), 0 ≤ M i j) (h00 : 0 < M 0 0) :
    M.permanent ≤
      M 0 0 * (Matrix.of fun i j : Fin k ↦
        M i.succ j.succ + M i.succ 0 * M 0 j.succ / M 0 0).permanent := by
  have hdiv := permanent_fin_succ_nonneg_div_le M h00.ne'
    (fun i j ↦ hM i.succ j.succ) (fun i ↦ hM i.succ 0) (fun j ↦ hM 0 j.succ)
    (fun i j ↦ add_nonneg (hM i.succ j.succ)
      (div_nonneg (mul_nonneg (hM i.succ 0) (hM 0 j.succ)) h00.le))
  have hmul := mul_le_mul_of_nonneg_left hdiv h00.le
  rwa [← mul_assoc, mul_comm (M 0 0) M.permanent, mul_assoc,
    mul_inv_cancel₀ h00.ne', mul_one] at hmul

end OneBorderInequality

end Papers.arxiv_2509_08121
