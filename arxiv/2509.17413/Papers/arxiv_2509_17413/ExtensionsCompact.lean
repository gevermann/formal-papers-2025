module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17413.Defs

import Mathlib.Tactic.Ring

/-!
# Section III.I Compact Matrix Representations for ResNets and Unrolled RNNs

Compact matrix forms from Section III.I of Masako Kishida,
*"Distributionally Robust Safety Verification of Neural Networks via Worst-Case CVaR"*,
`arXiv:2509.17413v1`, for canonical `NeuralNetwork.ResNet` (with block-difference operator `B`)
and finite-horizon time-unrolled `UnrolledRNN` (with block-banded lifting).
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_17413

open NeuralNetwork (ResNet ResNetLayer)

private lemma sum_eq_single_univ {α : Type*} [Fintype α] {f : α → ℝ} (a : α)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b : α, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma sum_prod_fst {α β : Type*} [Fintype α] [Fintype β] (a : α) (f : α × β → ℝ)
    (h : ∀ x, x ≠ a → ∀ y, f (x, y) = 0) : (∑ p : α × β, f p) = ∑ y : β, f (a, y) := by
  classical
  rw [Fintype.sum_prod_type]
  exact sum_eq_single_univ a fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ h x hx y

private lemma sum_prod_eq_single {α β : Type*} [Fintype α] [Fintype β] (a : α) (b : β)
    (f : α × β → ℝ) (ha : ∀ x, x ≠ a → ∀ y, f (x, y) = 0)
    (hb : ∀ y, y ≠ b → f (a, y) = 0) : (∑ p : α × β, f p) = f (a, b) := by
  rw [sum_prod_fst a f ha]; exact sum_eq_single_univ b hb

/-! ### Residual Neural Networks (Section III.I) -/

section ResNetCompact

/-- Stacked index `(x, h^1, ..., h^{depth})` for a `NeuralNetwork.ResNet`. -/
abbrev ResNetStackedIdx (inDim width depth : ℕ) := Fin inDim ⊕ (Fin depth × Fin width)
/-- Hidden-block index `(h^1, ..., h^{depth})` for a `NeuralNetwork.ResNet`. -/
abbrev ResNetHiddenIdx (width depth : ℕ) := Fin depth × Fin width

variable {inDim width outDim depth : ℕ}

/-- Block state `h_k ∈ ℝ^{width}` at step `k ∈ {0, ..., depth}` of `Φ`. -/
def ResNet.blockState (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (k : Fin (depth + 1)) (x : Fin inDim → ℝ) : Fin width → ℝ :=
  Fin.induction (Φ.inputMatrix *ᵥ x) (fun j prev ↦ (Φ.layers j).eval φ prev) k
@[simp] theorem ResNet.blockState_zero (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) : ResNet.blockState Φ φ 0 x = Φ.inputMatrix *ᵥ x := by
  unfold ResNet.blockState; exact Fin.induction_zero _ _
@[simp] theorem ResNet.blockState_succ (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (j : Fin depth) (x : Fin inDim → ℝ) : ResNet.blockState Φ φ j.succ x =
      (Φ.layers j).eval φ (ResNet.blockState Φ φ j.castSucc x) := by
  unfold ResNet.blockState; exact Fin.induction_succ _ _ j
private lemma ResNet.blockState_castSucc_eq (Φ : ResNet inDim width outDim (depth + 1))
    (φ : ℝ → ℝ) (k : Fin (depth + 1)) (x : Fin inDim → ℝ) :
    ResNet.blockState Φ φ k.castSucc x = ResNet.blockState
      (⟨Φ.inputMatrix, fun i ↦ Φ.layers i.castSucc, Φ.outputMatrix⟩ :
        ResNet inDim width outDim depth) φ k x := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih => rw [Fin.castSucc_succ, ResNet.blockState_succ, ResNet.blockState_succ, ih]

/-- At `k = Fin.last depth`, `ResNet.blockState` coincides with `Φ.evalHidden φ x`. -/
theorem ResNet.blockState_last_eq_evalHidden (Φ : ResNet inDim width outDim depth)
    (φ : ℝ → ℝ) (x : Fin inDim → ℝ) :
    ResNet.blockState Φ φ (Fin.last depth) x = Φ.evalHidden φ x := by
  induction depth with
  | zero => rw [Fin.last_zero, ResNet.blockState_zero, NeuralNetwork.ResNet.evalHidden_zero]
  | succ d ih =>
    rw [show Fin.last (d + 1) = (Fin.last d).succ from rfl, ResNet.blockState_succ,
      ResNet.blockState_castSucc_eq,
      ih ⟨Φ.inputMatrix, fun i ↦ Φ.layers i.castSucc, Φ.outputMatrix⟩,
      NeuralNetwork.ResNet.evalHidden_succ]

/-- Input selector matrix extracting `x` from `ResNetStackedIdx`. -/
def resnetInSelector (inDim width depth : ℕ) :
    Matrix (Fin inDim) (ResNetStackedIdx inDim width depth) ℝ :=
  Matrix.of fun i c ↦ match c with | Sum.inl m => if m = i then 1 else 0 | Sum.inr _ => 0
@[simp] theorem resnetInSelector_apply (i : Fin inDim) (c : ResNetStackedIdx inDim width depth) :
    resnetInSelector inDim width depth i c = match c with
      | Sum.inl m => if m = i then 1 else 0 | Sum.inr _ => 0 := by unfold resnetInSelector; rfl
@[simp] theorem resnetInSelector_mulVec_apply (xx : ResNetStackedIdx inDim width depth → ℝ)
    (i : Fin inDim) : (resnetInSelector inDim width depth *ᵥ xx) i = xx (Sum.inl i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_eq_single_univ i fun m hm ↦ by simp [hm],
    Finset.sum_eq_zero fun p _ ↦ by simp, add_zero]; simp

/-- Terminal hidden-state selector matrix extracting `h_{depth}`. -/
def ResNet.lastSelector (Φ : ResNet inDim width outDim depth) :
    Matrix (Fin width) (ResNetStackedIdx inDim width depth) ℝ :=
  match depth with
  | 0 => Matrix.of fun i c ↦ match c with | Sum.inl m => Φ.inputMatrix i m | Sum.inr _ => 0
  | d' + 1 => Matrix.of fun i c ↦ match c with
    | Sum.inl _ => 0 | Sum.inr (k, j) => if k = Fin.last d' ∧ j = i then 1 else 0
theorem ResNet.lastSelector_zero_def (Φ : ResNet inDim width outDim 0) :
    ResNet.lastSelector Φ =
      Matrix.of fun i c ↦ match c with | Sum.inl m => Φ.inputMatrix i m | Sum.inr _ => 0 := by
  unfold ResNet.lastSelector; rfl
@[simp] theorem ResNet.lastSelector_zero_apply (Φ : ResNet inDim width outDim 0)
    (i : Fin width) (c : ResNetStackedIdx inDim width 0) :
    ResNet.lastSelector Φ i c =
      match c with | Sum.inl m => Φ.inputMatrix i m | Sum.inr _ => 0 := by
  unfold ResNet.lastSelector; rfl
theorem ResNet.lastSelector_succ_def {d' : ℕ} (Φ : ResNet inDim width outDim (d' + 1)) :
    ResNet.lastSelector Φ = Matrix.of fun i c ↦ match c with
      | Sum.inl _ => 0 | Sum.inr (k, j) => if k = Fin.last d' ∧ j = i then 1 else 0 := by
  unfold ResNet.lastSelector; rfl
@[simp] theorem ResNet.lastSelector_succ_apply {d' : ℕ} (Φ : ResNet inDim width outDim (d' + 1))
    (i : Fin width) (c : ResNetStackedIdx inDim width (d' + 1)) :
    ResNet.lastSelector Φ i c = match c with
      | Sum.inl _ => 0 | Sum.inr (k, j) => if k = Fin.last d' ∧ j = i then 1 else 0 := by
  unfold ResNet.lastSelector; rfl
@[simp] theorem ResNet.lastSelector_zero_mulVec (Φ : ResNet inDim width outDim 0)
    (xx : ResNetStackedIdx inDim width 0 → ℝ) :
    ResNet.lastSelector Φ *ᵥ xx = Φ.inputMatrix *ᵥ fun m ↦ xx (Sum.inl m) := by
  ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct]
@[simp] theorem ResNet.lastSelector_succ_mulVec_apply {d' : ℕ}
    (Φ : ResNet inDim width outDim (d' + 1))
    (xx : ResNetStackedIdx inDim width (d' + 1) → ℝ) (i : Fin width) :
    (ResNet.lastSelector Φ *ᵥ xx) i = xx (Sum.inr (Fin.last d', i)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun m _ ↦ by simp, zero_add,
    sum_prod_eq_single (Fin.last d') i _ (fun k hk _ ↦ by simp [hk])
      (fun j hj ↦ by simp [hj])]; simp

/-- Stacked state `(x, h_1, ..., h_{depth})` generated by `Φ` on input `x`. -/
def ResNet.stackedState (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) : ResNetStackedIdx inDim width depth → ℝ
  | Sum.inl m => x m | Sum.inr (k, i) => ResNet.blockState Φ φ k.succ x i
@[simp] theorem ResNet.stackedState_inl (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) (m : Fin inDim) :
    ResNet.stackedState Φ φ x (Sum.inl m) = x m := by unfold ResNet.stackedState; rfl
@[simp] theorem ResNet.stackedState_inr (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) (k : Fin depth) (i : Fin width) : ResNet.stackedState Φ φ x
      (Sum.inr (k, i)) = ResNet.blockState Φ φ k.succ x i := by unfold ResNet.stackedState; rfl

/-- Compact weight matrix `A` mapping `(k, i)` via `W_0 V` (`k = 0`) and `W_{j+1}` on block `j`. -/
def ResNet.compactA (Φ : ResNet inDim width outDim depth) :
    Matrix (ResNetHiddenIdx width depth) (ResNetStackedIdx inDim width depth) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl m => if r.1.val = 0 then ((Φ.layers r.1).weight * Φ.inputMatrix) r.2 m else 0
    | Sum.inr (k', m) => if k'.val + 1 = r.1.val then (Φ.layers r.1).weight r.2 m else 0
@[simp] theorem ResNet.compactA_apply (Φ : ResNet inDim width outDim depth)
    (r : ResNetHiddenIdx width depth) (c : ResNetStackedIdx inDim width depth) :
    ResNet.compactA Φ r c = match c with
      | Sum.inl m => if r.1.val = 0 then ((Φ.layers r.1).weight * Φ.inputMatrix) r.2 m else 0
      | Sum.inr (k', m) => if k'.val + 1 = r.1.val then (Φ.layers r.1).weight r.2 m else 0 := by
  unfold ResNet.compactA; rfl
@[simp] theorem ResNet.compactA_mulVec_zero_apply {d' : ℕ} (Φ : ResNet inDim width outDim (d' + 1))
    (xx : ResNetStackedIdx inDim width (d' + 1) → ℝ) (i : Fin width) :
    (ResNet.compactA Φ *ᵥ xx) (0, i) =
      ((Φ.layers 0).weight *ᵥ (Φ.inputMatrix *ᵥ fun m ↦ xx (Sum.inl m))) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun (p : Fin (d' + 1) × Fin width) _ ↦ by simp, add_zero,
    Matrix.mulVec_mulVec (fun m ↦ xx (Sum.inl m)) (Φ.layers 0).weight Φ.inputMatrix]
  simp [Matrix.mulVec, dotProduct]
@[simp] theorem ResNet.compactA_mulVec_succ_apply {d' : ℕ} (Φ : ResNet inDim width outDim (d' + 1))
    (xx : ResNetStackedIdx inDim width (d' + 1) → ℝ) (j : Fin d') (i : Fin width) :
    (ResNet.compactA Φ *ᵥ xx) (j.succ, i) =
      ((Φ.layers j.succ).weight *ᵥ fun m ↦ xx (Sum.inr (j.castSucc, m))) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_eq_zero fun m _ ↦ by simp,
    zero_add, sum_prod_fst j.castSucc _ fun k' hk' _ ↦ by
      have hne : k'.val ≠ j.val := fun h ↦ hk' (Fin.ext h); simp [hne]]
  simp [Matrix.mulVec, dotProduct]

/-- Stacked bias vector `b_k` for `Φ`. -/
def ResNet.compactBVec (Φ : ResNet inDim width outDim depth) : ResNetHiddenIdx width depth → ℝ :=
  fun r ↦ (Φ.layers r.1).bias r.2
@[simp] theorem ResNet.compactBVec_apply (Φ : ResNet inDim width outDim depth)
    (r : ResNetHiddenIdx width depth) :
    ResNet.compactBVec Φ r = (Φ.layers r.1).bias r.2 := by unfold ResNet.compactBVec; rfl

/-- Block-difference operator `B` for `Φ`. -/
def ResNet.compactB (Φ : ResNet inDim width outDim depth) :
    Matrix (ResNetHiddenIdx width depth) (ResNetStackedIdx inDim width depth) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl m => if r.1.val = 0 then -Φ.inputMatrix r.2 m else 0
    | Sum.inr (k', m) => if m = r.2 then
        (if k' = r.1 then 1 else 0) - (if k'.val + 1 = r.1.val then 1 else 0) else 0
@[simp] theorem ResNet.compactB_apply (Φ : ResNet inDim width outDim depth)
    (r : ResNetHiddenIdx width depth) (c : ResNetStackedIdx inDim width depth) :
    ResNet.compactB Φ r c = match c with
      | Sum.inl m => if r.1.val = 0 then -Φ.inputMatrix r.2 m else 0
      | Sum.inr (k', m) => if m = r.2 then
          (if k' = r.1 then 1 else 0) - (if k'.val + 1 = r.1.val then 1 else 0) else 0 := by
  unfold ResNet.compactB; rfl
@[simp] theorem ResNet.compactB_mulVec_zero_apply {d' : ℕ} (Φ : ResNet inDim width outDim (d' + 1))
    (xx : ResNetStackedIdx inDim width (d' + 1) → ℝ) (i : Fin width) :
    (ResNet.compactB Φ *ᵥ xx) (0, i) =
      xx (Sum.inr (0, i)) - (Φ.inputMatrix *ᵥ fun m ↦ xx (Sum.inl m)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_prod_eq_single (0 : Fin (d' + 1)) i _
    (fun k' hk' _ ↦ by simp [hk']) (fun m hm ↦ by simp [hm])]
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, sub_eq_neg_add]
@[simp] theorem ResNet.compactB_mulVec_succ_apply {d' : ℕ} (Φ : ResNet inDim width outDim (d' + 1))
    (xx : ResNetStackedIdx inDim width (d' + 1) → ℝ) (j : Fin d') (i : Fin width) :
    (ResNet.compactB Φ *ᵥ xx) (j.succ, i) =
      xx (Sum.inr (j.succ, i)) - xx (Sum.inr (j.castSucc, i)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_zero fun m _ ↦ by simp, zero_add]
  have hCol (k' : Fin (d' + 1)) : (∑ m : Fin width,
      ResNet.compactB Φ (j.succ, i) (Sum.inr (k', m)) * xx (Sum.inr (k', m))) =
      ((if k' = j.succ then 1 else 0) - (if k'.val + 1 = j.val + 1 then 1 else 0)) *
        xx (Sum.inr (k', i)) := by rw [sum_eq_single_univ i fun m hm ↦ by simp [hm]]; simp
  simp_rw [hCol, sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ k' : Fin (d' + 1), (if k' = j.succ then 1 else 0) * xx (Sum.inr (k', i))) =
      xx (Sum.inr (j.succ, i)) by simp, sum_eq_single_univ j.castSucc fun k' hk' ↦ by
    have hne : k'.val ≠ j.val := fun h ↦ hk' (Fin.ext h); simp [hne]]; simp

/-- Compact residual equation `B x = φ(A x + b)` satisfied by `ResNet.stackedState Φ φ x`. -/
theorem ResNet.compactB_mulVec_stackedState (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) : ResNet.compactB Φ *ᵥ ResNet.stackedState Φ φ x =
      fun p ↦ φ ((ResNet.compactA Φ *ᵥ ResNet.stackedState Φ φ x + ResNet.compactBVec Φ) p) := by
  cases depth with
  | zero => ext ⟨k, _⟩; exact Fin.elim0 k
  | succ d' =>
    ext ⟨k, i⟩; cases k using Fin.cases with
    | zero =>
      simp only [ResNet.compactB_mulVec_zero_apply, ResNet.stackedState_inr,
        ResNet.stackedState_inl, ResNet.compactA_mulVec_zero_apply, ResNet.compactBVec_apply,
        Pi.add_apply]
      rw [congrFun (ResNet.blockState_succ Φ φ 0 x) i, ResNetLayer.eval_apply,
        Fin.castSucc_zero, ResNet.blockState_zero, add_sub_cancel_left]
    | succ j =>
      simp only [ResNet.compactB_mulVec_succ_apply, ResNet.stackedState_inr,
        ResNet.compactA_mulVec_succ_apply, ResNet.compactBVec_apply, Pi.add_apply]
      rw [congrFun (ResNet.blockState_succ Φ φ j.succ x) i, ResNetLayer.eval_apply,
        Fin.castSucc_succ, add_sub_cancel_left]

/-- Compact output equation `Φ.eval φ x = aᵀ (E_{last} x)` for `Φ`. -/
theorem ResNet.eval_eq_compact (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) : Φ.eval φ x =
      Φ.outputMatrix.transpose *ᵥ (ResNet.lastSelector Φ *ᵥ ResNet.stackedState Φ φ x) := by
  rw [NeuralNetwork.ResNet.eval_def]; congr 1
  cases depth with
  | zero => rw [ResNet.lastSelector_zero_mulVec, NeuralNetwork.ResNet.evalHidden_zero]; rfl
  | succ d' =>
    rw [← ResNet.blockState_last_eq_evalHidden]; ext i
    rw [ResNet.lastSelector_succ_mulVec_apply, ResNet.stackedState_inr]; rfl

/-- Uniqueness of the `NeuralNetwork.ResNet` stacked state. -/
theorem ResNet.eq_stackedState_of_compact (Φ : ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    (x : Fin inDim → ℝ) (xx : ResNetStackedIdx inDim width depth → ℝ)
    (h0 : resnetInSelector inDim width depth *ᵥ xx = x) (hB : ResNet.compactB Φ *ᵥ xx =
      fun p ↦ φ ((ResNet.compactA Φ *ᵥ xx + ResNet.compactBVec Φ) p)) :
    xx = ResNet.stackedState Φ φ x := by
  have hx : (fun m ↦ xx (Sum.inl m)) = x := funext fun m ↦ by simpa using congrFun h0 m
  ext c; rcases c with m | ⟨k, i⟩
  · simpa using congrFun hx m
  · cases depth with
    | zero => exact Fin.elim0 k
    | succ d' =>
      revert i; induction k using Fin.induction with
      | zero =>
        intro i; have h := congrFun hB (0, i)
        simp only [ResNet.compactB_mulVec_zero_apply, ResNet.compactA_mulVec_zero_apply,
          ResNet.compactBVec_apply, Pi.add_apply, hx, sub_eq_iff_eq_add] at h
        rw [ResNet.stackedState_inr, ResNet.blockState_succ, Fin.castSucc_zero,
          ResNet.blockState_zero, ResNetLayer.eval_apply]
        simpa [Matrix.mulVec, Pi.add_apply, add_comm] using h
      | succ j ih =>
        intro i; have h := congrFun hB (j.succ, i)
        simp only [ResNet.compactB_mulVec_succ_apply, ResNet.compactA_mulVec_succ_apply,
          ResNet.compactBVec_apply, Pi.add_apply] at h
        rw [show (fun m ↦ xx (Sum.inr (j.castSucc, m))) = ResNet.blockState Φ φ j.castSucc.succ x
            from funext fun m ↦ by simpa using ih m,
          show xx (Sum.inr (j.castSucc, i)) = ResNet.blockState Φ φ j.castSucc.succ x i
            by simpa using ih i, sub_eq_iff_eq_add] at h
        rw [ResNet.stackedState_inr, ResNet.blockState_succ, Fin.castSucc_succ,
          ResNetLayer.eval_apply]; simpa [Matrix.mulVec, Pi.add_apply, add_comm] using h

/-- When `inDim = width = d` and `Φ.inputMatrix = 1`, `(ResNet.compactB Φ *ᵥ xx) (0, i)` reduces
to the exact block difference `xx (Sum.inr (0, i)) - xx (Sum.inl i)` (`2025TAC4.tex:471`). -/
theorem ResNet.compactB_eq_standard_diff_of_inputMatrix_one {d : ℕ}
    (Φ : ResNet d d outDim (depth + 1)) (hV : Φ.inputMatrix = 1)
    (xx : ResNetStackedIdx d d (depth + 1) → ℝ) (i : Fin d) :
    (ResNet.compactB Φ *ᵥ xx) (0, i) = xx (Sum.inr (0, i)) - xx (Sum.inl i) := by
  rw [ResNet.compactB_mulVec_zero_apply, hV, Matrix.one_mulVec]

end ResNetCompact

/-! ### Finite-Horizon Time-Unrolled RNNs (Section III.I) -/

section RNNSec

variable {T dX dH dY : ℕ}

/-- Hidden state `h^k ∈ ℝ^{d_h}` at time `k ∈ {0, ..., T}` from `h0` and `xs`. -/
def UnrolledRNN.hiddenState (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) (k : Fin (T + 1)) : Fin dH → ℝ :=
  Fin.induction h0 (fun j prev i ↦
    rnn.act ((rnn.inputWeight *ᵥ xs j + rnn.hiddenWeight *ᵥ prev + rnn.bias) i)) k
@[simp] theorem UnrolledRNN.hiddenState_zero (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) :
    rnn.hiddenState h0 xs 0 = h0 := by unfold UnrolledRNN.hiddenState; exact Fin.induction_zero _ _
@[simp] theorem UnrolledRNN.hiddenState_succ (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) (k : Fin T) :
    rnn.hiddenState h0 xs k.succ = fun i ↦ rnn.act ((rnn.inputWeight *ᵥ xs k +
      rnn.hiddenWeight *ᵥ rnn.hiddenState h0 xs k.castSucc + rnn.bias) i) := by
  unfold UnrolledRNN.hiddenState; exact Fin.induction_succ _ _ k

/-- Terminal output `y = W_{out} h^T + b_{out}` of the unrolled RNN over horizon `T`. -/
def UnrolledRNN.eval (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) : Fin dY → ℝ :=
  rnn.outWeight *ᵥ rnn.hiddenState h0 xs (Fin.last T) + rnn.outBias
theorem UnrolledRNN.eval_def (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) : rnn.eval h0 xs =
      rnn.outWeight *ᵥ rnn.hiddenState h0 xs (Fin.last T) + rnn.outBias := by
  unfold UnrolledRNN.eval; rfl

/-- Index type for `(h^0, x^1, ..., x^T) ∈ ℝ^{d_h + T d_x}`. -/
abbrev RNNInputIdx (dX dH T : ℕ) := Fin dH ⊕ (Fin T × Fin dX)
/-- Index type for `(h^1, ..., h^T) ∈ ℝ^{T d_h}`. -/
abbrev RNNHiddenIdx (dH T : ℕ) := Fin T × Fin dH
/-- Index type for `(h^0, x^1, ..., x^T, h^1, ..., h^T)`. -/
abbrev RNNStackedIdx (dX dH T : ℕ) := RNNInputIdx dX dH T ⊕ RNNHiddenIdx dH T

/-- Time-unfolded lifted state `(h^0, x^1, ..., x^T, h^1, ..., h^T)` of `rnn`. -/
def UnrolledRNN.stackedState (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) : RNNStackedIdx dX dH T → ℝ
  | Sum.inl (Sum.inl i) => h0 i | Sum.inl (Sum.inr (k, j)) => xs k j
  | Sum.inr (k, i) => rnn.hiddenState h0 xs k.succ i
@[simp] theorem UnrolledRNN.stackedState_inl_inl (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) (i : Fin dH) :
    rnn.stackedState h0 xs (Sum.inl (Sum.inl i)) = h0 i := by unfold UnrolledRNN.stackedState; rfl
@[simp] theorem UnrolledRNN.stackedState_inl_inr (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) (k : Fin T) (j : Fin dX) :
    rnn.stackedState h0 xs (Sum.inl (Sum.inr (k, j))) = xs k j := by
  unfold UnrolledRNN.stackedState; rfl
@[simp] theorem UnrolledRNN.stackedState_inr (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) (k : Fin T) (i : Fin dH) : rnn.stackedState h0 xs
      (Sum.inr (k, i)) = rnn.hiddenState h0 xs k.succ i := by unfold UnrolledRNN.stackedState; rfl

/-- Input selector matrix extracting `(h^0, x^1, ..., x^T)`. -/
def rnnInputSelector : Matrix (RNNInputIdx dX dH T) (RNNStackedIdx dX dH T) ℝ :=
  Matrix.of fun r c ↦ match c with | Sum.inl u => if u = r then 1 else 0 | Sum.inr _ => 0
@[simp] theorem rnnInputSelector_apply (r : RNNInputIdx dX dH T) (c : RNNStackedIdx dX dH T) :
    rnnInputSelector r c = match c with
      | Sum.inl u => if u = r then 1 else 0 | Sum.inr _ => 0 := by unfold rnnInputSelector; rfl
@[simp] theorem rnnInputSelector_mulVec_apply (xx : RNNStackedIdx dX dH T → ℝ)
    (r : RNNInputIdx dX dH T) : (rnnInputSelector *ᵥ xx) r = xx (Sum.inl r) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_eq_single_univ r fun u hu ↦ by simp [hu],
    Finset.sum_eq_zero fun p _ ↦ by simp, add_zero]; simp

/-- Hidden-state selector matrix extracting `h^k` (`k = 0, ..., T`). -/
def rnnHiddenSelector (k : Fin (T + 1)) : Matrix (Fin dH) (RNNStackedIdx dX dH T) ℝ :=
  Fin.cases
    (Matrix.of fun i c ↦ match c with | Sum.inl (Sum.inl i') => if i' = i then 1 else 0 | _ => 0)
    (fun j ↦ Matrix.of fun i c ↦
      match c with | Sum.inr (j', i') => if j' = j ∧ i' = i then 1 else 0 | _ => 0) k
theorem rnnHiddenSelector_def (k : Fin (T + 1)) :
    rnnHiddenSelector (dX := dX) (dH := dH) (T := T) k = Fin.cases
      (Matrix.of fun i c ↦
        match c with | Sum.inl (Sum.inl i') => if i' = i then 1 else 0 | _ => 0)
      (fun j ↦ Matrix.of fun i c ↦
        match c with | Sum.inr (j', i') => if j' = j ∧ i' = i then 1 else 0 | _ => 0) k := by
  unfold rnnHiddenSelector; rfl
@[simp] theorem rnnHiddenSelector_zero_apply (i : Fin dH) (c : RNNStackedIdx dX dH T) :
    rnnHiddenSelector (dX := dX) (dH := dH) (T := T) 0 i c =
      match c with | Sum.inl (Sum.inl i') => if i' = i then 1 else 0 | _ => 0 := by
  unfold rnnHiddenSelector; rfl
@[simp] theorem rnnHiddenSelector_succ_apply (j : Fin T) (i : Fin dH)
    (c : RNNStackedIdx dX dH T) :
    rnnHiddenSelector (dX := dX) (dH := dH) (T := T) j.succ i c =
      match c with | Sum.inr (j', i') => if j' = j ∧ i' = i then 1 else 0 | _ => 0 := by
  unfold rnnHiddenSelector; rw [Fin.cases_succ]; rfl
@[simp] theorem rnnHiddenSelector_zero_mulVec_apply (xx : RNNStackedIdx dX dH T → ℝ) (i : Fin dH) :
    (rnnHiddenSelector (dX := dX) (dH := dH) (T := T) 0 *ᵥ xx) i = xx (Sum.inl (Sum.inl i)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    sum_eq_single_univ i fun m hm ↦ by simp [hm],
    Finset.sum_eq_zero fun p _ ↦ by simp,
    Finset.sum_eq_zero fun p _ ↦ by simp, add_zero, add_zero]
  simp
@[simp] theorem rnnHiddenSelector_succ_mulVec_apply (j : Fin T)
    (xx : RNNStackedIdx dX dH T → ℝ) (i : Fin dH) :
    (rnnHiddenSelector (dX := dX) (dH := dH) (T := T) j.succ *ᵥ xx) i = xx (Sum.inr (j, i)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun u _ ↦ by simp, zero_add,
    sum_prod_eq_single j i _ (fun j' hj' _ ↦ by simp [hj'])
      (fun m hm ↦ by simp [hm])]; simp

/-- Block-banded recurrent weight matrix `A_{rnn}`. -/
def UnrolledRNN.compactA (rnn : UnrolledRNN T dX dH dY) :
    Matrix (RNNHiddenIdx dH T) (RNNStackedIdx dX dH T) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl (Sum.inl m) => if r.1.val = 0 then rnn.hiddenWeight r.2 m else 0
    | Sum.inl (Sum.inr (k', j)) => if k' = r.1 then rnn.inputWeight r.2 j else 0
    | Sum.inr (j, m) => if j.val + 1 = r.1.val then rnn.hiddenWeight r.2 m else 0
@[simp] theorem UnrolledRNN.compactA_apply (rnn : UnrolledRNN T dX dH dY)
    (r : RNNHiddenIdx dH T) (c : RNNStackedIdx dX dH T) :
    rnn.compactA r c = match c with
      | Sum.inl (Sum.inl m) => if r.1.val = 0 then rnn.hiddenWeight r.2 m else 0
      | Sum.inl (Sum.inr (k', j)) => if k' = r.1 then rnn.inputWeight r.2 j else 0
      | Sum.inr (j, m) => if j.val + 1 = r.1.val then rnn.hiddenWeight r.2 m else 0 := by
  unfold UnrolledRNN.compactA; rfl

private theorem rnn_compactA_mulVec_zero_aux {T' : ℕ} (rnn : UnrolledRNN (T' + 1) dX dH dY)
    (xx : RNNStackedIdx dX dH (T' + 1) → ℝ) (i : Fin dH) :
    (rnn.compactA *ᵥ xx) (0, i) = (rnn.inputWeight *ᵥ (fun j ↦ xx (Sum.inl (Sum.inr (0, j)))) +
      rnn.hiddenWeight *ᵥ fun m ↦ xx (Sum.inl (Sum.inl m))) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    sum_prod_fst (0 : Fin (T' + 1)) _ (fun k' hk' _ ↦ by simp [hk']),
    Finset.sum_eq_zero fun (p : Fin (T' + 1) × Fin dH) _ ↦ by simp, add_zero, add_comm]
  simp [Matrix.mulVec, dotProduct]

private theorem rnn_compactA_mulVec_succ_aux {T' : ℕ} (rnn : UnrolledRNN (T' + 1) dX dH dY)
    (xx : RNNStackedIdx dX dH (T' + 1) → ℝ) (k : Fin T') (i : Fin dH) :
    (rnn.compactA *ᵥ xx) (k.succ, i) =
      (rnn.inputWeight *ᵥ (fun j ↦ xx (Sum.inl (Sum.inr (k.succ, j)))) +
        rnn.hiddenWeight *ᵥ fun m ↦ xx (Sum.inr (k.castSucc, m))) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun m _ ↦ by simp, zero_add,
    sum_prod_fst k.succ _ (fun k' hk' _ ↦ by simp [hk']), sum_prod_fst k.castSucc _ fun j hj _ ↦
      by have hne : j.val ≠ k.val := fun h ↦ hj (Fin.ext h); simp [hne]]
  simp [Matrix.mulVec, dotProduct]

/-- Stacked recurrent bias vector `b_{rnn}`. -/
def UnrolledRNN.compactBVec (rnn : UnrolledRNN T dX dH dY) : RNNHiddenIdx dH T → ℝ :=
  fun r ↦ rnn.bias r.2
@[simp] theorem UnrolledRNN.compactBVec_apply (rnn : UnrolledRNN T dX dH dY)
    (r : RNNHiddenIdx dH T) :
    rnn.compactBVec r = rnn.bias r.2 := by unfold UnrolledRNN.compactBVec; rfl

/-- Selection matrix `B_{rnn}` extracting `(h^1, ..., h^T)` from the time-unfolded lifted state. -/
def rnnB : Matrix (RNNHiddenIdx dH T) (RNNStackedIdx dX dH T) ℝ :=
  Matrix.of fun r c ↦ match c with | Sum.inl _ => 0 | Sum.inr r' => if r' = r then 1 else 0
@[simp] theorem rnnB_apply (r : RNNHiddenIdx dH T) (c : RNNStackedIdx dX dH T) :
    rnnB r c = match c with | Sum.inl _ => 0 | Sum.inr r' => if r' = r then 1 else 0 := by
  unfold rnnB; rfl
@[simp] theorem rnnB_mulVec_apply (xx : RNNStackedIdx dX dH T → ℝ) (r : RNNHiddenIdx dH T) :
    (rnnB *ᵥ xx) r = xx (Sum.inr r) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_eq_zero fun u _ ↦ by simp,
    zero_add, sum_eq_single_univ r fun r' hr' ↦ by simp [hr']]; simp

/-- Compact recurrent equation `B_{rnn} x = φ(A_{rnn} x + b_{rnn})`. -/
theorem UnrolledRNN.compactB_mulVec_stackedState (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) : rnnB *ᵥ rnn.stackedState h0 xs =
      fun p ↦ rnn.act ((rnn.compactA *ᵥ rnn.stackedState h0 xs + rnn.compactBVec) p) := by
  cases T with
  | zero => ext ⟨k, _⟩; exact Fin.elim0 k
  | succ T' =>
    ext ⟨k, i⟩; cases k using Fin.cases with
    | zero =>
      simp only [rnnB_mulVec_apply, UnrolledRNN.stackedState_inr, UnrolledRNN.hiddenState_succ,
        Pi.add_apply, UnrolledRNN.compactBVec_apply]; rw [rnn_compactA_mulVec_zero_aux]; simp
    | succ j =>
      simp only [rnnB_mulVec_apply, UnrolledRNN.stackedState_inr, UnrolledRNN.hiddenState_succ,
        Pi.add_apply, UnrolledRNN.compactBVec_apply]; rw [rnn_compactA_mulVec_succ_aux]; simp

/-- Compact terminal output equation `y = W_{out} (E_{h^T} x) + b_{out}` for `rnn`. -/
theorem UnrolledRNN.eval_eq_compact (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) : rnn.eval h0 xs = rnn.outWeight *ᵥ
      (rnnHiddenSelector (Fin.last T) *ᵥ rnn.stackedState h0 xs) + rnn.outBias := by
  rw [UnrolledRNN.eval_def]; congr 2
  cases T with
  | zero => ext i; simp
  | succ T' =>
    ext i; simp only [show Fin.last (T' + 1) = (Fin.last T').succ from rfl,
      rnnHiddenSelector_succ_mulVec_apply, UnrolledRNN.stackedState_inr]

/-- Uniqueness of the time-unfolded RNN lifted state. -/
theorem UnrolledRNN.eq_stackedState_of_compact (rnn : UnrolledRNN T dX dH dY) (h0 : Fin dH → ℝ)
    (xs : Fin T → Fin dX → ℝ) (xx : RNNStackedIdx dX dH T → ℝ)
    (hIn : rnnInputSelector *ᵥ xx = fun u ↦ match u with
      | Sum.inl i => h0 i | Sum.inr (k, j) => xs k j)
    (hB : rnnB *ᵥ xx = fun p ↦ rnn.act ((rnn.compactA *ᵥ xx + rnn.compactBVec) p)) :
    xx = rnn.stackedState h0 xs := by
  ext c; rcases c with u | ⟨k, i⟩
  · have hu := congrFun hIn u; simp only [rnnInputSelector_mulVec_apply] at hu
    rcases u with i | ⟨k, j⟩ <;> simpa using hu
  · cases T with
    | zero => exact Fin.elim0 k
    | succ T' =>
      revert i; induction k using Fin.induction with
      | zero =>
        intro i; have hk := congrFun hB (0, i)
        simp only [rnnB_mulVec_apply, Pi.add_apply, UnrolledRNN.compactBVec_apply] at hk
        rw [rnn_compactA_mulVec_zero_aux,
          show (fun j ↦ xx (Sum.inl (Sum.inr (0, j)))) = xs 0 from
            funext fun j ↦ by simpa using congrFun hIn (Sum.inr (0, j)),
          show (fun m ↦ xx (Sum.inl (Sum.inl m))) = h0 from
            funext fun m ↦ by simpa using congrFun hIn (Sum.inl m)] at hk
        rw [UnrolledRNN.stackedState_inr, UnrolledRNN.hiddenState_succ, Fin.castSucc_zero,
          UnrolledRNN.hiddenState_zero]; exact hk
      | succ j ih =>
        intro i; have hj := congrFun hB (j.succ, i)
        simp only [rnnB_mulVec_apply, Pi.add_apply, UnrolledRNN.compactBVec_apply] at hj
        rw [rnn_compactA_mulVec_succ_aux,
          show (fun l ↦ xx (Sum.inl (Sum.inr (j.succ, l)))) = xs j.succ from
            funext fun l ↦ by simpa using congrFun hIn (Sum.inr (j.succ, l)),
          show (fun m ↦ xx (Sum.inr (j.castSucc, m))) = rnn.hiddenState h0 xs j.castSucc.succ from
            funext fun m ↦ by simpa using ih m] at hj
        rw [UnrolledRNN.stackedState_inr, UnrolledRNN.hiddenState_succ]; exact hj

end RNNSec

end Papers.arxiv_2509_17413

end
