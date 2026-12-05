module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.MultilevelUNet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Galerkin Variational Coarsening for Uniform 2D Kuhn Triangle Integrals

This module proves that the stride-`2` triangle-integral coarsening kernel
`coarsenTriangleKernel` (`main.tex` line 857, `\bar{κ} ∗ K`) preserves the exact Galerkin
coarsening identity `P_ℓᵀ * A_{ℓ+1} * P_ℓ = A_ℓ` across consecutive levels of the 2D uniform
Kuhn triangulation hierarchy (`arXiv:2504.05026v1`):

* `IsSymmetricTriangleField`: triangle-sharing symmetry across the `3` vertices of every lower-right
  and upper-left Kuhn triangle, satisfied by `triangleIntegrals κ` and preserved under
  `coarsenTriangleKernel.eval`.
* `IsGalerkinTriangleField`: representation `vecToGrid (A *ᵥ gridToVec u) = bilinearStiffnessOp
  (u.concat υ)`, satisfied by `(triangleIntegrals κ, uniformP1StiffnessMatrix κ)` and preserved
  under Galerkin coarsening `(coarsenTriangleKernel.eval υ, P_ℓᵀ * A * P_ℓ)`.
-/

public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Symmetric Triangle-Integral Fields and `coarsenTriangleKernel` Preservation -/

section SymmetricTriangleField

/-- A 6-channel local triangle-integral tensor `υ : GridTensor 6 n n` is symmetric across shared
triangle vertices if there exist lower-right (`T_LR(a, b)`) and upper-left (`T_UL(a, b)`)
triangle values matching all `6` directional channels around every interior node `(i, j)`. -/
@[expose] def IsSymmetricTriangleField {n : ℕ} (υ : GridTensor 6 n n) : Prop :=
  ∃ (τ_LR τ_UL : ℤ → ℤ → ℝ),
    ∀ (i j : Fin n),
      υ 0 i j = τ_LR i.1 j.1 ∧
      υ 1 i j = τ_UL i.1 j.1 ∧
      υ 2 i j = τ_LR (i.1 - 1) j.1 ∧
      υ 3 i j = τ_UL (i.1 - 1) (j.1 - 1) ∧
      υ 4 i j = τ_LR (i.1 - 1) (j.1 - 1) ∧
      υ 5 i j = τ_UL i.1 (j.1 - 1)

/-- `triangleIntegrals κ` satisfies `IsSymmetricTriangleField` for every `κ : GridTensor 1 n n`. -/
theorem isSymmetricTriangleField_triangleIntegrals {n : ℕ} (κ : GridTensor 1 n n) :
    IsSymmetricTriangleField (triangleIntegrals κ) := by
  let kExt : ℤ → ℤ → ℝ := fun a b ↦
    if h : 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n then
      κ 0 ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩
    else 0
  let τ_LR : ℤ → ℤ → ℝ := fun a b ↦
    (1 / 3 : ℝ) * (kExt a b + (kExt (a + 1) b + kExt (a + 1) (b + 1)))
  let τ_UL : ℤ → ℤ → ℝ := fun a b ↦
    (1 / 3 : ℝ) * (kExt a b + (kExt (a + 1) (b + 1) + kExt a (b + 1)))
  refine ⟨τ_LR, τ_UL, fun i j ↦ ?_⟩
  have hs (kh kw : ℕ) :
      Conv2DLayer.samplePadded 1 1 κ 0 i.1 kh j.1 kw =
        kExt ((i.1 : ℤ) + kh - 1) ((j.1 : ℤ) + kw - 1) := by
    rw [Conv2DLayer.samplePadded_def]
    dsimp only [kExt]
    simp only [Nat.cast_one, mul_one]
  have h0 : triangleIntegrals κ 0 i j = τ_LR i.1 j.1 := by
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, triangleIntegralKernel_bias_apply]
    simp only [triangleIntegralKernel_weight_apply, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hs]
    norm_num
    dsimp only [τ_LR]
    ring_nf
  have h1 : triangleIntegrals κ 1 i j = τ_UL i.1 j.1 := by
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, triangleIntegralKernel_bias_apply]
    simp only [triangleIntegralKernel_weight_apply, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hs]
    norm_num
    dsimp only [τ_UL]
    ring_nf
  have h2 : triangleIntegrals κ 2 i j = τ_LR (i.1 - 1) j.1 := by
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, triangleIntegralKernel_bias_apply]
    simp only [triangleIntegralKernel_weight_apply, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hs]
    norm_num
    dsimp only [τ_LR]
    have hsub : (i.1 : ℤ) - 1 + 1 = (i.1 : ℤ) := by ring
    rw [hsub]
    ring
  have h3 : triangleIntegrals κ 3 i j = τ_UL (i.1 - 1) (j.1 - 1) := by
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, triangleIntegralKernel_bias_apply]
    simp only [triangleIntegralKernel_weight_apply, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hs]
    norm_num
    dsimp only [τ_UL]
    have hsub1 : (i.1 : ℤ) - 1 + 1 = (i.1 : ℤ) := by ring
    have hsub2 : (j.1 : ℤ) - 1 + 1 = (j.1 : ℤ) := by ring
    rw [hsub1, hsub2]
    ring
  have h4 : triangleIntegrals κ 4 i j = τ_LR (i.1 - 1) (j.1 - 1) := by
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, triangleIntegralKernel_bias_apply]
    simp only [triangleIntegralKernel_weight_apply, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hs]
    norm_num
    dsimp only [τ_LR]
    have hsub1 : (i.1 : ℤ) - 1 + 1 = (i.1 : ℤ) := by ring
    have hsub2 : (j.1 : ℤ) - 1 + 1 = (j.1 : ℤ) := by ring
    rw [hsub1, hsub2]
    ring
  have h5 : triangleIntegrals κ 5 i j = τ_UL i.1 (j.1 - 1) := by
    rw [triangleIntegrals_def, Conv2DLayer.eval_apply, triangleIntegralKernel_bias_apply]
    simp only [triangleIntegralKernel_weight_apply, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, hs]
    norm_num
    dsimp only [τ_UL]
    have hsub2 : (j.1 : ℤ) - 1 + 1 = (j.1 : ℤ) := by ring
    rw [hsub2]
    ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Coarsened lower-right triangle average from fine triangle fields `(τ_LR, τ_UL)`. -/
noncomputable def coarsenTauLR (τ_LR τ_UL : ℤ → ℤ → ℝ) (a b : ℤ) : ℝ :=
  (1 / 4 : ℝ) * (τ_LR (2 * a + 1) (2 * b + 1) + τ_LR (2 * a + 2) (2 * b + 1) +
    τ_LR (2 * a + 2) (2 * b + 2) + τ_UL (2 * a + 2) (2 * b + 1))

/-- Coarsened upper-left triangle average from fine triangle fields `(τ_LR, τ_UL)`. -/
noncomputable def coarsenTauUL (τ_LR τ_UL : ℤ → ℤ → ℝ) (a b : ℤ) : ℝ :=
  (1 / 4 : ℝ) * (τ_UL (2 * a + 1) (2 * b + 1) + τ_UL (2 * a + 2) (2 * b + 2) +
    τ_UL (2 * a + 1) (2 * b + 2) + τ_LR (2 * a + 1) (2 * b + 2))

private lemma coarsenTriangleKernel_witness {n_c : ℕ}
    {υ : GridTensor 6 (2 * n_c + 1) (2 * n_c + 1)} {τ_LR τ_UL : ℤ → ℤ → ℝ}
    (hυ : ∀ (i j : Fin (2 * n_c + 1)),
      υ 0 i j = τ_LR i.1 j.1 ∧ υ 1 i j = τ_UL i.1 j.1 ∧ υ 2 i j = τ_LR (i.1 - 1) j.1 ∧
      υ 3 i j = τ_UL (i.1 - 1) (j.1 - 1) ∧ υ 4 i j = τ_LR (i.1 - 1) (j.1 - 1) ∧
      υ 5 i j = τ_UL i.1 (j.1 - 1)) (oh ow : Fin n_c) :
    coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 0 oh ow =
      coarsenTauLR τ_LR τ_UL oh.1 ow.1 ∧
    coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 1 oh ow =
      coarsenTauUL τ_LR τ_UL oh.1 ow.1 ∧
    coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 2 oh ow =
      coarsenTauLR τ_LR τ_UL (oh.1 - 1) ow.1 ∧
    coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 3 oh ow =
      coarsenTauUL τ_LR τ_UL (oh.1 - 1) (ow.1 - 1) ∧
    coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 4 oh ow =
      coarsenTauLR τ_LR τ_UL (oh.1 - 1) (ow.1 - 1) ∧
    coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 5 oh ow =
      coarsenTauUL τ_LR τ_UL oh.1 (ow.1 - 1) := by
  have hs (ci : Fin 6) (kh kw : ℕ) (hkh : kh ≤ 2) (hkw : kw ≤ 2) :
      Conv2DLayer.samplePadded 2 0 υ ci oh.1 kh ow.1 kw =
        υ ci ⟨2 * oh.1 + kh, by omega⟩ ⟨2 * ow.1 + kw, by omega⟩ := by
    rw [Conv2DLayer.samplePadded_eq_of_bounds 2 0 υ ci (by omega) (by omega) (by omega) (by omega)]
    congr 1 <;> (ext; simp; omega)
  have h0 : coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 0 oh ow =
      coarsenTauLR τ_LR τ_UL oh.1 ow.1 := by
    rw [Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply]
    simp only [coarsenTriangleKernel_weight_apply, Fin.sum_univ_six, Fin.sum_univ_three, zero_add]
    norm_num
    rw [hs 0 1 1 (by decide) (by decide), hs 0 2 1 (by decide) (by decide),
      hs 0 2 2 (by decide) (by decide), hs 5 2 2 (by decide) (by decide)]
    rw [(hυ _ _).1, (hυ _ _).1, (hυ _ _).1, (hυ _ _).2.2.2.2.2]
    dsimp only [coarsenTauLR]
    push_cast
    have e3 : 2 * (ow.1 : ℤ) + 1 = (2 * (ow.1 : ℤ) + 2) - 1 := by ring
    rw [e3]
    ring
  have h1 : coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 1 oh ow =
      coarsenTauUL τ_LR τ_UL oh.1 ow.1 := by
    rw [Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply]
    simp only [coarsenTriangleKernel_weight_apply, Fin.sum_univ_six, Fin.sum_univ_three, zero_add]
    norm_num
    rw [hs 1 1 1 (by decide) (by decide), hs 1 1 2 (by decide) (by decide),
      hs 1 2 2 (by decide) (by decide), hs 2 2 2 (by decide) (by decide)]
    rw [(hυ _ _).2.1, (hυ _ _).2.1, (hυ _ _).2.1, (hυ _ _).2.2.1]
    dsimp only [coarsenTauUL]
    push_cast
    have e1 : 2 * (oh.1 : ℤ) + 1 = (2 * (oh.1 : ℤ) + 2) - 1 := by ring
    rw [e1]
    ring
  have h2 : coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 2 oh ow =
      coarsenTauLR τ_LR τ_UL (oh.1 - 1) ow.1 := by
    rw [Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply]
    simp only [coarsenTriangleKernel_weight_apply, Fin.sum_univ_six, Fin.sum_univ_three, zero_add]
    norm_num
    rw [hs 2 0 1 (by decide) (by decide), hs 2 1 1 (by decide) (by decide),
      hs 2 1 2 (by decide) (by decide), hs 5 0 2 (by decide) (by decide)]
    rw [(hυ _ _).2.2.1, (hυ _ _).2.2.1, (hυ _ _).2.2.1, (hυ _ _).2.2.2.2.2]
    dsimp only [coarsenTauLR]
    push_cast
    have e1 : 2 * ((oh.1 : ℤ) - 1) + 1 = (2 * (oh.1 : ℤ) + 0) - 1 := by ring
    have e2 : 2 * ((oh.1 : ℤ) - 1) + 2 = (2 * (oh.1 : ℤ) + 1) - 1 := by ring
    have e3 : 2 * (ow.1 : ℤ) + 1 = (2 * (ow.1 : ℤ) + 2) - 1 := by ring
    rw [e1, e2, e3]
    ring
  have h3 : coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 3 oh ow =
      coarsenTauUL τ_LR τ_UL (oh.1 - 1) (ow.1 - 1) := by
    rw [Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply]
    simp only [coarsenTriangleKernel_weight_apply, Fin.sum_univ_six, Fin.sum_univ_three, zero_add]
    norm_num
    rw [hs 3 0 0 (by decide) (by decide), hs 3 0 1 (by decide) (by decide),
      hs 3 1 1 (by decide) (by decide), hs 2 0 0 (by decide) (by decide)]
    rw [(hυ _ _).2.2.2.1, (hυ _ _).2.2.2.1, (hυ _ _).2.2.2.1, (hυ _ _).2.2.1]
    dsimp only [coarsenTauUL]
    push_cast
    have e1 : 2 * ((oh.1 : ℤ) - 1) + 1 = (2 * (oh.1 : ℤ) + 0) - 1 := by ring
    have e2 : 2 * ((oh.1 : ℤ) - 1) + 2 = (2 * (oh.1 : ℤ) + 1) - 1 := by ring
    have e3 : 2 * ((ow.1 : ℤ) - 1) + 1 = (2 * (ow.1 : ℤ) + 0) - 1 := by ring
    have e4 : 2 * ((ow.1 : ℤ) - 1) + 2 = (2 * (ow.1 : ℤ) + 1) - 1 := by ring
    rw [e1, e2, e3, e4]
    ring
  have h4 : coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 4 oh ow =
      coarsenTauLR τ_LR τ_UL (oh.1 - 1) (ow.1 - 1) := by
    rw [Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply]
    simp only [coarsenTriangleKernel_weight_apply, Fin.sum_univ_six, Fin.sum_univ_three, zero_add]
    norm_num
    rw [hs 4 0 0 (by decide) (by decide), hs 4 1 0 (by decide) (by decide),
      hs 4 1 1 (by decide) (by decide), hs 5 0 0 (by decide) (by decide)]
    rw [(hυ _ _).2.2.2.2.1, (hυ _ _).2.2.2.2.1, (hυ _ _).2.2.2.2.1, (hυ _ _).2.2.2.2.2]
    dsimp only [coarsenTauLR]
    push_cast
    have e1 : 2 * ((oh.1 : ℤ) - 1) + 1 = (2 * (oh.1 : ℤ) + 0) - 1 := by ring
    have e2 : 2 * ((oh.1 : ℤ) - 1) + 2 = (2 * (oh.1 : ℤ) + 1) - 1 := by ring
    have e3 : 2 * ((ow.1 : ℤ) - 1) + 1 = (2 * (ow.1 : ℤ) + 0) - 1 := by ring
    have e4 : 2 * ((ow.1 : ℤ) - 1) + 2 = (2 * (ow.1 : ℤ) + 1) - 1 := by ring
    rw [e1, e2, e3, e4]
    ring
  have h5 : coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ 5 oh ow =
      coarsenTauUL τ_LR τ_UL oh.1 (ow.1 - 1) := by
    rw [Conv2DLayer.eval_apply, coarsenTriangleKernel_bias_apply]
    simp only [coarsenTriangleKernel_weight_apply, Fin.sum_univ_six, Fin.sum_univ_three, zero_add]
    norm_num
    rw [hs 5 1 0 (by decide) (by decide), hs 5 1 1 (by decide) (by decide),
      hs 5 2 1 (by decide) (by decide), hs 2 2 0 (by decide) (by decide)]
    rw [(hυ _ _).2.2.2.2.2, (hυ _ _).2.2.2.2.2, (hυ _ _).2.2.2.2.2, (hυ _ _).2.2.1]
    dsimp only [coarsenTauUL]
    push_cast
    have e1 : 2 * ((ow.1 : ℤ) - 1) + 1 = (2 * (ow.1 : ℤ) + 0) - 1 := by ring
    have e2 : 2 * ((ow.1 : ℤ) - 1) + 2 = (2 * (ow.1 : ℤ) + 1) - 1 := by ring
    have e3 : 2 * (oh.1 : ℤ) + 1 = (2 * (oh.1 : ℤ) + 2) - 1 := by ring
    rw [e1, e2, e3]
    ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- `coarsenTriangleKernel.eval` preserves `IsSymmetricTriangleField`. -/
theorem isSymmetricTriangleField_coarsenTriangleKernel {n_c : ℕ}
    {υ : GridTensor 6 (2 * n_c + 1) (2 * n_c + 1)} (hυ : IsSymmetricTriangleField υ) :
    IsSymmetricTriangleField (coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ) := by
  obtain ⟨τ_LR, τ_UL, hw⟩ := hυ
  exact ⟨coarsenTauLR τ_LR τ_UL, coarsenTauUL τ_LR τ_UL, coarsenTriangleKernel_witness hw⟩

end SymmetricTriangleField

/-! ### 2. Galerkin Triangle-Field Representation and Coarsening Identity -/

section GalerkinCoarsening

/-- Zero-padded integer-lattice extension of a single-channel `n × n` grid tensor. -/
def gridExt {n : ℕ} (u : GridTensor 1 n n) (a b : ℤ) : ℝ :=
  if h : 0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < n then
    u 0 ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩
  else 0

private lemma gridExt_of_bounds {n : ℕ} (u : GridTensor 1 n n) (i j : Fin n) :
    gridExt u i.1 j.1 = u 0 i j := by
  dsimp only [gridExt]
  rw [dite_eq_left (by omega)]; simp

private lemma gridExt_neg_one_left {n : ℕ} (u : GridTensor 1 n n) (b : ℤ) :
    gridExt u (-1) b = 0 := by
  dsimp only [gridExt]; exact dite_eq_right (by omega)

private lemma gridExt_le_neg_one_left {n : ℕ} (u : GridTensor 1 n n) (a b : ℤ) (ha : a ≤ -1) :
    gridExt u a b = 0 := by
  dsimp only [gridExt]; exact dite_eq_right (by omega)

private lemma gridExt_ge_left {n : ℕ} (u : GridTensor 1 n n) (a b : ℤ) (ha : (n : ℤ) ≤ a) :
    gridExt u a b = 0 := by
  dsimp only [gridExt]; exact dite_eq_right (by omega)

private lemma gridExt_neg_one_right {n : ℕ} (u : GridTensor 1 n n) (a : ℤ) :
    gridExt u a (-1) = 0 := by
  dsimp only [gridExt]; exact dite_eq_right (by omega)

private lemma gridExt_le_neg_one_right {n : ℕ} (u : GridTensor 1 n n) (a b : ℤ) (hb : b ≤ -1) :
    gridExt u a b = 0 := by
  dsimp only [gridExt]; exact dite_eq_right (by omega)

private lemma gridExt_ge_right {n : ℕ} (u : GridTensor 1 n n) (a b : ℤ) (hb : (n : ℤ) ≤ b) :
    gridExt u a b = 0 := by
  dsimp only [gridExt]; exact dite_eq_right (by omega)

private lemma toNat_sub_one_lt {z : ℤ} {n : ℕ} (hn : 0 < n) (hz : z ≤ n) :
    (z - 1).toNat < n := by
  rcases le_or_gt 0 (z - 1) with h | h
  · exact (Int.toNat_lt h).mpr (by omega)
  · simp only [Int.toNat_of_nonpos h.le]; exact hn

private lemma toNat_min_lt (z : ℤ) {n : ℕ} (hn : 0 < n) :
    min z.toNat (n - 1) < n := by
  omega

private lemma sum_Icc_shift (n : ℕ) (f : ℤ → ℝ) (hneg : f (-1) = 0) (hhi : f (n + 1) = 0) :
    ∑ a ∈ Finset.Icc (-1 : ℤ) n, f a = ∑ a ∈ Finset.Icc (-1 : ℤ) n, f (a + 1) := by
  have h1 : Finset.Icc (-1 : ℤ) n = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem1 : (-1 : ℤ) ∉ Finset.Icc (0 : ℤ) n := by simp
  have h2 : ∑ a ∈ Finset.Icc (-1 : ℤ) n, f (a + 1) =
      ∑ x ∈ Finset.Icc (0 : ℤ) (n + 1), f x := by
    refine Finset.sum_bij (fun a _ ↦ a + 1) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro a₁ _ a₂ _ h; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx
      exact ⟨x - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro _ _; rfl
  have h3 : Finset.Icc (0 : ℤ) (n + 1) = insert ((n : ℤ) + 1) (Finset.Icc (0 : ℤ) n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem2 : ((n : ℤ) + 1) ∉ Finset.Icc (0 : ℤ) n := by simp
  rw [h2, h3, Finset.sum_insert hmem2, hhi, zero_add, h1, Finset.sum_insert hmem1, hneg, zero_add]

private lemma sum_fin_eq_Icc (n : ℕ) (f : ℤ → ℝ) (hneg : f (-1) = 0) (hhi : f n = 0) :
    (∑ i : Fin n, f i.1) = ∑ a ∈ Finset.Icc (-1 : ℤ) n, f a := by
  have h1 : Finset.Icc (-1 : ℤ) n =
      insert (-1 : ℤ) (insert (n : ℤ) (Finset.Ico (0 : ℤ) n)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hm1 : (-1 : ℤ) ∉ insert (n : ℤ) (Finset.Ico (0 : ℤ) n) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hm2 : (n : ℤ) ∉ Finset.Ico (0 : ℤ) n := by simp
  rw [h1, Finset.sum_insert hm1, Finset.sum_insert hm2, hneg, hhi, zero_add, zero_add]
  refine Finset.sum_bij (fun i _ ↦ (i.1 : ℤ)) ?_ ?_ ?_ ?_
  · intro i _; simp [Finset.mem_Ico]
  · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
  · intro x hx; simp only [Finset.mem_Ico] at hx
    exact ⟨⟨x.toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro _ _; rfl

/-- Symmetric triangle energy pairing on `GridTensor 1 n n`. -/
noncomputable def triEnergy {n : ℕ} (τ_LR τ_UL : ℤ → ℤ → ℝ) (u v : GridTensor 1 n n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
    (τ_LR a b * ((gridExt v a b - gridExt v (a + 1) b) * (gridExt u a b - gridExt u (a + 1) b) +
                 (gridExt v (a + 1) b - gridExt v (a + 1) (b + 1)) *
                   (gridExt u (a + 1) b - gridExt u (a + 1) (b + 1))) +
     τ_UL a b * ((gridExt v a b - gridExt v a (b + 1)) * (gridExt u a b - gridExt u a (b + 1)) +
                 (gridExt v a (b + 1) - gridExt v (a + 1) (b + 1)) *
                   (gridExt u a (b + 1) - gridExt u (a + 1) (b + 1))))

private lemma dotProduct_bilinearStiffnessOp_eq_triEnergy {n : ℕ}
    {υ : GridTensor 6 n n} {τ_LR τ_UL : ℤ → ℤ → ℝ}
    (hυ : ∀ (i j : Fin n),
      υ 0 i j = τ_LR i.1 j.1 ∧ υ 1 i j = τ_UL i.1 j.1 ∧ υ 2 i j = τ_LR (i.1 - 1) j.1 ∧
      υ 3 i j = τ_UL (i.1 - 1) (j.1 - 1) ∧ υ 4 i j = τ_LR (i.1 - 1) (j.1 - 1) ∧
      υ 5 i j = τ_UL i.1 (j.1 - 1))
    (u v : GridTensor 1 n n) :
    dotProduct (gridToVec v) (gridToVec (bilinearStiffnessOp (u.concat υ))) =
      triEnergy τ_LR τ_UL u v := by
  have hs (i j : Fin n) (kh kw : ℕ) :
      Conv2DLayer.samplePadded 1 1 (u.concat υ) 0 i.1 kh j.1 kw =
        gridExt u ((i.1 : ℤ) + kh - 1) ((j.1 : ℤ) + kw - 1) := by
    rw [Conv2DLayer.samplePadded_def]
    dsimp only [gridExt]
    simp only [Nat.cast_one, mul_one]
    split_ifs with h
    · exact u.concat_inl υ 0 _ _
    · rfl
  have hc (k : Fin 6) (i j : Fin n) :
      (u.concat υ) ⟨k.1 + 1, by omega⟩ i j = υ k i j := by
    have hidx : (⟨k.1 + 1, by omega⟩ : Fin 7) =
        Fin.cast (by decide : 1 + 6 = 7) (Fin.natAdd 1 k) := by
      ext; simp [Fin.natAdd]; omega
    rw [hidx]
    exact u.concat_inr υ k i j
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ i j : Fin n,
      gridToVec v (finProdFinEquiv (i, j)) *
        gridToVec (bilinearStiffnessOp (u.concat υ)) (finProdFinEquiv (i, j)) =
      (1 / 2 : ℝ) *
        (τ_LR i.1 j.1 * (gridExt v i.1 j.1 * (gridExt u i.1 j.1 - gridExt u (i.1 + 1) j.1)) +
         τ_UL i.1 j.1 * (gridExt v i.1 j.1 * (gridExt u i.1 j.1 - gridExt u i.1 (j.1 + 1))) +
         τ_LR (i.1 - 1) j.1 * (gridExt v i.1 j.1 *
           (2 * gridExt u i.1 j.1 - gridExt u i.1 (j.1 + 1) - gridExt u (i.1 - 1) j.1)) +
         τ_UL (i.1 - 1) (j.1 - 1) *
           (gridExt v i.1 j.1 * (gridExt u i.1 j.1 - gridExt u (i.1 - 1) j.1)) +
         τ_LR (i.1 - 1) (j.1 - 1) *
           (gridExt v i.1 j.1 * (gridExt u i.1 j.1 - gridExt u i.1 (j.1 - 1))) +
         τ_UL i.1 (j.1 - 1) * (gridExt v i.1 j.1 *
           (2 * gridExt u i.1 j.1 - gridExt u i.1 (j.1 - 1) - gridExt u (i.1 + 1) j.1))) := by
    intro i j
    simp only [gridToVec_apply, Equiv.symm_apply_apply]
    rw [← gridExt_of_bounds v i j, bilinearStiffnessOp_def]
    dsimp only
    have hc1 : (u.concat υ) 1 i j = υ 0 i j := hc 0 i j
    have hc2 : (u.concat υ) 2 i j = υ 1 i j := hc 1 i j
    have hc3 : (u.concat υ) 3 i j = υ 2 i j := hc 2 i j
    have hc4 : (u.concat υ) 4 i j = υ 3 i j := hc 3 i j
    have hc5 : (u.concat υ) 5 i j = υ 4 i j := hc 4 i j
    have hc6 : (u.concat υ) 6 i j = υ 5 i j := hc 5 i j
    rw [hc1, hc2, hc3, hc4, hc5, hc6,
      (hυ i j).1, (hυ i j).2.1, (hυ i j).2.2.1, (hυ i j).2.2.2.1, (hυ i j).2.2.2.2.1,
      (hυ i j).2.2.2.2.2, hs i j 1 1, hs i j 2 1, hs i j 1 2, hs i j 0 1, hs i j 1 0]
    norm_num
    ring
  simp_rw [hterm]
  have hlift : ∀ g : ℤ → ℤ → ℝ,
      (∀ a b : ℤ, gridExt v a b = 0 → g a b = 0) →
      (∑ i : Fin n, ∑ j : Fin n, g i.1 j.1) =
        ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n, g a b := by
    intro g hg0
    rw [sum_fin_eq_Icc n (fun a ↦ ∑ j : Fin n, g a j.1)
      (Finset.sum_eq_zero fun j _ ↦ hg0 (-1) j.1 (gridExt_neg_one_left v j.1))
      (Finset.sum_eq_zero fun j _ ↦ hg0 n j.1 (gridExt_ge_left v n j.1 le_rfl))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact sum_fin_eq_Icc n (g a) (hg0 a (-1) (gridExt_neg_one_right v a))
      (hg0 a n (gridExt_ge_right v a n le_rfl))
  simp_rw [← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [hlift (fun a b ↦ τ_LR a b * (gridExt v a b * (gridExt u a b - gridExt u (a + 1) b)))
        (fun a b hv ↦ by simp [hv]),
      hlift (fun a b ↦ τ_UL a b * (gridExt v a b * (gridExt u a b - gridExt u a (b + 1))))
        (fun a b hv ↦ by simp [hv]),
      hlift (fun a b ↦ τ_LR (a - 1) b * (gridExt v a b *
        (2 * gridExt u a b - gridExt u a (b + 1) - gridExt u (a - 1) b)))
        (fun a b hv ↦ by simp [hv]),
      hlift (fun a b ↦ τ_UL (a - 1) (b - 1) *
        (gridExt v a b * (gridExt u a b - gridExt u (a - 1) b)))
        (fun a b hv ↦ by simp [hv]),
      hlift (fun a b ↦ τ_LR (a - 1) (b - 1) *
        (gridExt v a b * (gridExt u a b - gridExt u a (b - 1))))
        (fun a b hv ↦ by simp [hv]),
      hlift (fun a b ↦ τ_UL a (b - 1) * (gridExt v a b *
        (2 * gridExt u a b - gridExt u a (b - 1) - gridExt u (a + 1) b)))
        (fun a b hv ↦ by simp [hv])]
  have hs3 : ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
      τ_LR (a - 1) b * (gridExt v a b *
        (2 * gridExt u a b - gridExt u a (b + 1) - gridExt u (a - 1) b)) =
      ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
        τ_LR a b * (gridExt v (a + 1) b *
          (2 * gridExt u (a + 1) b - gridExt u (a + 1) (b + 1) - gridExt u a b)) := by
    rw [sum_Icc_shift n _
      (Finset.sum_eq_zero fun b _ ↦ by simp [gridExt_neg_one_left])
      (Finset.sum_eq_zero fun b _ ↦ by
        simp [gridExt_ge_left v ((n : ℤ) + 1) b (by omega)])]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : a + 1 - 1 = a := by ring
    rw [ha]
  have hs4 : ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
      τ_UL (a - 1) (b - 1) * (gridExt v a b * (gridExt u a b - gridExt u (a - 1) b)) =
      ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
        τ_UL a b * (gridExt v (a + 1) (b + 1) *
          (gridExt u (a + 1) (b + 1) - gridExt u a (b + 1))) := by
    rw [sum_Icc_shift n _
      (Finset.sum_eq_zero fun b _ ↦ by simp [gridExt_neg_one_left])
      (Finset.sum_eq_zero fun b _ ↦ by
        simp [gridExt_ge_left v ((n : ℤ) + 1) b (by omega)])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_Icc_shift n _ (by simp [gridExt_neg_one_right])
      (by simp [gridExt_ge_right v (a + 1) ((n : ℤ) + 1) (by omega)])]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : a + 1 - 1 = a := by ring
    have hb : b + 1 - 1 = b := by ring
    rw [ha, hb]
  have hs5 : ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
      τ_LR (a - 1) (b - 1) * (gridExt v a b * (gridExt u a b - gridExt u a (b - 1))) =
      ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
        τ_LR a b * (gridExt v (a + 1) (b + 1) *
          (gridExt u (a + 1) (b + 1) - gridExt u (a + 1) b)) := by
    rw [sum_Icc_shift n _
      (Finset.sum_eq_zero fun b _ ↦ by simp [gridExt_neg_one_left])
      (Finset.sum_eq_zero fun b _ ↦ by
        simp [gridExt_ge_left v ((n : ℤ) + 1) b (by omega)])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_Icc_shift n _ (by simp [gridExt_neg_one_right])
      (by simp [gridExt_ge_right v (a + 1) ((n : ℤ) + 1) (by omega)])]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : a + 1 - 1 = a := by ring
    have hb : b + 1 - 1 = b := by ring
    rw [ha, hb]
  have hs6 : ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
      τ_UL a (b - 1) * (gridExt v a b *
        (2 * gridExt u a b - gridExt u a (b - 1) - gridExt u (a + 1) b)) =
      ∑ a ∈ Finset.Icc (-1 : ℤ) n, ∑ b ∈ Finset.Icc (-1 : ℤ) n,
        τ_UL a b * (gridExt v a (b + 1) *
          (2 * gridExt u a (b + 1) - gridExt u a b - gridExt u (a + 1) (b + 1))) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_Icc_shift n _ (by simp [gridExt_neg_one_right])
      (by simp [gridExt_ge_right v a ((n : ℤ) + 1) (by omega)])]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : b + 1 - 1 = b := by ring
    rw [hb]
  rw [hs3, hs4, hs5, hs6, triEnergy]
  congr 1
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma kuhnProlongationMatrix_eq_zero_of_not_box {n_c : ℕ}
    (j : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (i : Fin (n_c * n_c))
    (hnot : ¬ (|(kuhnOffset n_c j i).1| ≤ 1 ∧ |(kuhnOffset n_c j i).2| ≤ 1 ∧
        |(kuhnOffset n_c j i).1 - (kuhnOffset n_c j i).2| ≤ 1)) :
    kuhnProlongationMatrix n_c j i = 0 := by
  rw [kuhnProlongationMatrix_eq_of_offsets]
  have hne0 : kuhnOffset n_c j i ≠ (0, 0) := by
    intro h0
    apply hnot
    rw [h0]
    norm_num
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

private lemma sum_kuhnProlongation_mul_eq_sum_subset {n_c : ℕ} (u_c : GridTensor 1 n_c n_c)
    (idx_f : Fin ((2 * n_c + 1) * (2 * n_c + 1))) (S : Finset (Fin (n_c * n_c)))
    (hmem : ∀ i : Fin (n_c * n_c),
      |(kuhnOffset n_c idx_f i).1| ≤ 1 → |(kuhnOffset n_c idx_f i).2| ≤ 1 →
      |(kuhnOffset n_c idx_f i).1 - (kuhnOffset n_c idx_f i).2| ≤ 1 → i ∈ S) :
    (∑ i : Fin (n_c * n_c), kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) =
      ∑ i ∈ S, kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i := by
  refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
  have hP0 : kuhnProlongationMatrix n_c idx_f i = 0 :=
    kuhnProlongationMatrix_eq_zero_of_not_box idx_f i
      (fun hbox ↦ hi (hmem i hbox.1 hbox.2.1 hbox.2.2))
  rw [hP0, zero_mul]

private lemma gridExt_prolongate_odd_odd {n_c : ℕ} (u_c : GridTensor 1 n_c n_c) (a b : ℤ) :
    gridExt (vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec u_c)) (2 * a + 1) (2 * b + 1) =
      gridExt u_c a b := by
  dsimp only [gridExt]
  split_ifs with hf hc
  · rw [vecToGrid_apply, mulVec, dotProduct]
    let p₀ : Fin n_c × Fin n_c := (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
    rw [Finset.sum_eq_single (finProdFinEquiv p₀)]
    · have hP : kuhnProlongationMatrix n_c
          (finProdFinEquiv (⟨(2 * a + 1).toNat, by omega⟩, ⟨(2 * b + 1).toNat, by omega⟩))
          (finProdFinEquiv p₀) = 1 := by
        rw [kuhnProlongationMatrix_eq_of_offsets]
        have hoff : kuhnOffset n_c
            (finProdFinEquiv (⟨(2 * a + 1).toNat, by omega⟩, ⟨(2 * b + 1).toNat, by omega⟩))
            (finProdFinEquiv p₀) = (0, 0) := by
          rw [kuhnOffset_def]
          simp only [Equiv.symm_apply_apply, p₀]
          ext <;> simp <;> omega
        rw [hoff]
        simp
      rw [hP, one_mul, gridToVec_apply, Equiv.symm_apply_apply]
    · intro i _ hne
      have hP0 : kuhnProlongationMatrix n_c
          (finProdFinEquiv
            (⟨(2 * a + 1).toNat, by omega⟩, ⟨(2 * b + 1).toNat, by omega⟩)) i = 0 := by
        refine kuhnProlongationMatrix_eq_zero_of_not_box _ i ?_
        rw [kuhnOffset_def]
        simp only [Equiv.symm_apply_apply]
        rintro ⟨h1, h2, _⟩
        rw [abs_le] at h1 h2
        apply hne
        apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        exact Prod.ext (Fin.ext (by dsimp [p₀]; omega)) (Fin.ext (by dsimp [p₀]; omega))
      rw [hP0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · exfalso; omega
  · exfalso; omega
  · rfl

private lemma gridExt_prolongate_even_odd {n_c : ℕ} (u_c : GridTensor 1 n_c n_c) (a b : ℤ) :
    gridExt (vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec u_c)) (2 * a) (2 * b + 1) =
      (gridExt u_c (a - 1) b + gridExt u_c a b) / 2 := by
  by_cases hn0 : n_c = 0
  · subst hn0
    dsimp only [gridExt]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    ring
  have hn_pos : 0 < n_c := Nat.pos_of_ne_zero hn0
  by_cases hb : 0 ≤ b ∧ b < n_c
  · by_cases ha : 0 ≤ a ∧ a ≤ n_c
    · have hf_in : 0 ≤ 2 * a ∧ 2 * a < (2 * n_c + 1 : ℕ) ∧
          0 ≤ 2 * b + 1 ∧ 2 * b + 1 < (2 * n_c + 1 : ℕ) := by omega
      dsimp only [gridExt]
      rw [dite_eq_left hf_in, vecToGrid_apply, mulVec, dotProduct]
      let pL : Fin n_c × Fin n_c :=
        (⟨(a - 1).toNat, toNat_sub_one_lt hn_pos (by omega)⟩, ⟨b.toNat, by omega⟩)
      let pR : Fin n_c × Fin n_c :=
        (⟨min a.toNat (n_c - 1), toNat_min_lt a hn_pos⟩, ⟨b.toNat, by omega⟩)
      let idx_f : Fin ((2 * n_c + 1) * (2 * n_c + 1)) :=
        finProdFinEquiv (⟨(2 * a).toNat, by omega⟩, ⟨(2 * b + 1).toNat, by omega⟩)
      let S : Finset (Fin (n_c * n_c)) :=
        (if 0 < a then {finProdFinEquiv pL} else ∅) ∪
        (if a < n_c then {finProdFinEquiv pR} else ∅)
      rw [sum_kuhnProlongation_mul_eq_sum_subset u_c idx_f S (fun i h1 h2 _ ↦ by
        rw [kuhnOffset_def] at h1 h2
        simp only [idx_f, Equiv.symm_apply_apply, abs_le] at h1 h2
        rw [Finset.mem_union]
        by_cases hL : (finProdFinEquiv.symm i).1.1 + 1 = a
        · left
          rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.mem_singleton]
          exact finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext (by dsimp [pL]; omega)) (Fin.ext (by dsimp [pL]; omega)))
        · right
          rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.mem_singleton]
          exact finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext (by dsimp [pR]; omega)) (Fin.ext (by dsimp [pR]; omega))))]
      have htermL : (if hL : 0 ≤ a - 1 ∧ a - 1 < (n_c : ℤ) ∧ 0 ≤ b ∧ b < (n_c : ℤ) then
            u_c 0 ⟨(a - 1).toNat, by omega⟩ ⟨b.toNat, by omega⟩ else 0) =
          ∑ i ∈ (if 0 < a then {finProdFinEquiv pL} else ∅),
            2 * (kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) := by
        split_ifs with hL1 hL2
        · simp only [Finset.sum_singleton]
          have hP : kuhnProlongationMatrix n_c idx_f (finProdFinEquiv pL) = 1 / 2 := by
            rw [kuhnProlongationMatrix_eq_of_offsets, kuhnOffset_def]
            simp only [idx_f, Equiv.symm_apply_apply, pL]
            have hne0 : (((2 * a).toNat : ℤ) - (2 * ((a - 1).toNat : ℤ) + 1),
                ((2 * b + 1).toNat : ℤ) - (2 * (b.toNat : ℤ) + 1)) ≠ (0, 0) := by
              intro h; have := congrArg Prod.fst h
              simp only [Int.toNat_of_nonneg (by omega : 0 ≤ 2 * a),
                Int.toNat_of_nonneg (by omega : 0 ≤ a - 1)] at this
              omega
            split_ifs with h0 hbox
            · exact absurd h0 hne0
            · rfl
            · exfalso; apply hbox
              simp only [abs_le]
              omega
          rw [hP, gridToVec_apply, Equiv.symm_apply_apply]
          ring
        · exfalso; omega
        · exfalso; omega
        · simp
      have htermR : (if hR : 0 ≤ a ∧ a < (n_c : ℤ) ∧ 0 ≤ b ∧ b < (n_c : ℤ) then
            u_c 0 ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ else 0) =
          ∑ i ∈ (if a < n_c then {finProdFinEquiv pR} else ∅),
            2 * (kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) := by
        split_ifs with hR1 hR2
        · simp only [Finset.sum_singleton]
          have hP : kuhnProlongationMatrix n_c idx_f (finProdFinEquiv pR) = 1 / 2 := by
            rw [kuhnProlongationMatrix_eq_of_offsets, kuhnOffset_def]
            simp only [idx_f, Equiv.symm_apply_apply, pR]
            have hne0 : (((2 * a).toNat : ℤ) - (2 * ((min a.toNat (n_c - 1) : ℕ) : ℤ) + 1),
                ((2 * b + 1).toNat : ℤ) - (2 * (b.toNat : ℤ) + 1)) ≠ (0, 0) := by
              intro h; have := congrArg Prod.fst h; omega
            split_ifs with h0 hbox
            · exact absurd h0 hne0
            · rfl
            · exfalso; apply hbox
              simp only [abs_le]
              omega
          rw [hP, gridToVec_apply, Equiv.symm_apply_apply]
          have hpR1 : pR.1 = ⟨a.toNat, by omega⟩ := Fin.ext (by dsimp [pR]; omega)
          rw [hpR1]
          ring
        · exfalso; omega
        · exfalso; omega
        · simp
      have hdisj : Disjoint (if 0 < a then ({finProdFinEquiv pL} : Finset _) else ∅)
          (if a < n_c then ({finProdFinEquiv pR} : Finset _) else ∅) := by
        split_ifs with hL hR <;> simp only [Finset.disjoint_singleton, Finset.disjoint_empty_left,
          Finset.disjoint_empty_right, ne_eq]
        intro h
        have hp := finProdFinEquiv.injective h
        have hf1 := congrArg (fun p ↦ p.1.1) hp
        dsimp [pL, pR] at hf1
        omega
      rw [htermL, htermR, ← Finset.sum_union hdisj, ← Finset.mul_sum]
      ring
    · dsimp only [gridExt]
      rw [dite_eq_right, dite_eq_right, dite_eq_right]
      · ring
      all_goals omega
  · dsimp only [gridExt]
    rw [dite_eq_right, dite_eq_right, dite_eq_right]
    · ring
    all_goals omega

private lemma gridExt_prolongate_odd_even {n_c : ℕ} (u_c : GridTensor 1 n_c n_c) (a b : ℤ) :
    gridExt (vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec u_c)) (2 * a + 1) (2 * b) =
      (gridExt u_c a (b - 1) + gridExt u_c a b) / 2 := by
  by_cases hn0 : n_c = 0
  · subst hn0
    dsimp only [gridExt]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    ring
  have hn_pos : 0 < n_c := Nat.pos_of_ne_zero hn0
  by_cases ha : 0 ≤ a ∧ a < n_c
  · by_cases hb : 0 ≤ b ∧ b ≤ n_c
    · have hf_in : 0 ≤ 2 * a + 1 ∧ 2 * a + 1 < (2 * n_c + 1 : ℕ) ∧
          0 ≤ 2 * b ∧ 2 * b < (2 * n_c + 1 : ℕ) := by omega
      dsimp only [gridExt]
      rw [dite_eq_left hf_in, vecToGrid_apply, mulVec, dotProduct]
      let pD : Fin n_c × Fin n_c :=
        (⟨a.toNat, by omega⟩, ⟨(b - 1).toNat, toNat_sub_one_lt hn_pos (by omega)⟩)
      let pU : Fin n_c × Fin n_c :=
        (⟨a.toNat, by omega⟩, ⟨min b.toNat (n_c - 1), toNat_min_lt b hn_pos⟩)
      let idx_f : Fin ((2 * n_c + 1) * (2 * n_c + 1)) :=
        finProdFinEquiv (⟨(2 * a + 1).toNat, by omega⟩, ⟨(2 * b).toNat, by omega⟩)
      let S : Finset (Fin (n_c * n_c)) :=
        (if 0 < b then {finProdFinEquiv pD} else ∅) ∪
        (if b < n_c then {finProdFinEquiv pU} else ∅)
      rw [sum_kuhnProlongation_mul_eq_sum_subset u_c idx_f S (fun i h1 h2 _ ↦ by
        rw [kuhnOffset_def] at h1 h2
        simp only [idx_f, Equiv.symm_apply_apply, abs_le] at h1 h2
        rw [Finset.mem_union]
        by_cases hD : (finProdFinEquiv.symm i).2.1 + 1 = b
        · left
          rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.mem_singleton]
          exact finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext (by dsimp [pD]; omega)) (Fin.ext (by dsimp [pD]; omega)))
        · right
          rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.mem_singleton]
          exact finProdFinEquiv.symm.injective (by
            rw [Equiv.symm_apply_apply]
            exact Prod.ext (Fin.ext (by dsimp [pU]; omega)) (Fin.ext (by dsimp [pU]; omega))))]
      have htermD : (if hD : 0 ≤ a ∧ a < (n_c : ℤ) ∧ 0 ≤ b - 1 ∧ b - 1 < (n_c : ℤ) then
            u_c 0 ⟨a.toNat, by omega⟩ ⟨(b - 1).toNat, by omega⟩ else 0) =
          ∑ i ∈ (if 0 < b then {finProdFinEquiv pD} else ∅),
            2 * (kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) := by
        split_ifs with hD1 hD2
        · simp only [Finset.sum_singleton]
          have hP : kuhnProlongationMatrix n_c idx_f (finProdFinEquiv pD) = 1 / 2 := by
            rw [kuhnProlongationMatrix_eq_of_offsets, kuhnOffset_def]
            simp only [idx_f, Equiv.symm_apply_apply, pD]
            have hne0 : (((2 * a + 1).toNat : ℤ) - (2 * (a.toNat : ℤ) + 1),
                ((2 * b).toNat : ℤ) - (2 * ((b - 1).toNat : ℤ) + 1)) ≠ (0, 0) := by
              intro h; have := congrArg Prod.snd h
              simp only [Int.toNat_of_nonneg (by omega : 0 ≤ 2 * b),
                Int.toNat_of_nonneg (by omega : 0 ≤ b - 1)] at this
              omega
            split_ifs with h0 hbox
            · exact absurd h0 hne0
            · rfl
            · exfalso; apply hbox
              simp only [abs_le]
              omega
          rw [hP, gridToVec_apply, Equiv.symm_apply_apply]
          ring
        · exfalso; omega
        · exfalso; omega
        · simp
      have htermU : (if hU : 0 ≤ a ∧ a < (n_c : ℤ) ∧ 0 ≤ b ∧ b < (n_c : ℤ) then
            u_c 0 ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ else 0) =
          ∑ i ∈ (if b < n_c then {finProdFinEquiv pU} else ∅),
            2 * (kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) := by
        split_ifs with hU1 hU2
        · simp only [Finset.sum_singleton]
          have hP : kuhnProlongationMatrix n_c idx_f (finProdFinEquiv pU) = 1 / 2 := by
            rw [kuhnProlongationMatrix_eq_of_offsets, kuhnOffset_def]
            simp only [idx_f, Equiv.symm_apply_apply, pU]
            have hne0 : (((2 * a + 1).toNat : ℤ) - (2 * (a.toNat : ℤ) + 1),
                ((2 * b).toNat : ℤ) - (2 * ((min b.toNat (n_c - 1) : ℕ) : ℤ) + 1)) ≠ (0, 0) := by
              intro h; have := congrArg Prod.snd h; omega
            split_ifs with h0 hbox
            · exact absurd h0 hne0
            · rfl
            · exfalso; apply hbox
              simp only [abs_le]
              omega
          rw [hP, gridToVec_apply, Equiv.symm_apply_apply]
          have hpU2 : pU.2 = ⟨b.toNat, by omega⟩ := Fin.ext (by dsimp [pU]; omega)
          rw [hpU2]
          ring
        · exfalso; omega
        · exfalso; omega
        · simp
      have hdisj : Disjoint (if 0 < b then ({finProdFinEquiv pD} : Finset _) else ∅)
          (if b < n_c then ({finProdFinEquiv pU} : Finset _) else ∅) := by
        split_ifs with hD hU <;> simp only [Finset.disjoint_singleton, Finset.disjoint_empty_left,
          Finset.disjoint_empty_right, ne_eq]
        intro h
        have hp := finProdFinEquiv.injective h
        have hf2 := congrArg (fun p ↦ p.2.1) hp
        dsimp [pD, pU] at hf2
        omega
      rw [htermD, htermU, ← Finset.sum_union hdisj, ← Finset.mul_sum]
      ring
    · dsimp only [gridExt]
      rw [dite_eq_right, dite_eq_right, dite_eq_right]
      · ring
      all_goals omega
  · dsimp only [gridExt]
    rw [dite_eq_right, dite_eq_right, dite_eq_right]
    · ring
    all_goals omega

private lemma gridExt_prolongate_even_even {n_c : ℕ} (u_c : GridTensor 1 n_c n_c) (a b : ℤ) :
    gridExt (vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec u_c)) (2 * a) (2 * b) =
      (gridExt u_c (a - 1) (b - 1) + gridExt u_c a b) / 2 := by
  by_cases hn0 : n_c = 0
  · subst hn0
    have hzero_ext : ∀ (u : GridTensor 1 0 0) (x y : ℤ), gridExt u x y = 0 := by
      intro u x y; dsimp only [gridExt]; exact dite_eq_right (by omega)
    rw [hzero_ext u_c, hzero_ext u_c]
    dsimp only [gridExt]
    split_ifs
    · rw [vecToGrid_apply, mulVec, dotProduct]; simp
    · ring
  have hn_pos : 0 < n_c := Nat.pos_of_ne_zero hn0
  by_cases hab : 0 ≤ a ∧ a ≤ n_c ∧ 0 ≤ b ∧ b ≤ n_c
  · have hf_in : 0 ≤ 2 * a ∧ 2 * a < (2 * n_c + 1 : ℕ) ∧
        0 ≤ 2 * b ∧ 2 * b < (2 * n_c + 1 : ℕ) := by omega
    dsimp only [gridExt]
    rw [dite_eq_left hf_in, vecToGrid_apply, mulVec, dotProduct]
    let pSW : Fin n_c × Fin n_c :=
      (⟨(a - 1).toNat, toNat_sub_one_lt hn_pos (by omega)⟩,
       ⟨(b - 1).toNat, toNat_sub_one_lt hn_pos (by omega)⟩)
    let pNE : Fin n_c × Fin n_c :=
      (⟨min a.toNat (n_c - 1), toNat_min_lt a hn_pos⟩,
       ⟨min b.toNat (n_c - 1), toNat_min_lt b hn_pos⟩)
    let idx_f : Fin ((2 * n_c + 1) * (2 * n_c + 1)) :=
      finProdFinEquiv (⟨(2 * a).toNat, by omega⟩, ⟨(2 * b).toNat, by omega⟩)
    let S : Finset (Fin (n_c * n_c)) :=
      (if 0 < a ∧ 0 < b then {finProdFinEquiv pSW} else ∅) ∪
      (if a < n_c ∧ b < n_c then {finProdFinEquiv pNE} else ∅)
    rw [sum_kuhnProlongation_mul_eq_sum_subset u_c idx_f S (fun i h1 h2 h3 ↦ by
      rw [kuhnOffset_def] at h1 h2 h3
      simp only [idx_f, Equiv.symm_apply_apply, abs_le] at h1 h2 h3
      rw [Finset.mem_union]
      by_cases hSW : (finProdFinEquiv.symm i).1.1 + 1 = a
      · left
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.mem_singleton]
        exact finProdFinEquiv.symm.injective (by
          rw [Equiv.symm_apply_apply]
          exact Prod.ext (Fin.ext (by dsimp [pSW]; omega)) (Fin.ext (by dsimp [pSW]; omega)))
      · right
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Finset.mem_singleton]
        exact finProdFinEquiv.symm.injective (by
          rw [Equiv.symm_apply_apply]
          exact Prod.ext (Fin.ext (by dsimp [pNE]; omega)) (Fin.ext (by dsimp [pNE]; omega))))]
    have htermSW : (if hSW : 0 ≤ a - 1 ∧ a - 1 < (n_c : ℤ) ∧ 0 ≤ b - 1 ∧ b - 1 < (n_c : ℤ) then
          u_c 0 ⟨(a - 1).toNat, by omega⟩ ⟨(b - 1).toNat, by omega⟩ else 0) =
        ∑ i ∈ (if 0 < a ∧ 0 < b then {finProdFinEquiv pSW} else ∅),
          2 * (kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) := by
      split_ifs with hSW1 hSW2
      · simp only [Finset.sum_singleton]
        have hP : kuhnProlongationMatrix n_c idx_f (finProdFinEquiv pSW) = 1 / 2 := by
          rw [kuhnProlongationMatrix_eq_of_offsets, kuhnOffset_def]
          simp only [idx_f, Equiv.symm_apply_apply, pSW]
          have hne0 : (((2 * a).toNat : ℤ) - (2 * ((a - 1).toNat : ℤ) + 1),
              ((2 * b).toNat : ℤ) - (2 * ((b - 1).toNat : ℤ) + 1)) ≠ (0, 0) := by
            intro h; have := congrArg Prod.fst h
            simp only [Int.toNat_of_nonneg (by omega : 0 ≤ 2 * a),
              Int.toNat_of_nonneg (by omega : 0 ≤ a - 1)] at this
            omega
          split_ifs with h0 hbox
          · exact absurd h0 hne0
          · rfl
          · exfalso; apply hbox
            simp only [abs_le]
            omega
        rw [hP, gridToVec_apply, Equiv.symm_apply_apply]
        ring
      · exfalso; omega
      · exfalso; omega
      · simp
    have htermNE : (if hNE : 0 ≤ a ∧ a < (n_c : ℤ) ∧ 0 ≤ b ∧ b < (n_c : ℤ) then
          u_c 0 ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ else 0) =
        ∑ i ∈ (if a < n_c ∧ b < n_c then {finProdFinEquiv pNE} else ∅),
          2 * (kuhnProlongationMatrix n_c idx_f i * gridToVec u_c i) := by
      split_ifs with hNE1 hNE2
      · simp only [Finset.sum_singleton]
        have hP : kuhnProlongationMatrix n_c idx_f (finProdFinEquiv pNE) = 1 / 2 := by
          rw [kuhnProlongationMatrix_eq_of_offsets, kuhnOffset_def]
          simp only [idx_f, Equiv.symm_apply_apply, pNE]
          have hne0 : (((2 * a).toNat : ℤ) - (2 * ((min a.toNat (n_c - 1) : ℕ) : ℤ) + 1),
              ((2 * b).toNat : ℤ) - (2 * ((min b.toNat (n_c - 1) : ℕ) : ℤ) + 1)) ≠ (0, 0) := by
            intro h; have := congrArg Prod.fst h; omega
          split_ifs with h0 hbox
          · exact absurd h0 hne0
          · rfl
          · exfalso; apply hbox
            simp only [abs_le]
            omega
        rw [hP, gridToVec_apply, Equiv.symm_apply_apply]
        have hpNE1 : pNE.1 = ⟨a.toNat, by omega⟩ := Fin.ext (by dsimp [pNE]; omega)
        have hpNE2 : pNE.2 = ⟨b.toNat, by omega⟩ := Fin.ext (by dsimp [pNE]; omega)
        rw [hpNE1, hpNE2]
        ring
      · exfalso; omega
      · exfalso; omega
      · simp
    have hdisj : Disjoint (if 0 < a ∧ 0 < b then ({finProdFinEquiv pSW} : Finset _) else ∅)
        (if a < n_c ∧ b < n_c then ({finProdFinEquiv pNE} : Finset _) else ∅) := by
      split_ifs with hSW hNE <;> simp only [Finset.disjoint_singleton, Finset.disjoint_empty_left,
        Finset.disjoint_empty_right, ne_eq]
      intro h
      have hp := finProdFinEquiv.injective h
      have hf1 := congrArg (fun p ↦ p.1.1) hp
      dsimp [pSW, pNE] at hf1
      omega
    rw [htermSW, htermNE, ← Finset.sum_union hdisj, ← Finset.mul_sum]
    ring
  · dsimp only [gridExt]
    rw [dite_eq_right, dite_eq_right, dite_eq_right]
    · ring
    all_goals omega

private lemma sum_Icc_dyadic_pairs (n_c : ℕ) (f : ℤ → ℝ) (hm2 : f (-2) = 0) :
    ∑ a ∈ Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ), f a =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, (f (2 * k) + f (2 * k + 1)) := by
  have h1 : Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ) =
      insert (-1 : ℤ) (Finset.Icc (0 : ℤ) (2 * n_c + 1 : ℕ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hm1_not : (-1 : ℤ) ∉ Finset.Icc (0 : ℤ) (2 * n_c + 1 : ℕ) := by simp
  have h2 : Finset.Icc (-1 : ℤ) n_c = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) n_c) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hm1_not2 : (-1 : ℤ) ∉ Finset.Icc (0 : ℤ) n_c := by simp
  rw [h1, Finset.sum_insert hm1_not, h2, Finset.sum_insert hm1_not2]
  have e2 : 2 * (-1 : ℤ) = -2 := by ring
  have e1 : 2 * (-1 : ℤ) + 1 = -1 := by ring
  rw [e1, e2, hm2, zero_add]
  congr 1
  have hunion : Finset.Icc (0 : ℤ) (2 * n_c + 1 : ℕ) =
      (Finset.Icc (0 : ℤ) n_c).image (fun k ↦ 2 * k) ∪
      (Finset.Icc (0 : ℤ) n_c).image (fun k ↦ 2 * k + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; exact ⟨k, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨k, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.Icc (0 : ℤ) n_c).image (fun k ↦ 2 * k))
      ((Finset.Icc (0 : ℤ) n_c).image (fun k ↦ 2 * k + 1)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨k₁, _, rfl⟩ ⟨k₂, _, h⟩
    omega
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image (by intro k₁ _ k₂ _ h; dsimp only at h; omega),
    Finset.sum_image (by intro k₁ _ k₂ _ h; dsimp only at h; omega),
    Finset.sum_add_distrib]

private lemma triEnergy_prolongate {n_c : ℕ} (τ_LR τ_UL : ℤ → ℤ → ℝ)
    (u_c v_c : GridTensor 1 n_c n_c) :
    triEnergy τ_LR τ_UL
        (vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec u_c))
        (vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec v_c)) =
      triEnergy (coarsenTauLR τ_LR τ_UL) (coarsenTauUL τ_LR τ_UL) u_c v_c := by
  let u_f := vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec u_c)
  let v_f := vecToGrid (kuhnProlongationMatrix n_c *ᵥ gridToVec v_c)
  let cell (a b : ℤ) : ℝ :=
    τ_LR a b *
      ((gridExt v_f a b - gridExt v_f (a + 1) b) * (gridExt u_f a b - gridExt u_f (a + 1) b) +
       (gridExt v_f (a + 1) b - gridExt v_f (a + 1) (b + 1)) *
         (gridExt u_f (a + 1) b - gridExt u_f (a + 1) (b + 1))) +
    τ_UL a b *
      ((gridExt v_f a b - gridExt v_f a (b + 1)) * (gridExt u_f a b - gridExt u_f a (b + 1)) +
       (gridExt v_f a (b + 1) - gridExt v_f (a + 1) (b + 1)) *
         (gridExt u_f a (b + 1) - gridExt u_f (a + 1) (b + 1)))
  have hcell_lo_a : ∀ (a : ℤ) (b : ℤ), a ≤ -2 → cell a b = 0 := fun a b ha ↦ by
    dsimp only [cell]
    rw [gridExt_le_neg_one_left v_f a b (by omega),
      gridExt_le_neg_one_left v_f (a + 1) b (by omega),
      gridExt_le_neg_one_left v_f (a + 1) (b + 1) (by omega),
      gridExt_le_neg_one_left v_f a (b + 1) (by omega),
      gridExt_le_neg_one_left u_f a b (by omega),
      gridExt_le_neg_one_left u_f (a + 1) b (by omega),
      gridExt_le_neg_one_left u_f (a + 1) (b + 1) (by omega),
      gridExt_le_neg_one_left u_f a (b + 1) (by omega)]
    ring
  have hcell_lo_b : ∀ (a b : ℤ), b ≤ -2 → cell a b = 0 := fun a b hb ↦ by
    dsimp only [cell]
    rw [gridExt_le_neg_one_right v_f a b (by omega),
      gridExt_le_neg_one_right v_f (a + 1) b (by omega),
      gridExt_le_neg_one_right v_f (a + 1) (b + 1) (by omega),
      gridExt_le_neg_one_right v_f a (b + 1) (by omega),
      gridExt_le_neg_one_right u_f a b (by omega),
      gridExt_le_neg_one_right u_f (a + 1) b (by omega),
      gridExt_le_neg_one_right u_f (a + 1) (b + 1) (by omega),
      gridExt_le_neg_one_right u_f a (b + 1) (by omega)]
    ring
  change (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ),
      ∑ b ∈ Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ), cell a b = _
  rw [sum_Icc_dyadic_pairs n_c (fun a ↦ ∑ b ∈ Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ), cell a b)
    (Finset.sum_eq_zero fun b _ ↦ hcell_lo_a (-2) b le_rfl)]
  have hinner : ∀ k ∈ Finset.Icc (-1 : ℤ) n_c,
      (∑ b ∈ Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ), cell (2 * k) b) +
      (∑ b ∈ Finset.Icc (-1 : ℤ) (2 * n_c + 1 : ℕ), cell (2 * k + 1) b) =
      ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        (cell (2 * k) (2 * m) + cell (2 * k) (2 * m + 1) +
         cell (2 * k + 1) (2 * m) + cell (2 * k + 1) (2 * m + 1)) := by
    intro k _
    rw [sum_Icc_dyadic_pairs n_c (cell (2 * k)) (hcell_lo_b (2 * k) (-2) le_rfl),
        sum_Icc_dyadic_pairs n_c (cell (2 * k + 1)) (hcell_lo_b (2 * k + 1) (-2) le_rfl),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Finset.sum_congr rfl hinner]
  have huf_00 (k m : ℤ) : gridExt u_f (2 * k) (2 * m) =
      (gridExt u_c (k - 1) (m - 1) + gridExt u_c k m) / 2 :=
    gridExt_prolongate_even_even u_c k m
  have huf_10 (k m : ℤ) : gridExt u_f (2 * k + 1) (2 * m) =
      (gridExt u_c k (m - 1) + gridExt u_c k m) / 2 :=
    gridExt_prolongate_odd_even u_c k m
  have huf_01 (k m : ℤ) : gridExt u_f (2 * k) (2 * m + 1) =
      (gridExt u_c (k - 1) m + gridExt u_c k m) / 2 :=
    gridExt_prolongate_even_odd u_c k m
  have huf_11 (k m : ℤ) : gridExt u_f (2 * k + 1) (2 * m + 1) = gridExt u_c k m :=
    gridExt_prolongate_odd_odd u_c k m
  have huf_20 (k m : ℤ) : gridExt u_f (2 * k + 2) (2 * m) =
      (gridExt u_c k (m - 1) + gridExt u_c (k + 1) m) / 2 := by
    have e : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [e, gridExt_prolongate_even_even]; ring_nf
  have huf_21 (k m : ℤ) : gridExt u_f (2 * k + 2) (2 * m + 1) =
      (gridExt u_c k m + gridExt u_c (k + 1) m) / 2 := by
    have e : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [e, gridExt_prolongate_even_odd]; ring_nf
  have huf_02 (k m : ℤ) : gridExt u_f (2 * k) (2 * m + 2) =
      (gridExt u_c (k - 1) m + gridExt u_c k (m + 1)) / 2 := by
    have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, gridExt_prolongate_even_even]; ring_nf
  have huf_12 (k m : ℤ) : gridExt u_f (2 * k + 1) (2 * m + 2) =
      (gridExt u_c k m + gridExt u_c k (m + 1)) / 2 := by
    have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, gridExt_prolongate_odd_even]; ring_nf
  have huf_22 (k m : ℤ) : gridExt u_f (2 * k + 2) (2 * m + 2) =
      (gridExt u_c k m + gridExt u_c (k + 1) (m + 1)) / 2 := by
    have e1 : 2 * k + 2 = 2 * (k + 1) := by ring
    have e2 : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e1, e2, gridExt_prolongate_even_even]; ring_nf
  have hvf_00 (k m : ℤ) : gridExt v_f (2 * k) (2 * m) =
      (gridExt v_c (k - 1) (m - 1) + gridExt v_c k m) / 2 :=
    gridExt_prolongate_even_even v_c k m
  have hvf_10 (k m : ℤ) : gridExt v_f (2 * k + 1) (2 * m) =
      (gridExt v_c k (m - 1) + gridExt v_c k m) / 2 :=
    gridExt_prolongate_odd_even v_c k m
  have hvf_01 (k m : ℤ) : gridExt v_f (2 * k) (2 * m + 1) =
      (gridExt v_c (k - 1) m + gridExt v_c k m) / 2 :=
    gridExt_prolongate_even_odd v_c k m
  have hvf_11 (k m : ℤ) : gridExt v_f (2 * k + 1) (2 * m + 1) = gridExt v_c k m :=
    gridExt_prolongate_odd_odd v_c k m
  have hvf_20 (k m : ℤ) : gridExt v_f (2 * k + 2) (2 * m) =
      (gridExt v_c k (m - 1) + gridExt v_c (k + 1) m) / 2 := by
    have e : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [e, gridExt_prolongate_even_even]; ring_nf
  have hvf_21 (k m : ℤ) : gridExt v_f (2 * k + 2) (2 * m + 1) =
      (gridExt v_c k m + gridExt v_c (k + 1) m) / 2 := by
    have e : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [e, gridExt_prolongate_even_odd]; ring_nf
  have hvf_02 (k m : ℤ) : gridExt v_f (2 * k) (2 * m + 2) =
      (gridExt v_c (k - 1) m + gridExt v_c k (m + 1)) / 2 := by
    have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, gridExt_prolongate_even_even]; ring_nf
  have hvf_12 (k m : ℤ) : gridExt v_f (2 * k + 1) (2 * m + 2) =
      (gridExt v_c k m + gridExt v_c k (m + 1)) / 2 := by
    have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, gridExt_prolongate_odd_even]; ring_nf
  have hvf_22 (k m : ℤ) : gridExt v_f (2 * k + 2) (2 * m + 2) =
      (gridExt v_c k m + gridExt v_c (k + 1) (m + 1)) / 2 := by
    have e1 : 2 * k + 2 = 2 * (k + 1) := by ring
    have e2 : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e1, e2, gridExt_prolongate_even_even]; ring_nf
  let dLR (a b : ℤ) : ℝ :=
    (gridExt v_c a b - gridExt v_c (a + 1) b) * (gridExt u_c a b - gridExt u_c (a + 1) b) +
    (gridExt v_c (a + 1) b - gridExt v_c (a + 1) (b + 1)) *
      (gridExt u_c (a + 1) b - gridExt u_c (a + 1) (b + 1))
  let dUL (a b : ℤ) : ℝ :=
    (gridExt v_c a b - gridExt v_c a (b + 1)) * (gridExt u_c a b - gridExt u_c a (b + 1)) +
    (gridExt v_c a (b + 1) - gridExt v_c (a + 1) (b + 1)) *
      (gridExt u_c a (b + 1) - gridExt u_c (a + 1) (b + 1))
  have hdLR_hi_a : ∀ b : ℤ, dLR (n_c : ℤ) b = 0 := fun b ↦ by
    dsimp only [dLR]
    rw [gridExt_ge_left v_c (n_c : ℤ) b le_rfl,
      gridExt_ge_left v_c ((n_c : ℤ) + 1) b (by omega),
      gridExt_ge_left v_c ((n_c : ℤ) + 1) (b + 1) (by omega)]
    ring
  have hdLR_hi_b : ∀ a : ℤ, dLR a (n_c : ℤ) = 0 := fun a ↦ by
    dsimp only [dLR]
    rw [gridExt_ge_right v_c a (n_c : ℤ) le_rfl,
      gridExt_ge_right v_c (a + 1) (n_c : ℤ) le_rfl,
      gridExt_ge_right v_c (a + 1) ((n_c : ℤ) + 1) (by omega)]
    ring
  have hdUL_hi_a : ∀ b : ℤ, dUL (n_c : ℤ) b = 0 := fun b ↦ by
    dsimp only [dUL]
    rw [gridExt_ge_left v_c (n_c : ℤ) b le_rfl,
      gridExt_ge_left v_c (n_c : ℤ) (b + 1) le_rfl,
      gridExt_ge_left v_c ((n_c : ℤ) + 1) (b + 1) (by omega)]
    ring
  have hdUL_hi_b : ∀ a : ℤ, dUL a (n_c : ℤ) = 0 := fun a ↦ by
    dsimp only [dUL]
    rw [gridExt_ge_right v_c a (n_c : ℤ) le_rfl,
      gridExt_ge_right v_c a ((n_c : ℤ) + 1) (by omega),
      gridExt_ge_right v_c (a + 1) ((n_c : ℤ) + 1) (by omega)]
    ring
  have hdLR_lo_a : ∀ b : ℤ, dLR (-2 : ℤ) b = 0 := fun b ↦ by
    dsimp only [dLR]
    rw [gridExt_le_neg_one_left v_c (-2) b (by omega),
      gridExt_le_neg_one_left v_c (-2 + 1) b (by omega),
      gridExt_le_neg_one_left v_c (-2 + 1) (b + 1) (by omega)]
    ring
  have hdLR_lo_b : ∀ a : ℤ, dLR a (-2 : ℤ) = 0 := fun a ↦ by
    dsimp only [dLR]
    rw [gridExt_le_neg_one_right v_c a (-2) (by omega),
      gridExt_le_neg_one_right v_c (a + 1) (-2) (by omega),
      gridExt_le_neg_one_right v_c (a + 1) (-2 + 1) (by omega)]
    ring
  have hdUL_lo_a : ∀ b : ℤ, dUL (-2 : ℤ) b = 0 := fun b ↦ by
    dsimp only [dUL]
    rw [gridExt_le_neg_one_left v_c (-2) b (by omega),
      gridExt_le_neg_one_left v_c (-2) (b + 1) (by omega),
      gridExt_le_neg_one_left v_c (-2 + 1) (b + 1) (by omega)]
    ring
  have hdUL_lo_b : ∀ a : ℤ, dUL a (-2 : ℤ) = 0 := fun a ↦ by
    dsimp only [dUL]
    rw [gridExt_le_neg_one_right v_c a (-2) (by omega),
      gridExt_le_neg_one_right v_c a (-2 + 1) (by omega),
      gridExt_le_neg_one_right v_c (a + 1) (-2 + 1) (by omega)]
    ring
  have hcell_quad (k m : ℤ) :
      cell (2 * k) (2 * m) + cell (2 * k) (2 * m + 1) +
      cell (2 * k + 1) (2 * m) + cell (2 * k + 1) (2 * m + 1) =
      (1 / 4 : ℝ) *
        (τ_LR (2 * k) (2 * m) * dLR (k - 1) (m - 1) +
         (τ_LR (2 * k) (2 * m + 1) + τ_UL (2 * k) (2 * m + 1)) * dLR (k - 1) m +
         τ_LR (2 * k + 1) (2 * m + 1) * dLR k m +
         τ_UL (2 * k) (2 * m) * dUL (k - 1) (m - 1) +
         (τ_LR (2 * k + 1) (2 * m) + τ_UL (2 * k + 1) (2 * m)) * dUL k (m - 1) +
         τ_UL (2 * k + 1) (2 * m + 1) * dUL k m) := by
    dsimp only [cell, dLR, dUL]
    have e2k2 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    have e2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
    simp only [sub_add_cancel, e2k2, e2m2, huf_00, huf_10, huf_01, huf_11, huf_20,
      huf_21, huf_02, huf_12, huf_22, hvf_00, hvf_10, hvf_01, hvf_11, hvf_20, hvf_21, hvf_02,
      hvf_12, hvf_22]
    ring
  simp_rw [hcell_quad, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs_mm (g : ℤ → ℤ → ℝ) (f : ℤ → ℤ → ℝ)
      (hlo_a : ∀ b, f (-2) b = 0) (hhi_a : ∀ b, f (n_c : ℤ) b = 0)
      (hlo_b : ∀ a, f a (-2) = 0) (hhi_b : ∀ a, f a (n_c : ℤ) = 0) :
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        g (2 * k) (2 * m) * f (k - 1) (m - 1) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        g (2 * k + 2) (2 * m + 2) * f k m := by
    rw [sum_Icc_shift n_c _
      (Finset.sum_eq_zero fun m _ ↦ by rw [show (-1 : ℤ) - 1 = -2 by ring, hlo_a, mul_zero])
      (Finset.sum_eq_zero fun m _ ↦ by rw [show (n_c : ℤ) + 1 - 1 = n_c by ring, hhi_a, mul_zero])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_Icc_shift n_c _
      (by rw [show (-1 : ℤ) - 1 = -2 by ring, hlo_b, mul_zero])
      (by rw [show (n_c : ℤ) + 1 - 1 = n_c by ring, hhi_b, mul_zero])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hk : 2 * (k + 1) = 2 * k + 2 := by ring
    have hm : 2 * (m + 1) = 2 * m + 2 := by ring
    have hk' : k + 1 - 1 = k := by ring
    have hm' : m + 1 - 1 = m := by ring
    rw [hk, hm, hk', hm']
  have hs_m0 (g : ℤ → ℤ → ℝ) (f : ℤ → ℤ → ℝ)
      (hlo_a : ∀ b, f (-2) b = 0) (hhi_a : ∀ b, f (n_c : ℤ) b = 0) :
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        g (2 * k) (2 * m + 1) * f (k - 1) m =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        g (2 * k + 2) (2 * m + 1) * f k m := by
    rw [sum_Icc_shift n_c _
      (Finset.sum_eq_zero fun m _ ↦ by rw [show (-1 : ℤ) - 1 = -2 by ring, hlo_a, mul_zero])
      (Finset.sum_eq_zero fun m _ ↦ by rw [show (n_c : ℤ) + 1 - 1 = n_c by ring, hhi_a, mul_zero])]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hk : 2 * (k + 1) = 2 * k + 2 := by ring
    have hk' : k + 1 - 1 = k := by ring
    rw [hk, hk']
  have hs_0m (g : ℤ → ℤ → ℝ) (f : ℤ → ℤ → ℝ)
      (hlo_b : ∀ a, f a (-2) = 0) (hhi_b : ∀ a, f a (n_c : ℤ) = 0) :
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        g (2 * k + 1) (2 * m) * f k (m - 1) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        g (2 * k + 1) (2 * m + 2) * f k m := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_Icc_shift n_c _
      (by rw [show (-1 : ℤ) - 1 = -2 by ring, hlo_b, mul_zero])
      (by rw [show (n_c : ℤ) + 1 - 1 = n_c by ring, hhi_b, mul_zero])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : 2 * (m + 1) = 2 * m + 2 := by ring
    have hm' : m + 1 - 1 = m := by ring
    rw [hm, hm']
  rw [hs_mm τ_LR dLR hdLR_lo_a hdLR_hi_a hdLR_lo_b hdLR_hi_b,
      hs_m0 (fun a b ↦ τ_LR a b + τ_UL a b) dLR hdLR_lo_a hdLR_hi_a,
      hs_mm τ_UL dUL hdUL_lo_a hdUL_hi_a hdUL_lo_b hdUL_hi_b,
      hs_0m (fun a b ↦ τ_LR a b + τ_UL a b) dUL hdUL_lo_b hdUL_hi_b,
      triEnergy]
  have hfactor : (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
      ((∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
          τ_LR (2 * k + 2) (2 * m + 2) * dLR k m) +
       (∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
          (τ_LR (2 * k + 2) (2 * m + 1) + τ_UL (2 * k + 2) (2 * m + 1)) * dLR k m) +
       (∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
          τ_LR (2 * k + 1) (2 * m + 1) * dLR k m) +
       (∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
          τ_UL (2 * k + 2) (2 * m + 2) * dUL k m) +
       (∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
          (τ_LR (2 * k + 1) (2 * m + 2) + τ_UL (2 * k + 1) (2 * m + 2)) * dUL k m) +
       (∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
          τ_UL (2 * k + 1) (2 * m + 1) * dUL k m))) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (-1 : ℤ) n_c, ∑ m ∈ Finset.Icc (-1 : ℤ) n_c,
        (coarsenTauLR τ_LR τ_UL k m * dLR k m + coarsenTauUL τ_LR τ_UL k m * dUL k m) := by
    congr 1
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [coarsenTauLR, coarsenTauUL]
    ring
  exact hfactor

/-- Predicate asserting that `A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ` is represented by the
6-channel local triangle-integral field `υ : GridTensor 6 n n` (`A *ᵥ u = bilinearStiffnessOp
(u.concat υ)`). -/
@[expose] def IsGalerkinTriangleField {n : ℕ} (υ : GridTensor 6 n n)
    (A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ) : Prop :=
  ∀ u : GridTensor 1 n n,
    vecToGrid (A *ᵥ gridToVec u) = bilinearStiffnessOp (u.concat υ)

/-- Unfolding lemma for `IsGalerkinTriangleField`. -/
theorem IsGalerkinTriangleField.vecToGrid_mulVec_eq {n : ℕ} {υ : GridTensor 6 n n}
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ} (h : IsGalerkinTriangleField υ A)
    (u : GridTensor 1 n n) :
    vecToGrid (A *ᵥ gridToVec u) = bilinearStiffnessOp (u.concat υ) :=
  h u

/-- `uniformP1StiffnessMatrix κ` is represented by `triangleIntegrals κ`. -/
theorem isGalerkinTriangleField_triangleIntegrals {n : ℕ} (κ : GridTensor 1 n n) :
    IsGalerkinTriangleField (triangleIntegrals κ) (uniformP1StiffnessMatrix κ) :=
  isUniformP1Stiffness_uniformP1StiffnessMatrix κ

/-- Galerkin coarsening preserves `IsGalerkinTriangleField` under `coarsenTriangleKernel.eval`
for any symmetric triangle-integral field `υ`. -/
theorem isGalerkinTriangleField_coarsen {n_c : ℕ}
    {υ : GridTensor 6 (2 * n_c + 1) (2 * n_c + 1)}
    {A : Matrix (Fin ((2 * n_c + 1) * (2 * n_c + 1)))
      (Fin ((2 * n_c + 1) * (2 * n_c + 1))) ℝ}
    (hsym : IsSymmetricTriangleField υ)
    (hgal : IsGalerkinTriangleField υ A) :
    IsGalerkinTriangleField (coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ)
      ((kuhnProlongationMatrix n_c)ᵀ * A * kuhnProlongationMatrix n_c) := by
  obtain ⟨τ_LR, τ_UL, hυ⟩ := hsym
  intro u_c
  apply gridToVec.injective
  rw [gridToVec_vecToGrid]
  ext idx
  have hvec : ∀ v_c : GridTensor 1 n_c n_c,
      dotProduct (gridToVec v_c)
        (((kuhnProlongationMatrix n_c)ᵀ * A * kuhnProlongationMatrix n_c) *ᵥ gridToVec u_c) =
      dotProduct (gridToVec v_c)
        (gridToVec (bilinearStiffnessOp
          (u_c.concat (coarsenTriangleKernel.eval (hOut := n_c) (wOut := n_c) υ)))) := by
    intro v_c
    let P := kuhnProlongationMatrix n_c
    let u_f := vecToGrid (P *ᵥ gridToVec u_c)
    let v_f := vecToGrid (P *ᵥ gridToVec v_c)
    have hmul : (Pᵀ * A * P) *ᵥ gridToVec u_c = Pᵀ *ᵥ (A *ᵥ gridToVec u_f) := by
      calc
        (Pᵀ * A * P) *ᵥ gridToVec u_c = (Pᵀ * A) *ᵥ (P *ᵥ gridToVec u_c) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = (Pᵀ * A) *ᵥ gridToVec u_f := by simp only [u_f, gridToVec_vecToGrid]
        _ = Pᵀ *ᵥ (A *ᵥ gridToVec u_f) := (Matrix.mulVec_mulVec _ _ _).symm
    have hdot1 : dotProduct (gridToVec v_c) (Pᵀ *ᵥ (A *ᵥ gridToVec u_f)) =
        dotProduct (gridToVec v_f) (A *ᵥ gridToVec u_f) := by
      simp only [v_f, gridToVec_vecToGrid, dotProduct, mulVec, transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f2 _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hmul, hdot1, ← gridToVec_vecToGrid (A *ᵥ gridToVec u_f), hgal u_f,
      dotProduct_bilinearStiffnessOp_eq_triEnergy hυ u_f v_f,
      triEnergy_prolongate τ_LR τ_UL u_c v_c,
      ← dotProduct_bilinearStiffnessOp_eq_triEnergy (coarsenTriangleKernel_witness hυ) u_c v_c]
  have hsingle := hvec (vecToGrid (Pi.single idx 1))
  rw [gridToVec_vecToGrid] at hsingle
  simpa only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsingle

end GalerkinCoarsening

end Papers.arxiv_2504_05026
