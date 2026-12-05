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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ReLU Activation Function Quadratic Constraints

Appendix A quadratic constraint (QC) multiplier matrices `Q ∈ 𝒬_ReLU` from Masako Kishida,
*"Distributionally Robust Safety Verification of Neural Networks via Worst-Case CVaR"*,
`arXiv:2509.17413v1` (`\label{appendix:Q}`, lines 765–800), reusing canonical `relu`
(`NeuralNetwork.relu` from `Defs.lean`).
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_17413

/-! ### Appendix A: ReLU Activation Function QC Multipliers -/

section ReluQC

/-- Re-export of Borel measurability of canonical `relu` (`NeuralNetwork.measurable_relu`). -/
abbrev measurable_relu := NeuralNetwork.measurable_relu

/-- Linear growth bound `|relu t| ≤ |t|` for canonical `relu`. -/
theorem abs_relu_le (t : ℝ) : |relu t| ≤ |t| := by
  rw [show relu t = NeuralNetwork.relu t from rfl]
  rcases le_total 0 t with ht | ht
  · rw [NeuralNetwork.relu_eq_self_of_nonneg ht, abs_of_nonneg ht]
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos ht, abs_zero]
    exact abs_nonneg t

private lemma le_relu (t : ℝ) : t ≤ relu t := by
  rw [show relu t = NeuralNetwork.relu t from rfl]
  rcases le_total 0 t with ht | ht
  · rw [NeuralNetwork.relu_eq_self_of_nonneg ht]
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos ht]; exact ht

private lemma relu_mul_sub_relu_eq_zero (t : ℝ) : relu t * (t - relu t) = 0 := by
  rw [show relu t = NeuralNetwork.relu t from rfl]
  rcases le_total 0 t with ht | ht
  · rw [NeuralNetwork.relu_eq_self_of_nonneg ht, sub_self, mul_zero]
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos ht, zero_mul]

private lemma relu_sub_mul_sub_nonneg (s t : ℝ) :
    0 ≤ (relu s - relu t) * ((s - t) - (relu s - relu t)) := by
  have hs := relu_mul_sub_relu_eq_zero s
  have ht := relu_mul_sub_relu_eq_zero t
  have h1 : relu t * (s - relu s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (NeuralNetwork.relu_nonneg t) (sub_nonpos.mpr (le_relu s))
  have h2 : relu s * (t - relu t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (NeuralNetwork.relu_nonneg s) (sub_nonpos.mpr (le_relu t))
  nlinarith

/-- Appendix A multiplier matrix
`T = ∑_{i} λ_i e_i e_iᵀ + ∑_{i < j} λ_{ij} (e_i - e_j)(e_i - e_j)ᵀ`. -/
def reluMultiplierT {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then lam i else 0) +
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
        lamPair a b *
          ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
          ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0))

theorem reluMultiplierT_def {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ) :
    reluMultiplierT lam lamPair =
      Matrix.of fun i j ↦
        (if i = j then lam i else 0) +
          ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
            lamPair a b *
              ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
              ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) := by
  unfold reluMultiplierT; rfl

@[simp]
theorem reluMultiplierT_apply {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (i j : Fin d) :
    reluMultiplierT lam lamPair i j =
      (if i = j then lam i else 0) +
        ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
          lamPair a b *
            ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
            ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) := by
  unfold reluMultiplierT; rfl

/-- Symmetry of `reluMultiplierT lam lamPair`. -/
theorem isSymm_reluMultiplierT {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ) :
    (reluMultiplierT lam lamPair).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, reluMultiplierT_apply]; congr 1
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Appendix A ReLU quadratic-constraint multiplier matrix
`Q = [[0, T, -ν], [Tᵀ, -2T, ν + η], [-νᵀ, (ν + η)ᵀ, 0]]`. -/
def reluQCMatrix {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (nu eta : Fin d → ℝ) :
    Matrix ((Fin d ⊕ Fin d) ⊕ Unit) ((Fin d ⊕ Fin d) ⊕ Unit) ℝ :=
  let T := reluMultiplierT lam lamPair
  let q13 : Matrix (Fin d ⊕ Fin d) Unit ℝ :=
    stackRows (Matrix.replicateCol Unit (-nu)) (Matrix.replicateCol Unit (nu + eta))
  Matrix.fromBlocks (Matrix.fromBlocks 0 T Tᵀ ((-2 : ℝ) • T)) q13 q13ᵀ 0

theorem reluQCMatrix_def {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (nu eta : Fin d → ℝ) :
    reluQCMatrix lam lamPair nu eta =
      let T := reluMultiplierT lam lamPair
      let q13 : Matrix (Fin d ⊕ Fin d) Unit ℝ :=
        stackRows (Matrix.replicateCol Unit (-nu)) (Matrix.replicateCol Unit (nu + eta))
      Matrix.fromBlocks (Matrix.fromBlocks 0 T Tᵀ ((-2 : ℝ) • T)) q13 q13ᵀ 0 := by
  unfold reluQCMatrix; rfl

/-- Symmetry of every Appendix A ReLU QC matrix `reluQCMatrix lam lamPair nu eta`. -/
theorem isSymm_reluQCMatrix {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (nu eta : Fin d → ℝ) :
    (reluQCMatrix lam lamPair nu eta).IsSymm := by
  have hT := isSymm_reluMultiplierT lam lamPair
  rw [reluQCMatrix_def]
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
    simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
      stackRows_inl, stackRows_inr, Matrix.replicateCol_apply]
  rw [hT.apply j i]

private lemma quadForm_reluMultiplierT_eq {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (u v : Fin d → ℝ) :
    u ⬝ᵥ reluMultiplierT lam lamPair *ᵥ v =
      (∑ i : Fin d, lam i * (u i * v i)) +
        ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, lamPair a b * ((u a - u b) * (v a - v b)) := by
  have hdiag : (∑ i : Fin d, u i * ∑ j : Fin d, (if i = j then lam i else 0) * v j) =
      ∑ i : Fin d, lam i * (u i * v i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [Ne.symm hj]
    · intro hMem; exact absurd (Finset.mem_univ _) hMem
  have hpair :
      (∑ i : Fin d, u i * ∑ j : Fin d, ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
          lamPair a b * ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
            ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j) =
        ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, lamPair a b * ((u a - u b) * (v a - v b)) := by
    have hexp : ∀ i : Fin d,
        (u i * ∑ j : Fin d, ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
            lamPair a b * ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
              ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j) =
          ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ∑ j : Fin d,
            lamPair a b * (((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) * u i) *
              (((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j) := by
      intro i; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hi : (∑ i : Fin d, ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) * u i) =
        u a - u b := by simp [sub_mul, Finset.sum_sub_distrib]
    have hj : (∑ j : Fin d, ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j) =
        v a - v b := by simp [sub_mul, Finset.sum_sub_distrib]
    calc (∑ i : Fin d, ∑ j : Fin d, lamPair a b *
            (((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) * u i) *
            (((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j))
        = ∑ i : Fin d, (lamPair a b *
            (((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) * u i)) *
            (∑ j : Fin d, ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = lamPair a b * ((u a - u b) * (v a - v b)) := by
          rw [hj, ← Finset.sum_mul, ← Finset.mul_sum, hi, mul_assoc]
  simp only [dotProduct, mulVec, reluMultiplierT_apply]
  have hsplit : (∑ i : Fin d, u i * ∑ j : Fin d, ((if i = j then lam i else 0) +
        ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, lamPair a b *
          ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
          ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0))) * v j) =
      (∑ i : Fin d, u i * ∑ j : Fin d, (if i = j then lam i else 0) * v j) +
        (∑ i : Fin d, u i * ∑ j : Fin d, ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, lamPair a b *
          ((if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)) *
          ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j) := by
    simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hdiag, hpair]

/-- Exact quadratic-form expansion of `reluQCMatrix lam lamPair nu eta` on `actAugVec relu z`,
showing that the diagonal `λ_i y_i (z_i - y_i)` terms vanish identically. -/
theorem reluQCMatrix_quadForm_eq {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (nu eta : Fin d → ℝ) (z : Fin d → ℝ) :
    actAugVec relu z ⬝ᵥ reluQCMatrix lam lamPair nu eta *ᵥ actAugVec relu z =
      2 * (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        lamPair i j * (relu (z i) - relu (z j)) * ((z i - z j) - (relu (z i) - relu (z j)))) +
        2 * (∑ i : Fin d, nu i * (relu (z i) - z i)) +
        2 * (∑ i : Fin d, eta i * relu (z i)) := by
  let T := reluMultiplierT lam lamPair
  have hT := isSymm_reluMultiplierT lam lamPair
  let y : Fin d → ℝ := fun i ↦ relu (z i)
  have hexp :
      actAugVec relu z ⬝ᵥ reluQCMatrix lam lamPair nu eta *ᵥ actAugVec relu z =
        2 * (y ⬝ᵥ T *ᵥ (z - y)) + 2 * (nu ⬝ᵥ (y - z)) + 2 * (eta ⬝ᵥ y) := by
    have hyTz : z ⬝ᵥ T *ᵥ y = y ⬝ᵥ T *ᵥ z := by
      calc z ⬝ᵥ T *ᵥ y = (z ᵥ* T) ⬝ᵥ y := dotProduct_mulVec z T y
        _ = (Tᵀ *ᵥ z) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
        _ = y ⬝ᵥ T *ᵥ z := by rw [hT.eq, dotProduct_comm]
    have h1 : (∑ i : Fin d, z i * (∑ j : Fin d, T i j * y j + -nu i)) =
        y ⬝ᵥ T *ᵥ z - nu ⬝ᵥ z := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hnu : (∑ i : Fin d, z i * -nu i) = -(nu ⬝ᵥ z) := by
        simp [dotProduct, mul_comm, Finset.sum_neg_distrib]
      rw [show (∑ i : Fin d, z i * ∑ j : Fin d, T i j * y j) = y ⬝ᵥ T *ᵥ z from hyTz, hnu]; ring
    have h2 : (∑ i : Fin d, y i * (∑ j : Fin d, Tᵀ i j * z j +
          ∑ j : Fin d, ((-2 : ℝ) • T) i j * y j + (nu i + eta i))) =
        y ⬝ᵥ T *ᵥ z - 2 * (y ⬝ᵥ T *ᵥ y) + nu ⬝ᵥ y + eta ⬝ᵥ y := by
      have ha : (∑ i : Fin d, y i * ∑ j : Fin d, Tᵀ i j * z j) = y ⬝ᵥ T *ᵥ z := by
        change y ⬝ᵥ Tᵀ *ᵥ z = y ⬝ᵥ T *ᵥ z
        rw [hT.eq]
      have hb : (∑ i : Fin d, y i * ∑ j : Fin d, ((-2 : ℝ) • T) i j * y j) =
          -(2 * (y ⬝ᵥ T *ᵥ y)) := by
        change y ⬝ᵥ ((-2 : ℝ) • T) *ᵥ y = -(2 * (y ⬝ᵥ T *ᵥ y))
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
      have hc : (∑ i : Fin d, y i * (nu i + eta i)) = nu ⬝ᵥ y + eta ⬝ᵥ y := by
        simp only [dotProduct, mul_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
          (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [ha, hb]
      simp_rw [← Finset.sum_add_distrib, ← mul_add]; rw [hc]; ring
    have h3 : (∑ i : Fin d, -nu i * z i) + ∑ i : Fin d, (nu i + eta i) * y i =
        -(nu ⬝ᵥ z) + nu ⬝ᵥ y + eta ⬝ᵥ y := by
      have ha : (∑ i : Fin d, -nu i * z i) = -(nu ⬝ᵥ z) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      have hb : (∑ i : Fin d, (nu i + eta i) * y i) = nu ⬝ᵥ y + eta ⬝ᵥ y := by
        simp [dotProduct, add_mul, Finset.sum_add_distrib]
      rw [ha, hb]; ring
    simp only [reluQCMatrix_def, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      actAugVec_inl_inl, actAugVec_inl_inr, actAugVec_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.transpose_apply, stackRows_inl, stackRows_inr,
      Matrix.replicateCol_apply, Pi.neg_apply, Pi.add_apply, zero_mul, mul_one, one_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    change (∑ i : Fin d, z i * (∑ j : Fin d, T i j * y j + -nu i)) +
          ∑ i : Fin d, y i * (∑ j : Fin d, Tᵀ i j * z j +
            ∑ j : Fin d, ((-2 : ℝ) • T) i j * y j + (nu i + eta i)) +
        ((∑ i : Fin d, -nu i * z i) + ∑ i : Fin d, (nu i + eta i) * y i) =
      2 * (y ⬝ᵥ T *ᵥ (z - y)) + 2 * (nu ⬝ᵥ (y - z)) + 2 * (eta ⬝ᵥ y)
    rw [h1, h2, h3, mulVec_sub, dotProduct_sub, dotProduct_sub]; ring
  rw [hexp, quadForm_reluMultiplierT_eq lam lamPair y (z - y)]
  have hdiag : (∑ i : Fin d, lam i * (y i * (z - y) i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [y, Pi.sub_apply]; rw [relu_mul_sub_relu_eq_zero (z i), mul_zero]
  rw [hdiag, zero_add]
  have hp1 :
      (∑ a : Fin d, ∑ b ∈ Finset.Ioi a, lamPair a b * ((y a - y b) * ((z - y) a - (z - y) b))) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        lamPair i j * (relu (z i) - relu (z j)) * ((z i - z j) - (relu (z i) - relu (z j))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [y, Pi.sub_apply]; ring
  rw [hp1]; simp only [dotProduct, y, Pi.sub_apply]

/-- Nonnegativity of `actAugVec relu z ⬝ᵥ reluQCMatrix lam lamPair nu eta *ᵥ actAugVec relu z`
under Appendix A conditions `0 ≤ lamPair i j` (for `i < j`), `0 ≤ nu i`, and `0 ≤ eta i`. -/
theorem reluQCMatrix_quadForm_nonneg {d : ℕ} (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ)
    (nu eta : Fin d → ℝ)
    (hPair : ∀ i j : Fin d, i < j → 0 ≤ lamPair i j)
    (hNu : ∀ i : Fin d, 0 ≤ nu i) (hEta : ∀ i : Fin d, 0 ≤ eta i)
    (z : Fin d → ℝ) :
    0 ≤ actAugVec relu z ⬝ᵥ reluQCMatrix lam lamPair nu eta *ᵥ actAugVec relu z := by
  rw [reluQCMatrix_quadForm_eq]
  have h1 : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
      lamPair i j * (relu (z i) - relu (z j)) * ((z i - z j) - (relu (z i) - relu (z j))) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ by
      rw [mul_assoc]
      exact mul_nonneg (hPair i j (Finset.mem_Ioi.mp hj)) (relu_sub_mul_sub_nonneg (z i) (z j))
  have h2 : 0 ≤ ∑ i : Fin d, nu i * (relu (z i) - z i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hNu i) (sub_nonneg.mpr (le_relu (z i)))
  have h3 : 0 ≤ ∑ i : Fin d, eta i * relu (z i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hEta i) (NeuralNetwork.relu_nonneg (z i))
  linarith

/-- The Appendix A set `𝒬_ReLU` of ReLU activation quadratic constraint matrices on `Fin d`. -/
def reluQCSet (d : ℕ) :
    Set (Matrix ((Fin d ⊕ Fin d) ⊕ Unit) ((Fin d ⊕ Fin d) ⊕ Unit) ℝ) :=
  {Q | ∃ (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ) (nu eta : Fin d → ℝ),
    (∀ i j : Fin d, i < j → 0 ≤ lamPair i j) ∧ (∀ i : Fin d, 0 ≤ nu i) ∧
      (∀ i : Fin d, 0 ≤ eta i) ∧ Q = reluQCMatrix lam lamPair nu eta}

theorem reluQCSet_def (d : ℕ) :
    reluQCSet d =
      {Q | ∃ (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ) (nu eta : Fin d → ℝ),
        (∀ i j : Fin d, i < j → 0 ≤ lamPair i j) ∧ (∀ i : Fin d, 0 ≤ nu i) ∧
          (∀ i : Fin d, 0 ≤ eta i) ∧ Q = reluQCMatrix lam lamPair nu eta} := by
  unfold reluQCSet; rfl

@[simp]
theorem mem_reluQCSet_iff {d : ℕ}
    {Q : Matrix ((Fin d ⊕ Fin d) ⊕ Unit) ((Fin d ⊕ Fin d) ⊕ Unit) ℝ} :
    Q ∈ reluQCSet d ↔
      ∃ (lam : Fin d → ℝ) (lamPair : Fin d → Fin d → ℝ) (nu eta : Fin d → ℝ),
        (∀ i j : Fin d, i < j → 0 ≤ lamPair i j) ∧ (∀ i : Fin d, 0 ≤ nu i) ∧
          (∀ i : Fin d, 0 ≤ eta i) ∧ Q = reluQCMatrix lam lamPair nu eta := by
  unfold reluQCSet; exact Iff.rfl

/-- Coordinatewise ReLU satisfies the activation QC defined by `reluQCSet d`. -/
theorem satisfiesActivationQC_reluQCSet (d : ℕ) :
    SatisfiesActivationQC (α := Fin d) relu (reluQCSet d) := by
  rw [satisfiesActivationQC_iff]
  intro Q hQ
  rcases mem_reluQCSet_iff.mp hQ with ⟨lam, lamPair, nu, eta, hPair, hNu, hEta, rfl⟩
  exact ⟨isSymm_reluQCMatrix lam lamPair nu eta,
    fun z ↦ reluQCMatrix_quadForm_nonneg lam lamPair nu eta hPair hNu hEta z⟩

/-- Concrete non-degeneracy witness: `reluQCSet 2` contains a matrix with strictly positive
diagonal `λ`, off-diagonal `λPair 0 1 > 0`, and `ν, η > 0`. -/
theorem exists_nontrivial_mem_reluQCSet :
    ∃ Q ∈ reluQCSet 2,
      ∃ (lam : Fin 2 → ℝ) (lamPair : Fin 2 → Fin 2 → ℝ) (nu eta : Fin 2 → ℝ),
        (∀ i : Fin 2, 0 < lam i) ∧ 0 < lamPair 0 1 ∧
        (∀ i : Fin 2, 0 < nu i) ∧ (∀ i : Fin 2, 0 < eta i) ∧
        Q = reluQCMatrix lam lamPair nu eta :=
  ⟨reluQCMatrix (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1),
    mem_reluQCSet_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
      fun _ _ _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, rfl⟩,
    fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, rfl⟩

end ReluQC

end Papers.arxiv_2509_17413

end
