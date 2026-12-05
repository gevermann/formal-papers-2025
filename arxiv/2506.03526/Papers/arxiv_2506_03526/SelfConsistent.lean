module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_03526.SpectralContraction

import Mathlib.Analysis.Matrix.Order

/-!
# Surface Tikhonov Minimality and Self-Consistent Parameter Algorithms (Section 6)

This module formalizes the surface Tikhonov uniqueness theorem and the self-consistent
regularization parameter fixed-point algorithms from Section 6 of Cen, Zhang, and Zhong,
*A randomized progressive iterative regularization method for data fitting problems*
(`arXiv:2506.03526`):

1. **Unique global minimization for tensor surface Tikhonov (`isUniqueMin_surfaceTikhonov`)**:
   proves that `surfaceTikhonovSol A B Lu Lv Q lam` is the unique global minimizer of
   `‖A * P * Bᵀ - Q‖ ^ 2 + lam * ‖A * P * Lvᵀ‖ ^ 2 + lam * ‖Lu * P * Bᵀ‖ ^ 2 +`
   `lam ^ 2 * ‖Lu * P * Lvᵀ‖ ^ 2` for `lam > 0` and full-column-rank regularizers `Lu`, `Lv`.
2. **Self-consistent curve and surface fixed-point iterations (Tables 6.1–6.2)**:
   `selfConsistentInitParam`, `selfConsistentCurveStep`, `selfConsistentCurveIter`,
   `selfConsistentSurfaceStep`, `selfConsistentSurfaceIter`, their positivity and power
   identities (`selfConsistentInitParam_pow`, `selfConsistentCurveStep_pow`,
   `selfConsistentSurfaceStep_pow`), the relative stopping criterion `selfConsistentStop`, and
   the bounded forward iteration driver `runSelfConsistentSeq`.

## Main declarations

- `Papers.arxiv_2506_03526.isUniqueMin_surfaceTikhonov`
- `Papers.arxiv_2506_03526.selfConsistentInitParam`
- `Papers.arxiv_2506_03526.selfConsistentCurveStep`,
  `Papers.arxiv_2506_03526.selfConsistentCurveIter`,
  `Papers.arxiv_2506_03526.selfConsistentCurveStep_pow`
- `Papers.arxiv_2506_03526.selfConsistentSurfaceStep`,
  `Papers.arxiv_2506_03526.selfConsistentSurfaceIter`,
  `Papers.arxiv_2506_03526.selfConsistentSurfaceStep_pow`
- `Papers.arxiv_2506_03526.selfConsistentStop`,
  `Papers.arxiv_2506_03526.runSelfConsistentAux`,
  `Papers.arxiv_2506_03526.runSelfConsistentSeq`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 6 (`\label{section6}`, Tables 6.1 and 6.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03526

open Real
open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Surface Tikhonov global uniqueness -/

section SurfaceTikhonovUniqueness

/-- Normal equation and unique global minimality of `surfaceTikhonovSol` for the regularized
surface Tikhonov objective (`0 < lam`, injective `Lu.mulVec` and `Lv.mulVec`). -/
theorem isUniqueMin_surfaceTikhonov {m p k₁ k₂ n₁ n₂ : Type*} [Fintype m] [Fintype p]
    [Fintype k₁] [Fintype k₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix p n₂ ℝ) {Lu : Matrix k₁ n₁ ℝ} {Lv : Matrix k₂ n₂ ℝ}
    (hLu : Function.Injective Lu.mulVec) (hLv : Function.Injective Lv.mulVec)
    (Q : Matrix m p ℝ) {lam : ℝ} (hlam : 0 < lam) (P : Matrix n₁ n₂ ℝ) :
    let PStar := surfaceTikhonovSol A B Lu Lv Q lam
    let obj := fun X : Matrix n₁ n₂ ℝ ↦
      ‖A * X * Bᵀ - Q‖ ^ 2 + lam * ‖A * X * Lvᵀ‖ ^ 2 + lam * ‖Lu * X * Bᵀ‖ ^ 2 +
        lam ^ 2 * ‖Lu * X * Lvᵀ‖ ^ 2
    (obj P ≤ obj PStar) ↔ P = PStar := by
  intro PStar obj
  let Ahat := augSurfaceLeft A lam Lu
  let Bhat := augSurfaceRight B lam Lv
  let Qhat := augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q
  let M : Matrix ((p ⊕ k₂) × (m ⊕ k₁)) (n₂ × n₁) ℝ := Bhat ⊗ₖ Ahat
  have hobj : ∀ X : Matrix n₁ n₂ ℝ,
      obj X = ∑ r : (p ⊕ k₂) × (m ⊕ k₁), ((M *ᵥ X.vec - Qhat.vec) r) ^ 2 := by
    intro X
    dsimp only [obj]
    rw [← augSurface_frobenius_sq_eq A B hlam.le Lu Lv Q X, frobenius_norm_sq_eq_sum]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [M, Matrix.kronecker_mulVec_vec, Pi.sub_apply, Matrix.sub_apply]
    rfl
  have hPDA : (Ahatᵀ * Ahat).PosDef := by
    dsimp only [Ahat]
    rw [augSurfaceLeft_def, transpose_augCurveMatrix_mul_self A hlam.le Lu]
    exact posDef_transpose_mul_self_add_smul_gram A hlam hLu
  have hPDB : (Bhatᵀ * Bhat).PosDef := by
    dsimp only [Bhat]
    rw [augSurfaceRight_def, transpose_augCurveMatrix_mul_self B hlam.le Lv]
    exact posDef_transpose_mul_self_add_smul_gram B hlam hLv
  have hdetA : IsUnit (Ahatᵀ * Ahat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPDA.isUnit
  have hdetB : IsUnit (Bhatᵀ * Bhat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPDB.isUnit
  have hPStar_eq : PStar = (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹ := by
    dsimp only [PStar, Ahat, Bhat, Qhat]
    rw [surfaceTikhonovSol_def, augSurfaceLeft_def, augSurfaceRight_def,
      transpose_augCurveMatrix_mul_self A hlam.le Lu,
      transpose_augCurveMatrix_mul_self B hlam.le Lv,
      ← augSurfaceLeft_def A lam Lu, ← augSurfaceRight_def B lam Lv,
      transpose_augSurfaceLeft_mul_target_mul_augSurfaceRight]
  have hnormalM : (Mᵀ * M) *ᵥ PStar.vec = Mᵀ *ᵥ Qhat.vec := by
    have hMtm : Mᵀ * M = (Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat) := by
      simp [M, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [hMtm, Matrix.kronecker_mulVec_vec, Matrix.transpose_kronecker, Matrix.kronecker_mulVec_vec,
      Matrix.transpose_transpose]
    have hmat : (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat := by
      rw [hPStar_eq]
      calc (Ahatᵀ * Ahat) * ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹) *
            (Bhatᵀ * Bhat)
          = ((Ahatᵀ * Ahat) * (Ahatᵀ * Ahat)⁻¹) * (Ahatᵀ * Qhat * Bhat) *
              ((Bhatᵀ * Bhat)⁻¹ * (Bhatᵀ * Bhat)) := by simp only [Matrix.mul_assoc]
        _ = Ahatᵀ * Qhat * Bhat := by
            rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mul,
              Matrix.mul_one]
    have hBT : (Bhatᵀ * Bhat)ᵀ = Bhatᵀ * Bhat := by simp [Matrix.transpose_mul]
    rw [hBT, hmat]
  have hMinj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    have hPDM : (Mᵀ * M).PosDef := by
      have hMtm : Mᵀ * M = (Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat) := by
        simp [M, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul]
      rw [hMtm]
      exact Matrix.PosDef.kronecker hPDB hPDA
    have hdiff : (Mᵀ * M) *ᵥ (v₁ - v₂) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hv, sub_self, Matrix.mulVec_zero]
    have h0 : v₁ - v₂ = 0 := by
      by_contra hne
      have hpos := hPDM.dotProduct_mulVec_pos hne
      rw [hdiff, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    exact sub_eq_zero.mp h0
  have hdot : (P.vec - PStar.vec) ⬝ᵥ ((Mᵀ * M) *ᵥ PStar.vec - Mᵀ *ᵥ Qhat.vec) = 0 := by
    rw [hnormalM, sub_self, dotProduct_zero]
  set d := P.vec - PStar.vec
  have hexcess : obj P - obj PStar = ∑ r, ((M *ᵥ d) r) ^ 2 := by
    rw [hobj P, hobj PStar]
    have hP : P.vec = PStar.vec + d := (add_sub_cancel PStar.vec P.vec).symm
    have hcross : ∑ r, (M *ᵥ PStar.vec - Qhat.vec) r * (M *ᵥ d) r = 0 := by
      calc ∑ r, (M *ᵥ PStar.vec - Qhat.vec) r * (M *ᵥ d) r
          = (M *ᵥ d) ⬝ᵥ (M *ᵥ PStar.vec) - (M *ᵥ d) ⬝ᵥ Qhat.vec := by
              simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = d ⬝ᵥ ((Mᵀ * M) *ᵥ PStar.vec - Mᵀ *ᵥ Qhat.vec) := by
              simp only [← Matrix.mulVec_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec,
                Matrix.vecMul_transpose]
        _ = 0 := hdot
    have hexp : ∑ r, ((M *ᵥ P.vec - Qhat.vec) r) ^ 2 =
        ∑ r, ((M *ᵥ PStar.vec - Qhat.vec) r) ^ 2 +
          2 * ∑ r, (M *ᵥ PStar.vec - Qhat.vec) r * (M *ᵥ d) r +
          ∑ r, ((M *ᵥ d) r) ^ 2 := by
      have hs : ∀ r, (M *ᵥ P.vec - Qhat.vec) r = (M *ᵥ PStar.vec - Qhat.vec) r + (M *ᵥ d) r := by
        intro r
        rw [hP, Matrix.mulVec_add]
        change (M *ᵥ PStar.vec) r + (M *ᵥ d) r - Qhat.vec r =
          (M *ᵥ PStar.vec) r - Qhat.vec r + (M *ᵥ d) r
        ring
      simp_rw [hs, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hcross]
    ring
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hsum0 : ∑ r, ((M *ᵥ d) r) ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ r, ((M *ᵥ d) r) ^ 2 := Finset.sum_nonneg fun r _ ↦ sq_nonneg ((M *ᵥ d) r)
    linarith
  have hMd : M *ᵥ d = 0 := by
    ext r
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hsum0 r (Finset.mem_univ r))
  have hd0 : P.vec = PStar.vec := sub_eq_zero.mp (hMinj (by simpa using hMd))
  exact Matrix.vec_inj.mp hd0

end SurfaceTikhonovUniqueness

/-! ### 2. Self-consistent parameter fixed-point iterations and stopping driver -/

section SelfConsistentAlgorithms

/-- Initial regularization parameter `λ₁ = n ^ (-(α / (α + 1)))`, satisfying
`λ₁ ^ (1 + 1 / α) = n⁻¹` for `α > 0` and `n > 0`. -/
noncomputable def selfConsistentInitParam (n : ℕ) (α : ℝ) : ℝ :=
  (n : ℝ) ^ (-(α / (α + 1)))

/-- Definitional formula for `selfConsistentInitParam`. -/
theorem selfConsistentInitParam_def (n : ℕ) (α : ℝ) :
    selfConsistentInitParam n α = (n : ℝ) ^ (-(α / (α + 1))) := by rfl

/-- Positivity of `selfConsistentInitParam` for `n > 0`. -/
theorem selfConsistentInitParam_pos {n : ℕ} (hn : 0 < n) (α : ℝ) :
    0 < selfConsistentInitParam n α :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

/-- Exact power relation `λ₁ ^ (1 + 1 / α) = (n : ℝ)⁻¹` for `n > 0` and `α > 0`. -/
theorem selfConsistentInitParam_pow {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    (selfConsistentInitParam n α) ^ (1 + 1 / α) = (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [selfConsistentInitParam_def, ← Real.rpow_mul hn_pos.le]
  have hexp : -(α / (α + 1)) * (1 + 1 / α) = -1 := by
    have hα0 : α ≠ 0 := hα.ne'
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
  rw [hexp, Real.rpow_neg_one]

/-- One iteration of the curve self-consistent fixed-point update for `λ`:
computes `p = curveTikhonovSol A Γ q lam` and returns
`((‖A *ᵥ p - q‖_m² / ‖Γ *ᵥ p‖_n²) * n⁻¹) ^ (α / (α + 1))`. -/
noncomputable def selfConsistentCurveStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α lam : ℝ) : ℝ :=
  let p := curveTikhonovSol A Γ q lam
  let num := scaledVecNormSq (A *ᵥ p - q)
  let den := scaledVecNormSq (Γ *ᵥ p)
  ((num / den) * (n : ℝ)⁻¹) ^ (α / (α + 1))

/-- Definitional formula for `selfConsistentCurveStep`. -/
theorem selfConsistentCurveStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α lam : ℝ) :
    selfConsistentCurveStep A Γ q α lam =
      ((scaledVecNormSq (A *ᵥ curveTikhonovSol A Γ q lam - q) /
        scaledVecNormSq (Γ *ᵥ curveTikhonovSol A Γ q lam)) * (n : ℝ)⁻¹) ^ (α / (α + 1)) := by
  rfl

/-- Exact fixed-point power identity for `selfConsistentCurveStep` when `0 < m`, `0 < n`,
`0 < α`, and `0 < scaledVecNormSq (Γ *ᵥ curveTikhonovSol A Γ q lam)`. -/
theorem selfConsistentCurveStep_pow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (lam : ℝ)
    (hden : 0 < scaledVecNormSq (Γ *ᵥ curveTikhonovSol A Γ q lam)) :
    (selfConsistentCurveStep A Γ q α lam) ^ (1 + 1 / α) =
      (scaledVecNormSq (A *ᵥ curveTikhonovSol A Γ q lam - q) /
        scaledVecNormSq (Γ *ᵥ curveTikhonovSol A Γ q lam)) * (n : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum_nn : 0 ≤ scaledVecNormSq (A *ᵥ curveTikhonovSol A Γ q lam - q) := by
    rw [scaledVecNormSq_def]
    exact mul_nonneg (inv_pos.mpr hm_pos).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbase : 0 ≤ (scaledVecNormSq (A *ᵥ curveTikhonovSol A Γ q lam - q) /
      scaledVecNormSq (Γ *ᵥ curveTikhonovSol A Γ q lam)) * (n : ℝ)⁻¹ :=
    mul_nonneg (div_nonneg hnum_nn hden.le) (inv_pos.mpr hn_pos).le
  rw [selfConsistentCurveStep_def, ← Real.rpow_mul hbase]
  have hexp : (α / (α + 1)) * (1 + 1 / α) = 1 := by
    have hα0 : α ≠ 0 := hα.ne'
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
  rw [hexp, Real.rpow_one]

/-- Iterated curve self-consistent regularization parameter sequence `k ↦ λ_{k+1}` starting from
`selfConsistentInitParam n α`. -/
noncomputable def selfConsistentCurveIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => selfConsistentInitParam n α
  | k + 1 => selfConsistentCurveStep A Γ q α (selfConsistentCurveIter A Γ q α k)

/-- Zero-step unfolding for `selfConsistentCurveIter`. -/
@[simp]
theorem selfConsistentCurveIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α : ℝ) :
    selfConsistentCurveIter A Γ q α 0 = selfConsistentInitParam n α := by rfl

/-- Step unfolding for `selfConsistentCurveIter`. -/
@[simp]
theorem selfConsistentCurveIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α : ℝ) (k : ℕ) :
    selfConsistentCurveIter A Γ q α (k + 1) =
      selfConsistentCurveStep A Γ q α (selfConsistentCurveIter A Γ q α k) := by rfl

/-- Nonnegativity of `selfConsistentCurveIter` at every iteration `k`. -/
theorem selfConsistentCurveIter_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α : ℝ) (k : ℕ) :
    0 ≤ selfConsistentCurveIter A Γ q α k := by
  cases k with
  | zero =>
    rw [selfConsistentCurveIter_zero, selfConsistentInitParam_def]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  | succ k =>
    rw [selfConsistentCurveIter_succ, selfConsistentCurveStep_def]
    exact Real.rpow_nonneg
      (mul_nonneg (div_nonneg (scaledVecNormSq_nonneg _) (scaledVecNormSq_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg n))) _

/-- Strict positivity of `selfConsistentCurveIter` at step `k` when `0 < n` and all prior iterates
have strictly positive residual and regularization energy. -/
theorem selfConsistentCurveIter_pos {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (α : ℝ) (k : ℕ)
    (hpos : ∀ j < k,
      0 < scaledVecNormSq (A *ᵥ curveTikhonovSol A Γ q
          (selfConsistentCurveIter A Γ q α j) - q) ∧
      0 < scaledVecNormSq (Γ *ᵥ curveTikhonovSol A Γ q
          (selfConsistentCurveIter A Γ q α j))) :
    0 < selfConsistentCurveIter A Γ q α k := by
  cases k with
  | zero =>
    rw [selfConsistentCurveIter_zero]
    exact selfConsistentInitParam_pos hn α
  | succ k =>
    obtain ⟨hnum, hden⟩ := hpos k (Nat.lt_succ_self k)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [selfConsistentCurveIter_succ, selfConsistentCurveStep_def]
    exact Real.rpow_pos_of_pos (mul_pos (div_pos hnum hden) (inv_pos.mpr hn_pos)) _

/-- One iteration of the surface self-consistent fixed-point update for `λ`:
computes `P = surfaceTikhonovSol A B Lu Lv Q lam` and updates `λ_{k+1}` using the normalized
residual and mixed gradient norms. -/
noncomputable def selfConsistentSurfaceStep {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (Lu : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Lv : Matrix (Fin n₂) (Fin n₂) ℝ) (Q : Matrix (Fin m) (Fin p) ℝ)
    (nData mCtrl : ℕ) (α lam : ℝ) : ℝ :=
  let P := surfaceTikhonovSol A B Lu Lv Q lam
  let num := scaledMatNormSq nData (A * P * Bᵀ - Q)
  let den := scaledMatNormSq mCtrl (A * P * Lvᵀ) + scaledMatNormSq mCtrl (Lu * P * Bᵀ)
  ((num / den) * (mCtrl : ℝ)⁻¹) ^ (α / (α + 1))

/-- Definitional formula for `selfConsistentSurfaceStep`. -/
theorem selfConsistentSurfaceStep_def {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (Lu : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Lv : Matrix (Fin n₂) (Fin n₂) ℝ) (Q : Matrix (Fin m) (Fin p) ℝ)
    (nData mCtrl : ℕ) (α lam : ℝ) :
    selfConsistentSurfaceStep A B Lu Lv Q nData mCtrl α lam =
      let P := surfaceTikhonovSol A B Lu Lv Q lam
      ((scaledMatNormSq nData (A * P * Bᵀ - Q) /
        (scaledMatNormSq mCtrl (A * P * Lvᵀ) + scaledMatNormSq mCtrl (Lu * P * Bᵀ))) *
        (mCtrl : ℝ)⁻¹) ^ (α / (α + 1)) := by rfl

/-- Exact fixed-point power identity for `selfConsistentSurfaceStep` when `0 < nData`,
`0 < mCtrl`, `0 < α`, and the mixed-gradient denominator is strictly positive. -/
theorem selfConsistentSurfaceStep_pow {m p n₁ n₂ nData mCtrl : ℕ} (hnData : 0 < nData)
    (hmCtrl : 0 < mCtrl) {α : ℝ} (hα : 0 < α)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (B : Matrix (Fin p) (Fin n₂) ℝ)
    (Lu : Matrix (Fin n₁) (Fin n₁) ℝ) (Lv : Matrix (Fin n₂) (Fin n₂) ℝ)
    (Q : Matrix (Fin m) (Fin p) ℝ) (lam : ℝ)
    (hden :
      0 < scaledMatNormSq mCtrl (A * surfaceTikhonovSol A B Lu Lv Q lam * Lvᵀ) +
        scaledMatNormSq mCtrl (Lu * surfaceTikhonovSol A B Lu Lv Q lam * Bᵀ)) :
    (selfConsistentSurfaceStep A B Lu Lv Q nData mCtrl α lam) ^ (1 + 1 / α) =
      let P := surfaceTikhonovSol A B Lu Lv Q lam
      (scaledMatNormSq nData (A * P * Bᵀ - Q) /
        (scaledMatNormSq mCtrl (A * P * Lvᵀ) + scaledMatNormSq mCtrl (Lu * P * Bᵀ))) *
        (mCtrl : ℝ)⁻¹ := by
  dsimp only
  set P := surfaceTikhonovSol A B Lu Lv Q lam
  have hnData_pos : (0 : ℝ) < nData := Nat.cast_pos.mpr hnData
  have hmCtrl_pos : (0 : ℝ) < mCtrl := Nat.cast_pos.mpr hmCtrl
  have hnum_nn : 0 ≤ scaledMatNormSq nData (A * P * Bᵀ - Q) := by
    rw [scaledMatNormSq_def]
    exact mul_nonneg (inv_pos.mpr hnData_pos).le (sq_nonneg _)
  have hbase : 0 ≤ (scaledMatNormSq nData (A * P * Bᵀ - Q) /
      (scaledMatNormSq mCtrl (A * P * Lvᵀ) + scaledMatNormSq mCtrl (Lu * P * Bᵀ))) *
      (mCtrl : ℝ)⁻¹ :=
    mul_nonneg (div_nonneg hnum_nn hden.le) (inv_pos.mpr hmCtrl_pos).le
  rw [selfConsistentSurfaceStep_def, ← Real.rpow_mul hbase]
  have hexp : (α / (α + 1)) * (1 + 1 / α) = 1 := by
    have hα0 : α ≠ 0 := hα.ne'
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
  rw [hexp, Real.rpow_one]

/-- Iterated surface self-consistent regularization parameter sequence starting from
`selfConsistentInitParam mCtrl α`. -/
noncomputable def selfConsistentSurfaceIter {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (Lu : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Lv : Matrix (Fin n₂) (Fin n₂) ℝ) (Q : Matrix (Fin m) (Fin p) ℝ)
    (nData mCtrl : ℕ) (α : ℝ) : ℕ → ℝ
  | 0 => selfConsistentInitParam mCtrl α
  | k + 1 => selfConsistentSurfaceStep A B Lu Lv Q nData mCtrl α
      (selfConsistentSurfaceIter A B Lu Lv Q nData mCtrl α k)

/-- Zero-step unfolding for `selfConsistentSurfaceIter`. -/
@[simp]
theorem selfConsistentSurfaceIter_zero {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (Lu : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Lv : Matrix (Fin n₂) (Fin n₂) ℝ) (Q : Matrix (Fin m) (Fin p) ℝ)
    (nData mCtrl : ℕ) (α : ℝ) :
    selfConsistentSurfaceIter A B Lu Lv Q nData mCtrl α 0 =
      selfConsistentInitParam mCtrl α := by rfl

/-- Step unfolding for `selfConsistentSurfaceIter`. -/
@[simp]
theorem selfConsistentSurfaceIter_succ {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (Lu : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Lv : Matrix (Fin n₂) (Fin n₂) ℝ) (Q : Matrix (Fin m) (Fin p) ℝ)
    (nData mCtrl : ℕ) (α : ℝ) (k : ℕ) :
    selfConsistentSurfaceIter A B Lu Lv Q nData mCtrl α (k + 1) =
      selfConsistentSurfaceStep A B Lu Lv Q nData mCtrl α
        (selfConsistentSurfaceIter A B Lu Lv Q nData mCtrl α k) := by rfl

/-- Nonnegativity of `selfConsistentSurfaceIter` at every iteration `k`. -/
theorem selfConsistentSurfaceIter_nonneg {m p n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin p) (Fin n₂) ℝ) (Lu : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Lv : Matrix (Fin n₂) (Fin n₂) ℝ) (Q : Matrix (Fin m) (Fin p) ℝ)
    (nData mCtrl : ℕ) (α : ℝ) (k : ℕ) :
    0 ≤ selfConsistentSurfaceIter A B Lu Lv Q nData mCtrl α k := by
  cases k with
  | zero =>
    rw [selfConsistentSurfaceIter_zero, selfConsistentInitParam_def]
    exact Real.rpow_nonneg (Nat.cast_nonneg mCtrl) _
  | succ k =>
    rw [selfConsistentSurfaceIter_succ, selfConsistentSurfaceStep_def]
    exact Real.rpow_nonneg
      (mul_nonneg
        (div_nonneg (scaledMatNormSq_nonneg _ _)
          (add_nonneg (scaledMatNormSq_nonneg _ _) (scaledMatNormSq_nonneg _ _)))
        (inv_nonneg.mpr (Nat.cast_nonneg mCtrl))) _

/-- Stopping predicate `|λ_k - λ_{k-1}| ≤ ε_λ * λ_{k-1}` for the self-consistent parameter
iteration. -/
def selfConsistentStop (lamPrev lamCurr eps : ℝ) : Prop :=
  |lamCurr - lamPrev| ≤ eps * lamPrev

/-- Definitional unfolding of `selfConsistentStop`. -/
theorem selfConsistentStop_def (lamPrev lamCurr eps : ℝ) :
    selfConsistentStop lamPrev lamCurr eps ↔ |lamCurr - lamPrev| ≤ eps * lamPrev := Iff.rfl

/-- Simplification characterization of `selfConsistentStop`. -/
@[simp, grind =]
theorem selfConsistentStop_iff {lamPrev lamCurr eps : ℝ} :
    selfConsistentStop lamPrev lamCurr eps ↔ |lamCurr - lamPrev| ≤ eps * lamPrev := Iff.rfl

/-- Forward tail-recursive helper for `runSelfConsistentSeq`, scanning `j, j + 1, ...` for at
most `rem` loop steps until `selfConsistentStop (seq j) (seq (j + 1)) eps` holds. -/
noncomputable def runSelfConsistentAux (seq : ℕ → ℝ) (eps : ℝ) : ℕ → ℕ → ℝ
  | 0, j => seq j
  | rem + 1, j =>
    if |seq (j + 1) - seq j| ≤ eps * seq j then seq (j + 1)
    else runSelfConsistentAux seq eps rem (j + 1)

/-- Bounded-iteration driver for the self-consistent parameter sequence: scans forward from step
`0` up to `maxIter`, returning `seq (k + 1)` at the first index `k < maxIter` satisfying
`selfConsistentStop (seq k) (seq (k + 1)) eps`, or `seq maxIter` if no step stops earlier. -/
noncomputable def runSelfConsistentSeq (seq : ℕ → ℝ) (eps : ℝ) (maxIter : ℕ) : ℝ :=
  runSelfConsistentAux seq eps maxIter 0

/-- Definitional formula for `runSelfConsistentSeq`. -/
theorem runSelfConsistentSeq_def (seq : ℕ → ℝ) (eps : ℝ) (maxIter : ℕ) :
    runSelfConsistentSeq seq eps maxIter = runSelfConsistentAux seq eps maxIter 0 := by rfl

/-- Zero-iteration evaluation of `runSelfConsistentSeq`. -/
@[simp]
theorem runSelfConsistentSeq_zero (seq : ℕ → ℝ) (eps : ℝ) :
    runSelfConsistentSeq seq eps 0 = seq 0 := by rfl

private lemma runSelfConsistentAux_eq_of_first_stop (seq : ℕ → ℝ) (eps : ℝ) :
    ∀ (s rem j : ℕ), s < rem →
      (∀ i, j ≤ i → i < j + s → ¬ selfConsistentStop (seq i) (seq (i + 1)) eps) →
      selfConsistentStop (seq (j + s)) (seq (j + s + 1)) eps →
      runSelfConsistentAux seq eps rem j = seq (j + s + 1)
  | _, 0, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | 0, _ + 1, j, _, _, hstop => by
    rw [runSelfConsistentAux, Nat.add_zero]
    rw [selfConsistentStop_def] at hstop
    split_ifs with h
    · rfl
    · exact absurd hstop h
  | s + 1, rem + 1, j, hs, hno, hstop => by
    have hj : ¬ |seq (j + 1) - seq j| ≤ eps * seq j := by
      simpa [selfConsistentStop_iff] using hno j le_rfl (by omega)
    rw [runSelfConsistentAux]
    split_ifs
    have ih := runSelfConsistentAux_eq_of_first_stop seq eps s rem (j + 1)
      (by omega) (fun i hi1 hi2 ↦ hno i (by omega) (by omega))
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstop)
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

/-- If `k < maxIter` is the first step index where `selfConsistentStop (seq k) (seq (k + 1)) eps`
holds, `runSelfConsistentSeq seq eps maxIter` stops and returns `seq (k + 1)`. -/
theorem runSelfConsistentSeq_eq_of_first_stop (seq : ℕ → ℝ) (eps : ℝ) {maxIter k : ℕ}
    (hk : k < maxIter)
    (hno : ∀ i < k, ¬ selfConsistentStop (seq i) (seq (i + 1)) eps)
    (hstop : selfConsistentStop (seq k) (seq (k + 1)) eps) :
    runSelfConsistentSeq seq eps maxIter = seq (k + 1) := by
  rw [runSelfConsistentSeq_def]
  simpa using runSelfConsistentAux_eq_of_first_stop seq eps k maxIter 0 hk
    (fun i _ hi2 ↦ hno i (by simpa using hi2)) (by simpa using hstop)

private lemma runSelfConsistentAux_eq_last_of_no_stop (seq : ℕ → ℝ) (eps : ℝ) :
    ∀ (rem j : ℕ),
      (∀ i, j ≤ i → i < j + rem → ¬ selfConsistentStop (seq i) (seq (i + 1)) eps) →
      runSelfConsistentAux seq eps rem j = seq (j + rem)
  | 0, j, _ => by simp [runSelfConsistentAux]
  | rem + 1, j, hno => by
    have hj : ¬ |seq (j + 1) - seq j| ≤ eps * seq j := by
      simpa [selfConsistentStop_iff] using hno j le_rfl (by omega)
    rw [runSelfConsistentAux]
    split_ifs
    have ih := runSelfConsistentAux_eq_last_of_no_stop seq eps rem (j + 1)
      (fun i hi1 hi2 ↦ hno i (by omega) (by omega))
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

/-- If `selfConsistentStop (seq i) (seq (i + 1)) eps` fails for all `i < maxIter`,
`runSelfConsistentSeq seq eps maxIter` returns `seq maxIter`. -/
theorem runSelfConsistentSeq_eq_last_of_no_stop (seq : ℕ → ℝ) (eps : ℝ) (maxIter : ℕ)
    (hno : ∀ i < maxIter, ¬ selfConsistentStop (seq i) (seq (i + 1)) eps) :
    runSelfConsistentSeq seq eps maxIter = seq maxIter := by
  rw [runSelfConsistentSeq_def]
  simpa using runSelfConsistentAux_eq_last_of_no_stop seq eps maxIter 0
    (fun i _ hi2 ↦ hno i (by simpa using hi2))

end SelfConsistentAlgorithms

end Papers.arxiv_2506_03526
