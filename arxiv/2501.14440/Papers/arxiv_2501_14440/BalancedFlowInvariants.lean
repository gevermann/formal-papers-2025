module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhiraj Patel, Anton Savostianov, Michael T.
   Schaub, "Convergence of gradient based training for linear Graph Neural Networks",
   arXiv:2501.14440 (v1), https://arxiv.org/abs/2501.14440. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14440.EnergyOptimization
public import Papers.arxiv_2501_14440.GradientFlow

import PaperLib.Analysis.InnerProductSpace.MoorePenrose
import PaperLib.Analysis.Matrix.LowRankTangent
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gradient-Flow Balancedness, Subspace Conservation, and Minimum-Norm Factorization

Formalization of the first half of Section 4, Part C (Theorem 4.4 proof steps,
`A07_paper1.tex`, lines 610–663):

1. **Conserved gradient-flow invariants**:
   - `partialGradLoss_castSucc_mul_transpose_eq` and `isBalanced_on_Ico_of_derivWithin`:
     the balancedness gap `W_ℓ W_ℓᵀ - W_{ℓ+1}ᵀ W_{ℓ+1}` is preserved along any gradient-flow
     trajectory, so `IsBalanced` is conserved on `[0, T)` and `[0, ∞)`
     (`isBalanced_of_isGradientFlow`).
   - `partialGradLoss_first_mul_one_sub_colSpaceProj` and
     `firstWeight_mul_one_sub_colSpaceProj_eq_zero_on_Ico`: the orthogonal-complement projection
     `W_1 (I - 𝒫_R)` is conserved along gradient flow.
2. **SVD Condition-2 equivalence (`IsLeftSingularMatrix`)**:
   `exists_isLeftSingularMatrix` and
   `firstWeight_mul_one_sub_colSpaceProj_eq_zero_iff_leftSingular`,
   showing that `W_1 (I - 𝒫_R) = 0` is equivalent to `(W_1 U)_{i, j} = 0` for all `j ≥ rank(R)`
   and any orthonormal matrix `U` of left singular vectors of `R = (X S^H)_{*ℐ}`.
3. **Limit pseudoinverse characterization**:
   `weightProduct_eq_mul_matrixMoorePenrose_of_relLoss_zero`: any global loss minimizer
   `WStar` satisfying Condition 2 (`WStar 0 * (1 - colSpaceProj R) = 0`)
   has end-to-end product `weightProduct WStar = Y * matrixMoorePenrose R`.
4. **Balanced prefix/suffix Gram-power lemmas**:
   `isBalanced_prefixWeightProduct_penultimate_transpose_mul` and
   `isBalanced_suffixWeightProduct_one_mul_transpose`.

## Main declarations

- `Papers.arxiv_2501_14440.IsLeftSingularMatrix`
- `Papers.arxiv_2501_14440.exists_isLeftSingularMatrix`
- `Papers.arxiv_2501_14440.firstWeight_mul_one_sub_colSpaceProj_eq_zero_iff_leftSingular`
- `Papers.arxiv_2501_14440.isBalanced_on_Ico_of_derivWithin`
- `Papers.arxiv_2501_14440.isBalanced_of_isGradientFlow`
- `Papers.arxiv_2501_14440.firstWeight_mul_one_sub_colSpaceProj_eq_zero_on_Ico`
- `Papers.arxiv_2501_14440.firstWeight_mul_one_sub_colSpaceProj_eq_zero_of_isGradientFlow`
- `Papers.arxiv_2501_14440.weightProduct_eq_mul_matrixMoorePenrose_of_relLoss_zero`
- `Papers.arxiv_2501_14440.isBalanced_prefixWeightProduct_penultimate_transpose_mul`
- `Papers.arxiv_2501_14440.isBalanced_suffixWeightProduct_one_mul_transpose`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`),
Section 4 (lines 610–663).
-/

public section

namespace Papers.arxiv_2501_14440

open Matrix Filter Real Set Topology
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Projection Algebra and Gradient-Flow Differential Identities -/

section DifferentialIdentities

private lemma colSpaceProj_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    (colSpaceProj R)ᵀ = colSpaceProj R := by
  rw [colSpaceProj_eq_colProj]
  simpa using (Matrix.isHermitian_colProj R).eq

private lemma transpose_mul_one_sub_colSpaceProj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    Rᵀ * (1 - colSpaceProj R) = 0 := by
  have h1 : (1 - colSpaceProj R) * R = 0 := by
    rw [colSpaceProj_eq_colProj]
    exact Matrix.one_sub_colProj_mul_self R
  have hT := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, colSpaceProj_transpose,
    Matrix.transpose_zero] at hT
  exact hT

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    Rᵀ.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
  have hconj : Rᵀ = Rᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Balancedness differential identity: for every weight collection `W` and index `ℓ : Fin H`,
`∂ℒ/∂W_{ℓ+1} * W_{ℓ+1}ᵀ = W_{ℓ+2}ᵀ * ∂ℒ/∂W_{ℓ+2}` (Section 4, lines 629–632). -/
theorem partialGradLoss_castSucc_mul_transpose_eq {V L : Type*} [Fintype V]
    [Fintype L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) (ℓ : Fin H) :
    partialGradLoss X S ι Y W ℓ.castSucc * (W ℓ.castSucc)ᵀ =
      (W ℓ.succ)ᵀ * partialGradLoss X S ι Y W ℓ.succ := by
  classical
  rw [partialGradLoss_eq X S ι Y W ℓ.castSucc, partialGradLoss_eq X S ι Y W ℓ.succ,
    Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have hsuff : suffixWeightProduct W ℓ.castSucc.succ =
      suffixWeightProduct W ℓ.succ.succ * W ℓ.succ := by
    change suffixWeightProduct W ℓ.succ.castSucc = _
    exact suffixWeightProduct_castSucc W ℓ.succ
  have hpref : W ℓ.castSucc * prefixWeightProduct W ℓ.castSucc.castSucc =
      prefixWeightProduct W ℓ.succ.castSucc := by
    change _ = prefixWeightProduct W ℓ.castSucc.succ
    exact (prefixWeightProduct_succ W ℓ.castSucc).symm
  rw [hsuff, Matrix.transpose_mul]
  calc (W ℓ.succ)ᵀ * (suffixWeightProduct W ℓ.succ.succ)ᵀ *
        ((linearGNN S W X).submatrix id ι - Y) *
        (prefixWeightProduct W ℓ.castSucc.castSucc * (X * S ^ H).submatrix id ι)ᵀ *
        (W ℓ.castSucc)ᵀ
      = (W ℓ.succ)ᵀ *
          ((suffixWeightProduct W ℓ.succ.succ)ᵀ * ((linearGNN S W X).submatrix id ι - Y) *
            ((W ℓ.castSucc * (prefixWeightProduct W ℓ.castSucc.castSucc *
              (X * S ^ H).submatrix id ι))ᵀ)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (W ℓ.succ)ᵀ *
          ((suffixWeightProduct W ℓ.succ.succ)ᵀ * ((linearGNN S W X).submatrix id ι - Y) *
            (prefixWeightProduct W ℓ.succ.castSucc * (X * S ^ H).submatrix id ι)ᵀ) := by
          rw [← Matrix.mul_assoc (W ℓ.castSucc), hpref]

/-- The partial gradient `∂ℒ/∂W_1` annihilates `1 - colSpaceProj R` on the right
(Section 4, lines 636–640). -/
theorem partialGradLoss_first_mul_one_sub_colSpaceProj {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) :
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let G₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := partialGradLoss X S ι Y W 0
    G₁ * (1 - colSpaceProj R) = 0 := by
  intro R G₁
  have hG : G₁ = ((2 : ℝ) / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) •
      ((suffixWeightProduct W 1)ᵀ * ((linearGNN S W X).submatrix id ι - Y) * Rᵀ) :=
    partialGradLoss_first X S ι Y W
  rw [hG, Matrix.smul_mul, Matrix.mul_assoc,
    transpose_mul_one_sub_colSpaceProj R, Matrix.mul_zero, smul_zero]

end DifferentialIdentities

/-! ### 2. Scalar Mean-Value Constancy and Conservation Along ODE Trajectories -/

section ODEConservation

private noncomputable def evalWeightEntryCLM (H : ℕ) (d : Fin (H + 2) → ℕ)
    (ℓ : Fin (H + 1)) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) :
    WeightVec H d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ((weightsVecEquiv H d).symm w ℓ) i j
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }

private lemma scalar_const_on_Ico_of_derivWithin_zero {φ : ℝ → ℝ} {T : ℝ}
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt φ 0 (Ici 0) t) :
    ∀ t ∈ Ico 0 T, φ t = φ 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hs : ∀ s ∈ Icc 0 t, HasDerivWithinAt φ 0 (Icc 0 t) s := fun s hs ↦
      (hderiv s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono Icc_subset_Ici_self
    have hdiff : DifferentiableOn ℝ φ (Icc 0 t) := fun s hsmem ↦
      (hs s hsmem).differentiableWithinAt
    have hfderiv : ∀ s ∈ Icc 0 t, fderivWithin ℝ φ (Icc 0 t) s = 0 := fun s hsmem ↦ by
      have hf := (hs s hsmem).hasFDerivWithinAt
      rw [ContinuousLinearMap.toSpanSingleton_zero] at hf
      exact hf.fderivWithin ((uniqueDiffOn_Icc ht_pos) s hsmem)
    exact (convex_Icc 0 t).is_const_of_fderivWithin_eq_zero hdiff hfderiv
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩

private lemma weightsVec_entry_hasDerivWithinAt {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    {γ : ℝ → WeightVec H d} {t : ℝ}
    (hγ : HasDerivWithinAt γ (-∇ (lossOnWeightVec X S ι Y) (γ t)) (Ici 0) t)
    (ℓ : Fin (H + 1)) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) :
    HasDerivWithinAt (fun s ↦ ((weightsVecEquiv H d).symm (γ s) ℓ) i j)
      (-partialGradLoss X S ι Y ((weightsVecEquiv H d).symm (γ t)) ℓ i j) (Ici 0) t := by
  have hcomp := (evalWeightEntryCLM H d ℓ i j).hasFDerivAt.comp_hasDerivWithinAt t hγ
  refine hcomp.congr_deriv ?_
  change ((weightsVecEquiv H d).symm (-∇ (lossOnWeightVec X S ι Y) (γ t)) ℓ) i j =
    -partialGradLoss X S ι Y ((weightsVecEquiv H d).symm (γ t)) ℓ i j
  rw [map_neg, Pi.neg_apply, Matrix.neg_apply]
  congr 1
  rw [weightsVecEquiv_symm_apply]
  have hg := congrFun (gradient_lossOnWeightVec X S ι Y (γ t)) ℓ
  change ((matrixVecEquiv _ _).symm ((∇ (lossOnWeightVec X S ι Y) (γ t)).ofLp ℓ)) i j = _
  rw [hg, LinearEquiv.symm_apply_apply]

private lemma balanced_gap_entry_const_on_Ico {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    {γ : ℝ → WeightVec H d} {T : ℝ}
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-∇ (lossOnWeightVec X S ι Y) (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, ∀ (ℓ : Fin H) (i j : Fin (d ℓ.castSucc.succ)),
      let W := fun s ↦ (weightsVecEquiv H d).symm (γ s)
      (W t ℓ.castSucc * (W t ℓ.castSucc)ᵀ) i j - ((W t ℓ.succ)ᵀ * W t ℓ.succ) i j =
        (W 0 ℓ.castSucc * (W 0 ℓ.castSucc)ᵀ) i j - ((W 0 ℓ.succ)ᵀ * W 0 ℓ.succ) i j := by
  intro t ht ℓ i j
  dsimp only
  let W : ℝ → Weights H d := fun s ↦ (weightsVecEquiv H d).symm (γ s)
  have hderiv : ∀ s ∈ Ico 0 T, ∀ (m : Fin (H + 1)) (a : Fin (d m.succ)) (b : Fin (d m.castSucc)),
      HasDerivWithinAt (fun u ↦ W u m a b) (-partialGradLoss X S ι Y (W s) m a b) (Ici 0) s :=
    fun s hs m a b ↦ weightsVec_entry_hasDerivWithinAt X S ι Y (hγ s hs) m a b
  refine scalar_const_on_Ico_of_derivWithin_zero
    (φ := fun u ↦ (W u ℓ.castSucc * (W u ℓ.castSucc)ᵀ) i j - ((W u ℓ.succ)ᵀ * W u ℓ.succ) i j)
    (fun s hs ↦ ?_) t ht
  have hL : HasDerivWithinAt
      (fun u ↦ ∑ k : Fin (d ℓ.castSucc.castSucc), W u ℓ.castSucc i k * W u ℓ.castSucc j k)
      (∑ k : Fin (d ℓ.castSucc.castSucc),
        ((-partialGradLoss X S ι Y (W s) ℓ.castSucc i k) * W s ℓ.castSucc j k +
          W s ℓ.castSucc i k * (-partialGradLoss X S ι Y (W s) ℓ.castSucc j k)))
      (Ici 0) s :=
    HasDerivWithinAt.fun_sum fun k _ ↦
      (hderiv s hs ℓ.castSucc i k).mul (hderiv s hs ℓ.castSucc j k)
  have hR : HasDerivWithinAt
      (fun u ↦ ∑ k : Fin (d ℓ.succ.succ), W u ℓ.succ k i * W u ℓ.succ k j)
      (∑ k : Fin (d ℓ.succ.succ),
        ((-partialGradLoss X S ι Y (W s) ℓ.succ k i) * W s ℓ.succ k j +
          W s ℓ.succ k i * (-partialGradLoss X S ι Y (W s) ℓ.succ k j)))
      (Ici 0) s :=
    HasDerivWithinAt.fun_sum fun k _ ↦
      (hderiv s hs ℓ.succ k i).mul (hderiv s hs ℓ.succ k j)
  have hsub := hL.fun_sub hR
  have hfun : (fun u ↦
      (∑ k : Fin (d ℓ.castSucc.castSucc), W u ℓ.castSucc i k * W u ℓ.castSucc j k) -
        (∑ k : Fin (d ℓ.succ.succ), W u ℓ.succ k i * W u ℓ.succ k j)) =
      fun u ↦ (W u ℓ.castSucc * (W u ℓ.castSucc)ᵀ) i j - ((W u ℓ.succ)ᵀ * W u ℓ.succ) i j := by
    ext u
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hfun] at hsub
  refine hsub.congr_deriv ?_
  have hid1 := partialGradLoss_castSucc_mul_transpose_eq X S ι Y (W s) ℓ
  have hid2 := congrArg Matrix.transpose hid1
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose] at hid2
  have he1 := congrFun (congrFun hid1 i) j
  have he2 := congrFun (congrFun hid2 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at he1 he2
  simp only [neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

/-- Along any finite-horizon `[0, T)` trajectory `γ : ℝ → WeightVec H d` of `-∇ lossOnWeightVec`
starting at a balanced weight collection `W₀`, every point `γ t` for `t ∈ Ico 0 T` remains
balanced. -/
theorem isBalanced_on_Ico_of_derivWithin {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) {W₀ : Weights H d}
    (hW₀ : IsBalanced W₀) {T : ℝ} {γ : ℝ → WeightVec H d}
    (hγ0 : γ 0 = weightsVecEquiv H d W₀)
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-∇ (lossOnWeightVec X S ι Y) (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, IsBalanced ((weightsVecEquiv H d).symm (γ t)) := by
  intro t ht
  rw [isBalanced_iff]
  intro ℓ
  ext i j
  have hconst := balanced_gap_entry_const_on_Ico X S ι Y hγ t ht ℓ i j
  dsimp only at hconst
  have h0 : (weightsVecEquiv H d).symm (γ 0) = W₀ := by
    rw [hγ0, LinearEquiv.symm_apply_apply]
  rw [h0] at hconst
  have hbal0 := congrFun (congrFun (isBalanced_iff.mp hW₀ ℓ) i) j
  linarith

/-- Conservation of balancedness along any global gradient flow `IsGradientFlow` on `[0, ∞)`
(Section 4, lines 629–632). -/
theorem isBalanced_of_isGradientFlow {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    {X : Matrix (Fin (d 0)) V ℝ} {S : Matrix V V ℝ} {ι : L → V}
    {Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ} {W₀ : Weights H d}
    (hW₀ : IsBalanced W₀) {W : ℝ → Weights H d} (hW : IsGradientFlow X S ι Y W₀ W)
    {t : ℝ} (ht : 0 ≤ t) :
    IsBalanced (W t) := by
  obtain ⟨hW0, hWd⟩ := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W).mp hW
  have hbal := isBalanced_on_Ico_of_derivWithin X S ι Y hW₀ (T := t + 1)
    (γ := fun s ↦ weightsVecEquiv H d (W s)) (by simp [hW0])
    (fun s hs ↦ (hWd s hs.1).hasDerivWithinAt) t ⟨ht, by linarith⟩
  rwa [LinearEquiv.symm_apply_apply] at hbal

private lemma firstWeight_mul_one_sub_colSpaceProj_const_on_Ico {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    {γ : ℝ → WeightVec H d} {T : ℝ}
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-∇ (lossOnWeightVec X S ι Y) (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T,
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let Wt₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm (γ t) 0
      let W0₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm (γ 0) 0
      Wt₁ * (1 - colSpaceProj R) = W0₁ * (1 - colSpaceProj R) := by
  intro t ht R Wt₁ W0₁
  ext i j
  let W : ℝ → Matrix (Fin (d 1)) (Fin (d 0)) ℝ := fun u ↦ (weightsVecEquiv H d).symm (γ u) 0
  let P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ := 1 - colSpaceProj R
  refine scalar_const_on_Ico_of_derivWithin_zero
    (φ := fun u ↦ (W u * P) i j) (fun s hs ↦ ?_) t ht
  let G₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := partialGradLoss X S ι Y
    ((weightsVecEquiv H d).symm (γ s)) 0
  have hsum : HasDerivWithinAt
      (fun u ↦ ∑ k : Fin (d 0), W u i k * P k j)
      (∑ k : Fin (d 0), (-G₁ i k) * P k j) (Ici 0) s :=
    HasDerivWithinAt.fun_sum fun k _ ↦ by
      have hk := weightsVec_entry_hasDerivWithinAt X S ι Y (hγ s hs) 0 i k
      exact hk.mul_const (P k j)
  have hfun : (fun u ↦ ∑ k : Fin (d 0), W u i k * P k j) =
      fun u ↦ (W u * P) i j := rfl
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have h0 : -(G₁ * P) i j = 0 := by
    rw [partialGradLoss_first_mul_one_sub_colSpaceProj, Matrix.zero_apply, neg_zero]
  simpa [Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib] using h0

/-- Along any finite-horizon `[0, T)` trajectory `γ : ℝ → WeightVec H d` of `-∇ lossOnWeightVec`,
if Condition 2 holds at `W₀`, it remains true at `(weightsVecEquiv H d).symm (γ t)` for all
`t ∈ Ico 0 T` (Section 4, lines 636–640). -/
theorem firstWeight_mul_one_sub_colSpaceProj_eq_zero_on_Ico {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) {W₀ : Weights H d}
    (hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0)
    {T : ℝ} {γ : ℝ → WeightVec H d} (hγ0 : γ 0 = weightsVecEquiv H d W₀)
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (-∇ (lossOnWeightVec X S ι Y) (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T,
      let Wt₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm (γ t) 0
      Wt₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0 := by
  intro t ht Wt₁
  have hconst := firstWeight_mul_one_sub_colSpaceProj_const_on_Ico X S ι Y hγ t ht
  dsimp only at hconst
  have h0 : (weightsVecEquiv H d).symm (γ 0) = W₀ := by
    rw [hγ0, LinearEquiv.symm_apply_apply]
  rw [h0] at hconst
  exact hconst.trans hcond

/-- Conservation of Condition 2 along any global gradient flow `IsGradientFlow` on `[0, ∞)`
(Section 4, lines 636–640). -/
theorem firstWeight_mul_one_sub_colSpaceProj_eq_zero_of_isGradientFlow {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    {X : Matrix (Fin (d 0)) V ℝ} {S : Matrix V V ℝ} {ι : L → V}
    {Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ} {W₀ : Weights H d}
    (hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0)
    {W : ℝ → Weights H d} (hW : IsGradientFlow X S ι Y W₀ W) {t : ℝ} (ht : 0 ≤ t) :
    let Wt₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W t 0
    Wt₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0 := by
  intro Wt₁
  obtain ⟨hW0, hWd⟩ := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W).mp hW
  have hc := firstWeight_mul_one_sub_colSpaceProj_eq_zero_on_Ico X S ι Y hcond (T := t + 1)
    (γ := fun s ↦ weightsVecEquiv H d (W s)) (by simp [hW0])
    (fun s hs ↦ (hWd s hs.1).hasDerivWithinAt) t ⟨ht, by linarith⟩
  dsimp only at hc
  rw [LinearEquiv.symm_apply_apply] at hc
  exact hc

end ODEConservation

/-! ### 3. SVD Condition-2 Equivalence -/

section SVDConditionTwo

/-- An orthogonal matrix `U : Matrix (Fin d_x) (Fin d_x) ℝ` is a left singular matrix of
`R : Matrix (Fin d_x) L ℝ` (ordered in non-increasing singular value order) if `Uᵀ * U = 1` and
every column `U *ᵥ e_j` is an eigenvector of `R * Rᵀ` with eigenvalue `R.singularValue j ^ 2`
(Section 4, line 615). -/
@[nolint defsWithUnderscore]
def IsLeftSingularMatrix {d_x : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (R : Matrix (Fin d_x) L ℝ) (U : Matrix (Fin d_x) (Fin d_x) ℝ) : Prop :=
  Uᵀ * U = 1 ∧
    ∀ j : Fin d_x, (R * Rᵀ) *ᵥ (fun i ↦ U i j) = (R.singularValue j ^ 2) • (fun i ↦ U i j)

/-- Definitional expansion of `IsLeftSingularMatrix`. -/
theorem isLeftSingularMatrix_def {d_x : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (R : Matrix (Fin d_x) L ℝ) (U : Matrix (Fin d_x) (Fin d_x) ℝ) :
    IsLeftSingularMatrix R U =
      (Uᵀ * U = 1 ∧
        ∀ j : Fin d_x, (R * Rᵀ) *ᵥ (fun i ↦ U i j) =
          (R.singularValue j ^ 2) • (fun i ↦ U i j)) := by rfl

@[simp, grind =]
theorem isLeftSingularMatrix_iff {d_x : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    {R : Matrix (Fin d_x) L ℝ} {U : Matrix (Fin d_x) (Fin d_x) ℝ} :
    IsLeftSingularMatrix R U ↔
      Uᵀ * U = 1 ∧
        ∀ j : Fin d_x, (R * Rᵀ) *ᵥ (fun i ↦ U i j) =
          (R.singularValue j ^ 2) • (fun i ↦ U i j) := by rfl

/-- Every matrix `R : Matrix (Fin d_x) L ℝ` admits an orthogonal left singular matrix `U`
satisfying `IsLeftSingularMatrix R U`. -/
theorem exists_isLeftSingularMatrix {d_x : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (R : Matrix (Fin d_x) L ℝ) :
    ∃ U : Matrix (Fin d_x) (Fin d_x) ℝ, IsLeftSingularMatrix R U := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d_x)) = d_x := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin d_x) ℝ (EuclideanSpace ℝ (Fin d_x)) :=
    Rᵀ.toEuclideanLin.rightSingularBasis.reindex (finCongr hdim)
  let U : Matrix (Fin d_x) (Fin d_x) ℝ := Matrix.of fun i j ↦ (e j).ofLp i
  refine ⟨U, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    have hinner : ∑ k : Fin d_x, (e a).ofLp k * (e b).ofLp k = ⟪e b, e a⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [RCLike.inner_apply]
    rw [hinner]
    by_cases hab : a = b
    · subst hab
      simp [e.orthonormal.1 a]
    · simp [hab, e.orthonormal.2 (Ne.symm hab)]
  · intro j
    have hadj := Rᵀ.toEuclideanLin.adjoint_comp_self_rightSingularBasis ((finCongr hdim).symm j)
    have hcomp :
        LinearMap.adjoint Rᵀ.toEuclideanLin ∘ₗ Rᵀ.toEuclideanLin = (R * Rᵀ).toEuclideanLin := by
      rw [← toEuclideanLin_transpose_eq_adjoint, Matrix.transpose_transpose]
      ext x i
      change (R *ᵥ (Rᵀ *ᵥ x.ofLp)) i = ((R * Rᵀ) *ᵥ x.ofLp) i
      rw [Matrix.mulVec_mulVec]
    have hej : Rᵀ.toEuclideanLin.rightSingularBasis ((finCongr hdim).symm j) = e j := by
      simp [e]
    rw [hcomp, hej] at hadj
    have heig_j : (R * Rᵀ).toEuclideanLin (e j) = (R.singularValue j ^ 2) • e j := by
      refine Eq.trans hadj ?_
      change ↑(Rᵀ.toEuclideanLin.singularValues ((finCongr hdim).symm j : ℕ) ^ 2) • e j = _
      congr 1
      simp [← Matrix.singularValue_def, Matrix.singularValue_transpose]
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d_x) ↦ v.ofLp i) heig_j
    simpa [U] using hi

/-- Condition 2 equivalence (`A07_paper1.tex:615`): for any orthogonal left singular matrix `U` of
`R`, `W₁ * (1 - colSpaceProj R) = 0` holds if and only if `[W₁ * U]_{i, j} = 0` for all
`R.rank ≤ j`. -/
theorem firstWeight_mul_one_sub_colSpaceProj_eq_zero_iff_leftSingular {d_1 d_x : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L] {R : Matrix (Fin d_x) L ℝ} {U : Matrix (Fin d_x) (Fin d_x) ℝ}
    (hU : IsLeftSingularMatrix R U) (W₁ : Matrix (Fin d_1) (Fin d_x) ℝ) :
    W₁ * (1 - colSpaceProj R) = 0 ↔
      ∀ (i : Fin d_1) (j : Fin d_x), R.rank ≤ (j : ℕ) → (W₁ * U) i j = 0 := by
  classical
  obtain ⟨hUU, heig⟩ := hU
  have hUUT : U * Uᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin d_x) (Fin d_x) ℝ rfl).mp hUU
  let u : Fin d_x → EuclideanSpace ℝ (Fin d_x) := fun j ↦ WithLp.toLp 2 (fun i ↦ U i j)
  have hu_proj : ∀ j : Fin d_x,
      (1 - colSpaceProj R).toEuclideanLin (u j) = if R.rank ≤ (j : ℕ) then u j else 0 := by
    intro j
    have hsub_lin : (1 - colSpaceProj R).toEuclideanLin (u j) =
        u j - (LinearMap.range R.toEuclideanLin).starProjection (u j) := by
      have hproj : (colSpaceProj R).toEuclideanLin (u j) =
          (LinearMap.range R.toEuclideanLin).starProjection (u j) := by
        rw [colSpaceProj_eq_colProj, Matrix.toEuclideanLin_colProj]
        rfl
      rw [← hproj]
      ext i
      change ((1 - colSpaceProj R) *ᵥ (u j).ofLp) i =
        (u j).ofLp i - (colSpaceProj R *ᵥ (u j).ofLp) i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [hsub_lin]
    by_cases hj : R.rank ≤ (j : ℕ)
    · simp only [hj, ↓reduceIte]
      have hsv0 : R.singularValue j = 0 := Matrix.singularValue_eq_zero_of_rank_le hj
      have hRR : (R * Rᵀ).toEuclideanLin (u j) = 0 := by
        ext i
        have hi := congrFun (heig j) i
        simpa [u, hsv0] using hi
      have hnorm0 : ‖Rᵀ.toEuclideanLin (u j)‖ ^ 2 = 0 := by
        have hadj := toEuclideanLin_transpose_eq_adjoint R
        rw [← real_inner_self_eq_norm_sq]
        calc ⟪Rᵀ.toEuclideanLin (u j), Rᵀ.toEuclideanLin (u j)⟫_ℝ
            = ⟪Rᵀ.toEuclideanLin (u j), LinearMap.adjoint R.toEuclideanLin (u j)⟫_ℝ := by
              rw [hadj]
          _ = ⟪R.toEuclideanLin (Rᵀ.toEuclideanLin (u j)), u j⟫_ℝ :=
              LinearMap.adjoint_inner_right _ _ _
          _ = ⟪(R * Rᵀ).toEuclideanLin (u j), u j⟫_ℝ := by
              rw [← mul_toEuclideanLin_apply]
          _ = 0 := by rw [hRR, inner_zero_left]
      have hRT0 : Rᵀ.toEuclideanLin (u j) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      have horth : u j ∈ (LinearMap.range R.toEuclideanLin)ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨x, rfl⟩
        rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_transpose_eq_adjoint,
          hRT0, inner_zero_right]
      rw [(Submodule.starProjection_apply_eq_zero_iff
        (K := LinearMap.range R.toEuclideanLin)).mpr horth, sub_zero]
    · simp only [hj, ↓reduceIte]
      have hj_lt : (j : ℕ) < R.rank := lt_of_not_ge hj
      have hsv_pos : 0 < R.singularValue j := Matrix.singularValue_pos_of_lt_rank hj_lt
      have hmem : u j ∈ LinearMap.range R.toEuclideanLin := by
        refine ⟨(R.singularValue j ^ 2)⁻¹ • Rᵀ.toEuclideanLin (u j), ?_⟩
        rw [map_smul, ← mul_toEuclideanLin_apply R Rᵀ (u j)]
        have hRR : (R * Rᵀ).toEuclideanLin (u j) = (R.singularValue j ^ 2) • u j := by
          ext i
          exact congrFun (heig j) i
        rw [hRR, smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hsv_pos).ne', one_smul]
      rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  let P : Matrix (Fin d_x) (Fin d_x) ℝ := 1 - colSpaceProj R
  have hcol : ∀ (i : Fin d_1) (j : Fin d_x),
      (W₁ * P * U) i j = if R.rank ≤ (j : ℕ) then (W₁ * U) i j else 0 := by
    intro i j
    have hmul : (W₁ * P * U) i j =
        (W₁.toEuclideanLin (P.toEuclideanLin (u j))).ofLp i := by
      rw [Matrix.mul_assoc]
      change ∑ a : Fin d_x, W₁ i a * ((P * U) a j) =
        ∑ a : Fin d_x, W₁ i a * (P.toEuclideanLin (u j)).ofLp a
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
    rw [hmul]
    change (W₁.toEuclideanLin ((1 - colSpaceProj R).toEuclideanLin (u j))).ofLp i = _
    rw [hu_proj j]
    split_ifs with hj
    · rfl
    · simp
  constructor
  · intro h0 i j hj
    have he := congrFun (congrFun (congrArg (· * U) h0) i) j
    change (W₁ * P * U) i j = ((0 : Matrix (Fin d_1) (Fin d_x) ℝ) * U) i j at he
    rw [Matrix.zero_mul, Matrix.zero_apply, hcol i j] at he
    simp only [hj, ↓reduceIte] at he
    exact he
  · intro hU0
    have hmul0 : W₁ * P * U = 0 := by
      ext i j
      rw [hcol i j, Matrix.zero_apply]
      split_ifs with hj
      · exact hU0 i j hj
      · rfl
    calc W₁ * (1 - colSpaceProj R)
        = W₁ * P := rfl
      _ = W₁ * P * 1 := (Matrix.mul_one _).symm
      _ = W₁ * P * (U * Uᵀ) := by rw [hUUT]
      _ = (W₁ * P * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (0 : Matrix (Fin d_1) (Fin d_x) ℝ) * Uᵀ := by rw [hmul0]
      _ = 0 := Matrix.zero_mul _

end SVDConditionTwo

/-! ### 4. Limit Pseudoinverse Characterization -/

section LimitPseudoinverse

private def rowVec {m n : Type*} (i : m) (M : Matrix m n ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (M i)

private lemma rowVec_mul {m n p : Type*} [Fintype n] [DecidableEq n]
    (i : m) (M : Matrix m n ℝ) (R : Matrix n p ℝ) :
    rowVec i (M * R) = Rᵀ.toEuclideanLin (rowVec i M) := by
  ext l
  change (M * R) i l = (Rᵀ *ᵥ M i) l
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

private lemma rowVec_mul_matrixMoorePenrose {m n l : Type*} [DecidableEq n]
    [Fintype n] [Fintype l] [DecidableEq l]
    (Y : Matrix m l ℝ) (R : Matrix n l ℝ) (i : m) :
    rowVec i (Y * matrixMoorePenrose R) =
      (LinearMap.toContinuousLinearMap Rᵀ.toEuclideanLin).toLinearMap.moorePenroseInverse
        (rowVec i Y) := by
  classical
  rw [rowVec_mul]
  congr 1
  change (matrixMoorePenrose R)ᵀ.toEuclideanLin = Rᵀ.toEuclideanLin.moorePenroseInverse
  rw [toEuclideanLin_transpose_eq_adjoint (matrixMoorePenrose R),
    toEuclideanLin_transpose_eq_adjoint R, LinearMap.moorePenroseInverse_adjoint,
    toEuclideanLin_matrixMoorePenrose]

private lemma matrixFrobNorm_sq_eq_sum_rowVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Matrix.matrixFrobNorm M ^ 2 = ∑ i : m, ‖rowVec i M‖ ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [rowVec]

/-- If `W₁ * (1 - R) = 0` for `W₁ := W 0`, then `weightProduct W * (1 - R) = 0`. -/
theorem weightProduct_mul_one_sub_colSpaceProj_eq_zero {H : ℕ} {d : Fin (H + 2) → ℕ}
    {W : Weights H d} {R : Matrix (Fin (d 0)) (Fin (d 0)) ℝ}
    (hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W 0
      W₁ * (1 - R) = 0) :
    weightProduct W * (1 - R) = 0 := by
  let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W 0
  let S₁ : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 1)) ℝ := suffixWeightProduct W 1
  have hwp : weightProduct W = S₁ * W₁ := by
    have h0 : weightProduct W = suffixWeightProduct W (0 : Fin (H + 1)).castSucc :=
      (suffixWeightProduct_zero W).symm
    exact h0.trans (suffixWeightProduct_castSucc W 0)
  rw [hwp, Matrix.mul_assoc, hcond, Matrix.mul_zero]

/-- Any global minimizer `WStar` of `relativeLoss` satisfying Condition 2
(`W₁ * (1 - colSpaceProj R) = 0` for `W₁ := WStar 0`) has end-to-end
factorization `weightProduct WStar = Y * matrixMoorePenrose R`, whenever `0 < m` and
`d_ℓ ≥ min(d_x, d_y)` (Section 4, lines 548–553 and 634–654). -/
theorem weightProduct_eq_mul_matrixMoorePenrose_of_relLoss_zero {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) {WStar : Weights H d}
    (hrel : relativeLoss X S ι Y WStar = 0)
    (hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := WStar 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0) :
    weightProduct WStar = Y * matrixMoorePenrose ((X * S ^ H).submatrix id ι) := by
  let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
  let M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ := weightProduct WStar
  let Wopt : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ := Y * matrixMoorePenrose R
  have hm_pos' : (0 : ℝ) < ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hm_pos
  have htr : trainingLoss X S ι Y WStar = optimalTrainingLoss X S ι Y :=
    sub_eq_zero.mp ((relativeLoss_def X S ι Y WStar) ▸ hrel)
  have hls : ∀ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
      Matrix.matrixFrobNorm (M * R - Y) ^ 2 ≤ Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2 := by
    intro Wlin
    rw [trainingLoss_def, submatrix_linearGNN,
      trainingLoss_inf_eq_optimalLinear_of_le_hidden hd] at htr
    have hdiv :
        (⨅ Wlin' : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
            Matrix.matrixFrobNorm (Wlin' * R - Y) ^ 2 /
              ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) =
          (⨅ Wlin' : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
              Matrix.matrixFrobNorm (Wlin' * R - Y) ^ 2) /
            ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) := by
      simpa only [div_eq_mul_inv] using (Real.iInf_mul_of_nonneg (inv_nonneg.mpr hm_pos'.le)
        (f := fun Wlin' : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ ↦
          Matrix.matrixFrobNorm (Wlin' * R - Y) ^ 2)).symm
    change Matrix.matrixFrobNorm (M * R - Y) ^ 2 /
          ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) = _ at htr
    rw [hdiv, div_left_inj₀ hm_pos'.ne'] at htr
    rw [htr]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩ Wlin
  let Aop : EuclideanSpace ℝ (Fin (d 0)) →L[ℝ] EuclideanSpace ℝ L :=
    LinearMap.toContinuousLinearMap Rᵀ.toEuclideanLin
  have hclosed : IsClosed (Aop.toLinearMap.range : Set (EuclideanSpace ℝ L)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hMR_eq : M * R = Wopt * R := by
    ext i j
    have hM_row : ∀ z : EuclideanSpace ℝ (Fin (d 0)),
        ‖Aop (rowVec i M) - rowVec i Y‖ ≤ ‖Aop z - rowVec i Y‖ := by
      intro z
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      let Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ :=
        Matrix.of fun r c ↦ if r = i then z.ofLp c else M r c
      have hW := hls Wlin
      rw [matrixFrobNorm_sq_eq_sum_rowVec, matrixFrobNorm_sq_eq_sum_rowVec] at hW
      have hsub : ∀ N r, rowVec r (N * R - Y) = Aop (rowVec r N) - rowVec r Y := fun N r ↦ by
        ext l
        change (N * R - Y) r l = (Aop (rowVec r N) - rowVec r Y).ofLp l
        rw [Matrix.sub_apply, PiLp.sub_apply]
        congr 1
        exact congrArg (fun v : EuclideanSpace ℝ L ↦ v.ofLp l) (rowVec_mul r N R)
      simp_rw [hsub] at hW
      have hW_eq : ∀ r, r ≠ i → rowVec r Wlin = rowVec r M := fun r hr ↦ by
        ext c; simp [rowVec, Wlin, hr]
      have hW_i : rowVec i Wlin = z := by ext c; simp [rowVec, Wlin]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun r ↦ ‖Aop (rowVec r Wlin) - rowVec r Y‖ ^ 2)
          (Finset.mem_univ i)] at hW
      have hrest :
          ∑ r ∈ Finset.univ.erase i, ‖Aop (rowVec r Wlin) - rowVec r Y‖ ^ 2 =
            ∑ r ∈ Finset.univ.erase i, ‖Aop (rowVec r M) - rowVec r Y‖ ^ 2 :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hW_eq r (Finset.ne_of_mem_erase hr)]
      rw [hrest, hW_i] at hW
      linarith
    have hM_star := (ContinuousLinearMap.norm_sub_le_iff_apply_eq_starProjection
      Aop (rowVec i M) (rowVec i Y)).mp hM_row
    have hWopt_row : ∀ z : EuclideanSpace ℝ (Fin (d 0)),
        ‖Aop (rowVec i Wopt) - rowVec i Y‖ ≤ ‖Aop z - rowVec i Y‖ := by
      have hmp_eq : rowVec i Wopt = Aop.moorePenrose hclosed (rowVec i Y) := by
        rw [rowVec_mul_matrixMoorePenrose Y R i,
          ← ContinuousLinearMap.moorePenrose_eq_linearMap_moorePenroseInverse Aop hclosed]
        rfl
      rw [hmp_eq]
      exact ContinuousLinearMap.moorePenrose_isLeastSquares Aop hclosed (rowVec i Y)
    have hWopt_star := (ContinuousLinearMap.norm_sub_le_iff_apply_eq_starProjection
      Aop (rowVec i Wopt) (rowVec i Y)).mp hWopt_row
    have hrow_eq : rowVec i (M * R) = rowVec i (Wopt * R) := by
      rw [rowVec_mul, rowVec_mul]
      exact hM_star.trans hWopt_star.symm
    exact congrArg (fun v : EuclideanSpace ℝ L ↦ v.ofLp j) hrow_eq
  have hM_proj : M * colSpaceProj R = M := by
    have h0 := weightProduct_mul_one_sub_colSpaceProj_eq_zero hcond
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at h0
  have hmp_comp : matrixMoorePenrose R * R * matrixMoorePenrose R = matrixMoorePenrose R := by
    apply Matrix.toEuclideanLin.injective
    have hmp := R.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
    ext x i
    rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, toEuclideanLin_matrixMoorePenrose]
    exact congrArg (fun v : EuclideanSpace ℝ L ↦ v.ofLp i)
      (LinearMap.ext_iff.mp hmp.comp_comp_self' x)
  calc M = M * colSpaceProj R := hM_proj.symm
    _ = (M * R) * matrixMoorePenrose R := by rw [colSpaceProj_def, Matrix.mul_assoc]
    _ = (Wopt * R) * matrixMoorePenrose R := by rw [hMR_eq]
    _ = Y * (matrixMoorePenrose R * R * matrixMoorePenrose R) := by simp [Wopt, Matrix.mul_assoc]
    _ = Y * matrixMoorePenrose R := by rw [hmp_comp]

end LimitPseudoinverse

/-! ### 5. Balanced Prefix and Suffix Gram-Power Lemmas -/

section BalancedProducts

private def partialSuffixProd {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (hi : Fin (H + 1)) :
    ∀ k : Fin (H + 2), Matrix (Fin (d hi.succ)) (Fin (d k)) ℝ :=
  Fin.reverseInduction 0 fun j Q ↦
    if h : j = hi then (W j).submatrix (Fin.cast (by rw [h])) id
    else if j < hi then Q * W j
    else 0

private lemma partialSuffixProd_castSucc_eq {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (hi : Fin (H + 1)) (j : Fin (H + 1)) :
    partialSuffixProd W hi j.castSucc =
      if h : j = hi then (W j).submatrix (Fin.cast (by rw [h])) id
      else if j < hi then partialSuffixProd W hi j.succ * W j
      else 0 :=
  Fin.reverseInduction_castSucc j

private lemma partialSuffixProd_zero_eq_prefix {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (hi : Fin (H + 1)) :
    partialSuffixProd W hi (0 : Fin (H + 1)).castSucc = prefixWeightProduct W hi.succ := by
  have hseg : ∀ k : Fin (H + 1), k ≤ hi →
      partialSuffixProd W hi k.castSucc * prefixWeightProduct W k.castSucc =
        prefixWeightProduct W hi.succ := by
    intro k hk
    induction k using Fin.reverseInduction with
    | last =>
      have hki : Fin.last H = hi := le_antisymm hk (Fin.le_last _)
      subst hki
      rw [partialSuffixProd_castSucc_eq]
      simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id, ← prefixWeightProduct_succ]
    | cast j ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [partialSuffixProd_castSucc_eq]
        simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id, ← prefixWeightProduct_succ]
      · have hj_succ_le : j.succ ≤ hi := by
          rw [Fin.le_iff_val_le_val, Fin.val_succ]
          exact hlt
        have hcs : j.castSucc.succ = j.succ.castSucc := rfl
        rw [partialSuffixProd_castSucc_eq]
        simp only [hlt.ne, ↓reduceDIte, hlt, ↓reduceIte]
        rw [Matrix.mul_assoc, ← prefixWeightProduct_succ, hcs]
        exact ih hj_succ_le
  have hseg0 : partialSuffixProd W hi 0 * prefixWeightProduct W 0 =
      prefixWeightProduct W hi.succ := hseg 0 (Fin.zero_le hi)
  rwa [prefixWeightProduct_zero, Matrix.mul_one] at hseg0

private lemma mul_transpose_mul_self_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    A * (Aᵀ * A) ^ k * Aᵀ = (A * Aᵀ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc A * (Aᵀ * A) ^ (k + 1) * Aᵀ
        = (A * ((Aᵀ * A) ^ k * (Aᵀ * A))) * Aᵀ := by rw [pow_succ]
      _ = (A * (Aᵀ * A) ^ k * Aᵀ) * (A * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = (A * Aᵀ) ^ (k + 1) * (A * Aᵀ) := by rw [ih]
      _ = (A * Aᵀ) ^ (k + 2) := by rw [← pow_succ]

private lemma transpose_mul_mul_transpose_self_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    Aᵀ * (A * Aᵀ) ^ k * A = (Aᵀ * A) ^ (k + 1) := by
  simpa using mul_transpose_mul_self_pow Aᵀ k

private lemma partialSuffixProd_transpose_mul {H : ℕ} {d : Fin (H + 2) → ℕ} {W : Weights H d}
    (hW : IsBalanced W) (hi : Fin (H + 1)) (k : Fin (H + 1)) (hk : k ≤ hi) :
    (partialSuffixProd W hi k.castSucc)ᵀ * partialSuffixProd W hi k.castSucc =
      ((W k)ᵀ * W k) ^ (hi.val + 1 - k.val) := by
  induction k using Fin.reverseInduction with
  | last =>
    have hki : Fin.last H = hi := le_antisymm hk (Fin.le_last _)
    subst hki
    rw [Nat.add_sub_cancel_left, pow_one, partialSuffixProd_castSucc_eq]
    simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id]
  | cast j ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.add_sub_cancel_left, pow_one, partialSuffixProd_castSucc_eq]
      simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id]
    · have hj_succ_le : j.succ ≤ hi := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ]
        exact hlt
      have hj_le_hi : j.val + 1 ≤ hi.val := by
        simpa [Fin.le_iff_val_le_val] using hj_succ_le
      have hpow : hi.val + 1 - j.succ.val + 1 = hi.val + 1 - j.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      have hih : (partialSuffixProd W hi j.castSucc.succ)ᵀ *
          partialSuffixProd W hi j.castSucc.succ =
          (W j.castSucc * (W j.castSucc)ᵀ) ^ (hi.val + 1 - j.succ.val) := by
        rw [isBalanced_iff.mp hW j]
        exact ih hj_succ_le
      rw [partialSuffixProd_castSucc_eq]
      simp only [hlt.ne, ↓reduceDIte, hlt, ↓reduceIte]
      rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (partialSuffixProd W hi j.castSucc.succ)ᵀ
          (partialSuffixProd W hi j.castSucc.succ),
        hih, ← Matrix.mul_assoc, transpose_mul_mul_transpose_self_pow, hpow]

private lemma prefixGram_eq_of_eq {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    {k₁ k₂ : Fin (H + 2)} (hk : k₁ = k₂)
    {M : Matrix (Fin (d 0)) (Fin (d 0)) ℝ}
    (hM : (prefixWeightProduct W k₁)ᵀ * prefixWeightProduct W k₁ = M) :
    (prefixWeightProduct W k₂)ᵀ * prefixWeightProduct W k₂ = M := by
  subst hk
  exact hM

/-- For a balanced weight collection `W` with `0 < H`, the prefix product up to layer `H` satisfies
`(W_H ⋯ W_1)ᵀ * (W_H ⋯ W_1) = (W_1ᵀ * W_1) ^ H` (Section 4, Case 2, line 672). -/
theorem isBalanced_prefixWeightProduct_penultimate_transpose_mul {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hH : 0 < H) {W : Weights H d} (hW : IsBalanced W) :
    (prefixWeightProduct W (Fin.last H).castSucc)ᵀ *
        prefixWeightProduct W (Fin.last H).castSucc =
      ((W 0)ᵀ * W 0) ^ H := by
  let hi : Fin (H + 1) := ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) (Nat.lt_succ_self H)⟩
  have hhi_succ : hi.succ = (Fin.last H).castSucc := by
    ext
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, hi]
    omega
  have h1 := partialSuffixProd_zero_eq_prefix W hi
  have h2 := partialSuffixProd_transpose_mul hW hi 0 (Fin.zero_le hi)
  rw [h1, Fin.val_zero, Nat.sub_zero] at h2
  have hpow_hi : hi.val + 1 = H := by simp [hi]; omega
  rw [hpow_hi] at h2
  exact prefixGram_eq_of_eq W hhi_succ h2

private def partialPrefixProd {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (lo : Fin (H + 1)) :
    ∀ k : Fin (H + 2), Matrix (Fin (d k)) (Fin (d lo.castSucc)) ℝ :=
  Fin.induction 0 fun j P ↦
    if h : j = lo then (W j).submatrix id (Fin.cast (by rw [h]))
    else if lo < j then W j * P
    else 0

private lemma partialPrefixProd_succ_eq {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (lo : Fin (H + 1)) (j : Fin (H + 1)) :
    partialPrefixProd W lo j.succ =
      if h : j = lo then (W j).submatrix id (Fin.cast (by rw [h]))
      else if lo < j then W j * partialPrefixProd W lo j.castSucc
      else 0 :=
  Fin.induction_succ _ _ j

private lemma suffixWeightProduct_mul_eq_iff {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : Weights H d) {m : ℕ} {k : Fin (H + 2)} (hk : k = Fin.last (H + 1))
    (Q : Matrix (Fin (d k)) (Fin m) ℝ)
    (R : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℝ)
    (h : suffixWeightProduct W k * Q = R) :
    ∀ (i : Fin (d k)) (j : Fin m), Q i j = R (Fin.cast (by rw [hk]) i) j := by
  subst hk
  rw [suffixWeightProduct_last, Matrix.one_mul] at h
  intro i j
  exact congrFun (congrFun h i) j

private lemma partialPrefixProd_last_eq_suffix {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    (lo : Fin (H + 1)) :
    partialPrefixProd W lo (Fin.last H).succ = suffixWeightProduct W lo.castSucc := by
  have hseg : ∀ k : Fin (H + 1), lo ≤ k →
      suffixWeightProduct W k.succ * partialPrefixProd W lo k.succ =
        suffixWeightProduct W lo.castSucc := by
    intro k hk
    induction k using Fin.induction with
    | zero =>
      have hkl : 0 = lo := le_antisymm (Fin.zero_le _) hk
      subst hkl
      rw [partialPrefixProd_succ_eq]
      simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id, ← suffixWeightProduct_castSucc]
    | succ j ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [partialPrefixProd_succ_eq]
        simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id,
          ← suffixWeightProduct_castSucc]
      · have hlo_le_j : lo ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        rw [partialPrefixProd_succ_eq]
        simp only [hlt.ne', ↓reduceDIte, hlt, ↓reduceIte]
        rw [← Matrix.mul_assoc, ← suffixWeightProduct_castSucc, hcs]
        exact ih hlo_le_j
  have hlast := hseg (Fin.last H) (Fin.le_last _)
  have hentry := suffixWeightProduct_mul_eq_iff W
    (rfl : (Fin.last H : Fin (H + 1)).succ = Fin.last (H + 1))
    (partialPrefixProd W lo (Fin.last H).succ) (suffixWeightProduct W lo.castSucc) hlast
  ext i j
  exact hentry i j

private lemma partialPrefixProd_mul_transpose {H : ℕ} {d : Fin (H + 2) → ℕ} {W : Weights H d}
    (hW : IsBalanced W) (lo : Fin (H + 1)) (k : Fin (H + 1)) (hk : lo ≤ k) :
    partialPrefixProd W lo k.succ * (partialPrefixProd W lo k.succ)ᵀ =
      (W k * (W k)ᵀ) ^ (k.val + 1 - lo.val) := by
  induction k using Fin.induction with
  | zero =>
    have hkl : 0 = lo := le_antisymm (Fin.zero_le _) hk
    subst hkl
    have hpow0 : (0 : Fin (H + 1)).val + 1 - (0 : Fin (H + 1)).val = 1 := rfl
    rw [hpow0, pow_one, partialPrefixProd_succ_eq]
    simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id]
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.add_sub_cancel_left, pow_one, partialPrefixProd_succ_eq]
      simp only [↓reduceDIte, Fin.cast_refl, Matrix.submatrix_id_id]
    · have hlo_le_j : lo ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hle : lo.val ≤ j.val := by
        simpa [Fin.le_iff_val_le_val] using hlo_le_j
      have hpow : j.castSucc.val + 1 - lo.val + 1 = j.succ.val + 1 - lo.val := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      have hih : partialPrefixProd W lo j.succ.castSucc *
          (partialPrefixProd W lo j.succ.castSucc)ᵀ =
          ((W j.succ)ᵀ * W j.succ) ^ (j.castSucc.val + 1 - lo.val) := by
        rw [← isBalanced_iff.mp hW j]
        exact ih hlo_le_j
      rw [partialPrefixProd_succ_eq]
      simp only [hlt.ne', ↓reduceDIte, hlt, ↓reduceIte]
      rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (partialPrefixProd W lo j.succ.castSucc)
          (partialPrefixProd W lo j.succ.castSucc)ᵀ,
        hih, ← Matrix.mul_assoc, mul_transpose_mul_self_pow, hpow]

private lemma suffixGram_eq_of_eq {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d)
    {k₁ k₂ : Fin (H + 2)} (hk : k₁ = k₂)
    {M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d (Fin.last (H + 1)))) ℝ}
    (hM : suffixWeightProduct W k₁ * (suffixWeightProduct W k₁)ᵀ = M) :
    suffixWeightProduct W k₂ * (suffixWeightProduct W k₂)ᵀ = M := by
  subst hk
  exact hM

/-- For a balanced weight collection `W` with `0 < H`, the suffix product from layer `2` satisfies
`(W_{H+1} ⋯ W_2) * (W_{H+1} ⋯ W_2)ᵀ = (W_{H+1} * W_{H+1}ᵀ) ^ H`
(Section 4, Case 1, lines 659–661). -/
theorem isBalanced_suffixWeightProduct_one_mul_transpose {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hH : 0 < H) {W : Weights H d} (hW : IsBalanced W) :
    suffixWeightProduct W 1 * (suffixWeightProduct W 1)ᵀ =
      (W (Fin.last H) * (W (Fin.last H))ᵀ) ^ H := by
  let lo : Fin (H + 1) := ⟨1, Nat.succ_lt_succ hH⟩
  have hlo_cast : lo.castSucc = 1 := by
    ext
    change (1 : ℕ) = 1 % (H + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  have h1 := partialPrefixProd_last_eq_suffix W lo
  have h2 := partialPrefixProd_mul_transpose hW lo (Fin.last H) (Fin.le_last lo)
  rw [h1, Fin.val_last] at h2
  have hpow_lo : H + 1 - lo.val = H := by simp [lo]
  rw [hpow_lo] at h2
  exact suffixGram_eq_of_eq W hlo_cast h2

end BalancedProducts

end Papers.arxiv_2501_14440
