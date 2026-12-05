module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2511_19163.Appendix
public import Papers.arxiv_2511_19163.Subproblem
public import TauCeti.Analysis.Matrix.Spectrum

import PaperLib.Optimization.FirstOrder.GroupSparse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Proximal Bounds and Closed-Form Block Soft-Thresholding Updates

This module formalizes Remarks 2 and 3 of Section 3.1 ("Subproblem computation") of Wanqin Nie, Kai
Tu, Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm for solving group sparse
nonconvex optimization models"*, `arXiv:2511.19163v1`, under standard Lean axioms. It proves the
spectral majorization `λ_max(A_k^T A_k) ≤ L̄` and positive semidefiniteness of `ρ I - β A_k^T A_k`
for `ρ ≥ L̄ β` (Remark 2), establishes the quadratic completion and repaired closed-form block
soft-thresholding characterization for Step 3 of Algorithm 2 (Remark 3), and constructs a genuine
model counterexample refuting the literal threshold-guard typo in `main.tex:618`.

## Source correspondence & errata

- Remark 2 (`\label{remarkforbanzhengding}`, `main.tex:600-607`): `maxEigTransposeMulSelf`,
  `girBarL`, `norm_matVecLp_sq_le_maxEigTransposeMulSelf`, `maxEig_transpose_mul_self_pos`,
  `girBarL_pos`, `girBarL_mul_pos`, `maxEig_girMatrix_le_girBarL`,
  `posSemidef_girProxOp_of_barL_le`, `posSemidef_girProxOp_barL_mul`.
- Remark 3 (`main.tex:609-622`): `girAdmmCenter`, `isMinOn_girAdmmStepX_iff_sum_groupBlock`,
  `isMinOn_girAdmmStepX_iff_groupBlock_ite`, `exists_counterexample_remark3_literal_guard`,
  `exists_counterexample_remark3_literal_guard_of_nonDegenerate`.
  *Erratum (`main.tex:618`)*: the threshold guard prints `‖x^{k,l}_{𝒢_i}‖ ≥ (ω^k_𝒢)_i / ρ` instead
  of `‖v^{k,l}_{𝒢_i}‖ ≥ (ω^k_𝒢)_i / ρ`; repaired above and refuted literally.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

variable {m n q : ℕ}

/-! ### 1. Remark 2: Spectral bounds and semi-proximal positive semidefiniteness -/

/-- Largest eigenvalue `λ_max(A^T A)` of `A^T A` (`0` when `n = 0`). -/
def maxEigTransposeMulSelf (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ⨆ j : Fin n, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j

/-- Definitional unfolding of `maxEigTransposeMulSelf`. -/
theorem maxEigTransposeMulSelf_def (A : Matrix (Fin m) (Fin n) ℝ) :
    maxEigTransposeMulSelf A =
      ⨆ j : Fin n, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j := by rfl

private lemma ciSup_eq_finset_sup' {k : ℕ} (hk : 0 < k) (g : Fin k → ℝ) :
    (⨆ i : Fin k, g i) = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ g := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact le_antisymm (ciSup_le fun i ↦ Finset.le_sup' g (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Set.Finite.bddAbove (Set.finite_range g)) i)

/-- For `0 < n`, `maxEigTransposeMulSelf A` coincides with `Finset.univ.sup'` over the eigenvalues
of `A^T A`. -/
theorem maxEigTransposeMulSelf_eq_sup' (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    maxEigTransposeMulSelf A =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues :=
  ciSup_eq_finset_sup' hn _

/-- Spectral majorization constant
`L̄ = (max_i φ_+'((a_i^T x^k - b_i)^2)) · λ_max(A^T A)`. -/
def girBarL (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⨆ i : Fin m, derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2)) *
    (⨆ j : Fin n, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j)

/-- Definitional unfolding of `girBarL`. -/
theorem girBarL_def (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) :
    girBarL φ A b xk =
      (⨆ i : Fin m, derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2)) *
        (⨆ j : Fin n, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j) := by rfl

/-- For `0 < m` and `0 < n`, `girBarL` equals the product of the finite maxima
`Finset.univ.sup'`. -/
theorem girBarL_eq_sup' (hm : 0 < m) (hn : 0 < n) (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    girBarL φ A b xk =
      (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun i : Fin m ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2))) *
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues) := by
  rw [girBarL_def, ciSup_eq_finset_sup' hm, ciSup_eq_finset_sup' hn]

private lemma maxEigTransposeMulSelf_nonneg (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ maxEigTransposeMulSelf A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxEigTransposeMulSelf_def]
  · rw [maxEigTransposeMulSelf_eq_sup' hn]
    exact le_trans (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A ⟨0, hn⟩)
      (Finset.le_sup' (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
        (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

private lemma norm_matVecLp_sq_eq_inner_toEuclideanLin (M : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ‖matVecLp M d‖ ^ 2 = ⟪d, (Mᴴ * M).toEuclideanLin d⟫_ℝ := by
  have hconj : Mᴴ = Mᵀ := rfl
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
    matVecLp_adjoint, ← ContinuousLinearMap.comp_apply, ← matVecLp_mul, hconj, matVecLp_def]
  rfl

/-- Rayleigh quotient upper bound `‖M d‖^2 ≤ λ_max(M^T M) ‖d‖^2` for any `m × n` real matrix `M`.
-/
theorem norm_matVecLp_sq_le_maxEigTransposeMulSelf (M : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ‖matVecLp M d‖ ^ 2 ≤ maxEigTransposeMulSelf M * ‖d‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim d 0]; simp
  · let hH := Matrix.isHermitian_conjTranspose_mul_self M
    let e := hH.eigenvectorBasis
    have hnorm : ‖d‖ ^ 2 = ∑ j : Fin n, ‖e.repr d j‖ ^ 2 := by
      rw [← e.repr.norm_map d, EuclideanSpace.norm_sq_eq]
    rw [norm_matVecLp_sq_eq_inner_toEuclideanLin M d]
    conv_lhs => rw [← e.sum_repr d]
    rw [hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (e.repr d), hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [maxEigTransposeMulSelf_def]
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range hH.eigenvalues)) j

/-- Under `IsModelAssumption`, full row rank of `A` implies `0 < λ_max(A^T A)`. -/
theorem maxEig_transpose_mul_self_pos {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) :
    0 < maxEigTransposeMulSelf A := by
  have hb : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h.b_ne_zero)
  have hle := norm_matVecLp_sq_le_maxEigTransposeMulSelf A (pinvVec A b)
  rw [matVecLp_pinvVec h.2.2.1 b] at hle
  by_contra hnot
  linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnot) (sq_nonneg ‖pinvVec A b‖)]

/-- Under `IsModelAssumption` and `xk ∈ feasibleSet`, `0 < girBarL φ A b xk`. -/
theorem girBarL_pos {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) : 0 < girBarL φ A b xk := by
  rw [girBarL_def, ← maxEigTransposeMulSelf_def]
  refine mul_pos ?_ (maxEig_transpose_mul_self_pos h)
  rw [ciSup_eq_finset_sup' h.m_pos]
  by_contra hnot
  have hall0 : ∀ i : Fin m, derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2) = 0 :=
    fun i ↦ le_antisymm (le_trans (Finset.le_sup'
      (fun j : Fin m ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A j, xk⟫_ℝ - b j) ^ 2))
      (Finset.mem_univ i)) (not_lt.mp hnot)) (h.2.1.derivWithin_nonneg (sq_nonneg _))
  have hsum_ge : ∑ i : Fin m, φ ((b i) ^ 2) ≤ residualLoss φ A b xk := by
    rw [residualLoss_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦
      ((h.2.1.derivWithin_eq_zero_iff_forall_le (sq_nonneg _)).mp (hall0 i)) _ (sq_nonneg _)
  linarith [mem_feasibleSet_iff.mp hxk, h.2.2.2.2]

/-- Under `IsModelAssumption`, `xk ∈ feasibleSet`, and `0 < β`, `0 < girBarL φ A b xk * β`. -/
theorem girBarL_mul_pos {ψ φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) {β : ℝ} (hβ : 0 < β) : 0 < girBarL φ A b xk * β :=
  mul_pos (girBarL_pos h hxk) hβ

/-- **Spectral domination `λ_max(A_k^T A_k) ≤ L̄`**: under `IsLossPhi φ`, `‖A_k d‖^2 ≤ L̄ ‖d‖^2` for
all `d`, and every eigenvalue of `A_k^T A_k` is at most `L̄`. -/
theorem maxEig_girMatrix_le_girBarL {φ : ℝ → ℝ} (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) :
    (∀ d : EuclideanSpace ℝ (Fin n),
      ‖matVecLp (girMatrix φ A b xk) d‖ ^ 2 ≤ girBarL φ A b xk * ‖d‖ ^ 2) ∧
    (∀ j : Fin n,
      (Matrix.isHermitian_conjTranspose_mul_self (girMatrix φ A b xk)).eigenvalues j ≤
        girBarL φ A b xk) ∧
    maxEigTransposeMulSelf (girMatrix φ A b xk) ≤ girBarL φ A b xk := by
  let w : Fin m → ℝ := fun i ↦ derivWithin φ (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2)
  let Mφ : ℝ := ⨆ i : Fin m, w i
  have hMφ_nn : 0 ≤ Mφ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Mφ]
    · dsimp [Mφ]; rw [ciSup_eq_finset_sup' hm]
      exact le_trans (hφ.derivWithin_nonneg (sq_nonneg _))
        (Finset.le_sup' w (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  have hquad : ∀ d : EuclideanSpace ℝ (Fin n),
      ‖matVecLp (girMatrix φ A b xk) d‖ ^ 2 ≤ girBarL φ A b xk * ‖d‖ ^ 2 := fun d ↦ by
    have hlhs : ‖matVecLp (girMatrix φ A b xk) d‖ ^ 2 ≤ Mφ * ‖matVecLp A d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [matVecLp_apply, matVecLp_apply, rowVec_girMatrix, real_inner_smul_left,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, girUpsilon_apply,
        girRes_apply, Real.sq_sqrt (hφ.derivWithin_nonneg (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range w)) i) (sq_nonneg _)
    refine hlhs.trans ?_
    rw [girBarL_def, ← maxEigTransposeMulSelf_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_matVecLp_sq_le_maxEigTransposeMulSelf A d) hMφ_nn
  have heig : ∀ j : Fin n,
      (Matrix.isHermitian_conjTranspose_mul_self (girMatrix φ A b xk)).eigenvalues j ≤
        girBarL φ A b xk := fun j ↦ by
    let hHk := Matrix.isHermitian_conjTranspose_mul_self (girMatrix φ A b xk)
    have hn := hHk.eigenvectorBasis.orthonormal.1 j
    have hle := hquad (hHk.eigenvectorBasis j)
    rw [norm_matVecLp_sq_eq_inner_toEuclideanLin, hHk.toEuclideanLin_eigenvectorBasis j,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      RCLike.ofReal_real_eq_id, id_eq] at hle
    rwa [mul_one] at hle
  refine ⟨hquad, heig, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show maxEigTransposeMulSelf (girMatrix φ A b xk) = 0 by simp [maxEigTransposeMulSelf_def],
      girBarL_def, ← maxEigTransposeMulSelf_def]
    exact mul_nonneg hMφ_nn (maxEigTransposeMulSelf_nonneg A)
  · rw [maxEigTransposeMulSelf_eq_sup' hn]; exact Finset.sup'_le _ _ fun j _ ↦ heig j

/-- **Positive semidefiniteness of `ρ I - β A_k^T A_k` for `L̄ β ≤ ρ`**: both as a matrix
(`Matrix.PosSemidef`) and as the Hilbert operator `girProxOp`. -/
theorem posSemidef_girProxOp_of_barL_le {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n))
    {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : girBarL φ A b xk * β ≤ ρ) :
    (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) -
      β • ((girMatrix φ A b xk)ᵀ * girMatrix φ A b xk)).PosSemidef ∧
    ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ := by
  have hop : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ := fun d ↦ by
    rw [girProxOp_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h1 := mul_le_mul_of_nonneg_left ((maxEig_girMatrix_le_girBarL hφ A b xk).1 d) hβ
    have h2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg ‖d‖)
    linarith
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩, hop⟩
  · have h1 : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.isHermitian_one]
    have h2 : (β • ((girMatrix φ A b xk)ᵀ * girMatrix φ A b xk)).IsHermitian := by
      have hct : (girMatrix φ A b xk)ᵀ = (girMatrix φ A b xk)ᴴ := rfl
      rw [hct, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (Matrix.isHermitian_conjTranspose_mul_self (girMatrix φ A b xk)).eq]
    exact h1.sub h2
  · let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hdd : v ⬝ᵥ v = ⟪d, d⟫_ℝ := by
      rw [dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
    have hMd : (girMatrix φ A b xk *ᵥ v) ⬝ᵥ (girMatrix φ A b xk *ᵥ v) =
        ⟪matVecLp (girMatrix φ A b xk) d, matVecLp (girMatrix φ A b xk) d⟫_ℝ := by
      rw [dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmv : matVecLp (girMatrix φ A b xk) d i = (girMatrix φ A b xk *ᵥ v) i := by
        rw [matVecLp_def]; rfl
      rw [RCLike.inner_apply, conj_trivial, hmv]
    have hd_eq : star v ⬝ᵥ ((ρ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        β • ((girMatrix φ A b xk)ᵀ * girMatrix φ A b xk)) *ᵥ v) =
        ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ := by
      have hstar : star v = v := rfl
      rw [hstar, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        girProxOp_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.comp_apply, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hdd, hMd]
    rw [hd_eq]; exact hop d

/-- Specialization of `posSemidef_girProxOp_of_barL_le` at the spectral majorization parameter
`ρ = girBarL φ A b xk * β`. -/
theorem posSemidef_girProxOp_barL_mul {φ : ℝ → ℝ} (hφ : IsLossPhi φ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    ((girBarL φ A b xk * β) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      β • ((girMatrix φ A b xk)ᵀ * girMatrix φ A b xk)).PosSemidef ∧
    ∀ d : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪d, girProxOp φ A b xk β (girBarL φ A b xk * β) d⟫_ℝ :=
  posSemidef_girProxOp_of_barL_le hφ A b xk hβ le_rfl

/-! ### 2. Remark 3: Quadratic completion, repaired block soft-thresholding, and guard typo -/

/-- Proximal center
`v^{k,l} = x^{k,l} - (β / ρ) A_k^T (A_k x^{k,l} - b^k - u^{k,l} - z^{k,l} / β)` for the
semi-proximal `x`-subproblem update. -/
def girAdmmCenter (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) (xPrev : EuclideanSpace ℝ (Fin n))
    (uPrev zPrev : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  xPrev - (β / ρ) • matVecLp (girMatrix φ A b xk)ᵀ
    (matVecLp (girMatrix φ A b xk) xPrev - girRhs φ A b xk - uPrev - (1 / β) • zPrev)

/-- Definitional unfolding of `girAdmmCenter`. -/
theorem girAdmmCenter_def (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xk : EuclideanSpace ℝ (Fin n)) (β ρ : ℝ) (xPrev : EuclideanSpace ℝ (Fin n))
    (uPrev zPrev : EuclideanSpace ℝ (Fin m)) :
    girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev =
      xPrev - (β / ρ) • matVecLp (girMatrix φ A b xk)ᵀ
        (matVecLp (girMatrix φ A b xk) xPrev - girRhs φ A b xk - uPrev - (1 / β) • zPrev) := by
  rfl

private lemma girOmega_nonneg {ψ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ) (𝒢 : Fin q → Finset (Fin n))
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin q) : 0 ≤ girOmega ψ 𝒢 xk i := by
  rw [girOmega_apply]; exact (hψ.derivWithin_pos (norm_nonneg _)).le

private lemma girAdmm_stepX_quad_diff (φ : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xk : EuclideanSpace ℝ (Fin n)) {β ρ : ℝ}
    (hβ : β ≠ 0) (hρ : ρ ≠ 0) (xPrev : EuclideanSpace ℝ (Fin n))
    (uPrev zPrev : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    let Ak := girMatrix φ A b xk; let bk := girRhs φ A b xk
    let v := girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev
    (-⟪zPrev, matVecLp Ak x - uPrev - bk⟫_ℝ +
        (β / 2) * ‖matVecLp Ak x - uPrev - bk‖ ^ 2 +
        (1 / 2) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ) =
      (ρ / 2) * ‖x - v‖ ^ 2 +
        (-⟪zPrev, matVecLp Ak xPrev - uPrev - bk⟫_ℝ +
          (β / 2) * ‖matVecLp Ak xPrev - uPrev - bk‖ ^ 2 - (ρ / 2) * ‖xPrev - v‖ ^ 2) := by
  intro Ak bk v
  set d := x - xPrev; set r₀ := matVecLp Ak xPrev - bk - uPrev
  have hr_eq : matVecLp Ak x - uPrev - bk = r₀ + matVecLp Ak d := by
    dsimp [d, r₀]; rw [map_sub]; abel
  have hprox : ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ = ρ * ‖d‖ ^ 2 - β * ‖matVecLp Ak d‖ ^ 2 := by
    rw [girProxOp_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hlin : ∀ y, ⟪y, matVecLp Ak d⟫_ℝ = ⟪d, matVecLp Akᵀ y⟫_ℝ := fun y ↦ by
    rw [← matVecLp_adjoint, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hdv : ρ * ⟪d, xPrev - v⟫_ℝ = β * ⟪d, matVecLp Akᵀ r₀⟫_ℝ - ⟪d, matVecLp Akᵀ zPrev⟫_ℝ := by
    rw [show xPrev - v = (β / ρ) • matVecLp Akᵀ (r₀ - (1 / β) • zPrev) by
        dsimp [v, girAdmmCenter, Ak, bk, r₀]; abel,
      map_sub, map_smul, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    field_simp [hβ, hρ]
  rw [hr_eq, show matVecLp Ak xPrev - uPrev - bk = r₀ by dsimp [r₀]; abel,
    show x - v = d + (xPrev - v) by dsimp [d]; abel, hprox, inner_add_right, norm_add_sq_real,
    norm_add_sq_real, hlin zPrev, hlin r₀]
  linear_combination -hdv

/-- **Quadratic completion of the semi-proximal `x`-subproblem**: for `IsPenaltyPsi ψ`,
`IsGroupPartition 𝒢`, `β ≠ 0`, `0 < ρ`, and `uPrev ∈ girBall φ A b σ xk`, `xNext` minimizes the
semi-proximal `x`-subproblem objective if and only if `xNext` minimizes the separable group-block
proximal objective around `girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev`. -/
theorem isMinOn_girAdmmStepX_iff_sum_groupBlock {ψ φ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) {β ρ : ℝ}
    (hβ : β ≠ 0) (hρ : 0 < ρ) (xPrev : EuclideanSpace ℝ (Fin n))
    {uPrev : EuclideanSpace ℝ (Fin m)} (hu : uPrev ∈ girBall φ A b σ xk)
    (zPrev : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x uPrev zPrev +
        (((1 / 2 : ℝ) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ : ℝ) : EReal))
      Set.univ xNext ↔
    IsMinOn (fun x ↦ ∑ i : Fin q,
        ((girOmega ψ 𝒢 xk i / ρ) * ‖groupBlock 𝒢 i x‖ +
          (1 / 2) *
            ‖groupBlock 𝒢 i x - groupBlock 𝒢 i (girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev)‖ ^
              2))
      Set.univ xNext := by
  let v := girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev
  let C : ℝ := -⟪zPrev, matVecLp (girMatrix φ A b xk) xPrev - uPrev - girRhs φ A b xk⟫_ℝ +
    (β / 2) * ‖matVecLp (girMatrix φ A b xk) xPrev - uPrev - girRhs φ A b xk‖ ^ 2 -
    (ρ / 2) * ‖xPrev - v‖ ^ 2
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∑ i : Fin q, ((girOmega ψ 𝒢 xk i / ρ) * ‖groupBlock 𝒢 i x‖ +
      (1 / 2) * ‖groupBlock 𝒢 i x - groupBlock 𝒢 i v‖ ^ 2)
  have hfun : ∀ x, girAugLag ψ φ 𝒢 A b σ xk β x uPrev zPrev +
        (((1 / 2 : ℝ) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ : ℝ) : EReal) =
      ((ρ * S x + C : ℝ) : EReal) := fun x ↦ by
    rw [girAugLag_def, VariationalAnalysis.charIndicator_of_mem hu, add_zero, add_assoc,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      weightedGroupL1_eq_sum_of_nonneg (girOmega_nonneg hψ 𝒢 xk)]
    have hqd := girAdmm_stepX_quad_diff φ A b xk hβ hρ.ne' xPrev uPrev zPrev x
    have hnorm : ‖x - v‖ ^ 2 = ∑ i : Fin q, ‖groupBlock 𝒢 i x - groupBlock 𝒢 i v‖ ^ 2 := by
      rw [← sum_norm_groupBlock_sq_eq h𝒢 (x - v)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [groupBlock_sub]
    have hS : ρ * S x =
        (∑ i : Fin q, girOmega ψ 𝒢 xk i * ‖groupBlock 𝒢 i x‖) + (ρ / 2) * ‖x - v‖ ^ 2 := by
      dsimp [S]
      rw [hnorm, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hρ.ne']
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp [C, v] at hqd hS ⊢; linarith
  simp only [isMinOn_univ_iff, hfun, EReal.coe_le_coe_iff]
  change (∀ x, ρ * S xNext + C ≤ ρ * S x + C) ↔ ∀ x, S xNext ≤ S x
  exact forall_congr' fun x ↦ ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hρ,
    fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hρ.le]⟩

/-- **Closed-form block soft-thresholding for the semi-proximal `x`-subproblem**: with the
threshold guard evaluated at `‖groupBlock 𝒢 i v^{k,l}‖` rather than `‖groupBlock 𝒢 i x^{k,l}‖`,
`xNext` uniquely minimizes the semi-proximal `x`-subproblem objective. -/
theorem isMinOn_girAdmmStepX_iff_groupBlock_ite {ψ φ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (xk : EuclideanSpace ℝ (Fin n)) {β ρ : ℝ}
    (hβ : β ≠ 0) (hρ : 0 < ρ) (xPrev : EuclideanSpace ℝ (Fin n))
    {uPrev : EuclideanSpace ℝ (Fin m)} (hu : uPrev ∈ girBall φ A b σ xk)
    (zPrev : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x uPrev zPrev +
        (((1 / 2 : ℝ) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ : ℝ) : EReal))
      Set.univ xNext ↔
    ∀ i : Fin q, groupBlock 𝒢 i xNext =
      if girOmega ψ 𝒢 xk i / ρ ≤
          ‖groupBlock 𝒢 i (girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev)‖ then
        (1 - (girOmega ψ 𝒢 xk i / ρ) /
            ‖groupBlock 𝒢 i (girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev)‖) •
          groupBlock 𝒢 i (girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev)
      else 0 := by
  rw [isMinOn_girAdmmStepX_iff_sum_groupBlock hψ h𝒢 A b σ xk hβ hρ xPrev hu zPrev xNext]
  let v := girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev
  let θ : Fin q → ℝ := fun i ↦ girOmega ψ 𝒢 xk i / ρ
  have hθ : ∀ i, 0 ≤ θ i := fun i ↦ div_nonneg (girOmega_nonneg hψ 𝒢 xk i) hρ.le
  let bStar : PiLp 2 (fun i : Fin q ↦ EuclideanSpace ℝ (𝒢 i)) := WithLp.toLp 2 fun i ↦
    if θ i ≤ ‖groupBlock 𝒢 i v‖ then (1 - θ i / ‖groupBlock 𝒢 i v‖) • groupBlock 𝒢 i v else 0
  let xStar : EuclideanSpace ℝ (Fin n) := (toGroupPiLp h𝒢).symm bStar
  have hite_eq : ∀ i, bStar i = max (1 - θ i / ‖groupBlock 𝒢 i v‖) 0 • groupBlock 𝒢 i v :=
    fun i ↦ by
      change (if θ i ≤ ‖groupBlock 𝒢 i v‖ then _ else 0) = _
      split_ifs with hle <;> by_cases hv0 : groupBlock 𝒢 i v = 0
      · simp [hv0]
      · rw [max_eq_left (sub_nonneg.mpr ((div_le_one (norm_pos_iff.mpr hv0)).mpr hle))]
      · simp [hv0]
      · rw [max_eq_right (by linarith [(one_lt_div (norm_pos_iff.mpr hv0)).mpr (not_le.mp hle)]),
          zero_smul]
  have hsum_gap : ∀ x : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin q, (θ i * ‖groupBlock 𝒢 i xStar‖ +
          (1 / 2) * ‖groupBlock 𝒢 i xStar - groupBlock 𝒢 i v‖ ^ 2)) +
        (1 / 2) * ‖x - xStar‖ ^ 2 ≤
      ∑ i : Fin q, (θ i * ‖groupBlock 𝒢 i x‖ +
        (1 / 2) * ‖groupBlock 𝒢 i x - groupBlock 𝒢 i v‖ ^ 2) := fun x ↦ by
    have hnorm : (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 =
        ∑ i : Fin q, (1 / 2 : ℝ) * ‖groupBlock 𝒢 i x - bStar i‖ ^ 2 := by
      rw [← sum_norm_groupBlock_sq_eq h𝒢 (x - xStar), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [groupBlock_sub, groupBlock_toGroupPiLp_symm]
    rw [hnorm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [groupBlock_toGroupPiLp_symm]
    let p1 : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℝ (𝒢 i)) :=
      WithLp.toLp 2 fun _ ↦ groupBlock 𝒢 i v
    let z1 : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℝ (𝒢 i)) :=
      WithLp.toLp 2 fun _ ↦ groupBlock 𝒢 i x
    have hg := Optimization.prox_gap_blockSoftThreshold (hθ i) p1 z1
    have hp1 : (Optimization.blockSoftThreshold (θ i) p1) () = bStar i := by
      rw [Optimization.blockSoftThreshold_apply, hite_eq i]
    have hn1 : ‖p1 - Optimization.blockSoftThreshold (θ i) p1‖ ^ 2 =
        ‖bStar i - groupBlock 𝒢 i v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, WithLp.ofLp_sub, Pi.sub_apply, hp1,
        norm_sub_rev]
    have hn2 : ‖z1 - Optimization.blockSoftThreshold (θ i) p1‖ ^ 2 =
        ‖groupBlock 𝒢 i x - bStar i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, WithLp.ofLp_sub, Pi.sub_apply, hp1]
    have hn3 : ‖p1 - z1‖ ^ 2 = ‖groupBlock 𝒢 i x - groupBlock 𝒢 i v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, WithLp.ofLp_sub, Pi.sub_apply, norm_sub_rev]
    rw [Optimization.weightedGroupL21_def, Optimization.weightedGroupL21_def,
      Fintype.sum_unique, Fintype.sum_unique, hp1, hn1, hn2, hn3] at hg
    linarith
  rw [isMinOn_univ_iff]
  change (∀ x, ∑ i, (θ i * ‖groupBlock 𝒢 i xNext‖ + _) ≤ ∑ i, (θ i * ‖groupBlock 𝒢 i x‖ + _)) ↔
    ∀ i, groupBlock 𝒢 i xNext = bStar i
  rw [show ((∀ i, groupBlock 𝒢 i xNext = bStar i) ↔ xNext = xStar) by
    rw [eq_iff_forall_groupBlock_eq h𝒢]
    exact forall_congr' fun i ↦ by rw [groupBlock_toGroupPiLp_symm]]
  refine ⟨fun hmin ↦ ?_, fun h x ↦ by subst h; linarith [hsum_gap x, sq_nonneg ‖x - xStar‖]⟩
  have hsq : ‖xNext - xStar‖ ^ 2 ≤ 0 := by linarith [hmin xStar, hsum_gap xNext]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Canonical single-block partition on `Fin 1`. -/
lemma singleton_isGroupPartition :
    IsGroupPartition (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 1))) :=
  ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun idx ↦ ⟨0, Finset.mem_univ idx⟩⟩

/-- Squared group-block norm identity on `EuclideanSpace ℝ (Fin 1)`. -/
lemma norm_groupBlock_singleton_sq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖groupBlock (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 1))) 0 v‖ ^ 2 = (v 0) ^ 2 := by
  have h := sum_norm_groupBlock_sq_eq singleton_isGroupPartition v
  rw [Fin.sum_univ_one] at h
  rw [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma derivWithin_linearLoss_Ici {t : ℝ} (ht : 0 ≤ t) :
    derivWithin linearLoss (Set.Ici 0) t = 1 := by
  rw [linearLoss_def, derivWithin_id' t (Set.Ici 0) (uniqueDiffOn_Ici 0 t ht)]

private lemma derivWithin_logPenalty_one_zero :
    derivWithin (logPenalty 1) (Set.Ici 0) 0 = 1 := by
  have h1 : Tendsto (deriv (logPenalty 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have ht : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_pos
    have hpos : 0 < 1 + t / 1 := by linarith [Set.mem_Ioi.mp ht_pos]
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / 1))
        ((1 + t / 1)⁻¹ * (0 + 1 / 1)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp t
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const 1))
    refine ((hlog.congr_of_eventuallyEq ?_).congr_deriv (by ring)).deriv.symm
    filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp ht_pos)] with u hu
    exact logPenalty_of_nonneg (le_of_lt hu)
  exact ((isPenaltyPsi_logPenalty zero_lt_one).isLossPhi.hasDerivWithinAt_zero_of_tendsto
    h1).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Positivity and unit upper bound for `girOmega (logPenalty 1)` on `Fin 1`. -/
lemma girOmega_log_one_bounds (xk : EuclideanSpace ℝ (Fin 1)) :
    let 𝒢 : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    0 < girOmega (logPenalty 1) 𝒢 xk 0 ∧ girOmega (logPenalty 1) 𝒢 xk 0 ≤ 1 := by
  intro 𝒢; have hψ := isPenaltyPsi_logPenalty zero_lt_one
  refine ⟨by rw [girOmega_apply]; exact hψ.derivWithin_pos (norm_nonneg _), ?_⟩
  rw [girOmega_apply]
  exact (hψ.antitoneOn_derivWithin (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)).trans_eq derivWithin_logPenalty_one_zero

/-- Explicit scalar model instance satisfying `IsModelAssumption`, `IsSigmaNonDegenerate`, and
feasibility of `b = (2)`. -/
lemma modelAssumption_one_dim :
    IsModelAssumption (logPenalty 1) linearLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (WithLp.toLp 2 ![(2 : ℝ)]) 1 ∧
      IsSigmaNonDegenerate linearLoss 1 1 ∧
      (WithLp.toLp 2 ![(2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈
        feasibleSet linearLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![(2 : ℝ)]) 1 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
  have hmod : IsModelAssumption (logPenalty 1) linearLoss A b 1 :=
    ⟨isPenaltyPsi_logPenalty zero_lt_one, isLossPhi_linearLoss,
      by rw [Matrix.rank_one, Fintype.card_fin], zero_lt_one,
      by simp only [Fin.sum_univ_one, linearLoss_apply, b, Matrix.cons_val_zero]; norm_num⟩
  have hlsup : lossSupEReal linearLoss = ⊤ := by
    rw [lossSupEReal_def, eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      have h0 : ((0 : ℝ) : EReal) ≤ ⨆ t ∈ Set.Ici (0 : ℝ), (linearLoss t : EReal) := by
        simpa only [linearLoss_apply] using
          le_iSup₂ (f := fun t (_ : t ∈ Set.Ici (0 : ℝ)) ↦ (linearLoss t : EReal)) (0 : ℝ) le_rfl
      exact lt_of_lt_of_le EReal.bot_lt_zero h0
    | top => exact (lt_irrefl _ hc).elim
    | coe r =>
      have hle : ((max 0 (r + 1) : ℝ) : EReal) ≤
          ⨆ t ∈ Set.Ici (0 : ℝ), (linearLoss t : EReal) := by
        simpa only [linearLoss_apply] using
          le_iSup₂ (f := fun t (_ : t ∈ Set.Ici (0 : ℝ)) ↦ (linearLoss t : EReal))
            (max 0 (r + 1)) (le_max_left 0 (r + 1))
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (lt_add_one r)
        (le_max_right 0 (r + 1)))) hle
  have hxk : b ∈ feasibleSet linearLoss A b 1 := by
    rw [mem_feasibleSet_iff, residualLoss_linearLoss, matVecLp_one,
      ContinuousLinearMap.id_apply, sub_self, norm_zero]; norm_num
  refine ⟨hmod, isSigmaNonDegenerate_iff.mpr fun k hk ↦ ?_, hxk⟩
  have hk1 : k = 1 := le_antisymm (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1
  subst hk1; rw [hlsup, Nat.cast_one, one_mul]; exact EReal.coe_ne_top 1

/-- Subproblem matrix, right-hand side, radius, and spectral bound for the scalar `linearLoss`
instance. -/
lemma one_dim_gir_data (xk : EuclideanSpace ℝ (Fin 1)) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    girMatrix linearLoss A b xk = 1 ∧ girRhs linearLoss A b xk = b ∧
      girSigma linearLoss A b 1 xk = 1 ∧ girBarL linearLoss A b xk = 1 := by
  intro A b
  have hAk : girMatrix linearLoss A b xk = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [girMatrix_apply, girUpsilon_apply, derivWithin_linearLoss_Ici (sq_nonneg _), Real.sqrt_one]
    simp [A]
  have hbk : girRhs linearLoss A b xk = b := by
    ext i; fin_cases i
    rw [girRhs_apply, girUpsilon_apply, derivWithin_linearLoss_Ici (sq_nonneg _), Real.sqrt_one,
      one_mul]
  have hσk : girSigma linearLoss A b 1 xk = 1 := by
    rw [girSigma_def, hAk, hbk, matVecLp_one, ContinuousLinearMap.id_apply, residualLoss_linearLoss,
      matVecLp_one, ContinuousLinearMap.id_apply]; ring
  have hbarL : girBarL linearLoss A b xk = 1 := by
    rw [girBarL_eq_sup' zero_lt_one zero_lt_one]
    have hsup1 : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
        (fun i : Fin 1 ↦ derivWithin linearLoss (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2)) =
        1 := by
      refine le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦ (derivWithin_linearLoss_Ici (sq_nonneg _)).le) ?_
      have h0 := Finset.le_sup'
        (fun i : Fin 1 ↦ derivWithin linearLoss (Set.Ici 0) ((⟪rowVec A i, xk⟫_ℝ - b i) ^ 2))
        (Finset.mem_univ (0 : Fin 1))
      rwa [derivWithin_linearLoss_Ici (sq_nonneg _)] at h0
    have heig0 : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues 0 = 1 := by
      let hH := Matrix.isHermitian_conjTranspose_mul_self A
      have hn0 := hH.eigenvectorBasis.orthonormal.1 0
      have h1 := norm_matVecLp_sq_eq_inner_toEuclideanLin A (hH.eigenvectorBasis 0)
      rw [hH.toEuclideanLin_eigenvectorBasis 0, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn0, one_pow, RCLike.ofReal_real_eq_id, id_eq] at h1
      have hAe : ‖matVecLp A (hH.eigenvectorBasis 0)‖ ^ 2 = 1 := by
        change ‖matVecLp (1 : Matrix (Fin 1) (Fin 1) ℝ) (hH.eigenvectorBasis 0)‖ ^ 2 = 1
        rw [matVecLp_one, ContinuousLinearMap.id_apply, hn0, one_pow]
      linarith
    have hsup2 : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; exact heig0.le) ?_
      have h0 := Finset.le_sup' (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
        (Finset.mem_univ (0 : Fin 1))
      rwa [heig0] at h0
    rw [hsup1, hsup2, mul_one]
  exact ⟨hAk, hbk, hσk, hbarL⟩

/-- Counterexample showing that evaluating the soft-thresholding branch guard at
`‖groupBlock 𝒢 0 xPrev‖` rather than `‖groupBlock 𝒢 0 v‖` (for `v = girAdmmCenter ...`) fails to
minimize the primal `x`-subproblem on a non-degenerate `m = n = q = 1` model instance satisfying
`IsSigmaNonDegenerate φ 1 σ` and `ρ = girBarL φ A b xk * β`. -/
theorem exists_counterexample_remark3_literal_guard_of_nonDegenerate :
    ∃ (ψ φ : ℝ → ℝ) (𝒢 : Fin 1 → Finset (Fin 1)) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (b xk : EuclideanSpace ℝ (Fin 1)) (σ β ρ : ℝ),
      IsModelAssumption ψ φ A b σ ∧ IsGroupPartition 𝒢 ∧
      IsSigmaNonDegenerate φ 1 σ ∧ xk ∈ feasibleSet φ A b σ ∧
      0 < β ∧ ρ = girBarL φ A b xk * β ∧
      (∃ (xPrev : EuclideanSpace ℝ (Fin 1)) (uPrev zPrev : EuclideanSpace ℝ (Fin 1)),
        uPrev ∈ girBall φ A b σ xk ∧
        let v := girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev
        let xLit : EuclideanSpace ℝ (Fin 1) :=
          if girOmega ψ 𝒢 xk 0 / ρ ≤ ‖groupBlock 𝒢 0 xPrev‖ then
            (1 - (girOmega ψ 𝒢 xk 0 / ρ) / ‖groupBlock 𝒢 0 v‖) • v
          else 0
        ¬ IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x uPrev zPrev +
            (((1 / 2 : ℝ) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ : ℝ) : EReal))
          Set.univ xLit) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
  let 𝒢 : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  obtain ⟨hmod, hσnd, hxk_feas⟩ := modelAssumption_one_dim
  obtain ⟨hAk, hbk, hσk, hbarL⟩ := one_dim_gir_data b
  obtain ⟨hω_pos, hω_le⟩ := girOmega_log_one_bounds b
  have hu0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ girBall linearLoss A b 1 b := by
    rw [mem_girBall_iff, hσk, norm_zero]; norm_num
  refine ⟨logPenalty 1, linearLoss, 𝒢, A, b, b, 1, 1, 1, hmod, singleton_isGroupPartition,
    hσnd, hxk_feas, zero_lt_one, by rw [hbarL, mul_one], 0, 0, 0, hu0, ?_⟩
  dsimp only
  have hguard : ¬ (girOmega (logPenalty 1) 𝒢 b 0 / 1 ≤ ‖groupBlock 𝒢 0 0‖) := by
    rw [groupBlock_zero, norm_zero, div_one]; linarith
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hguard]
  intro hmin
  have hchar := (isMinOn_girAdmmStepX_iff_groupBlock_ite hmod.1 singleton_isGroupPartition
    A b 1 b one_ne_zero zero_lt_one 0 hu0 0 0).mp hmin 0
  have hv_eq : girAdmmCenter linearLoss A b b 1 1 0 0 0 = b := by
    rw [girAdmmCenter_def, hAk, hbk, Matrix.transpose_one, matVecLp_one,
      ContinuousLinearMap.id_apply, map_zero]; simp [b]
  rw [hv_eq, groupBlock_zero] at hchar
  have hnorm_b : ‖groupBlock 𝒢 0 b‖ = 2 := by
    have hsq : ‖groupBlock 𝒢 0 b‖ ^ 2 = 2 ^ 2 := by
      simpa [b, 𝒢, Matrix.cons_val_zero] using norm_groupBlock_singleton_sq b
    nlinarith only [hsq, norm_nonneg (groupBlock 𝒢 0 b)]
  have hle2 : girOmega (logPenalty 1) 𝒢 b 0 / 1 ≤ 2 := by linarith
  rw [hnorm_b, ite_eq_left_iff.mpr fun h ↦ absurd hle2 h] at hchar
  have h0 := congrArg (fun u : EuclideanSpace ℝ (𝒢 0) ↦ u ⟨0, Finset.mem_univ 0⟩) hchar
  simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, groupBlock_apply, b,
    Matrix.cons_val_zero] at h0
  linarith

/-- Counterexample showing that evaluating the soft-thresholding branch guard at
`‖groupBlock 𝒢 0 xPrev‖` rather than `‖groupBlock 𝒢 0 v‖` (for `v = girAdmmCenter ...`) fails to
minimize the primal `x`-subproblem on a valid `m = n = q = 1` model instance with
`ρ = girBarL φ A b xk * β`. -/
theorem exists_counterexample_remark3_literal_guard :
    ∃ (ψ φ : ℝ → ℝ) (𝒢 : Fin 1 → Finset (Fin 1)) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (b xk : EuclideanSpace ℝ (Fin 1)) (σ β ρ : ℝ),
      IsModelAssumption ψ φ A b σ ∧ IsGroupPartition 𝒢 ∧ xk ∈ feasibleSet φ A b σ ∧
      0 < β ∧ ρ = girBarL φ A b xk * β ∧
      (∃ (xPrev : EuclideanSpace ℝ (Fin 1)) (uPrev zPrev : EuclideanSpace ℝ (Fin 1)),
        uPrev ∈ girBall φ A b σ xk ∧
        let v := girAdmmCenter φ A b xk β ρ xPrev uPrev zPrev
        let xLit : EuclideanSpace ℝ (Fin 1) :=
          if girOmega ψ 𝒢 xk 0 / ρ ≤ ‖groupBlock 𝒢 0 xPrev‖ then
            (1 - (girOmega ψ 𝒢 xk 0 / ρ) / ‖groupBlock 𝒢 0 v‖) • v
          else 0
        ¬ IsMinOn (fun x ↦ girAugLag ψ φ 𝒢 A b σ xk β x uPrev zPrev +
            (((1 / 2 : ℝ) * ⟪x - xPrev, girProxOp φ A b xk β ρ (x - xPrev)⟫_ℝ : ℝ) : EReal))
          Set.univ xLit) := by
  obtain ⟨ψ, φ, 𝒢, A, b, xk, σ, β, ρ, hmod, h𝒢, _, hxk, hβ, hρ, hcex⟩ :=
    exists_counterexample_remark3_literal_guard_of_nonDegenerate
  exact ⟨ψ, φ, 𝒢, A, b, xk, σ, β, ρ, hmod, h𝒢, hxk, hβ, hρ, hcex⟩

end

end Papers.arxiv_2511_19163
