module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Drum, James. G. Nagy, Lucas Onisk,
   "Projected iterated Tikhonov regularization in low precision", arXiv:2512.00669,
   https://arxiv.org/abs/2512.00669v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import Papers.arxiv_2512_00669.KroneckerPrecision
public import Papers.arxiv_2512_00669.LandweberFiltering

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Golub–Kahan Bidiagonalization and Stationary Projected Iterated Tikhonov

Formalization of Section 3 of C. Drum, J. G. Nagy, and L. Onisk,
*Projected iterated Tikhonov regularization in low precision* (arXiv:2512.00669), over
`EuclideanSpace ℝ (Fin m)`, `EuclideanSpace ℝ (Fin n)`, and `EuclideanSpace ℝ (Fin p)`.

## Main declarations

- **GKB**: `IsGKBDecomp`, `isGKBDecomp_def`, `isGKBDecomp_iff`,
  `IsGKBDecomp.toIsGolubKahanBidiag`, `isGKBDecomp_of_isGolubKahanBidiag`,
  `IsGKBDecomp.range_V_eq_krylovSubspace`, `exists_isGKBDecomp_diag_zero_range_V_ne_krylovSubspace`.
- **Full rank & positive singular values**: `isUpperTriangular_submatrix_succ_of_isLowerBidiagonal`,
  `det_submatrix_succ_pos_of_isLowerBidiagonal`, `isLowerBidiagonal_subdiag_pos_mulVec_injective`,
  `posDef_transpose_mul_self_of_isLowerBidiagonal`,
  `isUnit_transpose_mul_self_of_isLowerBidiagonal`,
  `isCompactSVD_singularValues_pos_of_isLowerBidiagonal`,
  `fullSVD_singularValues_pos_of_isLowerBidiagonal`, `IsGKBDecomp.posDef_transpose_B_mul_self`,
  `IsGKBDecomp.fullSVD_singularValues_pos`.
- **Projected RHS**: `projectedRhs`, `projectedRhs_def`,
  `IsGKBDecomp.projectedRhs_eq_smul_single`, `IsGKBDecomp.toEuclideanLin_U_projectedRhs`,
  `IsGKBDecomp.norm_sub_toEuclideanLin_V_eq`, `IsGKBDecomp.isLeastSquaresSol_projected_iff`.
- **Stationary PIT**:
  `stationaryPitProjIterate`, `stationaryPitIterate`, `stationaryPitIterate_succ`,
  `stationaryPitProjIterate_eq_precondLandweberIterate`,
  `stationaryPitProjIterate_eq_svdFilteredSol`,
  `stationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp`, `stationaryPitIterate_eq_sum_V`.
- **Filter comparison (line 271)**: `exists_gkb_pit_filter_not_lt_landweber`,
  `stationaryFilterFactor_complement_lt_landweber_iff`,
  `landweberFilter_lt_stationaryFilterFactor_iff`.

## Source correspondence

- `\label{gkb}`, `\label{krylov}` (`\label{sec2}`, lines 163–173): `IsGKBDecomp`,
  `IsGKBDecomp.toIsGolubKahanBidiag`, `isGKBDecomp_of_isGolubKahanBidiag`,
  `IsGKBDecomp.range_V_eq_krylovSubspace`, `exists_isGKBDecomp_diag_zero_range_V_ne_krylovSubspace`.
  Note that on lines 170–172, `range(V_p) = K_p(A^T A, A^T b)` requires nonzero
  diagonal entries of `B_p` (a standing non-breakdown convention);
  `IsGKBDecomp.range_V_eq_krylovSubspace` makes this explicit and
  `exists_isGKBDecomp_diag_zero_range_V_ne_krylovSubspace` separates the `B_p 0 0 = 0` case.
- `\label{projected_minProb}` (`\label{sec:stationaryPIT}`, lines 180–198): `projectedRhs`,
  `IsGKBDecomp.projectedRhs_eq_smul_single`, `IsGKBDecomp.toEuclideanLin_U_projectedRhs`,
  `IsGKBDecomp.norm_sub_toEuclideanLin_V_eq`, `IsGKBDecomp.isLeastSquaresSol_projected_iff`.
- `\label{preconProj_Land}`, `\label{PIT}` (lines 184–197): `stationaryPitProjIterate`,
  `stationaryPitIterate`, `stationaryPitIterate_succ`,
  `stationaryPitProjIterate_eq_precondLandweberIterate`.
- `\label{prop1}`, `\label{PITA_projSoln}` (`\label{sec:filteredPIT}`, lines 204–268):
  `isLowerBidiagonal_subdiag_pos_mulVec_injective`,
  `fullSVD_singularValues_pos_of_isLowerBidiagonal`,
  `stationaryPitProjIterate_eq_svdFilteredSol`,
  `stationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp`, `stationaryPitIterate_eq_sum_V`.

## Formalization notes

- On line 271 of `LowPrecPIT_paper.tex`, the text asserts that
  `(\alpha^2 / (\hat{\sigma}_i^2 + \alpha^2))^k < (1 - \hat{\sigma}_i^2)^k` holds for all
  `\alpha > 0`. Even when `‖A‖ = 1` and `0 < \hat{\sigma}_i < 1`, this fails whenever
  `\hat{\sigma}_i^2 + \alpha^2 \ge 1`: `exists_gkb_pit_filter_not_lt_landweber` exhibits a
  `2 × 2` scaled `IsGKBDecomp` (`‖A‖ = 1`, `p = 1`, `α = 1`, `k = 1`, `0 < \hat{\sigma}_0 < 1`) with
  `(1 - \hat{\sigma}_0^2)^k < (\alpha^2 / (\hat{\sigma}_0^2 + \alpha^2))^k`, and
  `stationaryFilterFactor_complement_lt_landweber_iff` characterizes `\sigma^2 + \alpha^2 < 1`.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2512_00669
/-! ### Helper lemmas for Euclidean matrix actions and orthogonal columns -/
section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (X * Y).toEuclideanLin x = X.toEuclideanLin (Y.toEuclideanLin x) :=
  (WithLp.ofLp_injective 2) <| by
    change (X * Y) *ᵥ x.ofLp = X *ᵥ (Y *ᵥ x.ofLp); rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x :=
  (WithLp.ofLp_injective 2) <| by
    change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp; rw [Matrix.one_mulVec]

private lemma toEuclideanLin_single_one {m q : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ) (j : Fin q) :
    Q.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (Q.col j) := by
  ext i; change (Q *ᵥ Pi.single j (1 : ℝ)) i = Q i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

private lemma norm_toEuclideanLin_eq_of_transpose_mul_self {m q : ℕ}
    {Q : Matrix (Fin m) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) (w : EuclideanSpace ℝ (Fin q)) :
    ‖Q.toEuclideanLin w‖ = ‖w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← toEuclideanLin_mul_apply, hQ, toEuclideanLin_one_apply])

private lemma inner_toLp_col_eq_ite {m q : ℕ} {Q : Matrix (Fin m) (Fin q) ℝ}
    (hQ : Qᵀ * Q = 1) (j i : Fin q) :
    ⟪WithLp.toLp 2 (Q.col j), WithLp.toLp 2 (Q.col i)⟫_ℝ = if j = i then 1 else 0 :=
  inner_toLp_col_eq_ite_of_isOrthonormalCols (Matrix.isOrthonormalCols_iff.mpr hQ) j i

private lemma transpose_toEuclideanLin_col_eq {m q : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : Fin q) :
    Qᵀ.toEuclideanLin b j = ⟪WithLp.toLp 2 (Q.col j), b⟫_ℝ := by
  change (Qᵀ *ᵥ b.ofLp) j = ⟪WithLp.toLp 2 (Q.col j), b⟫_ℝ
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Helpers
/-! ### 1. Golub–Kahan Bidiagonalization (`IsGKBDecomp`) -/
section GKBDecomposition

/-- A `p`-step Golub–Kahan lower bidiagonalization `(U_p, V_p, B_p)` of
`A : Matrix (Fin m) (Fin n) ℝ` with nonzero initial vector `b : EuclideanSpace ℝ (Fin m)`: `0 <
p`, `b ≠ 0`, `U_p` and `V_p` have orthonormal columns,
`U_p.col 0 = ‖b‖⁻¹ • b`, `B_p` is lower bidiagonal with positive subdiagonal entries,
`A * V_p = U_p * B_p`, and `Aᵀ * U_{p-1} = V_p * B_{p,p}ᵀ`. -/
def IsGKBDecomp {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U_p : Matrix (Fin m) (Fin (p + 1)) ℝ) (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin (p + 1)) (Fin p) ℝ) : Prop :=
  0 < p ∧ b ≠ 0 ∧ U_pᵀ * U_p = 1 ∧ V_pᵀ * V_p = 1 ∧
    WithLp.toLp 2 (U_p.col 0) = (‖b‖⁻¹) • b ∧ B_p.IsLowerBidiagonal ∧
    (∀ j : Fin p, 0 < B_p j.succ j) ∧ A * V_p = U_p * B_p ∧
    Aᵀ * (U_p.submatrix id Fin.castSucc) = V_p * (B_p.submatrix Fin.castSucc id)ᵀ

/-- Definitional expansion of `IsGKBDecomp`. -/
theorem isGKBDecomp_def {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U_p : Matrix (Fin m) (Fin (p + 1)) ℝ) (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin (p + 1)) (Fin p) ℝ) :
    IsGKBDecomp A b U_p V_p B_p ↔
      0 < p ∧ b ≠ 0 ∧ U_pᵀ * U_p = 1 ∧ V_pᵀ * V_p = 1 ∧
        WithLp.toLp 2 (U_p.col 0) = (‖b‖⁻¹) • b ∧ B_p.IsLowerBidiagonal ∧
        (∀ j : Fin p, 0 < B_p j.succ j) ∧ A * V_p = U_p * B_p ∧
        Aᵀ * (U_p.submatrix id Fin.castSucc) = V_p * (B_p.submatrix Fin.castSucc id)ᵀ := Iff.rfl

/-- Simplification characterization of `IsGKBDecomp`. -/
theorem isGKBDecomp_iff {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} :
    IsGKBDecomp A b U_p V_p B_p ↔
      0 < p ∧ b ≠ 0 ∧ U_pᵀ * U_p = 1 ∧ V_pᵀ * V_p = 1 ∧
        WithLp.toLp 2 (U_p.col 0) = (‖b‖⁻¹) • b ∧ B_p.IsLowerBidiagonal ∧
        (∀ j : Fin p, 0 < B_p j.succ j) ∧ A * V_p = U_p * B_p ∧
        Aᵀ * (U_p.submatrix id Fin.castSucc) = V_p * (B_p.submatrix Fin.castSucc id)ᵀ := Iff.rfl

namespace IsGKBDecomp
variable {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
  {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}

/-- Positive step count `0 < p` in a Golub–Kahan decomposition. -/
theorem pos (h : IsGKBDecomp A b U_p V_p B_p) : 0 < p := h.1
/-- Nonzero right-hand side `b ≠ 0` in a Golub–Kahan decomposition. -/
theorem rhs_ne_zero (h : IsGKBDecomp A b U_p V_p B_p) : b ≠ 0 := h.2.1
/-- Left basis matrix orthonormality `U_pᵀ * U_p = 1`. -/
theorem transpose_U_mul_self (h : IsGKBDecomp A b U_p V_p B_p) : U_pᵀ * U_p = 1 := h.2.2.1
/-- Right basis matrix orthonormality `V_pᵀ * V_p = 1`. -/
theorem transpose_V_mul_self (h : IsGKBDecomp A b U_p V_p B_p) : V_pᵀ * V_p = 1 := h.2.2.2.1
/-- Left basis columns are orthonormal (`U_p.IsOrthonormalCols`). -/
theorem isOrthonormalCols_U (h : IsGKBDecomp A b U_p V_p B_p) : U_p.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr h.transpose_U_mul_self
/-- Right basis columns are orthonormal (`V_p.IsOrthonormalCols`). -/
theorem isOrthonormalCols_V (h : IsGKBDecomp A b U_p V_p B_p) : V_p.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr h.transpose_V_mul_self
/-- Initial vector alignment `WithLp.toLp 2 (U_p.col 0) = (‖b‖⁻¹) • b`. -/
theorem col_zero_U (h : IsGKBDecomp A b U_p V_p B_p) :
    WithLp.toLp 2 (U_p.col 0) = (‖b‖⁻¹) • b := h.2.2.2.2.1
/-- Scaled initial vector alignment `‖b‖ • WithLp.toLp 2 (U_p.col 0) = b`. -/
theorem norm_smul_col_zero_U (h : IsGKBDecomp A b U_p V_p B_p) :
    ‖b‖ • WithLp.toLp 2 (U_p.col 0) = b := by
  rw [h.col_zero_U, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.rhs_ne_zero), one_smul]
/-- Lower bidiagonality of `B_p`. -/
theorem isLowerBidiagonal (h : IsGKBDecomp A b U_p V_p B_p) : B_p.IsLowerBidiagonal := h.2.2.2.2.2.1
/-- Strict positivity of the subdiagonal entries `B_p j.succ j`. -/
theorem subdiag_pos (h : IsGKBDecomp A b U_p V_p B_p) (j : Fin p) :
    0 < B_p j.succ j := h.2.2.2.2.2.2.1 j
/-- Forward Golub–Kahan relation `A * V_p = U_p * B_p`. -/
theorem mul_V (h : IsGKBDecomp A b U_p V_p B_p) : A * V_p = U_p * B_p := h.2.2.2.2.2.2.2.1
/-- Adjoint Golub–Kahan relation `Aᵀ * U_{p-1} = V_p * B_{p,p}ᵀ`. -/
theorem transpose_A_mul_U_prefix (h : IsGKBDecomp A b U_p V_p B_p) :
    Aᵀ * (U_p.submatrix id Fin.castSucc) = V_p * (B_p.submatrix Fin.castSucc id)ᵀ :=
  h.2.2.2.2.2.2.2.2

/-- The leading `p × p` submatrix `B_p.submatrix Fin.castSucc id` equals
`Matrix.lowerBidiag α β`. -/
theorem submatrix_B_eq_lowerBidiag (h : IsGKBDecomp A b U_p V_p B_p) :
    let α : Fin p → ℝ := fun i ↦ B_p i.castSucc i
    let β : Fin (p - 1) → ℝ :=
      fun j ↦ B_p (Fin.castLE (Nat.sub_le p 1) j).succ (Fin.castLE (Nat.sub_le p 1) j)
    B_p.submatrix Fin.castSucc id = Matrix.lowerBidiag α β := by
  intro α β; ext i j; rw [Matrix.submatrix_apply, id_eq]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext hij with rfl; rw [Matrix.lowerBidiag_apply_self]
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · rw [Matrix.lowerBidiag_apply_of_eq_add_one α β hsub]
      dsimp only [β]; congr 1; exact Fin.ext (by simp [hsub])
    · rw [Matrix.lowerBidiag_apply_ne α β ⟨hij, hsub⟩]
      exact h.isLowerBidiagonal i.castSucc j ⟨by simpa using hij, by simpa using hsub⟩

/-- **Forward bridge from `IsGKBDecomp` to `Matrix.IsGolubKahanBidiag`**: restricting `U_p` to its
leading `p` columns `U_p.submatrix id Fin.castSucc` yields a `p`-step `Matrix.IsGolubKahanBidiag`
with continuation vector `U_p.col (Fin.last p)` of unit norm. -/
theorem toIsGolubKahanBidiag (h : IsGKBDecomp A b U_p V_p B_p) :
    let α : Fin p → ℝ := fun i ↦ B_p i.castSucc i
    let β : Fin (p - 1) → ℝ :=
      fun j ↦ B_p (Fin.castLE (Nat.sub_le p 1) j).succ (Fin.castLE (Nat.sub_le p 1) j)
    let βNext : ℝ := B_p (Fin.last p) ⟨p - 1, Nat.sub_one_lt_of_lt h.pos⟩
    Matrix.IsGolubKahanBidiag A b.ofLp (U_p.submatrix id Fin.castSucc) V_p α ‖b‖ β βNext
        (U_p.col (Fin.last p)) ∧
      dotProduct (U_p.col (Fin.last p)) (U_p.col (Fin.last p)) = 1 := by
  intro α β βNext
  set U0 : Matrix (Fin m) (Fin p) ℝ := U_p.submatrix id Fin.castSucc
  set uNext : Fin m → ℝ := U_p.col (Fin.last p)
  have hBsub : B_p.submatrix Fin.castSucc id = Matrix.lowerBidiag α β :=
    h.submatrix_B_eq_lowerBidiag
  have hU0T : U0ᵀ * U0 = 1 := by
    ext r s; simpa [U0, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
      Matrix.ext_iff.mpr h.transpose_U_mul_self r.castSucc s.castSucc
  have hcol0 : ∀ hp : 0 < p, ‖b‖ • U0.col ⟨0, hp⟩ = b.ofLp := fun hp ↦ by
    have hcol : U0.col ⟨0, hp⟩ = U_p.col 0 := by ext i; simp [U0, (Fin.ext rfl :
      (⟨0, hp⟩ : Fin p).castSucc = 0)]
    rw [hcol]; exact congrArg WithLp.ofLp h.norm_smul_col_zero_U
  have horth : U0ᵀ *ᵥ uNext = 0 := by
    ext r; have hne : r.castSucc ≠ Fin.last p := (Fin.castSucc_lt_last r).ne
    simpa [U0, uNext, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne] using
      Matrix.ext_iff.mpr h.transpose_U_mul_self r.castSucc (Fin.last p)
  have hAV : A * V_p = U0 * Matrix.lowerBidiag α β + (if hp : 0 < p then
      βNext • Matrix.vecMulVec uNext (Pi.single ⟨p - 1, Nat.sub_one_lt_of_lt hp⟩ 1) else 0) := by
    rw [dite_eq_left_of_eq_true (eq_true h.pos), h.mul_V, ← hBsub]
    ext r c; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ rfl) ?_
    by_cases hc : c = ⟨p - 1, Nat.sub_one_lt_of_lt h.pos⟩
    · subst hc; simp [Matrix.vecMulVec_apply, uNext, βNext, mul_comm]
    · have hne1 : (Fin.last p : ℕ) ≠ (c : ℕ) := by rw [Fin.val_last]; omega
      have hne2 : (Fin.last p : ℕ) ≠ (c : ℕ) + 1 := by
        rw [Fin.val_last]; intro heq; exact hc (Fin.ext (by dsimp; omega))
      rw [h.isLowerBidiagonal (Fin.last p) c ⟨hne1, hne2⟩, mul_zero]
      simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hc]
  refine ⟨⟨hU0T, h.transpose_V_mul_self, hcol0, horth, hAV,
    by rw [← hBsub]; exact h.transpose_A_mul_U_prefix⟩, ?_⟩
  simpa [uNext, Matrix.mul_apply, dotProduct] using
    Matrix.ext_iff.mpr h.transpose_U_mul_self (Fin.last p) (Fin.last p)

end IsGKBDecomp

/-- **Converse bridge from `Matrix.IsGolubKahanBidiag` to `IsGKBDecomp`**: given a `p`-step
`Matrix.IsGolubKahanBidiag` with `0 < p`, `b ≠ 0`, unit continuation vector `uNext`, and positive
subdiagonal entries `β` and `βNext`, appending `uNext` to `U` and `βNext` to `lowerBidiag α β`
produces a valid `IsGKBDecomp`. -/
theorem isGKBDecomp_of_isGolubKahanBidiag {m n p : ℕ} (hp : 0 < p)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0)
    {U : Matrix (Fin m) (Fin p) ℝ} {V : Matrix (Fin n) (Fin p) ℝ}
    {α : Fin p → ℝ} {β : Fin (p - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : Matrix.IsGolubKahanBidiag A b.ofLp U V α ‖b‖ β βNext uNext)
    (huNext : dotProduct uNext uNext = 1)
    (hβ : ∀ j : Fin (p - 1), 0 < β j) (hβNext : 0 < βNext) :
    let U_p : Matrix (Fin m) (Fin (p + 1)) ℝ :=
      Matrix.of fun i k ↦ if hk : (k : ℕ) < p then U i ⟨k, hk⟩ else uNext i
    let B_p : Matrix (Fin (p + 1)) (Fin p) ℝ :=
      Matrix.of fun i j ↦
        if hi : (i : ℕ) < p then Matrix.lowerBidiag α β ⟨i, hi⟩ j
        else if (j : ℕ) + 1 = p then βNext else 0
    IsGKBDecomp A b U_p V B_p ∧ U_p.submatrix id Fin.castSucc = U ∧
      U_p.col (Fin.last p) = uNext ∧ B_p.submatrix Fin.castSucc id = Matrix.lowerBidiag α β := by
  intro U_p B_p
  have hU_sub : U_p.submatrix id Fin.castSucc = U := by ext i j; simp [U_p, j.isLt]
  have hU_last : U_p.col (Fin.last p) = uNext := by ext i; simp [U_p]
  have hB_sub : B_p.submatrix Fin.castSucc id = Matrix.lowerBidiag α β := by
    ext i j; simp [B_p, i.isLt]
  have hU_gram : U_pᵀ * U_p = 1 := by
    ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r₀, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last s with ⟨s₀, rfl⟩ | rfl
    · simpa [U_p, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
        Matrix.ext_iff.mpr hGK.transpose_U_mul_self r₀ s₀
    · simpa [U_p, Matrix.mulVec, dotProduct, Fin.castSucc_ne_last] using
        congrFun hGK.transpose_U_mulVec_uNext r₀
    · simp only [U_p, Matrix.transpose_apply, Matrix.of_apply, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, (Fin.castSucc_ne_last s₀).symm, ↓reduceIte]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hGK.transpose_U_mulVec_uNext s₀
    · simpa [U_p, dotProduct] using huNext
  have hcol0 : WithLp.toLp 2 (U_p.col 0) = (‖b‖⁻¹) • b := by
    apply WithLp.ofLp_injective 2
    have hcol : U_p.col 0 = U.col ⟨0, hp⟩ := by ext i; simp [U_p, hp]
    rw [WithLp.ofLp_toLp, hcol, WithLp.ofLp_smul, ← hGK.smul_col_zero hp, smul_smul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb), one_smul]
  have hB_low : B_p.IsLowerBidiagonal := fun i j hij ↦ by
    simp only [B_p, Matrix.of_apply]; split_ifs with hi hjp
    · exact Matrix.isLowerBidiagonal_lowerBidiag α β ⟨i, hi⟩ j hij
    · exfalso; omega
    · rfl
  have hB_subdiag : ∀ j : Fin p, 0 < B_p j.succ j := fun j ↦ by
    simp only [B_p, Matrix.of_apply, Fin.val_succ]; split_ifs with hj hjp
    · rw [Matrix.lowerBidiag_apply_of_eq_add_one α β (by simp)]; exact hβ _
    · exact hβNext
    · exfalso; omega
  have hAV : A * V = U_p * B_p := by
    rw [hGK.mul_V_eq_of_pos hp]; ext r c
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [U_p, B_p, k.isLt]) ?_
    simp only [B_p, U_p, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    by_cases hc : (c : ℕ) + 1 = p
    · have hceq : c = ⟨p - 1, Nat.sub_one_lt_of_lt hp⟩ := Fin.ext (by dsimp; omega)
      simp [hceq, show p - 1 + 1 = p by omega, mul_comm]
    · simp [hc, Pi.single_eq_of_ne (show c ≠ ⟨p - 1, Nat.sub_one_lt_of_lt hp⟩ from fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; omega)]
  exact ⟨⟨hp, hb, hU_gram, hGK.transpose_V_mul_self, hcol0, hB_low, hB_subdiag, hAV,
    by rw [hU_sub, hB_sub]; exact hGK.transpose_A_mul_U⟩, hU_sub, hU_last, hB_sub⟩

section KrylovEquality

private lemma isGKBDecomp_toEuclideanLin_col_V {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p) (j : Fin p) :
    A.toEuclideanLin (WithLp.toLp 2 (V_p.col j)) =
      B_p j.castSucc j • WithLp.toLp 2 (U_p.col j.castSucc) +
        B_p j.succ j • WithLp.toLp 2 (U_p.col j.succ) := by
  apply WithLp.ofLp_injective 2; ext r
  have hcol : (A * V_p) r j = (U_p * B_p) r j := Matrix.ext_iff.mpr h.mul_V r j
  change (A *ᵥ V_p.col j) r = B_p j.castSucc j * U_p r j.castSucc + B_p j.succ j * U_p r j.succ
  rw [show (A *ᵥ V_p.col j) r = (A * V_p) r j from rfl, hcol, Matrix.mul_apply,
    ← Finset.sum_filter_of_ne (p := fun i : Fin (p + 1) ↦ i = j.castSucc ∨ i = j.succ)
      (fun i _ hi ↦ by
        by_contra hmem; push Not at hmem
        exact hi (by rw [h.isLowerBidiagonal i j ⟨fun e ↦ hmem.1 (Fin.ext e),
          fun e ↦ hmem.2 (Fin.ext e)⟩, mul_zero])),
    show (Finset.univ : Finset (Fin (p + 1))).filter
      (fun i ↦ i = j.castSucc ∨ i = j.succ) = {j.castSucc, j.succ} by ext i; simp,
    Finset.sum_pair (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne]
  ring

private lemma isGKBDecomp_transpose_toEuclideanLin_col_U {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p) (j : Fin p) :
    Aᵀ.toEuclideanLin (WithLp.toLp 2 (U_p.col j.castSucc)) =
      (if hj : 0 < (j : ℕ) then
        B_p j.castSucc ⟨(j : ℕ) - 1, by omega⟩ • WithLp.toLp 2 (V_p.col ⟨(j : ℕ) - 1, by omega⟩)
      else 0) + B_p j.castSucc j • WithLp.toLp 2 (V_p.col j) := by
  apply WithLp.ofLp_injective 2; ext r
  have hcol := Matrix.ext_iff.mpr h.transpose_A_mul_U_prefix r j
  have hLHS : (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U_p.col j.castSucc))).ofLp r =
      (Aᵀ * (U_p.submatrix id Fin.castSucc)) r j := by
    change (Aᵀ *ᵥ U_p.col j.castSucc) r = _; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hLHS, hcol, Matrix.mul_apply]
  split_ifs with hj
  · let k : Fin p := ⟨(j : ℕ) - 1, by omega⟩
    have hkj : k ≠ j := fun e ↦ by have := congrArg Fin.val e; dsimp [k] at this; omega
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin p ↦ i = k ∨ i = j) (fun i _ hi ↦ by
        by_contra hmem; push Not at hmem
        exact hi (by simp [h.isLowerBidiagonal j.castSucc i ⟨fun e ↦ hmem.2 (Fin.ext e.symm),
          fun e ↦ hmem.1 (Fin.ext (by dsimp [k]; simp at e; omega))⟩])),
      show (Finset.univ : Finset (Fin p)).filter (fun i ↦ i = k ∨ i = j) = {k, j} by ext i; simp,
      Finset.sum_pair hkj]
    simp [k, mul_comm]
  · rw [Finset.sum_eq_single j (fun i _ hi ↦ by
        simp [h.isLowerBidiagonal j.castSucc i ⟨fun e ↦ hi (Fin.ext (by simp at e; omega)),
          by simp; omega⟩]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [mul_comm]

private lemma map_krylovSubspace_le_succ {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : Module.End R M) (w : M) (k : ℕ) :
    (f.krylovSubspace w k).map f ≤ f.krylovSubspace w (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hstep : f ((f ^ t) w) = (f ^ (t + 1)) w := by rw [pow_succ']; rfl
  rw [hstep]; exact f.pow_apply_mem_krylovSubspace w (Nat.succ_lt_succ ht)

/-- **Krylov subspace equality**: when `IsGKBDecomp A b U_p V_p B_p` holds and
every diagonal entry `B_p j.castSucc j` is nonzero, the column space of `V_p` equals the order-`p`
Krylov subspace `K_p(Aᵀ A, Aᵀ b)`. -/
theorem IsGKBDecomp.range_V_eq_krylovSubspace {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (h : IsGKBDecomp A b U_p V_p B_p) (hdiag : ∀ j : Fin p, B_p j.castSucc j ≠ 0) :
    Submodule.span ℝ (Set.range fun j : Fin p ↦ WithLp.toLp 2 (V_p.col j)) =
      Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) p := by
  let v : Fin p → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (V_p.col j)
  let u : Fin (p + 1) → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (U_p.col i)
  let f : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := (Aᵀ * A).toEuclideanLin
  let w : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin b
  have hw0 : w = (‖b‖ * B_p 0 ⟨0, h.pos⟩) • v ⟨0, h.pos⟩ := by
    have hu0 := isGKBDecomp_transpose_toEuclideanLin_col_U h ⟨0, h.pos⟩
    simp only [lt_self_iff_false, ↓reduceDIte, zero_add] at hu0
    change Aᵀ.toEuclideanLin b = _; conv_lhs => rw [← h.norm_smul_col_zero_U, map_smul]
    change ‖b‖ • Aᵀ.toEuclideanLin (u 0) = _
    rw [show (0 : Fin (p + 1)) = (⟨0, h.pos⟩ : Fin p).castSucc from Fin.ext rfl, hu0, smul_smul]
  have hAt_mem : ∀ (j : Fin p) (k : ℕ), (j : ℕ) < k → Aᵀ.toEuclideanLin (u j.castSucc) ∈
      Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) | ∃ r : Fin p, (r : ℕ) < k ∧ v r = x} := by
    intro j k hj; have hjp := j.isLt; rw [isGKBDecomp_transpose_toEuclideanLin_col_U h j]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩))
    split_ifs with hj0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(j : ℕ) - 1, by omega⟩,
        by dsimp; omega, rfl⟩)
    · exact Submodule.zero_mem _
  have hle_krylov : ∀ (k : ℕ) (hk : k < p), v ⟨k, hk⟩ ∈ f.krylovSubspace w (k + 1) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | m
      · have hc : ‖b‖ * B_p 0 ⟨0, hk⟩ ≠ 0 :=
          mul_ne_zero (norm_ne_zero_iff.mpr h.rhs_ne_zero) (hdiag ⟨0, hk⟩)
        rw [show v ⟨0, hk⟩ = (‖b‖ * B_p 0 ⟨0, hk⟩)⁻¹ • w by
          rw [hw0, smul_smul, inv_mul_cancel₀ hc, one_smul]]
        exact Submodule.smul_mem _ _ (f.mem_krylovSubspace_self (le_refl 1))
      · let j : Fin p := ⟨m, by omega⟩; let j' : Fin p := ⟨m + 1, hk⟩
        have hspan_le : Submodule.span ℝ
            {x : EuclideanSpace ℝ (Fin n) | ∃ r : Fin p, (r : ℕ) < m + 1 ∧ v r = x} ≤
            f.krylovSubspace w (m + 1) := by
          rw [Submodule.span_le]; rintro _ ⟨r, hr, rfl⟩
          exact f.krylovSubspace_mono w (by omega : (r : ℕ) + 1 ≤ m + 1) (ih r.1 hr r.2)
        have hvj : v j ∈ f.krylovSubspace w (m + 1) := ih m (Nat.lt_succ_self m) (by omega)
        let K := f.krylovSubspace w (m + 2)
        have hvj2 : v j ∈ K := f.krylovSubspace_mono w (by omega : m + 1 ≤ m + 2) hvj
        have hfvj : f (v j) ∈ K :=
          map_krylovSubspace_le_succ f w (m + 1) (Submodule.mem_map_of_mem hvj)
        have hAtu_j : Aᵀ.toEuclideanLin (u j.castSucc) ∈ K := f.krylovSubspace_mono w
          (by omega : m + 1 ≤ m + 2) (hspan_le (hAt_mem j (m + 1) (Nat.lt_succ_self m)))
        have hAtu_j' : Aᵀ.toEuclideanLin (u j'.castSucc) =
            B_p j'.castSucc j • v j + B_p j'.castSucc j' • v j' := by
          have hpos' : 0 < (j' : ℕ) := by dsimp [j']; omega
          simpa only [hpos', ↓reduceDIte, show (⟨(j' : ℕ) - 1, by omega⟩ : Fin p) = j from
            Fin.ext rfl] using isGKBDecomp_transpose_toEuclideanLin_col_U h j'
        have hfvj_eq : f (v j) = B_p j.castSucc j • Aᵀ.toEuclideanLin (u j.castSucc) +
            B_p j.succ j • Aᵀ.toEuclideanLin (u j'.castSucc) := by
          change (Aᵀ * A).toEuclideanLin (v j) = _
          rw [toEuclideanLin_mul_apply, isGKBDecomp_toEuclideanLin_col_V h j, map_add, map_smul,
            map_smul, show j.succ = j'.castSucc from Fin.ext rfl]
        have hterm : (B_p j.succ j * B_p j'.castSucc j') • v j' =
            f (v j) - B_p j.castSucc j • Aᵀ.toEuclideanLin (u j.castSucc) -
              (B_p j.succ j * B_p j'.castSucc j) • v j := by
          rw [hfvj_eq, hAtu_j', smul_add, smul_smul, smul_smul]; abel
        have hc : B_p j.succ j * B_p j'.castSucc j' ≠ 0 :=
          mul_ne_zero (h.subdiag_pos j).ne' (hdiag j')
        rw [show v j' = (B_p j.succ j * B_p j'.castSucc j')⁻¹ •
            ((B_p j.succ j * B_p j'.castSucc j') • v j') by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul], hterm]
        exact K.smul_mem _ (K.sub_mem (K.sub_mem hfvj (K.smul_mem _ hAtu_j)) (K.smul_mem _ hvj2))
  have hpow_le : ∀ (m : ℕ), m < p → (f ^ m) w ∈ Submodule.span ℝ
      {x : EuclideanSpace ℝ (Fin n) | ∃ r : Fin p, (r : ℕ) < m + 1 ∧ v r = x} := by
    intro m; induction m with
    | zero =>
      intro hm; rw [pow_zero, one_apply_eq_self, hw0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hm⟩, Nat.zero_lt_one, rfl⟩)
    | succ m ih =>
      intro hm
      let S := Submodule.span ℝ
        {x : EuclideanSpace ℝ (Fin n) | ∃ r : Fin p, (r : ℕ) < m + 1 ∧ v r = x}
      let T := Submodule.span ℝ
        {x : EuclideanSpace ℝ (Fin n) | ∃ r : Fin p, (r : ℕ) < m + 2 ∧ v r = x}
      have hST : S.map f ≤ T := by
        rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        change f (v r) ∈ T; let r' : Fin p := ⟨(r : ℕ) + 1, by omega⟩
        have hfv : f (v r) = B_p r.castSucc r • Aᵀ.toEuclideanLin (u r.castSucc) +
            B_p r.succ r • Aᵀ.toEuclideanLin (u r'.castSucc) := by
          change (Aᵀ * A).toEuclideanLin (v r) = _
          rw [toEuclideanLin_mul_apply, isGKBDecomp_toEuclideanLin_col_V h r, map_add, map_smul,
            map_smul, show r.succ = r'.castSucc from Fin.ext rfl]
        rw [hfv]; exact T.add_mem (T.smul_mem _ (hAt_mem r (m + 2) (by omega)))
          (T.smul_mem _ (hAt_mem r' (m + 2) (by dsimp [r']; omega)))
      have hstep : (f ^ (m + 1)) w = f ((f ^ m) w) := by rw [pow_succ']; rfl
      rw [hstep]; exact hST (Submodule.mem_map_of_mem (ih (by omega)))
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact f.krylovSubspace_mono w (by omega : (j : ℕ) + 1 ≤ p) (hle_krylov j.1 j.2)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
    exact Submodule.span_mono (by rintro _ ⟨r, _, rfl⟩; exact ⟨r, rfl⟩) (hpow_le m hm)

/-- **Sharpness counterexample for diagonal nonvanishing in `\label{krylov}`**: when `B_p 0 0 = 0`
and `Aᵀ b = 0`, `IsGKBDecomp` can still hold with a one-dimensional column space `range(V_p) ≠ ⊥`
while `K_1(Aᵀ A, Aᵀ b) = ⊥`. -/
theorem exists_isGKBDecomp_diag_zero_range_V_ne_krylovSubspace :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (U_p : Matrix (Fin 2) (Fin 2) ℝ) (V_p : Matrix (Fin 2) (Fin 1) ℝ)
      (B_p : Matrix (Fin 2) (Fin 1) ℝ),
      IsGKBDecomp A b U_p V_p B_p ∧ B_p 0 0 = 0 ∧ Aᵀ.toEuclideanLin b = 0 ∧
      Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) 1 = ⊥ ∧
      Submodule.span ℝ (Set.range fun j : Fin 1 ↦ WithLp.toLp 2 (V_p.col j)) ≠ ⊥ ∧
      Submodule.span ℝ (Set.range fun j : Fin 1 ↦ WithLp.toLp 2 (V_p.col j)) ≠
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let U_p : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let B_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b] at this
  have hbnorm : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hGKB : IsGKBDecomp A b U_p V_p B_p := ⟨by decide, hb_ne, by simp [U_p],
    by ext i j; fin_cases i; fin_cases j; simp [V_p, Matrix.mul_apply],
    by ext i; fin_cases i <;> simp [U_p, b, hbnorm],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij,
    fun j ↦ by fin_cases j; simp [B_p],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A, U_p, V_p, B_p, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A, U_p, V_p, B_p, Matrix.mul_apply]⟩
  have hAtb : Aᵀ.toEuclideanLin b = 0 := by
    ext i; fin_cases i <;> simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hK : Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) 1 = ⊥ := by
    rw [hAtb, Module.End.krylovSubspace_zero_right]
  have hspan : Submodule.span ℝ (Set.range fun j : Fin 1 ↦ WithLp.toLp 2 (V_p.col j)) ≠ ⊥ := by
    intro hbot
    have hmem : WithLp.toLp 2 (V_p.col 0) ∈
        Submodule.span ℝ (Set.range fun j : Fin 1 ↦ WithLp.toLp 2 (V_p.col j)) :=
      Submodule.subset_span ⟨0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [V_p] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmem
  exact ⟨A, b, U_p, V_p, B_p, hGKB, by simp [B_p], hAtb, hK, hspan, fun h ↦ hspan (h.trans hK)⟩

end KrylovEquality
end GKBDecomposition

/-! ### 2. Full Column Rank of `B_p` and Positivity of Singular Values -/
section FullColumnRank

/-- Deleting the top row of a `(p + 1) × p` lower bidiagonal matrix `B` yields an upper triangular
`p × p` matrix `B.submatrix Fin.succ id`. -/
theorem isUpperTriangular_submatrix_succ_of_isLowerBidiagonal {p : ℕ}
    {B : Matrix (Fin (p + 1)) (Fin p) ℝ} (hB : B.IsLowerBidiagonal) :
    (B.submatrix Fin.succ id).IsUpperTriangular := by
  intro i j hij; have hij_lt : (j : ℕ) < (i : ℕ) := hij
  exact hB i.succ j ⟨by simp; omega, by simp; omega⟩

/-- When `B : Matrix (Fin (p + 1)) (Fin p) ℝ` is lower bidiagonal with strictly positive subdiagonal
entries `B j.succ j`, the determinant of `B.submatrix Fin.succ id` is strictly positive. -/
theorem det_submatrix_succ_pos_of_isLowerBidiagonal {p : ℕ}
    {B : Matrix (Fin (p + 1)) (Fin p) ℝ} (hB : B.IsLowerBidiagonal)
    (hsub : ∀ j : Fin p, 0 < B j.succ j) : 0 < (B.submatrix Fin.succ id).det := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_submatrix_succ_of_isLowerBidiagonal hB)]
  exact Finset.prod_pos fun j _ ↦ hsub j

/-- Any `(p + 1) × p` lower bidiagonal matrix `B` with strictly positive subdiagonal entries has
injective `mulVec` map (full column rank `p`). -/
theorem isLowerBidiagonal_subdiag_pos_mulVec_injective {p : ℕ}
    {B : Matrix (Fin (p + 1)) (Fin p) ℝ} (hB : B.IsLowerBidiagonal)
    (hsub : ∀ j : Fin p, 0 < B j.succ j) : Function.Injective B.mulVec := by
  let Bbot := B.submatrix Fin.succ id
  have hdet : IsUnit Bbot.det := (det_submatrix_succ_pos_of_isLowerBidiagonal hB hsub).ne'.isUnit
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Bbot.isUnit_iff_isUnit_det).mpr hdet)
  intro x y hxy; apply hinj; ext i
  simpa [Bbot, Matrix.mulVec, dotProduct] using congrFun hxy i.succ

/-- The Gram matrix `Bᵀ * B` of a `(p + 1) × p` lower bidiagonal matrix `B` with strictly positive
subdiagonal entries is positive definite. -/
theorem posDef_transpose_mul_self_of_isLowerBidiagonal {p : ℕ}
    {B : Matrix (Fin (p + 1)) (Fin p) ℝ} (hB : B.IsLowerBidiagonal)
    (hsub : ∀ j : Fin p, 0 < B j.succ j) : (Bᵀ * B).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self B (isLowerBidiagonal_subdiag_pos_mulVec_injective hB hsub)

/-- The Gram matrix `Bᵀ * B` of a `(p + 1) × p` lower bidiagonal matrix `B` with strictly positive
subdiagonal entries is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_isLowerBidiagonal {p : ℕ}
    {B : Matrix (Fin (p + 1)) (Fin p) ℝ} (hB : B.IsLowerBidiagonal)
    (hsub : ∀ j : Fin p, 0 < B j.succ j) : IsUnit (Bᵀ * B) :=
  (posDef_transpose_mul_self_of_isLowerBidiagonal hB hsub).isUnit

/-- In any compact SVD `D.IsCompactSVD B` of a `(p + 1) × p` lower bidiagonal matrix `B` with
strictly positive subdiagonal entries, every singular value `D.s i` is strictly positive. -/
theorem isCompactSVD_singularValues_pos_of_isLowerBidiagonal {p r : ℕ}
    {D : Matrix.CompactSVD (p + 1) p r} {B : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hD : D.IsCompactSVD B) (hB : B.IsLowerBidiagonal) (hsub : ∀ j : Fin p, 0 < B j.succ j)
    (i : Fin r) : 0 < D.s i := by
  have hposdef := posDef_transpose_mul_self_of_isLowerBidiagonal hB hsub
  let v : Fin p → ℝ := fun j ↦ D.V j i
  have hv_dot : dotProduct v v = 1 := by simpa only [↓reduceIte] using hD.dotProduct_col_V i i
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_dot
  have hquad : 0 < dotProduct v ((Bᵀ * B) *ᵥ v) := by
    simpa only [star_trivial] using hposdef.dotProduct_mulVec_pos hv_ne
  rw [hD.transpose_mul_self_mulVec_col_V i, dotProduct_smul, hv_dot, smul_eq_mul, mul_one] at hquad
  exact lt_of_le_of_ne (((Matrix.CompactSVD.isCompactSVD_def D B).mp hD).2.2.1 i)
    (sq_pos_iff.mp hquad).symm

/-- In any full SVD `D.IsFullSVD B` of a `(p + 1) × p` lower bidiagonal matrix `B` with strictly
positive subdiagonal entries, every singular value `D.s i` is strictly positive. -/
theorem fullSVD_singularValues_pos_of_isLowerBidiagonal {p : ℕ}
    {D : Matrix.FullSVD (p + 1) p} {B : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hD : D.IsFullSVD B) (hB : B.IsLowerBidiagonal) (hsub : ∀ j : Fin p, 0 < B j.succ j)
    (i : Fin (min (p + 1) p)) : 0 < D.s i :=
  isCompactSVD_singularValues_pos_of_isLowerBidiagonal hD.toOrderedThinSVD.1 hB hsub i

/-- Specialization of `posDef_transpose_mul_self_of_isLowerBidiagonal` to `IsGKBDecomp`. -/
theorem IsGKBDecomp.posDef_transpose_B_mul_self {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p) :
    (B_pᵀ * B_p).PosDef :=
  posDef_transpose_mul_self_of_isLowerBidiagonal h.isLowerBidiagonal h.subdiag_pos

/-- Specialization of `fullSVD_singularValues_pos_of_isLowerBidiagonal` to `IsGKBDecomp`. -/
theorem IsGKBDecomp.fullSVD_singularValues_pos {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (i : Fin (min (p + 1) p)) : 0 < D.s i :=
  fullSVD_singularValues_pos_of_isLowerBidiagonal hD h.isLowerBidiagonal h.subdiag_pos i

end FullColumnRank

/-! ### 3. Projected Right-Hand Side and Exact Residual Norm Preservation -/

section ProjectedMinProb

/-- The projected right-hand side `b_tilde = Uᵀ b`. -/
noncomputable def projectedRhs {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin q) := Uᵀ.toEuclideanLin b

/-- Definitional expansion of `projectedRhs`. -/
theorem projectedRhs_def {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : projectedRhs U b = Uᵀ.toEuclideanLin b := by rfl

/-- Evaluating `projectedRhs` at `b = 0` yields `0`. -/
@[simp, grind =] theorem projectedRhs_zero_right {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ) :
    projectedRhs U 0 = 0 := by simp [projectedRhs_def]

/-- Evaluating `projectedRhs` with `U = 0` yields `0`. -/
@[simp, grind =] theorem projectedRhs_zero_left {m q : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    projectedRhs (0 : Matrix (Fin m) (Fin q) ℝ) b = 0 := by simp [projectedRhs_def]

/-- Additivity of `projectedRhs` in `b`. -/
theorem projectedRhs_add_right {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    projectedRhs U (b₁ + b₂) = projectedRhs U b₁ + projectedRhs U b₂ := by simp [projectedRhs_def]

/-- Homogeneity of `projectedRhs` in `b`. -/
theorem projectedRhs_smul_right {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    projectedRhs U (c • b) = c • projectedRhs U b := by simp [projectedRhs_def]

namespace IsGKBDecomp
variable {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
  {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}

/-- Under `IsGKBDecomp`, `projectedRhs U_p b = ‖b‖ • e_0` (`\tilde{b} = ‖b‖ e_1`). -/
theorem projectedRhs_eq_smul_single (h : IsGKBDecomp A b U_p V_p B_p) :
    projectedRhs U_p b = ‖b‖ • EuclideanSpace.single 0 1 := by
  ext j; rw [projectedRhs_def, transpose_toEuclideanLin_col_eq]
  conv_lhs => rw [← h.norm_smul_col_zero_U]
  rw [inner_smul_right, inner_toLp_col_eq_ite h.transpose_U_mul_self j 0]; simp [PiLp.single_apply]

/-- Applying `U_p` to `projectedRhs U_p b` recovers `b` exactly. -/
theorem toEuclideanLin_U_projectedRhs (h : IsGKBDecomp A b U_p V_p B_p) :
    U_p.toEuclideanLin (projectedRhs U_p b) = b := by
  rw [h.projectedRhs_eq_smul_single, map_smul, toEuclideanLin_single_one, h.norm_smul_col_zero_U]

/-- **Exact residual norm preservation (`\label{projected_minProb}`, line 198)**:
`‖b - A (V_p y)‖ = ‖projectedRhs U_p b - B_p y‖` for every `y ∈ EuclideanSpace ℝ (Fin p)`. -/
theorem norm_sub_toEuclideanLin_V_eq (h : IsGKBDecomp A b U_p V_p B_p)
    (y : EuclideanSpace ℝ (Fin p)) :
    ‖b - A.toEuclideanLin (V_p.toEuclideanLin y)‖ =
      ‖projectedRhs U_p b - B_p.toEuclideanLin y‖ := by
  conv_lhs =>
    rw [← h.toEuclideanLin_U_projectedRhs, ← toEuclideanLin_mul_apply, h.mul_V,
      toEuclideanLin_mul_apply, ← map_sub]
  exact norm_toEuclideanLin_eq_of_transpose_mul_self h.transpose_U_mul_self _

/-- **Projected least-squares optimality equivalence**:
`y` is a least-squares minimizer of `min_y ‖B_p y - b_tilde‖` if and only if `V_p y` minimizes
`‖A (V_p z) - b‖` over `z ∈ EuclideanSpace ℝ (Fin p)`. -/
theorem isLeastSquaresSol_projected_iff (h : IsGKBDecomp A b U_p V_p B_p)
    (y : EuclideanSpace ℝ (Fin p)) :
    B_p.IsLeastSquaresSol (projectedRhs U_p b) y ↔
      ∀ z : EuclideanSpace ℝ (Fin p), ‖A.toEuclideanLin (V_p.toEuclideanLin y) - b‖ ≤
        ‖A.toEuclideanLin (V_p.toEuclideanLin z) - b‖ := by
  rw [Matrix.isLeastSquaresSol_iff]; refine forall_congr' fun z ↦ ?_
  rw [norm_sub_rev (B_p.toEuclideanLin y), norm_sub_rev (B_p.toEuclideanLin z),
    norm_sub_rev (A.toEuclideanLin (V_p.toEuclideanLin y)),
    norm_sub_rev (A.toEuclideanLin (V_p.toEuclideanLin z)),
    h.norm_sub_toEuclideanLin_V_eq y, h.norm_sub_toEuclideanLin_V_eq z]

end IsGKBDecomp
end ProjectedMinProb

/-! ### 4. Stationary PIT and Filtered Solution -/
section StationaryPIT

/-- Projected-space stationary PIT iterate sequence `y^{(k)}`,
defined as `iteratedTikhonovIterate B_p b_tilde α y₀`. -/
noncomputable def stationaryPitProjIterate {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) := iteratedTikhonovIterate B_p b_tilde α y₀

/-- Definitional expansion of `stationaryPitProjIterate`. -/
theorem stationaryPitProjIterate_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) :
    stationaryPitProjIterate B_p b_tilde α y₀ = iteratedTikhonovIterate B_p b_tilde α y₀ := by rfl

/-- Base case `k = 0` of `stationaryPitProjIterate`. -/
@[simp, grind =] theorem stationaryPitProjIterate_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) :
    stationaryPitProjIterate B_p b_tilde α y₀ 0 = y₀ := by
  exact iteratedTikhonovIterate_zero B_p b_tilde α y₀

/-- Recursive step `k + 1` of `stationaryPitProjIterate`. -/
@[simp, grind =] theorem stationaryPitProjIterate_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    stationaryPitProjIterate B_p b_tilde α y₀ (k + 1) =
      iteratedTikhonovStep B_p b_tilde α (stationaryPitProjIterate B_p b_tilde α y₀ k) := by
  exact iteratedTikhonovIterate_succ B_p b_tilde α y₀ k

/-- Full-space stationary PIT iterate `x^{(k)} = V_p y^{(k)}`. -/
noncomputable def stationaryPitIterate {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  V_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α y₀ k)

/-- Definitional expansion of `stationaryPitIterate`. -/
theorem stationaryPitIterate_def {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    stationaryPitIterate V_p B_p b_tilde α y₀ k =
      V_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α y₀ k) := by rfl

/-- Base case `k = 0` of `stationaryPitIterate`. -/
@[simp, grind =] theorem stationaryPitIterate_zero {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) :
    stationaryPitIterate V_p B_p b_tilde α y₀ 0 = V_p.toEuclideanLin y₀ := by
  simp [stationaryPitIterate_def]

/-- Explicit projected preconditioned Landweber recurrence for `stationaryPitIterate` matching
`\label{PIT}`: `x^{(k+1)} = x^{(k)} + V_p (B_pᵀ B_p + α^2 I)⁻¹ B_pᵀ (b_tilde - B_p y^{(k)})`. -/
theorem stationaryPitIterate_succ {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    stationaryPitIterate V_p B_p b_tilde α y₀ (k + 1) =
      stationaryPitIterate V_p B_p b_tilde α y₀ k +
        V_p.toEuclideanLin ((B_p.tikhonovMatrix (α ^ 2)).toEuclideanLin
          (b_tilde - B_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α y₀ k))) := by
  rw [stationaryPitIterate_def, stationaryPitIterate_def, stationaryPitProjIterate_succ,
    iteratedTikhonovStep_def, map_add]

/-- Equivalence between `stationaryPitProjIterate` and `precondLandweberIterate` with the SVD
Tikhonov preconditioner `tikhonovPrecond D.V (fullSingularValues D) α`. -/
theorem stationaryPitProjIterate_eq_precondLandweberIterate {q p : ℕ}
    {D : Matrix.FullSVD q p} {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    stationaryPitProjIterate B_p b_tilde α y₀ k =
      precondLandweberIterate B_p (tikhonovPrecond D.V (fullSingularValues D) α) b_tilde y₀ k :=
  (precondLandweberIterate_tikhonovPrecond_eq_iteratedTikhonovIterate hD b_tilde α y₀ k).symm

private noncomputable def rightPrecondCompactSVD {q p : ℕ} (D : Matrix.FullSVD q p) (α : ℝ) :
    Matrix.CompactSVD q p (min q p) where
  U := D.toThin.U
  s := fun i ↦ D.s i / Real.sqrt (D.s i ^ 2 + α ^ 2)
  V := (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id (Fin.castLE (min_le_right q p))

private lemma isCompactSVD_rightPrecondCompactSVD {q p : ℕ} {D : Matrix.FullSVD q p}
    {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p) {α : ℝ} (hα : α ≠ 0) :
    (rightPrecondCompactSVD D α).IsCompactSVD
      (B_p * (tikhonovPrecond D.V (fullSingularValues D) α)⁻¹) := by
  have hDfull := (Matrix.FullSVD.isFullSVD_def D B_p).mp hD
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hDfull.2.1
  have hV_ortho : (rightPrecondCompactSVD D α).V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    simp [rightPrecondCompactSVD, Matrix.mul_apply, Matrix.one_apply,
      (Fin.castLE_injective (min_le_right q p)).eq_iff]
  have hB_eq : B_p * (tikhonovPrecond D.V (fullSingularValues D) α)⁻¹ =
      (rightPrecondCompactSVD D α).eval := by
    rw [hDfull.2.2.2.2, Matrix.FullSVD.eval_def, inv_tikhonovPrecond hDfull.2.1 _ hα, show
      D.U * D.sigmaMatrix * D.Vᵀ * (D.V * Matrix.diagonal fun j ↦
        (Real.sqrt (fullSingularValues D j ^ 2 + α ^ 2))⁻¹) =
        D.U * D.sigmaMatrix * Matrix.diagonal fun j ↦
          (Real.sqrt (fullSingularValues D j ^ 2 + α ^ 2))⁻¹ from
      calc _ = D.U * D.sigmaMatrix * (D.Vᵀ * D.V) * Matrix.diagonal fun j ↦
            (Real.sqrt (fullSingularValues D j ^ 2 + α ^ 2))⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVtV, Matrix.mul_one]]
    ext i j; rw [Matrix.mul_diagonal, Matrix.CompactSVD.eval_apply]
    have hinner : (D.U * D.sigmaMatrix) i j =
        if hj : j.1 < q then D.U i ⟨j.1, hj⟩ * D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ else 0 := by
      rw [Matrix.mul_apply]; split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j.1, hj⟩ (fun _ _ ha ↦ by
            simp [Matrix.FullSVD.sigmaMatrix_apply, show _ ≠ j.1 from fun h ↦ ha (Fin.ext h)])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [Matrix.FullSVD.sigmaMatrix_apply]
      · exact Finset.sum_eq_zero fun a _ ↦ by
          simp [Matrix.FullSVD.sigmaMatrix_apply, show a.1 ≠ j.1 from fun h ↦ hj (h ▸ a.2)]
    rw [hinner]; by_cases hj : j.1 < q
    · let k₀ : Fin (min q p) := ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩
      rw [dite_eq_left hj, fullSingularValues_of_lt D hj]; symm
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [rightPrecondCompactSVD,
          show j ≠ Fin.castLE (min_le_right q p) k from
            fun e ↦ hk (Fin.ext (by simpa [k₀] using (congrArg Fin.val e).symm))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [rightPrecondCompactSVD, k₀, Matrix.one_apply, div_eq_mul_inv, mul_assoc]
    · rw [dite_eq_right hj, zero_mul]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [rightPrecondCompactSVD, show j ≠ Fin.castLE (min_le_right q p) k from fun e ↦
        hj (by simpa [e] using lt_of_lt_of_le k.2 (min_le_left q p))]
  exact ⟨hD.toOrderedThinSVD.1.1, hV_ortho,
    fun i ↦ div_nonneg (hDfull.2.2.1 i) (Real.sqrt_nonneg _), hB_eq⟩

/-- **Filtered solution of stationary PIT**: for any
full SVD `D : Matrix.FullSVD q p` of `B_p` with strictly positive singular values `∀ i, 0 < D.s i`
and any `α ≠ 0`, the `k`-th projected stationary PIT iterate starting from `y₀ = 0` equals the
SVD-filtered solution with stationary PIT filter factors
`1 - (α ^ 2 / (D.s i ^ 2 + α ^ 2)) ^ k`. -/
theorem stationaryPitProjIterate_eq_svdFilteredSol {q p : ℕ}
    {D : Matrix.FullSVD q p} {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (hs : ∀ i : Fin (min q p), 0 < D.s i) (b_tilde : EuclideanSpace ℝ (Fin q))
    {α : ℝ} (hα : α ≠ 0) (k : ℕ) :
    stationaryPitProjIterate B_p b_tilde α 0 k =
      svdFilteredSolFull D b_tilde (fun i ↦ stationaryFilterFactor (D.s i) α k) := by
  have hDfull := (Matrix.FullSVD.isFullSVD_def D B_p).mp hD
  let M : Matrix (Fin p) (Fin p) ℝ := tikhonovPrecond D.V (fullSingularValues D) α
  have hM : IsUnit M := isUnit_tikhonovPrecond hDfull.2.1 (fullSingularValues D) hα
  have hD_hat := isCompactSVD_rightPrecondCompactSVD hD hα
  have hs_hat : ∀ i : Fin (min q p), 0 < (rightPrecondCompactSVD D α).s i := fun i ↦
    div_pos (hs i)
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα)))
  rw [stationaryPitProjIterate_eq_precondLandweberIterate hD,
    precondLandweberIterate_eq_inv_landweberIterate B_p hM b_tilde 0 k, map_zero,
    landweberIterate_one_eq_svdFilteredSol hD_hat hs_hat b_tilde k,
    svdFilteredSol_def, map_sum, svdFilteredSolFull_def, svdFilteredSol_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hM_inv := inv_tikhonovPrecond hDfull.2.1 (fullSingularValues D) hα
  let j_p : Fin p := Fin.castLE (min_le_right q p) j
  have hj_q : j_p.1 < q := lt_of_lt_of_le j.2 (min_le_left q p)
  have hcol_M : M⁻¹.toEuclideanLin (WithLp.toLp 2 ((rightPrecondCompactSVD D α).V.col j)) =
      (Real.sqrt (D.s j ^ 2 + α ^ 2))⁻¹ • WithLp.toLp 2 (D.toThin.V.col j) := by
    have hV_col : WithLp.toLp 2 ((rightPrecondCompactSVD D α).V.col j) =
        EuclideanSpace.single j_p 1 := by
      ext r; simp [rightPrecondCompactSVD, PiLp.single_apply, Matrix.one_apply, j_p]
    rw [hV_col, toEuclideanLin_single_one]; apply WithLp.ofLp_injective 2; ext r
    have hfull : fullSingularValues D j_p = D.s j := by
      simpa only [j_p, Fin.val_castLE] using fullSingularValues_of_lt D hj_q
    change M⁻¹ r j_p = (Real.sqrt (D.s j ^ 2 + α ^ 2))⁻¹ * D.V r j_p
    rw [hM_inv, Matrix.mul_diagonal, hfull, mul_comm]
  have hden : 0 < D.s j ^ 2 + α ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hα)
  have hfilt_eq : landweberFilter ((rightPrecondCompactSVD D α).s j) 1 k =
      stationaryFilterFactor (D.s j) α k := by
    rw [landweberFilter_def, stationaryFilterFactor_def]; congr 2
    change 1 - 1 * (D.s j / Real.sqrt (D.s j ^ 2 + α ^ 2)) ^ 2 = α ^ 2 / (D.s j ^ 2 + α ^ 2)
    rw [one_mul, div_pow, Real.sq_sqrt hden.le]; field_simp [hden.ne']; ring
  rw [map_smul, hcol_M, smul_smul, hfilt_eq]; congr 1
  change stationaryFilterFactor (D.s j) α k *
      (⟪WithLp.toLp 2 (D.toThin.U.col j), b_tilde⟫_ℝ / (D.s j / Real.sqrt (D.s j ^ 2 + α ^ 2))) *
      (Real.sqrt (D.s j ^ 2 + α ^ 2))⁻¹ =
    stationaryFilterFactor (D.s j) α k * (⟪WithLp.toLp 2 (D.toThin.U.col j), b_tilde⟫_ℝ / D.s j)
  field_simp [(hs j).ne', (Real.sqrt_pos.mpr hden).ne']

/-- **Filtered solution of stationary PIT (`\label{prop1}`, GKB specialization)**: under
`IsGKBDecomp A b U_p V_p B_p`, positivity of all singular values of `B_p` is automatic, so for
any `D.IsFullSVD B_p` and `α ≠ 0`, `stationaryPitProjIterate B_p (projectedRhs U_p b) α 0 k =
svdFilteredSolFull D (projectedRhs U_p b) (fun i ↦ stationaryFilterFactor (D.s i) α k)`. -/
theorem stationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) {α : ℝ} (hα : α ≠ 0) (k : ℕ) :
    stationaryPitProjIterate B_p (projectedRhs U_p b) α 0 k =
      svdFilteredSolFull D (projectedRhs U_p b) (fun i ↦ stationaryFilterFactor (D.s i) α k) :=
  stationaryPitProjIterate_eq_svdFilteredSol hD (h.fullSVD_singularValues_pos hD)
    (projectedRhs U_p b) hα k

/-- **Projected full-space filtered representation (`x^{(k)} = V_p y^{(k)}`)**: under
`IsGKBDecomp A b U_p V_p B_p`, `D.IsFullSVD B_p`, and `α ≠ 0`, the full-space stationary PIT
iterate expands in the mapped right singular vectors `V_p * D.toThin.V`. -/
theorem stationaryPitIterate_eq_sum_V {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) {α : ℝ} (hα : α ≠ 0) (k : ℕ) :
    stationaryPitIterate V_p B_p (projectedRhs U_p b) α 0 k =
      ∑ i : Fin (min (p + 1) p),
        (stationaryFilterFactor (D.s i) α k *
          (⟪WithLp.toLp 2 (D.toThin.U.col i), projectedRhs U_p b⟫_ℝ / D.s i)) •
          WithLp.toLp 2 ((V_p * D.toThin.V).col i) := by
  rw [stationaryPitIterate_def, stationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp h hD hα k,
    svdFilteredSolFull_def, svdFilteredSol_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; rfl

end StationaryPIT

/-! ### 5. Filter Comparison Discrepancy (line 271 of `LowPrecPIT_paper.tex`) -/

section FilterComparisonDiscrepancy

/-- **Sharp characterization of the stationary PIT vs. Landweber filter factor inequality**:
for `0 < σ < 1`, `0 < α`, and `1 ≤ k`, `(α^2 / (σ^2 + α^2))^k < (1 - σ^2)^k` holds if and only if
`σ^2 + α^2 < 1`. -/
theorem stationaryFilterFactor_complement_lt_landweber_iff {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    (α ^ 2 / (σ ^ 2 + α ^ 2)) ^ k < (1 - σ ^ 2) ^ k ↔ σ ^ 2 + α ^ 2 < 1 := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ0
  have hσ2_lt : σ ^ 2 < 1 := by nlinarith
  rw [pow_lt_pow_iff_left₀ (by positivity) (sub_nonneg.mpr hσ2_lt.le) (by omega : k ≠ 0),
    div_lt_iff₀ (by positivity)]
  have hid : (1 - σ ^ 2) * (σ ^ 2 + α ^ 2) - α ^ 2 = σ ^ 2 * (1 - (σ ^ 2 + α ^ 2)) := by ring
  refine ⟨fun hlt ↦ ?_, fun hsum ↦ by linarith [mul_pos hσ2_pos (sub_pos.mpr hsum), hid]⟩
  have hsub := (mul_pos_iff_of_pos_left hσ2_pos).mp (show 0 < σ ^ 2 * (1 - (σ ^ 2 + α ^ 2)) by
    linarith [hid])
  linarith

/-- Filter-factor comparison form of `stationaryFilterFactor_complement_lt_landweber_iff`:
for `0 < σ < 1`, `0 < α`, and `1 ≤ k`, `landweberFilter σ 1 k < stationaryFilterFactor σ α k`
holds if and only if `σ^2 + α^2 < 1`. -/
theorem landweberFilter_lt_stationaryFilterFactor_iff {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    landweberFilter σ 1 k < stationaryFilterFactor σ α k ↔ σ ^ 2 + α ^ 2 < 1 := by
  rw [landweberFilter_def, stationaryFilterFactor_def, one_mul]
  have hsub : 1 - (1 - σ ^ 2) ^ k < 1 - (α ^ 2 / (σ ^ 2 + α ^ 2)) ^ k ↔
      (α ^ 2 / (σ ^ 2 + α ^ 2)) ^ k < (1 - σ ^ 2) ^ k := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hsub.trans (stationaryFilterFactor_complement_lt_landweber_iff hσ0 hσ1 hα hk)

/-- **Counterexample to line 271 of `LowPrecPIT_paper.tex`**: there exist a `2 × 2` matrix
`A = diag(1, 1/2)` with `‖A.toEuclideanLin.toContinuousLinearMap‖ = 1`, `b = (1, 1)`, a `1`-step
Golub–Kahan decomposition `(U_p, V_p, B_p)` with nonzero diagonal `B_p 0 0 ≠ 0`, a full SVD `D` of
`B_p`, `α = 1 > 0`, and `k = 1` such that `0 < D.s ⟨0, by decide⟩ < 1` yet
`(1 - D.s ⟨0, by decide⟩ ^ 2) ^ k < (α ^ 2 / (D.s ⟨0, by decide⟩ ^ 2 + α ^ 2)) ^ k`. -/
theorem exists_gkb_pit_filter_not_lt_landweber :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (U_p : Matrix (Fin 2) (Fin 2) ℝ) (V_p : Matrix (Fin 2) (Fin 1) ℝ)
      (B_p : Matrix (Fin 2) (Fin 1) ℝ) (D : Matrix.FullSVD 2 1) (α : ℝ) (k : ℕ),
      ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
      IsGKBDecomp A b U_p V_p B_p ∧ (∀ j : Fin 1, B_p j.castSucc j ≠ 0) ∧ D.IsFullSVD B_p ∧
      0 < α ∧ 1 ≤ k ∧ 0 < D.s ⟨0, by decide⟩ ∧ D.s ⟨0, by decide⟩ < 1 ∧
      (1 - D.s ⟨0, by decide⟩ ^ 2) ^ k < (α ^ 2 / (D.s ⟨0, by decide⟩ ^ 2 + α ^ 2)) ^ k ∧
      stationaryFilterFactor (D.s ⟨0, by decide⟩) α k <
        landweberFilter (D.s ⟨0, by decide⟩) 1 k := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let U_p : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2
  let V_p : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then 2 / Real.sqrt 5 else 1 / Real.sqrt 5
  let B_p : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then Real.sqrt 5 / (2 * Real.sqrt 2) else 3 / (2 * Real.sqrt 10)
  let D : Matrix.FullSVD 2 1 := Matrix.canonicalFullSVD B_p
  have hD : D.IsFullSVD B_p := Matrix.isFullSVD_canonicalFullSVD B_p
  have ⟨h2ne, h5ne⟩ : Real.sqrt 2 ≠ 0 ∧ Real.sqrt 5 ≠ 0 := ⟨by positivity, by positivity⟩
  have ⟨hs2, hs5⟩ : Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 5 ^ 2 = 5 :=
    ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have hs10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
  have hnorm_A : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    let D0 : Matrix.CompactSVD 2 2 2 := ⟨1, ![1, (1 / 2 : ℝ)], 1⟩
    have hD0 : D0.IsCompactSVD A := ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> norm_num [D0], by simp [D0, A, Matrix.CompactSVD.eval_def]⟩
    have hD_A : (D0.castRank (by decide : 2 = min 2 2)).IsOrderedThinSVD A :=
      ⟨hD0.castRank _, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D0]; norm_num⟩
    simpa [D0] using (hD_A.singularValues_zero_eq_l2_opNorm (by decide : 0 < min 2 2)).symm
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b] at this
  have hbnorm : ‖b‖ = Real.sqrt 2 := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [b, hs2]; norm_num)
  have hU_gram : U_pᵀ * U_p = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U_p, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, ↓reduceIte]
    · field_simp; ring_nf; rw [hs2]
    · ring
    · ring
    · field_simp; ring_nf; rw [hs2]
  have hGKB : IsGKBDecomp A b U_p V_p B_p := by
    refine ⟨by decide, hb_ne, hU_gram,
      by ext i j; fin_cases i; fin_cases j; simp [V_p, Matrix.mul_apply, Fin.sum_univ_two]
         field_simp; rw [hs5]; norm_num,
      by ext i; fin_cases i <;> simp [U_p, b, hbnorm],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij,
      fun j ↦ by fin_cases j; simp only [B_p, Matrix.of_apply]; positivity, ?_, ?_⟩
    · ext i j; fin_cases j; fin_cases i <;>
      · simp [A, V_p, U_p, B_p, Matrix.mul_apply, Fin.sum_univ_two, hs10]
        field_simp; ring_nf; rw [hs2, hs5]; norm_num
    · ext i j; fin_cases j; fin_cases i <;>
      · simp [A, U_p, V_p, B_p, Matrix.mul_apply, Fin.sum_univ_two]; field_simp
  have hσ_sq : D.s ⟨0, by decide⟩ ^ 2 = 17 / 20 := by
    have hsum := hD.toOrderedThinSVD.1.sum_sq_eq_sum_sq_entries
    rw [Fintype.sum_eq_single ⟨0, by decide⟩
        (fun x hx ↦ absurd (Fin.ext (by have := x.2; omega)) hx),
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one] at hsum
    simp only [Matrix.FullSVD.toThin_s, B_p, Matrix.of_apply] at hsum
    rw [hsum]; norm_num; rw [div_pow, div_pow, mul_pow, mul_pow, hs5, hs2,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hσ_pos : 0 < D.s ⟨0, by decide⟩ := hGKB.fullSVD_singularValues_pos hD ⟨0, by decide⟩
  refine ⟨A, b, U_p, V_p, B_p, D, 1, 1, hnorm_A, hGKB,
    fun j ↦ by fin_cases j; simp only [B_p, Matrix.of_apply]; positivity, hD, one_pos, le_rfl,
    hσ_pos, (sq_lt_sq₀ hσ_pos.le zero_le_one).mp (by rw [hσ_sq]; norm_num),
    by rw [pow_one, pow_one, one_pow, hσ_sq]; norm_num,
    by rw [landweberFilter_def, stationaryFilterFactor_def, one_mul, pow_one, pow_one, one_pow,
      hσ_sq]; norm_num⟩

end FilterComparisonDiscrepancy
end Papers.arxiv_2512_00669
