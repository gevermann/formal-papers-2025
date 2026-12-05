module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.FeketeTriangles
public import Papers.arxiv_2506_03025.PaduaHistopolation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Approximate Fekete and Discrete Leja Triangles and Row-Reordering Invariance

Formalization of greedy numerical linear algebra triangle extraction (Algorithms 2 and 3),
finite-mesh Lebesgue growth beyond `\dim(\mathbb{P}_m(\mathbb{R}^2))`, and Algorithm 4
row-reordering invariance from Sections 3.1–3.3 of Ludovico Bruni Bruno, Francesco Dell'Accio,
Wolfgang Erb, and Federico Nudo, *Bivariate polynomial histopolation techniques on Padua, Fekete
and Leja triangles* (`arXiv:2506.03025v1`). Named Padua, approximate Fekete, and discrete Leja
histopolation and histopolation-regression operators are constructed in `Operators.lean`.

## Main declarations

* `IsColPivotedQR`, `exists_isColPivotedQR`, `approxFeketeIdx`, `approxFeketeTriangles`,
  `isHistopolationUnisolvent_iff_diag_pos_of_isColPivotedQR`,
  `isHistopolationUnisolvent_of_isColPivotedQR_of_injective`:
  column-pivoted QR factorization of `Wᵀ` (`Algorithm \ref{algFek}`) with greedy residual
  `ℓ²`-norm maximality and guaranteed histopolation unisolvence at full column rank.
* `IsPartialPivotedLU`, `exists_isPartialPivotedLU`, `discreteLejaIdx`, `discreteLejaTriangles`,
  `abs_det_replacedRow_le_of_isPartialPivotedLU`,
  `isHistopolationUnisolvent_iff_diag_ne_zero_of_isPartialPivotedLU`,
  `isHistopolationUnisolvent_of_isPartialPivotedLU_of_injective`:
  partial-pivoted LU factorization of `W` (`Algorithm \ref{algLeja}`) with progressive leading
  submatrix determinant maximality (`|L_{i,j}| ≤ 1`) and guaranteed unisolvence at full rank.
* `friedrichsKeller_two_discreteFekete_lebesgue_gt_paduaDim`:
  explicit proof of the finite-mesh observation (`paper.tex:817, 873`) that on `𝒯_8^reg`
  (`n = 2`, `m = 2`) exact discrete Fekete, column-pivoted QR approximate Fekete, and
  partial-pivoted LU discrete Leja families satisfy `ℒ_2(𝒯_6) ≥ 47 / 6 > 6 = dim(ℙ_2(ℝ²))`,
  strictly exceeding `\eqref{eq:LebFek}`.
* `kktCoeff_perm_eq`, `histopolationRegressionPolyOp_perm_eq`,
  `histopolationRegressionCLM_perm_eq`, `exists_perm_extending_emb`,
  `histopolationRegressionCLM_reorder_first_eq`:
  row-reordering invariance justifying `Algorithm \ref{algfinal}`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Algorithm `\ref{algFek}` (`paper.tex:819-832`): `IsColPivotedQR`, `exists_isColPivotedQR`,
    `approxFeketeTriangles`, `isHistopolationUnisolvent_of_isColPivotedQR_of_injective`.
  * Algorithm `\ref{algLeja}` (`paper.tex:839-852`): `IsPartialPivotedLU`,
    `exists_isPartialPivotedLU`, `discreteLejaTriangles`,
    `abs_det_replacedRow_le_of_isPartialPivotedLU`,
    `isHistopolationUnisolvent_of_isPartialPivotedLU_of_injective`.
  * Finite-mesh violation of `\eqref{eq:LebFek}` (`paper.tex:817, 873`):
    `friedrichsKeller_two_discreteFekete_lebesgue_gt_paduaDim`.
  * Section 3.3 & Algorithm `\ref{algfinal}` (`paper.tex:907, 1027-1049`):
    `kktCoeff_perm_eq`, `histopolationRegressionPolyOp_perm_eq`,
    `histopolationRegressionCLM_perm_eq`, `histopolationRegressionCLM_reorder_first_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Column-Pivoted QR and Approximate Fekete Triangles -/

/-- A column-pivoted QR factorization of `Wᵀ` consists of an orthogonal matrix
`Q ∈ unitaryGroup (Fin M) ℝ`, an upper-trapezoidal matrix `R : Matrix (Fin M) (Fin N) ℝ` with
nonnegative diagonal, and a column permutation `σ : Equiv.Perm (Fin N)` such that
`Q * R = Wᵀ * (σ⁻¹).permMatrix ℝ` (whose `j`-th column is column `σ j` of `Wᵀ`, i.e., row `σ j` of
`W`) and every active pivot column maximizes the residual `ℓ²`-norm `∑_{i ≥ k} R_{i, j}²` among all
remaining columns `j ≥ k`. -/
@[expose] def IsColPivotedQR {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix (Fin M) (Fin M) ℝ) (R : Matrix (Fin M) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : Prop :=
  Q ∈ Matrix.unitaryGroup (Fin M) ℝ ∧
    R.IsUpperTrapezoidal ∧
    (∀ i : Fin M, ∀ j : Fin N, (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
    Q * R = Wᵀ * (σ⁻¹).permMatrix ℝ ∧
    ∀ (k : ℕ) (_hkM : k < M) (hkN : k < N) (j : Fin N), k ≤ j.val →
      (∑ i : Fin M, if k ≤ i.val then R i j ^ 2 else 0) ≤
        ∑ i : Fin M, if k ≤ i.val then R i ⟨k, hkN⟩ ^ 2 else 0

theorem isColPivotedQR_def {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ)
    (Q : Matrix (Fin M) (Fin M) ℝ) (R : Matrix (Fin M) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    IsColPivotedQR W Q R σ ↔
      Q ∈ Matrix.unitaryGroup (Fin M) ℝ ∧
        R.IsUpperTrapezoidal ∧
        (∀ i : Fin M, ∀ j : Fin N, (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
        Q * R = Wᵀ * (σ⁻¹).permMatrix ℝ ∧
        ∀ (k : ℕ) (_hkM : k < M) (hkN : k < N) (j : Fin N), k ≤ j.val →
          (∑ i : Fin M, if k ≤ i.val then R i j ^ 2 else 0) ≤
            ∑ i : Fin M, if k ≤ i.val then R i ⟨k, hkN⟩ ^ 2 else 0 :=
  Iff.rfl

private lemma mul_inv_permMatrix_apply {m n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] (A : Matrix m n R) (σ : Equiv.Perm n) (i : m) (j : n) :
    (A * (σ⁻¹).permMatrix R) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [PEquiv.toMatrix_apply]
  · intro r _ hr
    have hne : σ.symm r ≠ j := fun h ↦ hr (by rw [← h, σ.apply_symm_apply])
    simp [PEquiv.toMatrix_apply, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def liftPermZeroFL {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases with | zero => rfl | succ i => simp
  right_inv i := by cases i using Fin.cases with | zero => rfl | succ i => simp

@[simp] private lemma liftPermZeroFL_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermZeroFL σ 0 = 0 := rfl

@[simp] private lemma liftPermZeroFL_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermZeroFL σ i.succ = (σ i).succ := rfl

private def liftOrthZero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

private lemma liftOrthZero_transpose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    (liftOrthZero U)ᵀ = liftOrthZero Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftOrthZero]

private lemma liftOrthZero_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    liftOrthZero U * liftOrthZero V = liftOrthZero (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftOrthZero, Matrix.mul_apply]

private lemma liftOrthZero_one {m : ℕ} : liftOrthZero (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftOrthZero, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftOrthZero_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    liftOrthZero U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, liftOrthZero_transpose, liftOrthZero_mul]
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU'
  rw [hU', liftOrthZero_one]

private lemma mulVec_dotProduct_fl {ι δ : Type*} [Fintype ι] [Fintype δ]
    (M : Matrix ι δ ℝ) (v : δ → ℝ) (w : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma orth_preserve_col_sq {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    ∑ i : Fin m, (Uᵀ *ᵥ v) i ^ 2 = ∑ i : Fin m, v i ^ 2 := by
  have hUTU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact mul_eq_one_comm.mp h
  have hd : ∀ w : Fin m → ℝ, ∑ i : Fin m, w i ^ 2 = w ⬝ᵥ w := fun w ↦ by
    simp [dotProduct, sq]
  rw [hd, hd, mulVec_dotProduct_fl, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    hUTU, Matrix.one_mulVec]

private lemma exists_orth_transpose_mulVec_eq_norm {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ,
      Uᵀ *ᵥ x = ‖WithLp.toLp 2 x‖ • Pi.single 0 1 := by
  let A : Matrix (Fin (m + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  obtain ⟨Q, hQ, R, hR_trap, hR_nn, hA⟩ := Matrix.exists_qr_factorization A
  refine ⟨Q, hQ, ?_⟩
  have hQTQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hQTx : ∀ i : Fin (m + 1), (Qᵀ *ᵥ x) i = R i 0 := fun i ↦ by
    have hR_eq : Qᵀ * A = R := by rw [hA, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
    simpa [A, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun hR_eq i) 0
  have hR_succ : ∀ i : Fin m, R i.succ 0 = 0 := fun i ↦
    Matrix.isUpperTrapezoidal_iff.mp hR_trap i.succ 0 (Nat.zero_lt_succ _)
  have hR_sq : R 0 0 ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hsum := orth_preserve_col_sq hQ x
    simp_rw [hQTx] at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp_rw [hR_succ, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero] at hsum
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hsum
  have hR00_nn : 0 ≤ R 0 0 := hR_nn 0 0 rfl
  have hR00 : R 0 0 = ‖WithLp.toLp 2 x‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  ext i
  rw [hQTx i]
  cases i using Fin.cases with
  | zero => simp [hR00]
  | succ i' => simp [hR_succ i']

private lemma exists_colPivotedQR_matrix {M N : ℕ} :
    ∀ A : Matrix (Fin M) (Fin N) ℝ,
      ∃ (Q : Matrix (Fin M) (Fin M) ℝ) (R : Matrix (Fin M) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)),
        Q ∈ Matrix.unitaryGroup (Fin M) ℝ ∧
          R.IsUpperTrapezoidal ∧
          (∀ i : Fin M, ∀ j : Fin N, (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
          Q * R = A * (σ⁻¹).permMatrix ℝ ∧
          ∀ (k : ℕ) (_hkM : k < M) (hkN : k < N) (j : Fin N), k ≤ j.val →
            (∑ i : Fin M, if k ≤ i.val then R i j ^ 2 else 0) ≤
              ∑ i : Fin M, if k ≤ i.val then R i ⟨k, hkN⟩ ^ 2 else 0 := by
  induction N generalizing M with
  | zero =>
      intro A
      exact ⟨1, A, 1, Submonoid.one_mem _, Matrix.isUpperTrapezoidal_iff.mpr fun _ j ↦ Fin.elim0 j,
        fun _ j ↦ Fin.elim0 j, by simp, fun _ _ hkN ↦ absurd hkN (Nat.not_lt_zero _)⟩
  | succ N ih =>
      cases M with
      | zero =>
          intro A
          exact ⟨1, A, 1, Submonoid.one_mem _,
            Matrix.isUpperTrapezoidal_iff.mpr fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
            by ext i; exact Fin.elim0 i, fun _ hkM ↦ absurd hkM (Nat.not_lt_zero _)⟩
      | succ M =>
          intro A
          obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1)))
            (fun j ↦ ∑ i : Fin (M + 1), A i j ^ 2) Finset.univ_nonempty
          let τ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 j₀
          let A₁ : Matrix (Fin (M + 1)) (Fin (N + 1)) ℝ := A * (τ⁻¹).permMatrix ℝ
          obtain ⟨U₀, hU₀, hU₀_col⟩ := exists_orth_transpose_mulVec_eq_norm (fun i ↦ A₁ i 0)
          let M₀ : Matrix (Fin (M + 1)) (Fin (N + 1)) ℝ := U₀ᵀ * A₁
          let B : Matrix (Fin M) (Fin N) ℝ := Matrix.of fun i j ↦ M₀ i.succ j.succ
          obtain ⟨Q', R', σ', hQ', hR'_trap, hR'_nn, hQR', hR'_max⟩ := ih B
          let Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := U₀ * liftOrthZero Q'
          have hQ : Q ∈ Matrix.unitaryGroup (Fin (M + 1)) ℝ :=
            Submonoid.mul_mem _ hU₀ (liftOrthZero_mem_unitaryGroup hQ')
          let σ : Equiv.Perm (Fin (N + 1)) := τ * liftPermZeroFL σ'
          let R : Matrix (Fin (M + 1)) (Fin (N + 1)) ℝ := Qᵀ * (A * (σ⁻¹).permMatrix ℝ)
          have hQTQ : Qᵀ * Q = 1 := by
            have h := Matrix.mem_unitaryGroup_iff'.mp hQ
            rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
          have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
          have hQR_eq : Q * R = A * (σ⁻¹).permMatrix ℝ := by
            dsimp only [R]; rw [← Matrix.mul_assoc, hQQT, Matrix.one_mul]
          have hAσ_col0 : ∀ i : Fin (M + 1), (A * (σ⁻¹).permMatrix ℝ) i 0 = A₁ i 0 := fun i ↦ by
            dsimp only [A₁]
            rw [mul_inv_permMatrix_apply, mul_inv_permMatrix_apply]
            simp [σ]
          have hAσ_succ : ∀ (i : Fin (M + 1)) (j : Fin N),
              (A * (σ⁻¹).permMatrix ℝ) i j.succ = A₁ i (σ' j).succ := fun i j ↦ by
            dsimp only [A₁]
            rw [mul_inv_permMatrix_apply, mul_inv_permMatrix_apply]
            simp [σ]
          have hM₀_col0 : ∀ i : Fin (M + 1),
              M₀ i 0 = (‖WithLp.toLp 2 (fun k ↦ A₁ k 0)‖ • Pi.single (0 : Fin (M + 1)) (1 : ℝ)) i :=
            fun i ↦ by
              simpa [M₀, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun hU₀_col i
          have hR_as_lift : R = (liftOrthZero Q')ᵀ *
              (M₀ * ((liftPermZeroFL σ')⁻¹).permMatrix ℝ) := by
            ext i j
            have h1 : (A * (σ⁻¹).permMatrix ℝ) = A₁ * ((liftPermZeroFL σ')⁻¹).permMatrix ℝ := by
              ext r c
              dsimp only [A₁]
              rw [mul_inv_permMatrix_apply, mul_inv_permMatrix_apply, mul_inv_permMatrix_apply]
              simp [σ]
            simp [R, Q, M₀, h1, Matrix.transpose_mul, Matrix.mul_assoc]
          have hR_00 : R 0 0 = ‖WithLp.toLp 2 (fun k ↦ A₁ k 0)‖ := by
            rw [hR_as_lift, liftOrthZero_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
            simp [liftOrthZero, mul_inv_permMatrix_apply, hM₀_col0]
          have hR_succ_0 : ∀ i : Fin M, R i.succ 0 = 0 := fun i ↦ by
            rw [hR_as_lift, liftOrthZero_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
            simp [liftOrthZero, mul_inv_permMatrix_apply, hM₀_col0]
          have hQ'R' : Q'ᵀ * (B * (σ'⁻¹).permMatrix ℝ) = R' := by
            have hQ'T : Q'ᵀ * Q' = 1 := by
              have h := Matrix.mem_unitaryGroup_iff'.mp hQ'
              rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
            rw [← hQR', ← Matrix.mul_assoc, hQ'T, Matrix.one_mul]
          have hR_succ_succ : ∀ (i : Fin M) (j : Fin N), R i.succ j.succ = R' i j := fun i j ↦ by
            rw [← hQ'R', hR_as_lift, liftOrthZero_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [liftOrthZero, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
              Matrix.transpose_apply, zero_mul, zero_add]
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_inv_permMatrix_apply, mul_inv_permMatrix_apply]
            simp [B]
          refine ⟨Q, R, σ, hQ, Matrix.isUpperTrapezoidal_iff.mpr ?_, ?_, hQR_eq, ?_⟩
          · intro i j hji
            cases i using Fin.cases with
            | zero => exact absurd hji (Nat.not_lt_zero _)
            | succ i' =>
                cases j using Fin.cases with
                | zero => exact hR_succ_0 i'
                | succ j' =>
                    rw [hR_succ_succ]
                    exact Matrix.isUpperTrapezoidal_iff.mp hR'_trap i' j'
                      (Nat.lt_of_succ_lt_succ hji)
          · intro i j hij
            cases i using Fin.cases with
            | zero =>
                cases j using Fin.cases with
                | zero => rw [hR_00]; exact norm_nonneg _
                | succ j' => simp at hij
            | succ i' =>
                cases j using Fin.cases with
                | zero => simp at hij
                | succ j' =>
                    rw [hR_succ_succ]
                    exact hR'_nn i' j' (Nat.succ.inj hij)
          · intro k hkM hkN j hkj
            cases k with
            | zero =>
                simp only [Nat.zero_le, ↓reduceIte]
                have hcol_norm : ∀ c : Fin (N + 1),
                    ∑ i : Fin (M + 1), R i c ^ 2 = ∑ i : Fin (M + 1), A i (σ c) ^ 2 := fun c ↦ by
                  have hRc : (fun i ↦ R i c) = Qᵀ *ᵥ (fun i ↦ (A * (σ⁻¹).permMatrix ℝ) i c) := by
                    ext i; simp [R, Matrix.mulVec, dotProduct, Matrix.mul_apply]
                  have heq : (∑ i : Fin (M + 1), R i c ^ 2) =
                      ∑ i : Fin (M + 1), (Qᵀ *ᵥ fun r ↦ (A * (σ⁻¹).permMatrix ℝ) r c) i ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [congrFun hRc i]
                  rw [heq, orth_preserve_col_sq hQ]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [mul_inv_permMatrix_apply]
                have h0_eq : (⟨0, hkN⟩ : Fin (N + 1)) = 0 := rfl
                rw [h0_eq, hcol_norm j, hcol_norm 0]
                have hσ0 : σ 0 = j₀ := by simp [σ, τ]
                rw [hσ0]
                exact hj₀_max (σ j) (Finset.mem_univ _)
            | succ k' =>
                cases j using Fin.cases with
                | zero => exact absurd hkj (Nat.not_succ_le_zero _)
                | succ j' =>
                    have hkM' : k' < M := Nat.lt_of_succ_lt_succ hkM
                    have hkN' : k' < N := Nat.lt_of_succ_lt_succ hkN
                    have hkj' : k' ≤ j'.val := Nat.le_of_succ_le_succ hkj
                    have hsum_eq : ∀ c : Fin N,
                        (∑ i : Fin (M + 1), if k' + 1 ≤ i.val then R i c.succ ^ 2 else 0) =
                          ∑ i : Fin M, if k' ≤ i.val then R' i c ^ 2 else 0 := fun c ↦ by
                      rw [Fin.sum_univ_succ]
                      have h0 : ¬ (k' + 1 ≤ 0) := Nat.not_succ_le_zero k'
                      simp only [Fin.val_zero, h0, ↓reduceIte, zero_add,
                        Fin.val_succ, Nat.succ_le_succ_iff, hR_succ_succ]
                    have hk_succ : (⟨k' + 1, hkN⟩ : Fin (N + 1)) = (⟨k', hkN'⟩ : Fin N).succ := rfl
                    rw [hk_succ, hsum_eq j', hsum_eq ⟨k', hkN'⟩]
                    exact hR'_max k' hkM' hkN' j' hkj'

/-- Unconditional existence of a column-pivoted QR factorization for any real collocation matrix
`W : Matrix (Fin N) (Fin M) ℝ`. -/
theorem exists_isColPivotedQR {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ) :
    ∃ (Q : Matrix (Fin M) (Fin M) ℝ) (R : Matrix (Fin M) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)),
      IsColPivotedQR W Q R σ := by
  obtain ⟨Q, R, σ, h1, h2, h3, h4, h5⟩ := exists_colPivotedQR_matrix Wᵀ
  exact ⟨Q, R, σ, h1, h2, h3, h4, h5⟩

/-- Index embedding `k ↦ σ (Fin.castLE hMN k)` selecting the first `M` pivot indices from `σ`. -/
@[expose] def approxFeketeIdx {M N : ℕ} (hMN : M ≤ N) (σ : Equiv.Perm (Fin N)) :
    Fin M ↪ Fin N :=
  ⟨fun k ↦ σ (Fin.castLE hMN k), σ.injective.comp (Fin.castLE_injective hMN)⟩

@[simp, grind =]
theorem approxFeketeIdx_apply {M N : ℕ} (hMN : M ≤ N) (σ : Equiv.Perm (Fin N)) (k : Fin M) :
    approxFeketeIdx hMN σ k = σ (Fin.castLE hMN k) :=
  rfl

/-- Approximate Fekete triangle family `𝒯_M^Fek` extracted from `t` via column-pivoted QR. -/
@[expose] def approxFeketeTriangles {m N : ℕ} (hMN : paduaDim m ≤ N) (t : Fin N → Tri2)
    (σ : Equiv.Perm (Fin N)) : Fin (paduaDim m) → Tri2 :=
  t ∘ approxFeketeIdx hMN σ

@[simp, grind =]
theorem approxFeketeTriangles_apply {m N : ℕ} (hMN : paduaDim m ≤ N) (t : Fin N → Tri2)
    (σ : Equiv.Perm (Fin N)) (k : Fin (paduaDim m)) :
    approxFeketeTriangles hMN t σ k = t (σ (Fin.castLE hMN k)) :=
  rfl

/-- Under `IsColPivotedQR W Q R σ` on `W = collocationMatrix B t`, the extracted family
`approxFeketeTriangles hMN t σ` is histopolation-unisolvent if and only if every leading diagonal
entry `R k (Fin.castLE hMN k)` is strictly positive. -/
theorem isHistopolationUnisolvent_iff_diag_pos_of_isColPivotedQR {m N : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin N → Tri2) (hMN : paduaDim m ≤ N)
    {Q : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ}
    {R : Matrix (Fin (paduaDim m)) (Fin N) ℝ} {σ : Equiv.Perm (Fin N)}
    (hqr : IsColPivotedQR (collocationMatrix (fun j ↦ (B j).1) t) Q R σ) :
    IsHistopolationUnisolvent m (approxFeketeTriangles hMN t σ) ↔
      ∀ k : Fin (paduaDim m), 0 < R k (Fin.castLE hMN k) := by
  let R₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ :=
    Matrix.of fun i j ↦ R i (Fin.castLE hMN j)
  have hR₁_up : R₁.IsUpperTriangular := fun i j hij ↦
    Matrix.isUpperTrapezoidal_iff.mp hqr.2.1 i (Fin.castLE hMN j) hij
  have hVT : (generalizedVandermonde (fun j ↦ (B j).1) (approxFeketeTriangles hMN t σ))ᵀ =
      Q * R₁ := by
    ext i j
    have hij := congrFun (congrFun hqr.2.2.2.1 i) (Fin.castLE hMN j)
    rw [mul_inv_permMatrix_apply] at hij
    have hlhs : (Q * R) i (Fin.castLE hMN j) = (Q * R₁) i j := by
      simp [R₁, Matrix.mul_apply]
    rw [hlhs] at hij
    exact hij.symm
  have hQ_unit : IsUnit Q.det := by
    have hQTQ : Qᵀ * Q = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hqr.1
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact isUnit_iff_exists_inv.mpr
      ⟨Qᵀ.det, by rw [mul_comm, ← Matrix.det_mul, hQTQ, Matrix.det_one]⟩
  rw [isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde B]
  have hdet_eq : (generalizedVandermonde (fun j ↦ (B j).1) (approxFeketeTriangles hMN t σ)).det =
      Q.det * ∏ k : Fin (paduaDim m), R k (Fin.castLE hMN k) := by
    rw [← Matrix.det_transpose, hVT, Matrix.det_mul, Matrix.det_of_isUpperTriangular hR₁_up]
    rfl
  rw [hdet_eq, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨_, hprod⟩ k
    exact lt_of_le_of_ne (hqr.2.2.1 k (Fin.castLE hMN k) rfl)
      (Ne.symm (hprod k (Finset.mem_univ k)))
  · intro hpos
    exact ⟨hQ_unit.ne_zero, fun k _ ↦ (hpos k).ne'⟩

/-- Full column rank of `collocationMatrix B t` forces `paduaDim m ≤ N` and guarantees that every
column-pivoted QR factorization extracts a histopolation-unisolvent approximate Fekete family. -/
theorem isHistopolationUnisolvent_of_isColPivotedQR_of_injective {m N : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin N → Tri2)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    {Q : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ}
    {R : Matrix (Fin (paduaDim m)) (Fin N) ℝ} {σ : Equiv.Perm (Fin N)}
    (hqr : IsColPivotedQR (collocationMatrix (fun j ↦ (B j).1) t) Q R σ) :
    ∃ hMN : paduaDim m ≤ N, IsHistopolationUnisolvent m (approxFeketeTriangles hMN t σ) := by
  let W := collocationMatrix (fun j ↦ (B j).1) t
  have hMN : paduaDim m ≤ N := by
    have hrank : W.rank = Fintype.card (Fin (paduaDim m)) :=
      (Matrix.rank_eq_card_iff_mulVec_injective W).mpr hW
    have hle := W.rank_le_card_height
    simpa [hrank] using hle
  refine ⟨hMN, (isHistopolationUnisolvent_iff_diag_pos_of_isColPivotedQR B t hMN hqr).mpr
    fun k ↦ ?_⟩
  by_contra hnot_pos
  have hk_nn := hqr.2.2.1 k (Fin.castLE hMN k) rfl
  have hk0 : R k (Fin.castLE hMN k) = 0 := le_antisymm (not_lt.mp hnot_pos) hk_nn
  have hcol_k_zero : (∑ i : Fin (paduaDim m), if k.val ≤ i.val then
      R i ⟨k.val, k.isLt.trans_le hMN⟩ ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hki
    · rcases eq_or_lt_of_le hki with heq | hlt
      · have hik : i = k := Fin.ext heq.symm
        subst hik; exact sq_eq_zero_iff.mpr hk0
      · have hzero := Matrix.isUpperTrapezoidal_iff.mp hqr.2.1 i ⟨k.val, k.isLt.trans_le hMN⟩ hlt
        rw [hzero, zero_pow two_ne_zero]
    · rfl
  have hR_tail_zero : ∀ (i : Fin (paduaDim m)) (j : Fin N), k.val ≤ i.val → R i j = 0 := by
    intro i j hki
    by_cases hkj : k.val ≤ j.val
    · have hle := hqr.2.2.2.2 k.val k.isLt (k.isLt.trans_le hMN) j hkj
      rw [hcol_k_zero] at hle
      have hsum_nn : ∀ r ∈ (Finset.univ : Finset (Fin (paduaDim m))),
          0 ≤ (if k.val ≤ r.val then R r j ^ 2 else (0 : ℝ)) := fun r _ ↦ by
        split_ifs <;> positivity
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp
        (le_antisymm hle (Finset.sum_nonneg hsum_nn))
      have hi0 := hall0 i (Finset.mem_univ i)
      simp only [hki, ↓reduceIte, sq_eq_zero_iff] at hi0
      exact hi0
    · exact Matrix.isUpperTrapezoidal_iff.mp hqr.2.1 i j (lt_of_not_ge hkj |>.trans_le hki)
  let u : Fin (paduaDim m) → ℝ := fun i ↦ if k.val ≤ i.val then 1 else 0
  have hu_ne : u ≠ 0 := fun h ↦ by
    have hk1 : u k = 1 := by simp [u]
    rw [h, Pi.zero_apply] at hk1
    exact zero_ne_one hk1
  have hRTu : Rᵀ *ᵥ u = 0 := funext fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hki : k.val ≤ i.val
    · rw [hR_tail_zero i j hki, zero_mul]
    · have hki' : ¬ k ≤ i := hki
      simp [u, hki']
  let v : Fin (paduaDim m) → ℝ := Q *ᵥ u
  have hQTQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hqr.1
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hv_ne : v ≠ 0 := fun hv ↦ hu_ne (by
    have h1 : Qᵀ *ᵥ v = 0 := by rw [hv, Matrix.mulVec_zero]
    simpa [v, Matrix.mulVec_mulVec, hQTQ] using h1)
  have hQR_T : (Wᵀ * (σ⁻¹).permMatrix ℝ)ᵀ *ᵥ v = 0 := by
    rw [← hqr.2.2.2.1, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      show Qᵀ *ᵥ v = u from by simp [v, Matrix.mulVec_mulVec, hQTQ], hRTu]
  have hWv : W *ᵥ v = 0 := funext fun i ↦ by
    have hi := congrFun hQR_T (σ⁻¹ i)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
      Pi.zero_apply] at hi
    have hperm : ∀ w : Fin N → ℝ, (((σ⁻¹).permMatrix ℝ)ᵀ *ᵥ w) (σ⁻¹ i) = w i := fun w ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single i]
      · simp [PEquiv.toMatrix_apply]
      · intro r _ hri
        simp [PEquiv.toMatrix_apply, hri]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hperm (W *ᵥ v)] at hi
    exact hi
  exact hv_ne (hW (by simpa using hWv))

/-! ### 2. Partial-Pivoted LU and Discrete Leja Triangles -/

/-- A partial-pivoted LU factorization of `W : Matrix (Fin N) (Fin M) ℝ` consists of a unit
lower-triangular `L : Matrix (Fin N) (Fin N) ℝ` with bounded multipliers `|L i j| ≤ 1`, an
upper-trapezoidal matrix `R : Matrix (Fin N) (Fin M) ℝ`, and a row permutation
`σ : Equiv.Perm (Fin N)` such that `L * R = σ.permMatrix ℝ * W` (whose `i`-th row is row `σ i` of
`W`). -/
@[expose] def IsPartialPivotedLU {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ)
    (σ : Equiv.Perm (Fin N)) : Prop :=
  L.IsUnitLowerTriangular ∧
    (∀ i j : Fin N, |L i j| ≤ 1) ∧
    R.IsUpperTrapezoidal ∧
    L * R = σ.permMatrix ℝ * W

theorem isPartialPivotedLU_def {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    IsPartialPivotedLU W L R σ ↔
      L.IsUnitLowerTriangular ∧
        (∀ i j : Fin N, |L i j| ≤ 1) ∧
        R.IsUpperTrapezoidal ∧
        L * R = σ.permMatrix ℝ * W :=
  Iff.rfl

private lemma permMatrix_mul_apply_real {m n : Type*} [Fintype m] [DecidableEq m]
    (σ : Equiv.Perm m) (A : Matrix m n ℝ) (i : m) (j : n) :
    (σ.permMatrix ℝ * A) i j = A (σ i) j := by
  change (σ.permMatrix ℝ *ᵥ fun k ↦ A k j) i = A (σ i) j
  rw [Matrix.permMatrix_mulVec]
  rfl

private def borderLFL {n : ℕ} (c : Fin n → ℝ) (L' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (c i') (fun j' ↦ L' i' j') j) i

private def borderRFL {n m : ℕ} (r : Fin (m + 1) → ℝ) (R' : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (r j) (fun i' ↦ Fin.cases 0 (fun j' ↦ R' i' j') j) i

private lemma isUnitLowerTriangular_borderLFL {n : ℕ} (c : Fin n → ℝ)
    {L' : Matrix (Fin n) (Fin n) ℝ} (hL' : L'.IsUnitLowerTriangular) :
    (borderLFL c L').IsUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' => simp [borderLFL]
    | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j' => simpa [borderLFL] using hL'.1 (Fin.succ_lt_succ_iff.mp hij)
  · cases i using Fin.cases with
    | zero => simp [borderLFL]
    | succ i' => simpa [borderLFL] using hL'.2 i'

private lemma isUpperTrapezoidal_borderRFL {n m : ℕ} (r : Fin (m + 1) → ℝ)
    {R' : Matrix (Fin n) (Fin m) ℝ} (hR' : R'.IsUpperTrapezoidal) :
    (borderRFL r R').IsUpperTrapezoidal :=
  Matrix.isUpperTrapezoidal_iff.mpr fun i j hji ↦ by
    cases i using Fin.cases with
    | zero => exact absurd hji (Nat.not_lt_zero _)
    | succ i' =>
        cases j using Fin.cases with
        | zero => simp [borderRFL]
        | succ j' =>
            simpa [borderRFL] using
              Matrix.isUpperTrapezoidal_iff.mp hR' i' j' (Nat.lt_of_succ_lt_succ hji)

/-- Unconditional existence of a partial-pivoted LU factorization for any rectangular real matrix
`W : Matrix (Fin N) (Fin M) ℝ`. -/
theorem exists_isPartialPivotedLU {N M : ℕ} :
    ∀ W : Matrix (Fin N) (Fin M) ℝ,
      ∃ (L : Matrix (Fin N) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ) (σ : Equiv.Perm (Fin N)),
        IsPartialPivotedLU W L R σ := by
  induction M generalizing N with
  | zero =>
      intro W
      refine ⟨1, W, 1, Matrix.isUnitLowerTriangular_one, fun i j ↦ ?_,
        Matrix.isUpperTrapezoidal_iff.mpr fun _ j ↦ Fin.elim0 j, by simp⟩
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ M ih =>
      cases N with
      | zero =>
          intro W
          exact ⟨1, W, 1, Matrix.isUnitLowerTriangular_one, fun i ↦ Fin.elim0 i,
            Matrix.isUpperTrapezoidal_iff.mpr fun i ↦ Fin.elim0 i,
            by ext i; exact Fin.elim0 i⟩
      | succ N =>
          intro W
          by_cases hcol0 : ∀ r : Fin (N + 1), W r 0 = 0
          · obtain ⟨L', R', σ', hL', hL'_bd, hR', hLR'⟩ :=
              ih (Matrix.of fun i' j' ↦ W i'.succ j'.succ)
            let L := borderLFL (fun _ ↦ 0) L'
            let R := borderRFL (W 0) R'
            let σ := liftPermZeroFL σ'
            refine ⟨L, R, σ, isUnitLowerTriangular_borderLFL _ hL', fun i j ↦ ?_,
              isUpperTrapezoidal_borderRFL _ hR', ?_⟩
            · cases i using Fin.cases <;> cases j using Fin.cases <;>
                simp [L, borderLFL, hL'_bd]
            · ext i j
              rw [permMatrix_mul_apply_real, Matrix.mul_apply, Fin.sum_univ_succ]
              cases i using Fin.cases with
              | zero => simp [L, R, σ, borderLFL, borderRFL]
              | succ i' =>
                  cases j using Fin.cases with
                  | zero => simp [L, R, σ, borderLFL, borderRFL, hcol0]
                  | succ j' =>
                      have hij := congrFun (congrFun hLR' i') j'
                      rw [permMatrix_mul_apply_real, Matrix.mul_apply] at hij
                      simpa [L, R, σ, borderLFL, borderRFL] using hij
          · push Not at hcol0
            obtain ⟨r_nz, hr_nz⟩ := hcol0
            obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1)))
              (fun r ↦ |W r 0|) Finset.univ_nonempty
            have hr₀_pos : 0 < |W r₀ 0| :=
              lt_of_lt_of_le (abs_pos.mpr hr_nz) (hr₀_max r_nz (Finset.mem_univ _))
            have hr₀_ne : W r₀ 0 ≠ 0 := abs_pos.mp hr₀_pos
            let τ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 r₀
            let W₁ : Matrix (Fin (N + 1)) (Fin (M + 1)) ℝ := τ.permMatrix ℝ * W
            have hW₁_00 : W₁ 0 0 = W r₀ 0 := by simp [W₁, τ, permMatrix_mul_apply_real]
            have hW₁_max : ∀ i' : Fin N, |W₁ i'.succ 0| ≤ |W₁ 0 0| := fun i' ↦ by
              rw [hW₁_00]
              dsimp only [W₁]
              rw [permMatrix_mul_apply_real]
              exact hr₀_max (τ i'.succ) (Finset.mem_univ _)
            let ℓ : Fin N → ℝ := fun i' ↦ W₁ i'.succ 0 / W₁ 0 0
            have hℓ_bd : ∀ i' : Fin N, |ℓ i'| ≤ 1 := fun i' ↦ by
              dsimp only [ℓ]
              rw [abs_div, hW₁_00, div_le_one hr₀_pos]
              rw [← hW₁_00]
              exact hW₁_max i'
            let S : Matrix (Fin N) (Fin M) ℝ :=
              Matrix.of fun i' j' ↦ W₁ i'.succ j'.succ - ℓ i' * W₁ 0 j'.succ
            obtain ⟨L', R', σ', hL', hL'_bd, hR', hLR'⟩ := ih S
            let L := borderLFL (fun i' ↦ ℓ (σ' i')) L'
            let R := borderRFL (W₁ 0) R'
            let σ := τ * liftPermZeroFL σ'
            refine ⟨L, R, σ, isUnitLowerTriangular_borderLFL _ hL', fun i j ↦ ?_,
              isUpperTrapezoidal_borderRFL _ hR', ?_⟩
            · cases i using Fin.cases with
              | zero =>
                  cases j using Fin.cases <;> simp [L, borderLFL]
              | succ i' =>
                  cases j using Fin.cases with
                  | zero => simpa [L, borderLFL] using hℓ_bd (σ' i')
                  | succ j' => simpa [L, borderLFL] using hL'_bd i' j'
            · have hLR_W₁ : L * R = (liftPermZeroFL σ').permMatrix ℝ * W₁ := by
                ext i j
                rw [permMatrix_mul_apply_real, Matrix.mul_apply, Fin.sum_univ_succ]
                cases i using Fin.cases with
                | zero => simp [L, R, borderLFL, borderRFL]
                | succ i' =>
                    cases j using Fin.cases with
                    | zero =>
                        simp only [L, R, borderLFL, borderRFL, Matrix.of_apply, Fin.cases_succ,
                          Fin.cases_zero, mul_zero, Finset.sum_const_zero, add_zero,
                          liftPermZeroFL_succ, ℓ]
                        exact div_mul_cancel₀ _ (by rw [hW₁_00]; exact hr₀_ne)
                    | succ j' =>
                        have hij := congrFun (congrFun hLR' i') j'
                        rw [permMatrix_mul_apply_real, Matrix.mul_apply] at hij
                        simp only [L, R, borderLFL, borderRFL, Matrix.of_apply, Fin.cases_succ,
                          Fin.cases_zero, liftPermZeroFL_succ]
                        rw [hij]
                        simp [S]
              rw [hLR_W₁]
              ext i j
              dsimp only [W₁, σ]
              rw [permMatrix_mul_apply_real, permMatrix_mul_apply_real,
                permMatrix_mul_apply_real]
              rfl

/-- Index embedding `k ↦ σ (Fin.castLE hMN k)` selecting the first `M` discrete Leja pivot rows
from `σ`. -/
@[expose] def discreteLejaIdx {M N : ℕ} (hMN : M ≤ N) (σ : Equiv.Perm (Fin N)) :
    Fin M ↪ Fin N :=
  ⟨fun k ↦ σ (Fin.castLE hMN k), σ.injective.comp (Fin.castLE_injective hMN)⟩

@[simp, grind =]
theorem discreteLejaIdx_apply {M N : ℕ} (hMN : M ≤ N) (σ : Equiv.Perm (Fin N)) (k : Fin M) :
    discreteLejaIdx hMN σ k = σ (Fin.castLE hMN k) :=
  rfl

/-- Discrete Leja triangle family `𝒯_M^Leja` extracted from `t` via partial-pivoted LU. -/
@[expose] def discreteLejaTriangles {m N : ℕ} (hMN : paduaDim m ≤ N) (t : Fin N → Tri2)
    (σ : Equiv.Perm (Fin N)) : Fin (paduaDim m) → Tri2 :=
  t ∘ discreteLejaIdx hMN σ

@[simp, grind =]
theorem discreteLejaTriangles_apply {m N : ℕ} (hMN : paduaDim m ≤ N) (t : Fin N → Tri2)
    (σ : Equiv.Perm (Fin N)) (k : Fin (paduaDim m)) :
    discreteLejaTriangles hMN t σ k = t (σ (Fin.castLE hMN k)) :=
  rfl

/-- Progressive leading-minor determinant maximality of partial-pivoted LU: at step `k` (`k < M`,
`M ≤ N`), the `(k + 1) × (k + 1)` leading submatrix formed by the selected rows `σ 0, ..., σ k`
has determinant `∏_{i ≤ k} R i i`, and replacing the last row `σ k` by any candidate remaining row
`σ r` (`k ≤ r`) yields a determinant bounded in magnitude by `|∏_{i ≤ k} R i i|` (because
`|L r k| ≤ 1`). -/
theorem abs_det_replacedRow_le_of_isPartialPivotedLU {N M : ℕ}
    {W : Matrix (Fin N) (Fin M) ℝ} {L : Matrix (Fin N) (Fin N) ℝ}
    {R : Matrix (Fin N) (Fin M) ℝ} {σ : Equiv.Perm (Fin N)}
    (hlu : IsPartialPivotedLU W L R σ) (hMN : M ≤ N)
    (k : ℕ) (hkM : k < M) (r : Fin N) (_hkr : k ≤ r.val) :
    let hkN : k < N := hkM.trans_le hMN
    let rowMap : Fin (k + 1) → Fin N := fun i ↦
      if i.val = k then r else ⟨i.val, i.isLt.trans_le hkN⟩
    let colMap : Fin (k + 1) → Fin M := fun j ↦ ⟨j.val, j.isLt.trans_le hkM⟩
    let leadRow : Fin (k + 1) → Fin N := fun i ↦ ⟨i.val, i.isLt.trans_le hkN⟩
    ((σ.permMatrix ℝ * W).submatrix leadRow colMap).det =
        (∏ i : Fin (k + 1), R (leadRow i) (colMap i)) ∧
      |((σ.permMatrix ℝ * W).submatrix rowMap colMap).det| ≤
        |∏ i : Fin (k + 1), R (leadRow i) (colMap i)| := by
  intro hkN rowMap colMap leadRow
  let L_sub : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := L.submatrix rowMap leadRow
  let L_lead : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := L.submatrix leadRow leadRow
  let R_lead : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := R.submatrix leadRow colMap
  have hprod_eq : ∀ ρ : Fin (k + 1) → Fin N,
      (σ.permMatrix ℝ * W).submatrix ρ colMap = (L.submatrix ρ leadRow) * R_lead := fun ρ ↦ by
    ext i j
    rw [Matrix.submatrix_apply, ← hlu.2.2.2, Matrix.mul_apply, Matrix.mul_apply]
    have hsplit : ∑ s : Fin N, L (ρ i) s * R s (colMap j) =
        ∑ s : Fin (k + 1), L (ρ i) (leadRow s) * R (leadRow s) (colMap j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image leadRow)) (fun s _ hs ↦ ?_),
        Finset.sum_image (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))]
      have hs_gt : k < s.val := by
        by_contra hle; push Not at hle
        exact hs (Finset.mem_image.mpr ⟨⟨s.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, rfl⟩)
      have hR0 : R s (colMap j) = 0 :=
        Matrix.isUpperTrapezoidal_iff.mp hlu.2.2.1 s (colMap j)
          ((Nat.le_of_lt_succ j.isLt).trans_lt hs_gt)
      rw [hR0, mul_zero]
    exact hsplit
  have hL_lead_unit : L_lead.IsUnitLowerTriangular :=
    ⟨fun i j hij ↦ hlu.1.1 (show leadRow i < leadRow j from hij), fun i ↦ hlu.1.2 (leadRow i)⟩
  have hR_lead_up : R_lead.IsUpperTriangular := fun i j hij ↦
    Matrix.isUpperTrapezoidal_iff.mp hlu.2.2.1 (leadRow i) (colMap j) hij
  have hL_sub_low : L_sub.IsLowerTriangular := fun i j hij ↦ by
    dsimp only [L_sub, Matrix.submatrix_apply, rowMap, leadRow]
    split_ifs with hik
    · have hij' : i.val < j.val := hij
      have hj : j.val < k + 1 := j.isLt
      omega
    · exact hlu.1.1 (show (⟨i.val, _⟩ : Fin N) < ⟨j.val, _⟩ from hij)
  have hdet_lead : ((σ.permMatrix ℝ * W).submatrix leadRow colMap).det =
      ∏ i : Fin (k + 1), R (leadRow i) (colMap i) := by
    rw [hprod_eq leadRow, Matrix.det_mul, Matrix.det_of_isUnitLowerTriangular hL_lead_unit,
      one_mul, Matrix.det_of_isUpperTriangular hR_lead_up]
    rfl
  refine ⟨hdet_lead, ?_⟩
  rw [hprod_eq rowMap, Matrix.det_mul, Matrix.det_of_isLowerTriangular L_sub hL_sub_low,
    Matrix.det_of_isUpperTriangular hR_lead_up, abs_mul]
  have hL_prod : |∏ i : Fin (k + 1), L_sub i i| ≤ 1 := by
    rw [Fin.prod_univ_castSucc]
    have hinit : ∏ i : Fin k, L_sub i.castSucc i.castSucc = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        dsimp only [L_sub, Matrix.submatrix_apply, rowMap, leadRow, Fin.val_castSucc]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h i.isLt.ne]
        exact hlu.1.2 _
    rw [hinit, one_mul]
    dsimp only [L_sub, Matrix.submatrix_apply, rowMap, leadRow, Fin.val_last]
    simp only [↓reduceIte]
    exact hlu.2.1 r ⟨k, hkN⟩
  exact (mul_le_mul_of_nonneg_right hL_prod (abs_nonneg _)).trans_eq (one_mul _)

/-- Under `IsPartialPivotedLU W L R σ` on `W = collocationMatrix B t`, the discrete Leja family
`discreteLejaTriangles hMN t σ` is histopolation-unisolvent if and only if every leading pivot
`R (Fin.castLE hMN k) k` is nonzero. -/
theorem isHistopolationUnisolvent_iff_diag_ne_zero_of_isPartialPivotedLU {m N : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin N → Tri2) (hMN : paduaDim m ≤ N)
    {L : Matrix (Fin N) (Fin N) ℝ} {R : Matrix (Fin N) (Fin (paduaDim m)) ℝ}
    {σ : Equiv.Perm (Fin N)}
    (hlu : IsPartialPivotedLU (collocationMatrix (fun j ↦ (B j).1) t) L R σ) :
    IsHistopolationUnisolvent m (discreteLejaTriangles hMN t σ) ↔
      ∀ k : Fin (paduaDim m), R (Fin.castLE hMN k) k ≠ 0 := by
  let lead : Fin (paduaDim m) → Fin N := Fin.castLE hMN
  let L₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ := L.submatrix lead lead
  let R₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ := R.submatrix lead id
  have hL₁_unit : L₁.IsUnitLowerTriangular :=
    ⟨fun i j hij ↦ hlu.1.1 (show lead i < lead j from hij), fun i ↦ hlu.1.2 (lead i)⟩
  have hR₁_up : R₁.IsUpperTriangular := fun i j hij ↦
    Matrix.isUpperTrapezoidal_iff.mp hlu.2.2.1 (lead i) j hij
  have hV_eq : generalizedVandermonde (fun j ↦ (B j).1) (discreteLejaTriangles hMN t σ) =
      L₁ * R₁ := by
    ext i j
    have hij := congrFun (congrFun hlu.2.2.2 (lead i)) j
    rw [permMatrix_mul_apply_real, Matrix.mul_apply] at hij
    have hsum : ∑ s : Fin N, L (lead i) s * R s j =
        ∑ s : Fin (paduaDim m), L (lead i) (lead s) * R (lead s) j := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lead)) (fun s _ hs ↦ ?_),
        Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hMN h)]
      have hs_ge : paduaDim m ≤ s.val := by
        by_contra hlt; push Not at hlt
        exact hs (Finset.mem_image.mpr ⟨⟨s.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      have hL0 : L (lead i) s = 0 := hlu.1.1 (show (lead i).val < s.val from i.isLt.trans_le hs_ge)
      rw [hL0, zero_mul]
    rw [hsum] at hij
    exact hij.symm
  rw [isHistopolationUnisolvent_iff_det_ne_zero_generalizedVandermonde B, hV_eq,
    Matrix.det_mul, Matrix.det_of_isUnitLowerTriangular hL₁_unit, one_mul,
    Matrix.det_of_isUpperTriangular hR₁_up, Finset.prod_ne_zero_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Full column rank of `collocationMatrix B t` forces `paduaDim m ≤ N` and guarantees that every
partial-pivoted LU factorization extracts a histopolation-unisolvent discrete Leja family. -/
theorem isHistopolationUnisolvent_of_isPartialPivotedLU_of_injective {m N : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    (t : Fin N → Tri2)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    {L : Matrix (Fin N) (Fin N) ℝ} {R : Matrix (Fin N) (Fin (paduaDim m)) ℝ}
    {σ : Equiv.Perm (Fin N)}
    (hlu : IsPartialPivotedLU (collocationMatrix (fun j ↦ (B j).1) t) L R σ) :
    ∃ hMN : paduaDim m ≤ N, IsHistopolationUnisolvent m (discreteLejaTriangles hMN t σ) := by
  let W := collocationMatrix (fun j ↦ (B j).1) t
  have hMN : paduaDim m ≤ N := by
    have hrank : W.rank = Fintype.card (Fin (paduaDim m)) :=
      (Matrix.rank_eq_card_iff_mulVec_injective W).mpr hW
    simpa [hrank] using W.rank_le_card_height
  refine ⟨hMN, (isHistopolationUnisolvent_iff_diag_ne_zero_of_isPartialPivotedLU B t hMN hlu).mpr
    ?_⟩
  let lead : Fin (paduaDim m) → Fin N := Fin.castLE hMN
  let R₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ := R.submatrix lead id
  have hR₁_up : R₁.IsUpperTriangular := fun i j hij ↦
    Matrix.isUpperTrapezoidal_iff.mp hlu.2.2.1 (lead i) j hij
  have hR_inj : Function.Injective R.mulVec := by
    intro u v huv
    have hLR : (L * R) *ᵥ u = (L * R) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
    rw [hlu.2.2.2] at hLR
    have hPW : W *ᵥ u = W *ᵥ v := funext fun i ↦ by
      have hi := congrFun hLR (σ.symm i)
      dsimp only [W]
      rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec, Function.comp_apply,
        Function.comp_apply, σ.apply_symm_apply] at hi
    exact hW hPW
  have hR₁_inj : Function.Injective R₁.mulVecLin := by
    change Function.Injective R₁.mulVec
    intro u v huv
    refine hR_inj (funext fun r ↦ ?_)
    by_cases hr : r.val < paduaDim m
    · have hi := congrFun huv ⟨r.val, hr⟩
      simpa [R₁, lead, Matrix.mulVec, dotProduct] using hi
    · have hzero : ∀ w : Fin (paduaDim m) → ℝ, (R *ᵥ w) r = 0 := fun w ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.isUpperTrapezoidal_iff.mp hlu.2.2.1 r j (j.isLt.trans_le (not_lt.mp hr)),
          zero_mul]
      rw [hzero u, hzero v]
  have hbij : Function.Bijective R₁.mulVecLin :=
    ⟨hR₁_inj, LinearMap.injective_iff_surjective.mp hR₁_inj⟩
  let e := LinearEquiv.ofBijective R₁.mulVecLin hbij
  let Rinv := LinearMap.toMatrix' e.symm.toLinearMap
  have hRinv : Rinv.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul : Rinv * R₁ = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    change (Rinv * R₁) *ᵥ v = (1 : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    change Rinv.mulVecLin (R₁.mulVecLin v) = v
    rw [hRinv]; exact e.symm_apply_apply v
  have hdet_ne : R₁.det ≠ 0 :=
    (isUnit_iff_exists_inv.mpr ⟨Rinv.det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩
      ).ne_zero
  rw [Matrix.det_of_isUpperTriangular hR₁_up, Finset.prod_ne_zero_iff] at hdet_ne
  exact fun k ↦ hdet_ne k (Finset.mem_univ k)

/-! ### 3. Finite-Mesh Violation of `\eqref{eq:LebFek}` (`paper.tex:817, 873`) -/

private noncomputable def fkTwoWitnessPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (-13 / 6 : ℝ) + MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C 2 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2

private lemma fkTwoWitnessPoly_mem :
    fkTwoWitnessPoly ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  have h1 : (MvPolynomial.C (-13 / 6 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_C _).le.trans (by omega)
  have h2 : (MvPolynomial.C (4 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X_pow])
  have h3 : (MvPolynomial.C (2 : ℝ) *
      (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp))
  have h4 : (MvPolynomial.C (4 : ℝ) * MvPolynomial.X (1 : Fin 2) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X_pow])
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)

private lemma evalVec2_fkTwoWitnessPoly (x : Vec2) :
    evalVec2 fkTwoWitnessPoly x =
      -13 / 6 + 4 * x 0 ^ 2 + 2 * (x 0 * x 1) + 4 * x 1 ^ 2 := by
  dsimp only [fkTwoWitnessPoly]
  simp only [sq, evalVec2_add, evalVec2_mul, evalVec2_C, evalVec2_X]

private lemma evalVec2_fkTwoWitnessPoly_corner :
    evalVec2 fkTwoWitnessPoly (vec2 1 1) = 47 / 6 := by
  rw [evalVec2_fkTwoWitnessPoly]; norm_num

private lemma fkTwo_points_coord
    {e : Fin (2 * 2 ^ 2) ≃ Fin 2 × Fin 2 × Bool}
    (he : ∀ k : Fin (2 * 2 ^ 2),
      let a := (e k).1
      let b := (e k).2.1
      let isUp := (e k).2.2
      let g (i j : ℕ) : Vec2 :=
        WithLp.toLp 2 ![2 * (i : ℝ) / (2 : ℕ) - 1, 2 * (j : ℝ) / (2 : ℕ) - 1]
      ((friedrichsKellerTriangulation 2 (by omega)).cells k).points =
        if isUp then ![g a.1 b.1, g (a.1 + 1) (b.1 + 1), g a.1 (b.1 + 1)]
        else ![g a.1 b.1, g (a.1 + 1) b.1, g (a.1 + 1) (b.1 + 1)])
    (k : Fin (2 * 2 ^ 2)) (v : Fin 3) (c : Fin 2) :
    ((friedrichsKellerTriangulation 2 (by omega)).cells k).points v c =
      (if (e k).2.2 then
        ![WithLp.toLp 2 ![2 * ((e k).1.1 : ℝ) / (2 : ℕ) - 1,
            2 * ((e k).2.1.1 : ℝ) / (2 : ℕ) - 1],
          WithLp.toLp 2 ![2 * (((e k).1.1 + 1 : ℕ) : ℝ) / (2 : ℕ) - 1,
            2 * (((e k).2.1.1 + 1 : ℕ) : ℝ) / (2 : ℕ) - 1],
          WithLp.toLp 2 ![2 * ((e k).1.1 : ℝ) / (2 : ℕ) - 1,
            2 * (((e k).2.1.1 + 1 : ℕ) : ℝ) / (2 : ℕ) - 1]]
      else
        ![WithLp.toLp 2 ![2 * ((e k).1.1 : ℝ) / (2 : ℕ) - 1,
            2 * ((e k).2.1.1 : ℝ) / (2 : ℕ) - 1],
          WithLp.toLp 2 ![2 * (((e k).1.1 + 1 : ℕ) : ℝ) / (2 : ℕ) - 1,
            2 * ((e k).2.1.1 : ℝ) / (2 : ℕ) - 1],
          WithLp.toLp 2 ![2 * (((e k).1.1 + 1 : ℕ) : ℝ) / (2 : ℕ) - 1,
            2 * (((e k).2.1.1 + 1 : ℕ) : ℝ) / (2 : ℕ) - 1]]) v c :=
  congrArg (fun p : Fin 3 → Vec2 ↦ p v c) (he k)

private lemma abs_triangleAvg_fkTwoWitnessPoly_le_one (k : Fin (2 * 2 ^ 2)) :
    |triangleAvg ((friedrichsKellerTriangulation 2 (by omega)).cells k)
        (evalVec2 fkTwoWitnessPoly)| ≤ 1 := by
  obtain ⟨e, he⟩ := friedrichsKellerTriangulation_exists_equiv 2 (by omega)
  rw [triangleAvg_evalVec2_eq_edgeMidpoint _ fkTwoWitnessPoly_mem,
    evalVec2_fkTwoWitnessPoly, evalVec2_fkTwoWitnessPoly, evalVec2_fkTwoWitnessPoly]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, fkTwo_points_coord he]
  rcases e k with ⟨a, b, isUp⟩
  fin_cases a <;> fin_cases b <;> cases isUp <;> norm_num

/-- On the regular Friedrichs–Keller triangulation `𝒯_8^reg` of `Ω = [-1, 1]²` (`n = 2`,
`N = 8` triangles), **every** histopolation-unisolvent selection of `paduaDim 2 = 6` triangles has
Lebesgue constant at least `47 / 6 > 6 = paduaDim 2`. -/
theorem friedrichsKeller_two_unisolvent_lebesgue_gt_paduaDim
    (κ : Fin (paduaDim 2) → Fin (2 * 2 ^ 2))
    (huni : IsHistopolationUnisolvent 2 ((friedrichsKellerTriangulation 2 (by omega)).cells ∘ κ)) :
    (paduaDim 2 : ℝ) < 47 / 6 ∧
      (47 / 6 : ℝ) ≤ histopolationLebesgueConst paduaSquare 2
        ((friedrichsKellerTriangulation 2 (by omega)).cells ∘ κ) huni := by
  have hdim : (paduaDim 2 : ℝ) < 47 / 6 := by
    have h6 : paduaDim 2 = 6 := by decide
    rw [h6]; norm_num
  refine ⟨hdim, ?_⟩
  let 𝒯 := friedrichsKellerTriangulation 2 (by omega)
  let tSub : Fin (paduaDim 2) → Tri2 := 𝒯.cells ∘ κ
  have ht_sub : ∀ i : Fin (paduaDim 2), (tSub i).closedInterior ⊆ paduaSquare :=
    fun i ↦ 𝒯.closedInterior_subset (κ i)
  let p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 := ⟨fkTwoWitnessPoly, fkTwoWitnessPoly_mem⟩
  have hrepro : histopolationPolyOp huni ht_sub (polyToContinuousMap paduaSquare p) = p :=
    histopolationPolyOp_polyToContinuousMap huni ht_sub p
  have havg_eq : ∀ i : Fin (paduaDim 2),
      triangleAvgLinearMap (tSub i) (ht_sub i) (polyToContinuousMap paduaSquare p) =
        triangleAvg (tSub i) (evalVec2 fkTwoWitnessPoly) :=
    fun i ↦ triangleAvgLinearMap_eq_of_eqOn (tSub i) (ht_sub i) _ fun _ _ ↦ rfl
  have heval : (47 / 6 : ℝ) = ∑ i : Fin (paduaDim 2),
      triangleAvg (tSub i) (evalVec2 fkTwoWitnessPoly) *
        evalVec2 (histopolationLagrangeBasis huni i).1 (vec2 1 1) := by
    rw [← evalVec2_fkTwoWitnessPoly_corner]
    change evalVec2 p.1 (vec2 1 1) = _
    conv_lhs => rw [← hrepro, histopolationPolyOp_def, Submodule.coe_sum, evalVec2_eq_leval,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval, havg_eq i]
  have hcorner : vec2 1 1 ∈ paduaSquare := by simp [mem_paduaSquare_iff]
  calc
    (47 / 6 : ℝ)
        = ∑ i : Fin (paduaDim 2), triangleAvg (tSub i) (evalVec2 fkTwoWitnessPoly) *
            evalVec2 (histopolationLagrangeBasis huni i).1 (vec2 1 1) := heval
    _ ≤ ∑ i : Fin (paduaDim 2), |triangleAvg (tSub i) (evalVec2 fkTwoWitnessPoly)| *
            |evalVec2 (histopolationLagrangeBasis huni i).1 (vec2 1 1)| := by
          refine (le_abs_self _).trans
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
          rw [abs_mul]
    _ ≤ ∑ i : Fin (paduaDim 2), 1 *
            |evalVec2 (histopolationLagrangeBasis huni i).1 (vec2 1 1)| :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (abs_triangleAvg_fkTwoWitnessPoly_le_one (κ i))
              (abs_nonneg _)
    _ = histopolationLebesgueFunction 2 tSub huni (vec2 1 1) := by
          simp [histopolationLebesgueFunction_def]
    _ ≤ histopolationLebesgueConst paduaSquare 2 tSub huni :=
          histopolationLebesgueFunction_le_const isCompact_paduaSquare huni hcorner

private lemma eq_quad_of_mem_restrictTotalDegree_two {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) :
    ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ,
      p = MvPolynomial.C c₀₀ + MvPolynomial.C c₁₀ * MvPolynomial.X 0 +
        MvPolynomial.C c₀₁ * MvPolynomial.X 1 + MvPolynomial.C c₂₀ * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C c₁₁ * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C c₀₂ * MvPolynomial.X 1 ^ 2 := by
  have hp_deg := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 p).mp hp
  have hex : ∀ m ∈ p.support, ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ,
      MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.C c₀₀ + MvPolynomial.C c₁₀ * MvPolynomial.X 0 +
          MvPolynomial.C c₀₁ * MvPolynomial.X 1 + MvPolynomial.C c₂₀ * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C c₁₁ * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C c₀₂ * MvPolynomial.X 1 ^ 2 := by
    intro m hm
    have hm_deg : m 0 + m 1 ≤ 2 := by
      have hd := (MvPolynomial.le_totalDegree hm).trans hp_deg
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
    have hmon : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.C (p.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
    rcases h0 : m 0 with _ | _ | _ | _ <;> rcases h1 : m 1 with _ | _ | _ | _ <;> try omega
    · exact ⟨p.coeff m, 0, 0, 0, 0, 0, by rw [hmon, h0, h1]; simp⟩
    · exact ⟨0, 0, p.coeff m, 0, 0, 0, by rw [hmon, h0, h1]; simp⟩
    · exact ⟨0, 0, 0, 0, 0, p.coeff m, by rw [hmon, h0, h1]; simp⟩
    · exact ⟨0, p.coeff m, 0, 0, 0, 0, by rw [hmon, h0, h1]; simp⟩
    · exact ⟨0, 0, 0, 0, p.coeff m, 0, by rw [hmon, h0, h1]; simp⟩
    · exact ⟨0, 0, 0, p.coeff m, 0, 0, by rw [hmon, h0, h1]; simp⟩
  have hind : ∀ s : Finset (Fin 2 →₀ ℕ),
      (∀ m ∈ s, ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ,
        MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C c₀₀ + MvPolynomial.C c₁₀ * MvPolynomial.X 0 +
            MvPolynomial.C c₀₁ * MvPolynomial.X 1 + MvPolynomial.C c₂₀ * MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C c₁₁ * (MvPolynomial.X 0 * MvPolynomial.X 1) +
            MvPolynomial.C c₀₂ * MvPolynomial.X 1 ^ 2) →
      ∃ c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ : ℝ,
        ∑ m ∈ s, MvPolynomial.monomial m (p.coeff m) =
          MvPolynomial.C c₀₀ + MvPolynomial.C c₁₀ * MvPolynomial.X 0 +
            MvPolynomial.C c₀₁ * MvPolynomial.X 1 + MvPolynomial.C c₂₀ * MvPolynomial.X 0 ^ 2 +
            MvPolynomial.C c₁₁ * (MvPolynomial.X 0 * MvPolynomial.X 1) +
            MvPolynomial.C c₀₂ * MvPolynomial.X 1 ^ 2 := by
    intro s hs; induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, 0, 0, 0, by simp⟩
    | insert a s ha ih =>
        obtain ⟨a00, a10, a01, a20, a11, a02, ha_eq⟩ := hs a (Finset.mem_insert_self _ _)
        obtain ⟨b00, b10, b01, b20, b11, b02, hb_eq⟩ :=
          ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
        refine ⟨a00 + b00, a10 + b10, a01 + b01, a20 + b20, a11 + b11, a02 + b02, ?_⟩
        rw [Finset.sum_insert ha, ha_eq, hb_eq]
        simp only [map_add]; ring
  obtain ⟨c₀₀, c₁₀, c₀₁, c₂₀, c₁₁, c₀₂, heq⟩ := hind p.support hex
  exact ⟨c₀₀, c₁₀, c₀₁, c₂₀, c₁₁, c₀₂, by conv_lhs => rw [p.as_sum]; exact heq⟩

private lemma fkTwo_points_coord_symm
    {e : Fin (2 * 2 ^ 2) ≃ Fin 2 × Fin 2 × Bool}
    (he : ∀ k : Fin (2 * 2 ^ 2),
      let a := (e k).1
      let b := (e k).2.1
      let isUp := (e k).2.2
      let g (i j : ℕ) : Vec2 :=
        WithLp.toLp 2 ![2 * (i : ℝ) / (2 : ℕ) - 1, 2 * (j : ℝ) / (2 : ℕ) - 1]
      ((friedrichsKellerTriangulation 2 (by omega)).cells k).points =
        if isUp then ![g a.1 b.1, g (a.1 + 1) (b.1 + 1), g a.1 (b.1 + 1)]
        else ![g a.1 b.1, g (a.1 + 1) b.1, g (a.1 + 1) (b.1 + 1)])
    (a b : Fin 2) (isUp : Bool) (v : Fin 3) (c : Fin 2) :
    ((friedrichsKellerTriangulation 2 (by omega)).cells (e.symm (a, b, isUp))).points v c =
      if isUp then
        (![![(a.1 : ℝ) - 1, (b.1 : ℝ) - 1], ![(a.1 : ℝ), (b.1 : ℝ)],
          ![(a.1 : ℝ) - 1, (b.1 : ℝ)]] : Fin 3 → Fin 2 → ℝ) v c
      else
        (![![(a.1 : ℝ) - 1, (b.1 : ℝ) - 1], ![(a.1 : ℝ), (b.1 : ℝ) - 1],
          ![(a.1 : ℝ), (b.1 : ℝ)]] : Fin 3 → Fin 2 → ℝ) v c := by
  rw [fkTwo_points_coord he, e.apply_symm_apply]
  fin_cases a <;> fin_cases b <;> cases isUp <;> fin_cases v <;> fin_cases c <;> norm_num

/-- Full column rank of the degree-2 collocation matrix on `𝒯_8^reg` (`n = 2`, `N = 8` triangles)
for every basis `B` of `ℙ_2(ℝ²)`. -/
theorem friedrichsKeller_two_collocation_injective
    (B : Module.Basis (Fin (paduaDim 2)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2)) :
    Function.Injective
      (collocationMatrix (fun j ↦ (B j).1)
        (friedrichsKellerTriangulation 2 (by omega)).cells).mulVec := by
  obtain ⟨e, he⟩ := friedrichsKellerTriangulation_exists_equiv 2 (by omega)
  let rawIdx : Fin (paduaDim 2) → Fin 2 × Fin 2 × Bool := fun r ↦
    match r.val with
    | 0 => (0, 0, false)
    | 1 => (0, 0, true)
    | 2 => (0, 1, false)
    | 3 => (0, 1, true)
    | 4 => (1, 0, false)
    | _ => (1, 1, false)
  let ι : Fin (paduaDim 2) → Fin (2 * 2 ^ 2) := fun r ↦ e.symm (rawIdx r)
  refine collocationMatrix_injective_of_isUnisolvent B
    (friedrichsKellerTriangulation 2 (by omega)).cells ι ?_
  rw [isHistopolationUnisolvent_iff_forall_eq_zero]
  intro p hp havg
  obtain ⟨c₀₀, c₁₀, c₀₁, c₂₀, c₁₁, c₀₂, hp_eq⟩ := eq_quad_of_mem_restrictTotalDegree_two hp
  have hev : ∀ x : Vec2, evalVec2 p x =
      c₀₀ + c₁₀ * x 0 + c₀₁ * x 1 + c₂₀ * (x 0 * x 0) + c₁₁ * (x 0 * x 1) +
        c₀₂ * (x 1 * x 1) := fun x ↦ by
    rw [hp_eq]
    simp only [sq, evalVec2_add, evalVec2_mul, evalVec2_C, evalVec2_X]
  have eq0 := havg ⟨0, by decide⟩; dsimp only [Function.comp_apply, ι, rawIdx] at eq0
  have eq1 := havg ⟨1, by decide⟩; dsimp only [Function.comp_apply, ι, rawIdx] at eq1
  have eq2 := havg ⟨2, by decide⟩; dsimp only [Function.comp_apply, ι, rawIdx] at eq2
  have eq3 := havg ⟨3, by decide⟩; dsimp only [Function.comp_apply, ι, rawIdx] at eq3
  have eq4 := havg ⟨4, by decide⟩; dsimp only [Function.comp_apply, ι, rawIdx] at eq4
  have eq5 := havg ⟨5, by decide⟩; dsimp only [Function.comp_apply, ι, rawIdx] at eq5
  rw [triangleAvg_evalVec2_eq_edgeMidpoint _ hp, hev, hev, hev] at eq0 eq1 eq2 eq3 eq4 eq5
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    fkTwo_points_coord_symm he] at eq0 eq1 eq2 eq3 eq4 eq5
  norm_num at eq0 eq1 eq2 eq3 eq4 eq5
  have hc₀₀ : c₀₀ = 0 := by linarith
  have hc₁₀ : c₁₀ = 0 := by linarith
  have hc₀₁ : c₀₁ = 0 := by linarith
  have hc₂₀ : c₂₀ = 0 := by linarith
  have hc₁₁ : c₁₁ = 0 := by linarith
  have hc₀₂ : c₀₂ = 0 := by linarith
  rw [hp_eq, hc₀₀, hc₁₀, hc₀₁, hc₂₀, hc₁₁, hc₀₂]
  simp

/-- Finite-mesh Lebesgue constant growth beyond `paduaDim 2` on `𝒯_8^reg`: for every basis `B` of
`ℙ_2(ℝ²)`, exact discrete Fekete, column-pivoted QR approximate Fekete, and partial-pivoted LU
discrete Leja families all exist, are histopolation-unisolvent, and strictly exceed `paduaDim 2`. -/
theorem friedrichsKeller_two_discreteFekete_lebesgue_gt_paduaDim
    (B : Module.Basis (Fin (paduaDim 2)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2)) :
    let 𝒯 := friedrichsKellerTriangulation 2 (by omega)
    let W := collocationMatrix (fun j ↦ (B j).1) 𝒯.cells
    let hMN : paduaDim 2 ≤ 2 * 2 ^ 2 := by decide
    (∃ ι : Fin (paduaDim 2) ↪ Fin (2 * 2 ^ 2),
      ∃ hfek : IsFeketeTrianglesOn
          (Set.range fun κ : Fin (paduaDim 2) → Fin (2 * 2 ^ 2) ↦ 𝒯.cells ∘ κ) (𝒯.cells ∘ ι),
        (paduaDim 2 : ℝ) < histopolationLebesgueConst paduaSquare 2 (𝒯.cells ∘ ι) hfek.2.1) ∧
    (∃ (Q : Matrix (Fin (paduaDim 2)) (Fin (paduaDim 2)) ℝ)
        (R : Matrix (Fin (paduaDim 2)) (Fin (2 * 2 ^ 2)) ℝ) (σ : Equiv.Perm (Fin (2 * 2 ^ 2))),
      IsColPivotedQR W Q R σ) ∧
    (∀ (Q : Matrix (Fin (paduaDim 2)) (Fin (paduaDim 2)) ℝ)
        (R : Matrix (Fin (paduaDim 2)) (Fin (2 * 2 ^ 2)) ℝ) (σ : Equiv.Perm (Fin (2 * 2 ^ 2))),
      IsColPivotedQR W Q R σ →
        ∃ huni : IsHistopolationUnisolvent 2 (approxFeketeTriangles hMN 𝒯.cells σ),
          (paduaDim 2 : ℝ) <
            histopolationLebesgueConst paduaSquare 2 (approxFeketeTriangles hMN 𝒯.cells σ) huni) ∧
    (∃ (L : Matrix (Fin (2 * 2 ^ 2)) (Fin (2 * 2 ^ 2)) ℝ)
        (R : Matrix (Fin (2 * 2 ^ 2)) (Fin (paduaDim 2)) ℝ) (σ : Equiv.Perm (Fin (2 * 2 ^ 2))),
      IsPartialPivotedLU W L R σ) ∧
    (∀ (L : Matrix (Fin (2 * 2 ^ 2)) (Fin (2 * 2 ^ 2)) ℝ)
        (R : Matrix (Fin (2 * 2 ^ 2)) (Fin (paduaDim 2)) ℝ) (σ : Equiv.Perm (Fin (2 * 2 ^ 2))),
      IsPartialPivotedLU W L R σ →
        ∃ huni : IsHistopolationUnisolvent 2 (discreteLejaTriangles hMN 𝒯.cells σ),
          (paduaDim 2 : ℝ) <
            histopolationLebesgueConst paduaSquare 2
              (discreteLejaTriangles hMN 𝒯.cells σ) huni) := by
  intro 𝒯 W hMN
  have hW : Function.Injective W.mulVec := friedrichsKeller_two_collocation_injective B
  refine ⟨?_, exists_isColPivotedQR W, ?_, exists_isPartialPivotedLU W, ?_⟩
  · obtain ⟨ι, hfek⟩ := exists_discrete_isFeketeTrianglesOn B 𝒯.cells hW
    have hgt := friedrichsKeller_two_unisolvent_lebesgue_gt_paduaDim ι hfek.2.1
    exact ⟨ι, hfek, hgt.1.trans_le hgt.2⟩
  · intro Q R σ hqr
    obtain ⟨hMN', huni'⟩ :=
      isHistopolationUnisolvent_of_isColPivotedQR_of_injective B 𝒯.cells hW hqr
    have hsub : hMN' = hMN := Subsingleton.elim _ _
    subst hsub
    have hgt := friedrichsKeller_two_unisolvent_lebesgue_gt_paduaDim (approxFeketeIdx hMN σ) huni'
    exact ⟨huni', hgt.1.trans_le hgt.2⟩
  · intro L R σ hlu
    obtain ⟨hMN', huni'⟩ :=
      isHistopolationUnisolvent_of_isPartialPivotedLU_of_injective B 𝒯.cells hW hlu
    have hsub : hMN' = hMN := Subsingleton.elim _ _
    subst hsub
    have hgt := friedrichsKeller_two_unisolvent_lebesgue_gt_paduaDim (discreteLejaIdx hMN σ) huni'
    exact ⟨huni', hgt.1.trans_le hgt.2⟩

/-! ### 4. Row-Reordering Invariance of Constrained Least Squares (Algorithm 4) -/

/-- Permuting the least-squares rows `W` and right-hand side `b` by the same permutation `σ` leaves
the KKT polynomial coefficient vector `kktCoeff` unchanged (without any rank assumptions). -/
theorem kktCoeff_perm_eq {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ] (W : Matrix ι δ ℝ) (C : Matrix κ δ ℝ)
    (b : ι → ℝ) (d : κ → ℝ) (σ : Equiv.Perm ι) :
    kktCoeff (W.submatrix σ id) C (b ∘ σ) d = kktCoeff W C b d := by
  have hgram : (W.submatrix σ id)ᵀ * (W.submatrix σ id) = Wᵀ * W := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp σ fun r ↦ W r i * W r j
  have hrhs : (W.submatrix σ id)ᵀ *ᵥ (b ∘ σ) = Wᵀ *ᵥ b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Equiv.sum_comp σ fun r ↦ W r i * b r
  have hkkt : kktBlockMatrix (W.submatrix σ id) C = kktBlockMatrix W C := by
    rw [kktBlockMatrix_def, kktBlockMatrix_def, hgram]
  change ((kktBlockMatrix (W.submatrix σ id) C)⁻¹ *ᵥ
      Sum.elim (2 • ((W.submatrix σ id)ᵀ *ᵥ (b ∘ σ))) d) ∘ Sum.inl =
    ((kktBlockMatrix W C)⁻¹ *ᵥ Sum.elim (2 • (Wᵀ *ᵥ b)) d) ∘ Sum.inl
  rw [hkkt, hrhs]

/-- Reordering the triangulation `t` by any permutation `σ : Equiv.Perm (Fin N)` and updating the
constrained index map to `σ.symm ∘ tSub` leaves `histopolationRegressionPolyOp` unchanged. -/
theorem histopolationRegressionPolyOp_perm_eq {Ω : Set Vec2} {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (σ : Equiv.Perm (Fin N)) :
    histopolationRegressionPolyOp B (t ∘ σ) (σ.symm ∘ tSub) (fun i ↦ ht_sub (σ i)) =
      histopolationRegressionPolyOp B t tSub ht_sub := by
  ext f : 1
  rw [histopolationRegressionPolyOp_def, histopolationRegressionPolyOp_def]
  have hW : collocationMatrix (fun k ↦ (B k).1) (t ∘ σ) =
      (collocationMatrix (fun k ↦ (B k).1) t).submatrix σ id := by
    ext i j; simp [collocationMatrix_apply]
  have hC : (t ∘ σ) ∘ (σ.symm ∘ tSub) = t ∘ tSub := by
    ext i; simp
  have hcongr : ∀ {k₁ k₂ : Fin N} (_ : k₁ = k₂)
      (h₁ : (t k₁).closedInterior ⊆ Ω) (h₂ : (t k₂).closedInterior ⊆ Ω),
      triangleAvgLinearMap (t k₁) h₁ f = triangleAvgLinearMap (t k₂) h₂ f := by
    rintro k _ rfl _ _; rfl
  have hd : (fun i : Fin M ↦
      triangleAvgLinearMap ((t ∘ σ) ((σ.symm ∘ tSub) i))
        (ht_sub (σ ((σ.symm ∘ tSub) i))) f) =
      fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) f :=
    funext fun i ↦ hcongr (σ.apply_symm_apply (tSub i)) _ _
  have hb : (fun i : Fin N ↦ triangleAvgLinearMap ((t ∘ σ) i) (ht_sub (σ i)) f) =
      (fun i : Fin N ↦ triangleAvgLinearMap (t i) (ht_sub i) f) ∘ σ := rfl
  rw [hW, hC, hb, hd, kktCoeff_perm_eq]

/-- Reordering the triangulation `t` by any permutation `σ : Equiv.Perm (Fin N)` and updating the
constrained index map to `σ.symm ∘ tSub` leaves `histopolationRegressionCLM` unchanged. -/
theorem histopolationRegressionCLM_perm_eq {Ω : Set Vec2} [CompactSpace Ω] {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (σ : Equiv.Perm (Fin N)) :
    histopolationRegressionCLM B (t ∘ σ) (σ.symm ∘ tSub) (fun i ↦ ht_sub (σ i)) =
      histopolationRegressionCLM B t tSub ht_sub := by
  ext f x
  rw [histopolationRegressionCLM_apply, histopolationRegressionCLM_apply,
    histopolationRegressionPolyOp_perm_eq]

/-- Every injective selection `ι : Fin M ↪ Fin N` (`M ≤ N`) extends to a permutation
`σ : Equiv.Perm (Fin N)` placing `ι` in the first `M` positions `Fin.castLE hMN`. -/
theorem exists_perm_extending_emb {M N : ℕ} (hMN : M ≤ N) (ι : Fin M ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ k : Fin M, σ (Fin.castLE hMN k) = ι k := by
  classical
  let e₁ : Fin M ≃ Set.range (Fin.castLE hMN) :=
    Equiv.ofInjective (Fin.castLE hMN) (Fin.castLE_injective hMN)
  let e₂ : Fin M ≃ Set.range ι := Equiv.ofInjective ι ι.injective
  let e : {x : Fin N // x ∈ Set.range (Fin.castLE hMN)} ≃ {x : Fin N // x ∈ Set.range ι} :=
    e₁.symm.trans e₂
  refine ⟨e.extendSubtype, fun k ↦ ?_⟩
  have hmem : Fin.castLE hMN k ∈ Set.range (Fin.castLE hMN) := ⟨k, rfl⟩
  rw [Equiv.extendSubtype_apply_of_mem e (Fin.castLE hMN k) hmem]
  have he₁ : (⟨Fin.castLE hMN k, hmem⟩ : Set.range (Fin.castLE hMN)) = e₁ k := rfl
  rw [he₁]
  simp [e, e₂]

/-- Reordering an injective subset `ι : Fin M ↪ Fin N` to the first `M` positions `Fin.castLE hMN`
leaves `histopolationRegressionCLM` identical to the unpermuted operator constrained on `ι`. -/
theorem histopolationRegressionCLM_reorder_first_eq {Ω : Set Vec2} [CompactSpace Ω] {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (hMN : M ≤ N) (ι : Fin M ↪ Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ k : Fin M, σ (Fin.castLE hMN k) = ι k) :
    histopolationRegressionCLM B (t ∘ σ) (Fin.castLE hMN) (fun i ↦ ht_sub (σ i)) =
      histopolationRegressionCLM B t ι ht_sub := by
  have hsub : Fin.castLE hMN = σ.symm ∘ ι := funext fun k ↦ by
    rw [Function.comp_apply, ← hσ k, σ.symm_apply_apply]
  rw [hsub]
  exact histopolationRegressionCLM_perm_eq B t ι ht_sub σ

end Papers.arxiv_2506_03025
end

