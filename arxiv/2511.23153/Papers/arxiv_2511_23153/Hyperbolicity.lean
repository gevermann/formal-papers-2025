module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, Michael Redle, Manuel
   Torrilhon, "Moment Approximations to Magnetic Rotating Shallow Flows", arXiv:2511.23153,
   https://arxiv.org/abs/2511.23153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Hyperbolicity of the MRSW and First-Order MRSWME Systems

Formalizes the eigenstructure and hyperbolicity analysis of the zeroth-order 1-D MRSW system,
the first-order 1-D MRSWME 9×9 system (characteristic polynomial, repaired dimensionless quartic,
counterexample to the printed quartic, global hyperbolicity at `b_m = 0`, and loss of global
hyperbolicity for `b_m ≠ 0`), the 2-D reference vertical flux Jacobian, and steady-state
magneto-geostrophic equilibrium. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2511_23153

open Matrix Polynomial

noncomputable section

public section

/-! ## Private Determinant and Block-Triangular Helpers -/

private lemma charpoly_fromBlocks_zero₂₁ {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly := by
  simp only [Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply]
  have h : scalar (m ⊕ n) X - (Matrix.fromBlocks A B 0 D).map C =
      Matrix.fromBlocks (scalar m X - A.map C) (-(B.map C)) 0 (scalar n X - D.map C) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.fromBlocks, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁]

private lemma charpoly_fromBlocks_zero₁₂ {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (E : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 E D).charpoly = A.charpoly * D.charpoly := by
  rw [← Matrix.charpoly_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    charpoly_fromBlocks_zero₂₁, Matrix.charpoly_transpose, Matrix.charpoly_transpose]

private lemma det_fin4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul]
  norm_num [Fin.succAbove]; ring

private lemma fin4_vec_three {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma linearIndependent_cols_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hdet : M.det ≠ 0) :
    LinearIndependent ℝ (fun j : n ↦ fun i : n ↦ M i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : M *ᵥ c = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc i
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have hc0 : c = 0 := by
    calc c = (1 : Matrix n n ℝ) *ᵥ c := by simp
      _ = (M⁻¹ * M) *ᵥ c := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact fun i ↦ congr_fun hc0 i

/-! ## Section 1: Zeroth-Order 1-D MRSW System -/

/-- Conservative flux Jacobian `∂G₀/∂U` of the zeroth-order 1-D MRSW system. -/
def mrswFluxJacobian (g h u_m v_m a_m b_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 1, 0, 0; a_m * b_m - u_m * v_m, v_m, u_m, -b_m, -a_m;
     b_m ^ 2 + g * h - v_m ^ 2, 0, 2 * v_m, 0, -2 * b_m;
     -a_m * v_m + b_m * u_m, -b_m, a_m, v_m, -u_m; 0, 0, 0, 0, 0]

/-- Nonconservative Godunov–Powell matrix `Q₀` of the zeroth-order 1-D MRSW system. -/
def mrswNonconsMat (u_m v_m a_m b_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0; 0, 0, 0, 0, -a_m; 0, 0, 0, 0, -b_m; 0, 0, 0, 0, -u_m; 0, 0, 0, 0, -v_m]

/-- Full quasilinear system matrix `J₀ = ∂G₀/∂U - Q₀` of the zeroth-order 1-D MRSW system. -/
def mrswSystemMat (g h u_m v_m a_m b_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  mrswFluxJacobian g h u_m v_m a_m b_m - mrswNonconsMat u_m v_m a_m b_m

/-- Unfolding identity for `mrswSystemMat`. -/
theorem mrswSystemMat_def (g h u_m v_m a_m b_m : ℝ) :
    mrswSystemMat g h u_m v_m a_m b_m =
      mrswFluxJacobian g h u_m v_m a_m b_m - mrswNonconsMat u_m v_m a_m b_m := by rfl

/-- Primitive-to-conservative change-of-variables Jacobian `P₀ = ∂U/∂V` for 1-D MRSW. -/
def mrswPrimChange (h u_m v_m a_m b_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; u_m, h, 0, 0, 0; v_m, 0, h, 0, 0; a_m, 0, 0, h, 0; b_m, 0, 0, 0, h]

/-- Primitive-variable system matrix `J₀_prim` of the zeroth-order 1-D MRSW system. -/
def mrswPrimMat (g h v_m b_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![v_m, 0, h, 0, 0; 0, v_m, 0, -b_m, 0; g, 0, v_m, 0, -b_m;
     0, -b_m, 0, v_m, 0; 0, 0, -b_m, 0, v_m]

/-- Similarity intertwining `J₀ * P₀ = P₀ * J₀_prim` between conservative and primitive forms. -/
theorem mrswSystemMat_mul_primChange (g h u_m v_m a_m b_m : ℝ) :
    mrswSystemMat g h u_m v_m a_m b_m * mrswPrimChange h u_m v_m a_m b_m =
      mrswPrimChange h u_m v_m a_m b_m * mrswPrimMat g h v_m b_m := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mrswSystemMat, mrswFluxJacobian, mrswNonconsMat, mrswPrimChange, mrswPrimMat,
      Matrix.mul_apply, Fin.sum_univ_five] <;> ring

private def perm5Head : Fin 1 ⊕ Fin 4 ≃ Fin 5 :=
  ⟨Sum.elim ![0] ![1, 2, 3, 4], ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3],
    fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- Determinant of the primitive-to-conservative change-of-variables matrix `P₀`. -/
theorem mrswPrimChange_det (h u_m v_m a_m b_m : ℝ) :
    (mrswPrimChange h u_m v_m a_m b_m).det = h ^ 4 := by
  have hre : (mrswPrimChange h u_m v_m a_m b_m).reindex perm5Head.symm perm5Head.symm =
      Matrix.fromBlocks (!![1]) 0 (!![u_m; v_m; a_m; b_m])
        (Matrix.diagonal fun _ : Fin 4 ↦ h) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [mrswPrimChange, perm5Head, Matrix.fromBlocks]
  rw [← Matrix.det_reindex_self perm5Head.symm, hre, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal]; simp

private def perm5Split : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
  ⟨Sum.elim ![1, 3] ![0, 2, 4], ![Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2],
    fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- Characteristic polynomial of the primitive-variable MRSW matrix. -/
theorem mrswPrimMat_charpoly (g h v_m b_m : ℝ) :
    (mrswPrimMat g h v_m b_m).charpoly =
      (X - C v_m) * ((X - C v_m) ^ 2 - C (b_m ^ 2)) *
        ((X - C v_m) ^ 2 - C (b_m ^ 2 + g * h)) := by
  have hre : (mrswPrimMat g h v_m b_m).reindex perm5Split.symm perm5Split.symm =
      Matrix.fromBlocks (!![v_m, -b_m; -b_m, v_m]) 0 0
        (!![v_m, h, 0; g, v_m, -b_m; 0, -b_m, v_m]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [mrswPrimMat, perm5Split, Matrix.fromBlocks]
  rw [← Matrix.charpoly_reindex perm5Split.symm, hre, charpoly_fromBlocks_zero₂₁]
  simp only [Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.det_fin_two,
    Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_neg, map_add, map_mul, map_pow, map_zero]
  ring

/-- Characteristic polynomial of the conservative 1-D MRSW system matrix `J₀`. -/
theorem mrswSystemMat_charpoly (g h u_m v_m a_m b_m : ℝ) :
    (mrswSystemMat g h u_m v_m a_m b_m).charpoly =
      (X - C v_m) * ((X - C v_m) ^ 2 - C (b_m ^ 2)) *
        ((X - C v_m) ^ 2 - C (b_m ^ 2 + g * h)) := by
  have hre : (mrswSystemMat g h u_m v_m a_m b_m).reindex perm5Split.symm perm5Split.symm =
      Matrix.fromBlocks (!![v_m, -b_m; -b_m, v_m])
        (!![a_m * b_m - u_m * v_m, u_m, 0; -a_m * v_m + b_m * u_m, a_m, 0]) 0
        (!![0, 1, 0; b_m ^ 2 + g * h - v_m ^ 2, 2 * v_m, -b_m; 0, 0, v_m]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [mrswSystemMat, mrswFluxJacobian, mrswNonconsMat, perm5Split, Matrix.fromBlocks]
    ring
  rw [← Matrix.charpoly_reindex perm5Split.symm, hre, charpoly_fromBlocks_zero₂₁]
  simp only [Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.det_fin_two,
    Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, sub_zero, zero_sub, map_neg, map_add, map_sub, map_mul, map_pow,
    map_one, map_zero, map_ofNat]
  ring

/-- The five characteristic wave speeds of the zeroth-order 1-D MRSW system. -/
def mrswEigenvalues (g h v_m b_m : ℝ) : Fin 5 → ℝ :=
  ![v_m, v_m - b_m, v_m + b_m, v_m + Real.sqrt (b_m ^ 2 + g * h),
    v_m - Real.sqrt (b_m ^ 2 + g * h)]

/-- Explicit primitive-variable eigenvectors of `mrswPrimMat`. -/
def mrswPrimEigenvectors (g h b_m : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![b_m, 0, 0, 0, g], ![0, 1, 0, 1, 0], ![0, 1, 0, -1, 0],
    ![h, 0, Real.sqrt (b_m ^ 2 + g * h), 0, -b_m],
    ![h, 0, -Real.sqrt (b_m ^ 2 + g * h), 0, -b_m]]

/-- Explicit conservative-variable eigenvectors of `mrswSystemMat`. -/
def mrswEigenvectors (g h u_m v_m a_m b_m : ℝ) (i : Fin 5) : Fin 5 → ℝ :=
  mrswPrimChange h u_m v_m a_m b_m *ᵥ mrswPrimEigenvectors g h b_m i

private lemma mrswPrimMat_mulVec_eigenvector {g h v_m b_m : ℝ} (hpos : 0 ≤ b_m ^ 2 + g * h)
    (i : Fin 5) :
    mrswPrimMat g h v_m b_m *ᵥ mrswPrimEigenvectors g h b_m i =
      mrswEigenvalues g h v_m b_m i • mrswPrimEigenvectors g h b_m i := by
  have hsq := Real.mul_self_sqrt hpos
  fin_cases i <;>
  · ext j; fin_cases j <;>
      simp [mrswPrimMat, mrswPrimEigenvectors, mrswEigenvalues, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] <;> nlinarith [hsq]

/-- Each vector `mrswEigenvectors ... i` is a genuine eigenvector of `mrswSystemMat`. -/
theorem mrswSystemMat_mulVec_eigenvector {g h u_m v_m a_m b_m : ℝ}
    (hpos : 0 ≤ b_m ^ 2 + g * h) (i : Fin 5) :
    mrswSystemMat g h u_m v_m a_m b_m *ᵥ mrswEigenvectors g h u_m v_m a_m b_m i =
      mrswEigenvalues g h v_m b_m i • mrswEigenvectors g h u_m v_m a_m b_m i := by
  dsimp only [mrswEigenvectors]
  rw [Matrix.mulVec_mulVec, mrswSystemMat_mul_primChange, ← Matrix.mulVec_mulVec,
    mrswPrimMat_mulVec_eigenvector hpos, Matrix.mulVec_smul]

/-- Strong hyperbolicity of 1-D MRSW: for all `g > 0, h > 0` and all real states (including
`b_m = 0`), the five eigenvectors form a basis of `ℝ⁵`. -/
theorem mrswEigenvectors_linearIndependent {g h u_m v_m a_m b_m : ℝ}
    (hg : 0 < g) (hh : 0 < h) :
    LinearIndependent ℝ (mrswEigenvectors g h u_m v_m a_m b_m) := by
  set Vp : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ mrswPrimEigenvectors g h b_m j i
  set V : Matrix (Fin 5) (Fin 5) ℝ := mrswPrimChange h u_m v_m a_m b_m * Vp
  have hcol : (fun j : Fin 5 ↦ fun i : Fin 5 ↦ V i j) =
      mrswEigenvectors g h u_m v_m a_m b_m := by
    ext j i; simp [V, Vp, mrswEigenvectors, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [← hcol]
  apply linearIndependent_cols_of_det_ne_zero V
  set σ : Equiv.Perm (Fin 5) := Equiv.swap (2 : Fin 5) 3
  have hVp_re : (Vp.submatrix id σ).reindex perm5Split.symm perm5Split.symm =
      Matrix.fromBlocks (!![1, 1; 1, -1]) 0 0
        (!![b_m, h, h; 0, Real.sqrt (b_m ^ 2 + g * h), -Real.sqrt (b_m ^ 2 + g * h);
            g, -b_m, -b_m]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Vp, σ, mrswPrimEigenvectors, perm5Split, Matrix.fromBlocks, Equiv.swap_apply_def]
  have hVp_swap_det :
      (Vp.submatrix id σ).det = 4 * Real.sqrt (b_m ^ 2 + g * h) * (b_m ^ 2 + g * h) := by
    rw [← Matrix.det_reindex_self perm5Split.symm, hVp_re, Matrix.det_fromBlocks_zero₂₁]
    simp only [Matrix.det_fin_two, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]; ring
  have hsign : (Equiv.Perm.sign σ : ℝ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
  have hVp_det : Vp.det = -(4 * Real.sqrt (b_m ^ 2 + g * h) * (b_m ^ 2 + g * h)) := by
    have hperm := Matrix.det_permute' σ Vp; rw [hsign] at hperm; linarith [hperm, hVp_swap_det]
  rw [Matrix.det_mul, mrswPrimChange_det, hVp_det]
  have hgh : 0 < b_m ^ 2 + g * h := by positivity
  have hsqrt : 0 < Real.sqrt (b_m ^ 2 + g * h) := Real.sqrt_pos.mpr hgh
  rw [mul_neg]; exact neg_ne_zero.mpr (by positivity)

/-! ## Section 2: First-Order 1-D MRSWME System -/

/-- Conservative flux Jacobian `∂G₁/∂U` of the first-order 1-D MRSWME system. -/
def mrswme1FluxJacobian (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 => 1
    | 1, 0 => a_m * b_m - u_m * v_m + (1 / 3) * γ₁ * η₁ - (1 / 3) * α₁ * β₁
    | 1, 1 => v_m | 1, 2 => u_m | 1, 3 => -b_m | 1, 4 => -a_m
    | 1, 5 => (1 / 3) * β₁ | 1, 6 => (1 / 3) * α₁ | 1, 7 => -(1 / 3) * η₁ | 1, 8 => -(1 / 3) * γ₁
    | 2, 0 => b_m ^ 2 + g * h - v_m ^ 2 + (1 / 3) * η₁ ^ 2 - (1 / 3) * β₁ ^ 2
    | 2, 2 => 2 * v_m | 2, 4 => -2 * b_m | 2, 6 => (2 / 3) * β₁ | 2, 8 => -(2 / 3) * η₁
    | 3, 0 => b_m * u_m - a_m * v_m + (1 / 3) * α₁ * η₁ - (1 / 3) * β₁ * γ₁
    | 3, 1 => -b_m | 3, 2 => a_m | 3, 3 => v_m | 3, 4 => -u_m
    | 3, 5 => -(1 / 3) * η₁ | 3, 6 => (1 / 3) * γ₁ | 3, 7 => (1 / 3) * β₁ | 3, 8 => -(1 / 3) * α₁
    | 5, 0 => a_m * η₁ + b_m * γ₁ - u_m * β₁ - v_m * α₁
    | 5, 1 => β₁ | 5, 2 => α₁ | 5, 3 => -η₁ | 5, 4 => -γ₁
    | 5, 5 => v_m | 5, 6 => u_m | 5, 7 => -b_m | 5, 8 => -a_m
    | 6, 0 => 2 * b_m * η₁ - 2 * v_m * β₁
    | 6, 2 => 2 * β₁ | 6, 4 => -2 * η₁ | 6, 6 => 2 * v_m | 6, 8 => -2 * b_m
    | 7, 0 => b_m * α₁ + u_m * η₁ - a_m * β₁ - v_m * γ₁
    | 7, 1 => -η₁ | 7, 2 => γ₁ | 7, 3 => β₁ | 7, 4 => -α₁
    | 7, 5 => -b_m | 7, 6 => a_m | 7, 7 => v_m | 7, 8 => -u_m
    | _, _ => 0

/-- Nonconservative coupling matrix `Q₁` of the first-order 1-D MRSWME system. -/
def mrswme1NonconsMat (u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 1, 4 => -(a_m - γ₁) | 2, 4 => -(b_m - η₁) | 3, 4 => -(u_m - α₁) | 4, 4 => -(v_m - β₁)
    | 5, 4 => -2 * γ₁ | 5, 6 => u_m | 5, 8 => -a_m
    | 6, 4 => -2 * η₁ | 6, 6 => v_m | 6, 8 => -b_m
    | 7, 4 => -2 * α₁ | 7, 6 => a_m | 7, 8 => -u_m
    | 8, 4 => -2 * β₁ | 8, 6 => b_m | 8, 8 => -v_m
    | _, _ => 0

/-- Full quasilinear system matrix `J₁ = ∂G₁/∂U - Q₁` of the first-order 1-D MRSWME system. -/
def mrswme1SystemMat (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  mrswme1FluxJacobian g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ -
    mrswme1NonconsMat u_m v_m a_m b_m α₁ β₁ γ₁ η₁

/-- Identity showing `mrswme1SystemMat` equals `∂G₁/∂U - Q₁`. -/
theorem mrswme1SystemMat_eq_sub (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ) :
    mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ =
      mrswme1FluxJacobian g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ -
        mrswme1NonconsMat u_m v_m a_m b_m α₁ β₁ γ₁ η₁ := by rfl

/-- Exact monic quartic factor of the first-order 1-D MRSWME characteristic polynomial. -/
def firstOrderQuartic (g h v_m b_m β₁ η₁ : ℝ) : Polynomial ℝ :=
  (X - C v_m) ^ 4 - C (g * h + 2 * b_m ^ 2 + β₁ ^ 2 + η₁ ^ 2 / 3) * (X - C v_m) ^ 2 -
    C ((8 / 3) * b_m * β₁ * η₁) * (X - C v_m) +
    C (b_m ^ 2 * (b_m ^ 2 + g * h - β₁ ^ 2 / 3 - η₁ ^ 2))

/-- Unfolding identity for `firstOrderQuartic`. -/
theorem firstOrderQuartic_def (g h v_m b_m β₁ η₁ : ℝ) :
    firstOrderQuartic g h v_m b_m β₁ η₁ =
      (X - C v_m) ^ 4 - C (g * h + 2 * b_m ^ 2 + β₁ ^ 2 + η₁ ^ 2 / 3) * (X - C v_m) ^ 2 -
        C ((8 / 3) * b_m * β₁ * η₁) * (X - C v_m) +
        C (b_m ^ 2 * (b_m ^ 2 + g * h - β₁ ^ 2 / 3 - η₁ ^ 2)) := by rfl

/-- Evaluation formula for `firstOrderQuartic`. -/
@[simp]
theorem firstOrderQuartic_eval (g h v_m b_m β₁ η₁ x : ℝ) :
    (firstOrderQuartic g h v_m b_m β₁ η₁).eval x =
      (x - v_m) ^ 4 - (g * h + 2 * b_m ^ 2 + β₁ ^ 2 + η₁ ^ 2 / 3) * (x - v_m) ^ 2 -
        (8 / 3) * b_m * β₁ * η₁ * (x - v_m) +
        b_m ^ 2 * (b_m ^ 2 + g * h - β₁ ^ 2 / 3 - η₁ ^ 2) := by simp [firstOrderQuartic]

/-- Repaired dimensionless quartic polynomial in `λ_tilde = 3 (λ - v_m) / √(b_m² + g h)`. -/
def repairedScaledQuartic (bt βt ηt : ℝ) : Polynomial ℝ :=
  X ^ 4 - C (3 * (3 * bt ^ 2 + 3 + 3 * βt ^ 2 + ηt ^ 2)) * X ^ 2 -
    C (72 * bt * βt * ηt) * X + C (27 * bt ^ 2 * (3 - βt ^ 2 - 3 * ηt ^ 2))

/-- Unfolding identity for `repairedScaledQuartic`. -/
theorem repairedScaledQuartic_def (bt βt ηt : ℝ) :
    repairedScaledQuartic bt βt ηt =
      X ^ 4 - C (3 * (3 * bt ^ 2 + 3 + 3 * βt ^ 2 + ηt ^ 2)) * X ^ 2 -
        C (72 * bt * βt * ηt) * X + C (27 * bt ^ 2 * (3 - βt ^ 2 - 3 * ηt ^ 2)) := by rfl

/-- Evaluation formula for `repairedScaledQuartic`. -/
@[simp]
theorem repairedScaledQuartic_eval (bt βt ηt x : ℝ) :
    (repairedScaledQuartic bt βt ηt).eval x =
      x ^ 4 - 3 * (3 * bt ^ 2 + 3 + 3 * βt ^ 2 + ηt ^ 2) * x ^ 2 -
        72 * bt * βt * ηt * x + 27 * bt ^ 2 * (3 - βt ^ 2 - 3 * ηt ^ 2) := by
  simp [repairedScaledQuartic]

/-- The quartic polynomial as printed in the source paper. -/
def printedQuartic (g h b_m βt ηt : ℝ) : Polynomial ℝ :=
  X ^ 4 - C (3 * (3 * b_m ^ 2 / (b_m ^ 2 + g * h) + 1 + 3 * βt ^ 2 + ηt ^ 2)) * X ^ 2 -
    C (72 * b_m * βt * ηt) * X + C (27 * b_m ^ 2 * (3 - βt ^ 2 - 3 * ηt ^ 2))

/-- Unfolding identity for `printedQuartic`. -/
theorem printedQuartic_def (g h b_m βt ηt : ℝ) :
    printedQuartic g h b_m βt ηt =
      X ^ 4 - C (3 * (3 * b_m ^ 2 / (b_m ^ 2 + g * h) + 1 + 3 * βt ^ 2 + ηt ^ 2)) * X ^ 2 -
        C (72 * b_m * βt * ηt) * X + C (27 * b_m ^ 2 * (3 - βt ^ 2 - 3 * ηt ^ 2)) := by rfl

/-- Evaluation formula for `printedQuartic`. -/
@[simp]
theorem printedQuartic_eval (g h b_m βt ηt x : ℝ) :
    (printedQuartic g h b_m βt ηt).eval x =
      x ^ 4 - 3 * (3 * b_m ^ 2 / (b_m ^ 2 + g * h) + 1 + 3 * βt ^ 2 + ηt ^ 2) * x ^ 2 -
        72 * b_m * βt * ηt * x + 27 * b_m ^ 2 * (3 - βt ^ 2 - 3 * ηt ^ 2) := by
  simp [printedQuartic]

private def perm9Split : Fin 4 ⊕ Fin 5 ≃ Fin 9 :=
  ⟨Sum.elim ![1, 3, 5, 7] ![0, 2, 4, 6, 8],
    ![Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 3, Sum.inl 3,
      Sum.inr 4],
    fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

private def perm5Mat : Fin 1 ⊕ Fin 4 ≃ Fin 5 :=
  ⟨Sum.elim ![2] ![0, 1, 3, 4], ![Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inr 2, Sum.inr 3],
    fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

private lemma mrswme1_block11_charpoly (v_m b_m β₁ η₁ : ℝ) :
    (!![v_m, -b_m, (1 / 3) * β₁, -(1 / 3) * η₁; -b_m, v_m, -(1 / 3) * η₁, (1 / 3) * β₁;
        β₁, -η₁, v_m, -b_m; -η₁, β₁, -b_m, v_m]).charpoly =
      ((X - C (v_m - b_m)) ^ 2 - C ((β₁ - η₁) ^ 2 / 3)) *
        ((X - C (v_m + b_m)) ^ 2 - C ((β₁ + η₁) ^ 2 / 3)) := by
  rw [Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply, det_fin4]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    fin4_vec_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    zero_sub, div_eq_mul_inv, one_mul, map_neg, map_add, map_sub, map_mul, map_pow]; ring

private lemma mrswme1_block22_4x4_charpoly (g h v_m b_m β₁ η₁ : ℝ) :
    (!![0, 1, 0, 0; b_m ^ 2 + g * h - v_m ^ 2 + (1 / 3) * η₁ ^ 2 - (1 / 3) * β₁ ^ 2,
          2 * v_m, (2 / 3) * β₁, -(2 / 3) * η₁;
        2 * b_m * η₁ - 2 * v_m * β₁, 2 * β₁, v_m, -b_m; 0, 0, -b_m, v_m]).charpoly =
      firstOrderQuartic g h v_m b_m β₁ η₁ := by
  have h3 : (3 : ℝ[X]) * C (3⁻¹ : ℝ) = 1 := by rw [← map_ofNat C 3, ← map_mul]; norm_num
  rw [Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply, det_fin4, firstOrderQuartic]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    fin4_vec_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    sub_zero, zero_sub, div_eq_mul_inv, one_mul, map_neg, map_add, map_sub, map_mul, map_pow,
    map_one, map_zero, map_ofNat]
  linear_combination ((X - C v_m) ^ 2 * (-C β₁ ^ 2) + C b_m ^ 2 * (-C η₁ ^ 2)) * h3

/-- Exact factorization of the 9×9 first-order 1-D MRSWME characteristic polynomial into five
closed-form linear/quadratic factors and `firstOrderQuartic`. -/
theorem mrswme1SystemMat_charpoly (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ) :
    (mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁).charpoly =
      (X - C (v_m - β₁)) * ((X - C (v_m - b_m)) ^ 2 - C ((β₁ - η₁) ^ 2 / 3)) *
        ((X - C (v_m + b_m)) ^ 2 - C ((β₁ + η₁) ^ 2 / 3)) *
        firstOrderQuartic g h v_m b_m β₁ η₁ := by
  set B11 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![v_m, -b_m, (1 / 3) * β₁, -(1 / 3) * η₁; -b_m, v_m, -(1 / 3) * η₁, (1 / 3) * β₁;
       β₁, -η₁, v_m, -b_m; -η₁, β₁, -b_m, v_m]
  set B12 : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j ↦
    mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁
      (perm9Split (Sum.inl i)) (perm9Split (Sum.inr j))
  set B22 : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0; b_m ^ 2 + g * h - v_m ^ 2 + (1 / 3) * η₁ ^ 2 - (1 / 3) * β₁ ^ 2,
         2 * v_m, -b_m - η₁, (2 / 3) * β₁, -(2 / 3) * η₁;
       0, 0, v_m - β₁, 0, 0; 2 * b_m * η₁ - 2 * v_m * β₁, 2 * β₁, 0, v_m, -b_m;
       0, 0, 2 * β₁, -b_m, v_m]
  have hre1 : (mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁).reindex
      perm9Split.symm perm9Split.symm = Matrix.fromBlocks B11 B12 0 B22 := by
    have h1 : ∀ x : ℝ, 0 - -x = x := fun x ↦ by ring
    have h2 : ∀ x : ℝ, 2 * x - x = x := fun x ↦ by ring
    have h3 : ∀ x : ℝ, -2 * x - -x = -x := fun x ↦ by ring
    have h4 : ∀ x : ℝ, 0 - -2 * x = 2 * x := fun x ↦ by ring
    have h5 : -2 * b_m - -(b_m - η₁) = -b_m - η₁ := by ring
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> exact sub_zero _
    · rfl
    · fin_cases i <;> fin_cases j <;> exact sub_zero _
    · fin_cases i <;> fin_cases j <;> first
        | exact sub_zero _ | exact zero_sub _ | exact sub_self _
        | exact h1 _ | exact h2 _ | exact h3 _ | exact h4 _ | exact h5
  set D22 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0; b_m ^ 2 + g * h - v_m ^ 2 + (1 / 3) * η₁ ^ 2 - (1 / 3) * β₁ ^ 2,
         2 * v_m, (2 / 3) * β₁, -(2 / 3) * η₁;
       2 * b_m * η₁ - 2 * v_m * β₁, 2 * β₁, v_m, -b_m; 0, 0, -b_m, v_m]
  have hre2 : B22.reindex perm5Mat.symm perm5Mat.symm =
      Matrix.fromBlocks (!![v_m - β₁]) 0 (!![0; -b_m - η₁; 0; 2 * β₁]) D22 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have h1x1 : (!![v_m - β₁] : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X - C (v_m - β₁) := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply]
  rw [← Matrix.charpoly_reindex perm9Split.symm, hre1, charpoly_fromBlocks_zero₂₁,
    ← Matrix.charpoly_reindex perm5Mat.symm, hre2, charpoly_fromBlocks_zero₁₂,
    h1x1, mrswme1_block11_charpoly, mrswme1_block22_4x4_charpoly]; ring

/-- The material wave speed `v_m - β₁` is a root of the first-order MRSWME charpoly. -/
theorem mrswme1SystemMat_charpoly_isRoot_material (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ) :
    (mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁).charpoly.IsRoot (v_m - β₁) := by
  rw [Polynomial.IsRoot, mrswme1SystemMat_charpoly]; simp

private lemma eval_quad_sqrt3 (a d s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((X - C a) ^ 2 - C (d ^ 2 / 3)).eval (a + s * |d| / Real.sqrt 3) = 0 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hsub : a + s * |d| / Real.sqrt 3 - a = s * |d| / Real.sqrt 3 := by ring
  rw [hsub, div_pow, mul_pow, hs2, one_mul, sq_abs, Real.sq_sqrt (by norm_num), sub_self]

/-- The lower Alfvén-type wave speeds `v_m - b_m ± |β₁ - η₁| / √3` are charpoly roots. -/
theorem mrswme1SystemMat_charpoly_isRoot_alfven_minus (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁).charpoly.IsRoot
      (v_m - b_m + s * |β₁ - η₁| / Real.sqrt 3) := by
  rw [Polynomial.IsRoot, mrswme1SystemMat_charpoly]
  simp only [Polynomial.eval_mul, eval_quad_sqrt3 (v_m - b_m) (β₁ - η₁) s hs, mul_zero, zero_mul]

/-- The upper Alfvén-type wave speeds `v_m + b_m ± |β₁ + η₁| / √3` are charpoly roots. -/
theorem mrswme1SystemMat_charpoly_isRoot_alfven_plus (g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁ : ℝ)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (mrswme1SystemMat g h u_m v_m a_m b_m α₁ β₁ γ₁ η₁).charpoly.IsRoot
      (v_m + b_m + s * |β₁ + η₁| / Real.sqrt 3) := by
  rw [Polynomial.IsRoot, mrswme1SystemMat_charpoly]
  simp only [Polynomial.eval_mul, eval_quad_sqrt3 (v_m + b_m) (β₁ + η₁) s hs, mul_zero, zero_mul]

/-- Exact rescaling identity relating `repairedScaledQuartic` and `firstOrderQuartic`. -/
theorem firstOrderQuartic_eval_eq_repairedScaledQuartic {g h v_m b_m β₁ η₁ lam : ℝ}
    (hs : 0 < b_m ^ 2 + g * h) :
    let s := Real.sqrt (b_m ^ 2 + g * h)
    (repairedScaledQuartic (b_m / s) (β₁ / s) (η₁ / s)).eval (3 * (lam - v_m) / s) =
      (81 / s ^ 4) * (firstOrderQuartic g h v_m b_m β₁ η₁).eval lam := by
  intro s
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hs2 : s ^ 2 = b_m ^ 2 + g * h := Real.sq_sqrt hs.le
  simp only [repairedScaledQuartic_eval, firstOrderQuartic_eval]
  field_simp [hs_ne]; nlinarith [hs2]

/-- Root equivalence between `firstOrderQuartic` and `repairedScaledQuartic`. -/
theorem firstOrderQuartic_eval_iff_repairedScaledQuartic {g h v_m b_m β₁ η₁ lam : ℝ}
    (hs : 0 < b_m ^ 2 + g * h) :
    let s := Real.sqrt (b_m ^ 2 + g * h)
    (firstOrderQuartic g h v_m b_m β₁ η₁).eval lam = 0 ↔
      (repairedScaledQuartic (b_m / s) (β₁ / s) (η₁ / s)).eval (3 * (lam - v_m) / s) = 0 := by
  intro s
  rw [firstOrderQuartic_eval_eq_repairedScaledQuartic hs]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs
  have hfac : (81 : ℝ) / s ^ 4 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hfac]

/-- Counterexample to the printed quartic in the source paper: at `g = 1, h = 1, b_m = 2, β₁ = 0,
η₁ = 0`, the printed quartic is strictly positive on `ℝ` and has no real roots. -/
theorem counterexample_printedQuartic_no_real_roots :
    (∀ x : ℝ, 0 < (printedQuartic 1 1 2 0 0).eval x) ∧
      ¬ ∃ x : ℝ, (printedQuartic 1 1 2 0 0).IsRoot x := by
  have hpos : ∀ x : ℝ, 0 < (printedQuartic 1 1 2 0 0).eval x := fun x ↦ by
    simp only [printedQuartic_eval]
    rw [show x ^ 4 - 3 * (3 * 2 ^ 2 / (2 ^ 2 + 1 * 1) + 1 + 3 * 0 ^ 2 + 0 ^ 2) * x ^ 2 -
        72 * 2 * 0 * 0 * x + 27 * 2 ^ 2 * (3 - 0 ^ 2 - 3 * 0 ^ 2) =
        (x ^ 2 - 51 / 10) ^ 2 + 29799 / 100 by ring]; positivity
  exact ⟨hpos, fun ⟨x, hx⟩ ↦ (hpos x).ne' hx⟩

/-- At `g = 1, h = 1, b_m = 2, β₁ = 0, η₁ = 0`, `firstOrderQuartic` splits over `ℝ`. -/
theorem firstOrderQuartic_counterexample_splits (v_m : ℝ) :
    firstOrderQuartic 1 1 v_m 2 0 0 =
      (X - C (v_m - 2)) * (X - C (v_m + 2)) *
        (X - C (v_m - Real.sqrt 5)) * (X - C (v_m + Real.sqrt 5)) := by
  have h5 : C (Real.sqrt 5) ^ 2 = C (5 : ℝ) := by rw [← map_pow, Real.sq_sqrt (by norm_num)]
  rw [firstOrderQuartic, show (1 : ℝ) * 1 + 2 * 2 ^ 2 + 0 ^ 2 + 0 ^ 2 / 3 = 9 by norm_num,
    show (8 / 3 : ℝ) * 2 * 0 * 0 = 0 by norm_num,
    show (2 : ℝ) ^ 2 * (2 ^ 2 + 1 * 1 - 0 ^ 2 / 3 - 0 ^ 2) = 20 by norm_num,
    map_zero, zero_mul, sub_zero]
  have h : (X - C v_m) ^ 4 - C (9 : ℝ) * (X - C v_m) ^ 2 + C (20 : ℝ) =
      ((X - C v_m) ^ 2 - C (2 : ℝ) ^ 2) * ((X - C v_m) ^ 2 - C (5 : ℝ)) := by
    simp only [map_ofNat]; ring
  rw [h, ← h5]; simp only [map_sub, map_add, map_ofNat]; ring

/-- Explicit real factorization of `firstOrderQuartic` when `b_m = 0` and `0 ≤ g * h`. -/
theorem firstOrderQuartic_zero_bm_eq {g h v_m β₁ η₁ : ℝ} (hgh : 0 ≤ g * h) :
    let r := Real.sqrt (g * h + β₁ ^ 2 + η₁ ^ 2 / 3)
    firstOrderQuartic g h v_m 0 β₁ η₁ =
      (X - C v_m) ^ 2 * (X - C (v_m - r)) * (X - C (v_m + r)) := by
  intro r
  have hr2 : C r ^ 2 = C (g * h + β₁ ^ 2 + η₁ ^ 2 / 3) := by
    rw [← map_pow, Real.sq_sqrt (by positivity)]
  rw [firstOrderQuartic]; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
    add_zero, sub_zero, map_zero, ← hr2, map_sub, map_add]; ring

/-- Global hyperbolicity of the first-order 1-D MRSWME system at `b_m = 0`: when `0 ≤ g * h`,
the entire 9×9 characteristic polynomial splits into linear factors over `ℝ`. -/
theorem mrswme1SystemMat_charpoly_splits_of_bm_zero {g h u_m v_m a_m α₁ β₁ γ₁ η₁ : ℝ}
    (hgh : 0 ≤ g * h) :
    (mrswme1SystemMat g h u_m v_m a_m 0 α₁ β₁ γ₁ η₁).charpoly.Splits := by
  rw [mrswme1SystemMat_charpoly, firstOrderQuartic_zero_bm_eq hgh]
  have hfac : ∀ a d : ℝ, (X - C a) ^ 2 - C (d ^ 2 / 3) =
      (X - C (a - d / Real.sqrt 3)) * (X - C (a + d / Real.sqrt 3)) := fun a d ↦ by
    have hsq : C (d / Real.sqrt 3) ^ 2 = C (d ^ 2 / 3) := by
      rw [← map_pow, div_pow, Real.sq_sqrt (by norm_num)]
    rw [← hsq, map_sub, map_add]; ring
  rw [hfac (v_m - 0) (β₁ - η₁), hfac (v_m + 0) (β₁ + η₁), pow_two]
  repeat first | apply Polynomial.Splits.mul | exact Polynomial.Splits.X_sub_C _

private lemma biquadratic_eq_product_of_nonneg {v A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ A ^ 2 - 4 * B) :
    let t₁ := (A + Real.sqrt (A ^ 2 - 4 * B)) / 2
    let t₂ := (A - Real.sqrt (A ^ 2 - 4 * B)) / 2
    (X - C v) ^ 4 - C A * (X - C v) ^ 2 + C B =
      (X - C (v - Real.sqrt t₁)) * (X - C (v + Real.sqrt t₁)) *
        (X - C (v - Real.sqrt t₂)) * (X - C (v + Real.sqrt t₂)) := by
  intro t₁ t₂
  have hle : Real.sqrt (A ^ 2 - 4 * B) ≤ A :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hA)
  have ht₁ : 0 ≤ t₁ := by dsimp only [t₁]; linarith [Real.sqrt_nonneg (A ^ 2 - 4 * B)]
  have ht₂ : 0 ≤ t₂ := by dsimp only [t₂]; linarith
  have hsum : t₁ + t₂ = A := by dsimp [t₁, t₂]; ring
  have hprod : t₁ * t₂ = B := by dsimp [t₁, t₂]; nlinarith [Real.sq_sqrt hD]
  have hr₁ : C (Real.sqrt t₁) ^ 2 = C t₁ := by rw [← map_pow, Real.sq_sqrt ht₁]
  have hr₂ : C (Real.sqrt t₂) ^ 2 = C t₂ := by rw [← map_pow, Real.sq_sqrt ht₂]
  rw [← hsum, ← hprod, map_add, map_mul, ← hr₁, ← hr₂]; simp only [map_sub, map_add]; ring

private lemma biquadratic_has_nonreal_root_of_neg {v A B : ℝ} (hB : B < 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧
      (Polynomial.map (algebraMap ℝ ℂ)
        ((X - C v) ^ 4 - C A * (X - C v) ^ 2 + C B)).IsRoot z := by
  have hD : 0 < A ^ 2 - 4 * B := by nlinarith [sq_nonneg A]
  set d := Real.sqrt (A ^ 2 - 4 * B)
  have hd_sq : d ^ 2 = A ^ 2 - 4 * B := Real.sq_sqrt hD.le
  have hA_lt : A < d := by nlinarith [hd_sq, Real.sqrt_nonneg (A ^ 2 - 4 * B)]
  set y := Real.sqrt ((d - A) / 2)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy_sq : y ^ 2 = (d - A) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨(v : ℂ) + (y : ℂ) * Complex.I, by simp [hy_pos.ne'], ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Complex.coe_algebraMap]
  have h2 : ((y : ℂ) * Complex.I) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  have h4 : ((y : ℂ) * Complex.I) ^ 4 = (((y ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [show ((y : ℂ) * Complex.I) ^ 4 = (((y : ℂ) * Complex.I) ^ 2) ^ 2 by ring, h2]
    push_cast; ring
  rw [show ((v : ℂ) + (y : ℂ) * Complex.I) - (v : ℂ) = (y : ℂ) * Complex.I by ring, h4, h2]
  exact_mod_cast (show (y ^ 2) ^ 2 - A * (-y ^ 2) + B = 0 by rw [hy_sq]; nlinarith [hd_sq])

private lemma biquadratic_all_roots_real_iff {v A B : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ A ^ 2 - 4 * B) :
    (∀ z : ℂ, (Polynomial.map (algebraMap ℝ ℂ)
      ((X - C v) ^ 4 - C A * (X - C v) ^ 2 + C B)).IsRoot z → z.im = 0) ↔ 0 ≤ B := by
  constructor
  · intro hall; by_contra hlt; push Not at hlt
    obtain ⟨z, hzim, hzroot⟩ := biquadratic_has_nonreal_root_of_neg (v := v) (A := A) hlt
    exact hzim (hall z hzroot)
  · intro hB z hz; rw [biquadratic_eq_product_of_nonneg hA hB hD] at hz
    simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Complex.coe_algebraMap, mul_eq_zero,
      sub_eq_zero] at hz
    rcases hz with ((rfl | rfl) | rfl) | rfl <;> simp

private lemma biquadratic_splits_iff {v A B : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ A ^ 2 - 4 * B) :
    ((X - C v) ^ 4 - C A * (X - C v) ^ 2 + C B).Splits ↔ 0 ≤ B := by
  constructor
  · intro hsp; rw [← biquadratic_all_roots_real_iff (v := v) hA hD]; intro z hz
    have hne : Polynomial.map (algebraMap ℝ ℂ)
        ((X - C v) ^ 4 - C A * (X - C v) ^ 2 + C B) ≠ 0 := by
      intro h0; set r := |A| + |B| + 1
      have hev := congr_arg (Polynomial.eval ((v + r : ℝ) : ℂ)) h0
      simp only [Polynomial.eval_map, Polynomial.eval_zero, Polynomial.eval₂_add,
        Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C, Complex.coe_algebraMap] at hev
      have hreal : r ^ 4 - A * r ^ 2 + B = 0 := by
        have h1 : (((v + r - v) ^ 4 - A * (v + r - v) ^ 2 + B : ℝ) : ℂ) = 0 := by simpa using hev
        have h2 : (v + r - v) ^ 4 - A * (v + r - v) ^ 2 + B = 0 := by exact_mod_cast h1
        simpa using h2
      have hr : 1 ≤ r := by dsimp [r]; linarith [abs_nonneg A, abs_nonneg B]
      have hsq : A + |B| < r ^ 2 := by
        dsimp [r]; nlinarith [le_abs_self A, abs_nonneg A, abs_nonneg B]
      have hprod : 1 * |B| < r ^ 2 * (r ^ 2 - A) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg B))
          (mul_lt_mul_of_pos_left (by linarith) (by nlinarith))
      linarith [hreal, neg_abs_le B, hprod]
    have hmem := (Polynomial.mem_roots hne).mpr hz
    rw [hsp.roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hmem
    obtain ⟨r, _, rfl⟩ := hmem; simp
  · intro hB; rw [biquadratic_eq_product_of_nonneg hA hB hD]
    repeat first | apply Polynomial.Splits.mul | exact Polynomial.Splits.X_sub_C _

private lemma firstOrderQuartic_eta_zero_eq (g h v_m b_m β₁ : ℝ) :
    firstOrderQuartic g h v_m b_m β₁ 0 =
      (X - C v_m) ^ 4 - C (g * h + 2 * b_m ^ 2 + β₁ ^ 2) * (X - C v_m) ^ 2 +
        C (b_m ^ 2 * (b_m ^ 2 + g * h - β₁ ^ 2 / 3)) := by
  rw [firstOrderQuartic]; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
    zero_mul, add_zero, sub_zero, map_zero]

private lemma firstOrderQuartic_beta_zero_eq (g h v_m b_m η₁ : ℝ) :
    firstOrderQuartic g h v_m b_m 0 η₁ =
      (X - C v_m) ^ 4 - C (g * h + 2 * b_m ^ 2 + η₁ ^ 2 / 3) * (X - C v_m) ^ 2 +
        C (b_m ^ 2 * (b_m ^ 2 + g * h - η₁ ^ 2)) := by
  rw [firstOrderQuartic]; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
    zero_mul, add_zero, sub_zero, map_zero]

private lemma eta_slice_nonneg_iff {g h b_m β₁ : ℝ} (hb : b_m ≠ 0) :
    0 ≤ b_m ^ 2 * (b_m ^ 2 + g * h - β₁ ^ 2 / 3) ↔ β₁ ^ 2 ≤ 3 * (b_m ^ 2 + g * h) := by
  have hb2 : 0 < b_m ^ 2 := sq_pos_of_ne_zero hb
  exact ⟨fun hB ↦ by linarith [nonneg_of_mul_nonneg_right hB hb2],
    fun hle ↦ mul_nonneg hb2.le (by linarith)⟩

private lemma beta_slice_nonneg_iff {g h b_m η₁ : ℝ} (hb : b_m ≠ 0) :
    0 ≤ b_m ^ 2 * (b_m ^ 2 + g * h - η₁ ^ 2) ↔ η₁ ^ 2 ≤ b_m ^ 2 + g * h := by
  have hb2 : 0 < b_m ^ 2 := sq_pos_of_ne_zero hb
  exact ⟨fun hB ↦ by linarith [nonneg_of_mul_nonneg_right hB hb2],
    fun hle ↦ mul_nonneg hb2.le (by linarith)⟩

private lemma eta_discr_nonneg {g h b_m β₁ : ℝ} (hgh : 0 < g * h) :
    0 ≤ (g * h + 2 * b_m ^ 2 + β₁ ^ 2) ^ 2 - 4 * (b_m ^ 2 * (b_m ^ 2 + g * h - β₁ ^ 2 / 3)) := by
  nlinarith [sq_nonneg (g * h), sq_nonneg β₁, sq_nonneg b_m, mul_nonneg hgh.le (sq_nonneg β₁),
    mul_nonneg (sq_nonneg b_m) (sq_nonneg β₁)]

private lemma beta_discr_nonneg {g h b_m η₁ : ℝ} (hgh : 0 < g * h) :
    0 ≤ (g * h + 2 * b_m ^ 2 + η₁ ^ 2 / 3) ^ 2 - 4 * (b_m ^ 2 * (b_m ^ 2 + g * h - η₁ ^ 2)) := by
  nlinarith [sq_nonneg (g * h), sq_nonneg η₁, sq_nonneg b_m, mul_nonneg hgh.le (sq_nonneg η₁),
    mul_nonneg (sq_nonneg b_m) (sq_nonneg η₁)]

/-- Exact hyperbolicity threshold on `η₁ = 0`: for `0 < g * h` and `b_m ≠ 0`, all complex roots
of `firstOrderQuartic` are real iff `β₁² ≤ 3 (b_m² + g h)`. -/
theorem firstOrderQuartic_eta_zero_all_roots_real_iff {g h v_m b_m β₁ : ℝ}
    (hgh : 0 < g * h) (hb : b_m ≠ 0) :
    (∀ z : ℂ, (Polynomial.map (algebraMap ℝ ℂ)
      (firstOrderQuartic g h v_m b_m β₁ 0)).IsRoot z → z.im = 0) ↔
      β₁ ^ 2 ≤ 3 * (b_m ^ 2 + g * h) := by
  rw [firstOrderQuartic_eta_zero_eq,
    biquadratic_all_roots_real_iff (by positivity) (eta_discr_nonneg hgh), eta_slice_nonneg_iff hb]

/-- Equivalent real-splitting characterization on the slice `η₁ = 0`. -/
theorem firstOrderQuartic_eta_zero_splits_iff {g h v_m b_m β₁ : ℝ}
    (hgh : 0 < g * h) (hb : b_m ≠ 0) :
    (firstOrderQuartic g h v_m b_m β₁ 0).Splits ↔ β₁ ^ 2 ≤ 3 * (b_m ^ 2 + g * h) := by
  rw [firstOrderQuartic_eta_zero_eq,
    biquadratic_splits_iff (by positivity) (eta_discr_nonneg hgh), eta_slice_nonneg_iff hb]

/-- Exact hyperbolicity threshold on `β₁ = 0`: for `0 < g * h` and `b_m ≠ 0`, all complex roots
of `firstOrderQuartic` are real iff `η₁² ≤ b_m² + g h`. -/
theorem firstOrderQuartic_beta_zero_all_roots_real_iff {g h v_m b_m η₁ : ℝ}
    (hgh : 0 < g * h) (hb : b_m ≠ 0) :
    (∀ z : ℂ, (Polynomial.map (algebraMap ℝ ℂ)
      (firstOrderQuartic g h v_m b_m 0 η₁)).IsRoot z → z.im = 0) ↔
      η₁ ^ 2 ≤ b_m ^ 2 + g * h := by
  rw [firstOrderQuartic_beta_zero_eq,
    biquadratic_all_roots_real_iff (by positivity) (beta_discr_nonneg hgh),
    beta_slice_nonneg_iff hb]

/-- Equivalent real-splitting characterization on the slice `β₁ = 0`. -/
theorem firstOrderQuartic_beta_zero_splits_iff {g h v_m b_m η₁ : ℝ}
    (hgh : 0 < g * h) (hb : b_m ≠ 0) :
    (firstOrderQuartic g h v_m b_m 0 η₁).Splits ↔ η₁ ^ 2 ≤ b_m ^ 2 + g * h := by
  rw [firstOrderQuartic_beta_zero_eq,
    biquadratic_splits_iff (by positivity) (beta_discr_nonneg hgh), beta_slice_nonneg_iff hb]

/-- Concrete witness of loss of global hyperbolicity for first-order MRSWME (`M = 1`, `b_m ≠ 0`):
at `g = 1, h = 1, b_m = 1, β₁ = 3, η₁ = 0`, the characteristic polynomial has a non-real root. -/
theorem exists_nonreal_eigenvalue_firstOrder (u_m v_m a_m α₁ γ₁ : ℝ) :
    ∃ z : ℂ, z.im ≠ 0 ∧
      (Polynomial.map (algebraMap ℝ ℂ)
        (mrswme1SystemMat 1 1 u_m v_m a_m 1 α₁ 3 γ₁ 0).charpoly).IsRoot z := by
  have hnot := mt (firstOrderQuartic_eta_zero_all_roots_real_iff (g := 1) (h := 1)
    (v_m := v_m) (b_m := 1) (β₁ := 3) (by norm_num) one_ne_zero).mp (by norm_num)
  push Not at hnot; obtain ⟨z, hzroot, hzim⟩ := hnot
  refine ⟨z, hzim, ?_⟩
  rw [mrswme1SystemMat_charpoly]
  simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_mul]
  rw [show Polynomial.eval₂ (algebraMap ℝ ℂ) z (firstOrderQuartic 1 1 v_m 1 3 0) = 0 from by
    simpa [Polynomial.IsRoot, Polynomial.eval_map] using hzroot]; simp

/-! ## Section 3: 2-D Reference Vertical Flux Jacobian -/

/-- The 5×5 vertical flux Jacobian `∂H/∂U` of the 2-D reference MRSW system. -/
def refVerticalFluxJacobian (ω c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ω, 0, 0, 0, 0; 0, ω, 0, -c, 0; 0, 0, ω, 0, -c; 0, -c, 0, ω, 0; 0, 0, -c, 0, ω]

/-- Unfolding identity for `refVerticalFluxJacobian`. -/
theorem refVerticalFluxJacobian_def (ω c : ℝ) :
    refVerticalFluxJacobian ω c =
      !![ω, 0, 0, 0, 0; 0, ω, 0, -c, 0; 0, 0, ω, 0, -c; 0, -c, 0, ω, 0; 0, 0, -c, 0, ω] := by rfl

private def perm5Vert : Fin 1 ⊕ Fin 4 ≃ Fin 5 :=
  ⟨Sum.elim ![0] ![1, 3, 2, 4], ![Sum.inl 0, Sum.inr 0, Sum.inr 2, Sum.inr 1, Sum.inr 3],
    fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- Characteristic polynomial of the 2-D reference vertical flux Jacobian `∂H/∂U`. -/
theorem refVerticalFluxJacobian_charpoly (ω c : ℝ) :
    (refVerticalFluxJacobian ω c).charpoly =
      (X - C ω) * (X - C (ω + c)) ^ 2 * (X - C (ω - c)) ^ 2 := by
  have hre : (refVerticalFluxJacobian ω c).reindex perm5Vert.symm perm5Vert.symm =
      Matrix.fromBlocks (!![ω]) 0 0
        (!![ω, -c, 0, 0; -c, ω, 0, 0; 0, 0, ω, -c; 0, 0, -c, ω]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [refVerticalFluxJacobian, perm5Vert, Matrix.fromBlocks]
  rw [← Matrix.charpoly_reindex perm5Vert.symm, hre, charpoly_fromBlocks_zero₂₁]
  have h1 : (!![ω] : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X - C ω := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply]
  have h4 : (!![ω, -c, 0, 0; -c, ω, 0, 0; 0, 0, ω, -c; 0, 0, -c, ω] :
        Matrix (Fin 4) (Fin 4) ℝ).charpoly = (X - C (ω + c)) ^ 2 * (X - C (ω - c)) ^ 2 := by
    rw [Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply, det_fin4]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      fin4_vec_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      sub_zero, zero_sub, map_neg, map_add, map_sub, map_zero]; ring
  rw [h1, h4]; ring

/-- Every real eigenvalue `λ` of `refVerticalFluxJacobian ω c` lies in `[ω - |c|, ω + |c|]`. -/
theorem refVerticalFluxJacobian_eigenvalue_bounds {ω c lam : ℝ}
    (hroot : (refVerticalFluxJacobian ω c).charpoly.IsRoot lam) :
    ω - |c| ≤ lam ∧ lam ≤ ω + |c| := by
  rw [Polynomial.IsRoot, refVerticalFluxJacobian_charpoly] at hroot
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero] at hroot
  rcases hroot with (rfl | ⟨rfl, _⟩) | ⟨rfl, _⟩
  · exact ⟨by linarith [abs_nonneg c], by linarith [abs_nonneg c]⟩
  · exact ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
  · exact ⟨by linarith [le_abs_self c], by linarith [neg_abs_le c]⟩

/-! ## Section 4: Magneto-Geostrophic Equilibrium -/

/-- Steady-state magneto-geostrophic equilibrium for 1-D MRSW: when `v_m = 0` and `h ≠ 0`, the
steady `h v_m`-momentum balance `((1/2) g h² - h b_m²)_y = -f h u_m - g h Z_y - b_m (h b_m)_y`
reduces (with the Godunov–Powell term canceling identically, in particular under `(h b_m)_y = 0`)
to `f u_m = -g (h_y + Z_y) + b_m (b_m)_y`. -/
theorem mrsw_magnetoGeostrophic_equilibrium {g f u_m y : ℝ} {h b_m Z : ℝ → ℝ}
    (hh : DifferentiableAt ℝ h y) (hb : DifferentiableAt ℝ b_m y) (hh_ne : h y ≠ 0)
    (hbal : deriv (fun x ↦ (1 / 2) * g * (h x) ^ 2 - h x * (b_m x) ^ 2) y =
        -f * h y * u_m - g * h y * deriv Z y - b_m y * deriv (fun x ↦ h x * b_m x) y) :
    f * u_m = -g * (deriv h y + deriv Z y) + b_m y * deriv b_m y := by
  have hd_hb : HasDerivAt (fun x ↦ h x * b_m x) (deriv h y * b_m y + h y * deriv b_m y) y :=
    hh.hasDerivAt.mul hb.hasDerivAt
  have hd_h2 : HasDerivAt (fun x ↦ (1 / 2) * g * (h x) ^ 2)
      ((1 / 2) * g * (2 * (h y) ^ 1 * deriv h y)) y := (hh.hasDerivAt.pow 2).const_mul ((1 / 2) * g)
  have hd_hb2 : HasDerivAt (fun x ↦ h x * (b_m x) ^ 2)
      (deriv h y * (b_m y) ^ 2 + h y * (2 * (b_m y) ^ 1 * deriv b_m y)) y :=
    hh.hasDerivAt.mul (hb.hasDerivAt.pow 2)
  have hd_lhs : HasDerivAt (fun x ↦ (1 / 2) * g * (h x) ^ 2 - h x * (b_m x) ^ 2)
      ((1 / 2) * g * (2 * (h y) ^ 1 * deriv h y) -
        (deriv h y * (b_m y) ^ 2 + h y * (2 * (b_m y) ^ 1 * deriv b_m y))) y :=
    HasDerivAt.sub hd_h2 hd_hb2
  rw [hd_lhs.deriv, hd_hb.deriv] at hbal
  have hmul : h y * (f * u_m - (-g * (deriv h y + deriv Z y) + b_m y * deriv b_m y)) = 0 := by
    nlinarith [hbal]
  linarith [(mul_eq_zero.mp hmul).resolve_left hh_ne]

end

end

end Papers.arxiv_2511_23153
