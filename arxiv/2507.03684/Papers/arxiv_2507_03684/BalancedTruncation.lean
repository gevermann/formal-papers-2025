module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heike Faßbender, Serkan Gugercin, and Till Peters, "Bilinear quadratic output systems and
balanced truncation", arXiv:2507.03684 (v1), https://arxiv.org/abs/2507.03684. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_03684.EnergyFunctionals

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Balanced Truncation of Bilinear Quadratic Output Systems

Formalization of the square-root balanced truncation algorithm (`\label{alg5}`, Algorithm 6.1) and
Hankel singular value monotonicity (`\label{rem:hsv}`, Remark 6.2) in Section 6
of Heike Faßbender, Serkan Gugercin, and Till Peters, *Bilinear quadratic output systems and
balanced truncation* (`arXiv:2507.03684v1`).

## Main declarations

- **Square-root balanced truncation (`\label{alg5}`, Algorithm 6.1) & HSV bounds**:
  `Papers.arxiv_2507_03684.btSigmaInvSqrt`, `Papers.arxiv_2507_03684.btLeftProj`,
  `Papers.arxiv_2507_03684.btLeftProjTranspose`,
  `Papers.arxiv_2507_03684.btRightProj`, `Papers.arxiv_2507_03684.btReducedA`,
  `Papers.arxiv_2507_03684.btReducedB`,
  `Papers.arxiv_2507_03684.btReducedC`, `Papers.arxiv_2507_03684.btReducedN`,
  `Papers.arxiv_2507_03684.btReducedM`,
  `Papers.arxiv_2507_03684.btLeftProjTranspose_mul_btRightProj`,
  `Papers.arxiv_2507_03684.isSymm_btReducedM`,
  `Papers.arxiv_2507_03684.bt_trunc_balancing`,
  `Papers.arxiv_2507_03684.bt_fullOrder_balancing`,
  `Papers.arxiv_2507_03684.exists_bt_fullSVD`,
  `Papers.arxiv_2507_03684.posSemidef_sub_of_lyapunov_standard_alt`,
  `Papers.arxiv_2507_03684.hankelSingularValues_mono`,
  `Papers.arxiv_2507_03684.hankelSingularValues_eq_fromCols_and_mono`.

## Source correspondence

Section 6 of `bqo_bt.tex` (`arXiv:2507.03684v1`): `\label{alg5}`
(Algorithm 6.1) and `\label{rem:hsv}` (Remark 6.2).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2507_03684
/-! ### 4. Square-Root Balanced Truncation (`BT_BQO`) -/
section BalancedTruncationAlgorithm
variable {n m p r : ℕ}
/-- Inverse square-root diagonal scaling matrix `Σ₁^{-1/2}` with entries `(√(σ₁ i))⁻¹`. -/
def btSigmaInvSqrt (σ₁ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (σ₁ i))⁻¹
/-- Definitional expansion of `Papers.arxiv_2507_03684.btSigmaInvSqrt`. -/
theorem btSigmaInvSqrt_def (σ₁ : Fin r → ℝ) :
    btSigmaInvSqrt σ₁ = Matrix.diagonal fun i ↦ (Real.sqrt (σ₁ i))⁻¹ := rfl
/-- Left balanced-truncation projection matrix `W = L Y₁ Σ₁^{-1/2}`. -/
def btLeftProj (L : Matrix (Fin n) (Fin n) ℝ) (Y₁ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin r → ℝ) : Matrix (Fin n) (Fin r) ℝ := L * Y₁ * btSigmaInvSqrt σ₁
/-- Definitional expansion of `Papers.arxiv_2507_03684.btLeftProj`. -/
theorem btLeftProj_def (L : Matrix (Fin n) (Fin n) ℝ) (Y₁ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin r → ℝ) : btLeftProj L Y₁ σ₁ = L * Y₁ * btSigmaInvSqrt σ₁ := rfl
/-- Transpose `Wᵀ = Σ₁^{-1/2} Y₁ᵀ Lᵀ` of `btLeftProj`. -/
def btLeftProjTranspose (L : Matrix (Fin n) (Fin n) ℝ) (Y₁ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin r → ℝ) : Matrix (Fin r) (Fin n) ℝ := btSigmaInvSqrt σ₁ * Y₁ᵀ * Lᵀ
@[simp, grind =]
theorem transpose_btLeftProj (L : Matrix (Fin n) (Fin n) ℝ) (Y₁ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin r → ℝ) : (btLeftProj L Y₁ σ₁)ᵀ = btLeftProjTranspose L Y₁ σ₁ := by
  simp only [btLeftProj, btLeftProjTranspose, btSigmaInvSqrt, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.mul_assoc]
/-- Right balanced-truncation projection matrix `V = U Z₁ Σ₁^{-1/2}`. -/
def btRightProj (U : Matrix (Fin n) (Fin n) ℝ) (Z₁ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin r → ℝ) : Matrix (Fin n) (Fin r) ℝ := U * Z₁ * btSigmaInvSqrt σ₁
/-- Definitional expansion of `Papers.arxiv_2507_03684.btRightProj`. -/
theorem btRightProj_def (U : Matrix (Fin n) (Fin n) ℝ) (Z₁ : Matrix (Fin n) (Fin r) ℝ)
    (σ₁ : Fin r → ℝ) : btRightProj U Z₁ σ₁ = U * Z₁ * btSigmaInvSqrt σ₁ := rfl
/-- Reduced state matrix `Â = Wᵀ A V`. -/
def btReducedA (W V : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := Wᵀ * A * V
/-- Reduced input matrix `B̂ = Wᵀ B`. -/
def btReducedB (W : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin r) (Fin m) ℝ := Wᵀ * B
/-- Reduced linear output matrix `Ĉ = C V`. -/
def btReducedC (C : Matrix (Fin p) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin p) (Fin r) ℝ := C * V
/-- Reduced bilinear matrices `N̂ₖ = Wᵀ Nₖ V`. -/
def btReducedN (W V : Matrix (Fin n) (Fin r) ℝ) (N : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Fin m → Matrix (Fin r) (Fin r) ℝ := fun k ↦ Wᵀ * N k * V
/-- Reduced quadratic output matrices `M̂ⱼ = Vᵀ Mⱼ V`. -/
def btReducedM (V : Matrix (Fin n) (Fin r) ℝ) (M : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Fin p → Matrix (Fin r) (Fin r) ℝ := fun j ↦ Vᵀ * M j * V
/-- Symmetry preservation of reduced quadratic output matrices `M̂ⱼ = Vᵀ Mⱼ V`. -/
theorem isSymm_btReducedM (V : Matrix (Fin n) (Fin r) ℝ) {M : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ j, (M j).IsSymm) (j : Fin p) : (btReducedM V M j).IsSymm := by
  rw [Matrix.IsSymm, btReducedM, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hM j).eq, Matrix.mul_assoc]
private lemma submatrix_orth_diag_orth (hr : r ≤ n) {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin n → ℝ) : (P.submatrix id (Fin.castLE hr))ᵀ * (P * Matrix.diagonal d * Qᵀ) *
      (Q.submatrix id (Fin.castLE hr)) = Matrix.diagonal (d ∘ Fin.castLE hr) := by
  have hPL : (P.submatrix id (Fin.castLE hr))ᵀ * P =
      Matrix.of fun (i : Fin r) (j : Fin n) ↦ if Fin.castLE hr i = j then (1 : ℝ) else 0 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hP) _) j
  have hQR : Qᵀ * (Q.submatrix id (Fin.castLE hr)) =
      Matrix.of fun (i : Fin n) (j : Fin r) ↦ if i = Fin.castLE hr j then (1 : ℝ) else 0 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ) i) _
  rw [show (P.submatrix id (Fin.castLE hr))ᵀ * (P * Matrix.diagonal d * Qᵀ) *
      (Q.submatrix id (Fin.castLE hr)) = ((P.submatrix id (Fin.castLE hr))ᵀ * P) *
      Matrix.diagonal d * (Qᵀ * (Q.submatrix id (Fin.castLE hr))) from by
        simp only [Matrix.mul_assoc], hPL, hQR]
  ext i k; rw [Matrix.mul_apply]
  have hrow : ∀ j : Fin n, ((Matrix.of fun (a : Fin r) (b : Fin n) ↦
        if Fin.castLE hr a = b then (1 : ℝ) else 0) * Matrix.diagonal d) i j =
      if Fin.castLE hr i = j then d (Fin.castLE hr i) else 0 := fun j ↦ by
    rw [Matrix.mul_apply]; simp only [Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rw [Finset.sum_eq_single (Fin.castLE hr i)] <;> simp_all
    · exact Finset.sum_eq_zero fun b _ ↦ by
        by_cases h1 : Fin.castLE hr i = b <;> [subst h1; simp [h1]]; simp [h]
  simp_rw [hrow, Matrix.of_apply]; rw [Finset.sum_eq_single (Fin.castLE hr i)]
  · simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply, Function.comp_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceIte, ite_eq_right_iff]
      exact fun h ↦ absurd (Fin.castLE_injective hr h) hik
  · exact fun b _ hb ↦ by simp [hb.symm]
  · exact fun hb ↦ absurd (Finset.mem_univ _) hb
private lemma invSqrt_diag_sandwich {d c : Fin r → ℝ} (hd : ∀ i, 0 < d i) :
    btSigmaInvSqrt d * Matrix.diagonal (fun i ↦ d i * c i) * btSigmaInvSqrt d =
      Matrix.diagonal c := by
  ext i j; simp only [btSigmaInvSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    calc (Real.sqrt (d i))⁻¹ * (d i * c i) * (Real.sqrt (d i))⁻¹
        = (d i * c i) / (Real.sqrt (d i) * Real.sqrt (d i)) := by ring
      _ = (d i * c i) / d i := by rw [Real.mul_self_sqrt (hd i).le]
      _ = c i := mul_div_cancel_left₀ _ (hd i).ne'
  · simp
/-- Biorthogonality `Wᵀ V = I_r` of the square-root balanced-truncation projectors. -/
theorem btLeftProjTranspose_mul_btRightProj (hr : r ≤ n) {U L Z Y : Matrix (Fin n) (Fin n) ℝ}
    {σ : Fin n → ℝ} (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hSVD : Uᵀ * L = Z * Matrix.diagonal σ * Yᵀ)
    (hσ : ∀ i : Fin r, 0 < σ (Fin.castLE hr i)) :
    (btLeftProj L (Y.submatrix id (Fin.castLE hr)) (σ ∘ Fin.castLE hr))ᵀ *
        btRightProj U (Z.submatrix id (Fin.castLE hr)) (σ ∘ Fin.castLE hr) = 1 := by
  let Z₁ := Z.submatrix id (Fin.castLE hr); let Y₁ := Y.submatrix id (Fin.castLE hr)
  let σ₁ := σ ∘ Fin.castLE hr
  have hLTU : Lᵀ * U = Y * Matrix.diagonal σ * Zᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hSVD
  calc (btLeftProj L Y₁ σ₁)ᵀ * btRightProj U Z₁ σ₁
      = btSigmaInvSqrt σ₁ * (Y₁ᵀ * (Lᵀ * U) * Z₁) * btSigmaInvSqrt σ₁ := by
        rw [transpose_btLeftProj, btLeftProjTranspose, btRightProj_def]
        simp only [Matrix.mul_assoc]
    _ = btSigmaInvSqrt σ₁ * Matrix.diagonal (fun i ↦ σ₁ i * 1) * btSigmaInvSqrt σ₁ := by
        rw [hLTU, submatrix_orth_diag_orth hr hY hZ σ]; congr 2; ext i j
        simp [Matrix.diagonal_apply, σ₁]
    _ = 1 := by rw [invSqrt_diag_sandwich (d := σ₁) (c := fun _ ↦ 1) hσ]; simp
private lemma gram_svd_sandwich {A Z Y : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = Z * Matrix.diagonal σ * Yᵀ) :
    A * Aᵀ = Z * Matrix.diagonal (fun i ↦ σ i ^ 2) * Zᵀ := by
  have hAT : Aᵀ = Y * Matrix.diagonal σ * Zᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hA
  calc A * Aᵀ = (Z * Matrix.diagonal σ * Yᵀ) * (Y * Matrix.diagonal σ * Zᵀ) := by
        conv_lhs => arg 1; rw [hA]
        rw [hAT]
    _ = Z * Matrix.diagonal σ * (Yᵀ * Y) * Matrix.diagonal σ * Zᵀ := by simp only [Matrix.mul_assoc]
    _ = Z * Matrix.diagonal (fun i ↦ σ i ^ 2) * Zᵀ := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hY, Matrix.mul_one]
        simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 3; ext i; exact (sq (σ i)).symm
/-- Truncated-order simultaneous diagonalization `Wᵀ (U Uᵀ) W = Σ₁` and `Vᵀ (L Lᵀ) V = Σ₁`. -/
theorem bt_trunc_balancing (hr : r ≤ n) {U L Z Y : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hSVD : Uᵀ * L = Z * Matrix.diagonal σ * Yᵀ) (hσ : ∀ i : Fin r, 0 < σ (Fin.castLE hr i)) :
    let Y₁ := Y.submatrix id (Fin.castLE hr)
    let Z₁ := Z.submatrix id (Fin.castLE hr)
    let σ₁ := σ ∘ Fin.castLE hr
    (btLeftProj L Y₁ σ₁)ᵀ * (U * Uᵀ) * btLeftProj L Y₁ σ₁ = Matrix.diagonal σ₁ ∧
      (btRightProj U Z₁ σ₁)ᵀ * (L * Lᵀ) * btRightProj U Z₁ σ₁ = Matrix.diagonal σ₁ := by
  dsimp only
  let Z₁ := Z.submatrix id (Fin.castLE hr); let Y₁ := Y.submatrix id (Fin.castLE hr)
  let σ₁ := σ ∘ Fin.castLE hr
  have hLTU : Lᵀ * U = Y * Matrix.diagonal σ * Zᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using congrArg Matrix.transpose hSVD
  have hgramY : Lᵀ * (U * Uᵀ) * L = Y * Matrix.diagonal (fun i ↦ σ i ^ 2) * Yᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      gram_svd_sandwich hZ hLTU
  have hgramZ : Uᵀ * (L * Lᵀ) * U = Z * Matrix.diagonal (fun i ↦ σ i ^ 2) * Zᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      gram_svd_sandwich hY hSVD
  refine ⟨?_, ?_⟩
  · calc (btLeftProj L Y₁ σ₁)ᵀ * (U * Uᵀ) * btLeftProj L Y₁ σ₁
        = btSigmaInvSqrt σ₁ * (Y₁ᵀ * (Lᵀ * (U * Uᵀ) * L) * Y₁) * btSigmaInvSqrt σ₁ := by
          rw [transpose_btLeftProj, btLeftProjTranspose, btLeftProj_def]
          simp only [Matrix.mul_assoc]
      _ = btSigmaInvSqrt σ₁ * Matrix.diagonal (fun i ↦ σ₁ i * σ₁ i) * btSigmaInvSqrt σ₁ := by
          rw [hgramY, submatrix_orth_diag_orth hr hY hY (fun i ↦ σ i ^ 2)]
          congr 2; ext i j; simp [Matrix.diagonal_apply, sq, σ₁]
      _ = Matrix.diagonal σ₁ := invSqrt_diag_sandwich hσ
  · calc (btRightProj U Z₁ σ₁)ᵀ * (L * Lᵀ) * btRightProj U Z₁ σ₁
        = btSigmaInvSqrt σ₁ * (Z₁ᵀ * (Uᵀ * (L * Lᵀ) * U) * Z₁) * btSigmaInvSqrt σ₁ := by
          rw [btRightProj_def, Matrix.transpose_mul, Matrix.transpose_mul, btSigmaInvSqrt,
            Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
      _ = btSigmaInvSqrt σ₁ * Matrix.diagonal (fun i ↦ σ₁ i * σ₁ i) * btSigmaInvSqrt σ₁ := by
          rw [hgramZ, submatrix_orth_diag_orth hr hZ hZ (fun i ↦ σ i ^ 2)]
          congr 2; ext i j; simp [Matrix.diagonal_apply, sq, σ₁]
      _ = Matrix.diagonal σ₁ := invSqrt_diag_sandwich hσ
/-- Full-order balancing (`r = n`): `Wᵀ V = Iₙ`, `Wᵀ P W = Σ`, and `Vᵀ Q V = Σ`. -/
theorem bt_fullOrder_balancing {P Q U L Z Y : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hP : P = U * Uᵀ) (hQ : Q = L * Lᵀ) (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hY : Y ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hSVD : Uᵀ * L = Z * Matrix.diagonal σ * Yᵀ)
    (hσ : ∀ i : Fin n, 0 < σ i) :
    (btLeftProj L Y σ)ᵀ * btRightProj U Z σ = 1 ∧
      (btLeftProj L Y σ)ᵀ * P * btLeftProj L Y σ = Matrix.diagonal σ ∧
      (btRightProj U Z σ)ᵀ * Q * btRightProj U Z σ = Matrix.diagonal σ := by
  have hsub : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.submatrix id (Fin.castLE le_rfl) = M :=
    fun _ ↦ by ext i j; rfl
  have hbio := btLeftProjTranspose_mul_btRightProj le_rfl hZ hY hSVD hσ
  have hbal := bt_trunc_balancing le_rfl hZ hY hSVD hσ
  rw [hsub Y, hsub Z, show σ ∘ Fin.castLE le_rfl = σ from funext fun _ ↦ rfl] at hbio hbal
  exact ⟨hbio, hP ▸ hbal.1, hQ ▸ hbal.2⟩
/-- Existence of an ordered orthogonal singular value decomposition `Uᵀ L = Z Σ Yᵀ`. -/
theorem exists_bt_fullSVD (U L : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (Z Y : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ),
      Z ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ Y ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧ Uᵀ * L = Z * Matrix.diagonal σ * Yᵀ := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (Uᵀ * L)
  let e : Fin n ≃ Fin (min n n) := finCongr (min_self n).symm
  refine ⟨D.U, D.V, D.s ∘ e, hD.1, hD.2.1, fun i ↦ hD.2.2.1 (e i),
    fun _ _ hij ↦ hD.2.2.2.1 hij, ?_⟩
  rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, show D.sigmaMatrix = Matrix.diagonal (D.s ∘ e) by
    ext i j
    simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, Function.comp_apply]
    split_ifs with h1 h2 h2
    · exact congrArg D.s (Fin.ext rfl)
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · rfl]
end BalancedTruncationAlgorithm
/-! ### 5. Hankel Singular Value Comparison -/
section HankelSingularValues
/-- For Hurwitz-stable `A` and positive semidefinite `Q_S`, if `Q_S` solves the standard
observability Lyapunov equation and `Q_A` solves the alternative observability Lyapunov equation,
then `Q_S - Q_A` is positive semidefinite. -/
theorem posSemidef_sub_of_lyapunov_standard_alt {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A P Q_S Q_A : Matrix n n ℝ} {C : Matrix p n ℝ}
    {N : m → Matrix n n ℝ} {M : p → Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hQS_psd : Q_S.PosSemidef)
    (hQS : Aᵀ * Q_S + Q_S * A + (∑ k : m, (N k)ᵀ * Q_S * N k) +
      (∑ j : p, M j * P * M j) + Cᵀ * C = 0)
    (hQA : Aᵀ * Q_A + Q_A * A + (∑ j : p, M j * P * M j) + Cᵀ * C = 0) :
    (Q_S - Q_A).PosSemidef := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hQS_psd
  have hRT : Q_S = Rᵀ * R := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR
  let B_k : m → Matrix n n ℝ := fun k ↦ (R * N k)ᵀ
  let X : m → Matrix n n ℝ := fun k ↦ Matrix.infiniteControllabilityGramian Aᵀ (B_k k)
  have hX_lyap : ∀ k : m, Aᵀ * X k + X k * A = -((N k)ᵀ * Q_S * N k) := fun k ↦ by
    have h := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (B_k k)
    rw [Matrix.transpose_transpose] at h
    rwa [show B_k k * (B_k k)ᵀ = (N k)ᵀ * Q_S * N k by
      simp only [B_k, Matrix.transpose_transpose, Matrix.transpose_mul, hRT, Matrix.mul_assoc]] at h
  have hsum_lyap : Aᵀ * (∑ k : m, X k) + (∑ k : m, X k) * A =
      Aᵀ * (Q_S - Q_A) + (Q_S - Q_A) * A := by
    have h1 : Aᵀ * Q_S + Q_S * A =
        -(∑ k : m, (N k)ᵀ * Q_S * N k) - ((∑ j : p, M j * P * M j) + Cᵀ * C) :=
      eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (by rw [← hQS]; abel))
    have h2 : Aᵀ * Q_A + Q_A * A = -((∑ j : p, M j * P * M j) + Cᵀ * C) :=
      eq_neg_of_add_eq_zero_left (by rw [← hQA]; abel)
    have hdiff : Aᵀ * (Q_S - Q_A) + (Q_S - Q_A) * A = -(∑ k : m, (N k)ᵀ * Q_S * N k) := by
      calc Aᵀ * (Q_S - Q_A) + (Q_S - Q_A) * A
          = (Aᵀ * Q_S + Q_S * A) - (Aᵀ * Q_A + Q_A * A) := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = -(∑ k : m, (N k)ᵀ * Q_S * N k) := by rw [h1, h2]; abel
    rw [hdiff, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hX_lyap k
  have hdiff_eq : Q_S - Q_A = ∑ k : m, X k :=
    (hA.transpose.eq_of_mul_add_mul_transpose_eq
      (by simpa only [Matrix.transpose_transpose] using hsum_lyap)).symm
  rw [hdiff_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Matrix.transpose_infiniteControllabilityGramian Aᵀ (B_k k)
  · simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa only [star_trivial] using
        (Matrix.posSemidef_infiniteControllabilityGramian Aᵀ (B_k k)).dotProduct_mulVec_nonneg v
private lemma singularValues_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    (Mᵀ).toEuclideanLin.singularValues = M.toEuclideanLin.singularValues := by
  conv_lhs => rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
private lemma singularValues_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) (i : ℕ) :
    (Xᵀ * X).toEuclideanLin.singularValues i = X.toEuclideanLin.singularValues i ^ 2 := by
  classical
  let T := X.toEuclideanLin; let S := (Xᵀ * X).toEuclideanLin
  have hS_eq : S = LinearMap.adjoint T ∘ₗ T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa only [S, T, Matrix.toEuclideanLin] using (Matrix.toLpLin_mul_same (p := 2) Xᵀ X)
  rcases lt_or_ge i (Fintype.card n) with hi | hi
  · let b := T.rightSingularBasis
    let i' : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
      ⟨i, (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)).symm ▸ hi⟩
    have hS_adj : LinearMap.adjoint S = S := by
      rw [hS_eq, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    let μ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) → ℝ :=
      fun k ↦ (T.singularValues k ^ 2) ^ 2
    have h_eig : ∀ k, (LinearMap.adjoint S ∘ₗ S) (b k) = (μ k : ℝ) • b k := fun k ↦ by
      dsimp only [μ]; rw [hS_adj, LinearMap.comp_apply, hS_eq,
        T.adjoint_comp_self_rightSingularBasis k, map_smul,
        T.adjoint_comp_self_rightSingularBasis k, smul_smul, ← sq]; rfl
    have hsq := S.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
      (fun _ _ hjk ↦ pow_le_pow_left₀ (sq_nonneg _) (T.sq_singularValues_antitone hjk) 2) h_eig i'
    simpa only [i', Fin.val_mk, μ] using
      (sq_eq_sq₀ (S.singularValues_nonneg i) (sq_nonneg _)).mp hsq
  · rw [S.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace]),
      T.singularValues_of_finrank_le (by rwa [finrank_euclideanSpace]), sq, mul_zero]
/-- Hankel singular value monotonicity: if `Q_A = L_A L_Aᵀ`, `Q_S = L_S L_Sᵀ`, and `Q_S - Q_A`
is positive semidefinite, then `σᵢ(Uᵀ L_A) ≤ σᵢ(Uᵀ L_S)` for all `i : ℕ`. -/
theorem hankelSingularValues_mono {n k₀ k₁ k₂ : Type*} [Fintype n] [Fintype k₀] [Fintype k₁]
    [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (U : Matrix n k₀ ℝ) {L_A : Matrix n k₁ ℝ} {L_S : Matrix n k₂ ℝ} {Q_A Q_S : Matrix n n ℝ}
    (hQA : Q_A = L_A * L_Aᵀ) (hQS : Q_S = L_S * L_Sᵀ) (hPSD : (Q_S - Q_A).PosSemidef) (i : ℕ) :
    (Uᵀ * L_A).toEuclideanLin.singularValues i ≤ (Uᵀ * L_S).toEuclideanLin.singularValues i := by
  classical
  let X_A : Matrix k₁ k₀ ℝ := L_Aᵀ * U; let X_S : Matrix k₂ k₀ ℝ := L_Sᵀ * U
  let B : Matrix k₀ k₀ ℝ := Uᵀ * Q_S * U
  have hB_eq : B = X_Sᵀ * X_S := by
    simp only [B, X_S, Matrix.transpose_mul, Matrix.transpose_transpose, hQS, Matrix.mul_assoc]
  have hB_psd : B.PosSemidef := by
    rw [hB_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self X_S
  have hbound := Matrix.singularValues_toEuclideanLin_le_of_norm_sq_le_re_inner (A := X_A) (B := B)
    zero_le_one hB_psd (fun x ↦ by
      have hsub_nn : 0 ≤ ⟪(Uᵀ * (Q_S - Q_A) * U).toEuclideanLin x, x⟫_ℝ := by
        have hsub_psd : (Uᵀ * (Q_S - Q_A) * U).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.transpose_transpose] using hPSD.mul_mul_conjTranspose_same Uᵀ
        rw [real_inner_comm]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, star_trivial, dotProduct, mul_comm] using
            hsub_psd.dotProduct_mulVec_nonneg x.ofLp
      rw [show Uᵀ * (Q_S - Q_A) * U = B - X_Aᵀ * X_A by
          rw [show X_Aᵀ * X_A = Uᵀ * Q_A * U by
            simp only [X_A, Matrix.transpose_mul, Matrix.transpose_transpose, hQA,
              Matrix.mul_assoc]]
          dsimp [B]; rw [Matrix.mul_sub, Matrix.sub_mul],
        map_sub, LinearMap.sub_apply, inner_sub_left, sub_nonneg] at hsub_nn
      rw [show ‖X_A.toEuclideanLin x‖ ^ 2 = ⟪(X_Aᵀ * X_A).toEuclideanLin x, x⟫_ℝ by
        rw [real_inner_comm]; exact (Matrix.inner_transpose_mul_self_toEuclideanLin X_A x).symm,
        one_mul, RCLike.re_to_real]
      exact hsub_nn) i
  rw [Real.sqrt_one, one_mul, hB_eq, singularValues_transpose_mul_self X_S i,
    Real.sqrt_sq (X_S.toEuclideanLin.singularValues_nonneg i)] at hbound
  rw [show (Uᵀ * L_A).toEuclideanLin.singularValues = X_A.toEuclideanLin.singularValues by
      rw [← singularValues_transpose (Uᵀ * L_A)]; simp [X_A],
    show (Uᵀ * L_S).toEuclideanLin.singularValues = X_S.toEuclideanLin.singularValues by
      rw [← singularValues_transpose (Uᵀ * L_S)]; simp [X_S]]
  exact hbound
/-- Block-matrix Hankel singular value identity and domination when
`Q_S = Q_A + L_tilde L_tildeᵀ`. -/
theorem hankelSingularValues_eq_fromCols_and_mono {n k₀ k₁ k₂ k₃ : Type*} [Fintype n]
    [Fintype k₀] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    [Fintype k₃] [DecidableEq k₃]
    (U : Matrix n k₀ ℝ) {L_A : Matrix n k₁ ℝ} {L_S : Matrix n k₂ ℝ} {L_tilde : Matrix n k₃ ℝ}
    {Q_A Q_S : Matrix n n ℝ} (hQA : Q_A = L_A * L_Aᵀ) (hQS : Q_S = L_S * L_Sᵀ)
    (hdecomp : Q_S = Q_A + L_tilde * L_tildeᵀ) (i : ℕ) :
    (Uᵀ * L_S).toEuclideanLin.singularValues i =
        (Matrix.fromCols (Uᵀ * L_A) (Uᵀ * L_tilde)).toEuclideanLin.singularValues i ∧
      (Uᵀ * L_A).toEuclideanLin.singularValues i ≤
        (Matrix.fromCols (Uᵀ * L_A) (Uᵀ * L_tilde)).toEuclideanLin.singularValues i := by
  classical
  let M : Matrix k₀ (k₁ ⊕ k₃) ℝ := Matrix.fromCols (Uᵀ * L_A) (Uᵀ * L_tilde)
  have hgram : Mᵀᵀ * Mᵀ = (L_Sᵀ * U)ᵀ * (L_Sᵀ * U) := by
    rw [Matrix.transpose_transpose, show M * Mᵀ = Uᵀ * Q_S * U by
        rw [show M * Mᵀ = (Uᵀ * L_A) * (Uᵀ * L_A)ᵀ + (Uᵀ * L_tilde) * (Uᵀ * L_tilde)ᵀ by
            ext a b; simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
              Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr],
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          show (Uᵀ * L_A) * (L_Aᵀ * U) + (Uᵀ * L_tilde) * (L_tildeᵀ * U) =
            Uᵀ * (L_A * L_Aᵀ + L_tilde * L_tildeᵀ) * U by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc], ← hQA, ← hdecomp], hQS]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h_eq : (Uᵀ * L_S).toEuclideanLin.singularValues i = M.toEuclideanLin.singularValues i := by
    rw [← singularValues_transpose (Uᵀ * L_S), ← singularValues_transpose M]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrArg DFunLike.coe (LinearMap.singularValues_eq_of_norm_apply_eq
      (fun x ↦ Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq hgram x)).symm) i
  have hPSD : (Q_S - Q_A).PosSemidef := by
    rw [sub_eq_iff_eq_add'.mpr hdecomp,
      show L_tilde * L_tildeᵀ = (L_tildeᵀ)ᴴ * L_tildeᵀ from by simp]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨h_eq, h_eq ▸ hankelSingularValues_mono U hQA hQS hPSD i⟩
end HankelSingularValues
end Papers.arxiv_2507_03684
