module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04989.KrylovAlgorithms
public import Papers.arxiv_2504_04989.Projections
public import Papers.arxiv_2504_04989.SpectralPositivity

/-!
# Spectral-Norm and Frobenius-Norm Error Bounds for Randomized Block Krylov T-SVD

Formalizes the deterministic spectral-norm and Frobenius-norm approximation error bounds for the
randomized block Krylov T-SVD algorithm (Algorithm 5 ) of `arXiv:2504.04989` on the
canonical `PaperLib.NumericalAnalysis.LinearAlgebra.TProduct` carriers under standard Lean
axioms:

1. **Spectral-norm error bounds (Theorem 12 , Equations `(8)`--`(11)` ,
   , , , Theorem 13)**:
   `tSpectralNorm_sub_proj_tMul_pow_le`, `tSpectralNorm_sub_proj_tMul_le`,
   `tSpectralNorm_sub_proj_tMul_le_of_isTOrthogonal`,
   `IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le`, `blockKrylovSingularBlock`,
   `blockKrylovSingularBlock_def`, `tPow_tMul_tTranspose_tMul_eq_of_isFullTSVD`,
   `blockKrylovZ_eq_of_isFullTSVD`, `blockKrylovZ_factorization`,
   `tSpectralNorm_sub_proj_tMul_le_tSigmaMax`,
   `tSpectralNorm_sub_proj_tMul_le_tSigmaMax_of_isTOrthogonal`,
   `IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le_tSigmaMax`.
2. **Frobenius-norm error bounds (Lemma 15 , Eq. `(13)` ,
   Theorem 16)**:
   `takeLateral_tMul_tTranspose_tMul_eq_truncTSVD`,
   `sub_takeLateral_tMul_tTranspose_tMul_eq_sub_tMul_truncTSVD`,
   `IsBlockKrylovOutput.sub_uHat_proj_eq_sub_blockKrylovApprox`,
   `tFrobNormSq_sub_tMul_truncTSVD_le`, `isLeast_subspace_truncTSVD`,
   `tFrobNormSq_sub_uHat_trunc_le`, `IsBlockKrylovOutput.tFrobNormSq_sub_blockKrylovApprox_le`,
   `IsBlockKrylovOutput.tFrobNormSq_sub_uHat_proj_le`.
3. **Non-degenerate `3 × 3 × 3` joint intended-domain witness**:
   `witnessTensor3x3x3_joint_satisfaction`.

## Main declarations

- `tSpectralNorm_sub_proj_tMul_pow_le`, `tSpectralNorm_sub_proj_tMul_le`,
  `IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le`
- `blockKrylovSingularBlock`, `tPow_tMul_tTranspose_tMul_eq_of_isFullTSVD`,
  `blockKrylovZ_eq_of_isFullTSVD`, `blockKrylovZ_factorization`,
  `tSpectralNorm_sub_proj_tMul_le_tSigmaMax`,
  `IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le_tSigmaMax`
- `takeLateral_tMul_tTranspose_tMul_eq_truncTSVD`,
  `sub_takeLateral_tMul_tTranspose_tMul_eq_sub_tMul_truncTSVD`,
  `IsBlockKrylovOutput.sub_uHat_proj_eq_sub_blockKrylovApprox`,
  `tFrobNormSq_sub_tMul_truncTSVD_le`, `isLeast_subspace_truncTSVD`,
  `tFrobNormSq_sub_uHat_trunc_le`, `IsBlockKrylovOutput.tFrobNormSq_sub_blockKrylovApprox_le`,
  `IsBlockKrylovOutput.tFrobNormSq_sub_uHat_proj_le`
- `witnessTensor3x3x3_joint_satisfaction`

## Source correspondence

- `elsarticle-template-num.tex`:
  - Section 4, Theorem 12 (, lines 610--669):
    `tSpectralNorm_sub_proj_tMul_pow_le`, `tSpectralNorm_sub_proj_tMul_le`,
    `tSpectralNorm_sub_proj_tMul_le_of_isTOrthogonal`,
    `IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le`.
  - Section 4, Equations `(8)`--`(11)` (, , ,
    , lines 670--730) and Theorem 13 (lines 731--749):
    `blockKrylovSingularBlock`, `tPow_tMul_tTranspose_tMul_eq_of_isFullTSVD`,
    `blockKrylovZ_eq_of_isFullTSVD`, `blockKrylovZ_factorization`,
    `tSpectralNorm_sub_proj_tMul_le_tSigmaMax`,
    `tSpectralNorm_sub_proj_tMul_le_tSigmaMax_of_isTOrthogonal`,
    `IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le_tSigmaMax`.
  - Section 4, Lemma 15 (, lines 773--789), Equation `(13)` (,
    lines 790--794), and Theorem 16 (lines 796--811):
    `takeLateral_tMul_tTranspose_tMul_eq_truncTSVD`,
    `sub_takeLateral_tMul_tTranspose_tMul_eq_sub_tMul_truncTSVD`,
    `IsBlockKrylovOutput.sub_uHat_proj_eq_sub_blockKrylovApprox`,
    `tFrobNormSq_sub_tMul_truncTSVD_le`, `isLeast_subspace_truncTSVD`,
    `tFrobNormSq_sub_uHat_trunc_le`, `IsBlockKrylovOutput.tFrobNormSq_sub_blockKrylovApprox_le`,
    `IsBlockKrylovOutput.tFrobNormSq_sub_uHat_proj_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

/-!
### 1. Spectral-Norm Error Bounds (Theorem 12, Equations `(8)`--`(11)`, and Theorem 13)
-/

private lemma isTSymmetric_tPow {n n₃ : ℕ} [NeZero n₃] {R : Type*} [CommSemiring R]
    {G : Fin n₃ → Matrix (Fin n) (Fin n) R} (hG : Matrix.IsTSymmetric G) (k : ℕ) :
    Matrix.IsTSymmetric (tPow G k) := by
  induction k with
  | zero => simp [Matrix.isTSymmetric_iff]
  | succ k ih =>
    rw [Matrix.isTSymmetric_iff, tPow_succ, Matrix.tTranspose_tMul,
      Matrix.isTSymmetric_iff.mp ih, Matrix.isTSymmetric_iff.mp hG]
    exact (tPow_succ' G k).symm.trans (tPow_succ G k)

private lemma odd_gram_tMul_self_tTranspose {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {P : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ} (hP : Matrix.IsTSymmetric P)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (k : ℕ) :
    Matrix.tMul (Matrix.tMul (Matrix.tMul P (tPow (Matrix.tMul X (Matrix.tTranspose X)) k)) X)
        (Matrix.tTranspose
          (Matrix.tMul (Matrix.tMul P (tPow (Matrix.tMul X (Matrix.tTranspose X)) k)) X)) =
      Matrix.tMul (Matrix.tMul P (tPow (Matrix.tMul X (Matrix.tTranspose X)) (2 * k + 1))) P := by
  set G : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.tMul X (Matrix.tTranspose X)
  have hG : Matrix.IsTSymmetric G := by
    rw [Matrix.isTSymmetric_iff, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose]
  have hGk : Matrix.tTranspose (tPow G k) = tPow G k :=
    Matrix.isTSymmetric_iff.mp (isTSymmetric_tPow hG k)
  rw [Matrix.tTranspose_tMul, Matrix.tTranspose_tMul, hGk, Matrix.isTSymmetric_iff.mp hP]
  calc
    Matrix.tMul (Matrix.tMul (Matrix.tMul P (tPow G k)) X)
        (Matrix.tMul (Matrix.tTranspose X) (Matrix.tMul (tPow G k) P)) =
      Matrix.tMul P
        (Matrix.tMul
          (Matrix.tMul (tPow G k) (Matrix.tMul (Matrix.tMul X (Matrix.tTranspose X)) (tPow G k)))
          P) := by
      simp only [Matrix.tMul_assoc]
    _ = Matrix.tMul (Matrix.tMul P (tPow G (2 * k + 1))) P := by
      have hpow : Matrix.tMul (tPow G k) (Matrix.tMul G (tPow G k)) = tPow G (2 * k + 1) := by
        rw [← tPow_succ', ← tPow_add]
        congr 1
        omega
      change Matrix.tMul P (Matrix.tMul (Matrix.tMul (tPow G k) (Matrix.tMul G (tPow G k))) P) = _
      rw [hpow, Matrix.tMul_assoc]

/-- **Theorem 12 (, power form)**: for any tensor `Q` with t-orthonormal lateral
slices and any `q ∈ ℕ`, `‖(I - Q * Qᵀ) * X‖₂^{2q+1} ≤ ‖(I - Q * Qᵀ) * blockKrylovZ X q‖₂`. -/
theorem tSpectralNorm_sub_proj_tMul_pow_le {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (q : ℕ) :
    tSpectralNorm
        (Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q)) X) ^
          (2 * q + 1) ≤
      tSpectralNorm
        (Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q))
          (blockKrylovZ X q)) := by
  set P_k : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.tMul Q (Matrix.tTranspose Q)
  set P : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.tIdentity (Fin n₁) n₃ ℝ - P_k
  set G : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.tMul X (Matrix.tTranspose X)
  have hPk : IsTOrthogonalProjection P_k := isTOrthogonalProjection_tMul_tTranspose hQ
  have hP : IsTOrthogonalProjection P := hPk.tIdentity_sub
  set W : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.tMul (Matrix.tMul P (tPow G q)) X
  have hlem9 : tSpectralNorm (Matrix.tMul P X) ≤ tSpectralNorm W ^ ((1 : ℝ) / (2 * q + 1)) :=
    tSpectralNorm_tMul_le_pow hP X q
  have h2q1_pos : (0 : ℝ) < 2 * q + 1 := by positivity
  have hpow1 : tSpectralNorm (Matrix.tMul P X) ^ (2 * q + 1) ≤ tSpectralNorm W := by
    have h1 := pow_le_pow_left₀ (tSpectralNorm_nonneg _) hlem9 (2 * q + 1)
    rw [← Real.rpow_natCast (tSpectralNorm W ^ _), ← Real.rpow_mul (tSpectralNorm_nonneg W),
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_div,
      inv_mul_cancel₀ h2q1_pos.ne', Real.rpow_one] at h1
    exact h1
  have hpow2 : tSpectralNorm (Matrix.tMul P X) ^ (2 * (2 * q + 1)) ≤ tSpectralNorm W ^ 2 := by
    rw [mul_comm 2 (2 * q + 1), pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (tSpectralNorm_nonneg _) _) hpow1 2
  have hW_sq : tSpectralNorm W ^ 2 =
      tSpectralNorm (Matrix.tMul (Matrix.tMul P (tPow G (2 * q + 1))) P) := by
    rw [tSpectralNorm_sq_eq_tMul_tTranspose_self W]
    dsimp only [W, G]
    exact congrArg tSpectralNorm (odd_gram_tMul_self_tTranspose hP.isTSymmetric X q)
  let A : Fin (q + 1) → Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ :=
    fun i ↦ Matrix.tMul (Matrix.tMul P (tPow G (2 * i.1 + 1))) P
  have hA_psd : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))), Matrix.IsTPSD (A i) := by
    intro i _
    have hbase : Matrix.IsTPSD (tPow G (2 * i.1 + 1)) :=
      isTPSD_tPow (isTPSD_tMul_tTranspose X) (2 * i.1 + 1)
    have hcong := isTPSD_conj_tTranspose_tMul hbase P
    rwa [Matrix.isTSymmetric_iff.mp hP.isTSymmetric] at hcong
  have hloewner : tSpectralNorm (A ⟨q, Nat.lt_succ_self q⟩) ≤
      tSpectralNorm (∑ i : Fin (q + 1), A i) :=
    tSpectralNorm_le_sum_of_isTPSD hA_psd (Finset.mem_univ _)
  have hsum_eq : (∑ i : Fin (q + 1), A i) =
      Matrix.tMul (Matrix.tMul P (blockKrylovZ X q))
        (Matrix.tTranspose (Matrix.tMul P (blockKrylovZ X q))) := by
    rw [blockKrylovZ_def, tMul_hCatFamily, tMul_hCatFamily_tTranspose_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.tMul_assoc P]
    exact (odd_gram_tMul_self_tTranspose hP.isTSymmetric X i.1).symm
  have hZ_sq : tSpectralNorm (∑ i : Fin (q + 1), A i) =
      tSpectralNorm (Matrix.tMul P (blockKrylovZ X q)) ^ 2 := by
    rw [hsum_eq, ← tSpectralNorm_sq_eq_tMul_tTranspose_self]
  have hsq_ineq : (tSpectralNorm (Matrix.tMul P X) ^ (2 * q + 1)) ^ 2 ≤
      tSpectralNorm (Matrix.tMul P (blockKrylovZ X q)) ^ 2 := by
    rw [← pow_mul, mul_comm (2 * q + 1) 2]
    exact hpow2.trans (hW_sq.le.trans (hloewner.trans hZ_sq.le))
  exact (pow_le_pow_iff_left₀ (pow_nonneg (tSpectralNorm_nonneg _) _)
    (tSpectralNorm_nonneg _) (by decide : 2 ≠ 0)).mp hsq_ineq

/-- **Theorem 12**: for any tensor `Q` with t-orthonormal lateral slices and any
`q ∈ ℕ`, `‖X - (Q * Qᵀ) * X‖₂ ≤ ‖(I - Q * Qᵀ) * blockKrylovZ X q‖₂^{1/(2q+1)}`. -/
theorem tSpectralNorm_sub_proj_tMul_le {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (q : ℕ) :
    tSpectralNorm (X - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) X) ≤
      tSpectralNorm
          (Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q))
            (blockKrylovZ X q)) ^
        ((1 : ℝ) / (2 * q + 1)) := by
  have hsub : X - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) X =
      Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q)) X := by
    rw [Matrix.sub_tMul, Matrix.tIdentity_tMul]
  rw [hsub]
  have hpow := tSpectralNorm_sub_proj_tMul_pow_le hQ X q
  have h2q1_pos : (0 : ℝ) < 2 * q + 1 := by positivity
  have h1 : (tSpectralNorm
        (Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q)) X)) ^
        ((2 * q + 1 : ℕ) : ℝ) ≤
      tSpectralNorm
        (Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q))
          (blockKrylovZ X q)) := by
    rw [Real.rpow_natCast]
    exact hpow
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (tSpectralNorm_nonneg _) _) h1
    (inv_nonneg.mpr h2q1_pos.le)
  rwa [← Real.rpow_mul (tSpectralNorm_nonneg _), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, mul_inv_cancel₀ h2q1_pos.ne', Real.rpow_one, ← one_div] at h2

/-- **Theorem 12 (, square T-orthogonal `Q` form)**: specializes
`tSpectralNorm_sub_proj_tMul_le` to a square T-orthogonal tensor `Q`. -/
theorem tSpectralNorm_sub_proj_tMul_le_of_isTOrthogonal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ} (hQ : Matrix.IsTOrthogonal Q)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (q : ℕ) :
    tSpectralNorm (X - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) X) ≤
      tSpectralNorm
          (Matrix.tMul (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q))
            (blockKrylovZ X q)) ^
        ((1 : ℝ) / (2 * q + 1)) :=
  tSpectralNorm_sub_proj_tMul_le hQ.isTOrthonormalCols X q

/-- **Theorem 12 (, Algorithm 5 form)**: for any valid output `out` of
Algorithm 5 (`IsBlockKrylovOutput X B out`),
`‖X - (out.Q * out.Qᵀ) * X‖₂ ≤ ‖(I - out.Q * out.Qᵀ) * blockKrylovZ X q‖₂^{1/(2q+1)}`. -/
theorem IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {out : BlockKrylovOutput n₁ n₂ R P q n₃} (hout : IsBlockKrylovOutput X B out) :
    tSpectralNorm (X - Matrix.tMul (Matrix.tMul out.Q (Matrix.tTranspose out.Q)) X) ≤
      tSpectralNorm
          (Matrix.tMul
            (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul out.Q (Matrix.tTranspose out.Q))
            (blockKrylovZ X q)) ^
        ((1 : ℝ) / (2 * q + 1)) :=
  Papers.arxiv_2504_04989.tSpectralNorm_sub_proj_tMul_le
    (isBlockKrylovOutput_iff.mp hout).1.1 X q

/-- Singular-tube block Krylov tensor `[S, (S * Sᵀ) * S, ..., (S * Sᵀ)^q * S]` appearing in
Equations `(9)` and `(10)`. -/
def blockKrylovSingularBlock {n₁ n₂ n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (q : ℕ) :
    Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * n₂)) R :=
  hCatFamily fun i : Fin (q + 1) ↦ Matrix.tMul (tPow (Matrix.tMul S (Matrix.tTranspose S)) i.1) S

theorem blockKrylovSingularBlock_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (q : ℕ) :
    blockKrylovSingularBlock S q =
      hCatFamily fun i : Fin (q + 1) ↦
        Matrix.tMul (tPow (Matrix.tMul S (Matrix.tTranspose S)) i.1) S := by
  rfl

/-- **Equation `(8)`**: for any full T-SVD `Matrix.IsFullTSVD X U S V`,
`(X * Xᵀ)^q * X = U * (S * Sᵀ)^q * S * Vᵀ`. -/
theorem tPow_tMul_tTranspose_tMul_eq_of_isFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (q : ℕ) :
    Matrix.tMul (tPow (Matrix.tMul X (Matrix.tTranspose X)) q) X =
      Matrix.tMul (Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q)) S)
        (Matrix.tTranspose V) := by
  obtain ⟨hU, _, hV, hX⟩ := Matrix.isFullTSVD_iff.mp hSVD
  have hUU := Matrix.isTOrthogonal_iff.mp hU
  have hVV := Matrix.isTOrthogonal_iff.mp hV
  have hXX : Matrix.tMul X (Matrix.tTranspose X) =
      Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tTranspose S))) (Matrix.tTranspose U) := by
    rw [hX, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose]
    calc
      Matrix.tMul (Matrix.tMul (Matrix.tMul U S) (Matrix.tTranspose V))
          (Matrix.tMul V (Matrix.tMul (Matrix.tTranspose S) (Matrix.tTranspose U))) =
        Matrix.tMul (Matrix.tMul U S)
          (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V) V)
            (Matrix.tMul (Matrix.tTranspose S) (Matrix.tTranspose U))) := by
        simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tTranspose S)))
            (Matrix.tTranspose U) := by
        rw [hVV.1, Matrix.tIdentity_tMul]
        simp only [Matrix.tMul_assoc]
  have hpow : tPow (Matrix.tMul X (Matrix.tTranspose X)) q =
      Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q))
        (Matrix.tTranspose U) := by
    induction q with
    | zero =>
      simp [hUU.2]
    | succ q ih =>
      rw [tPow_succ, ih, hXX]
      calc
        Matrix.tMul
            (Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q))
              (Matrix.tTranspose U))
            (Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tTranspose S)))
              (Matrix.tTranspose U)) =
          Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q))
            (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) U)
              (Matrix.tMul (Matrix.tMul S (Matrix.tTranspose S)) (Matrix.tTranspose U))) := by
          simp only [Matrix.tMul_assoc]
        _ = Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) (q + 1)))
              (Matrix.tTranspose U) := by
          rw [hUU.1, Matrix.tIdentity_tMul, tPow_succ]
          simp only [Matrix.tMul_assoc]
  rw [hpow]
  conv_lhs => rw [hX]
  calc
    Matrix.tMul
        (Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q))
          (Matrix.tTranspose U))
        (Matrix.tMul (Matrix.tMul U S) (Matrix.tTranspose V)) =
      Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q))
        (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) U)
          (Matrix.tMul S (Matrix.tTranspose V))) := by
      simp only [Matrix.tMul_assoc]
    _ = Matrix.tMul (Matrix.tMul (Matrix.tMul U (tPow (Matrix.tMul S (Matrix.tTranspose S)) q)) S)
          (Matrix.tTranspose V) := by
      rw [hUU.1, Matrix.tIdentity_tMul]
      simp only [Matrix.tMul_assoc]

/-- **Equation `(9)`**: for any full T-SVD `Matrix.IsFullTSVD X U S V`,
`blockKrylovZ X q = U * blockKrylovSingularBlock S q * (tBlockDiag fun _ ↦ V)ᵀ`. -/
theorem blockKrylovZ_eq_of_isFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (q : ℕ) :
    blockKrylovZ X q =
      Matrix.tMul (Matrix.tMul U (blockKrylovSingularBlock S q))
        (Matrix.tTranspose (tBlockDiag fun _ : Fin (q + 1) ↦ V)) := by
  rw [blockKrylovZ_def, blockKrylovSingularBlock_def, tTranspose_tBlockDiag,
    tMul_hCatFamily, tMul_hCatFamily_tBlockDiag]
  congr 1
  funext i
  rw [← Matrix.tMul_assoc, tPow_tMul_tTranspose_tMul_eq_of_isFullTSVD hSVD i.1]

/-- **Equations `(10)` and `(11)`**: induced full T-SVD of
`blockKrylovZ X q` and spectral-norm identity `‖blockKrylovZ X q‖₂ = σ_max(S_tilde)`. -/
theorem blockKrylovZ_factorization {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) {q : ℕ}
    {U_S : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_tilde : Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * n₂)) ℝ}
    {V_S : Fin n₃ → Matrix (Fin ((q + 1) * n₂)) (Fin ((q + 1) * n₂)) ℝ}
    (hSSVD : Matrix.IsFullTSVD (blockKrylovSingularBlock S q) U_S S_tilde V_S) :
    let U_hat := Matrix.tMul U U_S
    let V_hat := Matrix.tMul (tBlockDiag fun _ : Fin (q + 1) ↦ V) V_S
    Matrix.IsFullTSVD (blockKrylovZ X q) U_hat S_tilde V_hat ∧
      tSpectralNorm (blockKrylovZ X q) = tSigmaMax S_tilde := by
  intro U_hat V_hat
  obtain ⟨hU, _, hV, _⟩ := Matrix.isFullTSVD_iff.mp hSVD
  obtain ⟨hUS, hStilde, hVS, hSing⟩ := Matrix.isFullTSVD_iff.mp hSSVD
  have hU_hat : Matrix.IsTOrthogonal U_hat := hU.tMul hUS
  have hV_hat : Matrix.IsTOrthogonal V_hat := (isTOrthogonal_tBlockDiag hV (q + 1)).tMul hVS
  have hZ :
      blockKrylovZ X q = Matrix.tMul (Matrix.tMul U_hat S_tilde) (Matrix.tTranspose V_hat) := by
    rw [blockKrylovZ_eq_of_isFullTSVD hSVD q, hSing]
    dsimp only [U_hat, V_hat]
    rw [Matrix.tTranspose_tMul]
    simp only [Matrix.tMul_assoc]
  have htsvd : Matrix.IsFullTSVD (blockKrylovZ X q) U_hat S_tilde V_hat :=
    (Matrix.isFullTSVD_iff).mpr ⟨hU_hat, hStilde, hV_hat, hZ⟩
  exact ⟨htsvd, tSpectralNorm_eq_tSigmaMax_of_isFullTSVD htsvd⟩

/-- **Theorem 13**: for any tensor `Q` with t-orthonormal lateral slices, any full T-SVD
`Matrix.IsFullTSVD X U S V`, and any full T-SVD
`Matrix.IsFullTSVD (blockKrylovSingularBlock S q) U_S S_tilde V_S`,
`‖X - (Q * Qᵀ) * X‖₂ ≤ σ_max(S_tilde)^{1/(2q+1)}`. -/
theorem tSpectralNorm_sub_proj_tMul_le_tSigmaMax {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) {q : ℕ}
    {U_S : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_tilde : Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * n₂)) ℝ}
    {V_S : Fin n₃ → Matrix (Fin ((q + 1) * n₂)) (Fin ((q + 1) * n₂)) ℝ}
    (hSSVD : Matrix.IsFullTSVD (blockKrylovSingularBlock S q) U_S S_tilde V_S) :
    tSpectralNorm (X - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) X) ≤
      (tSigmaMax S_tilde) ^ ((1 : ℝ) / (2 * q + 1)) := by
  set P : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ :=
    Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul Q (Matrix.tTranspose Q)
  have hP : IsTOrthogonalProjection P :=
    (isTOrthogonalProjection_tMul_tTranspose hQ).tIdentity_sub
  have hZ_norm : tSpectralNorm (blockKrylovZ X q) = tSigmaMax S_tilde :=
    (blockKrylovZ_factorization hSVD hSSVD).2
  have hPZ_le : tSpectralNorm (Matrix.tMul P (blockKrylovZ X q)) ≤ tSigmaMax S_tilde := by
    calc
      tSpectralNorm (Matrix.tMul P (blockKrylovZ X q)) ≤
          tSpectralNorm P * tSpectralNorm (blockKrylovZ X q) := tSpectralNorm_tMul_le _ _
      _ ≤ 1 * tSpectralNorm (blockKrylovZ X q) :=
          mul_le_mul_of_nonneg_right hP.tSpectralNorm_le_one (tSpectralNorm_nonneg _)
      _ = tSigmaMax S_tilde := by rw [one_mul, hZ_norm]
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (2 * q + 1) := by positivity
  exact (tSpectralNorm_sub_proj_tMul_le hQ X q).trans
    (Real.rpow_le_rpow (tSpectralNorm_nonneg _) hPZ_le hexp_nonneg)

/-- **Theorem 13 (square T-orthogonal `Q` form)**: specializes
`tSpectralNorm_sub_proj_tMul_le_tSigmaMax` to a square T-orthogonal tensor `Q`. -/
theorem tSpectralNorm_sub_proj_tMul_le_tSigmaMax_of_isTOrthogonal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ} (hQ : Matrix.IsTOrthogonal Q)
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) {q : ℕ}
    {U_S : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_tilde : Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * n₂)) ℝ}
    {V_S : Fin n₃ → Matrix (Fin ((q + 1) * n₂)) (Fin ((q + 1) * n₂)) ℝ}
    (hSSVD : Matrix.IsFullTSVD (blockKrylovSingularBlock S q) U_S S_tilde V_S) :
    tSpectralNorm (X - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) X) ≤
      (tSigmaMax S_tilde) ^ ((1 : ℝ) / (2 * q + 1)) :=
  tSpectralNorm_sub_proj_tMul_le_tSigmaMax hQ.isTOrthonormalCols hSVD hSSVD

/-- **Theorem 13 (Algorithm 5 form)**: for any valid output `out` of Algorithm 5
(`IsBlockKrylovOutput X B out`),
`‖X - (out.Q * out.Qᵀ) * X‖₂ ≤ σ_max(S_tilde)^{1/(2q+1)}`. -/
theorem IsBlockKrylovOutput.tSpectralNorm_sub_proj_tMul_le_tSigmaMax
    {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {out : BlockKrylovOutput n₁ n₂ R P q n₃} (hout : IsBlockKrylovOutput X B out)
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V)
    {U_S : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_tilde : Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * n₂)) ℝ}
    {V_S : Fin n₃ → Matrix (Fin ((q + 1) * n₂)) (Fin ((q + 1) * n₂)) ℝ}
    (hSSVD : Matrix.IsFullTSVD (blockKrylovSingularBlock S q) U_S S_tilde V_S) :
    tSpectralNorm (X - Matrix.tMul (Matrix.tMul out.Q (Matrix.tTranspose out.Q)) X) ≤
      (tSigmaMax S_tilde) ^ ((1 : ℝ) / (2 * q + 1)) :=
  Papers.arxiv_2504_04989.tSpectralNorm_sub_proj_tMul_le_tSigmaMax
    (isBlockKrylovOutput_iff.mp hout).1.1 hSVD hSSVD

/-!
### 2. Frobenius-Norm Error Bounds (Lemma 15, Equation `(13)`, and Theorem 16)
-/

private def truncProjRow {r k n₃ : ℕ} [NeZero n₃] (hk : k ≤ r) :
    Fin n₃ → Matrix (Fin k) (Fin r) ℝ :=
  fun m ↦ Matrix.of fun (a : Fin k) (j : Fin r) ↦
    Matrix.tIdentity (Fin r) n₃ ℝ m (Fin.castLE hk a) j

private lemma truncProjRow_tMul {r k n₂ n₃ : ℕ} [NeZero n₃] (hk : k ≤ r)
    (Y : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ) (m : Fin n₃) (a : Fin k) (b : Fin n₂) :
    Matrix.tMul (truncProjRow hk) Y m a b = Y m (Fin.castLE hk a) b := by
  rw [Matrix.tMul_entry, Finset.sum_eq_single m]
  · simp only [truncProjRow, sub_self, Matrix.tIdentity_apply, ↓reduceIte, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.castLE hk a)]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl.symm, zero_mul]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  · intro d _ hd
    have hne : (m - d : Fin n₃) ≠ 0 := sub_ne_zero.mpr hd.symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [truncProjRow, Matrix.tIdentity_apply, hne]
  · exact fun hm ↦ absurd (Finset.mem_univ m) hm

/-- For any full T-SVD `Matrix.IsFullTSVD C U_C S_C V_C`, projecting `C` onto the leading `k`
lateral slices of `U_C` recovers `truncTSVD U_C S_C V_C k hk₁ hk₂` (lines 783--786). -/
theorem takeLateral_tMul_tTranspose_tMul_eq_truncTSVD {r n₂ n₃ : ℕ} [NeZero n₃]
    {C : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ}
    {U_C : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {S_C : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ}
    {V_C : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDC : Matrix.IsFullTSVD C U_C S_C V_C) (k : ℕ) (hk₁ : k ≤ r) (hk₂ : k ≤ n₂) :
    Matrix.tMul
        (Matrix.tMul (takeLateral k hk₁ U_C) (Matrix.tTranspose (takeLateral k hk₁ U_C))) C =
      truncTSVD U_C S_C V_C k hk₁ hk₂ := by
  obtain ⟨hU, hS, _, hC⟩ := Matrix.isFullTSVD_iff.mp hDC
  have hUtU :
      Matrix.tMul (Matrix.tTranspose (takeLateral k hk₁ U_C)) U_C = truncProjRow hk₁ := by
    ext m a j
    have horth :=
      congrFun₂ (congrArg (fun T ↦ T m) (Matrix.isTOrthogonal_iff.mp hU).1) (Fin.castLE hk₁ a) j
    simpa [truncProjRow, Matrix.tMul_entry, Matrix.tTranspose_apply, takeLateral_apply] using horth
  have hmid :
      Matrix.tMul (Matrix.tTranspose (takeLateral k hk₁ U_C)) C =
        Matrix.tMul (fun d ↦ (S_C d).submatrix (Fin.castLE hk₁) (Fin.castLE hk₂))
          (Matrix.tTranspose (takeLateral k hk₂ V_C)) := by
    conv_lhs => rw [hC, ← Matrix.tMul_assoc, ← Matrix.tMul_assoc, hUtU]
    ext m a b
    have h1 :
        Matrix.tMul (Matrix.tMul (truncProjRow hk₁) S_C) (Matrix.tTranspose V_C) m a b =
          Matrix.tMul (truncProjRow hk₁) (Matrix.tMul S_C (Matrix.tTranspose V_C)) m a b := by
      rw [Matrix.tMul_assoc]
    rw [h1, truncProjRow_tMul]
    simp only [Matrix.tMul_entry, Matrix.tTranspose_apply, Matrix.transpose_apply,
      takeLateral_apply, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk₂)))]
    · rw [Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hk₂ hxy]
    · intro l _ hl
      have hnot : ¬ ∃ x : Fin k, Fin.castLE hk₂ x = l := by
        rintro ⟨x, rfl⟩; exact hl (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
      have hne : (Fin.castLE hk₁ a : ℕ) ≠ (l : ℕ) := by
        intro heq
        have hlt : (l : ℕ) < k := heq ▸ a.isLt
        exact hnot ⟨⟨l, hlt⟩, Fin.ext rfl⟩
      rw [Matrix.isFDiagonal_iff.mp hS (m - d) (Fin.castLE hk₁ a) l hne, zero_mul]
  rw [truncTSVD_def, Matrix.tMul_assoc, hmid, ← Matrix.tMul_assoc]

/-- **Lemma 15**: letting `U_hat = Q * U_C` where `C = Qᵀ * A` has full T-SVD
`Matrix.IsFullTSVD (Qᵀ * A) U_C S_C V_C`, and `U_hat_k = U_hat(:, 1:k, :)`,
`A - (U_hat_k * U_hat_kᵀ) * A = A - Q * (Qᵀ * A)_k`. -/
theorem sub_takeLateral_tMul_tTranspose_tMul_eq_sub_tMul_truncTSVD
    {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ}
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_C : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {S_C : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ}
    {V_C : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDC : Matrix.IsFullTSVD (Matrix.tMul (Matrix.tTranspose Q) A) U_C S_C V_C)
    (k : ℕ) (hk₁ : k ≤ r) (hk₂ : k ≤ n₂) :
    let U_hat := Matrix.tMul Q U_C
    let U_hat_k := takeLateral k hk₁ U_hat
    A - Matrix.tMul (Matrix.tMul U_hat_k (Matrix.tTranspose U_hat_k)) A =
      A - Matrix.tMul Q (truncTSVD U_C S_C V_C k hk₁ hk₂) := by
  intro U_hat U_hat_k
  have hUk : U_hat_k = Matrix.tMul Q (takeLateral k hk₁ U_C) :=
    takeLateral_tMul_left k hk₁ Q U_C
  rw [hUk, Matrix.tTranspose_tMul]
  have hassoc :
      Matrix.tMul
          (Matrix.tMul (Matrix.tMul Q (takeLateral k hk₁ U_C))
            (Matrix.tMul (Matrix.tTranspose (takeLateral k hk₁ U_C)) (Matrix.tTranspose Q))) A =
        Matrix.tMul Q
          (Matrix.tMul
            (Matrix.tMul (takeLateral k hk₁ U_C) (Matrix.tTranspose (takeLateral k hk₁ U_C)))
            (Matrix.tMul (Matrix.tTranspose Q) A)) := by
    simp only [Matrix.tMul_assoc]
  rw [hassoc, takeLateral_tMul_tTranspose_tMul_eq_truncTSVD hDC k hk₁ hk₂]

/-- **Lemma 15 (, Algorithm 5 form)**: for any valid output `out` of Algorithm 5
(`IsBlockKrylovOutput X B out`),
`X - (U_hat_R * U_hat_Rᵀ) * X = X - blockKrylovApprox out hR₁ hR₂`. -/
theorem IsBlockKrylovOutput.sub_uHat_proj_eq_sub_blockKrylovApprox
    {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {out : BlockKrylovOutput n₁ n₂ R P q n₃} (hout : IsBlockKrylovOutput X B out)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hR₂ : R ≤ n₂) :
    let U_hat := Matrix.tMul out.Q out.U_C
    let U_hat_R := takeLateral R hR₁ U_hat
    X - Matrix.tMul (Matrix.tMul U_hat_R (Matrix.tTranspose U_hat_R)) X =
      X - blockKrylovApprox out hR₁ hR₂ := by
  intro U_hat U_hat_R
  rw [blockKrylovApprox_eq_tMul_truncTSVD]
  exact sub_takeLateral_tMul_tTranspose_tMul_eq_sub_tMul_truncTSVD
    (isBlockKrylovOutput_iff.mp hout).2.1 R hR₁ hR₂

private lemma tFrobNormSq_sub_tMul_eq_add {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (Z : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ) :
    Matrix.tFrobNormSq (A - Matrix.tMul Q Z) =
      Matrix.tFrobNormSq (A - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) A) +
        Matrix.tFrobNormSq (Matrix.tMul (Matrix.tTranspose Q) A - Z) := by
  set E₁ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
    A - Matrix.tMul (Matrix.tMul Q (Matrix.tTranspose Q)) A
  set E₂ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
    Matrix.tMul Q (Matrix.tMul (Matrix.tTranspose Q) A - Z)
  have hsplit : A - Matrix.tMul Q Z = E₁ + E₂ := by
    dsimp only [E₁, E₂]
    rw [Matrix.tMul_sub, ← Matrix.tMul_assoc, sub_add_sub_cancel]
  have horth : Matrix.tMul (Matrix.tTranspose E₁) E₂ = 0 := by
    dsimp only [E₁, E₂]
    rw [Matrix.tTranspose_sub, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul,
      Matrix.tTranspose_tTranspose, Matrix.sub_tMul, ← Matrix.tMul_assoc (Matrix.tTranspose A),
      ← Matrix.tMul_assoc (Matrix.tMul (Matrix.tTranspose A)
        (Matrix.tMul Q (Matrix.tTranspose Q))), ← Matrix.sub_tMul]
    have hzero :
        Matrix.tMul (Matrix.tTranspose A) Q -
          Matrix.tMul (Matrix.tMul (Matrix.tTranspose A) (Matrix.tMul Q (Matrix.tTranspose Q))) Q =
            0 := by
      rw [Matrix.tMul_assoc (Matrix.tTranspose A) (Matrix.tMul Q (Matrix.tTranspose Q)) Q,
        Matrix.tMul_assoc Q (Matrix.tTranspose Q) Q, Matrix.isTOrthonormalCols_iff.mp hQ,
        Matrix.tMul_tIdentity, sub_self]
    rw [hzero, Matrix.zero_tMul]
  rw [hsplit, tFrobNormSq_add_of_tTranspose_tMul_eq_zero horth, hQ.tFrobNormSq_tMul]

/-- **Subspace Eckart--Young--Mirsky optimality (Equation `(13)`, , line 793)**: for
any tensor `Q` with t-orthonormal lateral slices and any ordered full T-SVD of `Qᵀ * A`,
`Q * (Qᵀ * A)_k` minimizes `‖A - Q * Y‖_F^2` over all tensors `Y` of tubal rank at most `k`. -/
theorem tFrobNormSq_sub_tMul_truncTSVD_le {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_C : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {S_C : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ}
    {V_C : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDC : Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose Q) A) U_C S_C V_C)
    (k : ℕ) (hk₁ : k ≤ r) (hk₂ : k ≤ n₂)
    {Y : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ} (hY : Matrix.tubalRank Y ≤ k) :
    Matrix.tFrobNormSq (A - Matrix.tMul Q (truncTSVD U_C S_C V_C k hk₁ hk₂)) ≤
      Matrix.tFrobNormSq (A - Matrix.tMul Q Y) := by
  rw [tFrobNormSq_sub_tMul_eq_add hQ A (truncTSVD U_C S_C V_C k hk₁ hk₂),
    tFrobNormSq_sub_tMul_eq_add hQ A Y]
  exact add_le_add_right (tFrobNormSq_sub_truncTSVD_le hDC k hk₁ hk₂ hY) _

/-- **Variational `IsLeast` formulation of subspace Eckart--Young--Mirsky (Equation `(13)`,
)**: `‖A - Q * (Qᵀ * A)_k‖_F^2` is the attained global minimum of `‖A - Q * Y‖_F^2`
over all tensors `Y` with `Matrix.tubalRank Y ≤ k`. -/
theorem isLeast_subspace_truncTSVD {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_C : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {S_C : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ}
    {V_C : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDC : Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose Q) A) U_C S_C V_C)
    (k : ℕ) (hk₁ : k ≤ r) (hk₂ : k ≤ n₂) :
    IsLeast
      ((fun Y : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ ↦ Matrix.tFrobNormSq (A - Matrix.tMul Q Y)) ''
        {Y | Matrix.tubalRank Y ≤ k})
      (Matrix.tFrobNormSq (A - Matrix.tMul Q (truncTSVD U_C S_C V_C k hk₁ hk₂))) := by
  refine ⟨⟨truncTSVD U_C S_C V_C k hk₁ hk₂, ?_, rfl⟩, ?_⟩
  · exact tubalRank_truncTSVD_le U_C S_C V_C k hk₁ hk₂
  · rintro _ ⟨Y, hY, rfl⟩
    exact tFrobNormSq_sub_tMul_truncTSVD_le hQ hDC k hk₁ hk₂ hY

/-- **Theorem 16**: for any tensor `Q` with t-orthonormal lateral slices, any ordered full T-SVD of
`Qᵀ * A`, and any full T-SVD of `A` with rank-`k` truncation `A_k` and residual `A_{k,⊥}`,
`‖A - (U_hat_k * U_hat_kᵀ) * A‖_F^2 ≤ ‖A_k - P_Q * A_k‖_F^2 + ‖A_{k,⊥}‖_F^2`. -/
theorem tFrobNormSq_sub_uHat_trunc_le {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {Q : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ} (hQ : Matrix.IsTOrthonormalCols Q)
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_C : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {S_C : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ}
    {V_C : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDC : Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose Q) A) U_C S_C V_C)
    {U_A : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V_A : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDA : Matrix.IsFullTSVD A U_A S_A V_A)
    (k : ℕ) (hk₁ : k ≤ r) (hkA₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    let U_hat := Matrix.tMul Q U_C
    let U_hat_k := takeLateral k hk₁ U_hat
    let A_k := truncTSVD U_A S_A V_A k hkA₁ hk₂
    let A_k_perp := truncTSVDCompl U_A S_A V_A k hkA₁ hk₂
    let P_Q := Matrix.tMul Q (Matrix.tTranspose Q)
    Matrix.tFrobNormSq (A - Matrix.tMul (Matrix.tMul U_hat_k (Matrix.tTranspose U_hat_k)) A) ≤
      Matrix.tFrobNormSq (A_k - Matrix.tMul P_Q A_k) + Matrix.tFrobNormSq A_k_perp := by
  intro U_hat U_hat_k A_k A_k_perp P_Q
  rw [sub_takeLateral_tMul_tTranspose_tMul_eq_sub_tMul_truncTSVD hDC.1 k hk₁ hk₂]
  set Y : Fin n₃ → Matrix (Fin r) (Fin n₂) ℝ := Matrix.tMul (Matrix.tTranspose Q) A_k
  have hY : Matrix.tubalRank Y ≤ k :=
    (Matrix.tubalRank_tMul_le (Matrix.tTranspose Q) A_k).trans
      ((min_le_right _ _).trans (tubalRank_truncTSVD_le U_A S_A V_A k hkA₁ hk₂))
  have hopt := tFrobNormSq_sub_tMul_truncTSVD_le hQ hDC k hk₁ hk₂ hY
  have hA_split : A - Matrix.tMul Q Y = (A_k - Matrix.tMul P_Q A_k) + A_k_perp := by
    have hQY : Matrix.tMul Q Y = Matrix.tMul P_Q A_k :=
      (Matrix.tMul_assoc Q (Matrix.tTranspose Q) A_k).symm
    rw [hQY]
    conv_lhs => rw [eq_truncTSVD_add_truncTSVDCompl hDA k hkA₁ hk₂]
    exact add_sub_right_comm A_k A_k_perp (Matrix.tMul P_Q A_k)
  have horth : Matrix.tMul (A_k - Matrix.tMul P_Q A_k) (Matrix.tTranspose A_k_perp) = 0 := by
    have hAk_perp := truncTSVD_tMul_tTranspose_truncTSVDCompl hDA k hkA₁ hk₂
    rw [Matrix.sub_tMul, Matrix.tMul_assoc, hAk_perp, Matrix.tMul_zero, sub_zero]
  rw [hA_split, tFrobNormSq_add_of_tMul_tTranspose_eq_zero horth] at hopt
  exact hopt

/-- **Theorem 16 (Algorithm 5 approximation form)**: for any valid output `out` of Algorithm 5
(`IsBlockKrylovOutput X B out`) and any full T-SVD of `X`,
`‖X - blockKrylovApprox out hR₁ hR₂‖_F^2 ≤ ‖X_k - P_Q * X_k‖_F^2 + ‖X_{k,⊥}‖_F^2`. -/
theorem IsBlockKrylovOutput.tFrobNormSq_sub_blockKrylovApprox_le
    {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {out : BlockKrylovOutput n₁ n₂ R P q n₃} (hout : IsBlockKrylovOutput X B out)
    {U_X : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V_X : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDX : Matrix.IsFullTSVD X U_X S_X V_X)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hRA₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    let X_R := truncTSVD U_X S_X V_X R hRA₁ hR₂
    let X_R_perp := truncTSVDCompl U_X S_X V_X R hRA₁ hR₂
    let P_Q := Matrix.tMul out.Q (Matrix.tTranspose out.Q)
    Matrix.tFrobNormSq (X - blockKrylovApprox out hR₁ hR₂) ≤
      Matrix.tFrobNormSq (X_R - Matrix.tMul P_Q X_R) + Matrix.tFrobNormSq X_R_perp := by
  rw [← hout.sub_uHat_proj_eq_sub_blockKrylovApprox hR₁ hR₂]
  exact tFrobNormSq_sub_uHat_trunc_le (isBlockKrylovOutput_iff.mp hout).1.1
    (isBlockKrylovOutput_iff.mp hout).2 hDX R hR₁ hRA₁ hR₂

/-- **Theorem 16 (Algorithm 5 projected `U_hat_R` form)**: for any valid output `out` of
Algorithm 5 (`IsBlockKrylovOutput X B out`) and any full T-SVD of `X`,
`‖X - (U_hat_R * U_hat_Rᵀ) * X‖_F^2 ≤ ‖X_k - P_Q * X_k‖_F^2 + ‖X_{k,⊥}‖_F^2`. -/
theorem IsBlockKrylovOutput.tFrobNormSq_sub_uHat_proj_le
    {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {out : BlockKrylovOutput n₁ n₂ R P q n₃} (hout : IsBlockKrylovOutput X B out)
    {U_X : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S_X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V_X : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hDX : Matrix.IsFullTSVD X U_X S_X V_X)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hRA₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    let U_hat := Matrix.tMul out.Q out.U_C
    let U_hat_R := takeLateral R hR₁ U_hat
    let X_R := truncTSVD U_X S_X V_X R hRA₁ hR₂
    let X_R_perp := truncTSVDCompl U_X S_X V_X R hRA₁ hR₂
    let P_Q := Matrix.tMul out.Q (Matrix.tTranspose out.Q)
    Matrix.tFrobNormSq (X - Matrix.tMul (Matrix.tMul U_hat_R (Matrix.tTranspose U_hat_R)) X) ≤
      Matrix.tFrobNormSq (X_R - Matrix.tMul P_Q X_R) + Matrix.tFrobNormSq X_R_perp :=
  tFrobNormSq_sub_uHat_trunc_le (isBlockKrylovOutput_iff.mp hout).1.1
    (isBlockKrylovOutput_iff.mp hout).2 hDX R hR₁ hRA₁ hR₂

/-! ### 3. Concrete Non-Degenerate `3 × 3 × 3` Intended-Domain Joint Witness -/

/-- Joint satisfaction of all theorem hypotheses of Sections 3 and 4 on the non-degenerate
full-rank `3 × 3 × 3` witness tensor `witnessTensor3x3x3` with `R = 1`, `P = 0` (`P = 1` for
Algorithm 4), and `q = 1`. -/
theorem witnessTensor3x3x3_joint_satisfaction :
    witnessTensor3x3x3 ≠ 0 ∧
    witnessTensor3x3x3 0 0 1 ≠ 0 ∧
    Matrix.tubalRank witnessTensor3x3x3 = 3 ∧
    (∃ out_cs : ClassicalSubspaceOutput 3 3 1 1 3,
      IsClassicalSubspaceOutput witnessTensor3x3x3 witnessSketch3x2x3 1 out_cs ∧
        Matrix.tubalRank (classicalSubspaceApprox out_cs (by decide) (by decide)) ≤ 1) ∧
    (∃ out_bk : BlockKrylovOutput 3 3 1 0 1 3,
      IsBlockKrylovOutput witnessTensor3x3x3
        (takeLateral 1 (by decide) witnessSketch3x2x3) out_bk ∧
        Matrix.tubalRank (blockKrylovApprox out_bk (by decide) (by decide)) ≤ 1 ∧
        ∃ (U_X : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
          (S_X : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
          (V_X : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
          (U_S : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
          (S_tilde : Fin 3 → Matrix (Fin 3) (Fin ((1 + 1) * 3)) ℝ)
          (V_S : Fin 3 → Matrix (Fin ((1 + 1) * 3)) (Fin ((1 + 1) * 3)) ℝ),
          Matrix.IsOrderedFullTSVD witnessTensor3x3x3 U_X S_X V_X ∧
          Matrix.IsOrderedFullTSVD (blockKrylovSingularBlock S_X 1) U_S S_tilde V_S ∧
          tSpectralNorm
              (witnessTensor3x3x3 -
                Matrix.tMul (Matrix.tMul out_bk.Q (Matrix.tTranspose out_bk.Q))
                  witnessTensor3x3x3) ≤
            tSpectralNorm
                (Matrix.tMul
                  (Matrix.tIdentity (Fin 3) 3 ℝ -
                    Matrix.tMul out_bk.Q (Matrix.tTranspose out_bk.Q))
                  (blockKrylovZ witnessTensor3x3x3 1)) ^
              ((1 : ℝ) / (2 * (1 : ℕ) + 1)) ∧
          tSpectralNorm
              (witnessTensor3x3x3 -
                Matrix.tMul (Matrix.tMul out_bk.Q (Matrix.tTranspose out_bk.Q))
                  witnessTensor3x3x3) ≤
            (tSigmaMax S_tilde) ^ ((1 : ℝ) / (2 * (1 : ℕ) + 1)) ∧
          (let X_1 := truncTSVD U_X S_X V_X 1 (by decide) (by decide)
           let X_1_perp := truncTSVDCompl U_X S_X V_X 1 (by decide) (by decide)
           let P_Q := Matrix.tMul out_bk.Q (Matrix.tTranspose out_bk.Q)
           Matrix.tFrobNormSq
               (witnessTensor3x3x3 - blockKrylovApprox out_bk (by decide) (by decide)) ≤
             Matrix.tFrobNormSq (X_1 - Matrix.tMul P_Q X_1) +
               Matrix.tFrobNormSq X_1_perp) ∧
          (let U_hat := Matrix.tMul out_bk.Q out_bk.U_C
           let U_hat_1 := takeLateral 1 (by decide) U_hat
           let X_1 := truncTSVD U_X S_X V_X 1 (by decide) (by decide)
           let X_1_perp := truncTSVDCompl U_X S_X V_X 1 (by decide) (by decide)
           let P_Q := Matrix.tMul out_bk.Q (Matrix.tTranspose out_bk.Q)
           Matrix.tFrobNormSq
               (witnessTensor3x3x3 -
                 Matrix.tMul (Matrix.tMul U_hat_1 (Matrix.tTranspose U_hat_1))
                   witnessTensor3x3x3) ≤
             Matrix.tFrobNormSq (X_1 - Matrix.tMul P_Q X_1) +
               Matrix.tFrobNormSq X_1_perp)) := by
  have hne : witnessTensor3x3x3 ≠ 0 := witnessTensor3x3x3_ne_zero
  have hnondiag : witnessTensor3x3x3 0 0 1 ≠ 0 := by
    rw [witnessTensor3x3x3_zero_zero_one]; norm_num
  have hrank : Matrix.tubalRank witnessTensor3x3x3 = 3 := tubalRank_witnessTensor3x3x3
  obtain ⟨out_cs, hout_cs⟩ :=
    exists_classicalSubspaceOutput (R := 1) (P := 1) witnessTensor3x3x3 witnessSketch3x2x3 1
      (by decide)
  obtain ⟨out_bk, hout_bk⟩ :=
    exists_blockKrylovOutput (R := 1) (P := 0) (q := 1) witnessTensor3x3x3
      (takeLateral 1 (by decide) witnessSketch3x2x3) (by decide)
  obtain ⟨U_X, S_X, V_X, hDX⟩ := Matrix.exists_orderedFullTSVD witnessTensor3x3x3
  obtain ⟨U_S, S_tilde, V_S, hDS⟩ :=
    Matrix.exists_orderedFullTSVD (blockKrylovSingularBlock S_X 1)
  refine ⟨hne, hnondiag, hrank,
    ⟨out_cs, hout_cs, tubalRank_classicalSubspaceApprox_le out_cs (by decide) (by decide)⟩,
    ⟨out_bk, hout_bk, tubalRank_blockKrylovApprox_le out_bk (by decide) (by decide),
      U_X, S_X, V_X, U_S, S_tilde, V_S, hDX, hDS,
      hout_bk.tSpectralNorm_sub_proj_tMul_le,
      hout_bk.tSpectralNorm_sub_proj_tMul_le_tSigmaMax hDX.1 hDS.1,
      hout_bk.tFrobNormSq_sub_blockKrylovApprox_le hDX.1 (by decide) (by decide) (by decide),
      hout_bk.tFrobNormSq_sub_uHat_proj_le hDX.1 (by decide) (by decide) (by decide)⟩⟩

end Papers.arxiv_2504_04989
