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

public import Papers.arxiv_2504_04989.TruncatedTSVD

/-!
# Classical Randomized Subspace and Block Krylov T-SVD Algorithms

Formalizes Algorithms 4 and 5, the unnumbered block Krylov
relation, existence and tubal-rank bounds for the resulting rank-`R`
approximations, and a concrete non-degenerate `3 × 3 × 3` full-rank tensor witness for
`arXiv:2504.04989` on the canonical `PaperLib.NumericalAnalysis.LinearAlgebra.TProduct`
carriers under standard Lean axioms.

## Main declarations

1. **Classical randomized subspace method (Algorithm 4 )**:
   `classicalSubspaceIterate`, `classicalSubspaceIterate_zero`, `classicalSubspaceIterate_succ`,
   `classicalSubspaceIterate_eq_tPow`, `ClassicalSubspaceOutput`, `IsClassicalSubspaceOutput`,
   `isClassicalSubspaceOutput_def`, `isClassicalSubspaceOutput_iff`, `classicalSubspaceApprox`,
   `classicalSubspaceApprox_def`, `classicalSubspaceApprox_eq_tMul_truncTSVD`,
   `exists_classicalSubspaceOutput`, `tubalRank_classicalSubspaceApprox_le`.
2. **Randomized block Krylov method (Algorithm 5 ) and `\eqref{mn27}`**:
   `blockKrylovBlock`, `blockKrylovBlock_zero`, `blockKrylovBlock_succ`,
   `blockKrylovBlock_eq_tPow`, `blockKrylovBlock_eq_classicalSubspaceIterate`, `blockKrylovK`,
   `blockKrylovK_def`, `blockKrylovZ`, `blockKrylovZ_def`,
   `blockKrylovK_eq_blockKrylovZ_tMul_tBlockDiag`, `BlockKrylovOutput`, `IsBlockKrylovOutput`,
   `isBlockKrylovOutput_def`, `isBlockKrylovOutput_iff`, `blockKrylovApprox`,
   `blockKrylovApprox_def`, `blockKrylovApprox_eq_tMul_truncTSVD`, `exists_blockKrylovOutput`,
   `tubalRank_blockKrylovApprox_le`.
3. **Non-degenerate `3 × 3 × 3` witness**:
   `witnessOrthMat3`, `witnessOrthMat3_def`, `witnessOrth3`, `witnessOrth3_def`,
   `isTOrthogonal_witnessOrth3`, `witnessDiag3x3x3`, `witnessDiag3x3x3_def`,
   `isFDiagonal_witnessDiag3x3x3`, `witnessTensor3x3x3`, `witnessTensor3x3x3_def`,
   `witnessTensor3x3x3_zero_zero_one`, `witnessTensor3x3x3_ne_zero`,
   `tubalRank_witnessTensor3x3x3`, `witnessSketch3x2x3`, `witnessSketch3x2x3_def`.

## Source correspondence

- `elsarticle-template-num.tex`:
  - Section 3, Algorithm 4 (, lines 468--486): `classicalSubspaceIterate`,
    `ClassicalSubspaceOutput`, `IsClassicalSubspaceOutput`, `classicalSubspaceApprox`,
    `exists_classicalSubspaceOutput`, `tubalRank_classicalSubspaceApprox_le`.
  - Section 3, Algorithm 5 (, lines 491--509) and Section 4, unnumbered relation
    `\eqref{mn27}` (lines 675--686): `blockKrylovBlock`, `blockKrylovK`, `blockKrylovZ`,
    `blockKrylovK_eq_blockKrylovZ_tMul_tBlockDiag`, `BlockKrylovOutput`, `IsBlockKrylovOutput`,
    `blockKrylovApprox`, `exists_blockKrylovOutput`, `tubalRank_blockKrylovApprox_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

/-! ### 1. Classical Randomized Subspace Method (Algorithm 4 ) -/

/-- Power-iteration sequence `Y_i` of the classical randomized subspace method
(Algorithm 4 , lines 476--480): `Y_0 = X * B` and `Y_{i+1} = X * (Xᵀ * Y_i)`. -/
def classicalSubspaceIterate {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) :
    ℕ → Fin n₃ → Matrix (Fin n₁) (Fin l) R
  | 0 => Matrix.tMul X B
  | i + 1 => Matrix.tMul X (Matrix.tMul (Matrix.tTranspose X) (classicalSubspaceIterate X B i))

@[simp, grind =]
theorem classicalSubspaceIterate_zero {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) :
    classicalSubspaceIterate X B 0 = Matrix.tMul X B := by rfl

@[simp, grind =]
theorem classicalSubspaceIterate_succ {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (i : ℕ) :
    classicalSubspaceIterate X B (i + 1) =
      Matrix.tMul X (Matrix.tMul (Matrix.tTranspose X) (classicalSubspaceIterate X B i)) := by rfl

/-- Closed-form power representation `Y_q = (X * Xᵀ)^q * (X * B)` of the `q`-th classical
subspace iterate (line 460). -/
theorem classicalSubspaceIterate_eq_tPow {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (q : ℕ) :
    classicalSubspaceIterate X B q =
      Matrix.tMul (tPow (Matrix.tMul X (Matrix.tTranspose X)) q) (Matrix.tMul X B) := by
  induction q with
  | zero => rw [classicalSubspaceIterate_zero, tPow_zero, Matrix.tIdentity_tMul]
  | succ q ih =>
    rw [classicalSubspaceIterate_succ, ih, ← Matrix.tMul_assoc, ← Matrix.tMul_assoc,
      ← tPow_succ']

/-- Output factors `(Q, R_qr, U_B, S_B, V_B)` produced by the classical randomized subspace method
(Algorithm 4 ). -/
@[ext]
structure ClassicalSubspaceOutput (n₁ n₂ R P n₃ : ℕ) where
  /-- Orthonormal lateral-slice basis `Q_q` of the powered sketch `Y_q`. -/
  Q : Fin n₃ → Matrix (Fin n₁) (Fin (P + R)) ℝ
  /-- Upper-trapezoidal T-QR factor `R_qr` of `Y_q = Q * R_qr`. -/
  R_qr : Fin n₃ → Matrix (Fin (P + R)) (Fin (P + R)) ℝ
  /-- Left orthogonal factor of the ordered full T-SVD of `Qᵀ * X`. -/
  U_B : Fin n₃ → Matrix (Fin (P + R)) (Fin (P + R)) ℝ
  /-- Middle f-diagonal singular-tube factor of the ordered full T-SVD of `Qᵀ * X`. -/
  S_B : Fin n₃ → Matrix (Fin (P + R)) (Fin n₂) ℝ
  /-- Right orthogonal factor of the ordered full T-SVD of `Qᵀ * X`. -/
  V_B : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ

/-- Specification predicate for Algorithm 4 given data tensor `X`, test sketch
`B`, and power iteration count `q`. -/
def IsClassicalSubspaceOutput {n₁ n₂ R P n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ)
    (q : ℕ) (out : ClassicalSubspaceOutput n₁ n₂ R P n₃) : Prop :=
  Matrix.IsThinTQR (classicalSubspaceIterate X B q) out.Q out.R_qr ∧
    Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose out.Q) X) out.U_B out.S_B out.V_B

theorem isClassicalSubspaceOutput_def {n₁ n₂ R P n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ)
    (q : ℕ) (out : ClassicalSubspaceOutput n₁ n₂ R P n₃) :
    IsClassicalSubspaceOutput X B q out ↔
      Matrix.IsThinTQR (classicalSubspaceIterate X B q) out.Q out.R_qr ∧
        Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose out.Q) X)
          out.U_B out.S_B out.V_B := by
  exact Iff.rfl

@[simp, grind =]
theorem isClassicalSubspaceOutput_iff {n₁ n₂ R P n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {q : ℕ} {out : ClassicalSubspaceOutput n₁ n₂ R P n₃} :
    IsClassicalSubspaceOutput X B q out ↔
      Matrix.IsThinTQR (classicalSubspaceIterate X B q) out.Q out.R_qr ∧
        Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose out.Q) X)
          out.U_B out.S_B out.V_B := by
  exact Iff.rfl

/-- Rank-`R` truncated T-SVD approximation `(Q * U_B)(:, 1:R, :) * S_B(1:R, 1:R, :) *
V_B(:, 1:R, :)ᵀ` returned by Algorithm 4 (lines 483--484). -/
def classicalSubspaceApprox {n₁ n₂ R P n₃ : ℕ}
    (out : ClassicalSubspaceOutput n₁ n₂ R P n₃)
    (hR₁ : R ≤ P + R) (hR₂ : R ≤ n₂) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  let U_hat := Matrix.tMul out.Q out.U_B
  Matrix.tMul
    (Matrix.tMul (takeLateral R hR₁ U_hat)
      (fun k ↦ (out.S_B k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
    (Matrix.tTranspose (takeLateral R hR₂ out.V_B))

theorem classicalSubspaceApprox_def {n₁ n₂ R P n₃ : ℕ}
    (out : ClassicalSubspaceOutput n₁ n₂ R P n₃)
    (hR₁ : R ≤ P + R) (hR₂ : R ≤ n₂) :
    classicalSubspaceApprox out hR₁ hR₂ =
      let U_hat := Matrix.tMul out.Q out.U_B
      Matrix.tMul
        (Matrix.tMul (takeLateral R hR₁ U_hat)
          (fun k ↦ (out.S_B k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
        (Matrix.tTranspose (takeLateral R hR₂ out.V_B)) := by
  rfl

/-- The rank-`R` approximation produced by Algorithm 4 factors as
`Q * truncTSVD out.U_B out.S_B out.V_B R hR₁ hR₂`. -/
theorem classicalSubspaceApprox_eq_tMul_truncTSVD {n₁ n₂ R P n₃ : ℕ} [NeZero n₃]
    (out : ClassicalSubspaceOutput n₁ n₂ R P n₃)
    (hR₁ : R ≤ P + R) (hR₂ : R ≤ n₂) :
    classicalSubspaceApprox out hR₁ hR₂ =
      Matrix.tMul out.Q (truncTSVD out.U_B out.S_B out.V_B R hR₁ hR₂) := by
  rw [classicalSubspaceApprox_def, truncTSVD_def]
  dsimp only
  rw [takeLateral_tMul_left]
  simp only [Matrix.tMul_assoc]

/-- Existence of a valid Algorithm 4 output whenever `P + R ≤ n₁`. -/
theorem exists_classicalSubspaceOutput {n₁ n₂ R P n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ)
    (q : ℕ) (hPR : P + R ≤ n₁) :
    ∃ out : ClassicalSubspaceOutput n₁ n₂ R P n₃,
      IsClassicalSubspaceOutput X B q out := by
  obtain ⟨Q, R_qr, hQR, _⟩ := Matrix.exists_thinTQR hPR (classicalSubspaceIterate X B q)
  obtain ⟨U_B, S_B, V_B, hSVD⟩ :=
    Matrix.exists_orderedFullTSVD (Matrix.tMul (Matrix.tTranspose Q) X)
  exact ⟨⟨Q, R_qr, U_B, S_B, V_B⟩, hQR, hSVD⟩

/-- The rank-`R` approximation produced by Algorithm 4 has tubal rank at most `R`. -/
theorem tubalRank_classicalSubspaceApprox_le {n₁ n₂ R P n₃ : ℕ} [NeZero n₃]
    (out : ClassicalSubspaceOutput n₁ n₂ R P n₃)
    (hR₁ : R ≤ P + R) (hR₂ : R ≤ n₂) :
    Matrix.tubalRank (classicalSubspaceApprox out hR₁ hR₂) ≤ R := by
  rw [classicalSubspaceApprox_eq_tMul_truncTSVD]
  exact (Matrix.tubalRank_tMul_le out.Q _).trans
    ((min_le_right _ _).trans (tubalRank_truncTSVD_le out.U_B out.S_B out.V_B R hR₁ hR₂))

/-! ### 2. Randomized Block Krylov Method (Algorithm 5 ) and `\eqref{mn27}` -/

/-- Individual Krylov blocks `K_i` of the proposed randomized block Krylov method
(Algorithm 5 , lines 498--501): `K_0 = X * B` and
`K_{i+1} = (X * Xᵀ) * K_i`. -/
def blockKrylovBlock {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) :
    ℕ → Fin n₃ → Matrix (Fin n₁) (Fin l) R
  | 0 => Matrix.tMul X B
  | i + 1 => Matrix.tMul (Matrix.tMul X (Matrix.tTranspose X)) (blockKrylovBlock X B i)

@[simp, grind =]
theorem blockKrylovBlock_zero {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) :
    blockKrylovBlock X B 0 = Matrix.tMul X B := by rfl

@[simp, grind =]
theorem blockKrylovBlock_succ {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (i : ℕ) :
    blockKrylovBlock X B (i + 1) =
      Matrix.tMul (Matrix.tMul X (Matrix.tTranspose X)) (blockKrylovBlock X B i) := by rfl

/-- Closed-form power expression `K_i = (X * Xᵀ)^i * (X * B)` for the `i`-th Krylov block. -/
theorem blockKrylovBlock_eq_tPow {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (i : ℕ) :
    blockKrylovBlock X B i =
      Matrix.tMul (tPow (Matrix.tMul X (Matrix.tTranspose X)) i) (Matrix.tMul X B) := by
  induction i with
  | zero => rw [blockKrylovBlock_zero, tPow_zero, Matrix.tIdentity_tMul]
  | succ i ih => rw [blockKrylovBlock_succ, ih, ← Matrix.tMul_assoc, ← tPow_succ']

/-- Each block `K_i` in Algorithm 5 coincides with the `i`-th iterate `Y_i` of Algorithm 4. -/
theorem blockKrylovBlock_eq_classicalSubspaceIterate {n₁ n₂ l n₃ : ℕ} [NeZero n₃]
    {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (i : ℕ) :
    blockKrylovBlock X B i = classicalSubspaceIterate X B i := by
  rw [blockKrylovBlock_eq_tPow, classicalSubspaceIterate_eq_tPow]

/-- Concatenated block Krylov tensor `K = [K_0, K_1, ..., K_q]` of order `q`
(Algorithm 5 , line 502). -/
def blockKrylovK {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (q : ℕ) :
    Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * l)) R :=
  hCatFamily fun i : Fin (q + 1) ↦ blockKrylovBlock X B i.1

theorem blockKrylovK_def {n₁ n₂ l n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (q : ℕ) :
    blockKrylovK X B q = hCatFamily fun i : Fin (q + 1) ↦ blockKrylovBlock X B i.1 := by rfl

/-- Unsketched Krylov basis tensor `Z = [X, (X * Xᵀ) * X, ..., (X * Xᵀ)^q * X]`
(lines 615 and 687). -/
def blockKrylovZ {n₁ n₂ n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (q : ℕ) :
    Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * n₂)) R :=
  hCatFamily fun i : Fin (q + 1) ↦ Matrix.tMul (tPow (Matrix.tMul X (Matrix.tTranspose X)) i.1) X

theorem blockKrylovZ_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (q : ℕ) :
    blockKrylovZ X q =
      hCatFamily fun i : Fin (q + 1) ↦
        Matrix.tMul (tPow (Matrix.tMul X (Matrix.tTranspose X)) i.1) X := by rfl

/-- **Unnumbered block Krylov relation (, lines 676--686)**:
`K = Z * diag(B, B, ..., B)`. -/
theorem blockKrylovK_eq_blockKrylovZ_tMul_tBlockDiag {n₁ n₂ l n₃ : ℕ} [NeZero n₃]
    {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin l) R) (q : ℕ) :
    blockKrylovK X B q =
      Matrix.tMul (blockKrylovZ X q) (tBlockDiag fun _ : Fin (q + 1) ↦ B) := by
  rw [blockKrylovK_def, blockKrylovZ_def, tMul_hCatFamily_tBlockDiag]
  congr 1
  funext i
  rw [blockKrylovBlock_eq_tPow, Matrix.tMul_assoc]

/-- Output factors `(Q, R_qr, U_C, S_C, V_C)` produced by the proposed randomized block Krylov
method (Algorithm 5 ). -/
@[ext]
structure BlockKrylovOutput (n₁ n₂ R P q n₃ : ℕ) where
  /-- Orthonormal lateral-slice basis `Q` of the block Krylov tensor `K`. -/
  Q : Fin n₃ → Matrix (Fin n₁) (Fin ((q + 1) * (P + R))) ℝ
  /-- Upper-trapezoidal T-QR factor `R_qr` of `K = Q * R_qr`. -/
  R_qr : Fin n₃ → Matrix (Fin ((q + 1) * (P + R))) (Fin ((q + 1) * (P + R))) ℝ
  /-- Left orthogonal factor of the ordered full T-SVD of `C = Qᵀ * X`. -/
  U_C : Fin n₃ → Matrix (Fin ((q + 1) * (P + R))) (Fin ((q + 1) * (P + R))) ℝ
  /-- Middle f-diagonal singular-tube factor of the ordered full T-SVD of `C = Qᵀ * X`. -/
  S_C : Fin n₃ → Matrix (Fin ((q + 1) * (P + R))) (Fin n₂) ℝ
  /-- Right orthogonal factor of the ordered full T-SVD of `C = Qᵀ * X`. -/
  V_C : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ

/-- Specification predicate for Algorithm 5 given data tensor `X`, test sketch
`B`, and Krylov degree `q`. -/
def IsBlockKrylovOutput {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ)
    (out : BlockKrylovOutput n₁ n₂ R P q n₃) : Prop :=
  Matrix.IsThinTQR (blockKrylovK X B q) out.Q out.R_qr ∧
    Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose out.Q) X) out.U_C out.S_C out.V_C

theorem isBlockKrylovOutput_def {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ)
    (out : BlockKrylovOutput n₁ n₂ R P q n₃) :
    IsBlockKrylovOutput X B out ↔
      Matrix.IsThinTQR (blockKrylovK X B q) out.Q out.R_qr ∧
        Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose out.Q) X)
          out.U_C out.S_C out.V_C := by
  exact Iff.rfl

@[simp, grind =]
theorem isBlockKrylovOutput_iff {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ}
    {out : BlockKrylovOutput n₁ n₂ R P q n₃} :
    IsBlockKrylovOutput X B out ↔
      Matrix.IsThinTQR (blockKrylovK X B q) out.Q out.R_qr ∧
        Matrix.IsOrderedFullTSVD (Matrix.tMul (Matrix.tTranspose out.Q) X)
          out.U_C out.S_C out.V_C := by
  exact Iff.rfl

/-- Rank-`R` truncated T-SVD approximation `Û_R * Ŝ_R * V̂_Rᵀ` returned by Algorithm 5
(lines 506--507), with `Û = Q * U_C`. -/
def blockKrylovApprox {n₁ n₂ R P q n₃ : ℕ}
    (out : BlockKrylovOutput n₁ n₂ R P q n₃)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hR₂ : R ≤ n₂) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  let U_hat := Matrix.tMul out.Q out.U_C
  Matrix.tMul
    (Matrix.tMul (takeLateral R hR₁ U_hat)
      (fun k ↦ (out.S_C k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
    (Matrix.tTranspose (takeLateral R hR₂ out.V_C))

theorem blockKrylovApprox_def {n₁ n₂ R P q n₃ : ℕ}
    (out : BlockKrylovOutput n₁ n₂ R P q n₃)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hR₂ : R ≤ n₂) :
    blockKrylovApprox out hR₁ hR₂ =
      let U_hat := Matrix.tMul out.Q out.U_C
      Matrix.tMul
        (Matrix.tMul (takeLateral R hR₁ U_hat)
          (fun k ↦ (out.S_C k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
        (Matrix.tTranspose (takeLateral R hR₂ out.V_C)) := by
  rfl

/-- The rank-`R` approximation produced by Algorithm 5 factors as
`Q * truncTSVD out.U_C out.S_C out.V_C R hR₁ hR₂`. -/
theorem blockKrylovApprox_eq_tMul_truncTSVD {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    (out : BlockKrylovOutput n₁ n₂ R P q n₃)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hR₂ : R ≤ n₂) :
    blockKrylovApprox out hR₁ hR₂ =
      Matrix.tMul out.Q (truncTSVD out.U_C out.S_C out.V_C R hR₁ hR₂) := by
  rw [blockKrylovApprox_def, truncTSVD_def]
  dsimp only
  rw [takeLateral_tMul_left]
  simp only [Matrix.tMul_assoc]

/-- Existence of a valid Algorithm 5 output whenever
`(q + 1) * (P + R) ≤ n₁`. -/
theorem exists_blockKrylovOutput {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (B : Fin n₃ → Matrix (Fin n₂) (Fin (P + R)) ℝ)
    (hPR : (q + 1) * (P + R) ≤ n₁) :
    ∃ out : BlockKrylovOutput n₁ n₂ R P q n₃, IsBlockKrylovOutput X B out := by
  obtain ⟨Q, R_qr, hQR, _⟩ := Matrix.exists_thinTQR hPR (blockKrylovK X B q)
  obtain ⟨U_C, S_C, V_C, hSVD⟩ :=
    Matrix.exists_orderedFullTSVD (Matrix.tMul (Matrix.tTranspose Q) X)
  exact ⟨⟨Q, R_qr, U_C, S_C, V_C⟩, hQR, hSVD⟩

/-- The rank-`R` approximation produced by Algorithm 5 has tubal rank at most `R`. -/
theorem tubalRank_blockKrylovApprox_le {n₁ n₂ R P q n₃ : ℕ} [NeZero n₃]
    (out : BlockKrylovOutput n₁ n₂ R P q n₃)
    (hR₁ : R ≤ (q + 1) * (P + R)) (hR₂ : R ≤ n₂) :
    Matrix.tubalRank (blockKrylovApprox out hR₁ hR₂) ≤ R := by
  rw [blockKrylovApprox_eq_tMul_truncTSVD]
  exact (Matrix.tubalRank_tMul_le out.Q _).trans
    ((min_le_right _ _).trans (tubalRank_truncTSVD_le out.U_C out.S_C out.V_C R hR₁ hR₂))

/-! ### 3. Concrete Non-Degenerate `3 × 3 × 3` Witness Definitions and Full-Rank Lemma -/

/-- Orthogonal `3 × 3` Givens rotation matrix with rational entries `3/5` and `4/5`. -/
noncomputable def witnessOrthMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, 4 / 5, 0; -4 / 5, 3 / 5, 0; 0, 0, 1]

theorem witnessOrthMat3_def :
    witnessOrthMat3 = !![3 / 5, 4 / 5, 0; -4 / 5, 3 / 5, 0; 0, 0, 1] := by rfl

/-- Square `3 × 3 × 3` T-orthogonal tensor supported on frontal slice `0` via
`witnessOrthMat3`. -/
noncomputable def witnessOrth3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun k ↦ if (k : ℕ) = 0 then witnessOrthMat3 else 0

theorem witnessOrth3_def :
    witnessOrth3 = fun k : Fin 3 ↦ if (k : ℕ) = 0 then witnessOrthMat3 else 0 := by rfl

/-- `witnessOrth3` is T-orthogonal (`Matrix.IsTOrthogonal`). -/
theorem isTOrthogonal_witnessOrth3 : Matrix.IsTOrthogonal witnessOrth3 := by
  rw [Matrix.isTOrthogonal_iff]
  constructor <;> ext k i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [witnessOrth3_def, witnessOrthMat3_def, Matrix.tMul_entry, Matrix.tTranspose_apply,
      Matrix.tIdentity_apply, Fin.sum_univ_three] <;>
    norm_num

/-- Non-degenerate `3 × 3 × 3` f-diagonal real tensor with frontal slices `diag(3, 2, 1)`,
`diag(1, 1, 0)`, and `diag(0, 0, 1)`. -/
def witnessDiag3x3x3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun k ↦
    match k with
    | ⟨0, _⟩ => Matrix.diagonal ![3, 2, 1]
    | ⟨1, _⟩ => Matrix.diagonal ![1, 1, 0]
    | ⟨2, _⟩ => Matrix.diagonal ![0, 0, 1]

theorem witnessDiag3x3x3_def :
    witnessDiag3x3x3 = fun k : Fin 3 ↦
      match k with
      | ⟨0, _⟩ => Matrix.diagonal ![3, 2, 1]
      | ⟨1, _⟩ => Matrix.diagonal ![1, 1, 0]
      | ⟨2, _⟩ => Matrix.diagonal ![0, 0, 1] := by rfl

/-- `witnessDiag3x3x3` is f-diagonal. -/
theorem isFDiagonal_witnessDiag3x3x3 : Matrix.IsFDiagonal witnessDiag3x3x3 := by
  rw [Matrix.isFDiagonal_iff]
  intro k i j hij
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [witnessDiag3x3x3_def]

/-- Non-diagonal, full-tubal-rank `3 × 3 × 3` real tensor
`witnessOrth3 * (witnessDiag3x3x3 * witnessOrth3ᵀ)`. -/
noncomputable def witnessTensor3x3x3 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.tMul witnessOrth3 (Matrix.tMul witnessDiag3x3x3 (Matrix.tTranspose witnessOrth3))

theorem witnessTensor3x3x3_def :
    witnessTensor3x3x3 =
      Matrix.tMul witnessOrth3 (Matrix.tMul witnessDiag3x3x3 (Matrix.tTranspose witnessOrth3)) := by
  rfl

/-- The `(0, 1)` entry on frontal slice `0` of `witnessTensor3x3x3` equals `-12/25 ≠ 0`,
demonstrating that `witnessTensor3x3x3` is non-diagonal and nonzero. -/
theorem witnessTensor3x3x3_zero_zero_one : witnessTensor3x3x3 0 0 1 = -12 / 25 := by
  simp [witnessTensor3x3x3_def, witnessOrth3_def, witnessOrthMat3_def, witnessDiag3x3x3_def,
    Matrix.tMul_entry, Matrix.tTranspose_apply, Fin.sum_univ_three]
  norm_num

/-- `witnessTensor3x3x3` is nonzero. -/
theorem witnessTensor3x3x3_ne_zero : witnessTensor3x3x3 ≠ 0 := by
  intro h
  have h01 := congrFun₂ (congrFun h 0) 0 1
  rw [witnessTensor3x3x3_zero_zero_one] at h01
  norm_num at h01

/-- `witnessTensor3x3x3` has full tubal rank `3`. -/
theorem tubalRank_witnessTensor3x3x3 : Matrix.tubalRank witnessTensor3x3x3 = 3 := by
  refine le_antisymm ((Matrix.tubalRank_le_min witnessTensor3x3x3).trans (by decide)) ?_
  have hle_rank := Matrix.rank_tFftReal_le_tubalRank witnessTensor3x3x3 0
  have hfft_orth : Matrix.tFftReal witnessOrth3 0 = witnessOrthMat3.map Complex.ofReal := by
    rw [Matrix.tFftReal_apply_zero, Fin.sum_univ_three]
    simp [witnessOrth3_def]
  have hfft_diag : Matrix.tFftReal witnessDiag3x3x3 0 = Matrix.diagonal ![(4 : ℂ), 3, 2] := by
    rw [Matrix.tFftReal_apply_zero, Fin.sum_univ_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessDiag3x3x3_def] <;> norm_num
  have hfft_w : Matrix.tFftReal witnessTensor3x3x3 0 =
      (witnessOrthMat3.map Complex.ofReal) * Matrix.diagonal ![(4 : ℂ), 3, 2] *
        (witnessOrthMat3.map Complex.ofReal)ᴴ := by
    rw [witnessTensor3x3x3_def, Matrix.tFftReal_tMul, Matrix.tFftReal_tMul,
      Matrix.tFftReal_tTranspose, hfft_orth, hfft_diag, Matrix.mul_assoc]
  have hUhU :
      (witnessOrthMat3.map Complex.ofReal)ᴴ * (witnessOrthMat3.map Complex.ofReal) = 1 := by
    have horth_fft : Matrix.tFftReal witnessOrth3 0 ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
      Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp isTOrthogonal_witnessOrth3 0
    rw [hfft_orth] at horth_fft
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp horth_fft
  have hD_eq : Matrix.diagonal ![(4 : ℂ), 3, 2] =
      (witnessOrthMat3.map Complex.ofReal)ᴴ * Matrix.tFftReal witnessTensor3x3x3 0 *
        (witnessOrthMat3.map Complex.ofReal) := by
    rw [hfft_w, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU, Matrix.one_mul,
      Matrix.mul_assoc, hUhU, Matrix.mul_one]
  have hD_rank : (Matrix.diagonal ![(4 : ℂ), 3, 2]).rank = 3 := by
    rw [Matrix.rank_diagonal]
    have huniv :
        (Finset.univ.filter fun i : Fin 3 ↦ (![(4 : ℂ), 3, 2]) i ≠ 0) = Finset.univ := by
      ext i
      fin_cases i <;> simp
    rw [Fintype.card_subtype, huniv, Finset.card_univ, Fintype.card_fin]
  have hle3 : 3 ≤ (Matrix.tFftReal witnessTensor3x3x3 0).rank := by
    calc
      3 = (Matrix.diagonal ![(4 : ℂ), 3, 2]).rank := hD_rank.symm
      _ = ((witnessOrthMat3.map Complex.ofReal)ᴴ * Matrix.tFftReal witnessTensor3x3x3 0 *
            (witnessOrthMat3.map Complex.ofReal)).rank := by rw [hD_eq]
      _ ≤ ((witnessOrthMat3.map Complex.ofReal)ᴴ * Matrix.tFftReal witnessTensor3x3x3 0).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.tFftReal witnessTensor3x3x3 0).rank := Matrix.rank_mul_le_right _ _
  exact hle3.trans hle_rank

/-- Concrete `3 × 2 × 3` test sketch tensor supported on frontal slice `0`. -/
def witnessSketch3x2x3 : Fin 3 → Matrix (Fin 3) (Fin 2) ℝ :=
  fun k ↦ if (k : ℕ) = 0 then !![1, 0; 0, 1; 0, 0] else 0

theorem witnessSketch3x2x3_def :
    witnessSketch3x2x3 = fun k : Fin 3 ↦ if (k : ℕ) = 0 then !![1, 0; 0, 1; 0, 0] else 0 := by
  rfl

end Papers.arxiv_2504_04989
