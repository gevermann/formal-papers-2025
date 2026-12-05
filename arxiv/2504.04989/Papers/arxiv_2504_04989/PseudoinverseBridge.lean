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

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Pseudoinverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.TSVD
public import Papers.arxiv_2504_04989.Projections

/-!
# Fast Tensor Moore–Penrose Pseudoinverse, Projections, and Repaired Equation `(3)`

Refactors the fast half-spectrum tensor Moore–Penrose algorithm (Algorithm 3), the induced
T-orthogonal range/support projections, and the repaired Equation `(3)` formulas
of `arXiv:2504.04989` onto the canonical `PaperLib.NumericalAnalysis.LinearAlgebra.TProduct`
carriers (`Matrix.IsTMoorePenroseReal`, `Matrix.tMoorePenroseReal`, `Matrix.IsTInvertible`,
`Matrix.tInvReal`, `Matrix.IsFullTSVD`) under standard Lean axioms.

## Main declarations

1. **Algorithm 3**:
   `fastTPinv`, `fastTPinv_def`, `fastTPinv_eq_tMoorePenroseReal`,
   `isTMoorePenroseReal_fastTPinv`, `tFftReal_fastTPinv`.
2. **Moore–Penrose T-orthogonal projections**:
   `isTOrthogonalProjection_tMul_tMoorePenroseReal`,
   `isTOrthogonalProjection_tMoorePenroseReal_tMul`,
   `isTOrthogonalProjection_tIdentity_sub_tMul_tMoorePenroseReal`,
   `isTOrthogonalProjection_tIdentity_sub_tMoorePenroseReal_tMul`.
3. **Repaired Equation `(3)`**:
   `tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv`,
   `tMul_tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv`,
   `tMoorePenroseReal_tMul_eq_of_isTOrthonormalCols_mul_inv`,
   `tMoorePenroseReal_eq_of_isTOrthonormalCols_of_isTInvertible`,
   `tMoorePenroseReal_eq_of_isFullTSVD`, `tMul_tMoorePenroseReal_eq_of_isFullTSVD`,
   `tMoorePenroseReal_tMul_eq_of_isFullTSVD`.

## Source correspondence

- `elsarticle-template-num.tex`:
  - Definition 11 (Section 2, lines 377--384): `Matrix.IsTMoorePenroseReal`,
    `Matrix.tMoorePenroseReal`.
  - Equation `(3)` (, lines 385--389):
    `tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv`,
    `tMul_tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv`,
    `tMoorePenroseReal_tMul_eq_of_isTOrthonormalCols_mul_inv`,
    `tMoorePenroseReal_eq_of_isFullTSVD`, `tMul_tMoorePenroseReal_eq_of_isFullTSVD`,
    `tMoorePenroseReal_tMul_eq_of_isFullTSVD`.
  - Algorithm 3 (, lines 437--453): `fastTPinv`, `fastTPinv_eq_tMoorePenroseReal`,
    `isTMoorePenroseReal_fastTPinv`.

## Formalization Notes

See `README.md#formalization-notes` for the full-factor vs. reduced-rank correction to
Equation `(3)`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2504_04989

/-! ### 1. Algorithm 3: fast half-spectrum Moore–Penrose pseudoinverse -/

/-- Fast half-spectrum Fourier-domain Moore–Penrose pseudoinverse (Algorithm 3 ).
-/
noncomputable def fastTPinv {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Fin n₃ → Matrix (Fin n₂) (Fin n₁) ℝ :=
  Matrix.tIfftReal (Matrix.tConjSymmLift fun ξ ↦ (Matrix.tFftReal A ξ).pinv)

theorem fastTPinv_def {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    fastTPinv A =
      Matrix.tIfftReal (Matrix.tConjSymmLift fun ξ ↦ (Matrix.tFftReal A ξ).pinv) := by
  rfl

/-- **Algorithm 3**: the half-spectrum Fourier pseudoinverse `fastTPinv A`
coincides with `Matrix.tMoorePenroseReal A`. -/
theorem fastTPinv_eq_tMoorePenroseReal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    fastTPinv A = Matrix.tMoorePenroseReal A := by
  rw [fastTPinv_def, Matrix.tConjSymmLift_eq_self (Matrix.isConjSymmFreq_pinv_tFftReal A),
    Matrix.tMoorePenroseReal_def]

/-- `fastTPinv A` satisfies the four real tensor Moore–Penrose Penrose equations. -/
theorem isTMoorePenroseReal_fastTPinv {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.IsTMoorePenroseReal A (fastTPinv A) := by
  rw [fastTPinv_eq_tMoorePenroseReal]
  exact Matrix.isTMoorePenroseReal_tMoorePenroseReal A

theorem tFftReal_fastTPinv {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) (ξ : Fin n₃) :
    Matrix.tFftReal (fastTPinv A) ξ = (Matrix.tFftReal A ξ).pinv := by
  rw [fastTPinv_eq_tMoorePenroseReal, Matrix.tFftReal_tMoorePenroseReal]

/-! ### 2. T-orthogonal projections induced by `Matrix.tMoorePenroseReal` -/

/-- `A * A†` is a T-orthogonal projection. -/
theorem isTOrthogonalProjection_tMul_tMoorePenroseReal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsTOrthogonalProjection (Matrix.tMul A (Matrix.tMoorePenroseReal A)) := by
  have hMP := Matrix.isTMoorePenroseReal_iff.mp (Matrix.isTMoorePenroseReal_tMoorePenroseReal A)
  rw [isTOrthogonalProjection_iff, Matrix.isTSymmetric_iff, isTProjection_iff]
  refine ⟨hMP.2.2.1, ?_⟩
  rw [← Matrix.tMul_assoc, hMP.1]

/-- `A† * A` is a T-orthogonal projection. -/
theorem isTOrthogonalProjection_tMoorePenroseReal_tMul {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsTOrthogonalProjection (Matrix.tMul (Matrix.tMoorePenroseReal A) A) := by
  have hMP := Matrix.isTMoorePenroseReal_iff.mp (Matrix.isTMoorePenroseReal_tMoorePenroseReal A)
  rw [isTOrthogonalProjection_iff, Matrix.isTSymmetric_iff, isTProjection_iff]
  refine ⟨hMP.2.2.2, ?_⟩
  rw [← Matrix.tMul_assoc, hMP.2.1]

/-- `I - A * A†` is a T-orthogonal projection onto the orthogonal complement of `Range(A)`. -/
theorem isTOrthogonalProjection_tIdentity_sub_tMul_tMoorePenroseReal {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsTOrthogonalProjection
      (Matrix.tIdentity (Fin n₁) n₃ ℝ - Matrix.tMul A (Matrix.tMoorePenroseReal A)) :=
  (isTOrthogonalProjection_tMul_tMoorePenroseReal A).tIdentity_sub

/-- `I - A† * A` is a T-orthogonal projection onto the kernel of `A`. -/
theorem isTOrthogonalProjection_tIdentity_sub_tMoorePenroseReal_tMul {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    IsTOrthogonalProjection
      (Matrix.tIdentity (Fin n₂) n₃ ℝ - Matrix.tMul (Matrix.tMoorePenroseReal A) A) :=
  (isTOrthogonalProjection_tMoorePenroseReal_tMul A).tIdentity_sub

/-! ### 3. Repaired Equation `(3)`: reduced-rank and full T-SVD formulas -/

/-- Closed-form tensor Moore–Penrose pseudoinverse for a reduced-rank factorization
`A = U_r * S_r * V_rᵀ` with `Matrix.IsTOrthonormalCols U_r`, `Matrix.IsTOrthonormalCols V_r`,
and two-sided invertible `S_r` (repaired Equation `(3)` ). -/
theorem tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_r : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ}
    {S_r S_r_inv : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {V_r : Fin n₃ → Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Matrix.IsTOrthonormalCols U_r) (hV : Matrix.IsTOrthonormalCols V_r)
    (hS₁ : Matrix.tMul S_r S_r_inv = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hS₂ : Matrix.tMul S_r_inv S_r = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hA : A = Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) :
    Matrix.tMoorePenroseReal A =
      Matrix.tMul (Matrix.tMul V_r S_r_inv) (Matrix.tTranspose U_r) := by
  let G : Fin n₃ → Matrix (Fin n₂) (Fin n₁) ℝ :=
    Matrix.tMul (Matrix.tMul V_r S_r_inv) (Matrix.tTranspose U_r)
  have hUU := Matrix.isTOrthonormalCols_iff.mp hU
  have hVV := Matrix.isTOrthonormalCols_iff.mp hV
  have hAG : Matrix.tMul A G = Matrix.tMul U_r (Matrix.tTranspose U_r) := by
    calc
      Matrix.tMul A G =
          Matrix.tMul U_r
            (Matrix.tMul S_r
              (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V_r) V_r)
                (Matrix.tMul S_r_inv (Matrix.tTranspose U_r)))) := by
        rw [hA]; dsimp only [G]; simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul U_r (Matrix.tMul (Matrix.tMul S_r S_r_inv) (Matrix.tTranspose U_r)) := by
        rw [hVV, Matrix.tIdentity_tMul, Matrix.tMul_assoc]
      _ = Matrix.tMul U_r (Matrix.tTranspose U_r) := by
        rw [hS₁, Matrix.tIdentity_tMul]
  have hGA : Matrix.tMul G A = Matrix.tMul V_r (Matrix.tTranspose V_r) := by
    calc
      Matrix.tMul G A =
          Matrix.tMul V_r
            (Matrix.tMul S_r_inv
              (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U_r) U_r)
                (Matrix.tMul S_r (Matrix.tTranspose V_r)))) := by
        rw [hA]; dsimp only [G]; simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul V_r (Matrix.tMul (Matrix.tMul S_r_inv S_r) (Matrix.tTranspose V_r)) := by
        rw [hUU, Matrix.tIdentity_tMul, Matrix.tMul_assoc]
      _ = Matrix.tMul V_r (Matrix.tTranspose V_r) := by
        rw [hS₂, Matrix.tIdentity_tMul]
  refine Matrix.tMoorePenroseReal_eq_iff.mpr ?_
  refine (Matrix.isTMoorePenroseReal_iff).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, hA]
    calc
      Matrix.tMul (Matrix.tMul U_r (Matrix.tTranspose U_r))
          (Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) =
        Matrix.tMul U_r
          (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U_r) U_r)
            (Matrix.tMul S_r (Matrix.tTranspose V_r))) := by
        simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r) := by
        rw [hUU, Matrix.tIdentity_tMul, Matrix.tMul_assoc]
  · rw [hGA]
    calc
      Matrix.tMul (Matrix.tMul V_r (Matrix.tTranspose V_r))
          (Matrix.tMul (Matrix.tMul V_r S_r_inv) (Matrix.tTranspose U_r)) =
        Matrix.tMul V_r
          (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V_r) V_r)
            (Matrix.tMul S_r_inv (Matrix.tTranspose U_r))) := by
        simp only [Matrix.tMul_assoc]
      _ = G := by
        rw [hVV, Matrix.tIdentity_tMul, ← Matrix.tMul_assoc]
  · rw [hAG, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose]
  · rw [hGA, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose]

/-- **Repaired Equation `(3)` (, left projector)**: for a reduced-rank
factorization `A = U_r * S_r * V_rᵀ` with `IsTOrthonormalCols U_r`, `IsTOrthonormalCols V_r`,
and invertible `S_r`, `A * A† = U_r * U_rᵀ`. -/
theorem tMul_tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_r : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ}
    {S_r S_r_inv : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {V_r : Fin n₃ → Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Matrix.IsTOrthonormalCols U_r) (hV : Matrix.IsTOrthonormalCols V_r)
    (hS₁ : Matrix.tMul S_r S_r_inv = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hS₂ : Matrix.tMul S_r_inv S_r = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hA : A = Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) :
    Matrix.tMul A (Matrix.tMoorePenroseReal A) = Matrix.tMul U_r (Matrix.tTranspose U_r) := by
  rw [tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv hU hV hS₁ hS₂ hA, hA]
  calc
    Matrix.tMul (Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r))
        (Matrix.tMul (Matrix.tMul V_r S_r_inv) (Matrix.tTranspose U_r)) =
      Matrix.tMul U_r
        (Matrix.tMul S_r
          (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V_r) V_r)
            (Matrix.tMul S_r_inv (Matrix.tTranspose U_r)))) := by
      simp only [Matrix.tMul_assoc]
    _ = Matrix.tMul U_r (Matrix.tMul (Matrix.tMul S_r S_r_inv) (Matrix.tTranspose U_r)) := by
      rw [Matrix.isTOrthonormalCols_iff.mp hV, Matrix.tIdentity_tMul, Matrix.tMul_assoc]
    _ = Matrix.tMul U_r (Matrix.tTranspose U_r) := by
      rw [hS₁, Matrix.tIdentity_tMul]

/-- **Repaired Equation `(3)` (, right projector)**: for a reduced-rank
factorization `A = U_r * S_r * V_rᵀ` with `IsTOrthonormalCols U_r`, `IsTOrthonormalCols V_r`,
and invertible `S_r`, `A† * A = V_r * V_rᵀ`. -/
theorem tMoorePenroseReal_tMul_eq_of_isTOrthonormalCols_mul_inv {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_r : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ}
    {S_r S_r_inv : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {V_r : Fin n₃ → Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Matrix.IsTOrthonormalCols U_r) (hV : Matrix.IsTOrthonormalCols V_r)
    (hS₁ : Matrix.tMul S_r S_r_inv = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hS₂ : Matrix.tMul S_r_inv S_r = Matrix.tIdentity (Fin r) n₃ ℝ)
    (hA : A = Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) :
    Matrix.tMul (Matrix.tMoorePenroseReal A) A = Matrix.tMul V_r (Matrix.tTranspose V_r) := by
  rw [tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv hU hV hS₁ hS₂ hA, hA]
  calc
    Matrix.tMul (Matrix.tMul (Matrix.tMul V_r S_r_inv) (Matrix.tTranspose U_r))
        (Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) =
      Matrix.tMul V_r
        (Matrix.tMul S_r_inv
          (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U_r) U_r)
            (Matrix.tMul S_r (Matrix.tTranspose V_r)))) := by
      simp only [Matrix.tMul_assoc]
    _ = Matrix.tMul V_r (Matrix.tMul (Matrix.tMul S_r_inv S_r) (Matrix.tTranspose V_r)) := by
      rw [Matrix.isTOrthonormalCols_iff.mp hU, Matrix.tIdentity_tMul, Matrix.tMul_assoc]
    _ = Matrix.tMul V_r (Matrix.tTranspose V_r) := by
      rw [hS₂, Matrix.tIdentity_tMul]

/-- Specialization of `tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv` using
`Matrix.IsTInvertible` and `Matrix.tInvReal`. -/
theorem tMoorePenroseReal_eq_of_isTOrthonormalCols_of_isTInvertible {n₁ n₂ r n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U_r : Fin n₃ → Matrix (Fin n₁) (Fin r) ℝ}
    {S_r : Fin n₃ → Matrix (Fin r) (Fin r) ℝ}
    {V_r : Fin n₃ → Matrix (Fin n₂) (Fin r) ℝ}
    (hU : Matrix.IsTOrthonormalCols U_r) (hV : Matrix.IsTOrthonormalCols V_r)
    (hS : Matrix.IsTInvertible S_r)
    (hA : A = Matrix.tMul (Matrix.tMul U_r S_r) (Matrix.tTranspose V_r)) :
    Matrix.tMoorePenroseReal A =
      Matrix.tMul (Matrix.tMul V_r (Matrix.tInvReal S_r)) (Matrix.tTranspose U_r) :=
  tMoorePenroseReal_eq_of_isTOrthonormalCols_mul_inv hU hV
    (Matrix.tMul_tInvReal_self hS) (Matrix.tInvReal_tMul_self hS) hA

/-- Full T-SVD Moore–Penrose formula: if `Matrix.IsFullTSVD A U S V`, then
`A† = V * S† * Uᵀ`. -/
theorem tMoorePenroseReal_eq_of_isFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD A U S V) :
    Matrix.tMoorePenroseReal A =
      Matrix.tMul (Matrix.tMul V (Matrix.tMoorePenroseReal S)) (Matrix.tTranspose U) := by
  obtain ⟨hU, _, hV, hA⟩ := Matrix.isFullTSVD_iff.mp hSVD
  have hUU := Matrix.isTOrthogonal_iff.mp hU
  have hVV := Matrix.isTOrthogonal_iff.mp hV
  have hSMP := Matrix.isTMoorePenroseReal_iff.mp (Matrix.isTMoorePenroseReal_tMoorePenroseReal S)
  let G : Fin n₃ → Matrix (Fin n₂) (Fin n₁) ℝ :=
    Matrix.tMul (Matrix.tMul V (Matrix.tMoorePenroseReal S)) (Matrix.tTranspose U)
  have hAG : Matrix.tMul A G =
      Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tMoorePenroseReal S)))
        (Matrix.tTranspose U) := by
    calc
      Matrix.tMul A G =
          Matrix.tMul (Matrix.tMul U S)
            (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V) V)
              (Matrix.tMul (Matrix.tMoorePenroseReal S) (Matrix.tTranspose U))) := by
        rw [hA]; dsimp only [G]; simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tMoorePenroseReal S)))
          (Matrix.tTranspose U) := by
        rw [hVV.1, Matrix.tIdentity_tMul]; simp only [Matrix.tMul_assoc]
  have hGA : Matrix.tMul G A =
      Matrix.tMul (Matrix.tMul V (Matrix.tMul (Matrix.tMoorePenroseReal S) S))
        (Matrix.tTranspose V) := by
    calc
      Matrix.tMul G A =
          Matrix.tMul (Matrix.tMul V (Matrix.tMoorePenroseReal S))
            (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) U)
              (Matrix.tMul S (Matrix.tTranspose V))) := by
        rw [hA]; dsimp only [G]; simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul V (Matrix.tMul (Matrix.tMoorePenroseReal S) S))
          (Matrix.tTranspose V) := by
        rw [hUU.1, Matrix.tIdentity_tMul]; simp only [Matrix.tMul_assoc]
  refine Matrix.tMoorePenroseReal_eq_iff.mpr ?_
  refine (Matrix.isTMoorePenroseReal_iff).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, hA]
    calc
      Matrix.tMul
          (Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tMoorePenroseReal S)))
            (Matrix.tTranspose U))
          (Matrix.tMul (Matrix.tMul U S) (Matrix.tTranspose V)) =
        Matrix.tMul U
          (Matrix.tMul (Matrix.tMul S (Matrix.tMoorePenroseReal S))
            (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) U)
              (Matrix.tMul S (Matrix.tTranspose V)))) := by
        simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul U (Matrix.tMul (Matrix.tMul S (Matrix.tMoorePenroseReal S)) S))
          (Matrix.tTranspose V) := by
        rw [hUU.1, Matrix.tIdentity_tMul]; simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul (Matrix.tMul U S) (Matrix.tTranspose V) := by
        rw [hSMP.1]
  · rw [hGA]
    calc
      Matrix.tMul
          (Matrix.tMul (Matrix.tMul V (Matrix.tMul (Matrix.tMoorePenroseReal S) S))
            (Matrix.tTranspose V))
          G =
        Matrix.tMul V
          (Matrix.tMul (Matrix.tMul (Matrix.tMoorePenroseReal S) S)
            (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V) V)
              (Matrix.tMul (Matrix.tMoorePenroseReal S) (Matrix.tTranspose U)))) := by
        dsimp only [G]; simp only [Matrix.tMul_assoc]
      _ = Matrix.tMul
          (Matrix.tMul V (Matrix.tMul (Matrix.tMul (Matrix.tMoorePenroseReal S) S)
            (Matrix.tMoorePenroseReal S)))
          (Matrix.tTranspose U) := by
        rw [hVV.1, Matrix.tIdentity_tMul]; simp only [Matrix.tMul_assoc]
      _ = G := by
        rw [hSMP.2.1]
  · rw [hAG, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose,
      hSMP.2.2.1]
    simp only [Matrix.tMul_assoc]
  · rw [hGA, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul, Matrix.tTranspose_tTranspose,
      hSMP.2.2.2]
    simp only [Matrix.tMul_assoc]

/-- **Repaired Equation `(3)` (, full T-SVD left projector)**: for any full T-SVD
`Matrix.IsFullTSVD A U S V`, `A * A† = U * (S * S†) * Uᵀ`. -/
theorem tMul_tMoorePenroseReal_eq_of_isFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD A U S V) :
    Matrix.tMul A (Matrix.tMoorePenroseReal A) =
      Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tMoorePenroseReal S)))
        (Matrix.tTranspose U) := by
  have hMP := tMoorePenroseReal_eq_of_isFullTSVD hSVD
  obtain ⟨_, _, hV, hA⟩ := Matrix.isFullTSVD_iff.mp hSVD
  have hVV := Matrix.isTOrthogonal_iff.mp hV
  rw [hMP, hA]
  calc
    Matrix.tMul (Matrix.tMul (Matrix.tMul U S) (Matrix.tTranspose V))
        (Matrix.tMul (Matrix.tMul V (Matrix.tMoorePenroseReal S)) (Matrix.tTranspose U)) =
      Matrix.tMul (Matrix.tMul U S)
        (Matrix.tMul (Matrix.tMul (Matrix.tTranspose V) V)
          (Matrix.tMul (Matrix.tMoorePenroseReal S) (Matrix.tTranspose U))) := by
      simp only [Matrix.tMul_assoc]
    _ = Matrix.tMul (Matrix.tMul U (Matrix.tMul S (Matrix.tMoorePenroseReal S)))
        (Matrix.tTranspose U) := by
      rw [hVV.1, Matrix.tIdentity_tMul]; simp only [Matrix.tMul_assoc]

/-- **Repaired Equation `(3)` (, full T-SVD right projector)**: for any full T-SVD
`Matrix.IsFullTSVD A U S V`, `A† * A = V * (S† * S) * Vᵀ`. -/
theorem tMoorePenroseReal_tMul_eq_of_isFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD A U S V) :
    Matrix.tMul (Matrix.tMoorePenroseReal A) A =
      Matrix.tMul (Matrix.tMul V (Matrix.tMul (Matrix.tMoorePenroseReal S) S))
        (Matrix.tTranspose V) := by
  have hMP := tMoorePenroseReal_eq_of_isFullTSVD hSVD
  obtain ⟨hU, _, _, hA⟩ := Matrix.isFullTSVD_iff.mp hSVD
  have hUU := Matrix.isTOrthogonal_iff.mp hU
  rw [hMP, hA]
  calc
    Matrix.tMul (Matrix.tMul (Matrix.tMul V (Matrix.tMoorePenroseReal S)) (Matrix.tTranspose U))
        (Matrix.tMul (Matrix.tMul U S) (Matrix.tTranspose V)) =
      Matrix.tMul (Matrix.tMul V (Matrix.tMoorePenroseReal S))
        (Matrix.tMul (Matrix.tMul (Matrix.tTranspose U) U)
          (Matrix.tMul S (Matrix.tTranspose V))) := by
      simp only [Matrix.tMul_assoc]
    _ = Matrix.tMul (Matrix.tMul V (Matrix.tMul (Matrix.tMoorePenroseReal S) S))
        (Matrix.tTranspose V) := by
      rw [hUU.1, Matrix.tIdentity_tMul]; simp only [Matrix.tMul_assoc]

end Papers.arxiv_2504_04989
