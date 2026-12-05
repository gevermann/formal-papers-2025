module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2511_14651.MatrixDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Truncated Singular Value Decomposition: General Setup and Differentials

General algebraic setup and first-order curve differential identities for the truncated singular
value decomposition (tSVD) of complex matrices, formalizing Sections 2.1 and 2.2 of
`main.tex`.

## Main declarations

- **Semi-unitary and truncated SVD predicates**:
  - `IsSemiUnitary`, `isSemiUnitary_def`, `isSemiUnitary_iff`,
    `IsSemiUnitary.conjTranspose_mul`, `isSemiUnitary_one`,
    `IsSemiUnitary.mul`, `isSemiUnitary_submatrix_equiv`,
    `mem_unitaryGroup_iff_isSemiUnitary`, `isSemiUnitary_fromCols_iff`.
  - `IsTruncatedSVD`, `isTruncatedSVD_def`,
    `conjTranspose_mul_eq_zero_iff`, `IsTruncatedSVD.mk_of_leftOrth`,
    `IsTruncatedSVD.eq_add`, `IsTruncatedSVD.s_isDiag`,
    `IsTruncatedSVD.sPerp_isDiag`, `IsTruncatedSVD.s_nonneg`,
    `IsTruncatedSVD.sPerp_nonneg`, `IsTruncatedSVD.u_conjTranspose_mul`,
    `IsTruncatedSVD.v_conjTranspose_mul`,
    `IsTruncatedSVD.uPerp_conjTranspose_mul`,
    `IsTruncatedSVD.vPerp_conjTranspose_mul`,
    `IsTruncatedSVD.uPerp_conjTranspose_mul_u`,
    `IsTruncatedSVD.u_conjTranspose_mul_uPerp`,
    `IsTruncatedSVD.vPerp_conjTranspose_mul_v`,
    `IsTruncatedSVD.v_conjTranspose_mul_vPerp`.
- **Block SVD equivalence, direct-sum projectors, diagonal squaring, and existence**:
  - `fromCols_mul_fromBlocks_mul_conjTranspose_fromCols`,
    `fromCols_mul_conjTranspose_fromCols`,
    `conjTranspose_fromCols_mul_fromCols_eq_one_iff`,
    `isTruncatedSVD_iff_fullBlock`.
  - `fromBlocks_conjTranspose_mul_add_eq_one`,
    `fromBlocks_zero_conjTranspose_mul_eq_one_sub`,
    `IsTruncatedSVD.fromBlocks_u_add_uPerp_eq_one`,
    `IsTruncatedSVD.fromBlocks_v_add_vPerp_eq_one`,
    `IsTruncatedSVD.fromBlocks_uPerp_eq_one_sub`,
    `IsTruncatedSVD.fromBlocks_vPerp_eq_one_sub`.
  - `map_ofReal_eq_diagonal_of_isDiag`,
    `map_ofReal_mul_self_eq_diagonal_of_isDiag`,
    `sq_map_ofReal_eq_diagonal_of_isDiag`.
  - `exists_truncatedSVD`.
- **Section 2.2 curve differentiation and compact differential blocks**:
  - `hasDerivAt_truncatedSVD_eq`, `isTruncatedSVD_hasDerivAt_eq`,
    `isDiag_dS_of_isTruncatedSVD`, `isDiag_dSPerp_of_isTruncatedSVD`.
  - `conjTranspose_deriv_mul_add_eq_zero_of_isSemiUnitary`,
    `dU_conjTranspose_mul_add_eq_zero_of_isTruncatedSVD`,
    `dV_conjTranspose_mul_add_eq_zero_of_isTruncatedSVD`,
    `dUPerp_conjTranspose_mul_u_add_eq_zero_of_isTruncatedSVD`,
    `dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD`,
    `dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD`,
    `dV_conjTranspose_mul_vPerp_add_eq_zero_of_isTruncatedSVD`.
  - `svdU1`, `svdU1_def`, `svdU1_apply`,
    `svdU2`, `svdU2_def`, `svdU2_apply`,
    `svdV1`, `svdV1_def`, `svdV1_apply`,
    `svdV2`, `svdV2_def`, `svdV2_apply`,
    `conjTranspose_svdU1_eq_neg`, `conjTranspose_svdV1_eq_neg`,
    `conjTranspose_svdU1_of_eventually`, `conjTranspose_svdV1_of_eventually`,
    `conjTranspose_svdU1_of_isTruncatedSVD`,
    `conjTranspose_svdV1_of_isTruncatedSVD`,
    `conjTranspose_svdU2`, `conjTranspose_svdV2`,
    `u_conjTranspose_mul_dUPerp_eq_neg`, `dVPerp_conjTranspose_mul_v_eq_neg`,
    `svd_dU_split`, `svd_dV_split`.

## Source correspondence

Correspondence with `main.tex`:
- Section 2.1 (`\label{eq:full_svd}`, lines 84–129): semi-unitarity
  (`IsSemiUnitary`), truncated SVD (`IsTruncatedSVD`), block SVD reconstruction
  (`fromCols_mul_fromBlocks_mul_conjTranspose_fromCols`), block orthonormality
  (`conjTranspose_fromCols_mul_fromCols_eq_one_iff`), full-to-truncated equivalence
  (`isTruncatedSVD_iff_fullBlock`), direct-sum projector partitions
  (`fromBlocks_conjTranspose_mul_add_eq_one`,
  `fromBlocks_zero_conjTranspose_mul_eq_one_sub`), and square truncated SVD existence
  (`exists_truncatedSVD`).
- Section 2.2 (`\label{eq:diff_svd_trunc}`, lines 187–203) and compact notation
  (`\label{eq:compact_U_tilde}`, lines 241–250):
  6-term truncated SVD differential (`hasDerivAt_truncatedSVD_eq`), orthogonality-preserving
  differential relations, compact differential blocks (`svdU1`, `svdU2`,
  `svdV1`, `svdV2`), anti-Hermiticity of the kept blocks, and tangent splits
  (`svd_dU_split`, `svd_dV_split`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix

open Filter Topology

section Section21Setup

/-- A complex matrix `U` is semi-unitary when `Uᴴ * U = 1`. -/
def IsSemiUnitary {n ι : Type*} [Fintype n] [DecidableEq ι] (U : Matrix n ι ℂ) : Prop :=
  Uᴴ * U = 1

/-- Defining condition for `IsSemiUnitary`. -/
theorem isSemiUnitary_def {n ι : Type*} [Fintype n] [DecidableEq ι] (U : Matrix n ι ℂ) :
    IsSemiUnitary U ↔ Uᴴ * U = 1 :=
  Iff.rfl

/-- Characterization of `IsSemiUnitary`. -/
@[simp, grind =]
theorem isSemiUnitary_iff {n ι : Type*} [Fintype n] [DecidableEq ι] (U : Matrix n ι ℂ) :
    IsSemiUnitary U ↔ Uᴴ * U = 1 :=
  Iff.rfl

/-- Extracting `Uᴴ * U = 1` from `IsSemiUnitary U`. -/
theorem IsSemiUnitary.conjTranspose_mul {n ι : Type*} [Fintype n] [DecidableEq ι]
    {U : Matrix n ι ℂ} (hU : IsSemiUnitary U) : Uᴴ * U = 1 :=
  hU

/-- The identity matrix is semi-unitary. -/
theorem isSemiUnitary_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsSemiUnitary (1 : Matrix n n ℂ) := by
  simp [isSemiUnitary_iff]

/-- The product of two semi-unitary matrices is semi-unitary. -/
theorem IsSemiUnitary.mul {l m n : Type*} [Fintype l] [Fintype m] [DecidableEq m] [DecidableEq n]
    {U : Matrix l m ℂ} {W : Matrix m n ℂ} (hU : IsSemiUnitary U) (hW : IsSemiUnitary W) :
    IsSemiUnitary (U * W) := by
  rw [isSemiUnitary_iff]
  calc (U * W)ᴴ * (U * W)
      = Wᴴ * (Uᴴ * U) * W := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Wᴴ * W := by rw [hU.conjTranspose_mul, Matrix.mul_one]
    _ = 1 := hW.conjTranspose_mul

/-- Reindexing rows and columns by equivalences preserves semi-unitarity. -/
theorem isSemiUnitary_submatrix_equiv {n n' ι ι' : Type*} [Fintype n] [Fintype n']
    [DecidableEq ι] [DecidableEq ι'] (U : Matrix n ι ℂ) (e₁ : n' ≃ n) (e₂ : ι' ≃ ι) :
    IsSemiUnitary (U.submatrix e₁ e₂) ↔ IsSemiUnitary U := by
  simp only [isSemiUnitary_iff, conjTranspose_submatrix, submatrix_mul_equiv]
  constructor
  · intro h
    have h' := congrArg (fun M ↦ M.submatrix e₂.symm e₂.symm) h
    simpa [submatrix_one_equiv] using h'
  · intro h
    rw [h, submatrix_one_equiv]

/-- A square complex matrix belongs to `Matrix.unitaryGroup` if and only if it is
semi-unitary. -/
theorem mem_unitaryGroup_iff_isSemiUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) :
    U ∈ unitaryGroup n ℂ ↔ IsSemiUnitary U := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, isSemiUnitary_iff]

/-- Mutual orthogonality `U_perpᴴ * U = 0` is equivalent to `Uᴴ * U_perp = 0`. -/
theorem conjTranspose_mul_eq_zero_iff {n ι₁ ι₂ α : Type*} [Fintype n]
    [NonUnitalSemiring α] [StarRing α] (U : Matrix n ι₁ α) (U_perp : Matrix n ι₂ α) :
    U_perpᴴ * U = 0 ↔ Uᴴ * U_perp = 0 := by
  constructor <;> intro h
  · simpa [conjTranspose_mul] using congrArg conjTranspose h
  · simpa [conjTranspose_mul] using congrArg conjTranspose h

/-- Predicate expressing that `(U, S, V, U_perp, S_perp, V_perp)` is a truncated singular value
decomposition of `A`, with kept singular block `(U, S, V)` and discarded orthogonal complement
`(U_perp, S_perp, V_perp)`. -/
def IsTruncatedSVD {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (A : Matrix n m ℂ) (U : Matrix n ι₁ ℂ)
    (S : Matrix ι₁ ι₁ ℝ) (V : Matrix m ι₁ ℂ) (U_perp : Matrix n ι₂ ℂ)
    (S_perp : Matrix ι₂ ι₂ ℝ) (V_perp : Matrix m ι₂ ℂ) : Prop :=
  A = U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ ∧
    S.IsDiag ∧ S_perp.IsDiag ∧ (∀ i, 0 ≤ S i i) ∧ (∀ j, 0 ≤ S_perp j j) ∧
    Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ U_perpᴴ * U_perp = 1 ∧ V_perpᴴ * V_perp = 1 ∧
    U_perpᴴ * U = 0 ∧ Uᴴ * U_perp = 0 ∧ V_perpᴴ * V = 0 ∧ Vᴴ * V_perp = 0

/-- Defining characterization of `IsTruncatedSVD`. -/
theorem isTruncatedSVD_def {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ}
    {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ} :
    IsTruncatedSVD A U S V U_perp S_perp V_perp ↔
      A = U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ ∧
        S.IsDiag ∧ S_perp.IsDiag ∧ (∀ i, 0 ≤ S i i) ∧ (∀ j, 0 ≤ S_perp j j) ∧
        Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ U_perpᴴ * U_perp = 1 ∧ V_perpᴴ * V_perp = 1 ∧
        U_perpᴴ * U = 0 ∧ Uᴴ * U_perp = 0 ∧ V_perpᴴ * V = 0 ∧ Vᴴ * V_perp = 0 :=
  Iff.rfl

/-- Constructor for `IsTruncatedSVD` requiring only one-sided mutual orthogonality
`U_perpᴴ * U = 0` and `V_perpᴴ * V = 0`. -/
theorem IsTruncatedSVD.mk_of_leftOrth {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ}
    {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ}
    (hA : A = U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ)
    (hS : S.IsDiag) (hSp : S_perp.IsDiag) (hS_nn : ∀ i, 0 ≤ S i i)
    (hSp_nn : ∀ j, 0 ≤ S_perp j j) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hUp : U_perpᴴ * U_perp = 1) (hVp : V_perpᴴ * V_perp = 1) (hUpU : U_perpᴴ * U = 0)
    (hVpV : V_perpᴴ * V = 0) :
    IsTruncatedSVD A U S V U_perp S_perp V_perp :=
  ⟨hA, hS, hSp, hS_nn, hSp_nn, hU, hV, hUp, hVp, hUpU,
    (conjTranspose_mul_eq_zero_iff U U_perp).mp hUpU, hVpV,
    (conjTranspose_mul_eq_zero_iff V V_perp).mp hVpV⟩

namespace IsTruncatedSVD

variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
variable {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ}
  {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ}

/-- Additive decomposition of `A` into kept and discarded singular blocks. -/
theorem eq_add (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    A = U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ :=
  h.1

/-- Diagonality of the kept singular-value matrix `S`. -/
theorem s_isDiag (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) : S.IsDiag :=
  h.2.1

/-- Diagonality of the discarded singular-value matrix `S_perp`. -/
theorem sPerp_isDiag (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) : S_perp.IsDiag :=
  h.2.2.1

/-- Nonnegativity of the diagonal entries of `S`. -/
theorem s_nonneg (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) (i : ι₁) : 0 ≤ S i i :=
  h.2.2.2.1 i

/-- Nonnegativity of the diagonal entries of `S_perp`. -/
theorem sPerp_nonneg (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) (j : ι₂) :
    0 ≤ S_perp j j :=
  h.2.2.2.2.1 j

/-- Left kept semi-unitarity `Uᴴ * U = 1`. -/
theorem u_conjTranspose_mul (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) : Uᴴ * U = 1 :=
  h.2.2.2.2.2.1

/-- Right kept semi-unitarity `Vᴴ * V = 1`. -/
theorem v_conjTranspose_mul (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) : Vᴴ * V = 1 :=
  h.2.2.2.2.2.2.1

/-- Left discarded semi-unitarity `U_perpᴴ * U_perp = 1`. -/
theorem uPerp_conjTranspose_mul (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    U_perpᴴ * U_perp = 1 :=
  h.2.2.2.2.2.2.2.1

/-- Right discarded semi-unitarity `V_perpᴴ * V_perp = 1`. -/
theorem vPerp_conjTranspose_mul (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    V_perpᴴ * V_perp = 1 :=
  h.2.2.2.2.2.2.2.2.1

/-- Left mutual orthogonality `U_perpᴴ * U = 0`. -/
theorem uPerp_conjTranspose_mul_u (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    U_perpᴴ * U = 0 :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Left mutual orthogonality `Uᴴ * U_perp = 0`. -/
theorem u_conjTranspose_mul_uPerp (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    Uᴴ * U_perp = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Right mutual orthogonality `V_perpᴴ * V = 0`. -/
theorem vPerp_conjTranspose_mul_v (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    V_perpᴴ * V = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Right mutual orthogonality `Vᴴ * V_perp = 0`. -/
theorem v_conjTranspose_mul_vPerp (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    Vᴴ * V_perp = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Semi-unitarity of the kept left factor `U`. -/
theorem u_isSemiUnitary (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) : IsSemiUnitary U :=
  h.u_conjTranspose_mul

/-- Semi-unitarity of the kept right factor `V`. -/
theorem v_isSemiUnitary (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) : IsSemiUnitary V :=
  h.v_conjTranspose_mul

/-- Semi-unitarity of the discarded left factor `U_perp`. -/
theorem uPerp_isSemiUnitary (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    IsSemiUnitary U_perp :=
  h.uPerp_conjTranspose_mul

/-- Semi-unitarity of the discarded right factor `V_perp`. -/
theorem vPerp_isSemiUnitary (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    IsSemiUnitary V_perp :=
  h.vPerp_conjTranspose_mul

end IsTruncatedSVD

/-- Block matrix SVD product decomposes into the sum of kept and discarded terms. -/
theorem fromCols_mul_fromBlocks_mul_conjTranspose_fromCols {n m ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (U : Matrix n ι₁ ℂ) (S : Matrix ι₁ ι₁ ℝ) (V : Matrix m ι₁ ℂ)
    (U_perp : Matrix n ι₂ ℂ) (S_perp : Matrix ι₂ ι₂ ℝ) (V_perp : Matrix m ι₂ ℂ) :
    fromCols U U_perp * (fromBlocks S 0 0 S_perp).map Complex.ofReal *
        (fromCols V V_perp)ᴴ =
      U * (S.map Complex.ofReal) * Vᴴ + U_perp * (S_perp.map Complex.ofReal) * V_perpᴴ := by
  simp only [fromBlocks_map, Complex.ofReal_zero, Matrix.map_zero, fromCols_mul_fromBlocks,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, Matrix.mul_zero,
    add_zero, zero_add]

/-- Block matrix outer product `fromCols U U_perp * (fromCols U U_perp)ᴴ` decomposes into the sum
`U * Uᴴ + U_perp * U_perpᴴ`. -/
theorem fromCols_mul_conjTranspose_fromCols {n ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [Semiring α] [Star α] (U : Matrix n ι₁ α) (U_perp : Matrix n ι₂ α) :
    fromCols U U_perp * (fromCols U U_perp)ᴴ = U * Uᴴ + U_perp * U_perpᴴ := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

/-- Block Gram identity `(fromCols U U_perp)ᴴ * fromCols U U_perp = 1` expressed via the
component Gram blocks. -/
theorem conjTranspose_fromCols_mul_fromCols_eq_one_iff {n ι₁ ι₂ α : Type*} [Fintype n]
    [DecidableEq ι₁] [DecidableEq ι₂] [Semiring α] [Star α]
    (U : Matrix n ι₁ α) (U_perp : Matrix n ι₂ α) :
    (fromCols U U_perp)ᴴ * fromCols U U_perp = 1 ↔
      Uᴴ * U = 1 ∧ U_perpᴴ * U_perp = 1 ∧ U_perpᴴ * U = 0 ∧ Uᴴ * U_perp = 0 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj]
  tauto

/-- A horizontally stacked pair `fromCols U U_perp` is semi-unitary if and only if both blocks
are semi-unitary and mutually orthogonal. -/
theorem isSemiUnitary_fromCols_iff {n ι₁ ι₂ : Type*} [Fintype n] [DecidableEq ι₁]
    [DecidableEq ι₂] (U : Matrix n ι₁ ℂ) (U_perp : Matrix n ι₂ ℂ) :
    IsSemiUnitary (fromCols U U_perp) ↔
      IsSemiUnitary U ∧ IsSemiUnitary U_perp ∧ U_perpᴴ * U = 0 ∧ Uᴴ * U_perp = 0 :=
  conjTranspose_fromCols_mul_fromCols_eq_one_iff U U_perp

/-- Equivalence between `IsTruncatedSVD` and the full block SVD factorization. -/
theorem isTruncatedSVD_iff_fullBlock {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ}
    {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ}
    {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ} :
    IsTruncatedSVD A U S V U_perp S_perp V_perp ↔
      A = fromCols U U_perp * (fromBlocks S 0 0 S_perp).map Complex.ofReal *
        (fromCols V V_perp)ᴴ ∧
      (fromBlocks S 0 0 S_perp).IsDiag ∧
      (∀ k, 0 ≤ fromBlocks S 0 0 S_perp k k) ∧
      (fromCols U U_perp)ᴴ * fromCols U U_perp = 1 ∧
      (fromCols V V_perp)ᴴ * fromCols V V_perp = 1 := by
  rw [isTruncatedSVD_def, fromCols_mul_fromBlocks_mul_conjTranspose_fromCols,
    conjTranspose_fromCols_mul_fromCols_eq_one_iff,
    conjTranspose_fromCols_mul_fromCols_eq_one_iff, isDiag_fromBlocks_iff, Sum.forall]
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, true_and]
  tauto

/-- Direct-sum projector partition for two semi-unitary blocks `U` and `U_perp`:
`(Uᴴ * U) ⊕ 0 + 0 ⊕ (U_perpᴴ * U_perp) = 1`. -/
theorem fromBlocks_conjTranspose_mul_add_eq_one {n ι₁ ι₂ α : Type*} [Fintype n]
    [DecidableEq ι₁] [DecidableEq ι₂] [Semiring α] [Star α]
    {U : Matrix n ι₁ α} {U_perp : Matrix n ι₂ α}
    (hU : Uᴴ * U = 1) (hUp : U_perpᴴ * U_perp = 1) :
    fromBlocks (Uᴴ * U) 0 0 0 + fromBlocks 0 0 0 (U_perpᴴ * U_perp) = 1 := by
  simp only [fromBlocks_add, hU, hUp, add_zero, zero_add, fromBlocks_one]

/-- Complement form of the direct-sum projector partition:
`0 ⊕ (U_perpᴴ * U_perp) = 1 - (Uᴴ * U) ⊕ 0`. -/
theorem fromBlocks_zero_conjTranspose_mul_eq_one_sub {n ι₁ ι₂ α : Type*} [Fintype n]
    [DecidableEq ι₁] [DecidableEq ι₂] [Ring α] [Star α]
    {U : Matrix n ι₁ α} {U_perp : Matrix n ι₂ α}
    (hU : Uᴴ * U = 1) (hUp : U_perpᴴ * U_perp = 1) :
    fromBlocks 0 0 0 (U_perpᴴ * U_perp) = 1 - fromBlocks (Uᴴ * U) 0 0 0 := by
  exact eq_sub_of_add_eq' (fromBlocks_conjTranspose_mul_add_eq_one hU hUp)

namespace IsTruncatedSVD

variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
variable {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ} {V : Matrix m ι₁ ℂ}
  {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ} {V_perp : Matrix m ι₂ ℂ}

/-- Left direct-sum projector partition `(Uᴴ * U) ⊕ 0 + 0 ⊕ (U_perpᴴ * U_perp) = 1`. -/
theorem fromBlocks_u_add_uPerp_eq_one (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    fromBlocks (Uᴴ * U) 0 0 0 + fromBlocks 0 0 0 (U_perpᴴ * U_perp) = 1 :=
  fromBlocks_conjTranspose_mul_add_eq_one h.u_conjTranspose_mul h.uPerp_conjTranspose_mul

/-- Right direct-sum projector partition `(Vᴴ * V) ⊕ 0 + 0 ⊕ (V_perpᴴ * V_perp) = 1`. -/
theorem fromBlocks_v_add_vPerp_eq_one (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    fromBlocks (Vᴴ * V) 0 0 0 + fromBlocks 0 0 0 (V_perpᴴ * V_perp) = 1 :=
  fromBlocks_conjTranspose_mul_add_eq_one h.v_conjTranspose_mul h.vPerp_conjTranspose_mul

/-- Left complement projector identity `0 ⊕ (U_perpᴴ * U_perp) = 1 - (Uᴴ * U) ⊕ 0`. -/
theorem fromBlocks_uPerp_eq_one_sub (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    fromBlocks 0 0 0 (U_perpᴴ * U_perp) = 1 - fromBlocks (Uᴴ * U) 0 0 0 :=
  fromBlocks_zero_conjTranspose_mul_eq_one_sub h.u_conjTranspose_mul h.uPerp_conjTranspose_mul

/-- Right complement projector identity `0 ⊕ (V_perpᴴ * V_perp) = 1 - (Vᴴ * V) ⊕ 0`. -/
theorem fromBlocks_vPerp_eq_one_sub (h : IsTruncatedSVD A U S V U_perp S_perp V_perp) :
    fromBlocks 0 0 0 (V_perpᴴ * V_perp) = 1 - fromBlocks (Vᴴ * V) 0 0 0 :=
  fromBlocks_zero_conjTranspose_mul_eq_one_sub h.v_conjTranspose_mul h.vPerp_conjTranspose_mul

end IsTruncatedSVD

/-- Expressing `S.map Complex.ofReal` as a diagonal matrix when `S` is diagonal. -/
theorem map_ofReal_eq_diagonal_of_isDiag {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsDiag) :
    S.map Complex.ofReal = diagonal fun i ↦ (S i i : ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, hS hij]

/-- Product of a real diagonal matrix embedded into `ℂ` with itself. -/
theorem map_ofReal_mul_self_eq_diagonal_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) :
    S.map Complex.ofReal * S.map Complex.ofReal =
      diagonal fun i ↦ ((S i i ^ 2 : ℝ) : ℂ) := by
  rw [map_ofReal_eq_diagonal_of_isDiag hS, diagonal_mul_diagonal]
  simp [sq, Complex.ofReal_mul]

/-- Square of a real diagonal matrix embedded into `ℂ`. -/
theorem sq_map_ofReal_eq_diagonal_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) :
    (S.map Complex.ofReal) ^ 2 = diagonal fun i ↦ ((S i i ^ 2 : ℝ) : ℂ) := by
  rw [sq, map_ofReal_mul_self_eq_diagonal_of_isDiag hS]

/-- Unconditional existence of a truncated singular value decomposition for any complex square
matrix of dimension `t + k`, splitting into a `t`-block and a `k`-block. -/
theorem exists_truncatedSVD (t k : ℕ) (A : Matrix (Fin (t + k)) (Fin (t + k)) ℂ) :
    ∃ (U : Matrix (Fin (t + k)) (Fin t) ℂ) (S : Matrix (Fin t) (Fin t) ℝ)
      (V : Matrix (Fin (t + k)) (Fin t) ℂ) (U_perp : Matrix (Fin (t + k)) (Fin k) ℂ)
      (S_perp : Matrix (Fin k) (Fin k) ℝ) (V_perp : Matrix (Fin (t + k)) (Fin k) ℂ),
      IsTruncatedSVD A U S V U_perp S_perp V_perp := by
  obtain ⟨Uf, Vf₀, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let σ : Fin (t + k) → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  let Vf : Matrix (Fin (t + k)) (Fin (t + k)) ℂ := (Vf₀ : Matrix _ _ ℂ)ᴴ
  let e : Fin t ⊕ Fin k ≃ Fin (t + k) := finSumFinEquiv
  let U : Matrix (Fin (t + k)) (Fin t) ℂ := (Uf : Matrix _ _ ℂ).submatrix id (e ∘ Sum.inl)
  let U_perp : Matrix (Fin (t + k)) (Fin k) ℂ := (Uf : Matrix _ _ ℂ).submatrix id (e ∘ Sum.inr)
  let V : Matrix (Fin (t + k)) (Fin t) ℂ := Vf.submatrix id (e ∘ Sum.inl)
  let V_perp : Matrix (Fin (t + k)) (Fin k) ℂ := Vf.submatrix id (e ∘ Sum.inr)
  let S : Matrix (Fin t) (Fin t) ℝ := diagonal (σ ∘ e ∘ Sum.inl)
  let S_perp : Matrix (Fin k) (Fin k) ℝ := diagonal (σ ∘ e ∘ Sum.inr)
  have hU_eq : fromCols U U_perp = (Uf : Matrix _ _ ℂ).submatrix id e := by
    ext i (j | j) <;> rfl
  have hV_eq : fromCols V V_perp = Vf.submatrix id e := by
    ext i (j | j) <;> rfl
  have hS_eq : fromBlocks S 0 0 S_perp = (diagonal σ).submatrix e e := by
    rw [fromBlocks_diagonal]
    ext (i | i) (j | j) <;> simp [diagonal]
  have hUf_unit : (Uf : Matrix (Fin (t + k)) (Fin (t + k)) ℂ)ᴴ * Uf = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp Uf.2)
  have hVf_unit : Vfᴴ * Vf = 1 := by
    simpa [Vf, star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp Vf₀.2)
  refine ⟨U, S, V, U_perp, S_perp, V_perp, isTruncatedSVD_iff_fullBlock.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hU_eq, hV_eq, hS_eq, ← submatrix_map, conjTranspose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_id_id]
    simpa [Vf, σ, map_ofReal_diagonal] using hA
  · rw [hS_eq]
    exact (isDiag_diagonal σ).submatrix e.injective
  · intro i
    rw [hS_eq, submatrix_apply, diagonal_apply_eq]
    exact LinearMap.singularValues_nonneg (toEuclideanLin A) (e i)
  · rw [hU_eq, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv, hUf_unit,
      submatrix_one_equiv]
  · rw [hV_eq, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv, hVf_unit,
      submatrix_one_equiv]

end Section21Setup

section Section22Derivative

/-- Differentiating the truncated SVD identity on a neighborhood of `t₀` gives the six-term
differential expansion for `dA`. -/
theorem hasDerivAt_truncatedSVD_eq {n m ι₁ ι₂ : Type*}
    [Finite n] [Finite m] [Fintype ι₁] [Fintype ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
    {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_eq : ∀ᶠ t in 𝓝 t₀,
      A t = U t * (S t).map Complex.ofReal * (V t)ᴴ +
        U_perp t * (S_perp t).map Complex.ofReal * (V_perp t)ᴴ)
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dA = dU * (S t₀).map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * dS.map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
      dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ := by
  ext i j
  have h1 : HasDerivAt (fun t ↦ U t * (S t).map Complex.ofReal * (V t)ᴴ)
      ((dU * (S t₀).map Complex.ofReal + U t₀ * dS.map Complex.ofReal) * (V t₀)ᴴ +
        U t₀ * (S t₀).map Complex.ofReal * dVᴴ) t₀ :=
    hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hU (hasDerivAt_matrix_map_ofReal hS))
      (hasDerivAt_matrix_conjTranspose hV)
  have h2 : HasDerivAt (fun t ↦ U_perp t * (S_perp t).map Complex.ofReal * (V_perp t)ᴴ)
      ((dU_perp * (S_perp t₀).map Complex.ofReal + U_perp t₀ * dS_perp.map Complex.ofReal) *
          (V_perp t₀)ᴴ +
        U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ) t₀ :=
    hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul hU_perp (hasDerivAt_matrix_map_ofReal hS_perp))
      (hasDerivAt_matrix_conjTranspose hV_perp)
  have hsum : HasDerivAt
      (fun t ↦ (U t * (S t).map Complex.ofReal * (V t)ᴴ +
        U_perp t * (S_perp t).map Complex.ofReal * (V_perp t)ᴴ) i j)
      (((dU * (S t₀).map Complex.ofReal + U t₀ * dS.map Complex.ofReal) * (V t₀)ᴴ +
          U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
        ((dU_perp * (S_perp t₀).map Complex.ofReal + U_perp t₀ * dS_perp.map Complex.ofReal) *
            (V_perp t₀)ᴴ +
          U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ)) i j) t₀ :=
    (hasDerivAt_matrix_apply h1 i j).add (hasDerivAt_matrix_apply h2 i j)
  have h_eq_ij : (fun t ↦ A t i j) =ᶠ[𝓝 t₀] fun t ↦
      (U t * (S t).map Complex.ofReal * (V t)ᴴ +
        U_perp t * (S_perp t).map Complex.ofReal * (V_perp t)ᴴ) i j :=
    h_eq.mono fun _ ht ↦ congrArg (fun M ↦ M i j) ht
  have h_eq_deriv := (hasDerivAt_matrix_apply hA i j).unique (hsum.congr_of_eventuallyEq h_eq_ij)
  simpa only [Matrix.add_mul, Matrix.add_apply, add_assoc] using h_eq_deriv

/-- Differentiating a curve of truncated SVDs yields the six-term differential expansion for
`dA`. -/
theorem isTruncatedSVD_hasDerivAt_eq {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
    {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀)
    (hS : HasDerivAt S dS t₀) (hV : HasDerivAt V dV t₀)
    (hU_perp : HasDerivAt U_perp dU_perp t₀) (hS_perp : HasDerivAt S_perp dS_perp t₀)
    (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dA = dU * (S t₀).map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * dS.map Complex.ofReal * (V t₀)ᴴ +
      U t₀ * (S t₀).map Complex.ofReal * dVᴴ +
      dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
      U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ :=
  hasDerivAt_truncatedSVD_eq (h_svd.mono fun _ ht ↦ ht.eq_add) hA hU hS hV hU_perp hS_perp hV_perp

/-- Along a truncated SVD curve, the derivative `dS` of the kept singular-value matrix is
diagonal. -/
theorem isDiag_dS_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dS : Matrix ι₁ ι₁ ℝ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hS : HasDerivAt S dS t₀) :
    dS.IsDiag :=
  isDiag_deriv_of_eventually (h_svd.mono fun _ ht ↦ ht.s_isDiag) hS

/-- Along a truncated SVD curve, the derivative `dS_perp` of the discarded singular-value matrix
is diagonal. -/
theorem isDiag_dSPerp_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dS_perp : Matrix ι₂ ι₂ ℝ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hS_perp : HasDerivAt S_perp dS_perp t₀) :
    dS_perp.IsDiag :=
  isDiag_deriv_of_eventually (h_svd.mono fun _ ht ↦ ht.sPerp_isDiag) hS_perp

/-- Differentiating semi-unitarity `IsSemiUnitary (U t)` on a neighborhood of `t₀` gives
`dUᴴ * U t₀ + (U t₀)ᴴ * dU = 0`. -/
theorem conjTranspose_deriv_mul_add_eq_zero_of_isSemiUnitary {n ι : Type*}
    [Fintype n] [Finite ι] [DecidableEq ι] {U : ℝ → Matrix n ι ℂ} {dU : Matrix n ι ℂ} {t₀ : ℝ}
    (hU_unit : ∀ᶠ t in 𝓝 t₀, IsSemiUnitary (U t)) (hU : HasDerivAt U dU t₀) :
    dUᴴ * U t₀ + (U t₀)ᴴ * dU = 0 :=
  conjTranspose_mul_deriv_add_eq_zero (hU_unit.mono fun _ ht ↦ ht.conjTranspose_mul) hU hU

/-- First-order orthogonality condition `dUᴴ * U t₀ + (U t₀)ᴴ * dU = 0` along a truncated SVD
curve. -/
theorem dU_conjTranspose_mul_add_eq_zero_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dU : Matrix n ι₁ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hU : HasDerivAt U dU t₀) :
    dUᴴ * U t₀ + (U t₀)ᴴ * dU = 0 :=
  conjTranspose_mul_deriv_add_eq_zero (h_svd.mono fun _ ht ↦ ht.u_conjTranspose_mul) hU hU

/-- First-order orthogonality condition `dVᴴ * V t₀ + (V t₀)ᴴ * dV = 0` along a truncated SVD
curve. -/
theorem dV_conjTranspose_mul_add_eq_zero_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dV : Matrix m ι₁ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hV : HasDerivAt V dV t₀) :
    dVᴴ * V t₀ + (V t₀)ᴴ * dV = 0 :=
  conjTranspose_mul_deriv_add_eq_zero (h_svd.mono fun _ ht ↦ ht.v_conjTranspose_mul) hV hV

/-- First-order left cross-orthogonality condition `dU_perpᴴ * U t₀ + (U_perp t₀)ᴴ * dU = 0`
along a truncated SVD curve. -/
theorem dUPerp_conjTranspose_mul_u_add_eq_zero_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dU : Matrix n ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hU : HasDerivAt U dU t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀) :
    dU_perpᴴ * U t₀ + (U_perp t₀)ᴴ * dU = 0 :=
  conjTranspose_mul_deriv_add_eq_zero
    (h_svd.mono fun _ ht ↦ ht.uPerp_conjTranspose_mul_u) hU_perp hU

/-- First-order left cross-orthogonality condition `dUᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0`
along a truncated SVD curve. -/
theorem dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dU : Matrix n ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hU : HasDerivAt U dU t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀) :
    dUᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 :=
  conjTranspose_mul_deriv_add_eq_zero
    (h_svd.mono fun _ ht ↦ ht.u_conjTranspose_mul_uPerp) hU hU_perp

/-- First-order right cross-orthogonality condition `dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * dV = 0`
along a truncated SVD curve. -/
theorem dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dV : Matrix m ι₁ ℂ} {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hV : HasDerivAt V dV t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * dV = 0 :=
  conjTranspose_mul_deriv_add_eq_zero
    (h_svd.mono fun _ ht ↦ ht.vPerp_conjTranspose_mul_v) hV_perp hV

/-- First-order right cross-orthogonality condition `dVᴴ * V_perp t₀ + (V t₀)ᴴ * dV_perp = 0`
along a truncated SVD curve. -/
theorem dV_conjTranspose_mul_vPerp_add_eq_zero_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dV : Matrix m ι₁ ℂ} {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hV : HasDerivAt V dV t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    dVᴴ * V_perp t₀ + (V t₀)ᴴ * dV_perp = 0 :=
  conjTranspose_mul_deriv_add_eq_zero
    (h_svd.mono fun _ ht ↦ ht.v_conjTranspose_mul_vPerp) hV hV_perp

/-- Compact kept left differential block `U₀ᴴ * dU`. -/
def svdU1 {n ι₁ : Type*} [Fintype n] (U₀ dU : Matrix n ι₁ ℂ) : Matrix ι₁ ι₁ ℂ :=
  U₀ᴴ * dU

/-- Defining formula for `svdU1`. -/
theorem svdU1_def {n ι₁ : Type*} [Fintype n] (U₀ dU : Matrix n ι₁ ℂ) :
    svdU1 U₀ dU = U₀ᴴ * dU :=
  rfl

/-- Entrywise evaluation of `svdU1`. -/
@[simp, grind =]
theorem svdU1_apply {n ι₁ : Type*} [Fintype n] (U₀ dU : Matrix n ι₁ ℂ) (i j : ι₁) :
    svdU1 U₀ dU i j = (U₀ᴴ * dU) i j :=
  rfl

/-- Compact discarded left differential block `U_perp₀ᴴ * dU`. -/
def svdU2 {n ι₁ ι₂ : Type*} [Fintype n] (U_perp₀ : Matrix n ι₂ ℂ) (dU : Matrix n ι₁ ℂ) :
    Matrix ι₂ ι₁ ℂ :=
  U_perp₀ᴴ * dU

/-- Defining formula for `svdU2`. -/
theorem svdU2_def {n ι₁ ι₂ : Type*} [Fintype n] (U_perp₀ : Matrix n ι₂ ℂ) (dU : Matrix n ι₁ ℂ) :
    svdU2 U_perp₀ dU = U_perp₀ᴴ * dU :=
  rfl

/-- Entrywise evaluation of `svdU2`. -/
@[simp, grind =]
theorem svdU2_apply {n ι₁ ι₂ : Type*} [Fintype n] (U_perp₀ : Matrix n ι₂ ℂ) (dU : Matrix n ι₁ ℂ)
    (i : ι₂) (j : ι₁) :
    svdU2 U_perp₀ dU i j = (U_perp₀ᴴ * dU) i j :=
  rfl

/-- Compact kept right differential block `V₀ᴴ * dV`. -/
def svdV1 {m ι₁ : Type*} [Fintype m] (V₀ dV : Matrix m ι₁ ℂ) : Matrix ι₁ ι₁ ℂ :=
  V₀ᴴ * dV

/-- Defining formula for `svdV1`. -/
theorem svdV1_def {m ι₁ : Type*} [Fintype m] (V₀ dV : Matrix m ι₁ ℂ) :
    svdV1 V₀ dV = V₀ᴴ * dV :=
  rfl

/-- Entrywise evaluation of `svdV1`. -/
@[simp, grind =]
theorem svdV1_apply {m ι₁ : Type*} [Fintype m] (V₀ dV : Matrix m ι₁ ℂ) (i j : ι₁) :
    svdV1 V₀ dV i j = (V₀ᴴ * dV) i j :=
  rfl

/-- Compact discarded right differential block `V_perp₀ᴴ * dV`. -/
def svdV2 {m ι₁ ι₂ : Type*} [Fintype m] (V_perp₀ : Matrix m ι₂ ℂ) (dV : Matrix m ι₁ ℂ) :
    Matrix ι₂ ι₁ ℂ :=
  V_perp₀ᴴ * dV

/-- Defining formula for `svdV2`. -/
theorem svdV2_def {m ι₁ ι₂ : Type*} [Fintype m] (V_perp₀ : Matrix m ι₂ ℂ) (dV : Matrix m ι₁ ℂ) :
    svdV2 V_perp₀ dV = V_perp₀ᴴ * dV :=
  rfl

/-- Entrywise evaluation of `svdV2`. -/
@[simp, grind =]
theorem svdV2_apply {m ι₁ ι₂ : Type*} [Fintype m] (V_perp₀ : Matrix m ι₂ ℂ) (dV : Matrix m ι₁ ℂ)
    (i : ι₂) (j : ι₁) :
    svdV2 V_perp₀ dV i j = (V_perp₀ᴴ * dV) i j :=
  rfl

/-- Anti-Hermiticity of `svdU1 U₀ dU` from the differential orthogonality relation
`dUᴴ * U₀ + U₀ᴴ * dU = 0`. -/
theorem conjTranspose_svdU1_eq_neg {n ι₁ : Type*} [Fintype n] {U₀ dU : Matrix n ι₁ ℂ}
    (h : dUᴴ * U₀ + U₀ᴴ * dU = 0) :
    (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU := by
  rw [svdU1_def, conjTranspose_mul, conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left h

/-- Anti-Hermiticity of `svdV1 V₀ dV` from the differential orthogonality relation
`dVᴴ * V₀ + V₀ᴴ * dV = 0`. -/
theorem conjTranspose_svdV1_eq_neg {m ι₁ : Type*} [Fintype m] {V₀ dV : Matrix m ι₁ ℂ}
    (h : dVᴴ * V₀ + V₀ᴴ * dV = 0) :
    (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV := by
  rw [svdV1_def, conjTranspose_mul, conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left h

/-- Anti-Hermiticity of `svdU1 (U t₀) dU` along a locally semi-unitary curve. -/
theorem conjTranspose_svdU1_of_eventually {n ι₁ : Type*} [Fintype n] [Finite ι₁] [DecidableEq ι₁]
    {U : ℝ → Matrix n ι₁ ℂ} {dU : Matrix n ι₁ ℂ} {t₀ : ℝ}
    (hU_unit : ∀ᶠ t in 𝓝 t₀, (U t)ᴴ * U t = 1) (hU : HasDerivAt U dU t₀) :
    (svdU1 (U t₀) dU)ᴴ = -svdU1 (U t₀) dU :=
  isAntiHermitian_conjTranspose_mul_deriv hU_unit hU

/-- Anti-Hermiticity of `svdV1 (V t₀) dV` along a locally semi-unitary curve. -/
theorem conjTranspose_svdV1_of_eventually {m ι₁ : Type*} [Fintype m] [Finite ι₁] [DecidableEq ι₁]
    {V : ℝ → Matrix m ι₁ ℂ} {dV : Matrix m ι₁ ℂ} {t₀ : ℝ}
    (hV_unit : ∀ᶠ t in 𝓝 t₀, (V t)ᴴ * V t = 1) (hV : HasDerivAt V dV t₀) :
    (svdV1 (V t₀) dV)ᴴ = -svdV1 (V t₀) dV :=
  isAntiHermitian_conjTranspose_mul_deriv hV_unit hV

/-- Anti-Hermiticity of `svdU1 (U t₀) dU` along a truncated SVD curve. -/
theorem conjTranspose_svdU1_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dU : Matrix n ι₁ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hU : HasDerivAt U dU t₀) :
    (svdU1 (U t₀) dU)ᴴ = -svdU1 (U t₀) dU :=
  conjTranspose_svdU1_eq_neg (dU_conjTranspose_mul_add_eq_zero_of_isTruncatedSVD h_svd hU)

/-- Anti-Hermiticity of `svdV1 (V t₀) dV` along a truncated SVD curve. -/
theorem conjTranspose_svdV1_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dV : Matrix m ι₁ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hV : HasDerivAt V dV t₀) :
    (svdV1 (V t₀) dV)ᴴ = -svdV1 (V t₀) dV :=
  conjTranspose_svdV1_eq_neg (dV_conjTranspose_mul_add_eq_zero_of_isTruncatedSVD h_svd hV)

/-- Conjugate transpose of `svdU2 U_perp₀ dU` equals `dUᴴ * U_perp₀`. -/
theorem conjTranspose_svdU2 {n ι₁ ι₂ : Type*} [Fintype n]
    (U_perp₀ : Matrix n ι₂ ℂ) (dU : Matrix n ι₁ ℂ) :
    (svdU2 U_perp₀ dU)ᴴ = dUᴴ * U_perp₀ := by
  rw [svdU2_def, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Conjugate transpose of `svdV2 V_perp₀ dV` equals `dVᴴ * V_perp₀`. -/
theorem conjTranspose_svdV2 {m ι₁ ι₂ : Type*} [Fintype m]
    (V_perp₀ : Matrix m ι₂ ℂ) (dV : Matrix m ι₁ ℂ) :
    (svdV2 V_perp₀ dV)ᴴ = dVᴴ * V_perp₀ := by
  rw [svdV2_def, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Rewriting `U₀ᴴ * dU_perp` as `-(svdU2 U_perp₀ dU)ᴴ` from `dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0`. -/
theorem u_conjTranspose_mul_dUPerp_eq_neg {n ι₁ ι₂ : Type*} [Fintype n]
    {U₀ dU : Matrix n ι₁ ℂ} {U_perp₀ dU_perp : Matrix n ι₂ ℂ}
    (h : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) :
    U₀ᴴ * dU_perp = -(svdU2 U_perp₀ dU)ᴴ := by
  rw [conjTranspose_svdU2]
  exact eq_neg_of_add_eq_zero_right h

/-- Rewriting `dV_perpᴴ * V₀` as `-svdV2 V_perp₀ dV` from
`dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0`. -/
theorem dVPerp_conjTranspose_mul_v_eq_neg {m ι₁ ι₂ : Type*} [Fintype m]
    {V₀ dV : Matrix m ι₁ ℂ} {V_perp₀ dV_perp : Matrix m ι₂ ℂ}
    (h : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    dV_perpᴴ * V₀ = -svdV2 V_perp₀ dV := by
  rw [svdV2_def]
  exact eq_neg_of_add_eq_zero_left h

/-- Tangent split `dU = U₀ * svdU1 U₀ dU + U_perp₀ * svdU2 U_perp₀ dU` under completeness
`U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1`. -/
theorem svd_dU_split {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂] [DecidableEq n]
    {U₀ : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ} (dU : Matrix n ι₁ ℂ)
    (hcomp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1) :
    dU = U₀ * svdU1 U₀ dU + U_perp₀ * svdU2 U_perp₀ dU := by
  rw [svdU1_def, svdU2_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hcomp,
    Matrix.one_mul]

/-- Tangent split `dV = V₀ * svdV1 V₀ dV + V_perp₀ * svdV2 V_perp₀ dV` under completeness
`V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1`. -/
theorem svd_dV_split {m ι₁ ι₂ : Type*} [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq m]
    {V₀ : Matrix m ι₁ ℂ} {V_perp₀ : Matrix m ι₂ ℂ} (dV : Matrix m ι₁ ℂ)
    (hcomp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) :
    dV = V₀ * svdV1 V₀ dV + V_perp₀ * svdV2 V_perp₀ dV := by
  rw [svdV1_def, svdV2_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hcomp,
    Matrix.one_mul]

end Section22Derivative

end Papers.arxiv_2511_14651
