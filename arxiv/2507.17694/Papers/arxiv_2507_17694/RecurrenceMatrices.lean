module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17694.MixedOrthogonality
public import Papers.arxiv_2507_17694.StepLineShifts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Recurrence Matrices, Band Structure, and General Recurrence Relations

Formalization under standard Lean axioms of the Hankel-type shift symmetry of the mixed-type
moment matrix, the semi-infinite recurrence matrices $T_k = S \Lambda_{[q];k} S^{-1}$, their dual
Gauss–Borel representation $T_k = H \bar{S}^{-\top} \Lambda_{[p];k}^\top \bar{S}^\top H^{-1}$,
the exact row and column support bands $[N_{p;k}^-(n), n_{q;k}^+(n)]$ and
$[N_{q;k}^-(n), n_{p;k}^+(n)]$ with boundary formulas and strict non-vanishing, the matrix and
entrywise recurrence relations $T_k B^{\mathrm{II}}(\boldsymbol{x}) = x_k B^{\mathrm{II}}$ and
$A^{\mathrm{I}}(\boldsymbol{x}) T_k = x_k A^{\mathrm{I}}$ (together with the conjugated
$H^{-1} T_k H$ relations for the Section 3 normalization), and a non-vacuous moment-matrix witness
confirming the Section 3 vs. Section 4 $H^{-1}$ normalization discrepancy.

## Main declarations

- **Hankel-type symmetry**: `hasFiniteRows_shiftMatrix`, `hasFiniteCols_shiftMatrix`,
  `shiftMatrix_supportMul_monomialMatrix`,
  `monomialMatrix_transpose_supportMul_shiftMatrix_transpose`,
  `shiftMatrix_supportMul_momentMatrix`.
- **Recurrence matrices and dual relation**: `recurrenceMatrix`, `recurrenceMatrix_def`,
  `recurrenceMatrix_apply`, `recurrenceMatrix_eq_supportMul_right`,
  `recurrenceMatrix_apply_of_isLowerTriangular`, `hasFiniteRows_recurrenceMatrix`,
  `neZero_of_momentMatrix_isSemiInfGaussBorel`, `recurrenceMatrix_eq_dual`,
  `recurrenceMatrix_eq_diag_supportMul_transpose_recurrenceMatrix`,
  `recurrenceMatrix_apply_eq_dual`,
  `hasFiniteCols_recurrenceMatrix`.
- **Row and column band structure**: `recurrenceMatrix_eq_zero_of_nPlus_lt`,
  `recurrenceMatrix_nPlus_eq_one`, `recurrenceMatrix_eq_zero_of_lt_NMinus`,
  `recurrenceMatrix_NMinus_eq_one_of_notMem`, `recurrenceMatrix_row_eq_zero_of_lt_NMinus`,
  `recurrenceMatrix_row_eq_zero_of_notMem_Icc`, `recurrenceMatrix_row_NMinus_of_notMem`,
  `recurrenceMatrix_row_structure`, `recurrenceMatrix_col_eq_zero_of_nPlus_lt`,
  `recurrenceMatrix_col_eq_zero_of_notMem_Icc`, `recurrenceMatrix_col_nPlus_eq_div`,
  `recurrenceMatrix_col_structure`.
- **Recurrence relations and normalization discrepancy**: `recurrenceMatrix_supportMul_polyBMonic`,
  `polyANorm_supportMul_recurrenceMatrix`, `X_mul_polyBMonic_apply`, `X_mul_polyANorm_apply`,
  `recurrenceMatrix_supportMul_map_evalBiv_polyBMonic`,
  `map_evalBiv_polyANorm_supportMul_recurrenceMatrix`, `evalBiv_X_mul_polyBMonic_apply`,
  `evalBiv_X_mul_polyANorm_apply`,
  `diag_inv_supportMul_recurrenceMatrix_supportMul_diag_supportMul_polyB`,
  `polyA_supportMul_diag_inv_supportMul_recurrenceMatrix_supportMul_diag`,
  `recurrenceMatrix_supportMul_polyB_ne_smul`, `polyA_supportMul_recurrenceMatrix_ne_smul`,
  `exists_momentMatrix_isSemiInfGaussBorel_recurrence_discrepancy`.
- **Section 4 example ($q = 1, p = 2$) and $T_2$ errata witnesses**:
  `recurrenceMatrix_ex_q1_p2_k0_ones`, `recurrenceMatrix_ex_q1_p2_k0_dual_bottom`,
  `recurrenceMatrix_ex_q1_p2_k0_rows_four_five_six`, `recurrenceMatrix_ex_q1_p2_k1_ones`,
  `recurrenceMatrix_ex_q1_p2_k1_dual_bottom`, `recurrenceMatrix_ex_q1_p2_k1_erratum_row0`,
  `recurrenceMatrix_ex_q1_p2_k1_erratum_boxed_shift`.

## Source correspondence

- Section 4 (`arXiv:2507.17694v2`, lines 844–1052): Proposition 4.1, Definition 4.2,
  Proposition 4.3, the unnumbered $q = 1, p = 2$ example
  (lines 879–989), Proposition 4.5,
  Proposition 4.6, and Theorem 4.7.

## Formalization Notes

- **$T_2$ matrix entries in the Section 4 example (`arXiv:2507.17694v2`, lines 941–959)**:
  (1) Line 942 displays $T_{2; 0, 1} = 1$ and $T_{2; 0, 2} = 0$, whereas $n_{1;2}^+(0) = 2$ gives
  $T_{2; 0, 2} = 1$ for every unit lower triangular $S$ and $T_{2; 0, 1} = (S^{-1})_{2, 1}$
  (vanishing for $S = I$; `recurrenceMatrix_ex_q1_p2_k1_erratum_row0`).
  (2) Lines 945–959 shift the strictly nonzero dual entries $\boxed{\cdot}$ upward by one row to
  $(3, 0), (4, 1), (7, 2), (8, 3), \dots$ and print literal $0$ at
  $(4, 0), (5, 1), (8, 2), (9, 3), \dots$. Because $n_{2;2}^+$ maps $0, 1, 2, 3 \mapsto 4, 5, 8, 9$,
  every Gauss–Borel factorizable $1 \times 2$ moment matrix satisfies
  $T_{2; 4, 0} = H_4 / H_0 \neq 0$, $T_{2; 5, 1} = H_5 / H_1 \neq 0$,
  $T_{2; 8, 2} = H_8 / H_2 \neq 0$, and $T_{2; 9, 3} = H_9 / H_3 \neq 0$
  (`recurrenceMatrix_ex_q1_p2_k1_dual_bottom`), whereas $3, 7 \in J_{2;2}$ and the entries at
  $(3, 0), (4, 1), (7, 2), (8, 3)$ are off-diagonal $\ast$-entries that vanish for $S = I$
  (`recurrenceMatrix_ex_q1_p2_k1_erratum_boxed_shift`).
- **Normalization switch between Definition 3.4 (`\label{Def: OrthogonalPoly}`, lines 672–680) and
  Theorem 4.7 (`\label{Recurrence Relation-GeneralCase}`, lines 1036–1050)**: Section 3 defines
  $B = H^{-1} S X_{[q]}$ (`polyB`) and $A = X_{[p]}^\top \bar{S}^\top$ (`polyA`), whereas Theorem
  4.7 and its proof (line 1049) use monic $B^{\mathrm{II}} = S X_{[q]}$ (`polyBMonic`) and
  normalized $A^{\mathrm{I}} = X_{[p]}^\top \bar{S}^\top H^{-1}$ (`polyANorm`). Under the
  Section 3 normalization, $T_1 B(\boldsymbol{x}) \neq x_1 B(\boldsymbol{x})$ whenever
  $H_0 \neq H_q$ (`recurrenceMatrix_supportMul_polyB_ne_smul`), and
  $A(\boldsymbol{x}) T_1 \neq x_1 A(\boldsymbol{x})$ whenever $H_0 \neq H_p$
  (`polyA_supportMul_recurrenceMatrix_ne_smul`); instead $B$ and $A$ satisfy the conjugated
  recurrence for $H^{-1} T_k H$.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Shift-Matrix Spectral Identities and Hankel-Type Symmetry -/

/-- Every shift matrix $\Lambda_{[r];k}$ has finite rows. -/
theorem hasFiniteRows_shiftMatrix (r : ℕ) (k : Fin 2) : (shiftMatrix r k).HasFiniteRows :=
  (Matrix.hasFiniteRows_iff _).mpr (finite_rowSupport_shiftMatrix r k)

/-- Every shift matrix $\Lambda_{[r];k}$ has finite columns. -/
theorem hasFiniteCols_shiftMatrix (r : ℕ) (k : Fin 2) : (shiftMatrix r k).HasFiniteCols :=
  (Matrix.hasFiniteCols_iff _).mpr (finite_colSupport_shiftMatrix r k)

/-- Every transposed shift matrix $\Lambda_{[r];k}^\top$ has finite rows. -/
theorem hasFiniteRows_shiftMatrix_transpose (r : ℕ) (k : Fin 2) :
    (shiftMatrix r k)ᵀ.HasFiniteRows :=
  (hasFiniteCols_shiftMatrix r k).transpose

/-- Every transposed shift matrix $\Lambda_{[r];k}^\top$ has finite columns. -/
theorem hasFiniteCols_shiftMatrix_transpose (r : ℕ) (k : Fin 2) :
    (shiftMatrix r k)ᵀ.HasFiniteCols :=
  (hasFiniteRows_shiftMatrix r k).transpose

/-- Semi-infinite matrix spectral identity
$\Lambda_{[r];k} X_{[r]}(\boldsymbol{x}) = x_k X_{[r]}(\boldsymbol{x})$. -/
theorem shiftMatrix_supportMul_monomialMatrix (r : ℕ) (k : Fin 2) :
    ((shiftMatrix r k).map MvPolynomial.C).supportMul (monomialMatrix r) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • monomialMatrix r := by
  refine Matrix.ext fun n b ↦ ?_
  rw [Matrix.supportMul_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [Matrix.map_apply] using shiftMatrix_mul_monomialMatrix r k n b

/-- Transposed semi-infinite matrix spectral identity
$X_{[r]}^\top(\boldsymbol{x}) \Lambda_{[r];k}^\top = x_k X_{[r]}^\top(\boldsymbol{x})$. -/
theorem monomialMatrix_transpose_supportMul_shiftMatrix_transpose (r : ℕ) (k : Fin 2) :
    (monomialMatrix r)ᵀ.supportMul ((shiftMatrix r k)ᵀ.map MvPolynomial.C) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • (monomialMatrix r)ᵀ := by
  refine Matrix.ext fun a n ↦ ?_
  rw [Matrix.supportMul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  have h := shiftMatrix_mul_monomialMatrix r k n a
  convert h using 1
  congr 1; ext m
  rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.transpose_apply, mul_comm]

/-- **Hankel-type symmetry (Proposition 4.1)**: for compact $\Delta \subseteq \mathbb{R}^2$ and
$k \in \{0, 1\}$, $\Lambda_{[q];k} \mathscr{M} = \mathscr{M} \Lambda_{[p];k}^\top$. -/
theorem shiftMatrix_supportMul_momentMatrix {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) (k : Fin 2) :
    (shiftMatrix q k).supportMul (momentMatrix q p Δ μ) =
      (momentMatrix q p Δ μ).supportMul (shiftMatrix p k)ᵀ := by
  rw [momentMatrix_def,
    ← supportMul_polyMatrixIntegral hΔ μ (hasFiniteRows_shiftMatrix q k),
    shiftMatrix_supportMul_monomialMatrix,
    ← polyMatrixIntegral_supportMul hΔ μ _ _ (hasFiniteCols_shiftMatrix_transpose p k),
    monomialMatrix_transpose_supportMul_shiftMatrix_transpose]
  ext n m
  simp only [polyMatrixIntegral_apply, Matrix.smul_apply, smul_eq_mul, evalBiv_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
    congrArg (signedIntegral Δ (μ b a)) (funext fun x ↦ by ring)

/-! ### 2. Recurrence Matrices $T_k$ and Dual Gauss–Borel Relation -/

/-- Recurrence matrix $T_k = S \Lambda_{[q];k} S^{-1}$ for $k \in \{0, 1\}$. -/
noncomputable def recurrenceMatrix (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) : Matrix ℕ ℕ ℝ :=
  (S.supportMul (shiftMatrix q k)).supportMul S.semiInfUnitLowerInv

/-- Definitional unfolding of `recurrenceMatrix`. -/
theorem recurrenceMatrix_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2) :
    recurrenceMatrix q S k =
      (S.supportMul (shiftMatrix q k)).supportMul S.semiInfUnitLowerInv := by rfl

/-- Entrywise formula for `recurrenceMatrix`. -/
@[simp, grind =] theorem recurrenceMatrix_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (k : Fin 2)
    (n m : ℕ) :
    recurrenceMatrix q S k n m =
      ∑ᶠ l : ℕ, (∑ᶠ t : ℕ, S n t * shiftMatrix q k t l) *
        (S.semiInfTrunc (max l m))⁻¹ ⟨l, by omega⟩ ⟨m, by omega⟩ := by
  simp only [recurrenceMatrix_def, Matrix.supportMul_apply, Matrix.semiInfUnitLowerInv_apply]

/-- Right-associated product form
`S.supportMul ((shiftMatrix q k).supportMul S.semiInfUnitLowerInv)` for
row-finite `S`. -/
theorem recurrenceMatrix_eq_supportMul_right {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.HasFiniteRows)
    (k : Fin 2) :
    recurrenceMatrix q S k = S.supportMul ((shiftMatrix q k).supportMul S.semiInfUnitLowerInv) := by
  rw [recurrenceMatrix_def, Matrix.supportMul_assoc_of_hasFiniteRows_left hS
    (hasFiniteRows_shiftMatrix q k)]

/-- Finite-sum entry formula for `recurrenceMatrix` when `S` is lower triangular and `q ≠ 0`. -/
theorem recurrenceMatrix_apply_of_isLowerTriangular (q : ℕ) [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsLowerTriangular) (k : Fin 2) (n m : ℕ) :
    recurrenceMatrix q S k n m =
      ∑ l ∈ Finset.range (n + 1), S n l * S.semiInfUnitLowerInv (nPlus q k l) m := by
  rw [recurrenceMatrix_eq_supportMul_right hS.hasFiniteRows_nat k, hS.supportMul_apply_nat]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (S n l * ·) ?_
  rw [Matrix.supportMul_apply, finsum_eq_single _ (nPlus q k l) fun t ht ↦ by
    rw [shiftMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht, zero_mul]]
  rw [shiftMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]

/-- Every recurrence matrix `recurrenceMatrix q S k` has finite rows whenever `S` is unit lower
triangular. -/
theorem hasFiniteRows_recurrenceMatrix (q : ℕ) {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular)
    (k : Fin 2) : (recurrenceMatrix q S k).HasFiniteRows := by
  rw [recurrenceMatrix_def]
  exact (hS.isLowerTriangular.hasFiniteRows_nat.supportMul
    (hasFiniteRows_shiftMatrix q k)).supportMul
    hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat

/-- Any Gauss–Borel factorizable mixed-type moment matrix has positive block sizes `q` and `p`. -/
theorem neZero_of_momentMatrix_isSemiInfGaussBorel {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    NeZero q ∧ NeZero p := by
  have hdet := (hGB.isUnit_det_semiInfTrunc 0).ne_zero
  refine ⟨⟨fun hq ↦ hdet ?_⟩, ⟨fun hp ↦ hdet ?_⟩⟩
  · subst hq
    have h0 : (momentMatrix 0 p Δ μ).semiInfTrunc 0 = 0 := by
      ext i j; simp [momentMatrix_apply]
    rw [h0, Matrix.det_zero]
  · subst hp
    have h0 : (momentMatrix q 0 Δ μ).semiInfTrunc 0 = 0 := by
      ext i j; simp [momentMatrix_apply]
    rw [h0, Matrix.det_zero]

private lemma diag_supportMul_inv_transpose_supportMul_transpose_diag_inv {q p : ℕ}
    {Δ : Set (ℝ × ℝ)}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))} {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    ((Matrix.diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ).supportMul
      (Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)) = 1 := by
  have hSb := hGB.isUnitLowerTriangular_right
  have hSbT := hSb.transpose.isUpperTriangular.hasFiniteCols_nat
  have hSbInvT := hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
  have hHinv := Matrix.hasFiniteCols_diagonal (fun n ↦ (h n)⁻¹)
  have hCanc : (Sbar.semiInfUnitLowerInv)ᵀ.supportMul Sbarᵀ = 1 := by
    rw [← Matrix.supportMul_transpose, hSb.supportMul_semiInfUnitLowerInv, Matrix.transpose_one]
  rw [Matrix.supportMul_assoc_of_hasFiniteCols_right hSbInvT (hSbT.supportMul hHinv),
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hSbT hHinv, hCanc, Matrix.one_supportMul,
    Matrix.diagonal_supportMul_diagonal]
  have h1 : (fun k ↦ h k * (h k)⁻¹) = fun _ ↦ 1 :=
    funext fun k ↦ mul_inv_cancel₀ (hGB.diag_ne_zero k)
  rw [h1, Matrix.diagonal_one]

/-- **Dual representation of $T_k$ (Proposition 4.3)**:
$T_k = H \bar{S}^{-\top} \Lambda_{[p];k}^\top \bar{S}^\top H^{-1}$. -/
theorem recurrenceMatrix_eq_dual {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) :
    recurrenceMatrix q S k =
      ((Matrix.diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ).supportMul
        (((shiftMatrix p k)ᵀ.supportMul Sbarᵀ).supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)) := by
  have hS := hGB.isUnitLowerTriangular_left
  have hSb := hGB.isUnitLowerTriangular_right
  have hSr := hS.isLowerTriangular.hasFiniteRows_nat
  have hSinvR := hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
  have hSbT := hSb.transpose.isUpperTriangular.hasFiniteCols_nat
  have hSbInvT := hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
  have hH := Matrix.hasFiniteCols_diagonal h
  have hHinv := Matrix.hasFiniteCols_diagonal (fun n ↦ (h n)⁻¹)
  have hLamT := hasFiniteCols_shiftMatrix_transpose p k
  let U : Matrix ℕ ℕ ℝ := (Matrix.diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ
  let R : Matrix ℕ ℕ ℝ := Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)
  have hU : U.HasFiniteCols := hH.supportMul hSbInvT
  have hR : R.HasFiniteCols := hSbT.supportMul hHinv
  have hsym := congrArg (S.supportMul ·) (shiftMatrix_supportMul_momentMatrix hΔ μ k)
  rw [← Matrix.supportMul_assoc_of_hasFiniteRows_left hSr (hasFiniteRows_shiftMatrix q k),
    ← Matrix.supportMul_assoc_of_hasFiniteRows_hasFiniteCols hSr hLamT,
      hGB.left_supportMul_eq] at hsym
  have hLHS : (S.supportMul (shiftMatrix q k)).supportMul (momentMatrix q p Δ μ) =
      (recurrenceMatrix q S k).supportMul U := by
    rw [hGB.eq_supportMul, ← Matrix.supportMul_assoc_of_hasFiniteRows_left
      (hSr.supportMul (hasFiniteRows_shiftMatrix q k)) hSinvR, recurrenceMatrix_def]
  rw [hLHS] at hsym
  have hmul := congrArg (·.supportMul R) hsym
  rw [Matrix.supportMul_assoc_of_hasFiniteCols_right hU hR,
    diag_supportMul_inv_transpose_supportMul_transpose_diag_inv hGB, Matrix.supportMul_one,
    Matrix.supportMul_assoc_of_hasFiniteCols_right hLamT hR,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hSbT hHinv] at hmul
  exact hmul

/-- Transpose-conjugated dual form
$T_k = H ( \bar{S} \Lambda_{[p];k} \bar{S}^{-1} )^\top H^{-1}$. -/
theorem recurrenceMatrix_eq_diag_supportMul_transpose_recurrenceMatrix {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) :
    recurrenceMatrix q S k =
      ((Matrix.diagonal h).supportMul (recurrenceMatrix p Sbar k)ᵀ).supportMul
        (Matrix.diagonal fun n ↦ (h n)⁻¹) := by
  have hSb := hGB.isUnitLowerTriangular_right
  have hSbT := hSb.transpose.isUpperTriangular.hasFiniteCols_nat
  have hSbInvT := hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
  have hHinv := Matrix.hasFiniteCols_diagonal (fun n ↦ (h n)⁻¹)
  have hLamT := hasFiniteCols_shiftMatrix_transpose p k
  have hTbar : (recurrenceMatrix p Sbar k)ᵀ =
      (Sbar.semiInfUnitLowerInv)ᵀ.supportMul ((shiftMatrix p k)ᵀ.supportMul Sbarᵀ) := by
    rw [recurrenceMatrix_def, Matrix.supportMul_transpose, Matrix.supportMul_transpose]
  rw [recurrenceMatrix_eq_dual hΔ hGB k,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right (hLamT.supportMul hSbT) hHinv,
    Matrix.supportMul_assoc_of_hasFiniteCols_right hSbInvT (hLamT.supportMul hSbT), hTbar]

/-- Entrywise dual formula $T_{k; n, m} = \frac{H_n}{H_m} \bar{T}_{k; m, n}$ with
$\bar{T}_k = \bar{S} \Lambda_{[p];k} \bar{S}^{-1}$. -/
theorem recurrenceMatrix_apply_eq_dual {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n m : ℕ) :
    recurrenceMatrix q S k n m = (h n / h m) * recurrenceMatrix p Sbar k m n := by
  rw [recurrenceMatrix_eq_diag_supportMul_transpose_recurrenceMatrix hΔ hGB,
    Matrix.supportMul_diagonal_apply, Matrix.diagonal_supportMul_apply, Matrix.transpose_apply,
    div_eq_mul_inv]
  ring

/-! ### 3. Row and Column Band Structure and Boundary Formulas -/

/-- Upper band vanishing for `recurrenceMatrix r S k`: entry `(n, m)` vanishes whenever
$n_{r;k}^+(n) < m$. -/
theorem recurrenceMatrix_eq_zero_of_nPlus_lt (r : ℕ) [NeZero r] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) {n m : ℕ} (hm : nPlus r k n < m) :
    recurrenceMatrix r S k n m = 0 := by
  rw [recurrenceMatrix_apply_of_isLowerTriangular r hS.isLowerTriangular]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlt : nPlus r k l < m := lt_of_le_of_lt
    ((strictMono_nPlus r k).monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) hm
  rw [hS.semiInfUnitLowerInv.apply_of_lt hlt, mul_zero]

/-- Last nonzero entry in row $n$: $T_{k; n, n_{r;k}^+(n)} = 1$. -/
theorem recurrenceMatrix_nPlus_eq_one (r : ℕ) [NeZero r] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) (n : ℕ) :
    recurrenceMatrix r S k n (nPlus r k n) = 1 := by
  rw [recurrenceMatrix_apply_of_isLowerTriangular r hS.isLowerTriangular]
  rw [Finset.sum_eq_single n (fun l hl hln ↦ ?_) (fun hn ↦ absurd (Finset.mem_range.mpr
      (Nat.lt_succ_self n)) hn),
    hS.apply_diag n, hS.semiInfUnitLowerInv.apply_diag (nPlus r k n), mul_one]
  have hlt : nPlus r k l < nPlus r k n :=
    strictMono_nPlus r k (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hln)
  rw [hS.semiInfUnitLowerInv.apply_of_lt hlt, mul_zero]

/-- Column lower band vanishing for `recurrenceMatrix r S k`: entry `(i, n)` vanishes whenever
$i < N_{r;k}^-(n)$. -/
theorem recurrenceMatrix_eq_zero_of_lt_NMinus (r : ℕ) [NeZero r] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) {i n : ℕ} (hi : i < NMinus r k n) :
    recurrenceMatrix r S k i n = 0 := by
  have hlt : nPlus r k i < n := by
    by_contra hle
    exact (not_le_of_gt hi) ((NMinus_le_iff_le_nPlus r k n i).mpr (by omega))
  exact recurrenceMatrix_eq_zero_of_nPlus_lt r hS k hlt

/-- Column boundary entry $T_{k; N_{r;k}^-(n), n} = 1$ whenever $n \notin J_{r;k}$. -/
theorem recurrenceMatrix_NMinus_eq_one_of_notMem (r : ℕ) [NeZero r] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) {n : ℕ} (hn : n ∉ erasedRowSet r k) :
    recurrenceMatrix r S k (NMinus r k n) n = 1 := by
  have h := recurrenceMatrix_nPlus_eq_one r hS k (NMinus r k n)
  rwa [nPlus_NMinus_of_notMem hn] at h

/-- Row lower band vanishing: $T_{k; n, m} = 0$ whenever $m < N_{p;k}^-(n)$. -/
theorem recurrenceMatrix_row_eq_zero_of_lt_NMinus {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {n m : ℕ}
    (hm : m < NMinus p k n) : recurrenceMatrix q S k n m = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
    recurrenceMatrix_eq_zero_of_lt_NMinus p hGB.isUnitLowerTriangular_right k hm, mul_zero]

/-- Row support containment: $T_{k; n, m} = 0$ outside $[N_{p;k}^-(n), n_{q;k}^+(n)]$. -/
theorem recurrenceMatrix_row_eq_zero_of_notMem_Icc {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {n m : ℕ}
    (hm : m ∉ Finset.Icc (NMinus p k n) (nPlus q k n)) : recurrenceMatrix q S k n m = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [Finset.mem_Icc] at hm
  rcases lt_or_ge m (NMinus p k n) with hlt | hge
  · exact recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB k hlt
  · exact recurrenceMatrix_eq_zero_of_nPlus_lt q hGB.isUnitLowerTriangular_left k (by omega)

/-- Row first entry $T_{k; n, N_{p;k}^-(n)} = \frac{H_n}{H_{N_{p;k}^-(n)}} \neq 0$ whenever
$n \notin J_{p;k}$. -/
theorem recurrenceMatrix_row_NMinus_of_notMem {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {n : ℕ}
    (hn : n ∉ erasedRowSet p k) :
    recurrenceMatrix q S k n (NMinus p k n) = h n / h (NMinus p k n) ∧
      recurrenceMatrix q S k n (NMinus p k n) ≠ 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hval : recurrenceMatrix q S k n (NMinus p k n) = h n / h (NMinus p k n) := by
    rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
      recurrenceMatrix_NMinus_eq_one_of_notMem p hGB.isUnitLowerTriangular_right k hn, mul_one]
  exact ⟨hval, hval ▸ div_ne_zero (hGB.diag_ne_zero n) (hGB.diag_ne_zero (NMinus p k n))⟩

/-- **Row structure of $T_k$ (Proposition 4.5)**: for each row $n$, $N_{p;k}^-(n) < n_{q;k}^+(n)$,
entries outside $[N_{p;k}^-(n), n_{q;k}^+(n)]$ vanish, the last nonzero entry at
$(n, n_{q;k}^+(n))$ equals $1$, and whenever $n \notin J_{p;k}$ the entry at
$(n, N_{p;k}^-(n))$ equals $H_n / H_{N_{p;k}^-(n)} \neq 0$. -/
theorem recurrenceMatrix_row_structure {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    NMinus p k n < nPlus q k n ∧
      (∀ m ∉ Finset.Icc (NMinus p k n) (nPlus q k n), recurrenceMatrix q S k n m = 0) ∧
      recurrenceMatrix q S k n (nPlus q k n) = 1 ∧
      (n ∉ erasedRowSet p k →
        recurrenceMatrix q S k n (NMinus p k n) = h n / h (NMinus p k n) ∧
          recurrenceMatrix q S k n (NMinus p k n) ≠ 0) := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  exact ⟨NMinus_lt_nPlus p q k n,
    fun m hm ↦ recurrenceMatrix_row_eq_zero_of_notMem_Icc hΔ hGB k hm,
    recurrenceMatrix_nPlus_eq_one q hGB.isUnitLowerTriangular_left k n,
    fun hn ↦ recurrenceMatrix_row_NMinus_of_notMem hΔ hGB k hn⟩

/-- Column upper band vanishing: $T_{k; i, n} = 0$ whenever $n_{p;k}^+(n) < i$. -/
theorem recurrenceMatrix_col_eq_zero_of_nPlus_lt {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {i n : ℕ}
    (hi : nPlus p k n < i) : recurrenceMatrix q S k i n = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
    recurrenceMatrix_eq_zero_of_nPlus_lt p hGB.isUnitLowerTriangular_right k hi, mul_zero]

/-- Column support containment: $T_{k; i, n} = 0$ outside $[N_{q;k}^-(n), n_{p;k}^+(n)]$. -/
theorem recurrenceMatrix_col_eq_zero_of_notMem_Icc {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) {i n : ℕ}
    (hi : i ∉ Finset.Icc (NMinus q k n) (nPlus p k n)) : recurrenceMatrix q S k i n = 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  rw [Finset.mem_Icc] at hi
  rcases lt_or_ge i (NMinus q k n) with hlt | hge
  · exact recurrenceMatrix_eq_zero_of_lt_NMinus q hGB.isUnitLowerTriangular_left k hlt
  · exact recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB k (by omega)

/-- Column final strictly nonzero entry:
$T_{k; n_{p;k}^+(n), n} = \frac{H_{n_{p;k}^+(n)}}{H_n} \neq 0$. -/
theorem recurrenceMatrix_col_nPlus_eq_div {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    recurrenceMatrix q S k (nPlus p k n) n = h (nPlus p k n) / h n ∧
      recurrenceMatrix q S k (nPlus p k n) n ≠ 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hval : recurrenceMatrix q S k (nPlus p k n) n = h (nPlus p k n) / h n := by
    rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
      recurrenceMatrix_nPlus_eq_one p hGB.isUnitLowerTriangular_right k n, mul_one]
  exact ⟨hval, hval ▸ div_ne_zero (hGB.diag_ne_zero (nPlus p k n)) (hGB.diag_ne_zero n)⟩

/-- **Column structure of $T_k$ (Proposition 4.6)**: for each column $n$,
$N_{q;k}^-(n) < n_{p;k}^+(n)$, entries outside $[N_{q;k}^-(n), n_{p;k}^+(n)]$ vanish, the entry
at $(N_{q;k}^-(n), n)$ equals $1$ whenever $n \notin J_{q;k}$, and the final entry
$(n_{p;k}^+(n), n)$ equals $H_{n_{p;k}^+(n)} / H_n \neq 0$. -/
theorem recurrenceMatrix_col_structure {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) :
    NMinus q k n < nPlus p k n ∧
      (∀ i ∉ Finset.Icc (NMinus q k n) (nPlus p k n), recurrenceMatrix q S k i n = 0) ∧
      (n ∉ erasedRowSet q k → recurrenceMatrix q S k (NMinus q k n) n = 1) ∧
      recurrenceMatrix q S k (nPlus p k n) n = h (nPlus p k n) / h n ∧
      recurrenceMatrix q S k (nPlus p k n) n ≠ 0 := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  exact ⟨NMinus_lt_nPlus q p k n,
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_notMem_Icc hΔ hGB k hi,
    fun hn ↦ recurrenceMatrix_NMinus_eq_one_of_notMem q hGB.isUnitLowerTriangular_left k hn,
    recurrenceMatrix_col_nPlus_eq_div hΔ hGB k n⟩

/-- Every recurrence matrix `recurrenceMatrix q S k` arising from a semi-infinite Gauss–Borel
factorization of `momentMatrix` has finite columns. -/
theorem hasFiniteCols_recurrenceMatrix {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) :
    (recurrenceMatrix q S k).HasFiniteCols :=
  (Matrix.hasFiniteCols_iff _).mpr fun n ↦
    (Finset.Icc (NMinus q k n) (nPlus p k n)).finite_toSet.subset fun i hi ↦ by
      by_contra hnot
      exact hi (recurrenceMatrix_col_eq_zero_of_notMem_Icc hΔ hGB k hnot)

/-! ### 4. Matrix and Entrywise Recurrence Relations and Normalization Discrepancy -/

/-- **Matrix recurrence relation for $B^{\mathrm{II}}$ (Theorem 4.7, left family)**:
$T_k B^{\mathrm{II}}(\boldsymbol{x}) = x_k B^{\mathrm{II}}(\boldsymbol{x})$. -/
theorem recurrenceMatrix_supportMul_polyBMonic (q : ℕ) {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) :
    ((recurrenceMatrix q S k).map MvPolynomial.C).supportMul (polyBMonic q S) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyBMonic q S := by
  let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
  have hSr : S.HasFiniteRows := hS.isLowerTriangular.hasFiniteRows_nat
  have hSinvR : S.semiInfUnitLowerInv.HasFiniteRows :=
    hS.semiInfUnitLowerInv.isLowerTriangular.hasFiniteRows_nat
  have hSC : (S.map C).HasFiniteRows := hSr.map (map_zero C)
  have hLamC : ((shiftMatrix q k).map C).HasFiniteRows :=
    (hasFiniteRows_shiftMatrix q k).map (map_zero C)
  have hSinvC : (S.semiInfUnitLowerInv.map C).HasFiniteRows := hSinvR.map (map_zero C)
  have h1 : (S.semiInfUnitLowerInv.map C).supportMul (S.map C) = 1 := by
    rw [← Matrix.map_supportMul_of_hasFiniteRows C hSinvR, hS.semiInfUnitLowerInv_supportMul,
      Matrix.map_one C (map_zero C) (map_one C)]
  rw [recurrenceMatrix_def, polyBMonic_def,
    Matrix.map_supportMul_of_hasFiniteRows C (hSr.supportMul (hasFiniteRows_shiftMatrix q k)),
    Matrix.map_supportMul_of_hasFiniteRows C hSr,
    Matrix.supportMul_assoc_of_hasFiniteRows_left (hSC.supportMul hLamC) hSinvC,
    Matrix.supportMul_assoc_of_hasFiniteRows_left hSC hLamC,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left hSinvC hSC, h1, Matrix.one_supportMul,
    shiftMatrix_supportMul_monomialMatrix, Matrix.supportMul_smul_of_hasFiniteRows _ hSC]

/-- **Matrix recurrence relation for $A^{\mathrm{I}}$ (Theorem 4.7, right family)**:
$A^{\mathrm{I}}(\boldsymbol{x}) T_k = x_k A^{\mathrm{I}}(\boldsymbol{x})$. -/
theorem polyANorm_supportMul_recurrenceMatrix {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) :
    (polyANorm p Sbar h).supportMul ((recurrenceMatrix q S k).map MvPolynomial.C) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyANorm p Sbar h := by
  let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
  let H : Matrix ℕ ℕ ℝ := Matrix.diagonal h
  let Hinv : Matrix ℕ ℕ ℝ := Matrix.diagonal fun n ↦ (h n)⁻¹
  let U : Matrix ℕ ℕ ℝ := Sbarᵀ.supportMul Hinv
  let V : Matrix ℕ ℕ ℝ := H.supportMul (Sbar.semiInfUnitLowerInv)ᵀ
  let W : Matrix ℕ ℕ ℝ := (shiftMatrix p k)ᵀ.supportMul U
  have hSb := hGB.isUnitLowerTriangular_right
  have hSbT : Sbarᵀ.HasFiniteCols := hSb.transpose.isUpperTriangular.hasFiniteCols_nat
  have hSbInvT : (Sbar.semiInfUnitLowerInv)ᵀ.HasFiniteCols :=
    hSb.semiInfUnitLowerInv.transpose.isUpperTriangular.hasFiniteCols_nat
  have hH : H.HasFiniteCols := Matrix.hasFiniteCols_diagonal h
  have hHinv : Hinv.HasFiniteCols := Matrix.hasFiniteCols_diagonal _
  have hLamT : (shiftMatrix p k)ᵀ.HasFiniteCols := hasFiniteCols_shiftMatrix_transpose p k
  have hU : U.HasFiniteCols := hSbT.supportMul hHinv
  have hV : V.HasFiniteCols := hH.supportMul hSbInvT
  have hW : W.HasFiniteCols := hLamT.supportMul hU
  have hUC : (U.map C).HasFiniteCols := hU.map (map_zero C)
  have hVC : (V.map C).HasFiniteCols := hV.map (map_zero C)
  have hWC : (W.map C).HasFiniteCols := hW.map (map_zero C)
  have hLamTC : ((shiftMatrix p k)ᵀ.map C).HasFiniteCols := hLamT.map (map_zero C)
  have hUV : U.supportMul V = 1 := by
    have hHinvH : Hinv.supportMul H = 1 := by
      rw [Matrix.diagonal_supportMul_diagonal]
      have h1 : (fun n ↦ (h n)⁻¹ * h n) = fun _ ↦ 1 :=
        funext fun n ↦ inv_mul_cancel₀ (hGB.diag_ne_zero n)
      rw [h1, Matrix.diagonal_one]
    rw [Matrix.supportMul_assoc_of_hasFiniteCols_right hHinv (hH.supportMul hSbInvT),
      ← Matrix.supportMul_assoc_of_hasFiniteCols_right hH hSbInvT, hHinvH, Matrix.one_supportMul,
      ← Matrix.supportMul_transpose, hSb.semiInfUnitLowerInv_supportMul, Matrix.transpose_one]
  have hUVC : (U.map C).supportMul (V.map C) = 1 := by
    rw [← Matrix.map_supportMul_of_hasFiniteCols C hV, hUV,
      Matrix.map_one C (map_zero C) (map_one C)]
  have hT : recurrenceMatrix q S k = V.supportMul W := by
    rw [recurrenceMatrix_eq_dual hΔ hGB k,
      Matrix.supportMul_assoc_of_hasFiniteCols_right hSbT hHinv]
  have hA : polyANorm p Sbar h = (monomialMatrix p)ᵀ.supportMul (U.map C) := polyANorm_def p Sbar h
  rw [hA, hT, Matrix.map_supportMul_of_hasFiniteCols C hW,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hVC hWC,
    Matrix.supportMul_assoc_of_hasFiniteCols_right hUC hVC, hUVC, Matrix.supportMul_one,
    Matrix.map_supportMul_of_hasFiniteCols C hU,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hLamTC hUC,
    monomialMatrix_transpose_supportMul_shiftMatrix_transpose,
    Matrix.smul_supportMul_of_hasFiniteCols _ hUC]

/-- **Entrywise recurrence relation for $B^{\mathrm{II},(b)}_n$ (Theorem 4.7)**:
$x_k B^{\mathrm{II},(b)}_n(\boldsymbol{x}) = B^{\mathrm{II},(b)}_{n_{q;k}^+}(\boldsymbol{x})
+ \sum_{i = N_{p;k}^-}^{n_{q;k}^+ - 1} T_{k; n, i} B^{\mathrm{II},(b)}_i(\boldsymbol{x})$. -/
theorem X_mul_polyBMonic_apply {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (n : ℕ) (b : Fin q) :
    MvPolynomial.X k * polyBMonic q S n b =
      polyBMonic q S (nPlus q k n) b +
        ∑ i ∈ Finset.Ico (NMinus p k n) (nPlus q k n),
          MvPolynomial.C (recurrenceMatrix q S k n i) * polyBMonic q S i b := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hmat := congr_fun₂ (recurrenceMatrix_supportMul_polyBMonic q
    hGB.isUnitLowerTriangular_left k)
    n b
  have hsub : {i : ℕ | ((recurrenceMatrix q S k).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) n i ≠ 0} ⊆
      (Finset.Icc (NMinus p k n) (nPlus q k n) : Set ℕ) := fun i hi ↦ by
    by_contra hnot
    exact hi (by rw [Matrix.map_apply,
      recurrenceMatrix_row_eq_zero_of_notMem_Icc hΔ hGB k hnot, map_zero])
  rw [Matrix.smul_apply, smul_eq_mul,
    Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsub] at hmat
  rw [← Finset.Ico_succ_right_eq_Icc,
    ← Finset.insert_Ico_right_eq_Ico_succ (NMinus_lt_nPlus p q k n).le,
    Finset.sum_insert (fun hm ↦ (Finset.mem_Ico.mp hm).2.false), Matrix.map_apply,
    recurrenceMatrix_nPlus_eq_one q hGB.isUnitLowerTriangular_left k n, map_one, one_mul] at hmat
  simpa only [Matrix.map_apply] using hmat.symm

/-- **Entrywise recurrence relation for $A^{\mathrm{I},(a)}_n$ (Theorem 4.7)**:
$x_k A^{\mathrm{I},(a)}_n(\boldsymbol{x}) = T_{k; n_{p;k}^+, n}
A^{\mathrm{I},(a)}_{n_{p;k}^+}(\boldsymbol{x}) +
\sum_{i = N_{q;k}^-}^{n_{p;k}^+ - 1} T_{k; i, n} A^{\mathrm{I},(a)}_i(\boldsymbol{x})$. -/
theorem X_mul_polyANorm_apply {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (a : Fin p) (n : ℕ) :
    MvPolynomial.X k * polyANorm p Sbar h a n =
      MvPolynomial.C (recurrenceMatrix q S k (nPlus p k n) n) *
          polyANorm p Sbar h a (nPlus p k n) +
        ∑ i ∈ Finset.Ico (NMinus q k n) (nPlus p k n),
          MvPolynomial.C (recurrenceMatrix q S k i n) * polyANorm p Sbar h a i := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  have hmat := congr_fun₂ (polyANorm_supportMul_recurrenceMatrix hΔ hGB k) a n
  have hsub : {i : ℕ | ((recurrenceMatrix q S k).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) i n ≠ 0} ⊆
      (Finset.Icc (NMinus q k n) (nPlus p k n) : Set ℕ) := fun i hi ↦ by
    by_contra hnot
    exact hi (by rw [Matrix.map_apply,
      recurrenceMatrix_col_eq_zero_of_notMem_Icc hΔ hGB k hnot, map_zero])
  rw [Matrix.smul_apply, smul_eq_mul,
    Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub] at hmat
  rw [← Finset.Ico_succ_right_eq_Icc,
    ← Finset.insert_Ico_right_eq_Ico_succ (NMinus_lt_nPlus q p k n).le,
    Finset.sum_insert (fun hm ↦ (Finset.mem_Ico.mp hm).2.false)] at hmat
  simpa only [Matrix.map_apply, mul_comm] using hmat.symm

/-- Evaluated real matrix recurrence relation for $B^{\mathrm{II}}$:
$T_k B^{\mathrm{II}}(\boldsymbol{x}) = x_k B^{\mathrm{II}}(\boldsymbol{x})$. -/
theorem recurrenceMatrix_supportMul_map_evalBiv_polyBMonic (q : ℕ) {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (k : Fin 2) (x : ℝ × ℝ) :
    (recurrenceMatrix q S k).supportMul ((polyBMonic q S).map (evalBiv x)) =
      (![x.1, x.2] k) • (polyBMonic q S).map (evalBiv x) := by
  have hmat := congrArg (Matrix.map · (MvPolynomial.eval ![x.1, x.2]))
    (recurrenceMatrix_supportMul_polyBMonic q hS k)
  rw [Matrix.map_supportMul_of_hasFiniteRows _ ((hasFiniteRows_recurrenceMatrix q hS k).map
      (map_zero MvPolynomial.C))] at hmat
  have hT : ((recurrenceMatrix q S k).map MvPolynomial.C).map (MvPolynomial.eval ![x.1, x.2]) =
      recurrenceMatrix q S k := by ext i j; simp
  have hB : (polyBMonic q S).map (MvPolynomial.eval ![x.1, x.2]) =
      (polyBMonic q S).map (evalBiv x) := by ext i j; simp only [Matrix.map_apply, evalBiv_def]
  rw [hT, hB] at hmat
  refine hmat.trans ?_
  ext i j; simp [evalBiv_def]

/-- Evaluated real matrix recurrence relation for $A^{\mathrm{I}}$:
$A^{\mathrm{I}}(\boldsymbol{x}) T_k = x_k A^{\mathrm{I}}(\boldsymbol{x})$. -/
theorem map_evalBiv_polyANorm_supportMul_recurrenceMatrix {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (x : ℝ × ℝ) :
    ((polyANorm p Sbar h).map (evalBiv x)).supportMul (recurrenceMatrix q S k) =
      (![x.1, x.2] k) • (polyANorm p Sbar h).map (evalBiv x) := by
  have hmat := congrArg (Matrix.map · (MvPolynomial.eval ![x.1, x.2]))
    (polyANorm_supportMul_recurrenceMatrix hΔ hGB k)
  rw [Matrix.map_supportMul_of_hasFiniteCols _ ((hasFiniteCols_recurrenceMatrix hΔ hGB k).map
      (map_zero MvPolynomial.C))] at hmat
  have hT : ((recurrenceMatrix q S k).map MvPolynomial.C).map (MvPolynomial.eval ![x.1, x.2]) =
      recurrenceMatrix q S k := by ext i j; simp
  have hA : (polyANorm p Sbar h).map (MvPolynomial.eval ![x.1, x.2]) =
      (polyANorm p Sbar h).map (evalBiv x) := by
    ext i j; simp only [Matrix.map_apply, evalBiv_def]
  rw [hT, hA] at hmat
  refine hmat.trans ?_
  ext i j; simp [evalBiv_def]

/-- Evaluated entrywise recurrence relation for $B^{\mathrm{II},(b)}_n(\boldsymbol{x})$. -/
theorem evalBiv_X_mul_polyBMonic_apply {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (x : ℝ × ℝ)
    (n : ℕ) (b : Fin q) :
    (![x.1, x.2] k) * evalBiv x (polyBMonic q S n b) =
      evalBiv x (polyBMonic q S (nPlus q k n) b) +
        ∑ i ∈ Finset.Ico (NMinus p k n) (nPlus q k n),
          recurrenceMatrix q S k n i * evalBiv x (polyBMonic q S i b) := by
  have hX : evalBiv x (MvPolynomial.X k) = ![x.1, x.2] k := by
    rw [evalBiv_def, MvPolynomial.eval_X]
  have hpoly := congrArg (evalBiv x) (X_mul_polyBMonic_apply hΔ hGB k n b)
  simpa only [evalBiv_mul, evalBiv_add, evalBiv_finset_sum, evalBiv_C, hX] using hpoly

/-- Evaluated entrywise recurrence relation for $A^{\mathrm{I},(a)}_n(\boldsymbol{x})$. -/
theorem evalBiv_X_mul_polyANorm_apply {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) (x : ℝ × ℝ)
    (a : Fin p) (n : ℕ) :
    (![x.1, x.2] k) * evalBiv x (polyANorm p Sbar h a n) =
      recurrenceMatrix q S k (nPlus p k n) n * evalBiv x (polyANorm p Sbar h a (nPlus p k n)) +
        ∑ i ∈ Finset.Ico (NMinus q k n) (nPlus p k n),
          recurrenceMatrix q S k i n * evalBiv x (polyANorm p Sbar h a i) := by
  have hX : evalBiv x (MvPolynomial.X k) = ![x.1, x.2] k := by
    rw [evalBiv_def, MvPolynomial.eval_X]
  have hpoly := congrArg (evalBiv x) (X_mul_polyANorm_apply hΔ hGB k a n)
  simpa only [evalBiv_mul, evalBiv_add, evalBiv_finset_sum, evalBiv_C, hX] using hpoly

/-- Conjugated matrix recurrence $(H^{-1} T_k H) B(\boldsymbol{x}) = x_k B(\boldsymbol{x})$
under the Section 3 normalization $B = H^{-1} S X_{[q]}$. -/
theorem diag_inv_supportMul_recurrenceMatrix_supportMul_diag_supportMul_polyB (q : ℕ)
    {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) {h : ℕ → ℝ} (hh : ∀ n, h n ≠ 0) (k : Fin 2) :
    ((((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul (recurrenceMatrix q S k)).supportMul
        (Matrix.diagonal h)).map MvPolynomial.C).supportMul (polyB q S h) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyB q S h := by
  let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
  let H : Matrix ℕ ℕ ℝ := Matrix.diagonal h
  let Hinv : Matrix ℕ ℕ ℝ := Matrix.diagonal fun n ↦ (h n)⁻¹
  have hTR : (recurrenceMatrix q S k).HasFiniteRows := hasFiniteRows_recurrenceMatrix q hS k
  have hHinvR : Hinv.HasFiniteRows := Matrix.hasFiniteRows_diagonal _
  have hHR : H.HasFiniteRows := Matrix.hasFiniteRows_diagonal _
  have hHinvC : (Hinv.map C).HasFiniteRows := hHinvR.map (map_zero C)
  have hTC : ((recurrenceMatrix q S k).map C).HasFiniteRows := hTR.map (map_zero C)
  have hHC : (H.map C).HasFiniteRows := hHR.map (map_zero C)
  rw [Matrix.map_supportMul_of_hasFiniteRows C (hHinvR.supportMul hTR),
    Matrix.map_supportMul_of_hasFiniteRows C hHinvR,
    Matrix.supportMul_assoc_of_hasFiniteRows_left (hHinvC.supportMul hTC) hHC,
    Matrix.supportMul_assoc_of_hasFiniteRows_left hHinvC hTC,
    ← polyBMonic_eq_diag_supportMul_polyB q S hh,
    recurrenceMatrix_supportMul_polyBMonic q hS k,
    Matrix.supportMul_smul_of_hasFiniteRows _ hHinvC,
    ← polyB_eq_diag_inv_supportMul_polyBMonic]

/-- Conjugated matrix recurrence $A(\boldsymbol{x}) (H^{-1} T_k H) = x_k A(\boldsymbol{x})$
under the Section 3 normalization $A = X_{[p]}^\top \bar{S}^\top$. -/
theorem polyA_supportMul_diag_inv_supportMul_recurrenceMatrix_supportMul_diag {q p : ℕ}
    {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (k : Fin 2) :
    (polyA p Sbar).supportMul
        ((((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul (recurrenceMatrix q S k)).supportMul
          (Matrix.diagonal h)).map MvPolynomial.C) =
      (MvPolynomial.X k : MvPolynomial (Fin 2) ℝ) • polyA p Sbar := by
  let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
  let H : Matrix ℕ ℕ ℝ := Matrix.diagonal h
  let Hinv : Matrix ℕ ℕ ℝ := Matrix.diagonal fun n ↦ (h n)⁻¹
  have hTC : (recurrenceMatrix q S k).HasFiniteCols := hasFiniteCols_recurrenceMatrix hΔ hGB k
  have hHinvC : Hinv.HasFiniteCols := Matrix.hasFiniteCols_diagonal _
  have hHC : H.HasFiniteCols := Matrix.hasFiniteCols_diagonal _
  have hHinvCC : (Hinv.map C).HasFiniteCols := hHinvC.map (map_zero C)
  have hTCC : ((recurrenceMatrix q S k).map C).HasFiniteCols := hTC.map (map_zero C)
  have hHCC : (H.map C).HasFiniteCols := hHC.map (map_zero C)
  rw [Matrix.map_supportMul_of_hasFiniteCols C hHC,
    Matrix.map_supportMul_of_hasFiniteCols C hTC,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right (hHinvCC.supportMul hTCC) hHCC,
    ← Matrix.supportMul_assoc_of_hasFiniteCols_right hHinvCC hTCC,
    ← polyANorm_eq_polyA_supportMul_diag_inv,
    polyANorm_supportMul_recurrenceMatrix hΔ hGB k,
    Matrix.smul_supportMul_of_hasFiniteCols _ hHCC,
    ← polyA_eq_polyANorm_supportMul_diag p Sbar hGB.diag_ne_zero]

/-- **Normalization discrepancy for `polyB`**: under the Section 3 normalization
$B = H^{-1} S X_{[q]}$, $T_1 B(\boldsymbol{x}) \neq x_1 B(\boldsymbol{x})$ whenever
$H_0 \neq H_q$. -/
theorem recurrenceMatrix_supportMul_polyB_ne_smul (q : ℕ) [NeZero q] {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) {h : ℕ → ℝ} (hh : h 0 ≠ h q) :
    ((recurrenceMatrix q S 0).map MvPolynomial.C).supportMul (polyB q S h) ≠
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyB q S h := by
  intro heq
  let b₀ : Fin q := ⟨0, NeZero.pos q⟩
  have hb0 : (b₀ : ℕ) = 0 := rfl
  have h00 := congr_arg (fun P : MvPolynomial (Fin 2) ℝ ↦ P.coeff (bivMonomialExp 1 0))
    (congr_fun₂ heq 0 b₀)
  have hmpos : monomialGrlexPos (bivMonomialExp 1 0) = 1 := by
    rw [monomialGrlexPos_apply, bivMonomialExp_zero, bivMonomialExp_one, triNum_one]
  have hnPlus0 : nPlus q 0 0 = q := by
    rw [nPlus_def, Nat.cast_zero, zero_div, specialF_zero]; simp
  have hsub : {i : ℕ | ((recurrenceMatrix q S 0).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) 0 i ≠ 0} ⊆
      (Finset.range (q + 1) : Set ℕ) := fun i hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hi (by rw [Matrix.map_apply,
      recurrenceMatrix_eq_zero_of_nPlus_lt q hS 0 (by rw [hnPlus0]; omega), map_zero])
  have hT1 : recurrenceMatrix q S 0 0 q = 1 := by
    simpa only [hnPlus0] using recurrenceMatrix_nPlus_eq_one q hS 0 0
  have hLHS : (((recurrenceMatrix q S 0).map MvPolynomial.C).supportMul (polyB q S h) 0 b₀).coeff
      (bivMonomialExp 1 0) = (h q)⁻¹ := by
    rw [Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsub, MvPolynomial.coeff_sum]
    simp_rw [Matrix.map_apply, MvPolynomial.coeff_C_mul,
      coeff_polyB hS.isLowerTriangular, hmpos, one_mul]
    rw [Finset.sum_eq_single q (fun i hi hiq ↦ ?_) (fun hq ↦ absurd (Finset.mem_range.mpr
        (Nat.lt_succ_self q)) hq)]
    · rw [hT1, hb0, Nat.add_zero, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot,
        hS.apply_diag q, one_mul, mul_one]
    · have hlt : i < q := by rw [Finset.mem_range] at hi; omega
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (by change ¬ q + 0 ≤ i; omega), mul_zero]
  have hRHS : (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyB q S h) 0 b₀).coeff
      (bivMonomialExp 1 0) = (h 0)⁻¹ := by
    have hexp : bivMonomialExp 1 0 = Finsupp.single 0 1 + (0 : Fin 2 →₀ ℕ) := by
      simp [bivMonomialExp_def]
    rw [Matrix.smul_apply, smul_eq_mul, hexp, MvPolynomial.coeff_X_mul,
      coeff_polyB hS.isLowerTriangular]
    have hm0 : monomialGrlexPos (0 : Fin 2 →₀ ℕ) = 0 := by
      rw [monomialGrlexPos_apply]; simp [triNum_zero]
    rw [hm0, zero_mul, Nat.zero_add,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (le_refl 0) hnot, hS.apply_diag 0, mul_one]
  rw [hLHS, hRHS, inv_inj] at h00
  exact hh h00.symm

/-- **Normalization discrepancy for `polyA`**: under the Section 3 normalization
$A = X_{[p]}^\top \bar{S}^\top$, $A(\boldsymbol{x}) T_1 \neq x_1 A(\boldsymbol{x})$ whenever
$H_0 \neq H_p$. -/
theorem polyA_supportMul_recurrenceMatrix_ne_smul {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (hh : h 0 ≠ h p) :
    (polyA p Sbar).supportMul ((recurrenceMatrix q S 0).map MvPolynomial.C) ≠
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyA p Sbar := by
  have ⟨_, _⟩ := neZero_of_momentMatrix_isSemiInfGaussBorel hGB
  intro heq
  let a₀ : Fin p := ⟨0, NeZero.pos p⟩
  have ha0 : (a₀ : ℕ) = 0 := rfl
  have h00 := congr_arg (fun P : MvPolynomial (Fin 2) ℝ ↦ P.coeff (bivMonomialExp 1 0))
    (congr_fun₂ heq a₀ 0)
  have hmpos : monomialGrlexPos (bivMonomialExp 1 0) = 1 := by
    rw [monomialGrlexPos_apply, bivMonomialExp_zero, bivMonomialExp_one, triNum_one]
  have hnPlus0 : nPlus p 0 0 = p := by
    rw [nPlus_def, Nat.cast_zero, zero_div, specialF_zero]; simp
  have hsub : {i : ℕ | ((recurrenceMatrix q S 0).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) i 0 ≠ 0} ⊆
      (Finset.range (p + 1) : Set ℕ) := fun i hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hi (by rw [Matrix.map_apply,
      recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [hnPlus0]; omega), map_zero])
  have hTp : recurrenceMatrix q S 0 p 0 = h p / h 0 := by
    simpa only [hnPlus0] using (recurrenceMatrix_col_nPlus_eq_div hΔ hGB 0 0).1
  have hLHS : ((polyA p Sbar).supportMul ((recurrenceMatrix q S 0).map MvPolynomial.C) a₀ 0).coeff
      (bivMonomialExp 1 0) = h p / h 0 := by
    rw [Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub, MvPolynomial.coeff_sum]
    have hterm : ∀ i : ℕ, (polyA p Sbar a₀ i *
        ((recurrenceMatrix q S 0).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) i 0).coeff
          (bivMonomialExp 1 0) =
        recurrenceMatrix q S 0 i 0 * (polyA p Sbar a₀ i).coeff (bivMonomialExp 1 0) :=
      fun i ↦ by rw [Matrix.map_apply, mul_comm, MvPolynomial.coeff_C_mul]
    simp_rw [hterm, coeff_polyA hGB.isUnitLowerTriangular_right.isLowerTriangular, hmpos, one_mul]
    rw [Finset.sum_eq_single p (fun i hi hip ↦ ?_) (fun hp ↦ absurd (Finset.mem_range.mpr
        (Nat.lt_succ_self p)) hp)]
    · rw [hTp, ha0, Nat.add_zero, ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot,
        hGB.isUnitLowerTriangular_right.apply_diag p, mul_one]
    · have hlt : i < p := by rw [Finset.mem_range] at hi; omega
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (by change ¬ p + 0 ≤ i; omega), mul_zero]
  have hRHS : (((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyA p Sbar) a₀ 0).coeff
      (bivMonomialExp 1 0) = 1 := by
    have hexp : bivMonomialExp 1 0 = Finsupp.single 0 1 + (0 : Fin 2 →₀ ℕ) := by
      simp [bivMonomialExp_def]
    rw [Matrix.smul_apply, smul_eq_mul, hexp, MvPolynomial.coeff_X_mul,
      coeff_polyA hGB.isUnitLowerTriangular_right.isLowerTriangular]
    have hm0 : monomialGrlexPos (0 : Fin 2 →₀ ℕ) = 0 := by
      rw [monomialGrlexPos_apply]; simp [triNum_zero]
    rw [hm0, zero_mul, Nat.zero_add,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (le_refl 0) hnot,
      hGB.isUnitLowerTriangular_right.apply_diag 0]
  rw [hLHS, hRHS, div_eq_one_iff_eq (hGB.diag_ne_zero 0)] at h00
  exact hh h00.symm

private lemma integral_Icc_zero_one_pow (m n : ℕ) :
    ∫ x : ℝ × ℝ in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, x.1 ^ m * x.2 ^ n ∂volume =
      (1 / ((m : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) := by
  have hone : ∀ k : ℕ, ∫ t : ℝ in Set.Icc (0 : ℝ) 1, t ^ k ∂volume =
      1 / ((k : ℝ) + 1) := fun k ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (f := fun t : ℝ ↦ t ^ m)
    (g := fun t : ℝ ↦ t ^ n), hone m, hone n]

private lemma signedIntegral_unitSquare_eq_setIntegral (f : ℝ × ℝ → ℝ) :
    let Δ : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
    let _hfin : IsFiniteMeasure (volume.restrict Δ) :=
      isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    signedIntegral Δ (volume.restrict Δ).toSignedMeasure f = ∫ x in Δ, f x ∂volume := by
  intro Δ _hfin
  have hJ : (volume.restrict Δ).toSignedMeasure.toJordanDecomposition =
      ⟨volume.restrict Δ, 0, Measure.MutuallySingular.zero_right⟩ := by
    apply SignedMeasure.toJordanDecomposition_eq
    simp [JordanDecomposition.toSignedMeasure]
  rw [signedIntegral_def, hJ]
  simp [Measure.restrict_restrict_of_subset Subset.rfl]

/-- **Non-vacuous Gauss–Borel witness for recurrence relations and normalization discrepancy**:
on the compact unit square $\Delta = [0, 1]^2$ with Lebesgue measure ($q = 1, p = 1$), the moment
matrix admits a unique semi-infinite Gauss–Borel factorization $(S, h, \bar{S})$ with
$h_0 = 1 \neq 1 / 12 = h_1$, satisfying Theorem 4.7 for $(B^{\mathrm{II}}, A^{\mathrm{I}})$ while
falsifying $T_1 B = x_1 B$ and $A T_1 = x_1 A$ under the Section 3 normalization. -/
theorem exists_momentMatrix_isSemiInfGaussBorel_recurrence_discrepancy :
    ∃ (Δ : Set (ℝ × ℝ)) (μ : Matrix (Fin 1) (Fin 1) (SignedMeasure (ℝ × ℝ)))
      (S Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ),
      IsCompact Δ ∧
      (momentMatrix 1 1 Δ μ).IsSemiInfGaussBorel S h Sbar ∧
      h 0 = 1 ∧ h 1 = 1 / 12 ∧ h 0 ≠ h 1 ∧
      ((recurrenceMatrix 1 S 0).map MvPolynomial.C).supportMul (polyBMonic 1 S) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyBMonic 1 S ∧
      (polyANorm 1 Sbar h).supportMul ((recurrenceMatrix 1 S 0).map MvPolynomial.C) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyANorm 1 Sbar h ∧
      ((recurrenceMatrix 1 S 0).map MvPolynomial.C).supportMul (polyB 1 S h) ≠
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyB 1 S h ∧
      (polyA 1 Sbar).supportMul ((recurrenceMatrix 1 S 0).map MvPolynomial.C) ≠
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) • polyA 1 Sbar := by
  let Δ : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hΔ : IsCompact Δ := isCompact_Icc.prod isCompact_Icc
  have _hfin : IsFiniteMeasure (volume.restrict Δ) :=
    isFiniteMeasure_restrict.mpr hΔ.measure_lt_top.ne
  let μ : Matrix (Fin 1) (Fin 1) (SignedMeasure (ℝ × ℝ)) :=
    Matrix.of fun _ _ ↦ (volume.restrict Δ).toSignedMeasure
  let M : Matrix ℕ ℕ ℝ := momentMatrix 1 1 Δ μ
  have hM_entry : ∀ i j : ℕ, M i j =
      ∫ x in Δ, evalBiv x (monomialMatrix 1 i 0) * evalBiv x (monomialMatrix 1 j 0) ∂volume :=
    fun i j ↦ by
      simp only [M, momentMatrix_apply, Fin.sum_univ_one]
      exact signedIntegral_unitSquare_eq_setIntegral _
  have hposdef : ∀ n : ℕ, (M.semiInfTrunc n).PosDef := by
    intro n
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.semiInfTrunc_apply, hM_entry]
      exact setIntegral_congr_fun hΔ.measurableSet fun x _ ↦ mul_comm _ _
    · let P : MvPolynomial (Fin 2) ℝ :=
        ∑ k : Fin (n + 1), MvPolynomial.C (c k) * monomialMatrix 1 k.1 0
      have hint : ∀ i j : Fin (n + 1), IntegrableOn (fun x : ℝ × ℝ ↦
          c i * evalBiv x (monomialMatrix 1 i.1 0) *
            (c j * evalBiv x (monomialMatrix 1 j.1 0))) Δ volume := fun i j ↦
        ((continuous_const.mul (continuous_evalBiv _)).mul
          (continuous_const.mul (continuous_evalBiv _))).continuousOn.integrableOn_compact hΔ
      have hint_sum : ∀ i : Fin (n + 1), IntegrableOn (fun x : ℝ × ℝ ↦
          ∑ j : Fin (n + 1), c i * evalBiv x (monomialMatrix 1 i.1 0) *
            (c j * evalBiv x (monomialMatrix 1 j.1 0))) Δ volume := fun i ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j
      have hquad : star c ⬝ᵥ (M.semiInfTrunc n *ᵥ c) = ∫ x in Δ, (evalBiv x P) ^ 2 ∂volume := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.semiInfTrunc_apply, hM_entry]
        calc ∑ i : Fin (n + 1), c i * ∑ j : Fin (n + 1),
                (∫ x in Δ, evalBiv x (monomialMatrix 1 i.1 0) *
                  evalBiv x (monomialMatrix 1 j.1 0) ∂volume) * c j
            = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                ∫ x in Δ, (c i * evalBiv x (monomialMatrix 1 i.1 0)) *
                  (c j * evalBiv x (monomialMatrix 1 j.1 0)) ∂volume := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← integral_mul_const, ← integral_const_mul]
              exact setIntegral_congr_fun hΔ.measurableSet fun x _ ↦ by ring
          _ = ∑ i : Fin (n + 1), ∫ x in Δ, ∑ j : Fin (n + 1),
                (c i * evalBiv x (monomialMatrix 1 i.1 0)) *
                  (c j * evalBiv x (monomialMatrix 1 j.1 0)) ∂volume :=
              Finset.sum_congr rfl fun i _ ↦
                (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
          _ = ∫ x in Δ, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                (c i * evalBiv x (monomialMatrix 1 i.1 0)) *
                  (c j * evalBiv x (monomialMatrix 1 j.1 0)) ∂volume :=
              (integral_finsetSum Finset.univ fun i _ ↦ hint_sum i).symm
          _ = ∫ x in Δ, (evalBiv x P) ^ 2 ∂volume :=
              setIntegral_congr_fun hΔ.measurableSet fun x _ ↦ by
                simp only [P, evalBiv_finset_sum, evalBiv_mul, evalBiv_C, sq, Finset.sum_mul_sum]
      rw [hquad]
      have hPne : P ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
        have hmon : ∀ k : ℕ, monomialMatrix 1 k 0 =
            MvPolynomial.monomial (grlexMonomialExp k) (1 : ℝ) := fun k ↦ by
          simp only [monomialMatrix_apply, Nat.mod_one, Fin.val_zero, ↓reduceIte, Nat.div_one,
            ← monomial_bivMonomialExp_one, grlexMonomialExp_def]
        have hcoeff : P.coeff (grlexMonomialExp i₀.1) = c i₀ := by
          simp only [P, MvPolynomial.coeff_sum, hmon, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single i₀ (fun k _ hki ↦ ite_eq_right_iff.mpr fun heq ↦
              absurd (Fin.ext (by
                have h := congr_arg monomialGrlexPos heq
                simpa only [monomialGrlexPos_grlexMonomialExp] using h)) hki)
            (fun hi ↦ absurd (Finset.mem_univ i₀) hi), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        intro hP0; rw [hP0, AddMonoidAlgebra.coeff_zero] at hcoeff; exact hi₀ hcoeff.symm
      have hx0 : ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, evalBiv x₀ P ≠ 0 := by
        by_contra hvan; push Not at hvan
        exact hPne (MvPolynomial.funext_set (fun _ ↦ Set.Ioo (0 : ℝ) 1)
          (fun _ ↦ Set.Ioo_infinite zero_lt_one) fun v hv ↦ by
            have h0 := hvan (v 0, v 1) ⟨hv 0 trivial, hv 1 trivial⟩
            have hv_eq : ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
            rwa [evalBiv_def, hv_eq] at h0)
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hx0
      let U : Set (ℝ × ℝ) :=
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ∩ {x : ℝ × ℝ | 0 < (evalBiv x P) ^ 2}
      have hU_open : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter
        (isOpen_lt continuous_const ((continuous_evalBiv P).pow 2))
      have hU_sub : U ⊆ Function.support (fun x ↦ (evalBiv x P) ^ 2) ∩ Δ := fun x ⟨hx1, hx2⟩ ↦
        ⟨ne_of_gt hx2, Ioo_subset_Icc_self hx1.1, Ioo_subset_Icc_self hx1.2⟩
      exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg (evalBiv x P))
        (((continuous_evalBiv P).pow 2).continuousOn.integrableOn_compact hΔ)).mpr
        (lt_of_lt_of_le (hU_open.measure_pos volume ⟨x₀, hx₀_mem, sq_pos_of_ne_zero hx₀_ne⟩)
          (measure_mono hU_sub))
  obtain ⟨S, h, Sbar, hGB⟩ := (momentMatrix_exists_isSemiInfGaussBorel_iff 1 1 Δ μ).mpr
    fun n ↦ (hposdef n).det_pos.ne'
  have hX0 : monomialMatrix 1 0 0 = 1 := by
    have h0 : (grlexEquiv.symm 0).1 = (0, 0) :=
      (grlexRel_iff_grlexEquiv_symm 0 0 0).mp ((grlexRel_iff _ _ _).mpr ⟨le_rfl, rfl⟩)
    simp [monomialMatrix_apply, h0]
  have hX1 : monomialMatrix 1 1 0 = MvPolynomial.X 0 := by
    have h1 : (grlexEquiv.symm 1).1 = (1, 0) :=
      (grlexRel_iff_grlexEquiv_symm 1 1 0).mp ((grlexRel_iff _ _ _).mpr ⟨Nat.zero_le 1, by simp⟩)
    simp [monomialMatrix_apply, h1]
  have hM00 : M 0 0 = 1 := by
    have hI := integral_Icc_zero_one_pow 0 0
    simp only [pow_zero, mul_one] at hI
    rw [hM_entry, hX0]; dsimp only [Δ]
    simpa only [evalBiv_one, mul_one] using hI.trans (by norm_num)
  have hM01 : M 0 1 = 1 / 2 := by
    have hI := integral_Icc_zero_one_pow 1 0
    simp only [pow_one, pow_zero, mul_one] at hI
    rw [hM_entry, hX0, hX1]; dsimp only [Δ]
    simpa only [evalBiv_one, evalBiv_X_zero, one_mul] using hI.trans (by norm_num)
  have hM10 : M 1 0 = 1 / 2 := by
    have hI := integral_Icc_zero_one_pow 1 0
    simp only [pow_one, pow_zero, mul_one] at hI
    rw [hM_entry, hX0, hX1]; dsimp only [Δ]
    simpa only [evalBiv_one, evalBiv_X_zero, mul_one] using hI.trans (by norm_num)
  have hM11 : M 1 1 = 1 / 3 := by
    have hI := integral_Icc_zero_one_pow 2 0
    simp only [pow_zero, mul_one] at hI
    rw [hM_entry, hX1]; dsimp only [Δ]
    simpa only [evalBiv_X_zero, sq] using hI.trans (by norm_num)
  have hh0 : h 0 = 1 := by
    rw [hGB.diag_zero_eq_det, Matrix.det_fin_one, Matrix.semiInfTrunc_apply]; exact hM00
  have hh1 : h 1 = 1 / 12 := by
    rw [hGB.diag_succ_eq_div 0, Matrix.det_fin_two, Matrix.det_fin_one]
    change (M 0 0 * M 1 1 - M 0 1 * M 1 0) / M 0 0 = 1 / 12
    rw [hM00, hM01, hM10, hM11]; norm_num
  have hhne : h 0 ≠ h 1 := by rw [hh0, hh1]; norm_num
  exact ⟨Δ, μ, S, Sbar, h, hΔ, hGB, hh0, hh1, hhne,
    recurrenceMatrix_supportMul_polyBMonic 1 hGB.isUnitLowerTriangular_left 0,
    polyANorm_supportMul_recurrenceMatrix hΔ hGB 0,
    recurrenceMatrix_supportMul_polyB_ne_smul 1 hGB.isUnitLowerTriangular_left hhne,
    polyA_supportMul_recurrenceMatrix_ne_smul hΔ hGB hhne⟩

/-! ### 5. Section 4 Example ($q = 1, p = 2$) and $T_2$ Matrix Errata -/

private lemma specialF_zero_to_six :
    specialF 0 = 0 ∧ specialF 1 = 1 ∧ specialF 2 = 1 ∧ specialF 3 = 2 ∧
      specialF 4 = 2 ∧ specialF 5 = 2 ∧ specialF 6 = 3 := by
  have h0 : specialF 0 = 0 := specialF_zero
  have h1 : specialF 1 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 1) (i := 1)).mpr (by norm_num [triNum_def])
  have h2 : specialF 2 = 1 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 2) (i := 1)).mpr (by norm_num [triNum_def])
  have h3 : specialF 3 = 2 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 3) (i := 2)).mpr (by norm_num [triNum_def])
  have h4 : specialF 4 = 2 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 4) (i := 2)).mpr (by norm_num [triNum_def])
  have h5 : specialF 5 = 2 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 5) (i := 2)).mpr (by norm_num [triNum_def])
  have h6 : specialF 6 = 3 := by
    exact_mod_cast (specialF_eq_natCast_iff (x := 6) (i := 3)).mpr (by norm_num [triNum_def])
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma nPlus_one_zero_small :
    nPlus 1 0 0 = 1 ∧ nPlus 1 0 1 = 3 ∧ nPlus 1 0 2 = 4 ∧ nPlus 1 0 3 = 6 ∧
      nPlus 1 0 4 = 7 ∧ nPlus 1 0 5 = 8 ∧ nPlus 1 0 6 = 10 := by
  rcases specialF_zero_to_six with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [nPlus_def, specialF_div_natCast]; simp [h0, h1, h2, h3, h4, h5, h6])

private lemma nPlus_two_zero_small :
    nPlus 2 0 0 = 2 ∧ nPlus 2 0 1 = 3 ∧ nPlus 2 0 2 = 6 ∧ nPlus 2 0 3 = 7 := by
  rcases specialF_zero_to_six with ⟨h0, h1, _, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [nPlus_def, specialF_div_natCast]; simp [h0, h1])

private lemma nPlus_one_one_small :
    nPlus 1 1 0 = 2 ∧ nPlus 1 1 1 = 4 ∧ nPlus 1 1 2 = 5 ∧ nPlus 1 1 3 = 7 ∧
      nPlus 1 1 4 = 8 ∧ nPlus 1 1 5 = 9 ∧ nPlus 1 1 6 = 11 := by
  rcases specialF_zero_to_six with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [nPlus_def, specialF_div_natCast]; simp [h0, h1, h2, h3, h4, h5, h6])

private lemma nPlus_two_one_small :
    nPlus 2 1 0 = 4 ∧ nPlus 2 1 1 = 5 ∧ nPlus 2 1 2 = 8 ∧ nPlus 2 1 3 = 9 := by
  rcases specialF_zero_to_six with ⟨h0, h1, _, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [nPlus_def, specialF_div_natCast]; simp [h0, h1])

private lemma isUnitLowerTriangular_one_mat :
    (1 : Matrix ℕ ℕ ℝ).IsUnitLowerTriangular :=
  (Matrix.isUnitLowerTriangular_def _).mpr
    ⟨fun _ _ hij ↦ Matrix.one_apply_ne (OrderDual.toDual_lt_toDual.mp hij).ne,
     fun i ↦ Matrix.one_apply_eq i⟩

private lemma recurrenceMatrix_one_apply (r : ℕ) [NeZero r] (k : Fin 2) (i j : ℕ) :
    recurrenceMatrix r (1 : Matrix ℕ ℕ ℝ) k i j = if nPlus r k i = j then 1 else 0 := by
  have h1 := isUnitLowerTriangular_one_mat
  have h1inv : (1 : Matrix ℕ ℕ ℝ).semiInfUnitLowerInv = 1 :=
    (h1.eq_semiInfUnitLowerInv_of_supportMul_eq_one (Matrix.one_supportMul 1)).symm
  rw [recurrenceMatrix_apply_of_isLowerTriangular r h1.isLowerTriangular, h1inv]
  rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [Matrix.one_apply_ne hli.symm])
    (fun hi ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi)]
  simp [Matrix.one_apply]

/-- **Section 4 example ($q = 1, p = 2, k = 0$), upper $1$-positions of $T_1$**: for every unit
lower triangular $S$, the last nonzero entries in rows $0$ through $6$ of $T_1$ are $1$ at
$(0, 1), (1, 3), (2, 4), (3, 6), (4, 7), (5, 8), (6, 10)$, and all entries further right vanish. -/
theorem recurrenceMatrix_ex_q1_p2_k0_ones {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular) :
    recurrenceMatrix 1 S 0 0 1 = 1 ∧ recurrenceMatrix 1 S 0 1 3 = 1 ∧
      recurrenceMatrix 1 S 0 2 4 = 1 ∧ recurrenceMatrix 1 S 0 3 6 = 1 ∧
      recurrenceMatrix 1 S 0 4 7 = 1 ∧ recurrenceMatrix 1 S 0 5 8 = 1 ∧
      recurrenceMatrix 1 S 0 6 10 = 1 ∧
      (∀ m, 1 < m → recurrenceMatrix 1 S 0 0 m = 0) ∧
      (∀ m, 3 < m → recurrenceMatrix 1 S 0 1 m = 0) ∧
      (∀ m, 4 < m → recurrenceMatrix 1 S 0 2 m = 0) ∧
      (∀ m, 6 < m → recurrenceMatrix 1 S 0 3 m = 0) ∧
      (∀ m, 7 < m → recurrenceMatrix 1 S 0 4 m = 0) ∧
      (∀ m, 8 < m → recurrenceMatrix 1 S 0 5 m = 0) ∧
      (∀ m, 10 < m → recurrenceMatrix 1 S 0 6 m = 0) := by
  rcases nPlus_one_zero_small with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h0] using recurrenceMatrix_nPlus_eq_one 1 hS 0 0
  · simpa only [h1] using recurrenceMatrix_nPlus_eq_one 1 hS 0 1
  · simpa only [h2] using recurrenceMatrix_nPlus_eq_one 1 hS 0 2
  · simpa only [h3] using recurrenceMatrix_nPlus_eq_one 1 hS 0 3
  · simpa only [h4] using recurrenceMatrix_nPlus_eq_one 1 hS 0 4
  · simpa only [h5] using recurrenceMatrix_nPlus_eq_one 1 hS 0 5
  · simpa only [h6] using recurrenceMatrix_nPlus_eq_one 1 hS 0 6
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h0]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h1]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h2]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h3]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h4]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h5]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 0 (by rw [h6]; omega)

/-- **Section 4 example ($q = 1, p = 2, k = 0$), dual left-bottom $\boxed{\cdot}$ entries of
$T_1$**: for every Gauss–Borel factorizable $1 \times 2$ moment matrix, $T_{1; 2, 0} = H_2 / H_0$,
$T_{1; 3, 1} = H_3 / H_1$, $T_{1; 6, 2} = H_6 / H_2$, and $T_{1; 7, 3} = H_7 / H_3$ are all
strictly nonzero, and all entries below them in columns $0, 1, 2, 3$ vanish. -/
theorem recurrenceMatrix_ex_q1_p2_k0_dual_bottom {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar) :
    recurrenceMatrix 1 S 0 2 0 = h 2 / h 0 ∧ recurrenceMatrix 1 S 0 2 0 ≠ 0 ∧
      recurrenceMatrix 1 S 0 3 1 = h 3 / h 1 ∧ recurrenceMatrix 1 S 0 3 1 ≠ 0 ∧
      recurrenceMatrix 1 S 0 6 2 = h 6 / h 2 ∧ recurrenceMatrix 1 S 0 6 2 ≠ 0 ∧
      recurrenceMatrix 1 S 0 7 3 = h 7 / h 3 ∧ recurrenceMatrix 1 S 0 7 3 ≠ 0 ∧
      (∀ i, 2 < i → recurrenceMatrix 1 S 0 i 0 = 0) ∧
      (∀ i, 3 < i → recurrenceMatrix 1 S 0 i 1 = 0) ∧
      (∀ i, 6 < i → recurrenceMatrix 1 S 0 i 2 = 0) ∧
      (∀ i, 7 < i → recurrenceMatrix 1 S 0 i 3 = 0) := by
  rcases nPlus_two_zero_small with ⟨h0, h1, h2, h3⟩
  have c0 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 0 0
  have c1 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 0 1
  have c2 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 0 2
  have c3 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 0 3
  rw [h0] at c0; rw [h1] at c1; rw [h2] at c2; rw [h3] at c3
  exact ⟨c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2,
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [h0]; omega),
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [h1]; omega),
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [h2]; omega),
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 0 (by rw [h3]; omega)⟩

/-- **Section 4 example ($q = 1, p = 2, k = 0$), rows $4, 5$ vs. row $6$ of $T_1$**:
$4, 5 \in J_{2;1}$ while $6 \notin J_{2;1}$, all three rows satisfy $N_{2;1}^-(n) = 2$ and vanish
in columns $0, 1$, and row $6$ begins with the strictly nonzero entry
$T_{1; 6, 2} = H_6 / H_2 \neq 0$. -/
theorem recurrenceMatrix_ex_q1_p2_k0_rows_four_five_six {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar) :
    4 ∈ erasedRowSet 2 0 ∧ 5 ∈ erasedRowSet 2 0 ∧ 6 ∉ erasedRowSet 2 0 ∧
      NMinus 2 0 4 = 2 ∧ NMinus 2 0 5 = 2 ∧ NMinus 2 0 6 = 2 ∧
      recurrenceMatrix 1 S 0 4 0 = 0 ∧ recurrenceMatrix 1 S 0 4 1 = 0 ∧
      recurrenceMatrix 1 S 0 5 0 = 0 ∧ recurrenceMatrix 1 S 0 5 1 = 0 ∧
      recurrenceMatrix 1 S 0 6 0 = 0 ∧ recurrenceMatrix 1 S 0 6 1 = 0 ∧
      recurrenceMatrix 1 S 0 6 2 = h 6 / h 2 ∧ recurrenceMatrix 1 S 0 6 2 ≠ 0 := by
  rcases nPlus_two_zero_small with ⟨_, _, h22, _⟩
  have h4mem : 4 ∈ erasedRowSet 2 0 := by
    rw [erasedRowSet_zero]; exact ⟨1, 0, by omega, by simp [triNum_def]⟩
  have h5mem : 5 ∈ erasedRowSet 2 0 := by
    rw [erasedRowSet_zero]; exact ⟨1, 1, by omega, by simp [triNum_def]⟩
  have h6not : 6 ∉ erasedRowSet 2 0 := h22 ▸ nPlus_notMem_erasedRowSet 2 0 2
  have hN4 : NMinus 2 0 4 = 2 := NMinus_two_zero_four_eq_one_zero_four.1
  have hN5 : NMinus 2 0 5 = 2 := NMinus_two_zero_five_ne_one_zero_five.1
  have hN6 : NMinus 2 0 6 = 2 := by rw [← h22, NMinus_nPlus]
  have r6 := recurrenceMatrix_row_NMinus_of_notMem hΔ hGB 0 h6not
  rw [hN6] at r6
  exact ⟨h4mem, h5mem, h6not, hN4, hN5, hN6,
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (by rw [hN4]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (by rw [hN4]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (by rw [hN5]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (by rw [hN5]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (by rw [hN6]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 0 (by rw [hN6]; omega),
    r6.1, r6.2⟩

/-- **Section 4 example ($q = 1, p = 2, k = 1$), true upper $1$-positions of $T_2$**: for every
unit lower triangular $S$, the last nonzero entries in rows $0$ through $6$ of $T_2$ are $1$ at
$(0, 2), (1, 4), (2, 5), (3, 7), (4, 8), (5, 9), (6, 11)$, and all entries further right vanish. -/
theorem recurrenceMatrix_ex_q1_p2_k1_ones {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular) :
    recurrenceMatrix 1 S 1 0 2 = 1 ∧ recurrenceMatrix 1 S 1 1 4 = 1 ∧
      recurrenceMatrix 1 S 1 2 5 = 1 ∧ recurrenceMatrix 1 S 1 3 7 = 1 ∧
      recurrenceMatrix 1 S 1 4 8 = 1 ∧ recurrenceMatrix 1 S 1 5 9 = 1 ∧
      recurrenceMatrix 1 S 1 6 11 = 1 ∧
      (∀ m, 2 < m → recurrenceMatrix 1 S 1 0 m = 0) ∧
      (∀ m, 4 < m → recurrenceMatrix 1 S 1 1 m = 0) ∧
      (∀ m, 5 < m → recurrenceMatrix 1 S 1 2 m = 0) ∧
      (∀ m, 7 < m → recurrenceMatrix 1 S 1 3 m = 0) ∧
      (∀ m, 8 < m → recurrenceMatrix 1 S 1 4 m = 0) ∧
      (∀ m, 9 < m → recurrenceMatrix 1 S 1 5 m = 0) ∧
      (∀ m, 11 < m → recurrenceMatrix 1 S 1 6 m = 0) := by
  rcases nPlus_one_one_small with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h0] using recurrenceMatrix_nPlus_eq_one 1 hS 1 0
  · simpa only [h1] using recurrenceMatrix_nPlus_eq_one 1 hS 1 1
  · simpa only [h2] using recurrenceMatrix_nPlus_eq_one 1 hS 1 2
  · simpa only [h3] using recurrenceMatrix_nPlus_eq_one 1 hS 1 3
  · simpa only [h4] using recurrenceMatrix_nPlus_eq_one 1 hS 1 4
  · simpa only [h5] using recurrenceMatrix_nPlus_eq_one 1 hS 1 5
  · simpa only [h6] using recurrenceMatrix_nPlus_eq_one 1 hS 1 6
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h0]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h1]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h2]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h3]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h4]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h5]; omega)
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h6]; omega)

/-- **Section 4 example ($q = 1, p = 2, k = 1$), true left-bottom $\boxed{\cdot}$ entries of
$T_2$**: for every Gauss–Borel factorizable $1 \times 2$ moment matrix, $T_{2; 4, 0} = H_4 / H_0$,
$T_{2; 5, 1} = H_5 / H_1$, $T_{2; 8, 2} = H_8 / H_2$, and $T_{2; 9, 3} = H_9 / H_3$ are strictly
nonzero (refuting the $0$s printed at those coordinates in lines 946–951), all entries below them in
columns $0, 1, 2, 3$ vanish, and entries strictly to the left in rows $5, 8, 9$ vanish. -/
theorem recurrenceMatrix_ex_q1_p2_k1_dual_bottom {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar) :
    recurrenceMatrix 1 S 1 4 0 = h 4 / h 0 ∧ recurrenceMatrix 1 S 1 4 0 ≠ 0 ∧
      recurrenceMatrix 1 S 1 5 1 = h 5 / h 1 ∧ recurrenceMatrix 1 S 1 5 1 ≠ 0 ∧
      recurrenceMatrix 1 S 1 8 2 = h 8 / h 2 ∧ recurrenceMatrix 1 S 1 8 2 ≠ 0 ∧
      recurrenceMatrix 1 S 1 9 3 = h 9 / h 3 ∧ recurrenceMatrix 1 S 1 9 3 ≠ 0 ∧
      (∀ i, 4 < i → recurrenceMatrix 1 S 1 i 0 = 0) ∧
      (∀ i, 5 < i → recurrenceMatrix 1 S 1 i 1 = 0) ∧
      (∀ i, 8 < i → recurrenceMatrix 1 S 1 i 2 = 0) ∧
      (∀ i, 9 < i → recurrenceMatrix 1 S 1 i 3 = 0) ∧
      recurrenceMatrix 1 S 1 5 0 = 0 ∧
      recurrenceMatrix 1 S 1 8 0 = 0 ∧ recurrenceMatrix 1 S 1 8 1 = 0 ∧
      recurrenceMatrix 1 S 1 9 0 = 0 ∧ recurrenceMatrix 1 S 1 9 1 = 0 ∧
      recurrenceMatrix 1 S 1 9 2 = 0 := by
  rcases nPlus_two_one_small with ⟨h0, h1, h2, h3⟩
  have c0 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 1 0
  have c1 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 1 1
  have c2 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 1 2
  have c3 := recurrenceMatrix_col_nPlus_eq_div hΔ hGB 1 3
  rw [h0] at c0; rw [h1] at c1; rw [h2] at c2; rw [h3] at c3
  have hN5 : NMinus 2 1 5 = 1 := by rw [← h1, NMinus_nPlus]
  have hN8 : NMinus 2 1 8 = 2 := by rw [← h2, NMinus_nPlus]
  have hN9 : NMinus 2 1 9 = 3 := by rw [← h3, NMinus_nPlus]
  exact ⟨c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2,
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 1 (by rw [h0]; omega),
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 1 (by rw [h1]; omega),
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 1 (by rw [h2]; omega),
    fun i hi ↦ recurrenceMatrix_col_eq_zero_of_nPlus_lt hΔ hGB 1 (by rw [h3]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 1 (by rw [hN5]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 1 (by rw [hN8]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 1 (by rw [hN8]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 1 (by rw [hN9]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 1 (by rw [hN9]; omega),
    recurrenceMatrix_row_eq_zero_of_lt_NMinus hΔ hGB 1 (by rw [hN9]; omega)⟩

/-- **Erratum witness for row $0$ of $T_2$ (`arXiv:2507.17694v2`, line 942)**: for every unit
lower triangular $S$, $T_{2; 0, 1} = (S^{-1})_{2, 1}$ and $T_{2; 0, 2} = 1$; in particular at
$S = I$, $T_{2; 0, 1} = 0 \neq 1$, refuting $(0, 1) = 1$ and $(0, 2) = 0$ in line 942. -/
theorem recurrenceMatrix_ex_q1_p2_k1_erratum_row0 :
    (∀ {S : Matrix ℕ ℕ ℝ}, S.IsUnitLowerTriangular →
      recurrenceMatrix 1 S 1 0 1 = S.semiInfUnitLowerInv 2 1 ∧
        recurrenceMatrix 1 S 1 0 2 = 1 ∧
        (∀ m, 2 < m → recurrenceMatrix 1 S 1 0 m = 0)) ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 0 1 = 0 ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 0 1 ≠ 1 ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 0 2 = 1 := by
  rcases nPlus_one_one_small with ⟨h0, _, _, _, _, _, _⟩
  refine ⟨fun {S} hS ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [recurrenceMatrix_apply_of_isLowerTriangular 1 hS.isLowerTriangular,
      Finset.range_one, Finset.sum_singleton, hS.apply_diag 0, one_mul, h0]
  · simpa only [h0] using recurrenceMatrix_nPlus_eq_one 1 hS 1 0
  · exact fun m hm ↦ recurrenceMatrix_eq_zero_of_nPlus_lt 1 hS 1 (by rw [h0]; omega)
  · rw [recurrenceMatrix_one_apply, h0]; norm_num
  · rw [recurrenceMatrix_one_apply, h0]; norm_num
  · rw [recurrenceMatrix_one_apply, h0]; norm_num

/-- **Erratum witness for shifted $\boxed{\cdot}$ entries in $T_2$ (`arXiv:2507.17694v2`, lines
945–950)**: $3, 7 \in J_{2;2}$, for any Gauss–Borel factorizable $1 \times 2$ moment matrix the
entries $(3, 0), (4, 1), (7, 2), (8, 3)$ satisfy off-diagonal $\bar{S}$ formulas rather than
$H_n / H_m$, and for $S = I$ all four vanish identically. -/
theorem recurrenceMatrix_ex_q1_p2_k1_erratum_boxed_shift :
    3 ∈ erasedRowSet 2 1 ∧ 7 ∈ erasedRowSet 2 1 ∧
      (∀ {Δ : Set (ℝ × ℝ)}, IsCompact Δ →
        ∀ {μ : Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ))}
          {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ},
          (momentMatrix 1 2 Δ μ).IsSemiInfGaussBorel S h Sbar →
            recurrenceMatrix 1 S 1 3 0 = (h 3 / h 0) * Sbar.semiInfUnitLowerInv 4 3 ∧
            recurrenceMatrix 1 S 1 4 1 =
              (h 4 / h 1) * (Sbar 1 0 + Sbar.semiInfUnitLowerInv 5 4) ∧
            recurrenceMatrix 1 S 1 7 2 = (h 7 / h 2) * Sbar.semiInfUnitLowerInv 8 7 ∧
            recurrenceMatrix 1 S 1 8 3 =
              (h 8 / h 3) * (Sbar 3 2 + Sbar.semiInfUnitLowerInv 9 8)) ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 3 0 = 0 ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 4 1 = 0 ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 7 2 = 0 ∧
      recurrenceMatrix 1 (1 : Matrix ℕ ℕ ℝ) 1 8 3 = 0 := by
  have h3mem : 3 ∈ erasedRowSet 2 1 := by
    rw [erasedRowSet_one]; exact ⟨1, 1, by omega, by simp⟩
  have h7mem : 7 ∈ erasedRowSet 2 1 := by
    rw [erasedRowSet_one]; exact ⟨2, 1, by omega, by simp [triNum_def]⟩
  rcases nPlus_two_one_small with ⟨h20, h21, h22, h23⟩
  rcases nPlus_one_one_small with ⟨_, _, _, h13, h14, _, _⟩
  refine ⟨h3mem, h7mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ hΔ μ S Sbar h hGB
    have hSb := hGB.isUnitLowerTriangular_right
    have hSbInv := hSb.semiInfUnitLowerInv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
        recurrenceMatrix_apply_of_isLowerTriangular 2 hSb.isLowerTriangular,
        Finset.range_one, Finset.sum_singleton, hSb.apply_diag 0, one_mul, h20]
    · rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
        recurrenceMatrix_apply_of_isLowerTriangular 2 hSb.isLowerTriangular,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hSb.apply_diag 1, one_mul, h20, h21, hSbInv.apply_diag 4, mul_one]
    · rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
        recurrenceMatrix_apply_of_isLowerTriangular 2 hSb.isLowerTriangular,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        h20, h21, h22, hSbInv.apply_of_lt (by omega : 4 < 7),
        hSbInv.apply_of_lt (by omega : 5 < 7), mul_zero, mul_zero, add_zero, zero_add,
        hSb.apply_diag 2, one_mul]
    · rw [recurrenceMatrix_apply_eq_dual hΔ hGB,
        recurrenceMatrix_apply_of_isLowerTriangular 2 hSb.isLowerTriangular,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton, h20, h21, h22, h23,
        hSbInv.apply_of_lt (by omega : 4 < 8), hSbInv.apply_of_lt (by omega : 5 < 8),
        hSbInv.apply_diag 8, hSb.apply_diag 3, mul_zero, mul_zero, zero_add, zero_add, mul_one,
        one_mul]
  · rw [recurrenceMatrix_one_apply, h13]; norm_num
  · rw [recurrenceMatrix_one_apply, h14]; norm_num
  · rw [recurrenceMatrix_one_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by have := lt_nPlus_self 1 1 7; omega
  · rw [recurrenceMatrix_one_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by have := lt_nPlus_self 1 1 8; omega

end Papers.arxiv_2507_17694
