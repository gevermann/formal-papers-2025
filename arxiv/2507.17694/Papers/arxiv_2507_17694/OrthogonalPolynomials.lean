module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17694.BivariateDegrees
public import Papers.arxiv_2507_17694.MomentMatrices

/-!
# Mixed-Type Orthogonal Polynomial Families, Normalization Bridges, and Degree Structure

Formalization under standard Lean axioms of the two normalization conventions for the bivariate
multiple orthogonal polynomial families $(B(\boldsymbol{x}), A(\boldsymbol{x}))$ and
$(B^{\mathrm{II}}(\boldsymbol{x}), A^{\mathrm{I}}(\boldsymbol{x}))$ on the step-line, their exact
`Matrix.diagonal` scaling bridges, fixed-size matrix polynomial blocks $B_{(n, l)}(\boldsymbol{x})$
and $A_{(n, l)}(\boldsymbol{x})$, monomial coefficient formulas, entrywise ceiling bounds on
graded-lexicographic positions, and the diagonal/off-diagonal degree structure of every fixed-size
polynomial block.

## Main declarations

- **Orthogonal polynomial families and normalization bridges**: `polyB`, `polyA`, `polyBMonic`,
  `polyANorm`, `polyB_eq_diag_inv_supportMul_polyBMonic`, `polyANorm_eq_polyA_supportMul_diag_inv`,
  `polyBMonic_eq_diag_supportMul_polyB`, `polyA_eq_polyANorm_supportMul_diag`, `polyBBlock`,
  `polyABlock`, `polyBMonicBlock`, `polyANormBlock`.
- **Coefficient formulas and graded-lexicographic degree structure**: `coeff_polyBMonic`,
  `coeff_polyB`, `coeff_polyA`, `coeff_polyANorm`, `bivGrlexPos_polyB_le_ceil`,
  `bivGrlexPos_polyBMonic_le_ceil`, `bivGrlexPos_polyA_le_ceil`, `bivGrlexPos_polyANorm_le_ceil`,
  `polyBMonicBlock_diag`, `polyBBlock_diag`, `polyABlock_diag`, `polyANormBlock_diag`,
  `polyBBlock_below_diag_pos_le`, `polyBBlock_above_diag_pos_lt`,
  `polyABlock_above_diag_pos_le`, `polyABlock_below_diag_pos_lt`,
  `bivGrlexPos_polyB_eq_ceil_of_mul_add`, `bivGrlexPos_polyBMonic_eq_ceil_of_mul_add`,
  `bivGrlexPos_polyA_eq_ceil_of_mul_add`, `bivGrlexPos_polyANorm_eq_ceil_of_mul_add`.

## Source correspondence

- Section 3 (`arXiv:2507.17694v2`, lines 669–754): `\label{Def: OrthogonalPoly}` (Definition 3.4),
  Proposition 3.5, and `\label{Prop: DegreeStructure}` (Proposition 3.9).

## Formalization Notes

- **Normalization switch across sections (`\label{Def: OrthogonalPoly}`, lines 672–680 vs.
  Theorem 4.7 line 1049, Theorem 5.7, and Section 6 lines 1771–1789)**: Section 3 defines
  $B(\boldsymbol{x}) = H^{-1} S X_{[q]}(\boldsymbol{x})$ and monic
  $A(\boldsymbol{x}) = X_{[p]}^\top(\boldsymbol{x}) \bar{S}^\top$ (`polyB`, `polyA`), whereas the
  proof of Theorem 4.7, Theorem 5.7, and Section 6 place $H^{-1}$ on the right factor via monic
  $B^{\mathrm{II}}(\boldsymbol{x}) = S X_{[q]}(\boldsymbol{x})$ and
  $A^{\mathrm{I}}(\boldsymbol{x}) = X_{[p]}^\top(\boldsymbol{x}) \bar{S}^\top H^{-1}$
  (`polyBMonic`, `polyANorm`). Both normalizations and their exact `Matrix.diagonal` bridges are
  developed in parallel below.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Orthogonal Polynomial Families, Normalization Bridges, and Fixed Blocks -/

/-- Left-normalized bivariate polynomial family
$B(\boldsymbol{x}) = H^{-1} S X_{[q]}(\boldsymbol{x})$. -/
noncomputable def polyB (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) :
    Matrix ℕ (Fin q) (MvPolynomial (Fin 2) ℝ) :=
  (((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul S).map MvPolynomial.C).supportMul
    (monomialMatrix q)

/-- Definitional unfolding of `polyB`. -/
theorem polyB_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) :
    polyB q S h =
      (((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul S).map MvPolynomial.C).supportMul
        (monomialMatrix q) := by rfl

@[simp, grind =] theorem polyB_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (b : Fin q) :
    polyB q S h n b = ∑ᶠ k : ℕ, MvPolynomial.C ((h n)⁻¹ * S n k) * monomialMatrix q k b := by
  rw [polyB_def, Matrix.supportMul_apply]
  congr 1; ext k
  rw [Matrix.map_apply, Matrix.diagonal_supportMul_apply]

/-- Monic right bivariate polynomial family
$A(\boldsymbol{x}) = X_{[p]}^\top(\boldsymbol{x}) \bar{S}^\top$. -/
noncomputable def polyA (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) :
    Matrix (Fin p) ℕ (MvPolynomial (Fin 2) ℝ) :=
  (monomialMatrix p)ᵀ.supportMul (Sbarᵀ.map MvPolynomial.C)

/-- Definitional unfolding of `polyA`. -/
theorem polyA_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) :
    polyA p Sbar = (monomialMatrix p)ᵀ.supportMul (Sbarᵀ.map MvPolynomial.C) := by rfl

@[simp, grind =] theorem polyA_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (a : Fin p) (n : ℕ) :
    polyA p Sbar a n = ∑ᶠ k : ℕ, monomialMatrix p k a * MvPolynomial.C (Sbar n k) := by
  rw [polyA_def, Matrix.supportMul_apply]; rfl

/-- Monic type-II bivariate polynomial family
$B^{\mathrm{II}}(\boldsymbol{x}) = S X_{[q]}(\boldsymbol{x})$. -/
noncomputable def polyBMonic (q : ℕ) (S : Matrix ℕ ℕ ℝ) :
    Matrix ℕ (Fin q) (MvPolynomial (Fin 2) ℝ) :=
  (S.map MvPolynomial.C).supportMul (monomialMatrix q)

/-- Definitional unfolding of `polyBMonic`. -/
theorem polyBMonic_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) :
    polyBMonic q S = (S.map MvPolynomial.C).supportMul (monomialMatrix q) := by rfl

@[simp, grind =] theorem polyBMonic_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n : ℕ) (b : Fin q) :
    polyBMonic q S n b = ∑ᶠ k : ℕ, MvPolynomial.C (S n k) * monomialMatrix q k b := by
  rw [polyBMonic_def, Matrix.supportMul_apply]; rfl

/-- Right-normalized type-I bivariate polynomial family
$A^{\mathrm{I}}(\boldsymbol{x}) = X_{[p]}^\top(\boldsymbol{x}) \bar{S}^\top H^{-1}$. -/
noncomputable def polyANorm (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) :
    Matrix (Fin p) ℕ (MvPolynomial (Fin 2) ℝ) :=
  (monomialMatrix p)ᵀ.supportMul
    ((Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)).map MvPolynomial.C)

/-- Definitional unfolding of `polyANorm`. -/
theorem polyANorm_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) :
    polyANorm p Sbar h =
      (monomialMatrix p)ᵀ.supportMul
        ((Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)).map MvPolynomial.C) := by rfl

@[simp, grind =] theorem polyANorm_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (a : Fin p)
    (n : ℕ) :
    polyANorm p Sbar h a n =
      ∑ᶠ k : ℕ, monomialMatrix p k a * MvPolynomial.C (Sbar n k * (h n)⁻¹) := by
  rw [polyANorm_def, Matrix.supportMul_apply]
  congr 1; ext k
  rw [Matrix.map_apply, Matrix.supportMul_diagonal_apply, Matrix.transpose_apply]
  rfl

/-- Entrywise scaling bridge `polyB q S h n b = C (h n)⁻¹ * polyBMonic q S n b`. -/
theorem polyB_apply_eq_inv_mul_polyBMonic_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (n : ℕ) (b : Fin q) :
    polyB q S h n b = MvPolynomial.C (h n)⁻¹ * polyBMonic q S n b := by
  rw [polyB_apply, polyBMonic_apply, mul_finsum]
  congr 1; ext k; rw [map_mul, mul_assoc]

/-- Entrywise scaling bridge `polyANorm p Sbar h a n = polyA p Sbar a n * C (h n)⁻¹`. -/
theorem polyANorm_apply_eq_polyA_apply_mul_inv (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (a : Fin p) (n : ℕ) :
    polyANorm p Sbar h a n = polyA p Sbar a n * MvPolynomial.C (h n)⁻¹ := by
  rw [polyANorm_apply, polyA_apply, finsum_mul]
  congr 1; ext k; rw [map_mul, mul_assoc]

/-- Matrix scaling bridge `polyB = H⁻¹ * polyBMonic`. -/
theorem polyB_eq_diag_inv_supportMul_polyBMonic (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) :
    polyB q S h =
      ((Matrix.diagonal fun n ↦ (h n)⁻¹).map MvPolynomial.C).supportMul (polyBMonic q S) := by
  refine Matrix.ext fun n b ↦ ?_
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_supportMul_apply,
    polyB_apply_eq_inv_mul_polyBMonic_apply]

/-- Matrix scaling bridge `polyANorm = polyA * H⁻¹`. -/
theorem polyANorm_eq_polyA_supportMul_diag_inv (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) :
    polyANorm p Sbar h =
      (polyA p Sbar).supportMul ((Matrix.diagonal fun n ↦ (h n)⁻¹).map MvPolynomial.C) := by
  refine Matrix.ext fun a n ↦ ?_
  rw [Matrix.diagonal_map (map_zero _), Matrix.supportMul_diagonal_apply,
    polyANorm_apply_eq_polyA_apply_mul_inv]

/-- Inverse matrix scaling bridge `polyBMonic = H * polyB` when all pivots `h k` are nonzero. -/
theorem polyBMonic_eq_diag_supportMul_polyB (q : ℕ) (S : Matrix ℕ ℕ ℝ) {h : ℕ → ℝ}
    (hh : ∀ k, h k ≠ 0) :
    polyBMonic q S = ((Matrix.diagonal h).map MvPolynomial.C).supportMul (polyB q S h) := by
  refine Matrix.ext fun n b ↦ ?_
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_supportMul_apply,
    polyB_apply_eq_inv_mul_polyBMonic_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hh n),
    map_one, one_mul]

/-- Inverse matrix scaling bridge `polyA = polyANorm * H` when all pivots `h k` are nonzero. -/
theorem polyA_eq_polyANorm_supportMul_diag (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) {h : ℕ → ℝ}
    (hh : ∀ k, h k ≠ 0) :
    polyA p Sbar = (polyANorm p Sbar h).supportMul ((Matrix.diagonal h).map MvPolynomial.C) := by
  refine Matrix.ext fun a n ↦ ?_
  rw [Matrix.diagonal_map (map_zero _), Matrix.supportMul_diagonal_apply,
    polyANorm_apply_eq_polyA_apply_mul_inv, mul_assoc, ← map_mul, inv_mul_cancel₀ (hh n),
    map_one, mul_one]

/-- Finite-sum entry formula for `polyBMonic` when `S` is lower triangular. -/
theorem polyBMonic_apply_of_isLowerTriangular (q : ℕ) {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsLowerTriangular) (n : ℕ) (b : Fin q) :
    polyBMonic q S n b =
      ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (S n k) * monomialMatrix q k b := by
  have hSC : (S.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).IsLowerTriangular :=
    hS.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  simpa only [polyBMonic_def, Matrix.map_apply] using
    hSC.supportMul_apply_nat (monomialMatrix q) n b

/-- Finite-sum entry formula for `polyB` when `S` is lower triangular. -/
theorem polyB_apply_of_isLowerTriangular (q : ℕ) {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (h : ℕ → ℝ) (n : ℕ) (b : Fin q) :
    polyB q S h n b =
      ∑ k ∈ Finset.range (n + 1), MvPolynomial.C ((h n)⁻¹ * S n k) * monomialMatrix q k b := by
  rw [polyB_apply_eq_inv_mul_polyBMonic_apply, polyBMonic_apply_of_isLowerTriangular q hS,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]

/-- Finite-sum entry formula for `polyA` when `Sbar` is lower triangular. -/
theorem polyA_apply_of_isLowerTriangular (p : ℕ) {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (a : Fin p) (n : ℕ) :
    polyA p Sbar a n =
      ∑ k ∈ Finset.range (n + 1), monomialMatrix p k a * MvPolynomial.C (Sbar n k) := by
  have hUC : (Sbarᵀ.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).IsUpperTriangular :=
    hSbar.transpose.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  simpa only [polyA_def, Matrix.map_apply, Matrix.transpose_apply] using
    hUC.supportMul_apply_nat (monomialMatrix p)ᵀ a n

/-- Finite-sum entry formula for `polyANorm` when `Sbar` is lower triangular. -/
theorem polyANorm_apply_of_isLowerTriangular (p : ℕ) {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (h : ℕ → ℝ) (a : Fin p) (n : ℕ) :
    polyANorm p Sbar h a n =
      ∑ k ∈ Finset.range (n + 1),
        monomialMatrix p k a * MvPolynomial.C (Sbar n k * (h n)⁻¹) := by
  rw [polyANorm_apply_eq_polyA_apply_mul_inv, polyA_apply_of_isLowerTriangular p hSbar,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]

private lemma isLowerTriangular_diagonal_nat (d : ℕ → ℝ) :
    (Matrix.diagonal d).IsLowerTriangular :=
  fun _ _ hij ↦ Matrix.diagonal_apply_ne _ (OrderDual.toDual_lt_toDual.mp hij).ne

private lemma isUpperTriangular_diagonal_nat (d : ℕ → ℝ) :
    (Matrix.diagonal d).IsUpperTriangular :=
  fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij.ne'

/-- Evaluating `polyBMonic q S` at `x` commutes with `Matrix.supportMul` when `S` is lower
triangular. -/
theorem map_evalBiv_polyBMonic (q : ℕ) {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (x : ℝ × ℝ) :
    (polyBMonic q S).map (evalBiv x) = S.supportMul (monomialMatrixEval q x) := by
  have hSC : (S.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).IsLowerTriangular :=
    hS.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  have hmap := Matrix.map_supportMul_of_hasFiniteRows (MvPolynomial.eval ![x.1, x.2])
    hSC.hasFiniteRows_nat (B := monomialMatrix q)
  have hS_eval : (S.map MvPolynomial.C).map (MvPolynomial.eval ![x.1, x.2]) = S := by
    ext i j; simp
  have hX_eval : (monomialMatrix q).map (MvPolynomial.eval ![x.1, x.2]) =
      monomialMatrixEval q x := by ext i j; simp [monomialMatrixEval_apply]
  have hL : (polyBMonic q S).map (evalBiv x) =
      ((S.map MvPolynomial.C).supportMul (monomialMatrix q)).map
        (MvPolynomial.eval ![x.1, x.2]) := by
    ext i j; rw [Matrix.map_apply, Matrix.map_apply, polyBMonic_def, evalBiv_def]
  rw [hL, hmap, hS_eval, hX_eval]

/-- Evaluating `polyB q S h` at `x` commutes with `Matrix.supportMul` when `S` is lower
triangular. -/
theorem map_evalBiv_polyB (q : ℕ) {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular) (h : ℕ → ℝ)
    (x : ℝ × ℝ) :
    (polyB q S h).map (evalBiv x) =
      ((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul S).supportMul (monomialMatrixEval q x) := by
  have hL : ((Matrix.diagonal fun n ↦ (h n)⁻¹).supportMul S).IsLowerTriangular :=
    (isLowerTriangular_diagonal_nat _).supportMul hS
  exact map_evalBiv_polyBMonic q hL x

/-- Evaluating `polyA p Sbar` at `x` commutes with `Matrix.supportMul` when `Sbar` is lower
triangular. -/
theorem map_evalBiv_polyA (p : ℕ) {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    (x : ℝ × ℝ) :
    (polyA p Sbar).map (evalBiv x) = (monomialMatrixEval p x)ᵀ.supportMul Sbarᵀ := by
  have hUC : (Sbarᵀ.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).IsUpperTriangular :=
    hSbar.transpose.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  have hmap := Matrix.map_supportMul_of_hasFiniteCols (MvPolynomial.eval ![x.1, x.2])
    hUC.hasFiniteCols_nat (A := (monomialMatrix p)ᵀ)
  have hU_eval : (Sbarᵀ.map MvPolynomial.C).map (MvPolynomial.eval ![x.1, x.2]) = Sbarᵀ := by
    ext i j; simp
  have hX_eval : (monomialMatrix p)ᵀ.map (MvPolynomial.eval ![x.1, x.2]) =
      (monomialMatrixEval p x)ᵀ := by ext i j; simp [monomialMatrixEval_apply]
  have hL : (polyA p Sbar).map (evalBiv x) =
      ((monomialMatrix p)ᵀ.supportMul (Sbarᵀ.map MvPolynomial.C)).map
        (MvPolynomial.eval ![x.1, x.2]) := by
    ext i j; rw [Matrix.map_apply, Matrix.map_apply, polyA_def, evalBiv_def]
  rw [hL, hmap, hU_eval, hX_eval]

/-- Evaluating `polyANorm p Sbar h` at `x` commutes with `Matrix.supportMul` when `Sbar` is lower
triangular. -/
theorem map_evalBiv_polyANorm (p : ℕ) {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    (h : ℕ → ℝ) (x : ℝ × ℝ) :
    (polyANorm p Sbar h).map (evalBiv x) =
      (monomialMatrixEval p x)ᵀ.supportMul
        (Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)) := by
  have hU : (Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)).IsUpperTriangular :=
    Matrix.IsUpperTriangular.supportMul hSbar.transpose (isUpperTriangular_diagonal_nat _)
  have hUC : ((Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).IsUpperTriangular :=
    hU.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  have hmap := Matrix.map_supportMul_of_hasFiniteCols (MvPolynomial.eval ![x.1, x.2])
    hUC.hasFiniteCols_nat (A := (monomialMatrix p)ᵀ)
  have hU_eval : ((Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)).map MvPolynomial.C).map
      (MvPolynomial.eval ![x.1, x.2]) =
      Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹) := by ext i j; simp
  have hX_eval : (monomialMatrix p)ᵀ.map (MvPolynomial.eval ![x.1, x.2]) =
      (monomialMatrixEval p x)ᵀ := by ext i j; simp [monomialMatrixEval_apply]
  have hL : (polyANorm p Sbar h).map (evalBiv x) =
      ((monomialMatrix p)ᵀ.supportMul
        ((Sbarᵀ.supportMul (Matrix.diagonal fun n ↦ (h n)⁻¹)).map MvPolynomial.C)).map
        (MvPolynomial.eval ![x.1, x.2]) := by
    ext i j; rw [Matrix.map_apply, Matrix.map_apply, polyANorm_def, evalBiv_def]
  rw [hL, hmap, hU_eval, hX_eval]

/-- Fixed $q \times q$ block $B_{(n, l)}(\boldsymbol{x})$ at graded-lexicographic pair $(n, l)$
with $N = \mathrm{triNum}(n) + l$. -/
noncomputable def polyBBlock (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n l : ℕ) :
    Matrix (Fin q) (Fin q) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun u v ↦ polyB q S h ((triNum n + l) * q + u) v

/-- Definitional unfolding of `polyBBlock`. -/
theorem polyBBlock_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n l : ℕ) :
    polyBBlock q S h n l =
      Matrix.of fun (u v : Fin q) ↦ polyB q S h ((triNum n + l) * q + u) v := by rfl

@[simp, grind =] theorem polyBBlock_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n l : ℕ)
    (u v : Fin q) :
    polyBBlock q S h n l u v = polyB q S h ((triNum n + l) * q + u) v := by rfl

/-- Entry formula for $B_{(n, l)}(\boldsymbol{x})$ in terms of $N \sim (n, l)$. -/
theorem polyBBlock_apply_of_grlexRel (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) {N n l : ℕ}
    (hN : GrlexRel N n l) (u v : Fin q) :
    polyBBlock q S h n l u v = polyB q S h (N * q + u) v := by
  rw [polyBBlock_apply, ← hN.2]

/-- Fixed $p \times p$ block $A_{(n, l)}(\boldsymbol{x})$ at graded-lexicographic pair $(n, l)$
with $N = \mathrm{triNum}(n) + l$. -/
noncomputable def polyABlock (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n l : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun u v ↦ polyA p Sbar u ((triNum n + l) * p + v)

/-- Definitional unfolding of `polyABlock`. -/
theorem polyABlock_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n l : ℕ) :
    polyABlock p Sbar n l =
      Matrix.of fun (u v : Fin p) ↦ polyA p Sbar u ((triNum n + l) * p + v) := by rfl

@[simp, grind =] theorem polyABlock_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n l : ℕ) (u v : Fin p) :
    polyABlock p Sbar n l u v = polyA p Sbar u ((triNum n + l) * p + v) := by rfl

/-- Entry formula for $A_{(n, l)}(\boldsymbol{x})$ in terms of $N \sim (n, l)$. -/
theorem polyABlock_apply_of_grlexRel (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) {N n l : ℕ}
    (hN : GrlexRel N n l) (u v : Fin p) :
    polyABlock p Sbar n l u v = polyA p Sbar u (N * p + v) := by
  rw [polyABlock_apply, ← hN.2]

/-- Fixed $q \times q$ block $B_{(n, l)}^{\mathrm{II}}(\boldsymbol{x})$ of `polyBMonic`. -/
noncomputable def polyBMonicBlock (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n l : ℕ) :
    Matrix (Fin q) (Fin q) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun u v ↦ polyBMonic q S ((triNum n + l) * q + u) v

/-- Definitional unfolding of `polyBMonicBlock`. -/
theorem polyBMonicBlock_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n l : ℕ) :
    polyBMonicBlock q S n l =
      Matrix.of fun (u v : Fin q) ↦ polyBMonic q S ((triNum n + l) * q + u) v := by rfl

@[simp, grind =] theorem polyBMonicBlock_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n l : ℕ)
    (u v : Fin q) :
    polyBMonicBlock q S n l u v = polyBMonic q S ((triNum n + l) * q + u) v := by rfl

/-- Entry formula for `polyBMonicBlock` in terms of $N \sim (n, l)$. -/
theorem polyBMonicBlock_apply_of_grlexRel (q : ℕ) (S : Matrix ℕ ℕ ℝ) {N n l : ℕ}
    (hN : GrlexRel N n l) (u v : Fin q) :
    polyBMonicBlock q S n l u v = polyBMonic q S (N * q + u) v := by
  rw [polyBMonicBlock_apply, ← hN.2]

/-- Fixed $p \times p$ block $A_{(n, l)}^{\mathrm{I}}(\boldsymbol{x})$ of `polyANorm`. -/
noncomputable def polyANormBlock (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n l : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun u v ↦ polyANorm p Sbar h u ((triNum n + l) * p + v)

/-- Definitional unfolding of `polyANormBlock`. -/
theorem polyANormBlock_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n l : ℕ) :
    polyANormBlock p Sbar h n l =
      Matrix.of fun (u v : Fin p) ↦ polyANorm p Sbar h u ((triNum n + l) * p + v) := by rfl

@[simp, grind =] theorem polyANormBlock_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ)
    (n l : ℕ) (u v : Fin p) :
    polyANormBlock p Sbar h n l u v = polyANorm p Sbar h u ((triNum n + l) * p + v) := by rfl

/-- Entry formula for `polyANormBlock` in terms of $N \sim (n, l)$. -/
theorem polyANormBlock_apply_of_grlexRel (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) {N n l : ℕ}
    (hN : GrlexRel N n l) (u v : Fin p) :
    polyANormBlock p Sbar h n l u v = polyANorm p Sbar h u (N * p + v) := by
  rw [polyANormBlock_apply, ← hN.2]

/-! ### 2. Coefficient Formulas and Graded-Lexicographic Degree Structure -/

private lemma coeff_lower_supportMul_monomialMatrix {r : ℕ} {L : Matrix ℕ ℕ ℝ}
    (hL : L.IsLowerTriangular) (n : ℕ) (b : Fin r) (m : Fin 2 →₀ ℕ) :
    (((L.map MvPolynomial.C).supportMul (monomialMatrix r)) n b).coeff m =
      if monomialGrlexPos m * r + (b : ℕ) ≤ n then
        L n (monomialGrlexPos m * r + (b : ℕ))
      else 0 := by
  have hr : 0 < r := Nat.zero_lt_of_lt b.isLt
  have hLC : (L.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)).IsLowerTriangular :=
    hL.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  rw [hLC.supportMul_apply_nat, MvPolynomial.coeff_sum]
  have hterm : ∀ k : ℕ,
      ((L.map MvPolynomial.C) n k * monomialMatrix r k b).coeff m =
        if k = monomialGrlexPos m * r + (b : ℕ) then L n k else 0 := by
    intro k
    rw [Matrix.map_apply, monomialMatrix_apply]
    split_ifs with hmod hk hk
    · rw [C_mul_X_pow_mul_X_pow, ← grlexMonomialExp_def, MvPolynomial.coeff_monomial]
      have hdiv : k / r = monomialGrlexPos m := by
        rw [hk, Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      rw [hdiv, grlexMonomialExp_monomialGrlexPos]; simp
    · rw [C_mul_X_pow_mul_X_pow, ← grlexMonomialExp_def, MvPolynomial.coeff_monomial]
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
      have hdiv : k / r = monomialGrlexPos m := by
        rw [← heq, monomialGrlexPos_grlexMonomialExp]
      apply hk
      have hdm := Nat.div_add_mod k r
      rw [hdiv, hmod, Nat.mul_comm] at hdm
      exact hdm.symm
    · exfalso; apply hmod
      rw [hk, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    · simp
  simp_rw [hterm]
  split_ifs with hle
  · rw [Finset.sum_eq_single (monomialGrlexPos m * r + (b : ℕ))
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp
  · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [Finset.mem_range] at hk; omega

/-- Exact monomial coefficient formula for `polyBMonic q S n b` when `S` is lower triangular. -/
theorem coeff_polyBMonic {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (n : ℕ) (b : Fin q) (m : Fin 2 →₀ ℕ) :
    (polyBMonic q S n b).coeff m =
      if monomialGrlexPos m * q + (b : ℕ) ≤ n then
        S n (monomialGrlexPos m * q + (b : ℕ))
      else 0 :=
  coeff_lower_supportMul_monomialMatrix hS n b m

/-- Exact monomial coefficient formula for `polyB q S h n b` when `S` is lower triangular. -/
theorem coeff_polyB {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (h : ℕ → ℝ) (n : ℕ) (b : Fin q) (m : Fin 2 →₀ ℕ) :
    (polyB q S h n b).coeff m =
      if monomialGrlexPos m * q + (b : ℕ) ≤ n then
        (h n)⁻¹ * S n (monomialGrlexPos m * q + (b : ℕ))
      else 0 := by
  rw [polyB_apply_eq_inv_mul_polyBMonic_apply, MvPolynomial.coeff_C_mul, coeff_polyBMonic hS]
  split_ifs <;> simp

/-- Exact monomial coefficient formula for `polyA p Sbar a n` when `Sbar` is lower triangular. -/
theorem coeff_polyA {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    (a : Fin p) (n : ℕ) (m : Fin 2 →₀ ℕ) :
    (polyA p Sbar a n).coeff m =
      if monomialGrlexPos m * p + (a : ℕ) ≤ n then
        Sbar n (monomialGrlexPos m * p + (a : ℕ))
      else 0 := by
  have heq : polyA p Sbar a n = polyBMonic p Sbar n a := by
    rw [polyA_apply_of_isLowerTriangular p hSbar, polyBMonic_apply_of_isLowerTriangular p hSbar]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [heq, coeff_polyBMonic hSbar]

/-- Exact monomial coefficient formula for `polyANorm p Sbar h a n` when `Sbar` is lower
triangular. -/
theorem coeff_polyANorm {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    (h : ℕ → ℝ) (a : Fin p) (n : ℕ) (m : Fin 2 →₀ ℕ) :
    (polyANorm p Sbar h a n).coeff m =
      if monomialGrlexPos m * p + (a : ℕ) ≤ n then
        Sbar n (monomialGrlexPos m * p + (a : ℕ)) * (h n)⁻¹
      else 0 := by
  rw [polyANorm_apply_eq_polyA_apply_mul_inv, mul_comm (polyA p Sbar a n), MvPolynomial.coeff_C_mul,
    coeff_polyA hSbar]
  split_ifs <;> simp [mul_comm]

/-- Support-position ceiling bound for `polyBMonic q S n b`. -/
theorem monomialGrlexPos_le_ceil_of_mem_support_polyBMonic {q : ℕ} {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsLowerTriangular) (n : ℕ) (b : Fin q) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (polyBMonic q S n b).support) :
    (monomialGrlexPos m : ℤ) ≤ ⌈((n : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 := by
  have hne : (polyBMonic q S n b).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_polyBMonic hS] at hne
  have hle : monomialGrlexPos m * q + (b : ℕ) ≤ n := by
    by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  exact (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt b.isLt) _ _ _).mp hle

/-- Support-position ceiling bound for `polyB q S h n b`. -/
theorem monomialGrlexPos_le_ceil_of_mem_support_polyB {q : ℕ} {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsLowerTriangular) (h : ℕ → ℝ) (n : ℕ) (b : Fin q) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (polyB q S h n b).support) :
    (monomialGrlexPos m : ℤ) ≤ ⌈((n : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 := by
  have hne : (polyB q S h n b).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_polyB hS] at hne
  have hle : monomialGrlexPos m * q + (b : ℕ) ≤ n := by
    by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  exact (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt b.isLt) _ _ _).mp hle

/-- Support-position ceiling bound for `polyA p Sbar a n`. -/
theorem monomialGrlexPos_le_ceil_of_mem_support_polyA {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (a : Fin p) (n : ℕ) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (polyA p Sbar a n).support) :
    (monomialGrlexPos m : ℤ) ≤ ⌈((n : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 := by
  have hne : (polyA p Sbar a n).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_polyA hSbar] at hne
  have hle : monomialGrlexPos m * p + (a : ℕ) ≤ n := by
    by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  exact (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt a.isLt) _ _ _).mp hle

/-- Support-position ceiling bound for `polyANorm p Sbar h a n`. -/
theorem monomialGrlexPos_le_ceil_of_mem_support_polyANorm {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (h : ℕ → ℝ) (a : Fin p) (n : ℕ) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (polyANorm p Sbar h a n).support) :
    (monomialGrlexPos m : ℤ) ≤ ⌈((n : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 := by
  have hne : (polyANorm p Sbar h a n).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_polyANorm hSbar] at hne
  have hle : monomialGrlexPos m * p + (a : ℕ) ≤ n := by
    by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  exact (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt a.isLt) _ _ _).mp hle

/-- Entrywise ceiling bound on `bivGrlexPos (polyB q S h n b)` whenever `(b : ℕ) ≤ n`. -/
theorem bivGrlexPos_polyB_le_ceil {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (h : ℕ → ℝ) {n : ℕ} {b : Fin q} (hbn : (b : ℕ) ≤ n) :
    (bivGrlexPos (polyB q S h n b) : ℤ) ≤ ⌈((n : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 := by
  have h0 : (0 : ℤ) ≤ ⌈((n : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 :=
    (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt b.isLt) 0 b n).mp (by omega)
  by_cases hzero : polyB q S h n b = 0
  · rw [hzero, bivGrlexPos_zero]; exact h0
  · obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _
      (MvPolynomial.support_nonempty.mpr hzero) monomialGrlexPos
    rw [bivGrlexPos_def, hsup]
    exact monomialGrlexPos_le_ceil_of_mem_support_polyB hS h n b hm

/-- Entrywise ceiling bound on `bivGrlexPos (polyBMonic q S n b)` whenever `(b : ℕ) ≤ n`. -/
theorem bivGrlexPos_polyBMonic_le_ceil {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    {n : ℕ} {b : Fin q} (hbn : (b : ℕ) ≤ n) :
    (bivGrlexPos (polyBMonic q S n b) : ℤ) ≤ ⌈((n : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 := by
  have h0 : (0 : ℤ) ≤ ⌈((n : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 :=
    (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt b.isLt) 0 b n).mp (by omega)
  by_cases hzero : polyBMonic q S n b = 0
  · rw [hzero, bivGrlexPos_zero]; exact h0
  · obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _
      (MvPolynomial.support_nonempty.mpr hzero) monomialGrlexPos
    rw [bivGrlexPos_def, hsup]
    exact monomialGrlexPos_le_ceil_of_mem_support_polyBMonic hS n b hm

/-- Entrywise ceiling bound on `bivGrlexPos (polyA p Sbar a n)` whenever `(a : ℕ) ≤ n`. -/
theorem bivGrlexPos_polyA_le_ceil {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    {a : Fin p} {n : ℕ} (han : (a : ℕ) ≤ n) :
    (bivGrlexPos (polyA p Sbar a n) : ℤ) ≤ ⌈((n : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 := by
  have h0 : (0 : ℤ) ≤ ⌈((n : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 :=
    (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt a.isLt) 0 a n).mp (by omega)
  by_cases hzero : polyA p Sbar a n = 0
  · rw [hzero, bivGrlexPos_zero]; exact h0
  · obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _
      (MvPolynomial.support_nonempty.mpr hzero) monomialGrlexPos
    rw [bivGrlexPos_def, hsup]
    exact monomialGrlexPos_le_ceil_of_mem_support_polyA hSbar a n hm

/-- Entrywise ceiling bound on `bivGrlexPos (polyANorm p Sbar h a n)` whenever `(a : ℕ) ≤ n`. -/
theorem bivGrlexPos_polyANorm_le_ceil {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (h : ℕ → ℝ) {a : Fin p} {n : ℕ} (han : (a : ℕ) ≤ n) :
    (bivGrlexPos (polyANorm p Sbar h a n) : ℤ) ≤ ⌈((n : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 := by
  have h0 : (0 : ℤ) ≤ ⌈((n : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 :=
    (mul_add_le_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt a.isLt) 0 a n).mp (by omega)
  by_cases hzero : polyANorm p Sbar h a n = 0
  · rw [hzero, bivGrlexPos_zero]; exact h0
  · obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _
      (MvPolynomial.support_nonempty.mpr hzero) monomialGrlexPos
    rw [bivGrlexPos_def, hsup]
    exact monomialGrlexPos_le_ceil_of_mem_support_polyANorm hSbar h a n hm

/-- **Diagonal structure of `polyBMonicBlock`**: for unit-lower-triangular `S` and $N \sim (n, l)$,
every diagonal entry $(u, u)$ of $B_{(n, l)}^{\mathrm{II}}(\boldsymbol{x})$ is nonzero and monic at
$x_1^{n - l} x_2^l$, with grlex-position $N$ and grlex-degree $(n, l)$. -/
theorem polyBMonicBlock_diag {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular)
    {N n l : ℕ} (hN : GrlexRel N n l) (u : Fin q) :
    polyBMonicBlock q S n l u u ≠ 0 ∧
      (polyBMonicBlock q S n l u u).coeff (bivMonomialExp (n - l) l) = 1 ∧
      bivGrlexPos (polyBMonicBlock q S n l u u) = N ∧
      bivGrlexDeg (polyBMonicBlock q S n l u u) = ⟨(n, l), hN.1⟩ := by
  have hcoeff : (polyBMonicBlock q S n l u u).coeff (grlexMonomialExp N) = 1 := by
    rw [polyBMonicBlock_apply_of_grlexRel q S hN, coeff_polyBMonic hS.isLowerTriangular,
      monomialGrlexPos_grlexMonomialExp]
    simp [hS.apply_diag]
  have hcoeff' : (polyBMonicBlock q S n l u u).coeff (bivMonomialExp (n - l) l) = 1 := by
    rwa [grlexMonomialExp_of_grlexRel hN] at hcoeff
  have hne : polyBMonicBlock q S n l u u ≠ 0 := fun h0 ↦ by
    rw [h0] at hcoeff'; simp at hcoeff'
  have hpos : bivGrlexPos (polyBMonicBlock q S n l u u) = N := by
    rw [bivGrlexPos_def]
    refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) ?_
    · rw [polyBMonicBlock_apply_of_grlexRel q S hN] at hm
      have hle := monomialGrlexPos_le_ceil_of_mem_support_polyBMonic hS.isLowerTriangular
        (N * q + u) u hm
      rw [ceil_sub_one_eq_of_mul_add (Nat.zero_lt_of_lt u.isLt) N u] at hle
      exact_mod_cast hle
    · have hmem : grlexMonomialExp N ∈ (polyBMonicBlock q S n l u u).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
      rw [← monomialGrlexPos_grlexMonomialExp N]
      exact Finset.le_sup hmem
  have hdeg : bivGrlexDeg (polyBMonicBlock q S n l u u) = ⟨(n, l), hN.1⟩ := by
    apply Subtype.ext
    rw [bivGrlexDeg_def, hpos]
    exact (grlexRel_iff_grlexEquiv_symm N n l).mp hN
  exact ⟨hne, hcoeff', hpos, hdeg⟩

/-- **Diagonal structure of `polyBBlock`**: for unit-lower-triangular `S`, nonzero pivots `h`, and
$N \sim (n, l)$, every diagonal entry $(u, u)$ of $B_{(n, l)}(\boldsymbol{x})$ is nonzero with
leading coefficient `(h (N * q + u))⁻¹ ≠ 0`, grlex-position $N$, and grlex-degree $(n, l)$. -/
theorem polyBBlock_diag {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsUnitLowerTriangular)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) {N n l : ℕ} (hN : GrlexRel N n l) (u : Fin q) :
    polyBBlock q S h n l u u ≠ 0 ∧
      (polyBBlock q S h n l u u).coeff (bivMonomialExp (n - l) l) = (h (N * q + u))⁻¹ ∧
      (h (N * q + u))⁻¹ ≠ 0 ∧
      bivGrlexPos (polyBBlock q S h n l u u) = N ∧
      bivGrlexDeg (polyBBlock q S h n l u u) = ⟨(n, l), hN.1⟩ := by
  have hinv_ne : (h (N * q + u))⁻¹ ≠ 0 := inv_ne_zero (hh (N * q + u))
  have hcoeff : (polyBBlock q S h n l u u).coeff (grlexMonomialExp N) = (h (N * q + u))⁻¹ := by
    rw [polyBBlock_apply_of_grlexRel q S h hN, coeff_polyB hS.isLowerTriangular,
      monomialGrlexPos_grlexMonomialExp]
    simp [hS.apply_diag]
  have hcoeff' : (polyBBlock q S h n l u u).coeff (bivMonomialExp (n - l) l) =
      (h (N * q + u))⁻¹ := by rwa [grlexMonomialExp_of_grlexRel hN] at hcoeff
  have hne : polyBBlock q S h n l u u ≠ 0 := fun h0 ↦ by
    rw [h0] at hcoeff'; exact hinv_ne (by simpa using hcoeff'.symm)
  have hpos : bivGrlexPos (polyBBlock q S h n l u u) = N := by
    rw [bivGrlexPos_def]
    refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) ?_
    · rw [polyBBlock_apply_of_grlexRel q S h hN] at hm
      have hle := monomialGrlexPos_le_ceil_of_mem_support_polyB hS.isLowerTriangular h
        (N * q + u) u hm
      rw [ceil_sub_one_eq_of_mul_add (Nat.zero_lt_of_lt u.isLt) N u] at hle
      exact_mod_cast hle
    · have hmem : grlexMonomialExp N ∈ (polyBBlock q S h n l u u).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact hinv_ne)
      rw [← monomialGrlexPos_grlexMonomialExp N]
      exact Finset.le_sup hmem
  have hdeg : bivGrlexDeg (polyBBlock q S h n l u u) = ⟨(n, l), hN.1⟩ := by
    apply Subtype.ext
    rw [bivGrlexDeg_def, hpos]
    exact (grlexRel_iff_grlexEquiv_symm N n l).mp hN
  exact ⟨hne, hcoeff', hinv_ne, hpos, hdeg⟩

/-- **Diagonal structure of `polyABlock`**: for unit-lower-triangular `Sbar` and $N \sim (n, l)$,
every diagonal entry $(u, u)$ of $A_{(n, l)}(\boldsymbol{x})$ is nonzero and monic at
$x_1^{n - l} x_2^l$, with grlex-position $N$ and grlex-degree $(n, l)$. -/
theorem polyABlock_diag {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsUnitLowerTriangular)
    {N n l : ℕ} (hN : GrlexRel N n l) (u : Fin p) :
    polyABlock p Sbar n l u u ≠ 0 ∧
      (polyABlock p Sbar n l u u).coeff (bivMonomialExp (n - l) l) = 1 ∧
      bivGrlexPos (polyABlock p Sbar n l u u) = N ∧
      bivGrlexDeg (polyABlock p Sbar n l u u) = ⟨(n, l), hN.1⟩ := by
  have heq : polyABlock p Sbar n l u u = polyBMonicBlock p Sbar n l u u := by
    rw [polyABlock_apply, polyBMonicBlock_apply,
      polyA_apply_of_isLowerTriangular p hSbar.isLowerTriangular,
      polyBMonic_apply_of_isLowerTriangular p hSbar.isLowerTriangular]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simpa only [heq] using polyBMonicBlock_diag hSbar hN u

/-- **Diagonal structure of `polyANormBlock`**: for unit-lower-triangular `Sbar`, nonzero pivots
`h`, and $N \sim (n, l)$, every diagonal entry $(u, u)$ of
$A_{(n, l)}^{\mathrm{I}}(\boldsymbol{x})$ is nonzero with leading coefficient
`(h (N * p + u))⁻¹ ≠ 0`, grlex-position $N$, and grlex-degree $(n, l)$. -/
theorem polyANormBlock_diag {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsUnitLowerTriangular)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) {N n l : ℕ} (hN : GrlexRel N n l) (u : Fin p) :
    polyANormBlock p Sbar h n l u u ≠ 0 ∧
      (polyANormBlock p Sbar h n l u u).coeff (bivMonomialExp (n - l) l) = (h (N * p + u))⁻¹ ∧
      (h (N * p + u))⁻¹ ≠ 0 ∧
      bivGrlexPos (polyANormBlock p Sbar h n l u u) = N ∧
      bivGrlexDeg (polyANormBlock p Sbar h n l u u) = ⟨(n, l), hN.1⟩ := by
  have heq : polyANormBlock p Sbar h n l u u = polyBBlock p Sbar h n l u u := by
    rw [polyANormBlock_apply, polyBBlock_apply,
      polyANorm_apply_of_isLowerTriangular p hSbar.isLowerTriangular,
      polyB_apply_of_isLowerTriangular p hSbar.isLowerTriangular]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_comm (Sbar _ _)]
  simpa only [heq] using polyBBlock_diag hSbar hh hN u

/-- **Below-diagonal bound for `polyBBlock`**: when $v \le u$, every monomial in
$B_{(n, l)}(\boldsymbol{x})_{u, v}$ has grlex-position $\le N$. -/
theorem polyBBlock_below_diag_pos_le {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (h : ℕ → ℝ) {N n l : ℕ} (hN : GrlexRel N n l) {u v : Fin q} (hvu : v ≤ u) :
    (∀ m ∈ (polyBBlock q S h n l u v).support, monomialGrlexPos m ≤ N) ∧
      bivGrlexPos (polyBBlock q S h n l u v) ≤ N := by
  have hall : ∀ m ∈ (polyBBlock q S h n l u v).support, monomialGrlexPos m ≤ N := by
    intro m hm
    have hne : (polyBBlock q S h n l u v).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [polyBBlock_apply_of_grlexRel q S h hN, coeff_polyB hS] at hne
    have hle : monomialGrlexPos m * q + (v : ℕ) ≤ N * q + (u : ℕ) := by
      by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    have hlt_q : (u : ℕ) < q := u.isLt
    have hvu' : (v : ℕ) ≤ (u : ℕ) := hvu
    by_contra hgt
    have hge : N + 1 ≤ monomialGrlexPos m := by omega
    have hmul : (N + 1) * q ≤ monomialGrlexPos m * q := Nat.mul_le_mul_right q hge
    rw [Nat.add_mul, one_mul] at hmul
    omega
  exact ⟨hall, by rw [bivGrlexPos_def]; exact Finset.sup_le hall⟩

/-- **Strictly above-diagonal bound for `polyBBlock`**: when $u < v$, every monomial in
$B_{(n, l)}(\boldsymbol{x})_{u, v}$ has grlex-position $< N$; in particular the entry vanishes for
$N = 0$ and has `bivGrlexPos ≤ N - 1` for $N \ge 1$. -/
theorem polyBBlock_above_diag_pos_lt {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (h : ℕ → ℝ) {N n l : ℕ} (hN : GrlexRel N n l) {u v : Fin q} (huv : u < v) :
    (∀ m ∈ (polyBBlock q S h n l u v).support, monomialGrlexPos m < N) ∧
      (N = 0 → polyBBlock q S h n l u v = 0) ∧
      (1 ≤ N → bivGrlexPos (polyBBlock q S h n l u v) ≤ N - 1) := by
  have hall : ∀ m ∈ (polyBBlock q S h n l u v).support, monomialGrlexPos m < N := by
    intro m hm
    have hne : (polyBBlock q S h n l u v).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [polyBBlock_apply_of_grlexRel q S h hN, coeff_polyB hS] at hne
    have hle : monomialGrlexPos m * q + (v : ℕ) ≤ N * q + (u : ℕ) := by
      by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    have huv' : (u : ℕ) < (v : ℕ) := huv
    by_contra hge
    have hmul : N * q ≤ monomialGrlexPos m * q := Nat.mul_le_mul_right q (by omega)
    omega
  refine ⟨hall, fun hN0 ↦ ?_, fun hN1 ↦ by
    rw [bivGrlexPos_def]; exact Finset.sup_le fun m hm ↦ by have := hall m hm; omega⟩
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro m hm; have := hall m hm; omega

/-- **Above-diagonal bound for `polyABlock`**: when $u \le v$, every monomial in
$A_{(n, l)}(\boldsymbol{x})_{u, v}$ has grlex-position $\le N$. -/
theorem polyABlock_above_diag_pos_le {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    {N n l : ℕ} (hN : GrlexRel N n l) {u v : Fin p} (huv : u ≤ v) :
    (∀ m ∈ (polyABlock p Sbar n l u v).support, monomialGrlexPos m ≤ N) ∧
      bivGrlexPos (polyABlock p Sbar n l u v) ≤ N := by
  have hall : ∀ m ∈ (polyABlock p Sbar n l u v).support, monomialGrlexPos m ≤ N := by
    intro m hm
    have hne : (polyABlock p Sbar n l u v).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [polyABlock_apply_of_grlexRel p Sbar hN, coeff_polyA hSbar] at hne
    have hle : monomialGrlexPos m * p + (u : ℕ) ≤ N * p + (v : ℕ) := by
      by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    have hlt_p : (v : ℕ) < p := v.isLt
    have huv' : (u : ℕ) ≤ (v : ℕ) := huv
    by_contra hgt
    have hmul : (N + 1) * p ≤ monomialGrlexPos m * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  exact ⟨hall, by rw [bivGrlexPos_def]; exact Finset.sup_le hall⟩

/-- **Strictly below-diagonal bound for `polyABlock`**: when $v < u$, every monomial in
$A_{(n, l)}(\boldsymbol{x})_{u, v}$ has grlex-position $< N$; in particular the entry vanishes for
$N = 0$ and has `bivGrlexPos ≤ N - 1` for $N \ge 1$. -/
theorem polyABlock_below_diag_pos_lt {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ} (hSbar : Sbar.IsLowerTriangular)
    {N n l : ℕ} (hN : GrlexRel N n l) {u v : Fin p} (hvu : v < u) :
    (∀ m ∈ (polyABlock p Sbar n l u v).support, monomialGrlexPos m < N) ∧
      (N = 0 → polyABlock p Sbar n l u v = 0) ∧
      (1 ≤ N → bivGrlexPos (polyABlock p Sbar n l u v) ≤ N - 1) := by
  have hall : ∀ m ∈ (polyABlock p Sbar n l u v).support, monomialGrlexPos m < N := by
    intro m hm
    have hne : (polyABlock p Sbar n l u v).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [polyABlock_apply_of_grlexRel p Sbar hN, coeff_polyA hSbar] at hne
    have hle : monomialGrlexPos m * p + (u : ℕ) ≤ N * p + (v : ℕ) := by
      by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    have hvu' : (v : ℕ) < (u : ℕ) := hvu
    by_contra hge
    have hmul : N * p ≤ monomialGrlexPos m * p := Nat.mul_le_mul_right p (by omega)
    omega
  refine ⟨hall, fun hN0 ↦ ?_, fun hN1 ↦ by
    rw [bivGrlexPos_def]; exact Finset.sup_le fun m hm ↦ by have := hall m hm; omega⟩
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro m hm; have := hall m hm; omega

/-- Equality in the entrywise ceiling bound for `polyB q S h (M * q + b) b`. -/
theorem bivGrlexPos_polyB_eq_ceil_of_mul_add {q : ℕ} {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) (M : ℕ) (b : Fin q) :
    polyB q S h (M * q + (b : ℕ)) b ≠ 0 ∧
      (bivGrlexPos (polyB q S h (M * q + (b : ℕ)) b) : ℤ) =
        ⌈(((M * q + (b : ℕ) : ℕ) : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 ∧
      bivGrlexPos (polyB q S h (M * q + (b : ℕ)) b) = M := by
  have hM : GrlexRel M (grlexEquiv.symm M).1.1 (grlexEquiv.symm M).1.2 :=
    (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl
  obtain ⟨hne, _, _, hpos, _⟩ := polyBBlock_diag hS hh hM b
  rw [polyBBlock_apply_of_grlexRel q S h hM] at hne hpos
  refine ⟨hne, ?_, hpos⟩
  rw [hpos, ceil_sub_one_eq_of_mul_add (Nat.zero_lt_of_lt b.isLt) M b]

/-- Equality in the entrywise ceiling bound for `polyBMonic q S (M * q + b) b`. -/
theorem bivGrlexPos_polyBMonic_eq_ceil_of_mul_add {q : ℕ} {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsUnitLowerTriangular) (M : ℕ) (b : Fin q) :
    polyBMonic q S (M * q + (b : ℕ)) b ≠ 0 ∧
      (bivGrlexPos (polyBMonic q S (M * q + (b : ℕ)) b) : ℤ) =
        ⌈(((M * q + (b : ℕ) : ℕ) : ℝ) + 1 - (b : ℕ)) / (q : ℝ)⌉ - 1 ∧
      bivGrlexPos (polyBMonic q S (M * q + (b : ℕ)) b) = M := by
  have hM : GrlexRel M (grlexEquiv.symm M).1.1 (grlexEquiv.symm M).1.2 :=
    (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl
  obtain ⟨hne, _, hpos, _⟩ := polyBMonicBlock_diag hS hM b
  rw [polyBMonicBlock_apply_of_grlexRel q S hM] at hne hpos
  refine ⟨hne, ?_, hpos⟩
  rw [hpos, ceil_sub_one_eq_of_mul_add (Nat.zero_lt_of_lt b.isLt) M b]

/-- Equality in the entrywise ceiling bound for `polyA p Sbar a (M * p + a)`. -/
theorem bivGrlexPos_polyA_eq_ceil_of_mul_add {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsUnitLowerTriangular) (M : ℕ) (a : Fin p) :
    polyA p Sbar a (M * p + (a : ℕ)) ≠ 0 ∧
      (bivGrlexPos (polyA p Sbar a (M * p + (a : ℕ))) : ℤ) =
        ⌈(((M * p + (a : ℕ) : ℕ) : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 ∧
      bivGrlexPos (polyA p Sbar a (M * p + (a : ℕ))) = M := by
  have hM : GrlexRel M (grlexEquiv.symm M).1.1 (grlexEquiv.symm M).1.2 :=
    (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl
  obtain ⟨hne, _, hpos, _⟩ := polyABlock_diag hSbar hM a
  rw [polyABlock_apply_of_grlexRel p Sbar hM] at hne hpos
  refine ⟨hne, ?_, hpos⟩
  rw [hpos, ceil_sub_one_eq_of_mul_add (Nat.zero_lt_of_lt a.isLt) M a]

/-- Equality in the entrywise ceiling bound for `polyANorm p Sbar h a (M * p + a)`. -/
theorem bivGrlexPos_polyANorm_eq_ceil_of_mul_add {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsUnitLowerTriangular) {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) (M : ℕ) (a : Fin p) :
    polyANorm p Sbar h a (M * p + (a : ℕ)) ≠ 0 ∧
      (bivGrlexPos (polyANorm p Sbar h a (M * p + (a : ℕ))) : ℤ) =
        ⌈(((M * p + (a : ℕ) : ℕ) : ℝ) + 1 - (a : ℕ)) / (p : ℝ)⌉ - 1 ∧
      bivGrlexPos (polyANorm p Sbar h a (M * p + (a : ℕ))) = M := by
  have hM : GrlexRel M (grlexEquiv.symm M).1.1 (grlexEquiv.symm M).1.2 :=
    (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl
  obtain ⟨hne, _, _, hpos, _⟩ := polyANormBlock_diag hSbar hh hM a
  rw [polyANormBlock_apply_of_grlexRel p Sbar h hM] at hne hpos
  refine ⟨hne, ?_, hpos⟩
  rw [hpos, ceil_sub_one_eq_of_mul_add (Nat.zero_lt_of_lt a.isLt) M a]

end Papers.arxiv_2507_17694
