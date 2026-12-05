module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2507_17694.OrthogonalPolynomials

/-!
# Growing Polynomial Blocks, Mixed Orthogonality, and Biorthogonality

Formalization under standard Lean axioms of the growing matrix polynomial blocks
$B_{[n]}(\boldsymbol{x})$, $A_{[n]}(\boldsymbol{x})$, $B_{[n]}^{\mathrm{II}}(\boldsymbol{x})$, and
$A_{[n]}^{\mathrm{I}}(\boldsymbol{x})$ together with their lower/upper-triangular growing-block
expansions, the mixed orthogonality relations against bivariate monomials under ceiling degree
bounds, and the matrix and component biorthogonality identities under both normalization
conventions.

## Main declarations

- **Growing blocks**: `polyBGrowing`, `polyAGrowing`, `polyBMonicGrowing`, `polyANormGrowing`,
  `polyBGrowing_subblock`, `polyAGrowing_subblock`, `polyBGrowing_eq_sum_growingBlock`,
  `polyBMonicGrowing_eq_sum_growingBlock`, `polyAGrowing_eq_sum_growingBlock`,
  `polyANormGrowing_eq_sum_growingBlock`.
- **Mixed orthogonality**: `polyMatrixIntegral_monomial_polyA`,
  `polyMatrixIntegral_monomial_polyANorm`, `polyMatrixIntegral_polyB_monomial`,
  `polyMatrixIntegral_polyBMonic_monomial`, `mixed_orthogonality_polyA`,
  `mixed_orthogonality_polyANorm`, `mixed_orthogonality_polyB`, `mixed_orthogonality_polyBMonic`.
- **Biorthogonality**: `polyMatrixIntegral_polyB_polyA`,
  `polyMatrixIntegral_polyBMonic_polyANorm`, `biorthogonality_polyB_polyA`,
  `biorthogonality_polyBMonic_polyANorm`.

## Source correspondence

- Section 3 (`arXiv:2507.17694v2`, lines 756–843): Definition 3.10, Proposition 3.11
  (orthogonality relations), and Proposition 3.12 (biorthogonality relations).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Growing-Block Decompositions of $B(\boldsymbol{x})$ and $A(\boldsymbol{x})$ -/

/-- Growing polynomial block $B_{[n]}(\boldsymbol{x}) \in \mathbb{R}^{(n+1)q \times q}[x_1, x_2]$
stacking $B_{(n, 0)}, \dots, B_{(n, n)}$. -/
noncomputable def polyBGrowing (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin ((n + 1) * q)) (Fin q) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a b ↦ polyB q S h (triNum n * q + a) b

/-- Definitional unfolding of `polyBGrowing`. -/
theorem polyBGrowing_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) :
    polyBGrowing q S h n =
      Matrix.of fun (a : Fin ((n + 1) * q)) (b : Fin q) ↦
        polyB q S h (triNum n * q + a) b := by rfl

@[simp, grind =] theorem polyBGrowing_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (a : Fin ((n + 1) * q)) (b : Fin q) :
    polyBGrowing q S h n a b = polyB q S h (triNum n * q + a) b := by rfl

/-- Growing polynomial block $A_{[n]}(\boldsymbol{x}) \in \mathbb{R}^{p \times (n+1)p}[x_1, x_2]$
concatenating $A_{(n, 0)}, \dots, A_{(n, n)}$. -/
noncomputable def polyAGrowing (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n : ℕ) :
    Matrix (Fin p) (Fin ((n + 1) * p)) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a b ↦ polyA p Sbar a (triNum n * p + b)

/-- Definitional unfolding of `polyAGrowing`. -/
theorem polyAGrowing_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n : ℕ) :
    polyAGrowing p Sbar n =
      Matrix.of fun (a : Fin p) (b : Fin ((n + 1) * p)) ↦
        polyA p Sbar a (triNum n * p + b) := by rfl

@[simp, grind =] theorem polyAGrowing_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n : ℕ) (a : Fin p)
    (b : Fin ((n + 1) * p)) :
    polyAGrowing p Sbar n a b = polyA p Sbar a (triNum n * p + b) := by rfl

/-- Growing polynomial block $B_{[n]}^{\mathrm{II}}(\boldsymbol{x})$ of `polyBMonic`. -/
noncomputable def polyBMonicGrowing (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n : ℕ) :
    Matrix (Fin ((n + 1) * q)) (Fin q) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a b ↦ polyBMonic q S (triNum n * q + a) b

/-- Definitional unfolding of `polyBMonicGrowing`. -/
theorem polyBMonicGrowing_def (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n : ℕ) :
    polyBMonicGrowing q S n =
      Matrix.of fun (a : Fin ((n + 1) * q)) (b : Fin q) ↦
        polyBMonic q S (triNum n * q + a) b := by rfl

@[simp, grind =] theorem polyBMonicGrowing_apply (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n : ℕ)
    (a : Fin ((n + 1) * q)) (b : Fin q) :
    polyBMonicGrowing q S n a b = polyBMonic q S (triNum n * q + a) b := by rfl

/-- Growing polynomial block $A_{[n]}^{\mathrm{I}}(\boldsymbol{x})$ of `polyANorm`. -/
noncomputable def polyANormGrowing (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin p) (Fin ((n + 1) * p)) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun a b ↦ polyANorm p Sbar h a (triNum n * p + b)

/-- Definitional unfolding of `polyANormGrowing`. -/
theorem polyANormGrowing_def (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) :
    polyANormGrowing p Sbar h n =
      Matrix.of fun (a : Fin p) (b : Fin ((n + 1) * p)) ↦
        polyANorm p Sbar h a (triNum n * p + b) := by rfl

@[simp, grind =] theorem polyANormGrowing_apply (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (a : Fin p) (b : Fin ((n + 1) * p)) :
    polyANormGrowing p Sbar h n a b = polyANorm p Sbar h a (triNum n * p + b) := by rfl

/-- Subblock characterization: the $l$-th $q \times q$ slice of `polyBGrowing q S h n` is
`polyBBlock q S h n l`. -/
theorem polyBGrowing_subblock (q : ℕ) (S : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ) (l : Fin (n + 1))
    (u v : Fin q) :
    polyBGrowing q S h n
      ⟨(l : ℕ) * q + u, lt_of_lt_of_le (by linarith [u.isLt])
        (Nat.mul_le_mul_right q (Nat.succ_le_of_lt l.isLt))⟩ v =
      polyBBlock q S h n l u v := by
  simp only [polyBGrowing_apply, polyBBlock_apply]
  congr 1; ring

/-- Subblock characterization: the $l$-th $p \times p$ slice of `polyAGrowing p Sbar n` is
`polyABlock p Sbar n l`. -/
theorem polyAGrowing_subblock (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (n : ℕ) (l : Fin (n + 1))
    (u v : Fin p) :
    polyAGrowing p Sbar n u
      ⟨(l : ℕ) * p + v, lt_of_lt_of_le (by linarith [v.isLt])
        (Nat.mul_le_mul_right p (Nat.succ_le_of_lt l.isLt))⟩ =
      polyABlock p Sbar n l u v := by
  simp only [polyAGrowing_apply, polyABlock_apply]
  congr 1; ring

/-- Subblock characterization: the $l$-th $q \times q$ slice of `polyBMonicGrowing q S n` is
`polyBMonicBlock q S n l`. -/
theorem polyBMonicGrowing_subblock (q : ℕ) (S : Matrix ℕ ℕ ℝ) (n : ℕ) (l : Fin (n + 1))
    (u v : Fin q) :
    polyBMonicGrowing q S n
      ⟨(l : ℕ) * q + u, lt_of_lt_of_le (by linarith [u.isLt])
        (Nat.mul_le_mul_right q (Nat.succ_le_of_lt l.isLt))⟩ v =
      polyBMonicBlock q S n l u v := by
  simp only [polyBMonicGrowing_apply, polyBMonicBlock_apply]
  congr 1; ring

/-- Subblock characterization: the $l$-th $p \times p$ slice of `polyANormGrowing p Sbar h n` is
`polyANormBlock p Sbar h n l`. -/
theorem polyANormGrowing_subblock (p : ℕ) (Sbar : Matrix ℕ ℕ ℝ) (h : ℕ → ℝ) (n : ℕ)
    (l : Fin (n + 1)) (u v : Fin p) :
    polyANormGrowing p Sbar h n u
      ⟨(l : ℕ) * p + v, lt_of_lt_of_le (by linarith [v.isLt])
        (Nat.mul_le_mul_right p (Nat.succ_le_of_lt l.isLt))⟩ =
      polyANormBlock p Sbar h n l u v := by
  simp only [polyANormGrowing_apply, polyANormBlock_apply]
  congr 1; ring

private lemma sum_range_triNum_mul {R : Type*} [AddCommMonoid R] (r : ℕ) (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (triNum (n + 1) * r), f k =
      ∑ j ∈ Finset.range (n + 1),
        ∑ c : Fin ((j + 1) * r), f (triNum j * r + c) := by
  induction n with
  | zero =>
      simp only [triNum_zero, triNum_one, zero_mul, zero_add, Finset.range_one,
        Finset.sum_singleton]
      rw [Fin.sum_univ_eq_sum_range (fun c ↦ f c)]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hsplit : triNum (n + 2) * r = triNum (n + 1) * r + (n + 2) * r := by
        rw [triNum_succ, Nat.add_mul]
      rw [hsplit, Finset.sum_range_add,
        Fin.sum_univ_eq_sum_range (fun c ↦ f (triNum (n + 1) * r + c))]

/-- Growing-block lower-triangular expansion of $B_{[n]}(\boldsymbol{x})$ in terms of
$\mathscr{L}_{[n, j]}$ (`\mathscr{L} = H^{-1} S`). -/
theorem polyBGrowing_eq_sum_growingBlock {q : ℕ} {S : Matrix ℕ ℕ ℝ} (hS : S.IsLowerTriangular)
    (h : ℕ → ℝ) (n : ℕ) :
    polyBGrowing q S h n =
      ∑ j ∈ Finset.range (n + 1),
        (growingBlock q q ((Matrix.diagonal fun k ↦ (h k)⁻¹).supportMul S) n j).map MvPolynomial.C *
          Matrix.of fun (a : Fin ((j + 1) * q)) (b : Fin q) ↦
            monomialMatrix q (triNum j * q + a) b := by
  let L : Matrix ℕ ℕ ℝ := (Matrix.diagonal fun k ↦ (h k)⁻¹).supportMul S
  refine Matrix.ext fun a b ↦ ?_
  rw [polyBGrowing_apply, polyB_apply_of_isLowerTriangular q hS, Matrix.sum_apply]
  have hrow_lt : triNum n * q + (a : ℕ) < triNum (n + 1) * q := by
    have hsucc : triNum (n + 1) * q = triNum n * q + (n + 1) * q := by
      rw [triNum_succ, Nat.add_mul]
    have ha := a.isLt
    omega
  have hpad : ∑ k ∈ Finset.range (triNum n * q + (a : ℕ) + 1),
        MvPolynomial.C ((h (triNum n * q + (a : ℕ)))⁻¹ * S (triNum n * q + (a : ℕ)) k) *
          monomialMatrix q k b =
      ∑ k ∈ Finset.range (triNum (n + 1) * q),
        MvPolynomial.C (L (triNum n * q + (a : ℕ)) k) * monomialMatrix q k b := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ by
        have hL : L (triNum n * q + (a : ℕ)) k =
            (h (triNum n * q + (a : ℕ)))⁻¹ * S (triNum n * q + (a : ℕ)) k :=
          Matrix.diagonal_supportMul_apply _ _ _ _
        rw [hL])
    rw [Finset.mem_range] at hnot
    have hgt : triNum n * q + (a : ℕ) < k := by omega
    have hS0 : S (triNum n * q + (a : ℕ)) k = 0 := hS hgt
    rw [hS0, mul_zero, map_zero, zero_mul]
  rw [hpad, sum_range_triNum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.mul_apply, Matrix.map_apply, growingBlock_apply, Matrix.of_apply, L]

/-- Growing-block lower-triangular expansion of $B_{[n]}^{\mathrm{II}}(\boldsymbol{x})$ in terms
of $S_{[n, j]}$. -/
theorem polyBMonicGrowing_eq_sum_growingBlock {q : ℕ} {S : Matrix ℕ ℕ ℝ}
    (hS : S.IsLowerTriangular) (n : ℕ) :
    polyBMonicGrowing q S n =
      ∑ j ∈ Finset.range (n + 1),
        (growingBlock q q S n j).map MvPolynomial.C *
          Matrix.of fun (a : Fin ((j + 1) * q)) (b : Fin q) ↦
            monomialMatrix q (triNum j * q + a) b := by
  have h := polyBGrowing_eq_sum_growingBlock (q := q) hS (fun _ ↦ 1) n
  have h1 : (Matrix.diagonal fun _ : ℕ ↦ (1 : ℝ)⁻¹).supportMul S = S := by
    simp only [inv_one, Matrix.diagonal_one, Matrix.one_supportMul]
  have h2 : polyBGrowing q S (fun _ ↦ 1) n = polyBMonicGrowing q S n := by
    refine Matrix.ext fun a b ↦ ?_
    simp
  rwa [h1, h2] at h

/-- Growing-block upper-triangular expansion of $A_{[n]}(\boldsymbol{x})$ in terms of
$\bar{S}_{[n, j]}^\top$. -/
theorem polyAGrowing_eq_sum_growingBlock {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (n : ℕ) :
    polyAGrowing p Sbar n =
      ∑ j ∈ Finset.range (n + 1),
        (Matrix.of fun (a : Fin p) (c : Fin ((j + 1) * p)) ↦
          monomialMatrix p (triNum j * p + c) a) *
          (growingBlock p p Sbarᵀ j n).map MvPolynomial.C := by
  refine Matrix.ext fun a b ↦ ?_
  rw [polyAGrowing_apply, polyA_apply_of_isLowerTriangular p hSbar, Matrix.sum_apply]
  have hcol_lt : triNum n * p + (b : ℕ) < triNum (n + 1) * p := by
    have hsucc : triNum (n + 1) * p = triNum n * p + (n + 1) * p := by
      rw [triNum_succ, Nat.add_mul]
    have hb := b.isLt
    omega
  have hpad : ∑ k ∈ Finset.range (triNum n * p + (b : ℕ) + 1),
        monomialMatrix p k a * MvPolynomial.C (Sbar (triNum n * p + (b : ℕ)) k) =
      ∑ k ∈ Finset.range (triNum (n + 1) * p),
        monomialMatrix p k a * MvPolynomial.C (Sbar (triNum n * p + (b : ℕ)) k) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    have hgt : triNum n * p + (b : ℕ) < k := by omega
    have hSb0 : Sbar (triNum n * p + (b : ℕ)) k = 0 := hSbar hgt
    rw [hSb0, map_zero, mul_zero]
  rw [hpad, sum_range_triNum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.mul_apply, Matrix.map_apply, growingBlock_apply, Matrix.of_apply,
      Matrix.transpose_apply]

/-- Growing-block upper-triangular expansion of $A_{[n]}^{\mathrm{I}}(\boldsymbol{x})$ in terms of
$(\bar{S}^\top H^{-1})_{[j, n]}$. -/
theorem polyANormGrowing_eq_sum_growingBlock {p : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    (hSbar : Sbar.IsLowerTriangular) (h : ℕ → ℝ) (n : ℕ) :
    polyANormGrowing p Sbar h n =
      ∑ j ∈ Finset.range (n + 1),
        (Matrix.of fun (a : Fin p) (c : Fin ((j + 1) * p)) ↦
          monomialMatrix p (triNum j * p + c) a) *
          (growingBlock p p (Sbarᵀ.supportMul (Matrix.diagonal fun k ↦ (h k)⁻¹)) j n).map
            MvPolynomial.C := by
  let U : Matrix ℕ ℕ ℝ := Sbarᵀ.supportMul (Matrix.diagonal fun k ↦ (h k)⁻¹)
  refine Matrix.ext fun a b ↦ ?_
  rw [polyANormGrowing_apply, polyANorm_apply_of_isLowerTriangular p hSbar, Matrix.sum_apply]
  have hcol_lt : triNum n * p + (b : ℕ) < triNum (n + 1) * p := by
    have hsucc : triNum (n + 1) * p = triNum n * p + (n + 1) * p := by
      rw [triNum_succ, Nat.add_mul]
    have hb := b.isLt
    omega
  have hpad : ∑ k ∈ Finset.range (triNum n * p + (b : ℕ) + 1),
        monomialMatrix p k a *
          MvPolynomial.C (Sbar (triNum n * p + (b : ℕ)) k * (h (triNum n * p + (b : ℕ)))⁻¹) =
      ∑ k ∈ Finset.range (triNum (n + 1) * p),
        monomialMatrix p k a * MvPolynomial.C (U k (triNum n * p + (b : ℕ))) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_).trans
      (Finset.sum_congr rfl fun k _ ↦ by
        have hU : U k (triNum n * p + (b : ℕ)) =
            Sbar (triNum n * p + (b : ℕ)) k * (h (triNum n * p + (b : ℕ)))⁻¹ := by
          dsimp only [U]; rw [Matrix.supportMul_diagonal_apply, Matrix.transpose_apply]
        rw [hU])
    rw [Finset.mem_range] at hnot
    have hgt : triNum n * p + (b : ℕ) < k := by omega
    have hSb0 : Sbar (triNum n * p + (b : ℕ)) k = 0 := hSbar hgt
    rw [hSb0, zero_mul, map_zero, mul_zero]
  rw [hpad, sum_range_triNum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.mul_apply, Matrix.map_apply, growingBlock_apply, Matrix.of_apply, U]

/-! ### 2. Mixed Orthogonality and Biorthogonality Relations -/

/-- Intermediate matrix orthogonality identity
$\int_\Delta X_{[q]}(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \, A(\boldsymbol{x}) =
S^{-1} H$. -/
theorem polyMatrixIntegral_monomial_polyA {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ (monomialMatrix q) (polyA p Sbar) =
      S.semiInfUnitLowerInv.supportMul (Matrix.diagonal h) := by
  rw [polyA_def, polyMatrixIntegral_supportMul hΔ μ _ _
      hGB.isUnitLowerTriangular_right.transpose.isUpperTriangular.hasFiniteCols_nat,
    ← momentMatrix_def, hGB.supportMul_right_transpose_eq]

/-- Intermediate matrix orthogonality identity for `polyANorm`:
$\int_\Delta X_{[q]}(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
A^{\mathrm{I}}(\boldsymbol{x}) = S^{-1}$. -/
theorem polyMatrixIntegral_monomial_polyANorm {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ (monomialMatrix q) (polyANorm p Sbar h) = S.semiInfUnitLowerInv := by
  rw [polyANorm_eq_polyA_supportMul_diag_inv,
    polyMatrixIntegral_supportMul hΔ μ _ _ (Matrix.hasFiniteCols_diagonal _),
    polyMatrixIntegral_monomial_polyA hΔ hGB,
    Matrix.supportMul_assoc_of_hasFiniteCols_right (Matrix.hasFiniteCols_diagonal _)
      (Matrix.hasFiniteCols_diagonal _),
    Matrix.diagonal_supportMul_diagonal]
  have h1 : (fun k ↦ h k * (h k)⁻¹) = fun _ ↦ 1 :=
    funext fun k ↦ mul_inv_cancel₀ (hGB.diag_ne_zero k)
  rw [h1, Matrix.diagonal_one, Matrix.supportMul_one]

/-- Intermediate matrix orthogonality identity
$\int_\Delta B(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \, X_{[p]}^\top(\boldsymbol{x}) =
\bar{S}^{-\top}$. -/
theorem polyMatrixIntegral_polyB_monomial {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ (polyB q S h) (monomialMatrix p)ᵀ = (Sbar.semiInfUnitLowerInv)ᵀ := by
  rw [polyB_eq_diag_inv_supportMul_polyBMonic,
    supportMul_polyMatrixIntegral hΔ μ (Matrix.hasFiniteRows_diagonal _),
    polyBMonic_def, supportMul_polyMatrixIntegral hΔ μ
      hGB.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat,
    ← momentMatrix_def, hGB.left_supportMul_eq,
    ← Matrix.supportMul_assoc_of_hasFiniteRows_left (Matrix.hasFiniteRows_diagonal _)
      (Matrix.hasFiniteRows_diagonal _),
    Matrix.diagonal_supportMul_diagonal]
  have h1 : (fun k ↦ (h k)⁻¹ * h k) = fun _ ↦ 1 :=
    funext fun k ↦ inv_mul_cancel₀ (hGB.diag_ne_zero k)
  rw [h1, Matrix.diagonal_one, Matrix.one_supportMul]

/-- Intermediate matrix orthogonality identity for `polyBMonic`:
$\int_\Delta B^{\mathrm{II}}(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
X_{[p]}^\top(\boldsymbol{x}) = H \bar{S}^{-\top}$. -/
theorem polyMatrixIntegral_polyBMonic_monomial {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ (polyBMonic q S) (monomialMatrix p)ᵀ =
      (Matrix.diagonal h).supportMul (Sbar.semiInfUnitLowerInv)ᵀ := by
  rw [polyBMonic_def, supportMul_polyMatrixIntegral hΔ μ
      hGB.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat,
    ← momentMatrix_def, hGB.left_supportMul_eq]

/-- **Mixed orthogonality relation for $A_n^{(a)}$ (natural-number index form)**: for
$K \sim (k, l)$ and $K q + b < n$,
$\sum_{a=1}^p \int_\Delta x_1^{k - l} x_2^l \, \mathrm{d}\mu_{b, a}(\boldsymbol{x}) \,
A_n^{(a)}(\boldsymbol{x}) = 0$. -/
theorem mixed_orthogonality_polyA_of_lt {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (b : Fin q) (hKn : K * q + (b : ℕ) < n) :
    ∑ a : Fin p, signedIntegral Δ (μ b a)
      (fun x ↦ x.1 ^ (k - l) * x.2 ^ l * evalBiv x (polyA p Sbar a n)) = 0 := by
  have hmat := congr_fun₂ (polyMatrixIntegral_monomial_polyA hΔ hGB) (K * q + (b : ℕ)) n
  rw [polyMatrixIntegral_apply, Matrix.supportMul_diagonal_apply,
    hGB.isUnitLowerTriangular_left.semiInfUnitLowerInv.apply_of_lt hKn, zero_mul] at hmat
  have hRow : ∀ x : ℝ × ℝ, ∀ b' : Fin q,
      evalBiv x (monomialMatrix q (K * q + (b : ℕ)) b') =
        if b = b' then x.1 ^ (k - l) * x.2 ^ l else 0 := fun x b' ↦ by
    have hblk := congr_fun₂ (monomialMatrixEval_block (r := q) x hK) b b'
    rw [← monomialMatrixEval_apply_eq_evalBiv]
    simpa [Matrix.one_apply, smul_eq_mul] using hblk
  rw [Finset.sum_eq_single b (fun b' _ hbb' ↦ Finset.sum_eq_zero fun a _ ↦ ?_)
      (fun hb ↦ absurd (Finset.mem_univ b) hb)] at hmat
  · simpa only [hRow _ b, ite_true] using hmat
  · have h0 : (fun x ↦ evalBiv x (monomialMatrix q (K * q + (b : ℕ)) b') *
        evalBiv x (polyA p Sbar a n)) = fun _ ↦ 0 := by
      ext x; rw [hRow x b', ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbb', zero_mul]
    rw [h0, signedIntegral_zero_right]

/-- **Mixed orthogonality relation for $A_n^{(a)}$ (ceiling bound form)**: for $K \sim (k, l)$ and
$K \le \lceil (n - b) / q \rceil - 1$,
$\sum_{a=1}^p \int_\Delta x_1^{k - l} x_2^l \, \mathrm{d}\mu_{b, a}(\boldsymbol{x}) \,
A_n^{(a)}(\boldsymbol{x}) = 0$. -/
theorem mixed_orthogonality_polyA {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (b : Fin q)
    (hK_ceil : (K : ℤ) ≤ ⌈((n : ℝ) - (b : ℕ)) / (q : ℝ)⌉ - 1) :
    ∑ a : Fin p, signedIntegral Δ (μ b a)
      (fun x ↦ x.1 ^ (k - l) * x.2 ^ l * evalBiv x (polyA p Sbar a n)) = 0 :=
  mixed_orthogonality_polyA_of_lt hΔ hGB hK b
    ((mul_add_lt_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt b.isLt) K b n).mpr hK_ceil)

/-- **Mixed orthogonality relation for $A_n^{\mathrm{I},(a)}$**: for $K \sim (k, l)$ and
$K \le \lceil (n - b) / q \rceil - 1$,
$\sum_{a=1}^p \int_\Delta x_1^{k - l} x_2^l \, \mathrm{d}\mu_{b, a}(\boldsymbol{x}) \,
A_n^{\mathrm{I},(a)}(\boldsymbol{x}) = 0$. -/
theorem mixed_orthogonality_polyANorm {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (b : Fin q)
    (hK_ceil : (K : ℤ) ≤ ⌈((n : ℝ) - (b : ℕ)) / (q : ℝ)⌉ - 1) :
    ∑ a : Fin p, signedIntegral Δ (μ b a)
      (fun x ↦ x.1 ^ (k - l) * x.2 ^ l * evalBiv x (polyANorm p Sbar h a n)) = 0 := by
  have hsum := mixed_orthogonality_polyA hΔ hGB hK b hK_ceil
  have hmul : (∑ a : Fin p, signedIntegral Δ (μ b a)
      (fun x ↦ x.1 ^ (k - l) * x.2 ^ l * evalBiv x (polyA p Sbar a n))) * (h n)⁻¹ = 0 := by
    rw [hsum, zero_mul]
  rw [Finset.sum_mul] at hmul
  convert hmul using 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [polyANorm_apply_eq_polyA_apply_mul_inv, ← signedIntegral_mul_const]
  congr 1; ext x; rw [evalBiv_mul, evalBiv_C]; ring

/-- **Mixed orthogonality relation for $B_n^{(b)}$ (natural-number index form)**: for
$K \sim (k, l)$ and $K p + a < n$,
$\sum_{b=1}^q \int_\Delta B_n^{(b)}(\boldsymbol{x}) \, \mathrm{d}\mu_{b, a}(\boldsymbol{x}) \,
x_1^{k - l} x_2^l = 0$. -/
theorem mixed_orthogonality_polyB_of_lt {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (a : Fin p) (hKn : K * p + (a : ℕ) < n) :
    ∑ b : Fin q, signedIntegral Δ (μ b a)
      (fun x ↦ evalBiv x (polyB q S h n b) * (x.1 ^ (k - l) * x.2 ^ l)) = 0 := by
  have hmat := congr_fun₂ (polyMatrixIntegral_polyB_monomial hΔ hGB) n (K * p + (a : ℕ))
  rw [polyMatrixIntegral_apply, Matrix.transpose_apply,
    hGB.isUnitLowerTriangular_right.semiInfUnitLowerInv.apply_of_lt hKn] at hmat
  have hCol : ∀ x : ℝ × ℝ, ∀ a' : Fin p,
      evalBiv x (monomialMatrix p (K * p + (a : ℕ)) a') =
        if a = a' then x.1 ^ (k - l) * x.2 ^ l else 0 := fun x a' ↦ by
    have hblk := congr_fun₂ (monomialMatrixEval_block (r := p) x hK) a a'
    rw [← monomialMatrixEval_apply_eq_evalBiv]
    simpa [Matrix.one_apply, smul_eq_mul] using hblk
  have hinner : ∀ b : Fin q,
      ∑ a' : Fin p, signedIntegral Δ (μ b a')
        (fun x ↦ evalBiv x (polyB q S h n b) * evalBiv x (monomialMatrix p (K * p + a) a')) =
        signedIntegral Δ (μ b a)
          (fun x ↦ evalBiv x (polyB q S h n b) * (x.1 ^ (k - l) * x.2 ^ l)) := by
    intro b
    rw [Finset.sum_eq_single a (fun a' _ haa' ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    · simp_rw [hCol _ a, ite_true]
    · have h0 : (fun x ↦ evalBiv x (polyB q S h n b) *
          evalBiv x (monomialMatrix p (K * p + (a : ℕ)) a')) = fun _ ↦ 0 := by
        ext x; rw [hCol x a', ite_eq_right_iff.mpr fun h ↦ absurd h.symm haa', mul_zero]
      rw [h0, signedIntegral_zero_right]
  simpa only [Matrix.transpose_apply, hinner] using hmat

/-- **Mixed orthogonality relation for $B_n^{(b)}$ (ceiling bound form)**: for $K \sim (k, l)$ and
$K \le \lceil (n - a) / p \rceil - 1$,
$\sum_{b=1}^q \int_\Delta B_n^{(b)}(\boldsymbol{x}) \, \mathrm{d}\mu_{b, a}(\boldsymbol{x}) \,
x_1^{k - l} x_2^l = 0$. -/
theorem mixed_orthogonality_polyB {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (a : Fin p)
    (hK_ceil : (K : ℤ) ≤ ⌈((n : ℝ) - (a : ℕ)) / (p : ℝ)⌉ - 1) :
    ∑ b : Fin q, signedIntegral Δ (μ b a)
      (fun x ↦ evalBiv x (polyB q S h n b) * (x.1 ^ (k - l) * x.2 ^ l)) = 0 :=
  mixed_orthogonality_polyB_of_lt hΔ hGB hK a
    ((mul_add_lt_iff_int_le_ceil_sub_one (Nat.zero_lt_of_lt a.isLt) K a n).mpr hK_ceil)

/-- **Mixed orthogonality relation for $B_n^{\mathrm{II},(b)}$**: for $K \sim (k, l)$ and
$K \le \lceil (n - a) / p \rceil - 1$,
$\sum_{b=1}^q \int_\Delta B_n^{\mathrm{II},(b)}(\boldsymbol{x}) \,
\mathrm{d}\mu_{b, a}(\boldsymbol{x}) \, x_1^{k - l} x_2^l = 0$. -/
theorem mixed_orthogonality_polyBMonic {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (a : Fin p)
    (hK_ceil : (K : ℤ) ≤ ⌈((n : ℝ) - (a : ℕ)) / (p : ℝ)⌉ - 1) :
    ∑ b : Fin q, signedIntegral Δ (μ b a)
      (fun x ↦ evalBiv x (polyBMonic q S n b) * (x.1 ^ (k - l) * x.2 ^ l)) = 0 := by
  have hsum := mixed_orthogonality_polyB hΔ hGB hK a hK_ceil
  have hmul : h n * (∑ b : Fin q, signedIntegral Δ (μ b a)
      (fun x ↦ evalBiv x (polyB q S h n b) * (x.1 ^ (k - l) * x.2 ^ l))) = 0 := by
    rw [hsum, mul_zero]
  rw [Finset.mul_sum] at hmul
  convert hmul using 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← signedIntegral_const_mul, polyB_apply_eq_inv_mul_polyBMonic_apply]
  have hne : h n ≠ 0 := hGB.diag_ne_zero n
  congr 1; ext x
  rw [evalBiv_mul, evalBiv_C]
  field_simp [hne]

/-- **Matrix biorthogonality relation**:
$\int_\Delta B(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \, A(\boldsymbol{x}) = I$. -/
theorem polyMatrixIntegral_polyB_polyA {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ (polyB q S h) (polyA p Sbar) = 1 := by
  rw [polyB_eq_diag_inv_supportMul_polyBMonic,
    supportMul_polyMatrixIntegral hΔ μ (Matrix.hasFiniteRows_diagonal _),
    polyBMonic_def, polyA_def, polyMatrixIntegral_wave_eq_diagonal hΔ hGB,
    Matrix.diagonal_supportMul_diagonal]
  have h1 : (fun k ↦ (h k)⁻¹ * h k) = fun _ ↦ 1 :=
    funext fun k ↦ inv_mul_cancel₀ (hGB.diag_ne_zero k)
  rw [h1, Matrix.diagonal_one]

/-- **Matrix biorthogonality relation (monic-II / normalized-I convention)**:
$\int_\Delta B^{\mathrm{II}}(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
A^{\mathrm{I}}(\boldsymbol{x}) = I$. -/
theorem polyMatrixIntegral_polyBMonic_polyANorm {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ (polyBMonic q S) (polyANorm p Sbar h) = 1 := by
  rw [polyANorm_eq_polyA_supportMul_diag_inv,
    polyMatrixIntegral_supportMul hΔ μ _ _ (Matrix.hasFiniteCols_diagonal _),
    polyBMonic_def, polyA_def, polyMatrixIntegral_wave_eq_diagonal hΔ hGB,
    Matrix.diagonal_supportMul_diagonal]
  have h1 : (fun k ↦ h k * (h k)⁻¹) = fun _ ↦ 1 :=
    funext fun k ↦ mul_inv_cancel₀ (hGB.diag_ne_zero k)
  rw [h1, Matrix.diagonal_one]

/-- **Component biorthogonality relation**:
$\sum_{a=1}^p \sum_{b=1}^q \int_\Delta B_m^{(b)}(\boldsymbol{x}) \,
\mathrm{d}\mu_{b, a}(\boldsymbol{x}) \, A_n^{(a)}(\boldsymbol{x}) = \delta_{n, m}$. -/
theorem biorthogonality_polyB_polyA {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (m n : ℕ) :
    ∑ a : Fin p, ∑ b : Fin q,
      signedIntegral Δ (μ b a)
        (fun x ↦ evalBiv x (polyB q S h m b) * evalBiv x (polyA p Sbar a n)) =
        if n = m then 1 else 0 := by
  have hmn := congr_fun₂ (polyMatrixIntegral_polyB_polyA hΔ hGB) m n
  rw [polyMatrixIntegral_apply, Matrix.one_apply, Finset.sum_comm] at hmn
  simpa [eq_comm] using hmn

/-- **Component biorthogonality relation (monic-II / normalized-I convention)**:
$\sum_{a=1}^p \sum_{b=1}^q \int_\Delta B_m^{\mathrm{II},(b)}(\boldsymbol{x}) \,
\mathrm{d}\mu_{b, a}(\boldsymbol{x}) \, A_n^{\mathrm{I},(a)}(\boldsymbol{x}) = \delta_{n, m}$. -/
theorem biorthogonality_polyBMonic_polyANorm {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) (m n : ℕ) :
    ∑ a : Fin p, ∑ b : Fin q,
      signedIntegral Δ (μ b a)
        (fun x ↦ evalBiv x (polyBMonic q S m b) * evalBiv x (polyANorm p Sbar h a n)) =
        if n = m then 1 else 0 := by
  have hmn := congr_fun₂ (polyMatrixIntegral_polyBMonic_polyANorm hΔ hGB) m n
  rw [polyMatrixIntegral_apply, Matrix.one_apply, Finset.sum_comm] at hmn
  simpa [eq_comm] using hmn

end Papers.arxiv_2507_17694
