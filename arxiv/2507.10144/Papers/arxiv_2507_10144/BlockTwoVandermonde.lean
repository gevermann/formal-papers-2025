module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.BlockKrylov
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Two-Block Vandermonde Inversion Bounds, Disjoint-Spectra Singularity, and Eigenspace Multiplicity

This module formalizes three structural results on block Krylov subspaces and $2 \times 2$ block
Vandermonde matrices under standard Lean axioms, from Nian Shao,
*A structural bound for cluster robustness of randomized small-block Lanczos* (`arXiv:2507.10144v2`,
`arXiv_new.tex`):

1. **Two-block Vandermonde inverse and spectral norm bounds**: the $2b \times 2b$ block
   Vandermonde matrix `blockVandermondeTwo B₁ B₂ = Matrix.fromBlocks 1 B₁ 1 B₂`, its block LU
   factorization and invertibility under `IsUnit (B₁ - B₂)`
   (`isUnit_blockVandermondeTwo_of_isUnit_sub`), sharp golden-ratio spectral norm bounds for right
   multiplication by the unit lower triangular shear `Matrix.fromBlocks 1 0 (-1) 1`
   (`sq_l2OpNorm_mul_lowerShear_bounds`), the two-sided inverse norm bounds
   (`sq_l2OpNorm_inv_blockVandermondeTwo_bounds`), and the `Fin 2 × Fin b` reindexing via
   `finTwoProdEquiv` (`blockVandermondeTwoProd`, `sq_l2OpNorm_inv_blockVandermondeTwoProd_bounds`),
   together with a non-vacuity witness on `Fin 2`
   (`exists_blockVandermondeTwo_bounds_witness_fin_two`).
2. **Disjoint complex spectra do not imply nonsingularity of block Vandermonde matrices**:
   explicit $2 \times 2$ matrices `exB1` and `exB2` with disjoint complex spectra
   (`exB1_exB2_disjoint_complex_spectrum`) whose two-block Vandermonde matrix annihilates
   `Sum.elim ![1, -2] ![-1, 1]` (`blockVandermondeTwo_exB1_exB2_mulVec_eq_zero`) and is therefore
   singular (`not_isUnit_blockVandermondeTwo_exB1_exB2`).
3. **Eigenspace multiplicity bound exceeding block size**: for a symmetric matrix `A` with
   orthonormal eigenspace basis `Q_tilde` (`Q_tildeᵀ * Q_tilde = 1`,
   `A * Q_tilde = λ_tilde • Q_tilde`) and block Krylov subspace `blockKrylovSubspace A Ω ℓ` of
   depth `ℓ ≥ 1`, the projected Krylov range equals `range (Q_tilde * Q_tildeᵀ * Ω)`
   (`range_eigenspaceProj_mul_blockKrylovMatrix`), giving
   `finrank (range Q_tilde ⊓ blockKrylovSubspace A Ω ℓ) ≤`
   `finrank (range (Q_tilde * Q_tildeᵀ * Ω)) ≤ b` (`finrank_inf_blockKrylovSubspace_le`) and
   impossibility of capturing an eigenspace of dimension `r > b`
   (`not_range_le_blockKrylovSubspace_of_lt`), plus strict-inequality witnesses
   (`exists_finrank_inf_lt_finrank_proj_fin_two`, `exists_finrank_inf_lt_finrank_proj_fin_three`).

## Main declarations

- `blockVandermondeTwo`, `isUnit_blockVandermondeTwo_of_isUnit_sub`,
  `norm_sq_add_norm_sq_sub_bounds`, `sq_l2OpNorm_mul_lowerShear_bounds`,
  `sq_l2OpNorm_inv_blockVandermondeTwo_bounds`, `finTwoProdEquiv`,
  `blockVandermondeTwoProd`, `blockVandermondeTwoProd_eq_submatrix`,
  `blockVandermondeTwoProd_eq_pow`, `sq_l2OpNorm_inv_blockVandermondeTwoProd_bounds`,
  `exists_blockVandermondeTwo_bounds_witness_fin_two`.
- `exB1`, `exB2`, `exB1_exB2_disjoint_complex_spectrum`,
  `blockVandermondeTwo_exB1_exB2_mulVec_eq_zero`,
  `not_isUnit_blockVandermondeTwo_exB1_exB2`,
  `not_isUnit_blockVandermondeTwoProd_exB1_exB2`.
- `range_eigenspaceProj_mul_blockKrylovMatrix`,
  `finrank_inf_blockKrylovSubspace_le`,
  `not_range_le_blockKrylovSubspace_of_lt`, `blockKrylovSubspace_one`,
  `exists_finrank_inf_lt_finrank_proj_fin_two`,
  `exists_finrank_inf_lt_finrank_proj_fin_three`.

## Source correspondence

- `arXiv_new.tex`:
  - Lemma 4 (`\label{lem:sb}`, lines 1016–1079): `blockVandermondeTwo`,
    `isUnit_blockVandermondeTwo_of_isUnit_sub`, `norm_sq_add_norm_sq_sub_bounds`,
    `sq_l2OpNorm_mul_lowerShear_bounds`, `sq_l2OpNorm_inv_blockVandermondeTwo_bounds`,
    `finTwoProdEquiv`, `blockVandermondeTwoProd`, `sq_l2OpNorm_inv_blockVandermondeTwoProd_bounds`.
  - Disjoint-spectra singular block Vandermonde example (lines 354–358):
    `exB1`, `exB2`, `exB1_exB2_disjoint_complex_spectrum`,
    `blockVandermondeTwo_exB1_exB2_mulVec_eq_zero`,
    `not_isUnit_blockVandermondeTwo_exB1_exB2`,
    `not_isUnit_blockVandermondeTwoProd_exB1_exB2`.
  - Multiplicity `> b` impossibility observation (lines 887–892):
    `range_eigenspaceProj_mul_blockKrylovMatrix`, `finrank_inf_blockKrylovSubspace_le`,
    `not_range_le_blockKrylovSubspace_of_lt`.

## Formalization Notes

- `arXiv_new.tex`, lines 888–891 (`arXiv:2507.10144v2`): the display
  states $\dim(\mathrm{range}(\widetilde{Q}) \cap \mathcal{K}_\ell(A,\Omega)) =
  \dim \mathrm{range}(\widetilde{Q}\widetilde{Q}^{\mathsf{T}}
  [\Omega, A\Omega, \dots, A^{\ell-1}\Omega])$ for every $\ell \ge 1$. In general, only the
  inequality $\le$ holds (since $\mathrm{range}(\widetilde{Q}) \cap \mathcal{K}_\ell(A,\Omega)$ is
  contained in the orthogonal projection $\mathrm{range}(\widetilde{Q}\widetilde{Q}^{\mathsf{T}}
  [\Omega, \dots, A^{\ell-1}\Omega])$, which still suffices for the $\le b$ conclusion on line 892).
  Strict inequality $0 < 1$ holds already at $\ell = 1$, witnessed in
  `exists_finrank_inf_lt_finrank_proj_fin_two` and
  `exists_finrank_inf_lt_finrank_proj_fin_three` (with multiplicity $r = 2 > b = 1$).
-/

public section

namespace Papers.arxiv_2507_10144

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Two-Block Vandermonde Matrix, Factorization, and Spectral Norm Bounds -/

section TwoBlockVandermonde

/-- The $2b \times 2b$ two-block Vandermonde matrix
$\begin{bmatrix} I & B_1 \\ I & B_2 \end{bmatrix}$ built via `Matrix.fromBlocks`. -/
@[expose]
def blockVandermondeTwo {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ :=
  Matrix.fromBlocks 1 B₁ 1 B₂

@[simp, grind =]
theorem blockVandermondeTwo_apply₁₁ {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) :
    blockVandermondeTwo B₁ B₂ (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin b) (Fin b) ℝ) i j := by rfl

@[simp, grind =]
theorem blockVandermondeTwo_apply₁₂ {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) :
    blockVandermondeTwo B₁ B₂ (Sum.inl i) (Sum.inr j) = B₁ i j := by rfl

@[simp, grind =]
theorem blockVandermondeTwo_apply₂₁ {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) :
    blockVandermondeTwo B₁ B₂ (Sum.inr i) (Sum.inl j) =
      (1 : Matrix (Fin b) (Fin b) ℝ) i j := by rfl

@[simp, grind =]
theorem blockVandermondeTwo_apply₂₂ {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin b) :
    blockVandermondeTwo B₁ B₂ (Sum.inr i) (Sum.inr j) = B₂ i j := by rfl

/-- If `B₁ - B₂` is invertible, then `blockVandermondeTwo B₁ B₂` is invertible and admits the
explicit block LU inverse factorization
`Matrix.fromBlocks 1 (-B₁ * (B₂ - B₁)⁻¹) 0 (B₂ - B₁)⁻¹ * Matrix.fromBlocks 1 0 (-1) 1`. -/
theorem isUnit_blockVandermondeTwo_of_isUnit_sub {b : ℕ}
    {B₁ B₂ : Matrix (Fin b) (Fin b) ℝ} (hsub : IsUnit (B₁ - B₂)) :
    IsUnit (blockVandermondeTwo B₁ B₂) ∧
      (blockVandermondeTwo B₁ B₂)⁻¹ =
        Matrix.fromBlocks 1 (-B₁ * (B₂ - B₁)⁻¹) 0 (B₂ - B₁)⁻¹ *
          Matrix.fromBlocks 1 0 (-1) 1 := by
  have hsub' : IsUnit (B₂ - B₁) := by
    rw [← neg_sub B₁ B₂]
    exact hsub.neg
  have hdet : IsUnit (B₂ - B₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub'
  let U : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ :=
    Matrix.fromBlocks 1 (-B₁ * (B₂ - B₁)⁻¹) 0 (B₂ - B₁)⁻¹
  let L : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ := Matrix.fromBlocks 1 0 (-1) 1
  have hmulR : blockVandermondeTwo B₁ B₂ * (U * L) = 1 := by
    unfold blockVandermondeTwo
    rw [← Matrix.mul_assoc]
    have hVU : Matrix.fromBlocks (1 : Matrix (Fin b) (Fin b) ℝ) B₁ 1 B₂ * U =
        Matrix.fromBlocks 1 0 1 1 := by
      simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.one_mul,
        Matrix.neg_mul, neg_add_cancel]
      congr 1
      rw [← Matrix.neg_mul, ← Matrix.add_mul, add_comm (-B₁) B₂, ← sub_eq_add_neg,
        Matrix.mul_nonsing_inv _ hdet]
    rw [hVU]
    simp [L, Matrix.fromBlocks_multiply]
  have hmulL : (U * L) * blockVandermondeTwo B₁ B₂ = 1 := by
    unfold blockVandermondeTwo
    rw [Matrix.mul_assoc]
    have hLV : L * Matrix.fromBlocks (1 : Matrix (Fin b) (Fin b) ℝ) B₁ 1 B₂ =
        Matrix.fromBlocks 1 B₁ 0 (B₂ - B₁) := by
      simp [L, Matrix.fromBlocks_multiply, sub_eq_neg_add]
    rw [hLV]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, add_neg_cancel]
    simp
  refine ⟨⟨⟨blockVandermondeTwo B₁ B₂, U * L, hmulR, hmulL⟩, rfl⟩, ?_⟩
  exact Matrix.inv_eq_right_inv hmulR

private lemma five_sqrt_bounds :
    (0 : ℝ) < (Real.sqrt 5 - 1) / 2 ∧
      (0 : ℝ) < (Real.sqrt 5 + 1) / 2 ∧
      (0 : ℝ) < (3 - Real.sqrt 5) / 2 ∧
      (0 : ℝ) < (3 + Real.sqrt 5) / 2 ∧
      ((3 - Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2) = 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  linarith

/-- Golden-ratio quadratic form bounds: for any `x, y : EuclideanSpace ℝ (Fin b)`,
`‖x‖ ^ 2 + ‖y - x‖ ^ 2` lies in
`[((3 - √5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2), ((3 + √5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2)]`. -/
theorem norm_sq_add_norm_sq_sub_bounds {b : ℕ} (x y : EuclideanSpace ℝ (Fin b)) :
    ((3 - Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x‖ ^ 2 + ‖y - x‖ ^ 2 ∧
      ‖x‖ ^ 2 + ‖y - x‖ ^ 2 ≤ ((3 + Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  obtain ⟨hα, hβ, _, _, _⟩ := five_sqrt_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have htri_up : ‖y - x‖ ^ 2 ≤ (‖y‖ + ‖x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le y x)
  have htri_lo : (‖y‖ - ‖x‖) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have habs : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
    have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr habs
    simpa only [sq_abs] using hsq
  constructor
  · have hdiff : 0 ≤ ((Real.sqrt 5 + 1) / 2) *
        ((‖x‖ ^ 2 + ‖y - x‖ ^ 2) - ((3 - Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
      have hquad : 0 ≤ (((Real.sqrt 5 + 1) / 2) * ‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
      nlinarith
    have hge : 0 ≤ (‖x‖ ^ 2 + ‖y - x‖ ^ 2) - ((3 - Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
      (mul_nonneg_iff_of_pos_left hβ).mp hdiff
    linarith
  · have hdiff : 0 ≤ ((Real.sqrt 5 - 1) / 2) *
        (((3 + Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) - (‖x‖ ^ 2 + ‖y - x‖ ^ 2)) := by
      have hquad : 0 ≤ (((Real.sqrt 5 - 1) / 2) * ‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
      nlinarith
    have hge : 0 ≤ ((3 + Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) - (‖x‖ ^ 2 + ‖y - x‖ ^ 2) :=
      (mul_nonneg_iff_of_pos_left hα).mp hdiff
    linarith

private lemma euclideanSpace_sum_norm_sq {b : ℕ} (z : EuclideanSpace ℝ (Fin b ⊕ Fin b)) :
    ‖z‖ ^ 2 =
      ‖(WithLp.toLp 2 (z.ofLp ∘ Sum.inl) : EuclideanSpace ℝ (Fin b))‖ ^ 2 +
        ‖(WithLp.toLp 2 (z.ofLp ∘ Sum.inr) : EuclideanSpace ℝ (Fin b))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Function.comp_apply]

private lemma l2_opNorm_sq_shear_le {b : ℕ} (s : ℝ) (hs : s = -1 ∨ s = 1) :
    ‖(Matrix.fromBlocks 1 0 (s • 1) 1 :
        Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)‖ ^ 2 ≤
      (3 + Real.sqrt 5) / 2 := by
  let S : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ := Matrix.fromBlocks 1 0 (s • 1) 1
  have hS_le : ‖S‖ ≤ Real.sqrt ((3 + Real.sqrt 5) / 2) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) S).opNorm_le_bound
      (Real.sqrt_nonneg _) fun z ↦ ?_
    let x : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
    let y : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
    have hmul : S *ᵥ z.ofLp = Sum.elim x.ofLp (y.ofLp + s • x.ofLp) := by
      ext i
      rcases i with i | i
      · simp [S, Matrix.fromBlocks_mulVec, x]
      · simp only [S, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y]
        ring
    have hnorm_Sz : ‖Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) S z‖ ^ 2 =
        ‖x‖ ^ 2 + ‖y + s • x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [Matrix.ofLp_toEuclideanCLM, hmul, Sum.elim_inl, Sum.elim_inr,
        EuclideanSpace.norm_sq_eq]
      congr 1
    have hvec_bound : ‖x‖ ^ 2 + ‖y + s • x‖ ^ 2 ≤
        ((3 + Real.sqrt 5) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rcases hs with rfl | rfl
      · simpa only [neg_one_smul, ← sub_eq_add_neg] using
          (norm_sq_add_norm_sq_sub_bounds x y).2
      · simpa only [one_smul, sub_neg_eq_add, norm_neg] using
          (norm_sq_add_norm_sq_sub_bounds (-x) y).2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt five_sqrt_bounds.2.2.2.1.le, hnorm_Sz,
      euclideanSpace_sum_norm_sq z]
    exact hvec_bound
  have hsq := (sq_le_sq₀ (norm_nonneg S) (Real.sqrt_nonneg _)).mpr hS_le
  rwa [Real.sq_sqrt five_sqrt_bounds.2.2.2.1.le] at hsq

/-- Exact two-sided spectral norm bounds for right multiplication by the unit lower triangular
block shear `L = fromBlocks 1 0 (-1) 1`:
`((3 - √5) / 2) * ‖M‖ ^ 2 ≤ ‖M * L‖ ^ 2 ≤ ((3 + √5) / 2) * ‖M‖ ^ 2`. -/
theorem sq_l2OpNorm_mul_lowerShear_bounds {b : ℕ}
    (M : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    ((3 - Real.sqrt 5) / 2) * ‖M‖ ^ 2 ≤
        ‖M * Matrix.fromBlocks (1 : Matrix (Fin b) (Fin b) ℝ) 0 (-1) 1‖ ^ 2 ∧
      ‖M * Matrix.fromBlocks (1 : Matrix (Fin b) (Fin b) ℝ) 0 (-1) 1‖ ^ 2 ≤
        ((3 + Real.sqrt 5) / 2) * ‖M‖ ^ 2 := by
  let L : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ := Matrix.fromBlocks 1 0 (-1) 1
  let Linv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ := Matrix.fromBlocks 1 0 1 1
  have hL_sq : ‖L‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 := by
    simpa only [L, neg_one_smul] using l2_opNorm_sq_shear_le (b := b) (-1) (Or.inl rfl)
  have hLinv_sq : ‖Linv‖ ^ 2 ≤ (3 + Real.sqrt 5) / 2 := by
    simpa only [Linv, one_smul] using l2_opNorm_sq_shear_le (b := b) 1 (Or.inr rfl)
  have hLLinv : L * Linv = 1 := by
    simp [L, Linv, Matrix.fromBlocks_multiply]
  have hup : ‖M * L‖ ^ 2 ≤ ((3 + Real.sqrt 5) / 2) * ‖M‖ ^ 2 := by
    have hmul : ‖M * L‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖L‖ ^ 2 := by
      calc ‖M * L‖ ^ 2 ≤ (‖M‖ * ‖L‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
              (Matrix.l2_opNorm_mul M L)
        _ = ‖M‖ ^ 2 * ‖L‖ ^ 2 := by ring
    exact hmul.trans (by
      rw [mul_comm (((3 + Real.sqrt 5) / 2))]
      exact mul_le_mul_of_nonneg_left hL_sq (sq_nonneg _))
  have hlo : ((3 - Real.sqrt 5) / 2) * ‖M‖ ^ 2 ≤ ‖M * L‖ ^ 2 := by
    have hM_eq : M = (M * L) * Linv := by rw [Matrix.mul_assoc, hLLinv, Matrix.mul_one]
    have hM_sq : ‖M‖ ^ 2 ≤ ‖M * L‖ ^ 2 * ((3 + Real.sqrt 5) / 2) := by
      have hmul : ‖M‖ ^ 2 ≤ ‖M * L‖ ^ 2 * ‖Linv‖ ^ 2 := by
        calc ‖M‖ ^ 2 = ‖(M * L) * Linv‖ ^ 2 := by rw [← hM_eq]
          _ ≤ (‖M * L‖ * ‖Linv‖) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
                (Matrix.l2_opNorm_mul (M * L) Linv)
          _ = ‖M * L‖ ^ 2 * ‖Linv‖ ^ 2 := by ring
      exact hmul.trans (mul_le_mul_of_nonneg_left hLinv_sq (sq_nonneg _))
    obtain ⟨_, _, hpos_lo, _, hprod⟩ := five_sqrt_bounds
    calc ((3 - Real.sqrt 5) / 2) * ‖M‖ ^ 2
        ≤ ((3 - Real.sqrt 5) / 2) * (‖M * L‖ ^ 2 * ((3 + Real.sqrt 5) / 2)) :=
          mul_le_mul_of_nonneg_left hM_sq hpos_lo.le
      _ = (((3 - Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2)) * ‖M * L‖ ^ 2 := by ring
      _ = ‖M * L‖ ^ 2 := by rw [hprod, one_mul]
  exact ⟨hlo, hup⟩

private lemma l2_opNorm_sub_inv_rev {b : ℕ} {B₁ B₂ : Matrix (Fin b) (Fin b) ℝ}
    (hsub : IsUnit (B₁ - B₂)) :
    ‖(B₂ - B₁)⁻¹‖ = ‖(B₁ - B₂)⁻¹‖ := by
  have hdet : IsUnit (B₁ - B₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have hinv : (B₂ - B₁)⁻¹ = -(B₁ - B₂)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← neg_sub B₁ B₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ hdet]
  rw [hinv, norm_neg]

/-- Spectral operator norm bounds for the inverse of a $2b \times 2b$ block Vandermonde matrix
under `IsUnit (B₁ - B₂)`:
`((3 - √5) / 2) * ‖(B₁ - B₂)⁻¹‖ ^ 2 ≤ ‖(blockVandermondeTwo B₁ B₂)⁻¹‖ ^ 2` and
`‖(blockVandermondeTwo B₁ B₂)⁻¹‖ ^ 2 ≤ ((3 + √5) / 2) * (1 + (‖B₁‖ ^ 2 + 1) * ‖(B₁ - B₂)⁻¹‖ ^ 2)`.
-/
theorem sq_l2OpNorm_inv_blockVandermondeTwo_bounds {b : ℕ}
    {B₁ B₂ : Matrix (Fin b) (Fin b) ℝ} (hsub : IsUnit (B₁ - B₂)) :
    ((3 - Real.sqrt 5) / 2) * ‖(B₁ - B₂)⁻¹‖ ^ 2 ≤ ‖(blockVandermondeTwo B₁ B₂)⁻¹‖ ^ 2 ∧
      ‖(blockVandermondeTwo B₁ B₂)⁻¹‖ ^ 2 ≤
        ((3 + Real.sqrt 5) / 2) * (1 + (‖B₁‖ ^ 2 + 1) * ‖(B₁ - B₂)⁻¹‖ ^ 2) := by
  have hinv_eq := (isUnit_blockVandermondeTwo_of_isUnit_sub hsub).2
  let Y : Matrix (Fin b) (Fin b) ℝ := (B₂ - B₁)⁻¹
  let U : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ := Matrix.fromBlocks 1 (-B₁ * Y) 0 Y
  have hL_bounds := sq_l2OpNorm_mul_lowerShear_bounds U
  rw [← hinv_eq] at hL_bounds
  have hY_norm : ‖Y‖ = ‖(B₁ - B₂)⁻¹‖ := l2_opNorm_sub_inv_rev hsub
  have hU_lo : ‖Y‖ ≤ ‖U‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM Y]
    refine (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) Y).opNorm_le_bound (norm_nonneg U)
      fun y ↦ ?_
    let z : EuclideanSpace ℝ (Fin b ⊕ Fin b) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
    have hz_norm : ‖z‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, z]
    have hUz_sq : ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) Y y‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) U z‖ ^ 2 := by
      have hmul : U *ᵥ z.ofLp = Sum.elim ((-B₁ * Y) *ᵥ y.ofLp) (Y *ᵥ y.ofLp) := by
        ext i
        rcases i with i | i <;> simp [U, Matrix.fromBlocks_mulVec, z]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [Matrix.ofLp_toEuclideanCLM, hmul, Sum.elim_inl, Sum.elim_inr]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hUy : ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) Y y‖ ≤
        ‖Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) U z‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hUz_sq
    calc ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) Y y‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) U z‖ := hUy
      _ ≤ ‖U‖ * ‖z‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM U]
          exact (Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) U).le_opNorm z
      _ = ‖U‖ * ‖y‖ := by rw [hz_norm]
  have hU_lo_sq : ‖(B₁ - B₂)⁻¹‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [← hY_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hU_lo
  have hU_up_sq : ‖U‖ ^ 2 ≤ 1 + (‖B₁‖ ^ 2 + 1) * ‖(B₁ - B₂)⁻¹‖ ^ 2 := by
    let C : ℝ := Real.sqrt (1 + (‖B₁‖ ^ 2 + 1) * ‖(B₁ - B₂)⁻¹‖ ^ 2)
    have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
    have hU_le : ‖U‖ ≤ C := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM U]
      refine (Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) U).opNorm_le_bound hC_nonneg
        fun z ↦ ?_
      let x : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
      let y : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
      let w1 : EuclideanSpace ℝ (Fin b) :=
        x + Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (-B₁ * Y) y
      let w2 : EuclideanSpace ℝ (Fin b) :=
        Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) Y y
      have hmul : U *ᵥ z.ofLp = Sum.elim w1.ofLp w2.ofLp := by
        ext i
        rcases i with i | i
        · simp [U, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, w1, x, y]
        · simp [U, Matrix.fromBlocks_mulVec, w2, y]
      have hnorm_Uz : ‖Matrix.toEuclideanCLM (n := Fin b ⊕ Fin b) (𝕜 := ℝ) U z‖ ^ 2 =
          ‖w1‖ ^ 2 + ‖w2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        simp only [Matrix.ofLp_toEuclideanCLM, hmul, Sum.elim_inl, Sum.elim_inr,
          EuclideanSpace.norm_sq_eq]
      have hw1_norm : ‖w1‖ ≤ ‖x‖ + ‖B₁‖ * ‖Y‖ * ‖y‖ := by
        have h1 : ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (-B₁ * Y) y‖ ≤
            ‖-B₁ * Y‖ * ‖y‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM (-B₁ * Y)]
          exact (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (-B₁ * Y)).le_opNorm y
        have h2 : ‖-B₁ * Y‖ ≤ ‖B₁‖ * ‖Y‖ := by
          simpa only [norm_neg] using Matrix.l2_opNorm_mul (-B₁) Y
        calc ‖w1‖ ≤ ‖x‖ + ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (-B₁ * Y) y‖ :=
              norm_add_le _ _
          _ ≤ ‖x‖ + ‖-B₁ * Y‖ * ‖y‖ := add_le_add le_rfl h1
          _ ≤ ‖x‖ + (‖B₁‖ * ‖Y‖) * ‖y‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          _ = ‖x‖ + ‖B₁‖ * ‖Y‖ * ‖y‖ := by ring
      have hw2_norm : ‖w2‖ ≤ ‖Y‖ * ‖y‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM Y]
        exact (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) Y).le_opNorm y
      have hw1_sq : ‖w1‖ ^ 2 ≤ (‖x‖ + ‖B₁‖ * ‖Y‖ * ‖y‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hw1_norm
      have hw2_sq : ‖w2‖ ^ 2 ≤ (‖Y‖ * ‖y‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hw2_norm
      have hquad : (‖x‖ + ‖B₁‖ * ‖Y‖ * ‖y‖) ^ 2 + (‖Y‖ * ‖y‖) ^ 2 ≤
          (1 + (‖B₁‖ ^ 2 + 1) * ‖Y‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        have h1 : 0 ≤ (‖B₁‖ * ‖Y‖ * ‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (‖Y‖ * ‖x‖) ^ 2 := sq_nonneg _
        nlinarith
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg z))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_Uz, euclideanSpace_sum_norm_sq z, ← hY_norm]
      exact (add_le_add hw1_sq hw2_sq).trans hquad
    have hsq := (sq_le_sq₀ (norm_nonneg U) hC_nonneg).mpr hU_le
    rwa [Real.sq_sqrt (by positivity)] at hsq
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hU_lo_sq five_sqrt_bounds.2.2.1.le).trans hL_bounds.1
  · exact hL_bounds.2.trans (mul_le_mul_of_nonneg_left hU_up_sq five_sqrt_bounds.2.2.2.1.le)

/-- Canonical equivalence `Fin 2 × Fin b ≃ Fin b ⊕ Fin b` relating two-block matrices indexed by
`Fin 2 × Fin b` to `Matrix.fromBlocks` matrices indexed by `Fin b ⊕ Fin b`. -/
def finTwoProdEquiv (b : ℕ) : Fin 2 × Fin b ≃ Fin b ⊕ Fin b where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
  left_inv := fun ⟨a, _⟩ ↦ by fin_cases a <;> rfl
  right_inv := fun x ↦ by cases x <;> rfl

@[simp, grind =]
theorem finTwoProdEquiv_apply_zero (b : ℕ) (i : Fin b) :
    finTwoProdEquiv b (0, i) = Sum.inl i := by rfl

@[simp, grind =]
theorem finTwoProdEquiv_apply_one (b : ℕ) (i : Fin b) :
    finTwoProdEquiv b (1, i) = Sum.inr i := by rfl

@[simp, grind =]
theorem finTwoProdEquiv_symm_apply_inl (b : ℕ) (i : Fin b) :
    (finTwoProdEquiv b).symm (Sum.inl i) = (0, i) := by rfl

@[simp, grind =]
theorem finTwoProdEquiv_symm_apply_inr (b : ℕ) (i : Fin b) :
    (finTwoProdEquiv b).symm (Sum.inr i) = (1, i) := by rfl

/-- The two-block Vandermonde matrix indexed by `Fin 2 × Fin b`, obtained by reindexing
`blockVandermondeTwo B₁ B₂` along `finTwoProdEquiv b`. -/
def blockVandermondeTwoProd {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ :=
  (blockVandermondeTwo B₁ B₂).submatrix (finTwoProdEquiv b) (finTwoProdEquiv b)

/-- Explicit submatrix form of `blockVandermondeTwoProd`. -/
theorem blockVandermondeTwoProd_eq_submatrix {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ) :
    blockVandermondeTwoProd B₁ B₂ =
      (blockVandermondeTwo B₁ B₂).submatrix (finTwoProdEquiv b) (finTwoProdEquiv b) := by rfl

/-- Power-entry characterization of `blockVandermondeTwoProd`: block `(r, c)` equals
`(if r = 0 then B₁ else B₂) ^ c.1`. -/
theorem blockVandermondeTwoProd_eq_pow {b : ℕ} (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ) :
    blockVandermondeTwoProd B₁ B₂ =
      Matrix.of fun p q : Fin 2 × Fin b ↦ ((if p.1 = 0 then B₁ else B₂) ^ q.1.1) p.2 q.2 := by
  ext ⟨r, i⟩ ⟨c, j⟩
  fin_cases r <;> fin_cases c <;>
    simp [blockVandermondeTwoProd_eq_submatrix, Matrix.submatrix_apply]

private lemma l2_opNorm_submatrix_equiv_le {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let U₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₁.symm
  let U₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₂.symm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x' ↦ ?_
  have hT : (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      (M.submatrix e₁ e₂)) x' =
      U₁ ((((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M)
        (U₂.symm x')) := by
    ext i'
    change (M.submatrix e₁ e₂ *ᵥ x'.ofLp) i' = (M *ᵥ (U₂.symm x').ofLp) (e₁ i')
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₂ _ _ fun j' ↦ by simp [U₂]
  rw [hT, U₁.norm_map]
  exact ((((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M).le_opNorm
    (U₂.symm x')).trans_eq (by rw [U₂.symm.norm_map])

private lemma l2_opNorm_submatrix_equiv {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le e₁ e₂ M) ?_
  have hback : (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M := by
    ext i j; simp
  simpa only [hback] using l2_opNorm_submatrix_equiv_le e₁.symm e₂.symm (M.submatrix e₁ e₂)

/-- Reindexed `Fin 2 × Fin b` spectral norm bounds for the inverse of
`blockVandermondeTwoProd B₁ B₂` under `IsUnit (B₁ - B₂)`. -/
theorem sq_l2OpNorm_inv_blockVandermondeTwoProd_bounds {b : ℕ}
    {B₁ B₂ : Matrix (Fin b) (Fin b) ℝ} (hsub : IsUnit (B₁ - B₂)) :
    ((3 - Real.sqrt 5) / 2) * ‖(B₁ - B₂)⁻¹‖ ^ 2 ≤
        ‖(blockVandermondeTwoProd B₁ B₂)⁻¹‖ ^ 2 ∧
      ‖(blockVandermondeTwoProd B₁ B₂)⁻¹‖ ^ 2 ≤
        ((3 + Real.sqrt 5) / 2) * (1 + (‖B₁‖ ^ 2 + 1) * ‖(B₁ - B₂)⁻¹‖ ^ 2) := by
  rw [blockVandermondeTwoProd_eq_submatrix,
    Matrix.inv_submatrix_equiv (blockVandermondeTwo B₁ B₂) (finTwoProdEquiv b) (finTwoProdEquiv b),
    l2_opNorm_submatrix_equiv]
  exact sq_l2OpNorm_inv_blockVandermondeTwo_bounds hsub

/-- Non-vacuity witness on `Fin 2` verifying both inequalities of the two-block Vandermonde
inverse norm bound on concrete non-diagonal `2 × 2` real matrices with invertible difference. -/
theorem exists_blockVandermondeTwo_bounds_witness_fin_two :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit (B₁ - B₂) ∧
        IsUnit (blockVandermondeTwo B₁ B₂) ∧
        0 < ‖(B₁ - B₂)⁻¹‖ ∧
        ((3 - Real.sqrt 5) / 2) * ‖(B₁ - B₂)⁻¹‖ ^ 2 ≤ ‖(blockVandermondeTwo B₁ B₂)⁻¹‖ ^ 2 ∧
        ‖(blockVandermondeTwo B₁ B₂)⁻¹‖ ^ 2 ≤
          ((3 + Real.sqrt 5) / 2) * (1 + (‖B₁‖ ^ 2 + 1) * ‖(B₁ - B₂)⁻¹‖ ^ 2) := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hsub_eq : B₁ - B₂ = Matrix.diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₁, B₂]
  have hsub : IsUnit (B₁ - B₂) := by
    rw [Matrix.isUnit_iff_isUnit_det, hsub_eq, Matrix.det_diagonal, isUnit_iff_ne_zero]
    norm_num
  have hnorm_pos : 0 < ‖(B₁ - B₂)⁻¹‖ := by
    have hinv_eq : (B₁ - B₂)⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hsub_eq, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hinv_eq, Matrix.l2_opNorm_diagonal]
    simp
  exact ⟨B₁, B₂, hsub, (isUnit_blockVandermondeTwo_of_isUnit_sub hsub).1, hnorm_pos,
    sq_l2OpNorm_inv_blockVandermondeTwo_bounds hsub⟩

end TwoBlockVandermonde

/-! ### 2. Disjoint-Spectra Singular $2 \times 2$ Block Vandermonde Example -/

section DisjointSpectraExample

/-- First $2 \times 2$ matrix in the disjoint-spectra singular block Vandermonde example:
`[[1, 0], [0, 2]]`. -/
def exB1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]

/-- Second $2 \times 2$ matrix in the disjoint-spectra singular block Vandermonde example:
`[[2, 1], [-1, 1]]`. -/
def exB2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![-1, 1]]

/-- Entrywise evaluation of `exB1`. -/
@[grind =]
theorem exB1_apply (i j : Fin 2) : exB1 i j = ![![1, 0], ![0, 2]] i j := by rfl

/-- Entrywise evaluation of `exB2`. -/
@[grind =]
theorem exB2_apply (i j : Fin 2) : exB2 i j = ![![2, 1], ![-1, 1]] i j := by rfl

/-- `exB1` and `exB2` have disjoint complex spectra: no `z : ℂ` makes both
`z • 1 - exB1.map Complex.ofReal` and `z • 1 - exB2.map Complex.ofReal` singular. -/
theorem exB1_exB2_disjoint_complex_spectrum :
    ∀ z : ℂ, ¬ (¬ IsUnit (z • 1 - exB1.map Complex.ofReal) ∧
      ¬ IsUnit (z • 1 - exB2.map Complex.ofReal)) := by
  intro z ⟨h1, h2⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h1 h2
  have h1' : (z - 1) * (z - 2) = 0 := by
    simpa [Matrix.det_fin_two, exB1_apply] using h1
  have h2' : (z - 2) * (z - 1) + 1 = 0 := by
    have hdet2 := h2
    simp [Matrix.det_fin_two, exB2_apply] at hdet2
    linear_combination hdet2
  rcases mul_eq_zero.mp h1' with hz1 | hz2
  · have hz : z = 1 := sub_eq_zero.mp hz1
    rw [hz] at h2'
    norm_num at h2'
  · have hz : z = 2 := sub_eq_zero.mp hz2
    rw [hz] at h2'
    norm_num at h2'

/-- The vector `Sum.elim ![1, -2] ![-1, 1]` lies in the right kernel of
`blockVandermondeTwo exB1 exB2`. -/
theorem blockVandermondeTwo_exB1_exB2_mulVec_eq_zero :
    blockVandermondeTwo exB1 exB2 *ᵥ Sum.elim ![1, -2] ![-1, 1] = 0 := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [blockVandermondeTwo, Matrix.mulVec, dotProduct, exB1_apply, exB2_apply] <;>
    norm_num

/-- Despite `exB1` and `exB2` having disjoint complex spectra, `blockVandermondeTwo exB1 exB2`
is singular. -/
theorem not_isUnit_blockVandermondeTwo_exB1_exB2 :
    ¬ IsUnit (blockVandermondeTwo exB1 exB2) := by
  intro hunit
  have hdet : IsUnit (blockVandermondeTwo exB1 exB2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, -2] ![-1, 1]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((blockVandermondeTwo exB1 exB2)⁻¹ * blockVandermondeTwo exB1 exB2) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (blockVandermondeTwo exB1 exB2)⁻¹ *ᵥ (blockVandermondeTwo exB1 exB2 *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [blockVandermondeTwo_exB1_exB2_mulVec_eq_zero, Matrix.mulVec_zero]
  have h0 := congrFun hv0 (Sum.inl 0)
  simp [v] at h0

/-- Despite `exB1` and `exB2` having disjoint complex spectra, `blockVandermondeTwoProd exB1 exB2`
is singular. -/
theorem not_isUnit_blockVandermondeTwoProd_exB1_exB2 :
    ¬ IsUnit (blockVandermondeTwoProd exB1 exB2) := by
  intro hunit
  apply not_isUnit_blockVandermondeTwo_exB1_exB2
  rw [blockVandermondeTwoProd_eq_submatrix] at hunit
  have hdet_ne : ((blockVandermondeTwo exB1 exB2).submatrix (finTwoProdEquiv 2)
      (finTwoProdEquiv 2)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rw [Matrix.det_submatrix_equiv_self] at hdet_ne
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)

end DisjointSpectraExample

/-! ### 3. Eigenspace Multiplicity Exceeding Block Size -/

section MultiplicityImpossibility

private lemma transpose_mul_pow_of_isSymm {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Q_tilde : Matrix (Fin n) (Fin r) ℝ} {lam : ℝ}
    (hAsym : Aᵀ = A) (hAQ : A * Q_tilde = lam • Q_tilde) (m : ℕ) :
    Q_tildeᵀ * A ^ m = (lam ^ m) • Q_tildeᵀ := by
  have hstep : Q_tildeᵀ * A = lam • Q_tildeᵀ := by
    calc Q_tildeᵀ * A = Q_tildeᵀ * Aᵀ := by rw [hAsym]
      _ = (A * Q_tilde)ᵀ := (Matrix.transpose_mul A Q_tilde).symm
      _ = (lam • Q_tilde)ᵀ := by rw [hAQ]
      _ = lam • Q_tildeᵀ := Matrix.transpose_smul lam Q_tilde
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, hstep, smul_smul, pow_succ]

private lemma eigenspaceProj_mul_blockKrylovMatrix_apply {n r b ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Q_tilde : Matrix (Fin n) (Fin r) ℝ} {lam : ℝ}
    (hAsym : Aᵀ = A) (hAQ : A * Q_tilde = lam • Q_tilde)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (i : Fin n) (j : Fin ℓ) (k : Fin b) :
    (Q_tilde * Q_tildeᵀ * blockKrylovMatrix A Ω ℓ) i (j, k) =
      lam ^ j.1 * (Q_tilde * Q_tildeᵀ * Ω) i k := by
  have hcol : (Q_tildeᵀ * blockKrylovMatrix A Ω ℓ) =
      Matrix.of fun s (p : Fin ℓ × Fin b) ↦ lam ^ p.1.1 * (Q_tildeᵀ * Ω) s p.2 := by
    ext s ⟨j', k'⟩
    have hpow := transpose_mul_pow_of_isSymm hAsym hAQ j'.1
    calc (Q_tildeᵀ * blockKrylovMatrix A Ω ℓ) s (j', k')
        = ∑ t : Fin n, Q_tildeᵀ s t * (A ^ j'.1 * Ω) t k' := by
            simp [Matrix.mul_apply, blockKrylovMatrix_apply]
      _ = (Q_tildeᵀ * (A ^ j'.1 * Ω)) s k' := by simp [Matrix.mul_apply]
      _ = ((Q_tildeᵀ * A ^ j'.1) * Ω) s k' := by rw [Matrix.mul_assoc]
      _ = (((lam ^ j'.1) • Q_tildeᵀ) * Ω) s k' := by rw [hpow]
      _ = lam ^ j'.1 * (Q_tildeᵀ * Ω) s k' := by simp [Matrix.smul_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc Q_tilde Q_tildeᵀ Ω, Matrix.mul_apply, Matrix.mul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hcol]
  simp only [Matrix.of_apply]
  ring

/-- Under symmetry `Aᵀ = A` and `A * Q_tilde = lam • Q_tilde`, for any `1 ≤ ℓ`, the range of
`Q_tilde * Q_tildeᵀ * blockKrylovMatrix A Ω ℓ` equals the range of `Q_tilde * Q_tildeᵀ * Ω`.
-/
theorem range_eigenspaceProj_mul_blockKrylovMatrix {n r b ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Q_tilde : Matrix (Fin n) (Fin r) ℝ} {lam : ℝ}
    (hAsym : Aᵀ = A) (hAQ : A * Q_tilde = lam • Q_tilde)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (hℓ : 1 ≤ ℓ) :
    LinearMap.range (Q_tilde * Q_tildeᵀ * blockKrylovMatrix A Ω ℓ).toEuclideanLin =
      LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin := by
  apply le_antisymm
  · rintro y ⟨w, rfl⟩
    let v : EuclideanSpace ℝ (Fin b) :=
      WithLp.toLp 2 fun k ↦ ∑ j : Fin ℓ, lam ^ j.1 * w.ofLp (j, k)
    refine ⟨v, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      eigenspaceProj_mul_blockKrylovMatrix_apply hAsym hAQ, v, WithLp.ofLp_toLp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rintro y ⟨v, rfl⟩
    let j0 : Fin ℓ := ⟨0, hℓ⟩
    let w : EuclideanSpace ℝ (Fin ℓ × Fin b) :=
      WithLp.toLp 2 fun p ↦ if p.1 = j0 then v.ofLp p.2 else 0
    refine ⟨w, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      eigenspaceProj_mul_blockKrylovMatrix_apply hAsym hAQ, w, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single j0]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [j0]
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hj]
    · intro hj0; exact False.elim (hj0 (Finset.mem_univ j0))

private lemma toEuclideanLin_mul_apply {α β γ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul]
  rfl

/-- For symmetric `A` and orthonormal eigenspace basis `Q_tilde` (`Q_tildeᵀ * Q_tilde = 1`,
`A * Q_tilde = lam • Q_tilde`), for any `Ω : Matrix (Fin n) (Fin b) ℝ` and `1 ≤ ℓ`,
`finrank (range Q_tilde ⊓ blockKrylovSubspace A Ω ℓ) ≤`
`finrank (range (Q_tilde * Q_tildeᵀ * Ω)) ≤ b`.
-/
theorem finrank_inf_blockKrylovSubspace_le {n r b ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Q_tilde : Matrix (Fin n) (Fin r) ℝ} {lam : ℝ}
    (hAsym : Aᵀ = A) (hQ : Q_tildeᵀ * Q_tilde = 1) (hAQ : A * Q_tilde = lam • Q_tilde)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (hℓ : 1 ≤ ℓ) :
    Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
        blockKrylovSubspace A Ω ℓ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
        Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) ∧
      Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) ≤ b := by
  have hsub : LinearMap.range Q_tilde.toEuclideanLin ⊓ blockKrylovSubspace A Ω ℓ ≤
      LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin := by
    have hmap : Submodule.map (Q_tilde * Q_tildeᵀ).toEuclideanLin (blockKrylovSubspace A Ω ℓ) ≤
        LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin := by
      rw [← range_eigenspaceProj_mul_blockKrylovMatrix hAsym hAQ Ω hℓ,
        blockKrylovSubspace_eq_iSup_range, Submodule.map_iSup, iSup_le_iff]
      rintro j _ ⟨_, ⟨v, rfl⟩, rfl⟩
      let w : EuclideanSpace ℝ (Fin ℓ × Fin b) :=
        WithLp.toLp 2 fun jk ↦ if jk.1 = j then v.ofLp jk.2 else 0
      refine ⟨w, ?_⟩
      rw [toEuclideanLin_mul_apply]
      congr 1
      apply WithLp.ofLp_injective 2
      ext i
      change (blockKrylovMatrix A Ω ℓ *ᵥ w.ofLp) i = ((A ^ j.1 * Ω) *ᵥ v.ofLp) i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockKrylovMatrix_apply, mul_ite, w]
    rintro y ⟨⟨c, rfl⟩, hyK⟩
    have hproj : (Q_tilde * Q_tildeᵀ).toEuclideanLin (Q_tilde.toEuclideanLin c) =
        Q_tilde.toEuclideanLin c := by
      calc (Q_tilde * Q_tildeᵀ).toEuclideanLin (Q_tilde.toEuclideanLin c)
          = ((Q_tilde * Q_tildeᵀ) * Q_tilde).toEuclideanLin c :=
              (toEuclideanLin_mul_apply (Q_tilde * Q_tildeᵀ) Q_tilde c).symm
        _ = (Q_tilde * (Q_tildeᵀ * Q_tilde)).toEuclideanLin c := by rw [Matrix.mul_assoc]
        _ = Q_tilde.toEuclideanLin c := by rw [hQ, Matrix.mul_one]
    rw [← hproj]
    exact hmap (Submodule.mem_map_of_mem hyK)
  refine ⟨Submodule.finrank_mono hsub, ?_⟩
  calc Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin)
      ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin b)) := LinearMap.finrank_range_le _
    _ = b := finrank_euclideanSpace_fin

/-- If an eigenvalue `lam` has eigenspace dimension `r > b` (witnessed by orthonormal
`Q_tilde : Matrix (Fin n) (Fin r) ℝ`), then for every `ℓ ≥ 1` and initial block
`Ω : Matrix (Fin n) (Fin b) ℝ`, `blockKrylovSubspace A Ω ℓ` cannot contain `range Q_tilde`. -/
theorem not_range_le_blockKrylovSubspace_of_lt {n r b ℓ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {Q_tilde : Matrix (Fin n) (Fin r) ℝ} {lam : ℝ}
    (hAsym : Aᵀ = A) (hQ : Q_tildeᵀ * Q_tilde = 1) (hAQ : A * Q_tilde = lam • Q_tilde)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (hℓ : 1 ≤ ℓ) (hbr : b < r) :
    ¬ (LinearMap.range Q_tilde.toEuclideanLin ≤ blockKrylovSubspace A Ω ℓ) := by
  intro hle
  have hinj : Function.Injective Q_tilde.toEuclideanLin := by
    intro x y hxy
    have hleft : ∀ z : EuclideanSpace ℝ (Fin r),
        Q_tildeᵀ.toEuclideanLin (Q_tilde.toEuclideanLin z) = z := fun z ↦ by
      rw [← toEuclideanLin_mul_apply, hQ]
      simp
    simpa only [hleft x, hleft y] using congrArg Q_tildeᵀ.toEuclideanLin hxy
  have hfin_Q : Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin) = r := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hbd := finrank_inf_blockKrylovSubspace_le hAsym hQ hAQ Ω hℓ
  have hle_b : r ≤ b := by
    rw [← hfin_Q, ← inf_of_le_left hle]
    exact hbd.1.trans hbd.2
  omega

/-- When `ℓ = 1`, `blockKrylovSubspace A Ω 1` coincides with `LinearMap.range Ω.toEuclideanLin`.
-/
theorem blockKrylovSubspace_one {n b : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) :
    blockKrylovSubspace A Ω 1 = LinearMap.range Ω.toEuclideanLin := by
  rw [blockKrylovSubspace_eq_iSup_range]
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le 0 ?_)
  · fin_cases j; simp [pow_zero, Matrix.one_mul]
  · simp [pow_zero, Matrix.one_mul]

/-- Concrete `Fin 2` witness with `ℓ = 1`, `r = 1`, `b = 1` demonstrating strict inequality
`finrank (range Q_tilde ∩ range Ω) = 0 < 1 = finrank (range (Q_tilde * Q_tildeᵀ * Ω))`
(and identically for `blockKrylovSubspace A Ω 1`). -/
theorem exists_finrank_inf_lt_finrank_proj_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q_tilde : Matrix (Fin 2) (Fin 1) ℝ)
      (Ω : Matrix (Fin 2) (Fin 1) ℝ) (lam : ℝ),
      Aᵀ = A ∧ Q_tildeᵀ * Q_tilde = 1 ∧ A * Q_tilde = lam • Q_tilde ∧
        Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
          LinearMap.range Ω.toEuclideanLin : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 0 ∧
        Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
          blockKrylovSubspace A Ω 1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 0 ∧
        Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) = 1 ∧
        Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
          LinearMap.range Ω.toEuclideanLin : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) <
          Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Q_tilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hAsym : Aᵀ = A := by simp [A]
  have hQ : Q_tildeᵀ * Q_tilde = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Q_tilde, Matrix.mul_apply]
  have hAQ : A * Q_tilde = (1 : ℝ) • Q_tilde := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q_tilde, Matrix.mul_apply]
  have hinf : LinearMap.range Q_tilde.toEuclideanLin ⊓ blockKrylovSubspace A Ω 1 = ⊥ := by
    rw [blockKrylovSubspace_one A Ω, eq_bot_iff]
    rintro y ⟨⟨c, hc⟩, ⟨w, hw⟩⟩
    have hc1 : 0 = y.ofLp 1 := by
      simpa [Q_tilde, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hc) 1
    have hw0 : w.ofLp 0 = y.ofLp 0 := by
      simpa [Ω, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hw) 0
    have hw1 : w.ofLp 0 = y.ofLp 1 := by
      simpa [Ω, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hw) 1
    have hy1 : y.ofLp 1 = 0 := hc1.symm
    have hy0 : y.ofLp 0 = 0 := by rw [← hw0, hw1, hy1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> assumption
  have hfin0_K : Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
      blockKrylovSubspace A Ω 1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [hinf, finrank_bot]
  have hfin0_Ω : Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
      LinearMap.range Ω.toEuclideanLin : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [← blockKrylovSubspace_one A Ω]
    exact hfin0_K
  have hproj_eq : Q_tilde * Q_tildeᵀ * Ω = Q_tilde := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q_tilde, Ω, Matrix.mul_apply]
  have hinj_Q : Function.Injective Q_tilde.toEuclideanLin := by
    intro x y hxy
    have h0 : x.ofLp 0 = y.ofLp 0 := by
      simpa [Q_tilde, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hxy) 0
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    exact h0
  have hfin1 : Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) = 1 := by
    rw [hproj_eq, LinearMap.finrank_range_of_inj hinj_Q, finrank_euclideanSpace_fin]
  exact ⟨A, Q_tilde, Ω, 1, hAsym, hQ, hAQ, hfin0_Ω, hfin0_K, hfin1, by omega⟩

/-- Concrete `Fin 3` witness with `ℓ = 1`, `r = 2 > b = 1` (eigenspace multiplicity strictly
exceeding block size) demonstrating strict inequality
`finrank (range Q_tilde ∩ blockKrylovSubspace A Ω 1) = 0 < 1 =`
`finrank (range (Q_tilde * Q_tildeᵀ * Ω))`.
-/
theorem exists_finrank_inf_lt_finrank_proj_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Q_tilde : Matrix (Fin 3) (Fin 2) ℝ)
      (Ω : Matrix (Fin 3) (Fin 1) ℝ) (lam : ℝ),
      Aᵀ = A ∧ Q_tildeᵀ * Q_tilde = 1 ∧ A * Q_tilde = lam • Q_tilde ∧
        Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
          blockKrylovSubspace A Ω 1 : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 0 ∧
        Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) = 1 ∧
        Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
          blockKrylovSubspace A Ω 1 : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) <
          Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 2]
  let Q_tilde : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Ω : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 0 else 1
  have hAsym : Aᵀ = A := by simp [A]
  have hQ : Q_tildeᵀ * Q_tilde = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_tilde, Matrix.mul_apply, Fin.sum_univ_three]
  have hAQ : A * Q_tilde = (1 : ℝ) • Q_tilde := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Q_tilde, Matrix.mul_apply, Fin.sum_univ_three]
  have hinf : LinearMap.range Q_tilde.toEuclideanLin ⊓ blockKrylovSubspace A Ω 1 = ⊥ := by
    rw [blockKrylovSubspace_one A Ω, eq_bot_iff]
    rintro y ⟨⟨c, hc⟩, ⟨w, hw⟩⟩
    have hc2 : 0 = y.ofLp 2 := by
      simpa [Q_tilde, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrFun (congrArg WithLp.ofLp hc) 2
    have hw0 : w.ofLp 0 = y.ofLp 0 := by
      simpa [Ω, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hw) 0
    have hw1 : 0 = y.ofLp 1 := by
      simpa [Ω, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hw) 1
    have hw2 : w.ofLp 0 = y.ofLp 2 := by
      simpa [Ω, Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hw) 2
    have hy2 : y.ofLp 2 = 0 := hc2.symm
    have hy0 : y.ofLp 0 = 0 := by rw [← hw0, hw2, hy2]
    have hy1 : y.ofLp 1 = 0 := hw1.symm
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> assumption
  have hfin0 : Module.finrank ℝ (LinearMap.range Q_tilde.toEuclideanLin ⊓
      blockKrylovSubspace A Ω 1 : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [hinf, finrank_bot]
  have hproj_eq : Q_tilde * Q_tildeᵀ * Ω =
      Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_tilde, Ω, Matrix.mul_apply, Fin.sum_univ_three]
  have hinj_proj : Function.Injective (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin := by
    intro x y hxy
    rw [hproj_eq] at hxy
    have h0 : x.ofLp 0 = y.ofLp 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (congrArg WithLp.ofLp hxy) 0
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    exact h0
  have hfin1 : Module.finrank ℝ (LinearMap.range (Q_tilde * Q_tildeᵀ * Ω).toEuclideanLin) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj_proj, finrank_euclideanSpace_fin]
  exact ⟨A, Q_tilde, Ω, 1, hAsym, hQ, hAQ, hfin0, hfin1, by omega⟩

end MultiplicityImpossibility

end Papers.arxiv_2507_10144
