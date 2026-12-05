module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05703.LanczosKrylov

/-!
# Golub–Kahan Projected Residuals, Least-Squares Reductions, and Witnesses

Projected residual reductions and concrete witnesses for Section 2.2 ("Matrix-free sampling") of
Daniela Calvetti and Erkki Somersalo, *"Subspace Splitting Fast Sampling from Gaussian Posterior
Distributions of Linear Inverse Problems"* (`arXiv:2502.05703v1`):

1. **Adjoint and normal residual reductions**: `stackLastRow`, `adjointReducedMatrix`,
   `normalReducedMatrix`, residual operator expansions, Pythagorean squared-norm identities, and
   `(l + 1) × l` stacked least-squares `Matrix.IsLeastSquaresSol` equivalences.
2. **Witnesses**: `3 × 4` non-breakdown realization (`l = 2`) and `¬ IsPaperGolubKahan`
   counterexample.

## Main declarations

* `Papers.«arxiv-2502.05703».{stackLastRow, adjointReducedMatrix, normalReducedMatrix}` and
  `IsPaperGolubKahan.{transpose_A_mulVec_adjointApprox, adjoint_operator_mulVec,
  norm_sq_adjoint_residual, norm_sq_adjoint_residual_eq_reduced, adjoint_residual_minimizer_iff,
  adjoint_residual_isLeastSquaresSol_iff, mulVec_normalApprox, normal_operator_mulVec,
  transpose_A_mulVec_rhs, norm_sq_normal_residual, norm_sq_normal_residual_eq_reduced,
  normal_residual_minimizer_iff, normal_residual_isLeastSquaresSol_iff}`
* `Papers.«arxiv-2502.05703».{exists_lanczos_nonbreakdown_and_leastSquares_fin_three_four,
  exists_not_isPaperGolubKahan}`

## Source correspondence

Corresponds to `FastGaussianSampler.tex` (`arXiv:2502.05703v1`),
Section 2.2 ("Matrix-free sampling", projected residual reductions):
* Residual reductions (`z = U_l ξ`, `x_l = V_l ζ`): `transpose_A_mulVec_adjointApprox`,
  `adjoint_operator_mulVec`, `norm_sq_adjoint_residual`, `norm_sq_adjoint_residual_eq_reduced`,
  `adjoint_residual_isLeastSquaresSol_iff`, `mulVec_normalApprox`, `normal_operator_mulVec`,
  `transpose_A_mulVec_rhs`, `norm_sq_normal_residual`, `norm_sq_normal_residual_eq_reduced`,
  `normal_residual_isLeastSquaresSol_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05703

open Finset Matrix

private lemma norm_toLp_sq {k : ℕ} (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-! ### 1. Projected residuals and `(l + 1) × l` least-squares reductions -/

section ResidualReductions

/-- Stack a square `l × l` matrix `S` above an `l`-element row with entry `γ` at column
`⟨l - 1, _⟩` (when `0 < l`) and `0` elsewhere, forming an `(l + 1) × l` matrix. -/
def stackLastRow {l : ℕ} (S : Matrix (Fin l) (Fin l) ℝ) (γ : ℝ) :
    Matrix (Fin (l + 1)) (Fin l) ℝ :=
  (Matrix.fromRows S (Matrix.of fun (_ : Fin 1) (j : Fin l) ↦
    if (j : ℕ) + 1 = l then γ else 0)).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `stackLastRow`. -/
theorem stackLastRow_def {l : ℕ} (S : Matrix (Fin l) (Fin l) ℝ) (γ : ℝ) :
    stackLastRow S γ = (Matrix.fromRows S (Matrix.of fun (_ : Fin 1) (j : Fin l) ↦
      if (j : ℕ) + 1 = l then γ else 0)).submatrix finSumFinEquiv.symm id := rfl

@[simp, grind =] theorem stackLastRow_apply_castSucc {l : ℕ} (S : Matrix (Fin l) (Fin l) ℝ)
    (γ : ℝ) (r j : Fin l) : stackLastRow S γ r.castSucc j = S r j := by
  have hfin : finSumFinEquiv (Sum.inl r) = r.castSucc := by ext; simp [finSumFinEquiv]
  rw [stackLastRow, Matrix.submatrix_apply, id_eq, ← hfin, Equiv.symm_apply_apply]; rfl

@[simp, grind =] theorem stackLastRow_apply_last {l : ℕ} (S : Matrix (Fin l) (Fin l) ℝ)
    (γ : ℝ) (j : Fin l) :
    stackLastRow S γ (Fin.last l) j = if (j : ℕ) + 1 = l then γ else 0 := by
  have hfin : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last l := by ext; simp [finSumFinEquiv]
  rw [stackLastRow, Matrix.submatrix_apply, id_eq, ← hfin, Equiv.symm_apply_apply]; rfl

/-- Top `l` coordinates of `stackLastRow S γ *ᵥ ξ` equal `S *ᵥ ξ`. -/
theorem stackLastRow_mulVec_castSucc {l : ℕ} (S : Matrix (Fin l) (Fin l) ℝ) (γ : ℝ)
    (ξ : Fin l → ℝ) (r : Fin l) : (stackLastRow S γ *ᵥ ξ) r.castSucc = (S *ᵥ ξ) r := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [stackLastRow_apply_castSucc]

/-- Bottom coordinate of `stackLastRow S γ *ᵥ ξ` when `0 < l` equals `γ * ξ ⟨l - 1, _⟩`. -/
theorem stackLastRow_mulVec_last {l : ℕ} (hl : 0 < l) (S : Matrix (Fin l) (Fin l) ℝ) (γ : ℝ)
    (ξ : Fin l → ℝ) :
    (stackLastRow S γ *ᵥ ξ) (Fin.last l) = γ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ := by
  let idx : Fin l := ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single idx]
  · rw [stackLastRow_apply_last, ite_eq_left (by dsimp [idx]; omega)]
  · intro j _ hj; rw [stackLastRow_apply_last, ite_eq_right
      (fun h ↦ hj (Fin.ext (by dsimp [idx]; omega))), zero_mul]
  · intro hc; exact absurd (Finset.mem_univ idx) hc

/-- Squared Euclidean norm identity for `stackLastRow S γ *ᵥ ξ - c₀ • e₁`. -/
theorem norm_sq_stackLastRow_toEuclideanLin_sub {l : ℕ} (hl : 0 < l)
    (S : Matrix (Fin l) (Fin l) ℝ) (γ c₀ : ℝ) (ξ : Fin l → ℝ) :
    ‖(stackLastRow S γ).toEuclideanLin (WithLp.toLp 2 ξ) - c₀ • EuclideanSpace.single 0 1‖ ^ 2 =
      ‖WithLp.toLp 2 (S *ᵥ ξ - c₀ • Pi.single ⟨0, hl⟩ 1)‖ ^ 2 +
        (γ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      stackLastRow_mulVec_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq]
    by_cases hr : r = ⟨0, hl⟩
    · subst hr; have h0 : (⟨0, hl⟩ : Fin l).castSucc = 0 := Fin.ext rfl
      simp [EuclideanSpace.single, h0, abs_mul_abs_self]
    · have hne : r.castSucc ≠ (0 : Fin (l + 1)) :=
        fun e ↦ hr (Fin.ext (by simpa using congrArg Fin.val e))
      simp [EuclideanSpace.single, hr, hne, abs_mul_abs_self]
  · have hlast : (0 : Fin (l + 1)) ≠ Fin.last l := (Fin.castSucc_lt_last (⟨0, hl⟩ : Fin l)).ne
    simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      stackLastRow_mulVec_last hl, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_eq_of_ne hlast.symm, smul_zero, sub_zero, Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- The `(l + 1) × l` stacked matrix for the reduced adjoint least-squares problem (`0 < l`). -/
def adjointReducedMatrix {l : ℕ} (hl : 0 < l) (α : Fin l → ℝ) (β : Fin (l - 1) → ℝ)
    (βNext μ : ℝ) : Matrix (Fin (l + 1)) (Fin l) ℝ :=
  stackLastRow (Matrix.lowerBidiag α β * (Matrix.lowerBidiag α β)ᵀ + μ • 1)
    (βNext * α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩)

/-- Definitional expansion of `adjointReducedMatrix`. -/
theorem adjointReducedMatrix_def {l : ℕ} (hl : 0 < l) (α : Fin l → ℝ) (β : Fin (l - 1) → ℝ)
    (βNext μ : ℝ) : adjointReducedMatrix hl α β βNext μ =
      stackLastRow (Matrix.lowerBidiag α β * (Matrix.lowerBidiag α β)ᵀ + μ • 1)
        (βNext * α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) := rfl

/-- Factorization
`adjointReducedMatrix = rectLowerBidiag * lowerBidiagᵀ + stackLastRow (μ • 1) 0`. -/
theorem adjointReducedMatrix_eq_rectLowerBidiag_mul {l : ℕ} (hl : 0 < l) (α : Fin l → ℝ)
    (β : Fin (l - 1) → ℝ) (βNext μ : ℝ) :
    adjointReducedMatrix hl α β βNext μ =
      rectLowerBidiag α β βNext * (Matrix.lowerBidiag α β)ᵀ + stackLastRow (μ • 1) 0 := by
  ext i j; rw [Matrix.add_apply, Matrix.mul_apply]
  cases i using Fin.lastCases with
  | last =>
    simp only [adjointReducedMatrix_def, stackLastRow_apply_last, ite_self, add_zero]
    by_cases hj : j = ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩
    · subst hj
      rw [ite_eq_left (by dsimp; omega), Finset.sum_eq_single ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩]
      · rw [rectLowerBidiag_apply_last α β βNext hl, Matrix.transpose_apply,
          Matrix.lowerBidiag_apply_self]
      · intro k _ hk; rw [rectLowerBidiag_apply_last_of_ne α β βNext
          (fun h ↦ hk (Fin.ext (by dsimp; omega))), zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp; omega))), Finset.sum_eq_zero]; intro k _
      by_cases hk : (k : ℕ) + 1 = l
      · have hjlt := j.isLt
        have hkj : k = ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ := Fin.ext (by dsimp; omega)
        subst hkj; rw [Matrix.transpose_apply, Matrix.lowerBidiag_apply_ne α β
          ⟨fun e ↦ hj (Fin.ext e), by dsimp; omega⟩, mul_zero]
      · rw [rectLowerBidiag_apply_last_of_ne α β βNext hk, zero_mul]
  | cast r =>
    rw [adjointReducedMatrix_def, stackLastRow_apply_castSucc, stackLastRow_apply_castSucc,
      Matrix.add_apply, Matrix.mul_apply]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [← rectLowerBidiag_submatrix_castSucc α β βNext, Matrix.submatrix_apply, id_eq]

/-- The `(l + 1) × l` stacked matrix for the reduced normal-equation least-squares problem. -/
def normalReducedMatrix {l : ℕ} (α : Fin l → ℝ) (β : Fin (l - 1) → ℝ) (βNext αNext μ : ℝ) :
    Matrix (Fin (l + 1)) (Fin l) ℝ :=
  stackLastRow ((rectLowerBidiag α β βNext)ᵀ * rectLowerBidiag α β βNext + μ • 1) (αNext * βNext)

/-- Definitional expansion of `normalReducedMatrix`. -/
theorem normalReducedMatrix_def {l : ℕ} (α : Fin l → ℝ) (β : Fin (l - 1) → ℝ) (βNext αNext μ : ℝ) :
    normalReducedMatrix α β βNext αNext μ =
      stackLastRow ((rectLowerBidiag α β βNext)ᵀ * rectLowerBidiag α β βNext + μ • 1)
        (αNext * βNext) := rfl

namespace IsPaperGolubKahan

variable {m n l : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {Uplus : Matrix (Fin m) (Fin (l + 1)) ℝ} {V : Matrix (Fin n) (Fin l) ℝ}
  {α : Fin l → ℝ} {β₁ : ℝ} {β : Fin (l - 1) → ℝ} {βNext αNext : ℝ} {vNext : Fin n → ℝ}

private lemma norm_sq_Uplus_mulVec_snoc (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext)
    (w : Fin l → ℝ) (c : ℝ) :
    ‖WithLp.toLp 2 ((Uplus.submatrix id Fin.castSucc) *ᵥ w + c • Uplus.col (Fin.last l))‖ ^ 2 =
      ‖WithLp.toLp 2 w‖ ^ 2 + c ^ 2 := by
  let y : Fin (l + 1) → ℝ := Fin.snoc w c
  have hy : Uplus *ᵥ y = (Uplus.submatrix id Fin.castSucc) *ᵥ w + c • Uplus.col (Fin.last l) := by
    ext i; simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply,
      submatrix_apply, id_eq, Fin.sum_univ_castSucc, y, Fin.snoc_castSucc, Fin.snoc_last]; ring
  rw [← hy, norm_toLp_sq, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    h.transpose_Uplus_mul_self, one_mulVec, norm_toLp_sq, dotProduct, Fin.sum_univ_castSucc]
  simp only [y, Fin.snoc_castSucc, Fin.snoc_last, dotProduct, sq]

private lemma norm_sq_V_mulVec_add_smul_vNext
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext)
    (w : Fin l → ℝ) (c : ℝ) (hc : αNext = 0 → c = 0) :
    ‖WithLp.toLp 2 (V *ᵥ w + c • vNext)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 + c ^ 2 := by
  rcases h.alphaNext_eq_zero_or_dotProduct_vNext with h0 | hv1
  · rw [hc h0, zero_smul, add_zero, zero_pow two_ne_zero, add_zero, norm_toLp_sq, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, h.transpose_V_mul_self, one_mulVec, norm_toLp_sq]
  · have horth : (V *ᵥ w) ⬝ᵥ vNext = 0 := by rw [dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, h.transpose_V_mulVec_vNext, zero_dotProduct]
    have hself : (V *ᵥ w) ⬝ᵥ (V *ᵥ w) = ‖WithLp.toLp 2 w‖ ^ 2 := by rw [dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, h.transpose_V_mul_self, one_mulVec, norm_toLp_sq]
    rw [norm_toLp_sq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, horth, dotProduct_comm vNext (V *ᵥ w), horth, hv1, hself]; ring

private lemma isLeastSquaresSol_iff_of_norm_sq_eq {l p : ℕ}
    (f : (Fin l → ℝ) → EuclideanSpace ℝ (Fin p))
    (M : Matrix (Fin (l + 1)) (Fin l) ℝ) (rhs : EuclideanSpace ℝ (Fin (l + 1)))
    (hsq : ∀ η : Fin l → ℝ, ‖f η‖ ^ 2 = ‖M.toEuclideanLin (WithLp.toLp 2 η) - rhs‖ ^ 2)
    (ξ : Fin l → ℝ) :
    (∀ η : Fin l → ℝ, ‖f ξ‖ ≤ ‖f η‖) ↔ M.IsLeastSquaresSol rhs (WithLp.toLp 2 ξ) := by
  rw [Matrix.isLeastSquaresSol_iff]; refine ⟨fun hmin η ↦ ?_, fun hmin η ↦ ?_⟩
  · have h1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin η.ofLp)
    rw [hsq ξ, hsq η.ofLp] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using h1)
  · have h1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin (WithLp.toLp 2 η))
    rw [← hsq ξ, ← hsq η] at h1; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

private lemma norm_toEuclideanLin_mul_sub {p q l : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (U : Matrix (Fin q) (Fin l) ℝ) (rhs : Fin p → ℝ) (η : EuclideanSpace ℝ (Fin l)) :
    ‖(M * U).toEuclideanLin η - WithLp.toLp 2 rhs‖ =
      ‖WithLp.toLp 2 (M *ᵥ (U *ᵥ η.ofLp) - rhs)‖ := by
  congr 1; ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec]

/-- **Adjoint projected step**: for `z = U_l *ᵥ ξ`, `Aᵀ *ᵥ z = V *ᵥ (C_lᵀ *ᵥ ξ)` where
`U_l = Uplus.submatrix id Fin.castSucc` and `C_l = lowerBidiag α β`. -/
theorem transpose_A_mulVec_adjointApprox
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (ξ : Fin l → ℝ) :
    Aᵀ *ᵥ ((Uplus.submatrix id Fin.castSucc) *ᵥ ξ) = V *ᵥ ((Matrix.lowerBidiag α β)ᵀ *ᵥ ξ) := by
  rw [mulVec_mulVec, h.isGolubKahanBidiag.transpose_A_mul_U, ← mulVec_mulVec]

/-- **Adjoint residual operator expansion**: for `0 < l` and `z = U_l *ᵥ ξ`,
`(A * Aᵀ + μ • 1) *ᵥ z = U_l *ᵥ ((C_l * C_lᵀ + μ • 1) *ᵥ ξ) +`
`(βNext * α_{l-1} * ξ_{l-1}) • u_{l+1}`. -/
theorem adjoint_operator_mulVec (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ξ : Fin l → ℝ) :
    (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        ((Uplus.submatrix id Fin.castSucc) *ᵥ ξ) =
      (Uplus.submatrix id Fin.castSucc) *ᵥ
          ((Matrix.lowerBidiag α β * (Matrix.lowerBidiag α β)ᵀ + μ • 1) *ᵥ ξ) +
        (βNext * α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) •
          Uplus.col (Fin.last l) := by
  let U := Uplus.submatrix id Fin.castSucc; let C := Matrix.lowerBidiag α β
  have hAAt : (A * Aᵀ) *ᵥ (U *ᵥ ξ) = U *ᵥ ((C * Cᵀ) *ᵥ ξ) +
      (βNext * α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) •
        Uplus.col (Fin.last l) := by
    rw [← mulVec_mulVec, h.transpose_A_mulVec_adjointApprox ξ, mulVec_mulVec, h.mul_V_eq,
      ← mulVec_mulVec]
    have hC_last : (Cᵀ *ᵥ ξ) ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ =
        α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ := by
      rw [mulVec, dotProduct, Finset.sum_eq_single ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩]
      · simp [C]
      · intro j _ hj; dsimp only [C]; rw [Matrix.transpose_apply, Matrix.lowerBidiag_apply_ne α β
          ⟨fun e ↦ hj (Fin.ext e), by dsimp; omega⟩, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hlast : (rectLowerBidiag α β βNext *ᵥ (Cᵀ *ᵥ ξ)) (Fin.last l) = βNext *
        α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ := by
      rw [rectLowerBidiag_mulVec_last hl, hC_last]; ring
    ext i; simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, U, submatrix_apply, id_eq, col_apply]
    change _ + Uplus i (Fin.last l) * (rectLowerBidiag α β βNext *ᵥ (Cᵀ *ᵥ ξ)) (Fin.last l) = _
    rw [hlast, mul_comm (Uplus i (Fin.last l))]; refine congrArg (· + _) (Finset.sum_congr rfl ?_)
    intro r _; change _ * (rectLowerBidiag α β βNext *ᵥ (Cᵀ *ᵥ ξ)) r.castSucc = _
    rw [rectLowerBidiag_mulVec_castSucc, mulVec_mulVec]; rfl
  rw [add_mulVec, smul_mulVec, one_mulVec, hAAt, add_mulVec, smul_mulVec, one_mulVec,
    mulVec_add, mulVec_smul]; module

/-- **Pythagorean squared-norm identity for the adjoint residual**: for `0 < l` and `z = U_l *ᵥ ξ`,
`‖(A * Aᵀ + μ • 1) *ᵥ z - b‖² =
  ‖(C_l * C_lᵀ + μ • 1) *ᵥ ξ - β₁ • e₁‖² + (βNext * α_{l-1} * ξ_{l-1})²`. -/
theorem norm_sq_adjoint_residual (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ξ : Fin l → ℝ) :
    ‖WithLp.toLp 2 ((A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        ((Uplus.submatrix id Fin.castSucc) *ᵥ ξ) - b)‖ ^ 2 =
      ‖WithLp.toLp 2 ((Matrix.lowerBidiag α β * (Matrix.lowerBidiag α β)ᵀ + μ • 1) *ᵥ ξ -
        β₁ • Pi.single ⟨0, hl⟩ 1)‖ ^ 2 +
        (βNext * α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) ^ 2 := by
  have hb : b = (Uplus.submatrix id Fin.castSucc) *ᵥ (β₁ • Pi.single ⟨0, hl⟩ 1) := by
    rw [mulVec_smul, mulVec_single_one, ← h.smul_col_zero]; congr 1
  rw [show (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
      ((Uplus.submatrix id Fin.castSucc) *ᵥ ξ) - b = (Uplus.submatrix id Fin.castSucc) *ᵥ
      ((Matrix.lowerBidiag α β * (Matrix.lowerBidiag α β)ᵀ + μ • 1) *ᵥ ξ -
        β₁ • Pi.single ⟨0, hl⟩ 1) +
      (βNext * α ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) •
        Uplus.col (Fin.last l) from by rw [h.adjoint_operator_mulVec hl μ ξ, hb, mulVec_sub]; abel]
  exact norm_sq_Uplus_mulVec_snoc h _ _

/-- Exact equality between the adjoint residual norm squared and the `(l + 1) × l` stacked
least-squares norm squared. -/
theorem norm_sq_adjoint_residual_eq_reduced (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ξ : Fin l → ℝ) :
    ‖WithLp.toLp 2 ((A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
        ((Uplus.submatrix id Fin.castSucc) *ᵥ ξ) - b)‖ ^ 2 =
      ‖(adjointReducedMatrix hl α β βNext μ).toEuclideanLin (WithLp.toLp 2 ξ) -
        β₁ • EuclideanSpace.single 0 1‖ ^ 2 := by
  rw [h.norm_sq_adjoint_residual hl μ ξ, adjointReducedMatrix_def,
    norm_sq_stackLastRow_toEuclideanLin_sub hl]

/-- Minimizing the adjoint residual over `z = U_l *ᵥ ξ` is equivalent to solving the
`(l + 1) × l` least-squares problem for `adjointReducedMatrix`. -/
theorem adjoint_residual_minimizer_iff (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ξ : Fin l → ℝ) :
    (∀ η : Fin l → ℝ,
      ‖WithLp.toLp 2 ((A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
          ((Uplus.submatrix id Fin.castSucc) *ᵥ ξ) - b)‖ ≤
        ‖WithLp.toLp 2 ((A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
          ((Uplus.submatrix id Fin.castSucc) *ᵥ η) - b)‖) ↔
      (adjointReducedMatrix hl α β βNext μ).IsLeastSquaresSol
        (β₁ • EuclideanSpace.single 0 1) (WithLp.toLp 2 ξ) :=
  isLeastSquaresSol_iff_of_norm_sq_eq _ _ _ (h.norm_sq_adjoint_residual_eq_reduced hl μ) ξ

/-- Equivalence between `Matrix.IsLeastSquaresSol` for `((A * Aᵀ + μ • 1) * U_l)` and
`Matrix.IsLeastSquaresSol` for the `(l + 1) × l` matrix `adjointReducedMatrix`. -/
theorem adjoint_residual_isLeastSquaresSol_iff (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ξ : Fin l → ℝ) :
    ((A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *
        (Uplus.submatrix id Fin.castSucc)).IsLeastSquaresSol
        (WithLp.toLp 2 b) (WithLp.toLp 2 ξ) ↔
      (adjointReducedMatrix hl α β βNext μ).IsLeastSquaresSol
        (β₁ • EuclideanSpace.single 0 1) (WithLp.toLp 2 ξ) := by
  rw [← h.adjoint_residual_minimizer_iff hl μ ξ, Matrix.isLeastSquaresSol_iff]
  simp only [norm_toEuclideanLin_mul_sub]
  exact ⟨fun hmin η ↦ hmin (WithLp.toLp 2 η), fun hmin η ↦ hmin η.ofLp⟩

/-- **Normal-equation projected forward image**: `A *ᵥ (V *ᵥ ζ) = Uplus *ᵥ (B_l *ᵥ ζ)`. -/
theorem mulVec_normalApprox
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (ζ : Fin l → ℝ) :
    A *ᵥ (V *ᵥ ζ) = Uplus *ᵥ (rectLowerBidiag α β βNext *ᵥ ζ) := by
  rw [mulVec_mulVec, h.mul_V_eq, ← mulVec_mulVec]

/-- **Normal-equation operator expansion**: for `0 < l` and `x_l = V *ᵥ ζ`,
`(Aᵀ * A + μ • 1) *ᵥ x_l = V *ᵥ ((B_lᵀ * B_l + μ • 1) *ᵥ ζ) + (αNext * βNext * ζ_{l-1}) • vNext`. -/
theorem normal_operator_mulVec (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ζ : Fin l → ℝ) :
    (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (V *ᵥ ζ) =
      V *ᵥ (((rectLowerBidiag α β βNext)ᵀ * rectLowerBidiag α β βNext + μ • 1) *ᵥ ζ) +
        (αNext * βNext * ζ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) • vNext := by
  let B := rectLowerBidiag α β βNext
  have hAtA : (Aᵀ * A) *ᵥ (V *ᵥ ζ) =
      V *ᵥ ((Bᵀ * B) *ᵥ ζ) + (αNext * βNext * ζ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) • vNext := by
    rw [← mulVec_mulVec, h.mulVec_normalApprox ζ, mulVec_mulVec, h.transpose_A_mul_Uplus_eq,
      add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have hrem : (αNext • vecMulVec vNext (Pi.single (Fin.last l) 1)) *ᵥ (B *ᵥ ζ) =
        (αNext * βNext * ζ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) • vNext := by
      ext i; rw [smul_mulVec, Pi.smul_apply, Pi.smul_apply, mulVec, dotProduct,
        Finset.sum_eq_single (Fin.last l)]
      · rw [Matrix.vecMulVec_apply, Pi.single_eq_same, rectLowerBidiag_mulVec_last hl]
        simp only [smul_eq_mul]; ring
      · intro r _ hr; rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hr, mul_zero, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hrem]
  rw [add_mulVec, smul_mulVec, one_mulVec, hAtA, add_mulVec, smul_mulVec, one_mulVec,
    mulVec_add, mulVec_smul]; module

/-- Normal-equation right-hand side identity: `Aᵀ *ᵥ b = (α₀ * β₁) • V.col 0`. -/
theorem transpose_A_mulVec_rhs (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    Aᵀ *ᵥ b = (α ⟨0, hl⟩ * β₁) • V.col ⟨0, hl⟩ := by
  conv_lhs => rw [← h.smul_col_zero]
  rw [mulVec_smul, ← h.alpha_zero_smul_col_zero hl, smul_smul, mul_comm]

/-- **Pythagorean squared-norm identity for the normal-equation residual**: for `0 < l` and
`x_l = V *ᵥ ζ`,
`‖(Aᵀ * A + μ • 1) *ᵥ x_l - Aᵀ *ᵥ b‖² =
  ‖(B_lᵀ * B_l + μ • 1) *ᵥ ζ - (α₀ * β₁) • e₁‖² + (αNext * βNext * ζ_{l-1})²`. -/
theorem norm_sq_normal_residual (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ζ : Fin l → ℝ) :
    ‖WithLp.toLp 2 ((Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (V *ᵥ ζ) - Aᵀ *ᵥ b)‖ ^ 2 =
      ‖WithLp.toLp 2 (((rectLowerBidiag α β βNext)ᵀ * rectLowerBidiag α β βNext + μ • 1) *ᵥ ζ -
        (α ⟨0, hl⟩ * β₁) • Pi.single ⟨0, hl⟩ 1)‖ ^ 2 +
        (αNext * βNext * ζ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) ^ 2 := by
  have hrhs : Aᵀ *ᵥ b = V *ᵥ ((α ⟨0, hl⟩ * β₁) • Pi.single ⟨0, hl⟩ 1) := by
    rw [mulVec_smul, mulVec_single_one, h.transpose_A_mulVec_rhs hl]
  rw [show (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (V *ᵥ ζ) - Aᵀ *ᵥ b =
      V *ᵥ (((rectLowerBidiag α β βNext)ᵀ * rectLowerBidiag α β βNext + μ • 1) *ᵥ ζ -
        (α ⟨0, hl⟩ * β₁) • Pi.single ⟨0, hl⟩ 1) +
      (αNext * βNext * ζ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩) • vNext from by
    rw [h.normal_operator_mulVec hl μ ζ, hrhs, mulVec_sub]; abel]
  exact norm_sq_V_mulVec_add_smul_vNext h _ _ (fun h0 ↦ by simp [h0])

/-- Exact equality between the normal-equation residual norm squared and the `(l + 1) × l`
stacked least-squares norm squared. -/
theorem norm_sq_normal_residual_eq_reduced (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ζ : Fin l → ℝ) :
    ‖WithLp.toLp 2 ((Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (V *ᵥ ζ) - Aᵀ *ᵥ b)‖ ^ 2 =
      ‖(normalReducedMatrix α β βNext αNext μ).toEuclideanLin (WithLp.toLp 2 ζ) -
        (α ⟨0, hl⟩ * β₁) • EuclideanSpace.single 0 1‖ ^ 2 := by
  rw [h.norm_sq_normal_residual hl μ ζ, normalReducedMatrix_def,
    norm_sq_stackLastRow_toEuclideanLin_sub hl]

/-- Minimizing the normal-equation residual over `x_l = V *ᵥ ζ` is equivalent to solving the
`(l + 1) × l` least-squares problem for `normalReducedMatrix`. -/
theorem normal_residual_minimizer_iff (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ζ : Fin l → ℝ) :
    (∀ η : Fin l → ℝ,
      ‖WithLp.toLp 2 ((Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (V *ᵥ ζ) - Aᵀ *ᵥ b)‖ ≤
        ‖WithLp.toLp 2 ((Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (V *ᵥ η) -
          Aᵀ *ᵥ b)‖) ↔
      (normalReducedMatrix α β βNext αNext μ).IsLeastSquaresSol
        ((α ⟨0, hl⟩ * β₁) • EuclideanSpace.single 0 1) (WithLp.toLp 2 ζ) :=
  isLeastSquaresSol_iff_of_norm_sq_eq _ _ _ (h.norm_sq_normal_residual_eq_reduced hl μ) ζ

/-- Equivalence between `Matrix.IsLeastSquaresSol` for `((Aᵀ * A + μ • 1) * V)` and
`Matrix.IsLeastSquaresSol` for the `(l + 1) × l` matrix `normalReducedMatrix`. -/
theorem normal_residual_isLeastSquaresSol_iff (hl : 0 < l)
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) (μ : ℝ) (ζ : Fin l → ℝ) :
    ((Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) * V).IsLeastSquaresSol
        (WithLp.toLp 2 (Aᵀ *ᵥ b)) (WithLp.toLp 2 ζ) ↔
      (normalReducedMatrix α β βNext αNext μ).IsLeastSquaresSol
        ((α ⟨0, hl⟩ * β₁) • EuclideanSpace.single 0 1) (WithLp.toLp 2 ζ) := by
  rw [← h.normal_residual_minimizer_iff hl μ ζ, Matrix.isLeastSquaresSol_iff]
  simp only [norm_toEuclideanLin_mul_sub]
  exact ⟨fun hmin η ↦ hmin (WithLp.toLp 2 η), fun hmin η ↦ hmin η.ofLp⟩

end IsPaperGolubKahan

end ResidualReductions

/-! ### 2. Non-vacuity and separation witnesses -/

section Witnesses

private lemma norm_toLp_fin3 (x : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hsq :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2) : ‖WithLp.toLp 2 x‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (by rw [norm_toLp_sq, dotProduct, Fin.sum_univ_three]; linarith)

private lemma norm_toLp_fin4 (x : Fin 4 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hsq :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = r ^ 2) : ‖WithLp.toLp 2 x‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (by rw [norm_toLp_sq, dotProduct, Fin.sum_univ_four]; linarith)

/-- Non-vacuity witness: explicit `3 × 4` matrix `A` and nonzero vector `b : Fin 3 → ℝ` for which
2-step `lanczosState` runs without breakdown (`β₁, β₂, β₃ ≠ 0` and `α₁, α₂, α₃ ≠ 0`), proving
`IsPaperGolubKahan`, `Matrix.IsGolubKahanBidiag`, both Krylov subspace equalities, and both
`(2 + 1) × 2` residual norm identities. -/
theorem exists_lanczos_nonbreakdown_and_leastSquares_fin_three_four :
    ∃ (A : Matrix (Fin 3) (Fin 4) ℝ) (b : Fin 3 → ℝ),
      b ≠ 0 ∧ (∀ j < 2, lanczosAlpha A b j ≠ 0) ∧ (∀ j ≤ 2, lanczosBeta A b j ≠ 0) ∧
      lanczosAlpha A b 2 ≠ 0 ∧
      IsPaperGolubKahan A b (lanczosUMat A b 3) (lanczosVMat A b 2)
        (fun j : Fin 2 ↦ lanczosAlpha A b j) (lanczosBeta A b 0)
        (fun j : Fin 1 ↦ lanczosBeta A b ((j : ℕ) + 1))
        (lanczosBeta A b 2) (lanczosAlpha A b 2) (lanczosV A b 2) ∧
      Matrix.IsGolubKahanBidiag A b (lanczosUMat A b 2) (lanczosVMat A b 2)
        (fun j : Fin 2 ↦ lanczosAlpha A b j) (lanczosBeta A b 0)
        (fun j : Fin 1 ↦ lanczosBeta A b ((j : ℕ) + 1))
        (lanczosBeta A b 2) (lanczosU A b 2) ∧
      Submodule.span ℝ (Set.range (fun j : Fin 2 ↦ WithLp.toLp 2 ((lanczosUMat A b 2).col j))) =
        Module.End.krylovSubspace (A * Aᵀ).toEuclideanLin (WithLp.toLp 2 b) 2 ∧
      Submodule.span ℝ (Set.range (fun j : Fin 2 ↦ WithLp.toLp 2 ((lanczosVMat A b 2).col j))) =
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (WithLp.toLp 2 b)) 2 ∧
      (∀ (μ : ℝ) (ξ : Fin 2 → ℝ),
        ‖WithLp.toLp 2 ((A * Aᵀ + μ • 1) *ᵥ ((lanczosUMat A b 2) *ᵥ ξ) - b)‖ ^ 2 =
          ‖(adjointReducedMatrix (by decide : 0 < 2) (fun j : Fin 2 ↦ lanczosAlpha A b j)
            (fun j : Fin 1 ↦ lanczosBeta A b ((j : ℕ) + 1)) (lanczosBeta A b 2) μ).toEuclideanLin
              (WithLp.toLp 2 ξ) - lanczosBeta A b 0 • EuclideanSpace.single 0 1‖ ^ 2) ∧
      (∀ (μ : ℝ) (ζ : Fin 2 → ℝ),
        ‖WithLp.toLp 2 ((Aᵀ * A + μ • 1) *ᵥ ((lanczosVMat A b 2) *ᵥ ζ) - Aᵀ *ᵥ b)‖ ^ 2 =
          ‖(normalReducedMatrix (fun j : Fin 2 ↦ lanczosAlpha A b j)
            (fun j : Fin 1 ↦ lanczosBeta A b ((j : ℕ) + 1)) (lanczosBeta A b 2)
            (lanczosAlpha A b 2) μ).toEuclideanLin (WithLp.toLp 2 ζ) -
            (lanczosAlpha A b 0 * lanczosBeta A b 0) • EuclideanSpace.single 0 1‖ ^ 2) := by
  let A : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 | 1, 0 => 4 | 1, 1 => 5 | 2, 1 => 12 | 2, 2 => 3 | 2, 3 => 4 | _, _ => 0
  let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else 0
  have hb : b ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [b] at h0
  have hβ0 : lanczosBeta A b 0 = 2 := norm_toLp_fin3 b 2 (by norm_num) (by norm_num [b])
  have hu0 : lanczosU A b 0 = fun i ↦ if i = 0 then 1 else 0 := by
    ext i; rw [lanczosU_zero, ite_eq_right (by rw [hβ0]; norm_num), hβ0]
    fin_cases i <;> norm_num [b]
  have hα0 : lanczosAlpha A b 0 = 3 := by
    rw [lanczosAlpha_zero]
    exact norm_toLp_fin4 _ 3 (by norm_num) (by simp [A, hu0, mulVec, dotProduct])
  have hv0 : lanczosV A b 0 = fun i ↦ if i = 0 then 1 else 0 := by
    ext i; rw [lanczosV_zero, ite_eq_right (by rw [hα0]; norm_num), hα0]
    fin_cases i <;> simp [A, hu0, mulVec, dotProduct, Function.swap]
  have hβ1 : lanczosBeta A b 1 = 4 := by
    rw [lanczosBeta_succ, hα0]
    exact norm_toLp_fin3 _ 4 (by norm_num) (by simp [A, hu0, hv0, mulVec, dotProduct])
  have hu1 : lanczosU A b 1 = fun i ↦ if i = 1 then 1 else 0 := by
    ext i; rw [lanczosU_succ, ite_eq_right (by rw [hβ1]; norm_num), hβ1, hα0]
    fin_cases i <;> simp [A, hu0, hv0, mulVec, dotProduct]
  have hα1 : lanczosAlpha A b 1 = 5 := by
    rw [lanczosAlpha_succ, hβ1]
    exact norm_toLp_fin4 _ 5 (by norm_num)
      (by simp [A, hu1, hv0, mulVec, dotProduct, Function.swap])
  have hv1 : lanczosV A b 1 = fun i ↦ if i = 1 then 1 else 0 := by
    ext i; rw [lanczosV_succ, ite_eq_right (by rw [hα1]; norm_num), hα1, hβ1]
    fin_cases i <;> simp [A, hu1, hv0, mulVec, dotProduct, Function.swap]
  have hβ2 : lanczosBeta A b 2 = 12 := by
    rw [lanczosBeta_succ, hα1]
    exact norm_toLp_fin3 _ 12 (by norm_num) (by simp [A, hu1, hv1, mulVec, dotProduct])
  have hu2 : lanczosU A b 2 = fun i ↦ if i = 2 then 1 else 0 := by
    ext i; rw [lanczosU_succ, ite_eq_right (by rw [hβ2]; norm_num), hβ2, hα1]
    fin_cases i <;> simp [A, hu1, hv1, mulVec, dotProduct]
  have hα2 : lanczosAlpha A b 2 = 5 := by
    rw [lanczosAlpha_succ, hβ2]
    refine norm_toLp_fin4 _ 5 (by norm_num) ?_
    simp [A, hu2, hv1, mulVec, dotProduct, Function.swap]; norm_num
  have hα_lt : ∀ j < 2, lanczosAlpha A b j ≠ 0 := fun j hj ↦ by
    interval_cases j <;> [rw [hα0]; rw [hα1]] <;> norm_num
  have hβ_le : ∀ j ≤ 2, lanczosBeta A b j ≠ 0 := fun j hj ↦ by
    interval_cases j <;> [rw [hβ0]; rw [hβ1]; rw [hβ2]] <;> norm_num
  have hβ_lt : ∀ j < 2, lanczosBeta A b j ≠ 0 := fun j hj ↦ hβ_le j (Nat.le_of_lt hj)
  have hP := isPaperGolubKahan_lanczos A b hα_lt hβ_le
  refine ⟨A, b, hb, hα_lt, hβ_le, by rw [hα2]; norm_num, hP,
    isGolubKahanBidiag_lanczos A b hα_lt hβ_le,
    span_col_lanczosUMat_eq_krylovSubspace A b hα_lt hβ_lt,
    span_col_lanczosVMat_eq_krylovSubspace A b hα_lt hβ_lt,
    fun μ ξ ↦ by simpa [lanczosUMat_submatrix_castSucc] using
      hP.norm_sq_adjoint_residual_eq_reduced (by decide : 0 < 2) μ ξ,
    fun μ ζ ↦ hP.norm_sq_normal_residual_eq_reduced (by decide : 0 < 2) μ ζ⟩

/-- Separation witness: `¬ IsPaperGolubKahan` holds when left-basis orthonormality fails. -/
theorem exists_not_isPaperGolubKahan :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (Uplus : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (α : Fin 1 → ℝ) (β₁ : ℝ) (β : Fin 0 → ℝ) (βNext αNext : ℝ) (vNext : Fin 2 → ℝ),
      ¬ IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext :=
  ⟨1, fun _ ↦ 1, 0, 0, 0, 0, 0, 0, 0, 0, fun h ↦ by
    have h00 := Matrix.ext_iff.mpr h.transpose_Uplus_mul_self 0 0; norm_num at h00⟩

end Witnesses

end Papers.arxiv_2502_05703
