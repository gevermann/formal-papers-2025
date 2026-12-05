module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

/-!
# Flexible Golub–Kahan Bidiagonalization: Energy-Norm Equivalence and Definitions

Formalization of the standard CGLS/LSQR $A^T A$-energy-norm optimality equivalence and the
Flexible Golub–Kahan (FGK) recursive sequences, basis/coefficient matrices, and non-breakdown
condition from Section 2 of Eva Mikušová and Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid
Variant for Efficient Large-Scale Regularization" (`arXiv:2506.19666v1`):

1. **Standard CGLS/LSQR `(Aᵀ * A).energyNorm` equivalence (`\eqref{lsqrOriginalProblem}`)**:
   using `Matrix.energyNorm (Aᵀ * A)` (`Matrix.energyNorm_conjTranspose_mul_self`),
   `(Aᵀ * A).energyNorm v = ‖A.toEuclideanLin v‖`, yielding the Pythagorean splitting
   `‖b - A x‖² = ‖b - A x_LS‖² + ((Aᵀ * A).energyNorm (x_LS - x))²` for any least-squares
   solution `x_LS`, the subset minimization equivalence, and its specialization to
   `Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin (b - A x₀)) k`.
2. **Flexible Golub–Kahan (FGK) sequences (`\label{AlgorithmFGK}`)**: 0-based recursive
   construction of $\tilde{u}_k, \tilde{v}_k, \tilde{z}_k = M_k^{-1} \tilde{v}_k$, coefficients
   $\tilde{t}_{j,k}, \tilde{n}_{j,k}$, and scaling identities.
3. **FGK matrices and non-breakdown**: assembled matrices
   `fgkUMat`, `fgkVMat`, `fgkZMat`, `fgkTMat`, `fgkNMat` and non-breakdown predicate
   `FGKNoBreakdown`.

## Main declarations

* `Papers.«arxiv-2506.19666».energyNorm_transpose_mul_self`,
  `Papers.«arxiv-2506.19666».norm_residual_sq_eq_leastSquares_add_energyNorm_sq`,
  `Papers.«arxiv-2506.19666».isLeast_norm_residual_iff_isLeast_energyNorm`,
  `Papers.«arxiv-2506.19666».isLeast_norm_residual_iff_isLeast_energyNorm_krylovSubspace`.
* `Papers.«arxiv-2506.19666».fgkBetaZero`, `Papers.«arxiv-2506.19666».fgkU`,
  `Papers.«arxiv-2506.19666».fgkTCoeff`, `Papers.«arxiv-2506.19666».fgkVRaw`,
  `Papers.«arxiv-2506.19666».fgkTDiag`, `Papers.«arxiv-2506.19666».fgkV`,
  `Papers.«arxiv-2506.19666».fgkZ`, `Papers.«arxiv-2506.19666».fgkNCoeff`,
  `Papers.«arxiv-2506.19666».fgkURaw`, `Papers.«arxiv-2506.19666».fgkNSubdiag`.
* `Papers.«arxiv-2506.19666».fgkUMat`, `Papers.«arxiv-2506.19666».fgkVMat`,
  `Papers.«arxiv-2506.19666».fgkZMat`, `Papers.«arxiv-2506.19666».fgkTMat`,
  `Papers.«arxiv-2506.19666».fgkNMat`, `Papers.«arxiv-2506.19666».FGKNoBreakdown`.

## Source correspondence

Corresponds to Section 2 of `arxivSubmission.tex`
(`arXiv:2506.19666v1`):
* `\eqref{lsqrOriginalProblem}`: `energyNorm_transpose_mul_self`,
  `norm_residual_sq_eq_leastSquares_add_energyNorm_sq`,
  `isLeast_norm_residual_iff_isLeast_energyNorm`,
  `isLeast_norm_residual_iff_isLeast_energyNorm_krylovSubspace`.
* `\label{AlgorithmFGK}`: `fgkBetaZero`, `fgkU`, `fgkTCoeff`, `fgkVRaw`, `fgkTDiag`, `fgkV`,
  `fgkZ`, `fgkNCoeff`, `fgkURaw`, `fgkNSubdiag`, `FGKNoBreakdown`.
* `\eqref{FGKdecomposition}` matrices: `fgkUMat`, `fgkVMat`, `fgkZMat`, `fgkTMat`, `fgkNMat`.

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

/-! ### 1. Standard CGLS/LSQR `(Aᵀ * A).energyNorm` equivalence -/

section EnergyNormEquivalence

variable {m n : ℕ}

/-- The `(Aᵀ * A)`-energy norm `(Aᵀ * A).energyNorm v` coincides with the Euclidean norm
`‖A.toEuclideanLin v‖`. -/
theorem energyNorm_transpose_mul_self (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (Aᵀ * A).energyNorm v = ‖A.toEuclideanLin v‖ :=
  Matrix.energyNorm_conjTranspose_mul_self
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]) v

/-- **Pythagorean splitting around a least-squares solution.** For any least-squares minimizer
`xLS` of `(A, b)` and any `x : EuclideanSpace ℝ (Fin n)`,
`‖b - A x‖ ^ 2 = ‖b - A xLS‖ ^ 2 + (Aᵀ * A).energyNorm (xLS - x) ^ 2`. -/
theorem norm_residual_sq_eq_leastSquares_add_energyNorm_sq
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xLS : EuclideanSpace ℝ (Fin n)} (hxLS : A.IsLeastSquaresSol b xLS)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖b - A.toEuclideanLin x‖ ^ 2 =
      ‖b - A.toEuclideanLin xLS‖ ^ 2 + (Aᵀ * A).energyNorm (xLS - x) ^ 2 := by
  have hnorm : (Aᴴ * A).toEuclideanLin xLS = Aᴴ.toEuclideanLin b :=
    Matrix.isLeastSquaresSol_iff_normal_eq.mp hxLS
  have hdecomp : b - A.toEuclideanLin x =
      (b - A.toEuclideanLin xLS) + A.toEuclideanLin (xLS - x) := by
    rw [map_sub]; abel
  have horth : ⟪b - A.toEuclideanLin xLS, A.toEuclideanLin (xLS - x)⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      map_sub]
    have hmul : Aᴴ.toEuclideanLin (A.toEuclideanLin xLS) = (Aᴴ * A).toEuclideanLin xLS := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, hnorm, sub_self, inner_zero_left]
  rw [hdecomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth,
    ← sq, ← sq, energyNorm_transpose_mul_self]

/-- **Equivalence of residual and `(Aᵀ * A)`-energy-norm minimization.** For any least-squares
solution `xLS` of `(A, b)`, any subset `S ⊆ EuclideanSpace ℝ (Fin n)`, and any `xStar`, `xStar`
minimizes `‖b - A x‖` over `S` if and only if `xStar` minimizes
`(Aᵀ * A).energyNorm (xLS - x)` over `S`. -/
theorem isLeast_norm_residual_iff_isLeast_energyNorm
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xLS : EuclideanSpace ℝ (Fin n)} (hxLS : A.IsLeastSquaresSol b xLS)
    (S : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) :
    (∀ x ∈ S, ‖b - A.toEuclideanLin xStar‖ ≤ ‖b - A.toEuclideanLin x‖) ↔
      ∀ x ∈ S, (Aᵀ * A).energyNorm (xLS - xStar) ≤ (Aᵀ * A).energyNorm (xLS - x) := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_residual_sq_eq_leastSquares_add_energyNorm_sq hxLS xStar,
    norm_residual_sq_eq_leastSquares_add_energyNorm_sq hxLS x,
    add_le_add_iff_left,
    sq_le_sq₀ (Matrix.energyNorm_nonneg (Aᵀ * A) _) (Matrix.energyNorm_nonneg (Aᵀ * A) _)]

/-- **Krylov-subspace specialization of energy-norm and residual equivalence.** Over the shifted
Krylov subspace `x₀ + K_k(Aᵀ * A, Aᵀ (b - A x₀))`, minimizing the Euclidean residual norm
`‖b - A x‖` is equivalent to minimizing the `(Aᵀ * A)`-energy norm `(Aᵀ * A).energyNorm (xLS - x)`
relative to any least-squares solution `xLS`. -/
theorem isLeast_norm_residual_iff_isLeast_energyNorm_krylovSubspace
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xLS : EuclideanSpace ℝ (Fin n)} (hxLS : A.IsLeastSquaresSol b xLS)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (xStar : EuclideanSpace ℝ (Fin n)) :
    (∀ x : EuclideanSpace ℝ (Fin n),
        x - x₀ ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) k →
        ‖b - A.toEuclideanLin xStar‖ ≤ ‖b - A.toEuclideanLin x‖) ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        x - x₀ ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) k →
        (Aᵀ * A).energyNorm (xLS - xStar) ≤ (Aᵀ * A).energyNorm (xLS - x) :=
  isLeast_norm_residual_iff_isLeast_energyNorm hxLS
    {x | x - x₀ ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
      (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) k}
    xStar

end EnergyNormEquivalence

/-! ### 2. Flexible Golub–Kahan (FGK) recursive sequences -/

section FGKSequences

variable {m n : ℕ}

private noncomputable def fgkPrefix (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin n))
  | 0 =>
    (fun _ ↦ ‖b - A.toEuclideanLin x₀‖⁻¹ • (b - A.toEuclideanLin x₀), Fin.elim0)
  | k + 1 =>
    let prev := fgkPrefix A b x₀ M k
    let uPrev := prev.1
    let vPrev := prev.2
    let uCurr := uPrev (Fin.last k)
    let atu := Aᵀ.toEuclideanLin uCurr
    let vRaw := atu - ∑ j : Fin k, ⟪atu, vPrev j⟫_ℝ • vPrev j
    let vCurr := ‖vRaw‖⁻¹ • vRaw
    let zCurr := (M k)⁻¹.toEuclideanLin vCurr
    let az := A.toEuclideanLin zCurr
    let uRaw := az - ∑ j : Fin (k + 1), ⟪az, uPrev j⟫_ℝ • uPrev j
    let uNext := ‖uRaw‖⁻¹ • uRaw
    (Fin.snoc uPrev uNext, Fin.snoc vPrev vCurr)

/-- Initial residual norm `β₁ = ‖b - A x₀‖` of the Flexible Golub–Kahan process. -/
noncomputable def fgkBetaZero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖b - A.toEuclideanLin x₀‖

/-- Definitional formula for `fgkBetaZero`. -/
theorem fgkBetaZero_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fgkBetaZero A b x₀ = ‖b - A.toEuclideanLin x₀‖ := by rfl

/-- `fgkBetaZero A b x₀` is nonnegative. -/
theorem fgkBetaZero_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fgkBetaZero A b x₀ := by
  rw [fgkBetaZero_def]
  exact norm_nonneg _

/-- Left FGK basis sequence `fgkU A b x₀ M k` (0-based; corresponds to $\tilde{u}_{k+1}$). -/
noncomputable def fgkU (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (fgkPrefix A b x₀ M k).1 (Fin.last k)

/-- Right FGK basis sequence `fgkV A b x₀ M k` (0-based; corresponds to $\tilde{v}_{k+1}$). -/
noncomputable def fgkV (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (fgkPrefix A b x₀ M (k + 1)).2 (Fin.last k)

private lemma fgkPrefix_fst_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (j : Fin (k + 1)), (fgkPrefix A b x₀ M k).1 j = fgkU A b x₀ M j
  | 0, j => by
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    subst hj; rfl
  | k + 1, j => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rfl
    · simp only [fgkPrefix, Fin.snoc_castSucc, Fin.val_castSucc]
      exact fgkPrefix_fst_eq A b x₀ M k i

private lemma fgkPrefix_snd_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (j : Fin k), (fgkPrefix A b x₀ M k).2 j = fgkV A b x₀ M j
  | 0, j => Fin.elim0 j
  | k + 1, j => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rfl
    · simp only [fgkPrefix, Fin.snoc_castSucc, Fin.val_castSucc]
      exact fgkPrefix_snd_eq A b x₀ M k i

/-- Off-diagonal orthogonalization coefficient `⟪Aᵀ ũ_k, ṽ_j⟫_ℝ` in the FGK `v`-recurrence. -/
noncomputable def fgkTCoeff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) : ℝ :=
  ⟪Aᵀ.toEuclideanLin (fgkU A b x₀ M k), fgkV A b x₀ M j⟫_ℝ

/-- Definitional formula for `fgkTCoeff`. -/
theorem fgkTCoeff_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) :
    fgkTCoeff A b x₀ M j k =
      ⟪Aᵀ.toEuclideanLin (fgkU A b x₀ M k), fgkV A b x₀ M j⟫_ℝ := by rfl

/-- Unnormalized orthogonalized vector before scaling in the FGK `v`-recurrence at step `k`. -/
noncomputable def fgkVRaw (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  Aᵀ.toEuclideanLin (fgkU A b x₀ M k) -
    ∑ j : Fin k, fgkTCoeff A b x₀ M j k • fgkV A b x₀ M j

/-- Recurrence formula for `fgkVRaw`. -/
theorem fgkVRaw_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkVRaw A b x₀ M k =
      Aᵀ.toEuclideanLin (fgkU A b x₀ M k) -
        ∑ j : Fin k, fgkTCoeff A b x₀ M j k • fgkV A b x₀ M j := by rfl

/-- Diagonal entry `‖fgkVRaw A b x₀ M k‖` of the upper triangular FGK matrix $\tilde{T}$. -/
noncomputable def fgkTDiag (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ‖fgkVRaw A b x₀ M k‖

/-- Recurrence formula for `fgkTDiag`. -/
theorem fgkTDiag_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkTDiag A b x₀ M k = ‖fgkVRaw A b x₀ M k‖ := by rfl

/-- `fgkTDiag A b x₀ M k` is nonnegative. -/
theorem fgkTDiag_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    0 ≤ fgkTDiag A b x₀ M k := by
  rw [fgkTDiag_eq]
  exact norm_nonneg _

/-- Preconditioned FGK search direction `fgkZ A b x₀ M k = (M k)⁻¹ ṽ_k`. -/
noncomputable def fgkZ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (M k)⁻¹.toEuclideanLin (fgkV A b x₀ M k)

/-- Recurrence formula for `fgkZ`. -/
theorem fgkZ_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkZ A b x₀ M k = (M k)⁻¹.toEuclideanLin (fgkV A b x₀ M k) := by rfl

/-- Upper-triangular orthogonalization coefficient `⟪A z̃_k, ũ_j⟫_ℝ` in the FGK `u`-recurrence. -/
noncomputable def fgkNCoeff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) : ℝ :=
  ⟪A.toEuclideanLin (fgkZ A b x₀ M k), fgkU A b x₀ M j⟫_ℝ

/-- Definitional formula for `fgkNCoeff`. -/
theorem fgkNCoeff_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) :
    fgkNCoeff A b x₀ M j k =
      ⟪A.toEuclideanLin (fgkZ A b x₀ M k), fgkU A b x₀ M j⟫_ℝ := by rfl

/-- Unnormalized vector before scaling in the FGK `u`-recurrence: `b - A x₀` at step `0` and
`A z̃_k - ∑ j : Fin (k + 1), fgkNCoeff ... j k • ũ_j` at step `k + 1`. -/
noncomputable def fgkURaw (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => b - A.toEuclideanLin x₀
  | k + 1 =>
    A.toEuclideanLin (fgkZ A b x₀ M k) -
      ∑ j : Fin (k + 1), fgkNCoeff A b x₀ M j k • fgkU A b x₀ M j

/-- Base case of `fgkURaw`. -/
@[simp, grind =] theorem fgkURaw_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    fgkURaw A b x₀ M 0 = b - A.toEuclideanLin x₀ := by rfl

/-- Step recurrence of `fgkURaw`. -/
theorem fgkURaw_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkURaw A b x₀ M (k + 1) =
      A.toEuclideanLin (fgkZ A b x₀ M k) -
        ∑ j : Fin (k + 1), fgkNCoeff A b x₀ M j k • fgkU A b x₀ M j := by rfl

/-- Subdiagonal entry `‖fgkURaw A b x₀ M (k + 1)‖` of the upper Hessenberg FGK matrix
$\tilde{N}_{k+}$. -/
noncomputable def fgkNSubdiag (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ‖fgkURaw A b x₀ M (k + 1)‖

/-- Recurrence formula for `fgkNSubdiag`. -/
theorem fgkNSubdiag_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkNSubdiag A b x₀ M k = ‖fgkURaw A b x₀ M (k + 1)‖ := by rfl

/-- `fgkNSubdiag A b x₀ M k` is nonnegative. -/
theorem fgkNSubdiag_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    0 ≤ fgkNSubdiag A b x₀ M k := by
  rw [fgkNSubdiag_eq]
  exact norm_nonneg _

/-- Base case of `fgkU`: normalized initial residual. -/
theorem fgkU_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    fgkU A b x₀ M 0 = (fgkBetaZero A b x₀)⁻¹ • (b - A.toEuclideanLin x₀) := by rfl

/-- Normalization formula for `fgkV`. -/
theorem fgkV_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkV A b x₀ M k = (fgkTDiag A b x₀ M k)⁻¹ • fgkVRaw A b x₀ M k := by
  have hv : ∀ j : Fin k, (fgkPrefix A b x₀ M k).2 j = fgkV A b x₀ M j :=
    fgkPrefix_snd_eq A b x₀ M k
  dsimp only [fgkV, fgkPrefix]
  rw [Fin.snoc_last]
  have hraw :
      Aᵀ.toEuclideanLin ((fgkPrefix A b x₀ M k).1 (Fin.last k)) -
        ∑ j : Fin k, ⟪Aᵀ.toEuclideanLin ((fgkPrefix A b x₀ M k).1 (Fin.last k)),
          (fgkPrefix A b x₀ M k).2 j⟫_ℝ • (fgkPrefix A b x₀ M k).2 j =
      fgkVRaw A b x₀ M k := by
    simp only [fgkVRaw_eq, fgkTCoeff_def, fgkU, hv]
  rw [hraw, fgkTDiag_eq]

/-- Step normalization formula for `fgkU`. -/
theorem fgkU_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkU A b x₀ M (k + 1) = (fgkNSubdiag A b x₀ M k)⁻¹ • fgkURaw A b x₀ M (k + 1) := by
  have hu : ∀ j : Fin (k + 1), (fgkPrefix A b x₀ M k).1 j = fgkU A b x₀ M j :=
    fgkPrefix_fst_eq A b x₀ M k
  have hv : ∀ j : Fin k, (fgkPrefix A b x₀ M k).2 j = fgkV A b x₀ M j :=
    fgkPrefix_snd_eq A b x₀ M k
  dsimp only [fgkU, fgkPrefix]
  rw [Fin.snoc_last]
  have hvk : ‖Aᵀ.toEuclideanLin ((fgkPrefix A b x₀ M k).1 (Fin.last k)) -
      ∑ j : Fin k, ⟪Aᵀ.toEuclideanLin ((fgkPrefix A b x₀ M k).1 (Fin.last k)),
        (fgkPrefix A b x₀ M k).2 j⟫_ℝ • (fgkPrefix A b x₀ M k).2 j‖⁻¹ •
      (Aᵀ.toEuclideanLin ((fgkPrefix A b x₀ M k).1 (Fin.last k)) -
        ∑ j : Fin k, ⟪Aᵀ.toEuclideanLin ((fgkPrefix A b x₀ M k).1 (Fin.last k)),
          (fgkPrefix A b x₀ M k).2 j⟫_ℝ • (fgkPrefix A b x₀ M k).2 j) =
      fgkV A b x₀ M k := by
    rw [fgkV_eq, fgkTDiag_eq, fgkVRaw_eq]
    simp only [fgkTCoeff_def, fgkU, hv]
  rw [hvk]
  have hraw :
      A.toEuclideanLin ((M k)⁻¹.toEuclideanLin (fgkV A b x₀ M k)) -
        ∑ j : Fin (k + 1),
          ⟪A.toEuclideanLin ((M k)⁻¹.toEuclideanLin (fgkV A b x₀ M k)),
            (fgkPrefix A b x₀ M k).1 j⟫_ℝ • (fgkPrefix A b x₀ M k).1 j =
      fgkURaw A b x₀ M (k + 1) := by
    rw [fgkURaw_succ]
    simp only [fgkNCoeff_def, fgkZ_eq, hu]
  rw [hraw, fgkNSubdiag_eq]

private lemma norm_smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Unconditional scaling identity `fgkBetaZero A b x₀ • fgkU A b x₀ M 0 = b - A x₀`. -/
theorem fgkBetaZero_smul_fgkU_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    fgkBetaZero A b x₀ • fgkU A b x₀ M 0 = b - A.toEuclideanLin x₀ := by
  rw [fgkU_zero, fgkBetaZero_def, norm_smul_inv_norm_smul]

/-- Unconditional scaling identity `fgkTDiag A b x₀ M k • fgkV A b x₀ M k = fgkVRaw A b x₀ M k`. -/
theorem fgkTDiag_smul_fgkV (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkTDiag A b x₀ M k • fgkV A b x₀ M k = fgkVRaw A b x₀ M k := by
  rw [fgkV_eq, fgkTDiag_eq, norm_smul_inv_norm_smul]

/-- Unconditional scaling identity
`fgkNSubdiag A b x₀ M k • fgkU A b x₀ M (k + 1) = fgkURaw A b x₀ M (k + 1)`. -/
theorem fgkNSubdiag_smul_fgkU_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkNSubdiag A b x₀ M k • fgkU A b x₀ M (k + 1) = fgkURaw A b x₀ M (k + 1) := by
  rw [fgkU_succ, fgkNSubdiag_eq, norm_smul_inv_norm_smul]

end FGKSequences

/-! ### 3. FGK matrix assemblers and non-breakdown predicate -/

section FGKMatrices

variable {m n : ℕ}

/-- The `m × k` matrix $\tilde{U}_k = [\tilde{u}_1, \dots, \tilde{u}_k]$ whose `j`-th column is
`fgkU A b x₀ M j`. -/
noncomputable def fgkUMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin k) ↦ fgkU A b x₀ M j i

/-- Definitional formula for `fgkUMat`. -/
theorem fgkUMat_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkUMat A b x₀ M k = Matrix.of fun (i : Fin m) (j : Fin k) ↦ fgkU A b x₀ M j i := by rfl

@[simp, grind =] theorem fgkUMat_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin m) (j : Fin k) :
    fgkUMat A b x₀ M k i j = fgkU A b x₀ M j i := by rfl

/-- The `n × k` matrix $\tilde{V}_k = [\tilde{v}_1, \dots, \tilde{v}_k]$ whose `j`-th column is
`fgkV A b x₀ M j`. -/
noncomputable def fgkVMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ fgkV A b x₀ M j i

/-- Definitional formula for `fgkVMat`. -/
theorem fgkVMat_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkVMat A b x₀ M k = Matrix.of fun (i : Fin n) (j : Fin k) ↦ fgkV A b x₀ M j i := by rfl

@[simp, grind =] theorem fgkVMat_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin n) (j : Fin k) :
    fgkVMat A b x₀ M k i j = fgkV A b x₀ M j i := by rfl

/-- The `n × k` search-direction matrix $\tilde{Z}_k = [\tilde{z}_1, \dots, \tilde{z}_k]$ whose
`j`-th column is `fgkZ A b x₀ M j = (M j)⁻¹ ṽ_j`. -/
noncomputable def fgkZMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ fgkZ A b x₀ M j i

/-- Definitional formula for `fgkZMat`. -/
theorem fgkZMat_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkZMat A b x₀ M k = Matrix.of fun (i : Fin n) (j : Fin k) ↦ fgkZ A b x₀ M j i := by rfl

@[simp, grind =] theorem fgkZMat_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin n) (j : Fin k) :
    fgkZMat A b x₀ M k i j = fgkZ A b x₀ M j i := by rfl

/-- The `k × k` upper triangular coefficient matrix $\tilde{T}_k$ of the FGK process, with
strictly upper entries `fgkTCoeff A b x₀ M i j` (`i < j`), diagonal `fgkTDiag A b x₀ M j`, and
zeros below the diagonal. -/
noncomputable def fgkTMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦
    if (i : ℕ) < (j : ℕ) then fgkTCoeff A b x₀ M i j
    else if i = j then fgkTDiag A b x₀ M j
    else 0

/-- Definitional formula for `fgkTMat`. -/
theorem fgkTMat_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkTMat A b x₀ M k = Matrix.of fun (i j : Fin k) ↦
      if (i : ℕ) < (j : ℕ) then fgkTCoeff A b x₀ M i j
      else if i = j then fgkTDiag A b x₀ M j
      else 0 := by rfl

/-- Entrywise formula for `fgkTMat` strictly above the diagonal (`i < j`). -/
theorem fgkTMat_apply_lt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} {i j : Fin k} (hij : (i : ℕ) < (j : ℕ)) :
    fgkTMat A b x₀ M k i j = fgkTCoeff A b x₀ M i j := by
  have hij' : i < j := hij
  rw [fgkTMat_def]
  simp [hij']

@[simp, grind =] theorem fgkTMat_apply_self (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (j : Fin k) :
    fgkTMat A b x₀ M k j j = fgkTDiag A b x₀ M j := by
  rw [fgkTMat_def]
  simp

/-- Entrywise formula for `fgkTMat` strictly below the diagonal (`j < i`). -/
theorem fgkTMat_apply_gt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} {i j : Fin k} (hij : (j : ℕ) < (i : ℕ)) :
    fgkTMat A b x₀ M k i j = 0 := by
  have h1 : ¬ i < j := not_lt_of_gt hij
  have h2 : i ≠ j := Fin.ne_of_gt hij
  rw [fgkTMat_def]
  simp [h1, h2]

/-- The `(k + 1) × k` rectangular upper Hessenberg coefficient matrix $\tilde{N}_{k+}$ of the FGK
process, with upper entries `fgkNCoeff A b x₀ M i j` (`i ≤ j`), subdiagonal
`fgkNSubdiag A b x₀ M j` (`i = j + 1`), and zeros strictly below the first subdiagonal. -/
noncomputable def fgkNMat (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
    if (i : ℕ) ≤ (j : ℕ) then fgkNCoeff A b x₀ M i j
    else if (i : ℕ) = (j : ℕ) + 1 then fgkNSubdiag A b x₀ M j
    else 0

/-- Definitional formula for `fgkNMat`. -/
theorem fgkNMat_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fgkNMat A b x₀ M k = Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
      if (i : ℕ) ≤ (j : ℕ) then fgkNCoeff A b x₀ M i j
      else if (i : ℕ) = (j : ℕ) + 1 then fgkNSubdiag A b x₀ M j
      else 0 := by rfl

/-- Entrywise formula for `fgkNMat` on and above the main diagonal (`i ≤ j`). -/
theorem fgkNMat_apply_le (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} {i : Fin (k + 1)} {j : Fin k}
    (hij : (i : ℕ) ≤ (j : ℕ)) :
    fgkNMat A b x₀ M k i j = fgkNCoeff A b x₀ M i j := by
  rw [fgkNMat_def]
  simp [hij]

@[simp, grind =] theorem fgkNMat_apply_subdiag (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (j : Fin k) :
    fgkNMat A b x₀ M k j.succ j = fgkNSubdiag A b x₀ M j := by
  rw [fgkNMat_def]
  simp

/-- Entrywise formula for `fgkNMat` strictly below the first subdiagonal (`j + 1 < i`). -/
theorem fgkNMat_apply_gt (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} {i : Fin (k + 1)} {j : Fin k}
    (hij : (j : ℕ) + 1 < (i : ℕ)) :
    fgkNMat A b x₀ M k i j = 0 := by
  have h1 : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  rw [fgkNMat_def]
  simp [h1, h2]

/-- Non-breakdown hypothesis for `k` steps of Flexible Golub–Kahan bidiagonalization:
the initial residual norm `fgkBetaZero` is positive, and every normalization scalar
`fgkTDiag ... j` and `fgkNSubdiag ... j` for `j < k` is strictly positive. -/
def FGKNoBreakdown (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  0 < fgkBetaZero A b x₀ ∧
    (∀ j < k, 0 < fgkTDiag A b x₀ M j) ∧
    (∀ j < k, 0 < fgkNSubdiag A b x₀ M j)

/-- Definitional expansion of `FGKNoBreakdown`. -/
theorem fgkNoBreakdown_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    FGKNoBreakdown A b x₀ M k ↔
      0 < fgkBetaZero A b x₀ ∧
        (∀ j < k, 0 < fgkTDiag A b x₀ M j) ∧
        (∀ j < k, 0 < fgkNSubdiag A b x₀ M j) := by rfl

@[simp, grind =] theorem fgkNoBreakdown_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ} :
    FGKNoBreakdown A b x₀ M k ↔
      0 < fgkBetaZero A b x₀ ∧
        (∀ j < k, 0 < fgkTDiag A b x₀ M j) ∧
        (∀ j < k, 0 < fgkNSubdiag A b x₀ M j) := by rfl

/-- Prefix monotonicity of `FGKNoBreakdown`: non-breakdown through step `k` implies non-breakdown
through every earlier step `j ≤ k`. -/
theorem FGKNoBreakdown.mono {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {j k : ℕ}
    (h : FGKNoBreakdown A b x₀ M k) (hjk : j ≤ k) :
    FGKNoBreakdown A b x₀ M j := by
  rw [fgkNoBreakdown_iff] at h ⊢
  exact ⟨h.1, fun i hi ↦ h.2.1 i (lt_of_lt_of_le hi hjk),
    fun i hi ↦ h.2.2 i (lt_of_lt_of_le hi hjk)⟩

private lemma colMat_toEuclideanLin_eq_sum {p k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin k)) :
    (Matrix.of fun i j ↦ q j i).toEuclideanLin y = ∑ j : Fin k, y j • q j := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Applying `fgkUMat A b x₀ M k` to a coefficient vector `y` gives `∑ j, y j • fgkU ... j`. -/
theorem fgkUMat_toEuclideanLin_eq_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    (fgkUMat A b x₀ M k).toEuclideanLin y = ∑ j : Fin k, y j • fgkU A b x₀ M j := by
  rw [fgkUMat_def]
  exact colMat_toEuclideanLin_eq_sum (fun j : Fin k ↦ fgkU A b x₀ M j) y

/-- Applying `fgkVMat A b x₀ M k` to a coefficient vector `y` gives `∑ j, y j • fgkV ... j`. -/
theorem fgkVMat_toEuclideanLin_eq_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    (fgkVMat A b x₀ M k).toEuclideanLin y = ∑ j : Fin k, y j • fgkV A b x₀ M j := by
  rw [fgkVMat_def]
  exact colMat_toEuclideanLin_eq_sum (fun j : Fin k ↦ fgkV A b x₀ M j) y

/-- Applying `fgkZMat A b x₀ M k` to a coefficient vector `y` gives `∑ j, y j • fgkZ ... j`. -/
theorem fgkZMat_toEuclideanLin_eq_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    (fgkZMat A b x₀ M k).toEuclideanLin y = ∑ j : Fin k, y j • fgkZ A b x₀ M j := by
  rw [fgkZMat_def]
  exact colMat_toEuclideanLin_eq_sum (fun j : Fin k ↦ fgkZ A b x₀ M j) y

/-- The column space of `fgkZMat A b x₀ M k` equals `span {z̃_0, ..., z̃_{k-1}}`. -/
theorem range_fgkZMat_eq_span (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.range (fgkZMat A b x₀ M k).toEuclideanLin =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fgkZ A b x₀ M j) := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    rw [fgkZMat_toEuclideanLin_eq_sum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 c, ?_⟩
    rw [fgkZMat_toEuclideanLin_eq_sum]

end FGKMatrices

end Papers.arxiv_2506_19666
