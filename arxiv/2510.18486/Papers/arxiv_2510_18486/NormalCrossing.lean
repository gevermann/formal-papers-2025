module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18486.AnalyticSingular
public import Papers.arxiv_2510_18486.ReducedPencil

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Normal-Matrix Singular-Value Crossing Counterexample (Remark 3.5)

This module formalizes Remark 3.5 and Figure 1 of `arXiv:2510.18486v1`:
when the ambient block matrix `K` is normal, the critical singular value `α_k^*` at a maximizer
`γ_*` need not be simple. Using the Hermitian block matrix `K = diag(2 I₂, 0)` and prescribed
eigenvalues `λ = (1, -1)`, the reduced `4 × 4` pencil `normalCrossingPencil γ =
![![-1, γ], ![0, 1]] ⊗ₖ I₂` (`= reducedPencil (2 • 1) 0 0 0 ![1, -1]`) has exact singular
values `(√(γ² + 4) ± |γ|) / 2`, each of multiplicity `2`. At the unique global maximizer `γ_* = 0`
of `s₂(γ)` (`0`-based index `2`), the singular value `1` has multiplicity `2`,
`γ ↦ s₂(normalCrossingPencil γ)` fails to be differentiable or real-analytic, and there exist
full-rank unit singular vector matrices `U, V` with `Uᴴ * U ≠ Vᴴ * V`.

## Main declarations

- `Papers.arxiv_2510_18486.normalCrossingMatrix`: base `2 × 2` crossing matrix
  `![![-1, γ], ![0, 1]]`.
- `Papers.arxiv_2510_18486.normalCrossingPencil`,
  `Papers.arxiv_2510_18486.reducedPencil_eq_normalCrossingPencil`: Kronecker-lifted `4 × 4`
  normal crossing pencil `normalCrossingMatrix γ ⊗ₖ I₂` and its equality with `reducedPencil`.
- `Papers.arxiv_2510_18486.isHermitian_normalCrossing_ambient`,
  `Papers.arxiv_2510_18486.isStarNormal_normalCrossing_ambient`: normality of the ambient
  block matrix `K = fromBlocks (2 • 1) 0 0 0`.
- `Papers.arxiv_2510_18486.normalCrossingPencil_singularValues`: closed-form singular values
  `s₀ = s₁ = (√(γ² + 4) + |γ|) / 2` and `s₂ = s₃ = (√(γ² + 4) - |γ|) / 2`.
- `Papers.arxiv_2510_18486.not_isSimpleSingularValue_normalCrossingPencil_zero`,
  `Papers.arxiv_2510_18486.isMax_normalCrossingPencil_singularValues_two`,
  `Papers.arxiv_2510_18486.not_differentiableAt_normalCrossingPencil_singularValues_two`,
  `Papers.arxiv_2510_18486.not_analyticAt_normalCrossingPencil_singularValues_two`: crossing
  non-simplicity, unique global maximum at `γ = 0`, and non-differentiability / non-analyticity.
- `Papers.arxiv_2510_18486.exists_full_rank_isUnitSingularPair_normalCrossingPencil_zero_ne`:
  full-rank unit singular pair `(u, v)` at `γ = 0` with `(blockCols u)ᴴ * (blockCols u) ≠
  (blockCols v)ᴴ * (blockCols v)`.

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Section 3.2, Remark 3.5 and Figure 1
  (`\label{fig:normal}`, lines 562–576): `normalCrossingMatrix`, `normalCrossingPencil`,
  `reducedPencil_eq_normalCrossingPencil`, `normalCrossingPencil_singularValues`,
  `isMax_normalCrossingPencil_singularValues_two`,
  `not_isSimpleSingularValue_normalCrossingPencil_zero`,
  `not_differentiableAt_normalCrossingPencil_singularValues_two`,
  `not_analyticAt_normalCrossingPencil_singularValues_two`,
  `exists_full_rank_isUnitSingularPair_normalCrossingPencil_zero_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Module WithLp
open scoped Kronecker InnerProductSpace

namespace Papers.arxiv_2510_18486

section NormalCrossingWitness

/-- Base `2 × 2` upper-triangular crossing matrix `![![-1, γ], ![0, 1]]` for `γ : ℝ`. -/
@[expose] def normalCrossingMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(-1 : ℂ), (γ : ℂ)], ![0, 1]]

/-- Definitional formula for `normalCrossingMatrix`. -/
theorem normalCrossingMatrix_def (γ : ℝ) :
    normalCrossingMatrix γ = Matrix.of ![![(-1 : ℂ), (γ : ℂ)], ![0, 1]] := rfl

/-- The `4 × 4` Kronecker-lifted crossing pencil `normalCrossingMatrix γ ⊗ₖ I₂` on `Fin 2 × Fin 2`,
corresponding to `S₂(D = 0, γ)` for the normal block matrix `K = diag(2 I₂, 0)` and prescribed
eigenvalues `λ = (1, -1)`. -/
@[expose] def normalCrossingPencil (γ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  normalCrossingMatrix γ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional formula for `normalCrossingPencil`. -/
theorem normalCrossingPencil_def (γ : ℝ) :
    normalCrossingPencil γ = normalCrossingMatrix γ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- The diagonal `4 × 4` block matrix `K = fromBlocks (2 • 1) 0 0 0` is Hermitian (hence normal).
-/
theorem isHermitian_normalCrossing_ambient :
    (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (0 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (0 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

/-- `IsStarNormal` instance witness for the ambient block matrix `K = fromBlocks (2 • 1) 0 0 0`. -/
theorem isStarNormal_normalCrossing_ambient :
    IsStarNormal (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (0 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (0 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨by rw [star_eq_conjTranspose, isHermitian_normalCrossing_ambient]⟩

/-- Explicit entrywise formula showing `normalCrossingPencil γ` is the `2 × 2`-block pencil
`[[0 - 1•I₂, γ•I₂], [0, 0 - (-1)•I₂]]`. -/
theorem normalCrossingPencil_eq_diag_shift (γ : ℝ) :
    normalCrossingPencil γ = Matrix.of fun p q : Fin 2 × Fin 2 ↦
      if p.1 = q.1 then ((0 : Matrix (Fin 2) (Fin 2) ℂ) -
        (if p.1 = 0 then (1 : ℂ) else -1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) p.2 q.2
      else if p.1 < q.1 then ((γ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) p.2 q.2
      else 0 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [normalCrossingPencil, normalCrossingMatrix]

/-- Explicit identification of `normalCrossingPencil γ` with the reduced Schur pencil
`reducedPencil ((2 : ℂ) • 1) 0 0 0 ![1, -1] (fun i j ↦ if i < j then (γ : ℂ) else 0)`
corresponding to the Hermitian block matrix `K = fromBlocks (2 • 1) 0 0 0`. -/
theorem reducedPencil_eq_normalCrossingPencil (γ : ℝ) :
    reducedPencil ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (0 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) ![1, -1]
        (fun i j ↦ if i < j then (γ : ℂ) else 0) =
      normalCrossingPencil γ := by
  have hA : ∀ i : Fin 2, IsUnit (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
      (![(1 : ℂ), -1] i) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro i; fin_cases i
    · refine ⟨⟨(1 : Matrix (Fin 2) (Fin 2) ℂ), 1, mul_one _, mul_one _⟩, ?_⟩
      ext a b; fin_cases a <;> fin_cases b <;> norm_num
    · refine ⟨⟨(3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), (3 : ℂ)⁻¹ • 1, ?_, ?_⟩, ?_⟩
      · ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext a b; fin_cases a <;> fin_cases b <;> norm_num
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [reducedPencil_block_apply _ _ _ _ _ _ hA i j r s]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [schurBlockDiag_def, schurBlockCoupling_def, normalCrossingPencil, normalCrossingMatrix]

/-- Upper singular value branch `(√(γ² + 4) + |γ|) / 2` of `normalCrossingMatrix γ`. -/
@[expose] noncomputable def crossingSigmaHi (γ : ℝ) : ℝ :=
  (Real.sqrt (γ ^ 2 + 4) + |γ|) / 2

/-- Definitional formula for `crossingSigmaHi`. -/
theorem crossingSigmaHi_def (γ : ℝ) :
    crossingSigmaHi γ = (Real.sqrt (γ ^ 2 + 4) + |γ|) / 2 := rfl

/-- Lower singular value branch `(√(γ² + 4) - |γ|) / 2` of `normalCrossingMatrix γ`. -/
@[expose] noncomputable def crossingSigmaLo (γ : ℝ) : ℝ :=
  (Real.sqrt (γ ^ 2 + 4) - |γ|) / 2

/-- Definitional formula for `crossingSigmaLo`. -/
theorem crossingSigmaLo_def (γ : ℝ) :
    crossingSigmaLo γ = (Real.sqrt (γ ^ 2 + 4) - |γ|) / 2 := rfl

private lemma crossingSigmaHi_pos (γ : ℝ) : 0 < crossingSigmaHi γ := by
  dsimp only [crossingSigmaHi]
  linarith [Real.sqrt_pos.mpr (show 0 < γ ^ 2 + 4 by positivity), abs_nonneg γ]

private lemma crossingSigmaLo_pos (γ : ℝ) : 0 < crossingSigmaLo γ := by
  dsimp only [crossingSigmaLo]
  have hlt : |γ| < Real.sqrt (γ ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg γ) (by linarith)
  linarith

private lemma crossingSigmaLo_le_hi (γ : ℝ) : crossingSigmaLo γ ≤ crossingSigmaHi γ := by
  dsimp only [crossingSigmaLo, crossingSigmaHi]; linarith [abs_nonneg γ]

private lemma crossingSigmaLo_mul_hi (γ : ℝ) : crossingSigmaLo γ * crossingSigmaHi γ = 1 := by
  dsimp only [crossingSigmaLo, crossingSigmaHi]
  rw [show ((Real.sqrt (γ ^ 2 + 4) - |γ|) / 2) * ((Real.sqrt (γ ^ 2 + 4) + |γ|) / 2) =
      (Real.sqrt (γ ^ 2 + 4) ^ 2 - |γ| ^ 2) / 4 by ring, Real.sq_sqrt (by positivity), sq_abs]
  ring

private lemma crossingSigmaHi_sq_eq (γ : ℝ) :
    crossingSigmaHi γ ^ 2 = (γ ^ 2 + 2 + |γ| * Real.sqrt (γ ^ 2 + 4)) / 2 := by
  dsimp only [crossingSigmaHi]
  rw [show ((Real.sqrt (γ ^ 2 + 4) + |γ|) / 2) ^ 2 =
      (Real.sqrt (γ ^ 2 + 4) ^ 2 + 2 * |γ| * Real.sqrt (γ ^ 2 + 4) + |γ| ^ 2) / 4 by ring,
    Real.sq_sqrt (by positivity), sq_abs]; ring

private lemma crossingSigmaLo_sq_eq (γ : ℝ) :
    crossingSigmaLo γ ^ 2 = (γ ^ 2 + 2 - |γ| * Real.sqrt (γ ^ 2 + 4)) / 2 := by
  dsimp only [crossingSigmaLo]
  rw [show ((Real.sqrt (γ ^ 2 + 4) - |γ|) / 2) ^ 2 =
      (Real.sqrt (γ ^ 2 + 4) ^ 2 - 2 * |γ| * Real.sqrt (γ ^ 2 + 4) + |γ| ^ 2) / 4 by ring,
    Real.sq_sqrt (by positivity), sq_abs]; ring

private lemma normalCrossingMatrix_gram_eigenvecs (γ : ℝ) (hγ : γ ≠ 0) :
    ∃ b₂ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)),
      ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ).toEuclideanLin (b₂ 0) =
        ((crossingSigmaHi γ ^ 2 : ℝ) : ℂ) • b₂ 0 ∧
      ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ).toEuclideanLin (b₂ 1) =
        ((crossingSigmaLo γ ^ 2 : ℝ) : ℂ) • b₂ 1 := by
  let rHi : ℝ := crossingSigmaHi γ ^ 2; let rLo : ℝ := crossingSigmaLo γ ^ 2
  have hmul : rHi * rLo = 1 := by
    dsimp only [rHi, rLo]; rw [← mul_pow, mul_comm, crossingSigmaLo_mul_hi, one_pow]
  have hsum : rHi + rLo = γ ^ 2 + 2 := by
    dsimp only [rHi, rLo]; rw [crossingSigmaHi_sq_eq, crossingSigmaLo_sq_eq]; ring
  let α : ℝ := 1 - rHi; let normSq : ℝ := γ ^ 2 + α ^ 2
  have hnorm_pos : 0 < normSq := by positivity
  let invN : ℝ := (Real.sqrt normSq)⁻¹
  have hinvN_sq : invN ^ 2 * normSq = 1 := by
    dsimp only [invN]; rw [inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  let u₀ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((invN * γ : ℝ) : ℂ), ((invN * α : ℝ) : ℂ)]
  let u₁ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((invN * (-α) : ℝ) : ℂ), ((invN * γ : ℝ) : ℂ)]
  let u : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![u₀, u₁]
  have hu_ortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, Complex.conj_ofReal, u₀, u₁, Fin.isValue,
        ite_true, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ite_false]
    · rw [show (((invN * γ : ℝ) : ℂ) * ((invN * γ : ℝ) : ℂ) +
          ((invN * α : ℝ) : ℂ) * ((invN * α : ℝ) : ℂ)) = ((invN ^ 2 * normSq : ℝ) : ℂ) by
          dsimp only [normSq]; push_cast; ring, hinvN_sq, Complex.ofReal_one]
    · push_cast; ring
    · push_cast; ring
    · rw [show (((invN * (-α) : ℝ) : ℂ) * ((invN * (-α) : ℝ) : ℂ) +
          ((invN * γ : ℝ) : ℂ) * ((invN * γ : ℝ) : ℂ)) = ((invN ^ 2 * normSq : ℝ) : ℂ) by
          dsimp only [normSq]; push_cast; ring, hinvN_sq, Complex.ofReal_one]
  let b₂ := (basisOfLinearIndependentOfCardEqFinrank hu_ortho.linearIndependent
    (by simp)).toOrthonormalBasis (by
      simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hu_ortho)
  have hb₀ : b₂ 0 = u₀ := by
    simp [b₂, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank, u]
  have hb₁ : b₂ 1 = u₁ := by
    simp [b₂, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank, u]
  have hgram : ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ) =
      Matrix.of ![![(1 : ℂ), (-γ : ℂ)], ![(-γ : ℂ), ((γ ^ 2 + 1 : ℝ) : ℂ)]] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [normalCrossingMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    ring
  have heig₀ : ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ).toEuclideanLin u₀ =
      (rHi : ℂ) • u₀ := by
    rw [hgram]; apply WithLp.ofLp_injective 2; ext k
    fin_cases k <;> simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, u₀]
    · dsimp only [α]; push_cast; ring
    · have hid : -γ * (invN * γ) + (γ ^ 2 + 1) * (invN * (1 - rHi)) - rHi * (invN * (1 - rHi)) =
          invN * (rHi ^ 2 - (γ ^ 2 + 2) * rHi + 1) := by ring
      rw [show rHi ^ 2 - (γ ^ 2 + 2) * rHi + 1 = 0 by nlinarith, mul_zero] at hid
      simpa [α] using congrArg Complex.ofReal (by dsimp only [α]; linarith :
        -γ * (invN * γ) + (γ ^ 2 + 1) * (invN * α) = rHi * (invN * α))
  have heig₁ : ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ).toEuclideanLin u₁ =
      (rLo : ℂ) • u₁ := by
    rw [hgram]; apply WithLp.ofLp_injective 2; ext k
    fin_cases k <;> simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, u₁]
    · have hid : 1 * (invN * (-α)) + (-γ) * (invN * γ) - rLo * (invN * (-α)) =
          invN * (rHi - 1 - γ ^ 2 - rHi * rLo + rLo) := by dsimp only [α]; ring
      rw [show rHi - 1 - γ ^ 2 - rHi * rLo + rLo = 0 by linarith, mul_zero] at hid
      simpa using congrArg Complex.ofReal (by linarith :
        1 * (invN * (-α)) + (-γ) * (invN * γ) = rLo * (invN * (-α)))
    · have hid : (-γ) * (invN * (-α)) + (γ ^ 2 + 1) * (invN * γ) - rLo * (invN * γ) =
          invN * γ * (γ ^ 2 + 2 - rHi - rLo) := by dsimp only [α]; ring
      rw [show γ ^ 2 + 2 - rHi - rLo = 0 by linarith, mul_zero] at hid
      simpa using congrArg Complex.ofReal (by linarith :
        (-γ) * (invN * (-α)) + (γ ^ 2 + 1) * (invN * γ) = rLo * (invN * γ))
  exact ⟨b₂, by rwa [hb₀], by rwa [hb₁]⟩

/-- Exact formula for all singular values of `normalCrossingPencil γ`:
`s₀ = s₁ = (√(γ² + 4) + |γ|) / 2` and `s₂ = s₃ = (√(γ² + 4) - |γ|) / 2`. -/
theorem normalCrossingPencil_singularValues (γ : ℝ) :
    (toEuclideanLin (normalCrossingPencil γ)).singularValues 0 = crossingSigmaHi γ ∧
    (toEuclideanLin (normalCrossingPencil γ)).singularValues 1 = crossingSigmaHi γ ∧
    (toEuclideanLin (normalCrossingPencil γ)).singularValues 2 = crossingSigmaLo γ ∧
    (toEuclideanLin (normalCrossingPencil γ)).singularValues 3 = crossingSigmaLo γ := by
  let P := normalCrossingPencil γ; let A := toEuclideanLin P
  let μ : Fin 4 → ℝ := ![crossingSigmaHi γ ^ 2, crossingSigmaHi γ ^ 2,
    crossingSigmaLo γ ^ 2, crossingSigmaLo γ ^ 2]
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    have hle : crossingSigmaLo γ ^ 2 ≤ crossingSigmaHi γ ^ 2 :=
      pow_le_pow_left₀ (crossingSigmaLo_pos γ).le (crossingSigmaLo_le_hi γ) 2
    fin_cases a <;> fin_cases b <;> simp_all [μ]
  have hgram_eq : (Pᴴ * P) = ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [P]; rw [normalCrossingPencil_def, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hadj_eq : LinearMap.adjoint A ∘ₗ A = (Pᴴ * P).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change toLpLin 2 2 Pᴴ ∘ₗ toLpLin 2 2 P = toLpLin 2 2 (Pᴴ * P)
    exact (Matrix.toLpLin_mul_same 2 Pᴴ P).symm
  have hbasis_exists : ∃ e : OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ∀ k : Fin 4, (LinearMap.adjoint A ∘ₗ A) (e k) = (μ k : ℂ) • e k := by
    by_cases hγ : γ = 0
    · subst hγ
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hμ1 : ∀ k : Fin 4, μ k = 1 := fun k ↦ by
        fin_cases k <;> simp [μ, crossingSigmaHi, crossingSigmaLo, hsqrt4]
      have hP_id : Pᴴ * P = 1 := by
        rw [hgram_eq]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          simp [normalCrossingMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two]
      refine ⟨(EuclideanSpace.basisFun (Fin 2 × Fin 2) ℂ).reindex finProdFinEquiv, fun k ↦ ?_⟩
      simp [hadj_eq, hP_id, hμ1 k]
    · obtain ⟨b₂, hb₀, hb₁⟩ := normalCrossingMatrix_gram_eigenvecs γ hγ
      let lift : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
        fun i j ↦ WithLp.toLp 2 fun pq ↦ b₂ i pq.1 * (if pq.2 = j then 1 else 0)
      let raw : Fin 4 → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun k ↦
        lift ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩
      have hinner_lift (i₁ i₂ j₁ j₂ : Fin 2) :
          ⟪lift i₁ j₁, lift i₂ j₂⟫_ℂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type]
        have hbi : ⟪b₂ i₁, b₂ i₂⟫_ℂ = if i₁ = i₂ then 1 else 0 :=
          orthonormal_iff_ite.mp b₂.orthonormal i₁ i₂
        have hb_exp : (b₂ i₂).ofLp 0 * (starRingEnd ℂ) ((b₂ i₁).ofLp 0) +
            (b₂ i₂).ofLp 1 * (starRingEnd ℂ) ((b₂ i₁).ofLp 1) = if i₁ = i₂ then 1 else 0 := by
          simpa [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] using hbi
        fin_cases j₁ <;> fin_cases j₂ <;>
          simp [lift, Fin.sum_univ_two, RCLike.inner_apply] <;> simpa using hb_exp
      have hraw_ortho : Orthonormal ℂ raw := by
        rw [orthonormal_iff_ite]; intro a b
        dsimp only [raw]; rw [hinner_lift]
        fin_cases a <;> fin_cases b <;> simp
      let e_raw := basisOfLinearIndependentOfCardEqFinrank hraw_ortho.linearIndependent
        (by rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]; norm_num)
      let e := e_raw.toOrthonormalBasis (by
        simpa [e_raw, coe_basisOfLinearIndependentOfCardEqFinrank] using hraw_ortho)
      have he_eq : ∀ k : Fin 4, e k = raw k := fun k ↦ by
        simp [e, e_raw, Module.Basis.coe_toOrthonormalBasis,
          coe_basisOfLinearIndependentOfCardEqFinrank]
      have hact (i j : Fin 2) (r : ℝ)
          (heig : ((normalCrossingMatrix γ)ᴴ * normalCrossingMatrix γ).toEuclideanLin (b₂ i) =
            (r : ℂ) • b₂ i) :
          (LinearMap.adjoint A ∘ₗ A) (lift i j) = (r : ℂ) • lift i j := by
        rw [hadj_eq, hgram_eq]; apply WithLp.ofLp_injective 2; ext ⟨p, q⟩
        have heig_p := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z p) heig
        simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          PiLp.smul_apply, smul_eq_mul, lift] at heig_p ⊢
        by_cases hq : q = j
        · subst hq; simpa [Matrix.one_apply, Fintype.sum_prod_type] using heig_p
        · simp [Matrix.one_apply, Fintype.sum_prod_type, hq]
      refine ⟨e, fun k ↦ ?_⟩
      rw [he_eq]; fin_cases k
      · exact hact 0 0 (crossingSigmaHi γ ^ 2) hb₀
      · exact hact 0 1 (crossingSigmaHi γ ^ 2) hb₀
      · exact hact 1 0 (crossingSigmaLo γ ^ 2) hb₁
      · exact hact 1 1 (crossingSigmaLo γ ^ 2) hb₁
  obtain ⟨e, he⟩ := hbasis_exists
  have hpos_eq : ∀ k : Fin 4, ∀ s : ℝ, 0 ≤ s → μ k = s ^ 2 → A.singularValues k = s :=
    fun k s hs hμk ↦ (sq_eq_sq₀ (A.singularValues_nonneg k) hs).mp
      ((A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he k).trans hμk)
  exact ⟨hpos_eq 0 (crossingSigmaHi γ) (crossingSigmaHi_pos γ).le rfl,
    hpos_eq 1 (crossingSigmaHi γ) (crossingSigmaHi_pos γ).le rfl,
    hpos_eq 2 (crossingSigmaLo γ) (crossingSigmaLo_pos γ).le rfl,
    hpos_eq 3 (crossingSigmaLo γ) (crossingSigmaLo_pos γ).le rfl⟩

/-- At `γ = 0`, the third singular value (`0`-based index `2`) of `normalCrossingPencil 0` equals
the second singular value (`0`-based index `1`), both equal to `1`, so it is **not** simple. -/
theorem not_isSimpleSingularValue_normalCrossingPencil_zero :
    (toEuclideanLin (normalCrossingPencil 0)).singularValues 2 =
      (toEuclideanLin (normalCrossingPencil 0)).singularValues 1 ∧
    (toEuclideanLin (normalCrossingPencil 0)).singularValues 2 = 1 ∧
    ¬ IsSimpleSingularValue (normalCrossingPencil 0) 2 := by
  obtain ⟨_, h1, h2, _⟩ := normalCrossingPencil_singularValues 0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhi : crossingSigmaHi 0 = 1 := by simp [crossingSigmaHi, hsqrt4]
  have hlo : crossingSigmaLo 0 = 1 := by simp [crossingSigmaLo, hsqrt4]
  have h21 : (toEuclideanLin (normalCrossingPencil 0)).singularValues 2 =
      (toEuclideanLin (normalCrossingPencil 0)).singularValues 1 := by rw [h1, h2, hhi, hlo]
  refine ⟨h21, by rw [h2, hlo], fun hsimple ↦ ?_⟩
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hsimple
  have h1_mem : (1 : ℕ) ∈ ({a} : Set ℕ) := ha ▸ h21.symm
  have h2_mem : (2 : ℕ) ∈ ({a} : Set ℕ) := ha ▸ rfl
  simp only [Set.mem_singleton_iff] at h1_mem h2_mem; omega

/-- The third singular value (`0`-based index `2`) of `normalCrossingPencil γ` attains its unique
global maximum `1` at `γ = 0`. -/
theorem isMax_normalCrossingPencil_singularValues_two :
    (∀ γ : ℝ, (toEuclideanLin (normalCrossingPencil γ)).singularValues 2 ≤
      (toEuclideanLin (normalCrossingPencil 0)).singularValues 2) ∧
    (∀ γ : ℝ, (toEuclideanLin (normalCrossingPencil γ)).singularValues 2 =
      (toEuclideanLin (normalCrossingPencil 0)).singularValues 2 ↔ γ = 0) := by
  have h0 : (toEuclideanLin (normalCrossingPencil 0)).singularValues 2 = 1 :=
    (not_isSimpleSingularValue_normalCrossingPencil_zero).2.1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩
  · rw [h0, (normalCrossingPencil_singularValues γ).2.2.1]; dsimp only [crossingSigmaLo]
    have hsq : Real.sqrt (γ ^ 2 + 4) ≤ |γ| + 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, sq_abs]; linarith [abs_nonneg γ]⟩
    linarith
  · rw [h0, (normalCrossingPencil_singularValues γ).2.2.1]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [crossingSigmaLo, hsqrt4]⟩
    have hsq : Real.sqrt (γ ^ 2 + 4) = |γ| + 2 := by dsimp only [crossingSigmaLo] at h; linarith
    have h2 := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by positivity), add_sq, sq_abs] at h2
    exact abs_eq_zero.mp (by linarith)

/-- At the crossing maximizer `γ = 0`, `γ ↦ s₂(normalCrossingPencil γ)` is **not differentiable**.
-/
theorem not_differentiableAt_normalCrossingPencil_singularValues_two :
    ¬ DifferentiableAt ℝ
      (fun γ : ℝ ↦ (toEuclideanLin (normalCrossingPencil γ)).singularValues 2) 0 := by
  intro hdiff
  rw [show (fun γ : ℝ ↦ (toEuclideanLin (normalCrossingPencil γ)).singularValues 2) =
    crossingSigmaLo from funext fun γ ↦ (normalCrossingPencil_singularValues γ).2.2.1] at hdiff
  have hsqrt : DifferentiableAt ℝ (fun γ : ℝ ↦ Real.sqrt (γ ^ 2 + 4)) 0 :=
    ((differentiableAt_id.pow 2).add (differentiableAt_const 4)).sqrt (by norm_num)
  have h2 := hsqrt.sub (hdiff.const_mul 2)
  rw [show ((fun γ : ℝ ↦ Real.sqrt (γ ^ 2 + 4)) - fun γ : ℝ ↦ 2 * crossingSigmaLo γ) = abs by
    ext γ; dsimp only [crossingSigmaLo, Pi.sub_apply]; ring] at h2
  exact not_differentiableAt_abs_zero h2

/-- At the crossing maximizer `γ = 0`, `γ ↦ s₂(normalCrossingPencil γ)` is **not analytic**. -/
theorem not_analyticAt_normalCrossingPencil_singularValues_two :
    ¬ AnalyticAt ℝ
      (fun γ : ℝ ↦ (toEuclideanLin (normalCrossingPencil γ)).singularValues 2) 0 :=
  fun ha ↦ not_differentiableAt_normalCrossingPencil_singularValues_two ha.differentiableAt

/-- **Remark 3.5 non-isometry witness**: at the normal crossing `γ = 0`, there exists a unit
singular pair `(u, v)` of `normalCrossingPencil 0` for `σ = 1 = s₂(0)` whose `2 × 2` block
column matrices `U = blockCols u` and `V = blockCols v` both have full rank `2` (`IsUnit U` and
`IsUnit V`), yet `Uᴴ * U ≠ Vᴴ * V`. -/
theorem exists_full_rank_isUnitSingularPair_normalCrossingPencil_zero_ne :
    ∃ (u v : Fin 2 × Fin 2 → ℂ),
      IsUnitSingularPair (normalCrossingPencil 0)
        ((toEuclideanLin (normalCrossingPencil 0)).singularValues 2) u v ∧
      (blockCols u).rank = 2 ∧
      (blockCols v).rank = 2 ∧
      (blockCols u)ᴴ * (blockCols u) ≠ (blockCols v)ᴴ * (blockCols v) := by
  let v : Fin 2 × Fin 2 → ℂ := fun pq ↦
    match pq.1, pq.2 with
    | 0, 0 => (3 / 5 : ℂ) | 0, 1 => 0
    | 1, 0 => (12 / 25 : ℂ) | 1, 1 => (16 / 25 : ℂ)
  let u : Fin 2 × Fin 2 → ℂ := fun pq ↦
    match pq.1, pq.2 with
    | 0, 0 => -(3 / 5 : ℂ) | 0, 1 => 0
    | 1, 0 => (12 / 25 : ℂ) | 1, 1 => (16 / 25 : ℂ)
  have hσ : (toEuclideanLin (normalCrossingPencil 0)).singularValues 2 = 1 :=
    (not_isSimpleSingularValue_normalCrossingPencil_zero).2.1
  have hnorm_u : ‖WithLp.toLp 2 u‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp [u]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hnorm_v : ‖WithLp.toLp 2 v‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp [v]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hMv : normalCrossingPencil 0 *ᵥ v = (1 : ℂ) • u := by
    ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [normalCrossingPencil_def, normalCrossingMatrix_def, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, u, v]
  have hMhu : (normalCrossingPencil 0)ᴴ *ᵥ u = (1 : ℂ) • v := by
    ext ⟨i, r⟩; fin_cases i <;> fin_cases r <;>
      simp [normalCrossingPencil_def, normalCrossingMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type, u, v]
  have hdetU : (blockCols u).det ≠ 0 := by rw [Matrix.det_fin_two]; simp [u]
  have hdetV : (blockCols v).det ≠ 0 := by rw [Matrix.det_fin_two]; simp [v]
  refine ⟨u, v, by rw [hσ]; exact ⟨hnorm_u, hnorm_v, by simpa using hMv, by simpa using hMhu⟩,
    by simpa using (blockCols u).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdetU.isUnit),
    by simpa using (blockCols v).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdetV.isUnit),
    fun heq ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, u, v, map_ofNat] at h01
  norm_num at h01

end NormalCrossingWitness

end Papers.arxiv_2510_18486
