module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2508_08203.AppendixResiduals
public import Papers.arxiv_2508_08203.HermitianBlockPerturbation

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Individual Column-Residual Eigenvalue Perturbation Bounds (`arXiv:2508.08203v1`)

Formalization of Part 2 of the Appendix ("Discussions", August 10, 2025) of Chi-Kwong Li and
Ren-Cang Li, *A Note on Eigenvalues of Perturbed Hermitian Matrices* (`arXiv:2508.08203v1`,
lines 753–796, `\label{eq:ri}` and `\label{eq:bdi}`), built on
`PaperLib.Analysis.Matrix.BlockPerturbation` and
`Papers.arxiv_2508_08203.HermitianBlockPerturbation` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Diagonalized Subspace Basis, Column Residuals, and Struck-Out Submatrix -/

section ColumnResiduals

variable {𝕜 ι κ ν : Type*} [RCLike 𝕜]

/-- Rotating orthonormal `X₁` by `eigenvectorUnitary` diagonalizes `X₁ᴴ * A * X₁`. -/
theorem exists_diagonalized_rayleigh_basis [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (hX₁ : X₁ᴴ * X₁ = 1) :
    ∃ (Q : unitaryGroup κ 𝕜) (μ : κ → ℝ),
      (X₁ * (Q : Matrix κ κ 𝕜))ᴴ * (X₁ * (Q : Matrix κ κ 𝕜)) = 1 ∧
      (X₁ * (Q : Matrix κ κ 𝕜))ᴴ * A * (X₁ * (Q : Matrix κ κ 𝕜)) =
        diagonal (RCLike.ofReal ∘ μ) := by
  let hH₁ := isHermitian_rayleigh hA X₁; let Q := hH₁.eigenvectorUnitary
  exact ⟨Q, hH₁.eigenvalues,
    by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X₁ᴴ X₁, hX₁, Matrix.one_mul,
         ← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem Q.property,
    by simpa [conjTranspose_mul, Matrix.mul_assoc, Unitary.conjStarAlgAut_apply,
         star_eq_conjTranspose, Q] using hH₁.conjStarAlgAut_star_eigenvectorUnitary⟩

/-- Column eigen-residual `r_i = A x_i - (μ i) x_i` for the `i`-th column `x_i` of `X₁`. -/
noncomputable def colResidual [Fintype ι] (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜) (μ : κ → ℝ)
    (i : κ) : ι → 𝕜 := A *ᵥ (fun r ↦ X₁ r i) - (μ i : 𝕜) • (fun r ↦ X₁ r i)

/-- Definitional expansion of `colResidual`. -/
theorem colResidual_def [Fintype ι] (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜) (μ : κ → ℝ) (i : κ) :
    colResidual A X₁ μ i = A *ᵥ (fun r ↦ X₁ r i) - (μ i : 𝕜) • (fun r ↦ X₁ r i) := by rfl

/-- Entrywise evaluation of `colResidual`. -/
@[simp, grind =] theorem colResidual_apply [Fintype ι] (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜)
    (μ : κ → ℝ) (i : κ) (r : ι) :
    colResidual A X₁ μ i r = (A *ᵥ (fun s ↦ X₁ s i)) r - (μ i : 𝕜) * X₁ r i := by rfl

/-- The `i`-th column `ε_i` of the off-diagonal coupling matrix `E = X₂ᴴ * A * X₁`. -/
noncomputable def offDiagCol [Fintype ι] (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜)
    (X₂ : Matrix ι ν 𝕜) (i : κ) : ν → 𝕜 := fun b ↦ (X₂ᴴ * A * X₁) b i

/-- Definitional expansion of `offDiagCol`. -/
theorem offDiagCol_def [Fintype ι] (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (i : κ) : offDiagCol A X₁ X₂ i = fun b ↦ (X₂ᴴ * A * X₁) b i := by rfl

/-- Entrywise evaluation of `offDiagCol`. -/
@[simp, grind =] theorem offDiagCol_apply [Fintype ι] (A : Matrix ι ι 𝕜) (X₁ : Matrix ι κ 𝕜)
    (X₂ : Matrix ι ν 𝕜) (i : κ) (b : ν) : offDiagCol A X₁ X₂ i b = (X₂ᴴ * A * X₁) b i := by rfl

/-- The `ℓ²` operator norm of a 1-column matrix equals the `ℓ²` norm of its column. -/
theorem l2_opNorm_col_matrix {α : Type*} [Fintype α] (u : α → 𝕜) :
    ‖Matrix.of (fun r (_ : Unit) ↦ u r)‖ = ‖WithLp.toLp 2 u‖ := by
  let M : Matrix α Unit 𝕜 := Matrix.of fun r _ ↦ u r
  have hMM : Mᴴ * M = diagonal (fun _ : Unit ↦ ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : 𝕜)) := by
    ext a b; simp only [M, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      diagonal_apply, Subsingleton.elim a b, ite_true, EuclideanSpace.norm_sq_eq]; push_cast
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← RCLike.conj_mul (u r), ← RCLike.star_def]
  nlinarith [norm_nonneg M, norm_nonneg (WithLp.toLp 2 u), show ‖M‖ * ‖M‖ =
    ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ by
      rw [← l2_opNorm_conjTranspose_mul_self M, hMM, Matrix.l2_opNorm_diagonal, pi_norm_const]
      simp [sq]]

/-- Column `i` of `A * X₁ - X₁ * (X₁ᴴ * A * X₁)` equals `colResidual A X₁ μ i`. -/
theorem rayleighResidual_submatrix_col_eq_colResidual [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} {X₁ : Matrix ι κ 𝕜} {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) :
    (A * X₁ - X₁ * (X₁ᴴ * A * X₁)).submatrix id (fun _ : Unit ↦ i) =
      Matrix.of (fun r (_ : Unit) ↦ colResidual A X₁ μ i r) := by
  ext r _; rw [submatrix_apply, id_eq, Matrix.sub_apply, hdiag, Matrix.mul_apply,
    Matrix.mul_diagonal]; simp [colResidual_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- The Euclidean norm of `r_i` equals the `ℓ²` operator norm of column `i` of `R`. -/
theorem norm_colResidual_eq_l2_opNorm_submatrix [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} {X₁ : Matrix ι κ 𝕜} {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) :
    ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ =
      ‖(A * X₁ - X₁ * (X₁ᴴ * A * X₁)).submatrix id (fun _ : Unit ↦ i)‖ :=
  (l2_opNorm_col_matrix _).symm.trans
    (congrArg _ (rayleighResidual_submatrix_col_eq_colResidual hdiag i).symm)

/-- Columnwise norm identity: `‖r_i‖₂ = ‖ε_i‖₂`. -/
theorem norm_colResidual_eq_norm_offDiagCol [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] {A : Matrix ι ι 𝕜} {X₁ : Matrix ι κ 𝕜}
    {X₂ : Matrix ι ν 𝕜} (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) :
    ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ = ‖WithLp.toLp 2 (offDiagCol A X₁ X₂ i)‖ := by
  let R := A * X₁ - X₁ * (X₁ᴴ * A * X₁)
  rw [norm_colResidual_eq_l2_opNorm_submatrix hdiag i,
    ← l2_opNorm_conjTranspose_mul_of_mul_conjTranspose_eq_one hX₂,
    show (fromCols X₁ X₂)ᴴ * (R.submatrix id (fun _ : Unit ↦ i)) =
      ((fromCols X₁ X₂)ᴴ * R).submatrix id (fun _ : Unit ↦ i) from by
        ext a _; simp [Matrix.mul_apply],
    fromCols_conjTranspose_mul_rayleighResidual X₁ X₂ hX₁,
    show (fromRows (0 : Matrix κ κ 𝕜) (X₂ᴴ * A * X₁)).submatrix id (fun _ : Unit ↦ i) =
      fromRows (0 : Matrix κ Unit 𝕜) (Matrix.of fun b (_ : Unit) ↦ offDiagCol A X₁ X₂ i b)
      from by ext (a | b) _ <;> rfl, l2_opNorm_fromRows_zero, l2_opNorm_col_matrix]

/-- Embedding of `{a : κ // a ≠ i} ⊕ ν` into `κ ⊕ ν` striking out `i : κ`. -/
@[expose] def embWithout (i : κ) : {a : κ // a ≠ i} ⊕ ν ↪ κ ⊕ ν :=
  Function.Embedding.sumMap ⟨Subtype.val, Subtype.val_injective⟩ (Function.Embedding.refl ν)

/-- Left-summand evaluation of `embWithout`. -/
@[simp, grind =] theorem embWithout_apply_inl (i : κ) (a : {a : κ // a ≠ i}) :
    embWithout (ν := ν) i (Sum.inl a) = Sum.inl a.1 := by rfl

/-- Right-summand evaluation of `embWithout`. -/
@[simp, grind =] theorem embWithout_apply_inr (i : κ) (b : ν) :
    embWithout (ν := ν) i (Sum.inr b) = Sum.inr b := by rfl

/-- The `(N - 1) × (N - 1)` struck-out submatrix `Ĥ_i` of `Xᴴ * A * X` is Hermitian. -/
theorem isHermitian_struckOut [Fintype ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜) (i : κ) :
    (((fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂).submatrix
      (embWithout i) (embWithout i)).IsHermitian :=
  (isHermitian_rayleigh hA (fromCols X₁ X₂)).submatrix (embWithout i)

/-- Equivalence partitioning `κ ⊕ ν` into `i : κ` and `{a : κ // a ≠ i} ⊕ ν`. -/
@[expose] def splitAtEquiv [DecidableEq κ] (i : κ) : Unit ⊕ ({a : κ // a ≠ i} ⊕ ν) ≃ κ ⊕ ν where
  toFun | .inl () => .inl i | .inr (.inl a) => .inl a.1 | .inr (.inr b) => .inr b
  invFun | .inl a => if h : a = i then .inl () else .inr (.inl ⟨a, h⟩) | .inr b => .inr (.inr b)
  left_inv | .inl () => by simp | .inr (.inl ⟨_, ha⟩) => by simp [ha] | .inr (.inr _) => rfl
  right_inv | .inl a => by by_cases h : a = i <;> simp [h] | .inr _ => rfl

/-- First-summand evaluation of `splitAtEquiv`. -/
@[simp, grind =] theorem splitAtEquiv_inl [DecidableEq κ] (i : κ) (u : Unit) :
    splitAtEquiv (ν := ν) i (Sum.inl u) = Sum.inl i := by rfl

/-- Second-summand left evaluation of `splitAtEquiv`. -/
@[simp, grind =] theorem splitAtEquiv_inr_inl [DecidableEq κ] (i : κ) (a : {a : κ // a ≠ i}) :
    splitAtEquiv (ν := ν) i (Sum.inr (Sum.inl a)) = Sum.inl a.1 := by rfl

/-- Second-summand right evaluation of `splitAtEquiv`. -/
@[simp, grind =] theorem splitAtEquiv_inr_inr [DecidableEq κ] (i : κ) (b : ν) :
    splitAtEquiv (ν := ν) i (Sum.inr (Sum.inr b)) = Sum.inr b := by rfl

/-- On the right summand, `splitAtEquiv` agrees with `embWithout`. -/
theorem splitAtEquiv_inr_eq_embWithout [DecidableEq κ] (i : κ) (z : {a : κ // a ≠ i} ⊕ ν) :
    splitAtEquiv (ν := ν) i (Sum.inr z) = embWithout i z := by rcases z with a | b <;> rfl

private lemma charpoly_unique_of {α : Type*} [Fintype α] [DecidableEq α] [Unique α] (c : 𝕜) :
    (Matrix.of fun (_ _ : α) ↦ c).charpoly = Polynomial.X - Polynomial.C c := by
  rw [show (Matrix.of fun (_ _ : α) ↦ c) = diagonal fun _ : α ↦ c from by
    ext a b; simp [Unique.eq_default a, Unique.eq_default b], charpoly_diagonal]; simp

private lemma eigenvalues_unique_ofReal {α : Type*} [Fintype α] [DecidableEq α] [Unique α]
    {M : Matrix α α 𝕜} (hM : M.IsHermitian) (r : ℝ)
    (hMr : M = Matrix.of fun (_ _ : α) ↦ (r : 𝕜)) :
    (∀ u : α, hM.eigenvalues u = r) ∧ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = r := by
  have hl := list_ofFn_eigenvalues₀_eq hM (l := [r]) (by norm_num)
    (by rw [hMr, charpoly_unique_of]; simp)
  exact ⟨fun u ↦ by
    have hm := Multiset.mem_map_of_mem hM.eigenvalues (Finset.mem_univ u)
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, hl] at hm; simpa using hm,
    eigenvalues₀_getElem_eq_of_list hl ⟨0, Fintype.card_pos⟩ r rfl⟩

/-- The `1 × 1` matrix with real scalar `r` over `𝕜` is Hermitian. -/
theorem isHermitian_unit_ofReal (r : ℝ) : (Matrix.of fun (_ _ : Unit) ↦ (r : 𝕜)).IsHermitian :=
  (show (Matrix.of fun (_ _ : Unit) ↦ (r : 𝕜)) = diagonal fun _ : Unit ↦ (r : 𝕜) from by
    ext a b; simp [Subsingleton.elim a b]) ▸ isHermitian_diagonal_ofReal _

/-- The unique eigenvalue of `Matrix.of fun (_ _ : Unit) ↦ (r : 𝕜)` is `r`. -/
theorem eigenvalues_unit_ofReal (r : ℝ) (u : Unit) :
    (isHermitian_unit_ofReal (𝕜 := 𝕜) r).eigenvalues u = r :=
  (eigenvalues_unique_ofReal (isHermitian_unit_ofReal (𝕜 := 𝕜) r) r rfl).1 u

/-- Reindexing `Xᴴ * A * X` by `splitAtEquiv i` produces `fromBlocks (μ i) ε̃ᴴ ε̃ Ĥ_i`. -/
theorem fromCols_rayleigh_submatrix_splitAtEquiv [Fintype ι] [DecidableEq κ] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) :
    let εtilde : Matrix ({a : κ // a ≠ i} ⊕ ν) Unit 𝕜 :=
      fromRows 0 (Matrix.of fun b (_ : Unit) ↦ offDiagCol A X₁ X₂ i b)
    ((fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂).submatrix (splitAtEquiv i) (splitAtEquiv i) =
      fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (μ i : 𝕜)) εtildeᴴ εtilde
        (((fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂).submatrix (embWithout i) (embWithout i)) := by
  intro εtilde; have hXAX := fromCols_conjTranspose_mul_mul_fromCols hA X₁ X₂; rw [hdiag] at hXAX
  ext p q; rcases p with ⟨⟩ | (⟨a, ha⟩ | b) <;> rcases q with ⟨⟩ | (⟨a', ha'⟩ | b')
  · simp [hXAX]
  · simp [hXAX, εtilde, Ne.symm ha']
  · simp only [submatrix_apply, splitAtEquiv_inl, splitAtEquiv_inr_inr, hXAX, fromBlocks_apply₁₂,
      εtilde, conjTranspose_apply, fromRows_apply_inr, Matrix.of_apply, offDiagCol_apply]
  · simp [hXAX, εtilde, ha]
  all_goals simp [hXAX, εtilde]

/-- The `ℓ²` operator norm of `εtilde` equals `‖WithLp.toLp 2 r_i‖`. -/
theorem l2_opNorm_splitAt_offDiag_eq_norm_colResidual [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] {A : Matrix ι ι 𝕜} (X₁ : Matrix ι κ 𝕜)
    (X₂ : Matrix ι ν 𝕜) (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) :
    ‖fromRows (0 : Matrix {a : κ // a ≠ i} Unit 𝕜)
        (Matrix.of fun b (_ : Unit) ↦ offDiagCol A X₁ X₂ i b)‖ =
      ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ :=
  (l2_opNorm_fromRows_zero _).trans ((l2_opNorm_col_matrix _).trans
    (norm_colResidual_eq_norm_offDiagCol hX₁ hX₂ hdiag i).symm)

end ColumnResiduals

/-! ### 2. Repaired Individual-Column Bounds and Sufficient Conditions -/

section RepairedBDI

variable {𝕜 ι κ ν : Type*} [RCLike 𝕜]

/-- Cardinality equality between the `1 + (N - 1)` split index type and `ι`. -/
theorem card_splitAt_eq_of_fromCols_unitary [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {X₁ : Matrix ι κ 𝕜} {X₂ : Matrix ι ν 𝕜}
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (i : κ) :
    Fintype.card (Unit ⊕ ({a : κ // a ≠ i} ⊕ ν)) = Fintype.card ι :=
  (Fintype.card_congr (splitAtEquiv (ν := ν) i)).trans (card_sum_eq_of_fromCols_unitary hX₁ hX₂)

/-- Equality of `Matrix.liLiBound` applied to `‖ε_i‖` and `‖r_i‖`. -/
theorem liLiBound_offDiagCol_eq_colResidual [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜)
    (X₂ : Matrix ι ν 𝕜) (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ)
    [Nonempty ({a : κ // a ≠ i} ⊕ ν)] :
    Matrix.liLiBound (spectralDist (μ i) (isHermitian_struckOut hA X₁ X₂ i))
        ‖WithLp.toLp 2 (offDiagCol A X₁ X₂ i)‖ =
      Matrix.liLiBound (spectralDist (μ i) (isHermitian_struckOut hA X₁ X₂ i))
        ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ :=
  norm_colResidual_eq_norm_offDiagCol hX₁ hX₂ hdiag i ▸ rfl

/-- **Repaired individual-column residual bound**: at any index `k` where `diag(μ i, Ĥ_i)` has
eigenvalue `μ i`, `|λ_k(A) - μ_i| ≤ 2 ‖r_i‖² / (η̂_i + √(η̂_i² + 4 ‖r_i‖²))`. -/
theorem appendix_column_residual_bound [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜)
    (X₂ : Matrix ι ν 𝕜) (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ)
    [Nonempty ({a : κ // a ≠ i} ⊕ ν)] (k : Fin (Fintype.card ι))
    (hk : ((isHermitian_unit_ofReal (𝕜 := 𝕜) (μ i)).fromBlocks_zero
        (isHermitian_struckOut hA X₁ X₂ i)).eigenvalues₀
          (Fin.cast (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ i).symm k) = μ i) :
    |hA.eigenvalues₀ k - μ i| ≤
      Matrix.liLiBound (spectralDist (μ i) (isHermitian_struckOut hA X₁ X₂ i))
        ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ := by
  let hD₁ := isHermitian_unit_ofReal (𝕜 := 𝕜) (μ i); let hHhat := isHermitian_struckOut hA X₁ X₂ i
  let εtilde : Matrix ({a : κ // a ≠ i} ⊕ ν) Unit 𝕜 :=
    fromRows 0 (Matrix.of fun b (_ : Unit) ↦ offDiagCol A X₁ X₂ i b)
  let k' := Fin.cast (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ i).symm k
  have hblock : (hD₁.fromBlocks_conjTranspose hHhat εtilde).eigenvalues₀ k' = hA.eigenvalues₀ k :=
    (congrFun (IsHermitian.eigenvalues₀_congr (fromCols_rayleigh_submatrix_splitAtEquiv hA X₁ X₂
      hdiag i).symm _ _) k').trans ((eigenvalues₀_submatrix_equiv
      (isHermitian_rayleigh hA (fromCols X₁ X₂)) (splitAtEquiv (ν := ν) i) k').trans
      (eigenvalues₀_fromCols_conjTranspose_mul_mul hA hX₁ hX₂ _))
  have hgap : hD₁.blockEigenGap hHhat k' = spectralDist (μ i) hHhat := by
    rw [blockEigenGap_eq_ite_spectralDist, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨(), by rw [eigenvalues_unit_ofReal, hk]⟩ h, hk]
  have hmain := hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap εtilde hD₁ hHhat k'
  rwa [hblock, hk, hgap,
    l2_opNorm_splitAt_offDiag_eq_norm_colResidual X₁ X₂ hX₁ hX₂ hdiag i] at hmain

/-- Existence of an index `k` at which `diag(μ i, Ĥ_i)` has eigenvalue `μ i`. -/
theorem appendix_column_residual_exists_index [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜) (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (μ : κ → ℝ) (i : κ) :
    ∃ k : Fin (Fintype.card ι), ((isHermitian_unit_ofReal (𝕜 := 𝕜) (μ i)).fromBlocks_zero
        (isHermitian_struckOut hA X₁ X₂ i)).eigenvalues₀
          (Fin.cast (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ i).symm k) = μ i := by
  let hD₁ := isHermitian_unit_ofReal (𝕜 := 𝕜) (μ i); let hHhat := isHermitian_struckOut hA X₁ X₂ i
  obtain ⟨k', -, hk'⟩ := Multiset.mem_map.mp (by
    rw [map_eigenvalues₀_fromBlocks_zero hD₁ hHhat, Multiset.mem_add,
      map_eigenvalues₀_eq_map_eigenvalues]; exact Or.inl (by simp [eigenvalues_unit_ofReal]) :
    μ i ∈ Finset.univ.val.map (hD₁.fromBlocks_zero hHhat).eigenvalues₀)
  exact ⟨Fin.cast (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ i) k', by rwa [Fin.cast_cast]⟩

/-- When `Fintype.card κ = 1`, `spectralDist μ Ĥ_i` equals `spectralDist μ (X₂ᴴ * A * X₂)`. -/
theorem spectralDist_struckOut_eq_of_card_eq_one [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] [Nonempty ν] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜) (μ : ℝ) (i : κ) (hcard : Fintype.card κ = 1) :
    spectralDist μ (isHermitian_struckOut hA X₁ X₂ i) =
      spectralDist μ (isHermitian_rayleigh hA X₂) := by
  have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have : IsEmpty {a : κ // a ≠ i} := ⟨fun a ↦ a.2 (Subsingleton.elim a.1 i)⟩
  let e : ν ≃ {a : κ // a ≠ i} ⊕ ν := ⟨Sum.inr, Sum.elim isEmptyElim id, fun _ ↦ rfl,
    Sum.rec isEmptyElim fun _ ↦ rfl⟩
  exact spectralDist_of_charpoly_eq μ _ _ (by
    rw [← charpoly_reindex e.symm, reindex_apply, Equiv.symm_symm,
      show (((fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂).submatrix
        (embWithout i) (embWithout i)).submatrix e e = X₂ᴴ * A * X₂ from by
        rw [fromCols_conjTranspose_mul_mul_fromCols hA X₁ X₂]; ext _ _; rfl])

/-- **Sufficient condition 1 (`card κ = 1`)**: when `Fintype.card κ = 1`, the individual-column
residual bound holds unconditionally at the unperturbed index `j`. -/
theorem appendix_column_residual_bound_of_card_eq_one [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Nonempty ν] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) (hcard : Fintype.card κ = 1)
    (j : Fin (Fintype.card (κ ⊕ ν))) (hj : ((isHermitian_rayleigh hA X₁).fromBlocks_zero
      (isHermitian_rayleigh hA X₂)).eigenvalues₀ j = μ i) :
    |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) j) - μ i| ≤
      Matrix.liLiBound (spectralDist (μ i) (isHermitian_struckOut hA X₁ X₂ i))
        ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ := by
  have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have : IsEmpty {a : κ // a ≠ i} := ⟨fun a ↦ a.2 (Subsingleton.elim a.1 i)⟩
  let e : Unit ⊕ ({a : κ // a ≠ i} ⊕ ν) ≃ κ ⊕ ν :=
    ⟨Sum.elim (fun _ ↦ Sum.inl i) (Sum.elim isEmptyElim Sum.inr),
      Sum.elim (fun _ ↦ Sum.inl ()) (fun b ↦ Sum.inr (Sum.inr b)),
      Sum.rec (fun _ ↦ rfl) (Sum.rec isEmptyElim fun _ ↦ rfl),
      Sum.rec (fun a ↦ by simp [Subsingleton.elim a i]) fun _ ↦ rfl⟩
  have hsub : (fromBlocks (X₁ᴴ * A * X₁) (0 : Matrix κ ν 𝕜) (0 : Matrix ν κ 𝕜)
        (X₂ᴴ * A * X₂)).submatrix e e = fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (μ i : 𝕜)) 0 0
        (((fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂).submatrix (embWithout i) (embWithout i)) := by
    have hXAX := fromCols_conjTranspose_mul_mul_fromCols hA X₁ X₂
    ext p q; rcases p with ⟨⟩ | (a | b₁) <;> rcases q with ⟨⟩ | (a' | b₂) <;>
      first | exact isEmptyElim a | exact isEmptyElim a' | simp [e, hdiag, hXAX]
  exact appendix_column_residual_bound hA X₁ X₂ hX₁ hX₂ hdiag i
    (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) j) ((congrFun
      (IsHermitian.eigenvalues₀_congr hsub.symm _ _) _).trans ((eigenvalues₀_submatrix_equiv
        ((isHermitian_rayleigh hA X₁).fromBlocks_zero (isHermitian_rayleigh hA X₂)) e _).trans
        (by simp only [Fin.cast_cast, Fin.cast_eq_self, hj])))

private lemma lt_eigenvalues₀_iff_of_norm_sub_lt {α : Type*} [Fintype α] [DecidableEq α]
    {B C : Matrix α α 𝕜} (hB : B.IsHermitian) (hC : C.IsHermitian) {c : ℝ}
    (r : Fin (Fintype.card α)) (hgap : ‖B - C‖ < |hB.eigenvalues₀ r - c|) :
    (c < hC.eigenvalues₀ r ↔ c < hB.eigenvalues₀ r) ∧ hC.eigenvalues₀ r ≠ c := by
  obtain ⟨_, _⟩ := abs_le.mp (hB.abs_eigenvalues₀_sub_le_norm hC r)
  rcases lt_trichotomy (hB.eigenvalues₀ r) c with hlt | heq | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hgap; have : hC.eigenvalues₀ r < c := by linarith
    exact ⟨iff_of_false this.not_gt hlt.not_gt, this.ne⟩
  · rw [heq, sub_self, abs_zero] at hgap; exact absurd hgap (norm_nonneg _).not_gt
  · rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hgap; have : c < hC.eigenvalues₀ r := by linarith
    exact ⟨iff_of_true this hgt, this.ne'⟩

private lemma map_eigenvalues_diagonal_eq {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α 𝕜} (hB : B.IsHermitian) {d : α → ℝ} (hd : B = diagonal (RCLike.ofReal ∘ d)) :
    Finset.univ.val.map hB.eigenvalues = Finset.univ.val.map d := by
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  rw [Multiset.map_map, Multiset.map_map, ← hB.roots_charpoly_eq_eigenvalues,
    congrArg Matrix.charpoly hd, charpoly_diagonal, Polynomial.roots_prod] <;>
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma fin_val_eq_card_filter_gt_of_count_eq_one {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f)
    {t : ℝ} {j : Fin N} (hfj : f j = t) (hcnt : Multiset.count t (Finset.univ.val.map f) = 1) :
    j.val = ((Finset.univ.val.map f).filter (t < ·)).card := by
  have huniv : ∀ p : Fin N, f p = t → p = j := fun p hfp ↦ by_contra fun hpj ↦ by
    have hle := Multiset.count_le_of_le t (Multiset.map_le_map (f := f)
      (Finset.val_le_iff.mpr (Finset.subset_univ {p, j})))
    rw [Finset.insert_val_of_notMem (by simpa using hpj), Finset.singleton_val, Multiset.map_cons,
      Multiset.map_singleton, hfp, hfj, Multiset.count_cons_self, Multiset.count_singleton_self]
      at hle; omega
  have hlt_eq : (Finset.univ.filter fun p : Fin N ↦ t < f p) = Finset.Iio j := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun hp ↦ by_contra fun hle ↦ hp.not_ge ((hf (not_lt.mp hle)).trans_eq hfj),
      fun hp ↦ lt_of_le_of_ne (hfj ▸ hf hp.le) fun h ↦ hp.ne (huniv p h.symm)⟩
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, ← Finset.card_def]
  exact ((congrArg Finset.card hlt_eq).trans (Fin.card_Iio j)).symm

private lemma map_univ_eq_cons_subtype [Fintype κ] [DecidableEq κ] (i : κ) (μ : κ → ℝ) :
    Finset.univ.val.map μ = μ i ::ₘ Finset.univ.val.map (fun a : {a : κ // a ≠ i} ↦ μ a.1) := by
  have hmap : (Finset.univ : Finset {a : κ // a ≠ i}).image Subtype.val = Finset.univ.erase i := by
    ext a; simp [and_comm]
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.insert_val_of_notMem
    (Finset.notMem_erase i _), Multiset.map_cons, ← hmap, Finset.image_val_of_injOn
    Subtype.val_injective.injOn, Multiset.map_map]; rfl

private lemma count_one_and_filter_gt_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {M₁ : Matrix α α 𝕜} (hM₁ : M₁.IsHermitian) {M₂ : Matrix β β 𝕜}
    (hM₂ : M₂.IsHermitian) {μ₀ : ℝ}
    (hms : Finset.univ.val.map hM₁.eigenvalues₀ = μ₀ ::ₘ Finset.univ.val.map hM₂.eigenvalues₀)
    (hnot : ∀ r, hM₂.eigenvalues₀ r ≠ μ₀) :
    Multiset.count μ₀ (Finset.univ.val.map hM₁.eigenvalues₀) = 1 ∧
    ((Finset.univ.val.map hM₁.eigenvalues₀).filter (μ₀ < ·)).card =
      ((Finset.univ.val.map hM₂.eigenvalues₀).filter (μ₀ < ·)).card :=
  ⟨by rw [hms, Multiset.count_cons_self, Multiset.count_eq_zero.mpr fun hm ↦ by
        obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp hm; exact hnot r hr],
   by rw [hms, Multiset.filter_cons_of_neg _ (lt_irrefl _), Multiset.filter_map,
        Multiset.card_map]⟩

/-- **Sufficient condition 2 (strict separation beyond `‖E_hat‖`)**: when `μ i` is separated by
strictly more than `‖E_hat‖` from every other `μ a` (`a ≠ i`) and every eigenvalue of `H₂`, no
eigenvalue of `Ĥ_i` crosses `μ i`, so the bound holds at the unperturbed index `j`. -/
theorem appendix_column_residual_bound_of_sep_gt_norm [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Nonempty ν] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (X₁ : Matrix ι κ 𝕜) (X₂ : Matrix ι ν 𝕜)
    (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
    (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) {μ : κ → ℝ}
    (hdiag : X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ)) (i : κ) (hsep₁ : ∀ a : κ, a ≠ i →
      ‖(X₂ᴴ * A * X₁).submatrix id (Subtype.val : {a : κ // a ≠ i} → κ)‖ < |μ i - μ a|)
    (hsep₂ : ∀ b : ν,
      ‖(X₂ᴴ * A * X₁).submatrix id (Subtype.val : {a : κ // a ≠ i} → κ)‖ <
        |μ i - (isHermitian_rayleigh hA X₂).eigenvalues b|) (j : Fin (Fintype.card (κ ⊕ ν)))
    (hj : ((isHermitian_rayleigh hA X₁).fromBlocks_zero
      (isHermitian_rayleigh hA X₂)).eigenvalues₀ j = μ i) :
    |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) j) - μ i| ≤
      Matrix.liLiBound (spectralDist (μ i) (isHermitian_struckOut hA X₁ X₂ i))
        ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ := by
  rcases isEmpty_or_nonempty {a : κ // a ≠ i} with hEmpty | _
  · exact appendix_column_residual_bound_of_card_eq_one hA X₁ X₂ hX₁ hX₂ hdiag i
      (Fintype.card_eq_one_iff.mpr ⟨i, fun a ↦ by_contra fun h ↦ hEmpty.false ⟨a, h⟩⟩) j hj
  let κ' := {a : κ // a ≠ i}; let μ' : κ' → ℝ := fun a ↦ μ a.1
  let H₁_rest : Matrix κ' κ' 𝕜 := diagonal (RCLike.ofReal ∘ μ')
  let hH₁_rest := isHermitian_diagonal_ofReal (𝕜 := 𝕜) μ'
  let hH₁ := isHermitian_rayleigh hA X₁; let hH₂ := isHermitian_rayleigh hA X₂
  let hHhat := isHermitian_struckOut hA X₁ X₂ i
  let E_hat : Matrix ν κ' 𝕜 := (X₂ᴴ * A * X₁).submatrix id Subtype.val
  have hHhat_eq : ((fromCols X₁ X₂)ᴴ * A * fromCols X₁ X₂).submatrix
      (embWithout i) (embWithout i) = fromBlocks H₁_rest E_hatᴴ E_hat (X₂ᴴ * A * X₂) := by
    have hXAX := fromCols_conjTranspose_mul_mul_fromCols hA X₁ X₂; rw [hdiag] at hXAX
    ext p q; rcases p with a | b₁ <;> rcases q with a' | b₂ <;>
      simp [hXAX, H₁_rest, μ', E_hat, diagonal_apply, Subtype.val_inj]
  let hHatTil := hH₁_rest.fromBlocks_zero hH₂; let hTil := hH₁.fromBlocks_zero hH₂
  let hDiagHat := (isHermitian_unit_ofReal (𝕜 := 𝕜) (μ i)).fromBlocks_zero hHhat
  have hdiff_norm : ‖fromBlocks H₁_rest 0 0 (X₂ᴴ * A * X₂) - ((fromCols X₁ X₂)ᴴ * A *
        fromCols X₁ X₂).submatrix (embWithout i) (embWithout i)‖ = ‖E_hat‖ := by
    rw [hHhat_eq, show fromBlocks H₁_rest 0 0 (X₂ᴴ * A * X₂) - fromBlocks H₁_rest E_hatᴴ E_hat
      (X₂ᴴ * A * X₂) = fromBlocks (0 : Matrix κ' κ' 𝕜) (-E_hat)ᴴ (-E_hat) 0 from by
        ext (a | b) (a' | b') <;> simp, l2_opNorm_fromBlocks_offDiag, norm_neg]
  have hms_H₁_rest := map_eigenvalues_diagonal_eq hH₁_rest rfl
  have hsep_hatTil : ∀ r : Fin (Fintype.card (κ' ⊕ ν)),
      ‖E_hat‖ < |hHatTil.eigenvalues₀ r - μ i| := fun r ↦ by
    rcases blockEigenvalues_mem_union hH₁_rest hH₂ r with ⟨a, ha⟩ | ⟨b, hb⟩
    · obtain ⟨a', -, ha'⟩ := Multiset.mem_map.mp
        (hms_H₁_rest ▸ ha ▸ Multiset.mem_map_of_mem hH₁_rest.eigenvalues (Finset.mem_univ a))
      rw [← ha', abs_sub_comm]; exact hsep₁ a'.1 a'.2
    · rw [← hb, abs_sub_comm]; exact hsep₂ b
  have hweyl : ∀ r : Fin (Fintype.card (κ' ⊕ ν)),
      (μ i < hHhat.eigenvalues₀ r ↔ μ i < hHatTil.eigenvalues₀ r) ∧ hHhat.eigenvalues₀ r ≠ μ i :=
    fun r ↦ lt_eigenvalues₀_iff_of_norm_sub_lt hHatTil hHhat r (hdiff_norm.symm ▸ hsep_hatTil r)
  have hms_til : Finset.univ.val.map hTil.eigenvalues₀ =
      μ i ::ₘ Finset.univ.val.map hHatTil.eigenvalues₀ := by
    rw [map_eigenvalues₀_eq_map_eigenvalues, map_eigenvalues_fromBlocks_zero hH₁ hH₂,
      map_eigenvalues_diagonal_eq hH₁ hdiag, map_univ_eq_cons_subtype i μ, Multiset.cons_add,
      map_eigenvalues₀_eq_map_eigenvalues, map_eigenvalues_fromBlocks_zero hH₁_rest hH₂,
      hms_H₁_rest]
  have hms_diagHat : Finset.univ.val.map hDiagHat.eigenvalues₀ =
      μ i ::ₘ Finset.univ.val.map hHhat.eigenvalues₀ := by
    rw [map_eigenvalues₀_fromBlocks_zero (isHermitian_unit_ofReal (𝕜 := 𝕜) (μ i)) hHhat,
      map_eigenvalues₀_eq_map_eigenvalues, show (Finset.univ : Finset Unit).val = {()} from rfl,
      Multiset.map_singleton, eigenvalues_unit_ofReal, Multiset.singleton_add]
  obtain ⟨hcnt_til, hgt_til⟩ := count_one_and_filter_gt_eq hTil hHatTil hms_til fun r hr ↦ by
    have hlt := hsep_hatTil r; rw [hr, sub_self, abs_zero] at hlt; exact hlt.not_ge (norm_nonneg _)
  obtain ⟨hcnt_diagHat, hgt_diagHat⟩ :=
    count_one_and_filter_gt_eq hDiagHat hHhat hms_diagHat fun r ↦ (hweyl r).2
  have hcard_gt_eq : ((Finset.univ.val.map hDiagHat.eigenvalues₀).filter (μ i < ·)).card =
      ((Finset.univ.val.map hTil.eigenvalues₀).filter (μ i < ·)).card := by
    rw [hgt_diagHat, hgt_til, Multiset.filter_map, Multiset.filter_map, Multiset.card_map,
      Multiset.card_map]; congr 2; ext r; exact (hweyl r).1
  obtain ⟨k', -, hk'⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (by omega : 0 < Multiset.count (μ i) (Finset.univ.val.map hDiagHat.eigenvalues₀)))
  let k := Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) j
  exact appendix_column_residual_bound hA X₁ X₂ hX₁ hX₂ hdiag i k ((Fin.ext (by
    simp only [Fin.val_cast, k]; rw [fin_val_eq_card_filter_gt_of_count_eq_one
      hTil.eigenvalues₀_antitone hj hcnt_til, ← hcard_gt_eq,
      fin_val_eq_card_filter_gt_of_count_eq_one hDiagHat.eigenvalues₀_antitone hk' hcnt_diagHat]) :
    Fin.cast (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ i).symm k = k') ▸ hk')

end RepairedBDI

/-! ### 3. Concrete Complex Non-Vacuity Witness and Index-Shift Counterexample -/

section WitnessAndCounterexample

private def stdX₁ (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Matrix (Fin 3) (Fin 2) 𝕜 :=
  Matrix.of fun p q ↦ if (p : ℕ) = (q : ℕ) then 1 else 0
private def stdX₂ (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Matrix (Fin 3) (Fin 1) 𝕜 :=
  Matrix.of fun p _ ↦ if p = 2 then 1 else 0
private lemma stdX_unitary (𝕜 : Type*) [RCLike 𝕜] :
    (fromCols (stdX₁ 𝕜) (stdX₂ 𝕜))ᴴ * fromCols (stdX₁ 𝕜) (stdX₂ 𝕜) = 1 ∧
    fromCols (stdX₁ 𝕜) (stdX₂ 𝕜) * (fromCols (stdX₁ 𝕜) (stdX₂ 𝕜))ᴴ = 1 :=
  ⟨by ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, stdX₁, stdX₂],
   by ext p q; fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, stdX₁, stdX₂]⟩
private def fin2EquivWithoutOne : Fin 2 ≃ {a : Fin 2 // a ≠ 1} ⊕ Fin 1 where
  toFun k := if k = 0 then .inl ⟨0, by decide⟩ else .inr 0
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv | 0 => rfl | 1 => rfl
  right_inv | .inl ⟨0, _⟩ => rfl | .inl ⟨1, h⟩ => absurd rfl h | .inr 0 => rfl
private lemma pairwise_ge_three {a b c : ℝ} (hab : b ≤ a) (hac : c ≤ a) (hbc : c ≤ b) :
    ([a, b, c] : List ℝ).Pairwise (· ≥ ·) := by simp [hab, hac, hbc]
private lemma poly_sub_add_sqrt {𝕜 : Type*} [RCLike 𝕜] (m x : ℝ) (hx : 0 ≤ x) :
    (Polynomial.X - Polynomial.C ((m + √x : ℝ) : 𝕜)) *
      (Polynomial.X - Polynomial.C ((m - √x : ℝ) : 𝕜)) =
    (Polynomial.X - Polynomial.C (m : 𝕜)) ^ 2 - Polynomial.C (x : 𝕜) := by
  have hsq : Polynomial.C ((√x : ℝ) : 𝕜) ^ 2 = Polynomial.C (x : 𝕜) := by
    rw [← map_pow, show ((√x : ℝ) : 𝕜) ^ 2 = (x : 𝕜) from by exact_mod_cast Real.sq_sqrt hx]
  simp only [RCLike.ofReal_add, RCLike.ofReal_sub, Polynomial.C_add, Polynomial.C_sub] at hsq ⊢
  linear_combination -hsq
private lemma fin3_diag2_eigenvalues_data {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin 3) (Fin 3) 𝕜)
    (hA : A.IsHermitian) (μ : Fin 2 → ℝ) (a d b : ℝ)
    (htil : ([a, d, b] : List ℝ).Pairwise (· ≥ ·)) (hμ : μ = ![a, b])
    (hdiagA : A 0 0 = a ∧ A 1 1 = b ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 2 2 = d) (r₀ r₁ : ℝ)
    (hdet2 : (Polynomial.X - Polynomial.C (A 0 0)) * (Polynomial.X - Polynomial.C (A 2 2)) -
      Polynomial.C (A 0 2) * Polynomial.C (A 2 0) =
      (Polynomial.X - Polynomial.C (r₀ : 𝕜)) * (Polynomial.X - Polynomial.C (r₁ : 𝕜)))
    (s₀ s₁ s₂ : ℝ) (hs : ([s₀, s₁, s₂] : List ℝ).Pairwise (· ≥ ·))
    (hdet3 : (Polynomial.X - Polynomial.C (A 0 0)) * ((Polynomial.X - Polynomial.C (A 1 1)) *
      (Polynomial.X - Polynomial.C (A 2 2)) - Polynomial.C (A 1 2) * Polynomial.C (A 2 1)) -
      Polynomial.C (A 0 2) * ((Polynomial.X - Polynomial.C (A 1 1)) * Polynomial.C (A 2 0)) =
      (Polynomial.X - Polynomial.C (s₀ : 𝕜)) *
      ((Polynomial.X - Polynomial.C (s₁ : 𝕜)) * (Polynomial.X - Polynomial.C (s₂ : 𝕜)))) :
    ((stdX₁ 𝕜)ᴴ * A * stdX₁ 𝕜 = diagonal (RCLike.ofReal ∘ μ)) ∧ ((stdX₂ 𝕜)ᴴ * A * stdX₂ 𝕜 =
      Matrix.of fun (_ _ : Fin 1) ↦ (d : 𝕜)) ∧ ((isHermitian_rayleigh hA
      (stdX₁ 𝕜)).fromBlocks_zero (isHermitian_rayleigh hA (stdX₂ 𝕜))).eigenvalues₀
      ⟨2, by decide⟩ = b ∧ ((isHermitian_rayleigh hA (stdX₁ 𝕜)).fromBlocks_zero
      (isHermitian_rayleigh hA (stdX₂ 𝕜))).eigenvalues₀ ⟨0, by decide⟩ = a ∧
    (((fromCols (stdX₁ 𝕜) (stdX₂ 𝕜))ᴴ * A * fromCols (stdX₁ 𝕜) (stdX₂ 𝕜)).submatrix
      (embWithout 1) (embWithout 1)).charpoly = (([r₀, r₁] : List ℝ).map fun r : ℝ ↦
      Polynomial.X - Polynomial.C (r : 𝕜)).prod ∧ List.ofFn hA.eigenvalues₀ = [s₀, s₁, s₂] := by
  have h1 : (stdX₁ 𝕜)ᴴ * A * stdX₁ 𝕜 = diagonal (RCLike.ofReal ∘ μ) := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, stdX₁, hμ, hdiagA]
  have h2 : (stdX₂ 𝕜)ᴴ * A * stdX₂ 𝕜 = Matrix.of fun (_ _ : Fin 1) ↦ (d : 𝕜) := by
    ext p q; fin_cases p; fin_cases q; simp [Matrix.mul_apply, stdX₂, hdiagA]
  have hl := list_ofFn_eigenvalues₀_eq ((isHermitian_rayleigh hA (stdX₁ 𝕜)).fromBlocks_zero
    (isHermitian_rayleigh hA (stdX₂ 𝕜))) htil (by
      rw [charpoly_fromBlocks_zero, h1, h2, charpoly_diagonal, charpoly_unique_of]
      simp [Fin.prod_univ_two, hμ]; ring)
  refine ⟨h1, h2, eigenvalues₀_getElem_eq_of_list hl ⟨2, by decide⟩ b rfl,
    eigenvalues₀_getElem_eq_of_list hl ⟨0, by decide⟩ a rfl, ?_, list_ofFn_eigenvalues₀_eq hA hs ?_⟩
  · have hM : (((fromCols (stdX₁ 𝕜) (stdX₂ 𝕜))ᴴ * A * fromCols (stdX₁ 𝕜) (stdX₂ 𝕜)).submatrix
        (embWithout 1) (embWithout 1)).submatrix fin2EquivWithoutOne fin2EquivWithoutOne =
        Matrix.of fun p q : Fin 2 ↦ match p, q with
          | 0, 0 => A 0 0 | 0, 1 => A 0 2 | 1, 0 => A 2 0 | 1, 1 => A 2 2 := by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [fin2EquivWithoutOne, Matrix.mul_apply, stdX₁, stdX₂]
    rw [← charpoly_reindex fin2EquivWithoutOne.symm, reindex_apply, Equiv.symm_symm, hM]
    simp only [charpoly, det_fin_two, charmatrix_apply]; simp; linear_combination hdet2
  · simp only [charpoly, det_fin_three, charmatrix_apply]; simp [hdiagA.2.2.1, hdiagA.2.2.2.1]
    linear_combination hdet3

/-- Concrete `3 × 3` complex Hermitian witness (`m = 2`, `E ≠ 0`, complex entries) verifying all
hypotheses and conclusions of `appendix_column_residual_bound_of_sep_gt_norm` strictly. -/
theorem appendix_column_residual_nonvacuity :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian) (X₁ : Matrix (Fin 3) (Fin 2) ℂ)
      (X₂ : Matrix (Fin 3) (Fin 1) ℂ) (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
      (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1) (μ : Fin 2 → ℝ) (i : Fin 2)
      (j : Fin (Fintype.card (Fin 2 ⊕ Fin 1))), A 2 0 = Complex.I ∧ X₂ᴴ * A * X₁ ≠ 0 ∧
      X₁ᴴ * A * X₁ = diagonal (RCLike.ofReal ∘ μ) ∧ (∀ a : Fin 2, a ≠ i →
        ‖(X₂ᴴ * A * X₁).submatrix id (Subtype.val : {a : Fin 2 // a ≠ i} → Fin 2)‖ <
          |μ i - μ a|) ∧ (∀ b : Fin 1, ‖(X₂ᴴ * A * X₁).submatrix id
        (Subtype.val : {a : Fin 2 // a ≠ i} → Fin 2)‖ < |μ i -
          (isHermitian_rayleigh hA X₂).eigenvalues b|) ∧ ((isHermitian_rayleigh hA
        X₁).fromBlocks_zero (isHermitian_rayleigh hA X₂)).eigenvalues₀ j = μ i ∧
      0 < ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ ∧ 0 < |hA.eigenvalues₀
        (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) j) - μ i| ∧
      |hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) j) - μ i| ≤
        Matrix.liLiBound (spectralDist (μ i) (isHermitian_struckOut hA X₁ X₂ i))
          ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ ∧ Matrix.liLiBound (spectralDist (μ i)
        (isHermitian_struckOut hA X₁ X₂ i)) ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ <
        ‖WithLp.toLp 2 (colResidual A X₁ μ i)‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun p q ↦ match p, q with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => -Complex.I | 1, 0 => 0 | 1, 1 => -4 | 1, 2 => -3 * Complex.I
    | 2, 0 => Complex.I | 2, 1 => 3 * Complex.I | 2, 2 => 0
  let X₁ := stdX₁ ℂ; let X₂ := stdX₂ ℂ; let μ : Fin 2 → ℝ := ![0, -4]
  have hA : A.IsHermitian := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [A, conjTranspose_apply]
  obtain ⟨hX₁, hX₂⟩ := stdX_unitary ℂ
  have hI2 : Polynomial.C Complex.I ^ 2 = -1 := by simp [sq, ← Polynomial.C_mul]
  have h2_7 : 2 < √7 := (Real.sqrt_sq (by norm_num)).symm.trans_lt (by norm_num)
  have h7_3 : √7 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨hdiag, hH₂_eq, hj2, -, hcp_hat, hl_A⟩ := fin3_diag2_eigenvalues_data A hA μ 0 0 (-4)
    (pairwise_ge_three (by norm_num) (by norm_num) (by norm_num)) rfl (by simp [A]) 1 (-1)
    (by simp [A]; linear_combination hI2) 2 (-3 + √7) (-3 - √7)
    (pairwise_ge_three (by linarith) (by linarith) (by linarith)) (by
      rw [poly_sub_add_sqrt (-3) 7 (by norm_num)]
      simp only [A, Matrix.of_apply, Fin.isValue, map_neg, map_mul, map_ofNat, map_zero]
      linear_combination (10 * Polynomial.X + 4) * hI2)
  let E_hat : Matrix (Fin 1) {a : Fin 2 // a ≠ 1} ℂ := (X₂ᴴ * A * X₁).submatrix id Subtype.val
  have hEhat_norm : ‖E_hat‖ = 1 := by
    have huniv : (Finset.univ : Finset {a : Fin 2 // a ≠ 1}) = {⟨0, by decide⟩} := by
      ext ⟨a, ha⟩; fin_cases a <;> [simp; exact absurd rfl ha]
    nlinarith [norm_nonneg E_hat, show ‖E_hat‖ ^ 2 = 1 by
      rw [← l2_opNorm_conjTranspose E_hat,
        E_hatᴴ.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self]
      exact (eigenvalues_unique_ofReal (isHermitian_conjTranspose_mul_self E_hatᴴ) 1 (by
        ext p q; fin_cases p; fin_cases q; simp [E_hat, Matrix.mul_apply, Fin.sum_univ_three,
          huniv, A, X₁, X₂, stdX₁, stdX₂])).2]
  have heig₂ := (eigenvalues_unique_ofReal (isHermitian_rayleigh hA X₂) 0 hH₂_eq).1
  have hsep₁ : ∀ a : Fin 2, a ≠ 1 → ‖E_hat‖ < |μ 1 - μ a| :=
    fun a ha ↦ by fin_cases a <;> [(rw [hEhat_norm]; norm_num [μ]); exact absurd rfl ha]
  have hsep₂ : ∀ b : Fin 1, ‖E_hat‖ < |μ 1 - (isHermitian_rayleigh hA X₂).eigenvalues b| :=
    fun b ↦ by rw [hEhat_norm, heig₂ b]; norm_num [μ]
  have hr1_norm : ‖WithLp.toLp 2 (colResidual A X₁ μ 1)‖ = 3 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (colResidual A X₁ μ 1)), show
      ‖WithLp.toLp 2 (colResidual A X₁ μ 1)‖ ^ 2 = 3 ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; change ∑ r : Fin 3, ‖colResidual A X₁ μ 1 r‖ ^ 2 = 3 ^ 2
        simp [Fin.sum_univ_three, colResidual_apply, Matrix.mulVec, dotProduct, A, X₁, stdX₁, μ]]
  have hη_pos : 0 < spectralDist (μ 1) (isHermitian_struckOut hA X₁ X₂ 1) := by
    refine lt_of_le_of_ne (spectralDist_nonneg _ _) fun h0 ↦ ?_
    obtain ⟨b, hb⟩ := (spectralDist_eq_zero_iff _ _).mp h0.symm
    have hm : (-4 : ℝ) ∈ Finset.univ.val.map (isHermitian_struckOut hA X₁ X₂ 1).eigenvalues :=
      Multiset.mem_map.mpr ⟨b, Finset.mem_univ b, hb⟩
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, list_ofFn_eigenvalues₀_eq
      (isHermitian_struckOut hA X₁ X₂ 1) (by norm_num) hcp_hat, Multiset.mem_coe] at hm
    simp at hm; norm_num at hm
  refine ⟨A, hA, X₁, X₂, hX₁, hX₂, μ, 1, ⟨2, by decide⟩, rfl, fun h ↦ by
    have h0 := congrFun₂ h 0 0; simp [Matrix.mul_apply, A, X₁, X₂, stdX₁, stdX₂] at h0,
    hdiag, hsep₁, hsep₂, hj2, by rw [hr1_norm]; norm_num, ?_,
    appendix_column_residual_bound_of_sep_gt_norm hA X₁ X₂ hX₁ hX₂ hdiag 1 hsep₁ hsep₂
      ⟨2, by decide⟩ hj2, (Matrix.liLiBound_lt_abs_of_pos hη_pos
        (by rw [hr1_norm]; norm_num)).trans_eq (abs_of_nonneg (norm_nonneg _))⟩
  rw [show Fin.cast (card_sum_eq_of_fromCols_unitary hX₁ hX₂) ⟨2, by decide⟩ =
      (2 : Fin (Fintype.card (Fin 3))) from Fin.ext rfl, eigenvalues₀_getElem_eq_of_list hl_A 2
      (-3 - √7) rfl, show (-3 - √7 : ℝ) - μ 1 = -(√7 - 1) by simp [μ]; ring, abs_neg,
    abs_of_pos (by linarith)]; linarith

/-- **Counterexample to unguarded index `j_i` in `\label{eq:bdi}`**: for `A` with rows
`[10, 0, 10]`, `[0, 5, 0]`, `[10, 0, 6]` and `X₁ = [e₀, e₁]`, `X₂ = [e₂]` over any `[RCLike 𝕜]`,
unguarded `j₁ = 2` (`j₀ = 0 < j₁`, `r₁ = 0`) fails `|λ₂(A) - 5| = √104 - 3 > 0`, while the
repaired `1 ⊕ (N - 1)` index `k₁ = 1` gives `|λ₁(A) - 5| = 0`. -/
theorem appendix_bdi_index_mismatch_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 10 | 0, 1 => 0 | 0, 2 => 10 | 1, 0 => 0 | 1, 1 => 5 | 1, 2 => 0
      | 2, 0 => 10 | 2, 1 => 0 | 2, 2 => 6
    let X₁ : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let X₂ : Matrix (Fin 3) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 2 then 1 else 0
    let μ : Fin 2 → ℝ := ![10, 5]
    ∃ (hA : A.IsHermitian) (hX₁ : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1)
      (hX₂ : fromCols X₁ X₂ * (fromCols X₁ X₂)ᴴ = 1), X₁ᴴ * A * X₁ = diagonal
      (RCLike.ofReal ∘ μ) ∧ ((isHermitian_rayleigh hA X₁).fromBlocks_zero
      (isHermitian_rayleigh hA X₂)).eigenvalues₀ ⟨0, by decide⟩ = 10 ∧
      ((isHermitian_rayleigh hA X₁).fromBlocks_zero (isHermitian_rayleigh hA
      X₂)).eigenvalues₀ ⟨2, by decide⟩ = 5 ∧ (0 : Fin 3) < 2 ∧ colResidual A X₁ μ 1 = 0 ∧
      Matrix.liLiBound (spectralDist 5 (isHermitian_struckOut hA X₁ X₂ 1)) ‖WithLp.toLp 2
      (colResidual A X₁ μ 1)‖ = 0 ∧ |hA.eigenvalues₀ 2 - 5| = √104 - 3 ∧ 0 <
      |hA.eigenvalues₀ 2 - 5| ∧ ¬ (|hA.eigenvalues₀ 2 - 5| ≤ Matrix.liLiBound (spectralDist 5
      (isHermitian_struckOut hA X₁ X₂ 1)) ‖WithLp.toLp 2 (colResidual A X₁ μ 1)‖) ∧
      ((isHermitian_unit_ofReal (𝕜 := 𝕜) 5).fromBlocks_zero (isHermitian_struckOut hA X₁ X₂
      1)).eigenvalues₀ (Fin.cast (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ 1).symm 1) = 5 ∧
      |hA.eigenvalues₀ 1 - 5| = 0 := by
  intro A X₁ X₂ μ
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  obtain ⟨hX₁, hX₂⟩ := stdX_unitary 𝕜
  have h104 : 10 < √104 := (Real.sqrt_sq (by norm_num)).symm.trans_lt (by norm_num)
  have hl_A_sorted : ([8 + √104, 5, 8 - √104] : List ℝ).Pairwise (· ≥ ·) :=
    pairwise_ge_three (by linarith) (by linarith) (by linarith)
  have hp := poly_sub_add_sqrt (𝕜 := 𝕜) 8 104 (by norm_num)
  obtain ⟨hdiag, -, hj2, hj0, hcp_hat, hl_A⟩ := fin3_diag2_eigenvalues_data A hA μ 10 6 5
    (pairwise_ge_three (by norm_num) (by norm_num) (by norm_num)) rfl (by simp [A, map_ofNat])
    (8 + √104) (8 - √104) (by rw [hp]; simp [A, map_ofNat]; ring)
    (8 + √104) 5 (8 - √104) hl_A_sorted (by
      rw [mul_left_comm (Polynomial.X - Polynomial.C ((8 + √104 : ℝ) : 𝕜)), hp]
      simp [A, map_ofNat]; ring)
  have hr1 : colResidual A X₁ μ 1 = 0 := by
    ext r; fin_cases r <;> simp [colResidual_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, A, X₁, μ, map_ofNat]
  have hq0 : Matrix.liLiBound (spectralDist 5 (isHermitian_struckOut hA X₁ X₂ 1))
      ‖WithLp.toLp 2 (colResidual A X₁ μ 1)‖ = 0 := by rw [hr1]; simp
  have habs2 : |hA.eigenvalues₀ 2 - 5| = √104 - 3 := by
    rw [eigenvalues₀_getElem_eq_of_list hl_A 2 (8 - √104) rfl, show (8 - √104) - 5 =
      -(√104 - 3) by ring, abs_neg, abs_of_pos (by linarith)]
  have hpos2 : 0 < |hA.eigenvalues₀ 2 - 5| := by rw [habs2]; linarith
  have hl_diag_hat := list_ofFn_eigenvalues₀_eq ((isHermitian_unit_ofReal (𝕜 := 𝕜)
      5).fromBlocks_zero (isHermitian_struckOut hA X₁ X₂ 1)) hl_A_sorted (by
    rw [charpoly_fromBlocks_zero, charpoly_unique_of ((5 : ℝ) : 𝕜), show (((fromCols X₁ X₂)ᴴ *
      A * fromCols X₁ X₂).submatrix (embWithout 1) (embWithout 1)).charpoly = _ from hcp_hat]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring)
  exact ⟨hA, hX₁, hX₂, hdiag, hj0, hj2, by decide, hr1, hq0, habs2, hpos2,
    hq0 ▸ not_le_of_gt hpos2, eigenvalues₀_getElem_eq_of_list hl_diag_hat (Fin.cast
      (card_splitAt_eq_of_fromCols_unitary hX₁ hX₂ 1).symm 1) 5 rfl,
    by rw [eigenvalues₀_getElem_eq_of_list hl_A 1 5 rfl, sub_self, abs_zero]⟩

end WitnessAndCounterexample

end Papers.arxiv_2508_08203
