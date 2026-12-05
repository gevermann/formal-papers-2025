module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A parameterized
   block-splitting preconditioner for indefinite least squares problem", arXiv:2507.16938 (v3),
   https://arxiv.org/abs/2507.16938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.16938/README.md.
-/

public import Papers.arxiv_2507_16938.OptimalParameter
public import Papers.arxiv_2507_16938.Preconditioner

/-!
# Concrete Instantiation and Sharpness Witnesses (`Ex1`)

This module instantiates the indefinite least-squares problem, PBS stationary iteration, optimal
parameter formulas, GMRES preconditioning, and preconditioned eigenpair theorems on Example 1
(`IndLS-Revised.tex`, Section 4) of Davod Khojasteh Salkuyeh, *A parameterized
block-splitting preconditioner for indefinite least squares problem* (`arXiv:2507.16938v3`,
`IndLS-Revised.tex`), and verifies sharpness of the positive-definite Hessian
assumption:

1. **Exact Example 1 system and SPD Hessian (`\label{Ex1}`)**:
   - Concrete matrices `ex1A₁`, `ex1A₂`, right-hand sides `ex1b₁`,
     `ex1b₂`, and exact normal-equation minimizer `ex1Sol`.
   - Exact verification of `ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂ = [[35,10,16],[10,11,19],[16,19,44]]`,
     positive definiteness `ex1_posDef_hessian`, full column rank `ex1_rank_eq`,
     `ex1A₂ ≠ 0`, and unique global minimization of `ilsObjective`.
2. **Closed-form eigenvalues of `Q = P⁻¹ (A₂ᵀ A₂)` and four-decimal enclosures**:
   - Exact characteristic equation `μ * (6889 * μ ^ 2 - 4009 * μ + 289) = 0` for real eigenvalues of
     `pbsQMatrix ex1A₁ ex1A₂`, explicit eigenvector formula `ex1MuVec`, and exact closed form
     `pbsMuMax ex1A₁ ex1A₂ = (4009 + Real.sqrt 8108397) / 13778`.
   - Certified enclosures `pbsMuMax ∈ (0.4976, 0.4977)`,
     `1 + 1 / pbsMuMax ∈ (3.009, 3.010)`, `pbsAlphaOpt ∈ (1.1704, 1.1705)`, and
     `pbsOptimalRadius ∈ (0.2912, 0.2913)`.
3. **Joint intended-domain non-vacuity and sharpness**:
   - Convergence of the PBS iteration on Example 1 for all positive parameters in Table 1
     (`0.7, 0.8, 1, pbsAlphaOpt, 1.4, 1.6, 1.8`), failure of global convergence at `α = 3.1`,
     optimal convergence factor attainment, preconditioned GMRES termination, and shifted-disk
     spectrum clustering.
   - Explicit active eigenvectors of `pbsPrecondMatrix ex1A₁ ex1A₂ α` witnessing all three cases
     `(i)`, `(ii)`, `(iii)` of the Section 3 preconditioned eigenpair theorem.
   - Indefinite-Hessian sharpness counterexample showing that when `A₁` has full column rank yet
     `A₁ᵀ * A₁ - A₂ᵀ * A₂` is not positive definite, `pbsQMatrix` can have eigenvalue `4 ≥ 1` and
     the `α = 1` PBS iteration need not converge.

## Main declarations

- `ex1A₁`, `ex1A₁_def`, `ex1A₂`, `ex1A₂_def`,
  `ex1b₁`, `ex1b₁_def`, `ex1b₂`, `ex1b₂_def`,
  `ex1Sol`, `ex1Sol_def`, `ex1_sub_eq`, `ex1_posDef_hessian`,
  `ex1_rank_eq`, `ex1_right_ne_zero`, `ex1_normalEq`, `ex1_ilsMin`.
- `ex1MuVec`, `ex1MuVec_def`, `ex1_pbsQMatrix_eigenvalue_poly`,
  `ex1_pbsQMatrix_eigenvector_of_quadratic`, `ex1_pbsMuMax_eq`,
  `ex1_pbsMuMax_mem_Ioo`, `ex1_upperBound_mem_Ioo`,
  `ex1_pbsAlphaOpt_mem_Ioo`, `ex1_pbsOptimalRadius_mem_Ioo`.
- `ex1_pbsStep_tendsto_of_table_param`, `ex1_not_forall_tendsto_three_one`,
  `ex1_isLeast_spectralRadius`, `ex1_gmresIterate_terminates`,
  `ex1_precond_eigenvector_ne_one`, `ex1_precond_one_eigenvector_one`,
  `ex1_precond_eigenvector_one_of_ne_one`,
  `exists_rank_eq_not_posDef_eigenvalue_gt_one`.

## Source correspondence

- `\label{Ex1}` & Table 1 (`IndLS-Revised.tex`, Section 4): `ex1A₁`, `ex1A₂`,
  `ex1b₁`, `ex1b₂`, `ex1_sub_eq`, `ex1_posDef_hessian`,
  `ex1_pbsMuMax_mem_Ioo`, `ex1_upperBound_mem_Ioo`,
  `ex1_pbsAlphaOpt_mem_Ioo`, `ex1_pbsOptimalRadius_mem_Ioo`,
  `ex1_pbsStep_tendsto_of_table_param`.
- Section 3 eigenpair theorem (`IndLS-Revised.tex`, Section 3) non-vacuity:
  `ex1_precond_eigenvector_ne_one`, `ex1_precond_one_eigenvector_one`,
  `ex1_precond_eigenvector_one_of_ne_one`.

## Formalization notes

None (all statements and four-decimal quantities reported in `\label{Ex1}` match the computed
values).
-/

@[expose] public section

namespace Papers.arxiv_2507_16938

open Filter Matrix

/-! ### 1. Exact Example 1 Matrices, SPD Hessian, and Normal-Equation Minimizer -/

section Example1System

/-- First block `A₁` of Example 1 (`\label{Ex1}`). -/
def ex1A₁ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => ![6, 1, 1]
    | 1 => ![2, 4, 5]
    | 2 => ![1, 1, 5]

/-- Definitional unfolding of `ex1A₁`. -/
theorem ex1A₁_def :
    ex1A₁ = Matrix.of fun i ↦ match i with
      | 0 => ![6, 1, 1]
      | 1 => ![2, 4, 5]
      | 2 => ![1, 1, 5] := rfl

/-- Second block `A₂` of Example 1 (`\label{Ex1}`). -/
def ex1A₂ : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => ![2, 1, 1]
    | 1 => ![1, 1, 1]
    | 2 => ![1, 2, 2]
    | 3 => ![0, 1, 1]

/-- Definitional unfolding of `ex1A₂`. -/
theorem ex1A₂_def :
    ex1A₂ = Matrix.of fun i ↦ match i with
      | 0 => ![2, 1, 1]
      | 1 => ![1, 1, 1]
      | 2 => ![1, 2, 2]
      | 3 => ![0, 1, 1] := rfl

/-- Entrywise matrix form of `ex1A₁` without pattern matching. -/
theorem ex1A₁_apply (i j : Fin 3) :
    ex1A₁ i j = ![![6, 1, 1], ![2, 4, 5], ![1, 1, 5]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise matrix form of `ex1A₂` without pattern matching. -/
theorem ex1A₂_apply (i : Fin 4) (j : Fin 3) :
    ex1A₂ i j = ![![2, 1, 1], ![1, 1, 1], ![1, 2, 2], ![0, 1, 1]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- First right-hand side block `b₁ = (1, 1, 1)ᵀ` of Example 1 (`\label{Ex1}`). -/
def ex1b₁ : Fin 3 → ℝ := ![1, 1, 1]

/-- Definitional unfolding of `ex1b₁`. -/
theorem ex1b₁_def : ex1b₁ = ![1, 1, 1] := rfl

/-- Second right-hand side block `b₂ = (1, 1, 1, 1)ᵀ` of Example 1 (`\label{Ex1}`). -/
def ex1b₂ : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Definitional unfolding of `ex1b₂`. -/
theorem ex1b₂_def : ex1b₂ = ![1, 1, 1, 1] := rfl

/-- Exact unique ILS minimizer `x* = (563 / 3169, -2426 / 3169, 1275 / 3169)ᵀ` of Example 1. -/
noncomputable def ex1Sol : Fin 3 → ℝ := ![563 / 3169, -2426 / 3169, 1275 / 3169]

/-- Definitional unfolding of `ex1Sol`. -/
theorem ex1Sol_def : ex1Sol = ![563 / 3169, -2426 / 3169, 1275 / 3169] := rfl

/-- Exact Gram matrix `P = ex1A₁ᵀ * ex1A₁ = [[41, 15, 21], [15, 18, 26], [21, 26, 51]]`. -/
theorem ex1_transpose_mul_self :
    ex1A₁ᵀ * ex1A₁ = Matrix.of fun i ↦ match i with
      | 0 => ![41, 15, 21]
      | 1 => ![15, 18, 26]
      | 2 => ![21, 26, 51] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1A₁_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Exact second normal matrix `ex1A₂ᵀ * ex1A₂ = [[6, 5, 5], [5, 7, 7], [5, 7, 7]]`. -/
theorem ex1_right_transpose_mul_self :
    ex1A₂ᵀ * ex1A₂ = Matrix.of fun i ↦ match i with
      | 0 => ![6, 5, 5]
      | 1 => ![5, 7, 7]
      | 2 => ![5, 7, 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1A₂_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Exact Hessian matrix `ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂ = [[35, 10, 16], [10, 11, 19],
[16, 19, 44]]` (`\label{Ex1}`). -/
theorem ex1_sub_eq :
    ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂ = Matrix.of fun i ↦ match i with
      | 0 => ![35, 10, 16]
      | 1 => ![10, 11, 19]
      | 2 => ![16, 19, 44] := by
  rw [ex1_transpose_mul_self, ex1_right_transpose_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The Example 1 Hessian `ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂` is symmetric positive definite
(`\label{Ex1}`). -/
theorem ex1_posDef_hessian : (ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂).PosDef := by
  set H : Matrix (Fin 3) (Fin 3) ℝ := ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂
  have hSymm : H.IsSymm := by
    rw [IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, ex1_sub_eq]
  have hHerm : H.IsHermitian := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSymm.eq
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad : 35 * 285 * (x ⬝ᵥ (H *ᵥ x)) =
      285 * (35 * x 0 + 10 * x 1 + 16 * x 2) ^ 2 +
        (285 * x 1 + 505 * x 2) ^ 2 + 110915 * (x 2) ^ 2 := by
    simp only [H, ex1_sub_eq, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpos_rhs : 0 < 285 * (35 * x 0 + 10 * x 1 + 16 * x 2) ^ 2 +
      (285 * x 1 + 505 * x 2) ^ 2 + 110915 * (x 2) ^ 2 := by
    have h0 : 0 ≤ 285 * (35 * x 0 + 10 * x 1 + 16 * x 2) ^ 2 := by positivity
    have h1 : 0 ≤ (285 * x 1 + 505 * x 2) ^ 2 := by positivity
    have h2 : 0 ≤ 110915 * (x 2) ^ 2 := by positivity
    by_cases hx2 : x 2 = 0
    · by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx <| funext fun i ↦ by
          fin_cases i <;> assumption
        have hs : 0 < 285 * (35 * x 0 + 10 * x 1 + 16 * x 2) ^ 2 := by
          simp only [hx1, hx2, mul_zero, add_zero]
          positivity
        linarith
      · have hs : 0 < (285 * x 1 + 505 * x 2) ^ 2 := by
          simp only [hx2, mul_zero, add_zero]
          positivity
        linarith
    · have hs : 0 < 110915 * (x 2) ^ 2 := by positivity
      linarith
  have hpos : 0 < x ⬝ᵥ (H *ᵥ x) := by nlinarith
  simpa only [star_trivial] using hpos

/-- `ex1A₁` has full column rank `3` (`\label{Ex1}`). -/
theorem ex1_rank_eq : ex1A₁.rank = Fintype.card (Fin 3) :=
  rank_eq_card_of_posDef_transpose_mul_self_sub ex1_posDef_hessian

/-- The Gram matrix `ex1A₁ᵀ * ex1A₁` is symmetric positive definite (`\label{Ex1}`). -/
theorem ex1_posDef_gram : (ex1A₁ᵀ * ex1A₁).PosDef :=
  posDef_transpose_mul_self_of_posDef_sub ex1_posDef_hessian

/-- `ex1A₂ ≠ 0` (`\label{Ex1}`). -/
theorem ex1_right_ne_zero : ex1A₂ ≠ 0 := fun h0 ↦ by
  have h00 := congrFun (congrFun h0 0) 0
  simp [ex1A₂_def] at h00

/-- `ex1Sol` satisfies the Example 1 normal equations (`\label{Eq03}`, `\label{Ex1}`). -/
theorem ex1_normalEq :
    (ex1A₁ᵀ * ex1A₁ - ex1A₂ᵀ * ex1A₂) *ᵥ ex1Sol = ex1A₁ᵀ *ᵥ ex1b₁ - ex1A₂ᵀ *ᵥ ex1b₂ := by
  rw [ex1_sub_eq]
  ext i
  fin_cases i <;>
    (simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, ex1A₁_apply,
      ex1A₂_apply, ex1b₁_def, ex1b₂_def, ex1Sol_def]
     norm_num)

/-- `ex1Sol` is the unique global minimizer of the Example 1 indefinite least-squares objective. -/
theorem ex1_ilsMin (y : Fin 3 → ℝ) :
    ilsObjective (fromRows ex1A₁ ex1A₂) (indefiniteSignMatrix (Fin 3) (Fin 4) ℝ)
        (Sum.elim ex1b₁ ex1b₂) ex1Sol ≤
      ilsObjective (fromRows ex1A₁ ex1A₂) (indefiniteSignMatrix (Fin 3) (Fin 4) ℝ)
        (Sum.elim ex1b₁ ex1b₂) y := by
  have hSymm := isSymm_indefiniteSignMatrix (p := Fin 3) (q := Fin 4) (R := ℝ)
  have hSPD : ((fromRows ex1A₁ ex1A₂)ᵀ * indefiniteSignMatrix (Fin 3) (Fin 4) ℝ *
      fromRows ex1A₁ ex1A₂).PosDef := by
    rw [transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows]
    exact ex1_posDef_hessian
  refine (ilsMin_iff_normalEq hSymm hSPD (Sum.elim ex1b₁ ex1b₂) ex1Sol).mpr ?_ y
  rw [transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows,
    transpose_fromRows_mulVec_indefiniteSignMatrix]
  exact ex1_normalEq

end Example1System

/-! ### 2. Exact Closed-Form Spectrum of `Q` and Certified Four-Decimal Enclosures (`Ex1`) -/

section Example1Spectrum

/-- Parametric candidate eigenvector `[119 - 242 * μ, 219 * μ - 83, -12 * μ - 2]` of
`pbsQMatrix ex1A₁ ex1A₂` associated with nonzero roots of `6889 * μ ^ 2 - 4009 * μ + 289 = 0`. -/
def ex1MuVec (μ : ℝ) : Fin 3 → ℝ := ![119 - 242 * μ, 219 * μ - 83, -12 * μ - 2]

/-- Definitional unfolding of `ex1MuVec`. -/
theorem ex1MuVec_def (μ : ℝ) :
    ex1MuVec μ = ![119 - 242 * μ, 219 * μ - 83, -12 * μ - 2] := rfl

/-- Every real eigenvalue `μ` of `pbsQMatrix ex1A₁ ex1A₂` satisfies
`μ * (6889 * μ ^ 2 - 4009 * μ + 289) = 0`. -/
theorem ex1_pbsQMatrix_eigenvalue_poly {μ : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hQv : pbsQMatrix ex1A₁ ex1A₂ *ᵥ v = μ • v) :
    μ * (6889 * μ ^ 2 - 4009 * μ + 289) = 0 := by
  have hPdet : IsUnit (ex1A₁ᵀ * ex1A₁).det :=
    (ex1A₁ᵀ * ex1A₁).isUnit_iff_isUnit_det.mp ex1_posDef_gram.isUnit
  have hmul : (ex1A₂ᵀ * ex1A₂) *ᵥ v = μ • ((ex1A₁ᵀ * ex1A₁) *ᵥ v) := by
    have hP := congrArg ((ex1A₁ᵀ * ex1A₁) *ᵥ ·) hQv
    rwa [pbsQMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hPdet,
      Matrix.one_mul, mulVec_smul] at hP
  have hker : (μ • (ex1A₁ᵀ * ex1A₁) - ex1A₂ᵀ * ex1A₂) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, hmul, sub_self]
  have hdet0 : (μ • (ex1A₁ᵀ * ex1A₁) - ex1A₂ᵀ * ex1A₂).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
  have hpoly : (μ • (ex1A₁ᵀ * ex1A₁) - ex1A₂ᵀ * ex1A₂).det =
      μ * (6889 * μ ^ 2 - 4009 * μ + 289) := by
    rw [ex1_transpose_mul_self, ex1_right_transpose_mul_self, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rwa [hpoly] at hdet0

/-- Whenever `6889 * μ ^ 2 - 4009 * μ + 289 = 0`, `ex1MuVec μ` is a `μ`-eigenvector of
`pbsQMatrix ex1A₁ ex1A₂`. -/
theorem ex1_pbsQMatrix_eigenvector_of_quadratic {μ : ℝ}
    (hquad : 6889 * μ ^ 2 - 4009 * μ + 289 = 0) :
    pbsQMatrix ex1A₁ ex1A₂ *ᵥ ex1MuVec μ = μ • ex1MuVec μ := by
  have hPdet : IsUnit (ex1A₁ᵀ * ex1A₁).det :=
    (ex1A₁ᵀ * ex1A₁).isUnit_iff_isUnit_det.mp ex1_posDef_gram.isUnit
  have hAx : (ex1A₂ᵀ * ex1A₂) *ᵥ ex1MuVec μ = μ • ((ex1A₁ᵀ * ex1A₁) *ᵥ ex1MuVec μ) := by
    rw [ex1_transpose_mul_self, ex1_right_transpose_mul_self]
    ext i
    fin_cases i
    · simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, Pi.smul_apply, smul_eq_mul,
        ex1MuVec_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination hquad
    · simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, Pi.smul_apply, smul_eq_mul,
        ex1MuVec_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply, Pi.smul_apply, smul_eq_mul,
        ex1MuVec_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  have hQ := congrArg ((ex1A₁ᵀ * ex1A₁)⁻¹ *ᵥ ·) hAx
  rwa [mulVec_mulVec, ← pbsQMatrix_def, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hPdet,
    one_mulVec] at hQ

/-- Exact closed form `pbsMuMax ex1A₁ ex1A₂ = (4009 + √8108397) / 13778` (`\label{Ex1}`). -/
theorem ex1_pbsMuMax_eq :
    pbsMuMax ex1A₁ ex1A₂ = (4009 + Real.sqrt 8108397) / 13778 := by
  set muPlus : ℝ := (4009 + Real.sqrt 8108397) / 13778
  have hsqrt_sq : Real.sqrt 8108397 ^ 2 = 8108397 := Real.sq_sqrt (by norm_num)
  have hquad : 6889 * muPlus ^ 2 - 4009 * muPlus + 289 = 0 := by
    dsimp [muPlus]
    linear_combination hsqrt_sq / 27556
  have hmu_pos : 0 < muPlus := by
    have hnn : 0 ≤ Real.sqrt 8108397 := Real.sqrt_nonneg _
    dsimp [muPlus]
    linarith
  have hv_ne : ex1MuVec muPlus ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    simp only [ex1MuVec_def, Fin.isValue, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at h2
    linarith
  have hmem : muPlus ∈
      {μ : ℝ | ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ pbsQMatrix ex1A₁ ex1A₂ *ᵥ v = μ • v} :=
    ⟨ex1MuVec muPlus, hv_ne, ex1_pbsQMatrix_eigenvector_of_quadratic hquad⟩
  have hgr : IsGreatest {μ : ℝ | ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ pbsQMatrix ex1A₁ ex1A₂ *ᵥ v = μ • v}
      muPlus := by
    refine ⟨hmem, fun μ hμ ↦ ?_⟩
    obtain ⟨v, hv, hQv⟩ := hμ
    have hpoly := ex1_pbsQMatrix_eigenvalue_poly hv hQv
    rcases mul_eq_zero.mp hpoly with rfl | hq
    · exact hmu_pos.le
    · have hsq_eq : (13778 * μ - 4009) ^ 2 = Real.sqrt 8108397 ^ 2 := by
        rw [hsqrt_sq]
        linear_combination 27556 * hq
      have hle_sqrt : 13778 * μ - 4009 ≤ Real.sqrt 8108397 := by
        nlinarith [Real.sqrt_nonneg 8108397]
      dsimp [muPlus]
      linarith
  exact (isGreatest_pbsMuMax ex1A₂ ex1_rank_eq).unique hgr

/-- Certified numerical enclosure `0.4976 < pbsMuMax ex1A₁ ex1A₂ < 0.4977` (printed as `0.4976`
in `\label{Ex1}`). -/
theorem ex1_pbsMuMax_mem_Ioo : pbsMuMax ex1A₁ ex1A₂ ∈ Set.Ioo (0.4976 : ℝ) 0.4977 := by
  rw [ex1_pbsMuMax_eq]
  have hlo : (2847.52 : ℝ) < Real.sqrt 8108397 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 8108397 < (2847.53 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma ex1_pbsMuMax_tight : pbsMuMax ex1A₁ ex1A₂ ∈ Set.Ioo (0.49764 : ℝ) 0.49765 := by
  rw [ex1_pbsMuMax_eq]
  have hlo : (2847.52 : ℝ) < Real.sqrt 8108397 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 8108397 < (2847.53 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Certified numerical enclosure `3.009 < 1 + 1 / pbsMuMax ex1A₁ ex1A₂ < 3.010` (printed as
`3.009` in `\label{Ex1}`). -/
theorem ex1_upperBound_mem_Ioo :
    (1 + 1 / pbsMuMax ex1A₁ ex1A₂) ∈ Set.Ioo (3.009 : ℝ) 3.010 := by
  obtain ⟨hlo, hhi⟩ := ex1_pbsMuMax_mem_Ioo
  have hμ_pos : 0 < pbsMuMax ex1A₁ ex1A₂ := by linarith
  have h1 : (2.009 : ℝ) < 1 / pbsMuMax ex1A₁ ex1A₂ := by
    rw [lt_div_iff₀ hμ_pos]
    nlinarith
  have h2 : 1 / pbsMuMax ex1A₁ ex1A₂ < (2.010 : ℝ) := by
    rw [div_lt_iff₀ hμ_pos]
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma ex1_sqrt_one_sub_mem_Ioo :
    Real.sqrt (1 - pbsMuMax ex1A₁ ex1A₂) ∈ Set.Ioo (0.70876 : ℝ) 0.70878 := by
  obtain ⟨hlo, hhi⟩ := ex1_pbsMuMax_tight
  have hs_lo : (0.70876 : ℝ) < Real.sqrt (1 - pbsMuMax ex1A₁ ex1A₂) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hs_hi : Real.sqrt (1 - pbsMuMax ex1A₁ ex1A₂) < (0.70878 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  exact ⟨hs_lo, hs_hi⟩

/-- Certified numerical enclosure `1.1704 < pbsAlphaOpt ex1A₁ ex1A₂ < 1.1705` (printed as
`1.1704` in `\label{Ex1}`). -/
theorem ex1_pbsAlphaOpt_mem_Ioo : pbsAlphaOpt ex1A₁ ex1A₂ ∈ Set.Ioo (1.1704 : ℝ) 1.1705 := by
  obtain ⟨hs_lo, hs_hi⟩ := ex1_sqrt_one_sub_mem_Ioo
  have hden_pos : 0 < 1 + Real.sqrt (1 - pbsMuMax ex1A₁ ex1A₂) := by linarith
  rw [pbsAlphaOpt_def]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by nlinarith), (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩

/-- Certified numerical enclosure `0.2912 < pbsOptimalRadius ex1A₁ ex1A₂ < 0.2913` (printed as
`0.2912` in `\label{Ex1}`). -/
theorem ex1_pbsOptimalRadius_mem_Ioo :
    pbsOptimalRadius ex1A₁ ex1A₂ ∈ Set.Ioo (0.2912 : ℝ) 0.2913 := by
  obtain ⟨hμ_lo, hμ_hi⟩ := ex1_pbsMuMax_tight
  obtain ⟨hs_lo, hs_hi⟩ := ex1_sqrt_one_sub_mem_Ioo
  have hden_pos : 0 < 1 + Real.sqrt (1 - pbsMuMax ex1A₁ ex1A₂) := by linarith
  rw [pbsOptimalRadius_def]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by nlinarith), (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩

end Example1Spectrum

/-! ### 3. Joint Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- On Example 1, the PBS stationary iteration converges globally for every Table 1 parameter
(`0.7, 0.8, 1, pbsAlphaOpt, 1.4, 1.6, 1.8`). -/
theorem ex1_pbsStep_tendsto_of_table_param {α : ℝ}
    (hα : α ∈ ({0.7, 0.8, 1, pbsAlphaOpt ex1A₁ ex1A₂, 1.4, 1.6, 1.8} : Set ℝ))
    (x₀ : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℝ) :
    Tendsto (fun k : ℕ ↦ (pbsStep ex1A₁ ex1A₂ α ex1b₁ ex1b₂)^[k] x₀) atTop
      (nhds ((pbsSystemMatrix ex1A₁ ex1A₂)⁻¹ *ᵥ pbsRhs ex1A₁ ex1b₁ ex1b₂)) := by
  obtain ⟨hup_lo, _⟩ := ex1_upperBound_mem_Ioo
  obtain ⟨hopt_lo, hopt_hi⟩ := ex1_pbsAlphaOpt_mem_Ioo
  have hα_pos : 0 < α := by
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hα_lt : α < 1 + 1 / pbsMuMax ex1A₁ ex1A₂ := by
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  exact (forall_tendsto_pbsStep_iterate_iff_of_pos ex1_rank_eq ex1_posDef_hessian
    ex1_right_ne_zero hα_pos ex1b₁ ex1b₂).mpr hα_lt x₀

/-- Beyond the Example 1 convergence boundary (`α = 3.1 > 3.010 > 1 + 1 / pbsMuMax`), the PBS
iteration fails global convergence and its spectral radius is at least `1`. -/
theorem ex1_not_forall_tendsto_three_one :
    1 ≤ spectralRadius ℂ ((pbsIterMatrix ex1A₁ ex1A₂ 3.1).map Complex.ofReal) ∧
      ¬ ∀ (b₁ : Fin 3 → ℝ) (b₂ : Fin 4 → ℝ) (x₀ : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℝ),
        Tendsto (fun k : ℕ ↦ (pbsStep ex1A₁ ex1A₂ (3.1 : ℝ) b₁ b₂)^[k] x₀) atTop
          (nhds ((pbsSystemMatrix ex1A₁ ex1A₂)⁻¹ *ᵥ pbsRhs ex1A₁ b₁ b₂)) := by
  obtain ⟨_, hup_hi⟩ := ex1_upperBound_mem_Ioo
  have hnot : ¬ (3.1 : ℝ) < 1 + 1 / pbsMuMax ex1A₁ ex1A₂ := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact hnot ((spectralRadius_pbsIterMatrix_lt_one_iff_of_pos ex1_rank_eq ex1_posDef_hessian
      ex1_right_ne_zero (by norm_num : (0 : ℝ) < 3.1)).mp (not_le.mp hlt))
  · intro h
    exact hnot ((forall_tendsto_pbsStep_iterate_iff_of_pos ex1_rank_eq ex1_posDef_hessian
      ex1_right_ne_zero (by norm_num : (0 : ℝ) < 3.1) 0 0).mp (h 0 0))

/-- Optimal convergence factor attainment and minimization over `(0, 1 + 1 / pbsMuMax)` for
Example 1 (`\label{Thm2}`). -/
theorem ex1_isLeast_spectralRadius :
    IsLeast
      ((fun α : ℝ ↦ spectralRadius ℂ ((pbsIterMatrix ex1A₁ ex1A₂ α).map Complex.ofReal)) ''
        Set.Ioo 0 (1 + 1 / pbsMuMax ex1A₁ ex1A₂))
      (ENNReal.ofReal (pbsOptimalRadius ex1A₁ ex1A₂)) :=
  isLeast_spectralRadius_pbsIterMatrix ex1_rank_eq ex1_posDef_hessian ex1_right_ne_zero

/-- Preconditioned GMRES terminates on Example 1 in at most `10` iterations, and at
`α = pbsAlphaOpt ex1A₁ ex1A₂` every complex eigenvalue of `pbsPrecondMatrix ex1A₁ ex1A₂ α` lies
strictly inside `‖λ - 1‖ < 1` with positive real part. -/
theorem ex1_gmresIterate_terminates (b₁ : Fin 3 → ℝ) (b₂ : Fin 4 → ℝ)
    (x₀ : EuclideanSpace ℝ ((Fin 3 ⊕ Fin 4) ⊕ Fin 3)) :
    let α := pbsAlphaOpt ex1A₁ ex1A₂
    let Pα := pbsPrecondMatrix ex1A₁ ex1A₂ α
    let rhs := WithLp.toLp 2 (pbsPrecondRhs ex1A₁ ex1A₂ α b₁ b₂)
    rhs - Pα.toEuclideanLin (Pα.gmresIterate rhs x₀ 10) = 0 ∧
      Pα.gmresIterate rhs x₀ 10 =
        WithLp.toLp 2 ((pbsSystemMatrix ex1A₁ ex1A₂)⁻¹ *ᵥ pbsRhs ex1A₁ b₁ b₂) ∧
      (∀ (lam : ℂ) (v : (Fin 3 ⊕ Fin 4) ⊕ Fin 3 → ℂ), v ≠ 0 →
        Pα.map Complex.ofReal *ᵥ v = lam • v → ‖lam - 1‖ < 1 ∧ 0 < lam.re) := by
  dsimp only
  obtain ⟨hopt_pos, hopt_hi⟩ := pbsAlphaOpt_mem_Ioo ex1_rank_eq ex1_posDef_hessian ex1_right_ne_zero
  obtain ⟨hres, hsol⟩ := gmresIterate_pbsPrecondMatrix_card (α := pbsAlphaOpt ex1A₁ ex1A₂)
    ex1_rank_eq ex1_posDef_hessian b₁ b₂ x₀
    (by decide : Fintype.card ((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ≤ 10)
  refine ⟨hres, hsol, fun lam v hv hPv ↦ ⟨?_, ?_⟩⟩
  · exact (pbsPrecondMatrix_eigenvalue_norm_sub_one_lt_one_iff_of_pos ex1_rank_eq
      ex1_posDef_hessian ex1_right_ne_zero hopt_pos).mpr hopt_hi lam v hv hPv
  · exact pbsPrecondMatrix_eigenvalue_re_pos_of_mem_Ioo ex1_rank_eq ex1_posDef_hessian
      ex1_right_ne_zero ⟨hopt_pos, hopt_hi⟩ hv hPv

/-- Active `λ ≠ 1` eigenvector witness on Example 1 (`α = 1`, `λ = 1 - μ_max ≠ 1`): constructs an
explicit eigenvector `vec3 x₀ y₀ z₀` satisfying
`pbsPrecondMatrix ex1A₁ ex1A₂ 1 *ᵥ vec3 x₀ y₀ z₀ = (1 - μ_max) • vec3 x₀ y₀ z₀` with `y₀ ≠ 0`,
`x₀ = (lam - 1)⁻¹ • P⁻¹ A₂ᵀ y₀`, and `z₀ = A₂ᵀ y₀`. -/
theorem ex1_precond_eigenvector_ne_one :
    let μ := pbsMuMax ex1A₁ ex1A₂
    let lam := 1 - μ
    let x₀ := ex1MuVec μ
    let y₀ := -(ex1A₂ *ᵥ x₀)
    let z₀ := ex1A₂ᵀ *ᵥ y₀
    lam ≠ 1 ∧ vec3 x₀ y₀ z₀ ≠ 0 ∧
      pbsPrecondMatrix ex1A₁ ex1A₂ 1 *ᵥ vec3 x₀ y₀ z₀ = lam • vec3 x₀ y₀ z₀ ∧
      y₀ ≠ 0 ∧ x₀ = (lam - 1)⁻¹ • ((ex1A₁ᵀ * ex1A₁)⁻¹ *ᵥ (ex1A₂ᵀ *ᵥ y₀)) ∧
      z₀ = ex1A₂ᵀ *ᵥ y₀ := by
  dsimp only
  set μ : ℝ := pbsMuMax ex1A₁ ex1A₂
  set lam : ℝ := 1 - μ
  set x₀ : Fin 3 → ℝ := ex1MuVec μ
  set y₀ : Fin 4 → ℝ := -(ex1A₂ *ᵥ x₀)
  set z₀ : Fin 3 → ℝ := ex1A₂ᵀ *ᵥ y₀
  have hμ_pos : 0 < μ := (pbsMuMax_pos_iff ex1_rank_eq).mpr ex1_right_ne_zero
  have hlam : lam ≠ 1 := fun h1 ↦ hμ_pos.ne' (by linarith)
  have hvec_ne : vec3 x₀ y₀ z₀ ≠ 0 := fun h0 ↦ by
    have hx2 : x₀ 2 = 0 := congrFun (vec3_eq_zero_iff.mp h0).1 2
    simp only [x₀, ex1MuVec_def, Fin.isValue, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hx2
    linarith
  have hQ_eig : pbsQMatrix ex1A₁ ex1A₂ *ᵥ x₀ = μ • x₀ := by
    have hsqrt_sq : Real.sqrt 8108397 ^ 2 = 8108397 := Real.sq_sqrt (by norm_num)
    have hquad : 6889 * μ ^ 2 - 4009 * μ + 289 = 0 := by
      have hμeq : μ = (4009 + Real.sqrt 8108397) / 13778 := ex1_pbsMuMax_eq
      rw [hμeq]
      linear_combination hsqrt_sq / 27556
    exact ex1_pbsQMatrix_eigenvector_of_quadratic hquad
  have hPdet : IsUnit (ex1A₁ᵀ * ex1A₁).det :=
    (ex1A₁ᵀ * ex1A₁).isUnit_iff_isUnit_det.mp ex1_posDef_gram.isUnit
  have hAx : (ex1A₂ᵀ * ex1A₂) *ᵥ x₀ = μ • ((ex1A₁ᵀ * ex1A₁) *ᵥ x₀) := by
    have hmul := congrArg ((ex1A₁ᵀ * ex1A₁) *ᵥ ·) hQ_eig
    rwa [pbsQMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hPdet,
      Matrix.one_mul, mulVec_smul] at hmul
  have heig : pbsPrecondMatrix ex1A₁ ex1A₂ 1 *ᵥ vec3 x₀ y₀ z₀ = lam • vec3 x₀ y₀ z₀ := by
    rw [pbsPrecondMatrix_mulVec_vec3_eq_smul_iff ex1A₁ ex1A₂ 1 ex1_posDef_gram.isUnit]
    refine ⟨?_, ?_, by simp [z₀]⟩
    · have hz_eq : z₀ = -(μ • ((ex1A₁ᵀ * ex1A₁) *ᵥ x₀)) := by
        dsimp [z₀, y₀]
        rw [mulVec_neg, mulVec_mulVec, hAx]
      rw [hz_eq, show lam - 1 = -μ by ring, neg_smul]
    · rw [show (1 : ℝ) - 1 * lam = μ by ring, show lam - 1 = -μ by ring]
      dsimp [y₀]
      rw [smul_neg, neg_smul, neg_neg]
  obtain ⟨hy, hx, hz⟩ :=
    pbsPrecondMatrix_eigenvector_of_ne_one 1 ex1_posDef_gram.isUnit hlam hvec_ne heig
  exact ⟨hlam, hvec_ne, heig, hy, hx, hz⟩

/-- Active `α = 1`, `λ = 1` eigenvector witness on Example 1: even vectors `vec3 x 0 0` with
`ex1A₂ *ᵥ x ≠ 0` are `1`-eigenvectors of `pbsPrecondMatrix ex1A₁ ex1A₂ 1`. -/
theorem ex1_precond_one_eigenvector_one :
    let x : Fin 3 → ℝ := ![1, 0, 0]
    ex1A₂ *ᵥ x ≠ 0 ∧ vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) ≠ 0 ∧
      pbsPrecondMatrix ex1A₁ ex1A₂ 1 *ᵥ vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) =
        (1 : ℝ) • vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) := by
  dsimp only
  set x : Fin 3 → ℝ := ![1, 0, 0]
  have hAx : ex1A₂ *ᵥ x ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp [x, ex1A₂_def, mulVec, dotProduct, Fin.sum_univ_three] at h00
  have hx : x ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp [x] at h00
  have hpair := (pbsPrecondMatrix_one_eigenvector_one_iff ex1A₁ ex1A₂ ex1_posDef_gram.isUnit
    x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ)).mpr ⟨Or.inl hx, rfl⟩
  exact ⟨hAx, hpair.1, hpair.2⟩

/-- Active `α = 2 ≠ 1`, `λ = 1` eigenvector and non-eigenvector separation witness on Example 1:
`v₀ = ![0, 1, -1] ∈ ker ex1A₂.mulVecLin` produces a `1`-eigenvector `vec3 v₀ 0 0`, whereas
`x = ![1, 0, 0] ∉ ker ex1A₂.mulVecLin` does not. -/
theorem ex1_precond_eigenvector_one_of_ne_one :
    let v₀ : Fin 3 → ℝ := ![0, 1, -1]
    let x : Fin 3 → ℝ := ![1, 0, 0]
    v₀ ≠ 0 ∧ v₀ ∈ LinearMap.ker ex1A₂.mulVecLin ∧
      pbsPrecondMatrix ex1A₁ ex1A₂ 2 *ᵥ vec3 v₀ (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) =
        (1 : ℝ) • vec3 v₀ (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) ∧
      pbsPrecondMatrix ex1A₁ ex1A₂ 2 *ᵥ vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) ≠
        (1 : ℝ) • vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) := by
  dsimp only
  set v₀ : Fin 3 → ℝ := ![0, 1, -1]
  set x : Fin 3 → ℝ := ![1, 0, 0]
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    simp [v₀] at h1
  have hker : v₀ ∈ LinearMap.ker ex1A₂.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext i
    fin_cases i <;> simp [v₀, ex1A₂_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hgood := (pbsPrecondMatrix_eigenvector_one_iff_of_ne_one ex1A₁ ex1A₂
    ex1_posDef_gram.isUnit (by norm_num : (2 : ℝ) ≠ 1) v₀ (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ)).mpr
    ⟨Or.inl hv₀, rfl, hker⟩
  have hbad : pbsPrecondMatrix ex1A₁ ex1A₂ 2 *ᵥ vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) ≠
      (1 : ℝ) • vec3 x (0 : Fin 4 → ℝ) (0 : Fin 3 → ℝ) := fun heq ↦ by
    have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 0
    have hmem := ((pbsPrecondMatrix_eigenvector_one_iff_of_ne_one ex1A₁ ex1A₂
      ex1_posDef_gram.isUnit (by norm_num : (2 : ℝ) ≠ 1) x (0 : Fin 4 → ℝ)
      (0 : Fin 3 → ℝ)).mp
      ⟨fun h0 ↦ hx (vec3_eq_zero_iff.mp h0).1, heq⟩).2.2
    rw [LinearMap.mem_ker, mulVecLin_apply] at hmem
    have h00 := congrFun hmem 0
    simp [x, ex1A₂_def, mulVec, dotProduct, Fin.sum_univ_three] at h00
  exact ⟨hv₀, hker, hgood.2, hbad⟩

/-- Indefinite-Hessian sharpness witness: when `A₁ = 1` (full column rank) and `A₂ = 2 • 1` on
`Fin 1`, `A₁ᵀ * A₁ - A₂ᵀ * A₂ = -3 • 1` is not positive definite, `pbsQMatrix A₁ A₂` has
eigenvalue `4 ∉ Set.Ico 0 1`, and `pbsStep A₁ A₂ 1 0 0` diverges on the `4`-eigenvector of
`pbsIterMatrix A₁ A₂ 1`. -/
theorem exists_rank_eq_not_posDef_eigenvalue_gt_one :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    A₁.rank = Fintype.card (Fin 1) ∧ ¬ (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      (∃ v : Fin 1 → ℝ, v ≠ 0 ∧ pbsQMatrix A₁ A₂ *ᵥ v = (4 : ℝ) • v ∧
        (4 : ℝ) ∉ Set.Ico (0 : ℝ) 1) ∧
      ∃ w : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ, w ≠ 0 ∧
        pbsIterMatrix A₁ A₂ 1 *ᵥ w = (4 : ℝ) • w ∧
        ¬ Tendsto (fun k : ℕ ↦ (pbsStep A₁ A₂ 1 0 0)^[k] w) atTop
          (nhds ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ))) := by
  dsimp only
  set A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set A₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hrank : A₁.rank = Fintype.card (Fin 1) := by simp [A₁]
  have hv_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0
    norm_num at h
  have hnot : ¬ (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := fun hSPD ↦ by
    have hpos := hSPD.dotProduct_mulVec_pos hv_ne
    simp only [A₁, A₂, transpose_one, Matrix.one_mul, transpose_smul, smul_mul_smul_comm,
      sub_mulVec, one_mulVec, smul_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, star_trivial] at hpos
    norm_num at hpos
  have hP1 : A₁ᵀ * A₁ = 1 := by simp [A₁]
  have hQv : pbsQMatrix A₁ A₂ *ᵥ (fun _ ↦ (1 : ℝ)) = (4 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    rw [pbsQMatrix_def, hP1, inv_one, Matrix.one_mul]
    ext i
    fin_cases i
    simp [A₂, mulVec, dotProduct]
    norm_num
  let x : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ -2
  let z : Fin 1 → ℝ := fun _ ↦ -4
  have hw_ne : vec3 x y z ≠ 0 := fun h0 ↦ hv_ne (vec3_eq_zero_iff.mp h0).1
  have hw_eig : pbsIterMatrix A₁ A₂ 1 *ᵥ vec3 x y z = (4 : ℝ) • vec3 x y z := by
    have hM : IsUnit (pbsM A₁ A₂ (1 : ℝ)) :=
      (isUnit_pbsM_iff A₁ A₂ 1).mpr (by rw [hP1]; exact isUnit_one)
    have hMdet : IsUnit (pbsM A₁ A₂ (1 : ℝ)).det :=
      (pbsM A₁ A₂ (1 : ℝ)).isUnit_iff_isUnit_det.mp hM
    have hN : pbsN A₂ (1 : ℝ) *ᵥ vec3 x y z = (4 : ℝ) • (pbsM A₁ A₂ (1 : ℝ) *ᵥ vec3 x y z) := by
      rw [pbsN_def, pbsM_def, fromBlocks3_mulVec_vec3, fromBlocks3_mulVec_vec3, hP1, vec3_smul,
        vec3_ext_iff]
      simp only [sub_self, zero_smul, zero_mulVec, neg_mulVec, one_mulVec, add_zero, zero_add,
        smul_mulVec, A₂, transpose_smul, transpose_one]
      refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [x, y, z]; norm_num
    have hG := congrArg ((pbsM A₁ A₂ (1 : ℝ))⁻¹ *ᵥ ·) hN
    rw [mulVec_mulVec, ← splittingIterMatrix_def, ← pbsIterMatrix_def] at hG
    conv_rhs at hG => rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hMdet, one_mulVec]
    exact hG
  have hdiv : ¬ Tendsto (fun k : ℕ ↦ (pbsStep A₁ A₂ 1 0 0)^[k] (vec3 x y z)) atTop
      (nhds ((pbsSystemMatrix A₁ A₂)⁻¹ *ᵥ pbsRhs A₁ (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ))) := by
    have hrhs0 : pbsRhs A₁ (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) = 0 := by
      rw [pbsRhs_def, mulVec_zero, vec3_zero]
    rw [hrhs0, mulVec_zero]
    have hstep : ∀ k : ℕ,
        (pbsStep A₁ A₂ 1 0 0)^[k] (vec3 x y z) = ((4 : ℝ) ^ k) • vec3 x y z := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, pbsStep_def,
          splittingStep_eq_splittingIterMatrix_mulVec_add, hrhs0, mulVec_zero, add_zero,
          ← pbsIterMatrix_def, mulVec_smul, hw_eig, smul_smul, pow_succ]
    intro htend
    have hcoord := ((continuous_apply (Sum.inl (Sum.inl (0 : Fin 1)))).tendsto 0).comp htend
    have hlim : Tendsto (fun k : ℕ ↦ (4 : ℝ) ^ k) atTop (nhds 0) := by
      simp only [Function.comp_def, hstep, Pi.smul_apply, vec3_inl_inl, smul_eq_mul, x,
        mul_one] at hcoord
      exact hcoord
    have hge : ∀ k : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ k := fun k ↦ by
      exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
    have hge0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge)
    norm_num at hge0
  exact ⟨hrank, hnot, ⟨fun _ ↦ 1, hv_ne, hQv, by simp⟩, vec3 x y z, hw_ne, hw_eig, hdiv⟩

end NonVacuityAndSharpness

end Papers.arxiv_2507_16938
