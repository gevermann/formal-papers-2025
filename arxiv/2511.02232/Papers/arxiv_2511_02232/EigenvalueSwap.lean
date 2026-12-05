module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2511_02232.SchurBasics
public import Papers.arxiv_2511_02232.Sylvester

/-!
# Quaternion Eigenvalue Swapping and Adjacent Schur Block Transformations

Once a square quaternion matrix $A \in M_n(\mathbb{H})$ is reduced to upper-triangular quaternion
Schur form $T = U^{\mathsf{H}} A U$ with standardized diagonal entries in the closed upper
half-plane $\mathbb{C}_+$, practical eigensolvers and aggressive early deflation require swapping
consecutive diagonal entries via unitary similarity transformations preserving `IsQuatSchurForm`.

This module formalizes the $2 \times 2$ and embedded adjacent eigenvalue-swapping results of
Section 4.1 of Jia, Shao, and Shao (`arXiv:2511.02232`) under standard Lean axioms:

1. **Planar $2 \times 2$ quaternion Givens swap**: Given $t_{1,1}, t_{2,2}, t_{1,2}, \chi \in
   \mathbb{H}$ solving $t_{1,1}\chi - \chi t_{2,2} = -t_{1,2}$, the unitary rotation
   $G(\chi) = \begin{pmatrix} c & -s \\ s & \overline{c} \end{pmatrix}$ with
   $s = (1 + \|\chi\|^2)^{-1/2}$ and $c = s\chi$ conjugates
   $\begin{pmatrix} t_{1,1} & t_{1,2} \\ 0 & t_{2,2} \end{pmatrix}$ to
   $\begin{pmatrix} t_{2,2} & t_{2,2}\overline{\chi} - \overline{\chi}t_{1,1} \\ 0 & t_{1,1}
   \end{pmatrix}$.
2. **Exact off-diagonal-preserving $2 \times 2$ unitary swap**: When $t_{1,1}, t_{2,2} \in
   \mathbb{C}_+$, right-multiplying $G(\chi)$ by $\mathrm{diag}(\mu_1, \mu_2)$ with
   $\mu_1 = i \exp(-i\arg\chi_1 - i\arg(t_{1,1} - \overline{t_{2,2}}))$ and
   $\mu_2 = i \exp(i\arg\chi_1 - i\arg(t_{1,1} - \overline{t_{2,2}}))$ restores $t_{1,2}$ when
   $t_{1,1} \neq t_{2,2}$ (and taking $I_2$ when $t_{1,1} = t_{2,2}$ yields the unconditional
   existence theorem).
3. **Computational $2 \times 2$ Givens swap and embedded consecutive swaps on `Fin n`**:
   Omitting the phase diagonal yields the practical Givens swap algorithm, whose embeddings on
   planes $\{k, k + 1\}$ preserve off-block entries and zero patterns and swap consecutive Schur
   diagonal entries.

## Main declarations

* `Papers.arxiv_2511_02232.twoByTwoUpper`, `Papers.arxiv_2511_02232.swapGivensSin`,
  `Papers.arxiv_2511_02232.swapGivensCos`, `Papers.arxiv_2511_02232.swapGivensMatrix`,
  `Papers.arxiv_2511_02232.swapGivensMatrix_mem_unitary`,
  `Papers.arxiv_2511_02232.swapGivensMatrix_conjTranspose_mul_twoByTwoUpper`: planar $2 \times 2$
  Givens rotation and similarity swap identity.
* `Papers.arxiv_2511_02232.swapPhase₁`, `Papers.arxiv_2511_02232.swapPhase₂`,
  `Papers.arxiv_2511_02232.exp_two_mul_arg_mul_I_mul_star`,
  `Papers.arxiv_2511_02232.swapExactUnitary`,
  `Papers.arxiv_2511_02232.swapExactUnitary_mem_unitary`,
  `Papers.arxiv_2511_02232.swapExactUnitary_conj_of_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.exists_unitary_swap_twoByTwo`,
  `Papers.arxiv_2511_02232.exists_unitary_swap_twoByTwo_of_isStandardComplex`: exact
  off-diagonal-preserving $2 \times 2$ unitary eigenvalue swap.
* `Papers.arxiv_2511_02232.algSwapGivens`, `Papers.arxiv_2511_02232.algSwapMatrix`,
  `Papers.arxiv_2511_02232.algSwapGivens_mem_unitary`,
  `Papers.arxiv_2511_02232.algSwapGivens_conj_eq_algSwapMatrix`,
  `Papers.arxiv_2511_02232.isQuatSchurForm_algSwapMatrix`: computational $2 \times 2$ Givens
  eigenvalue-swapping algorithm.
* `Papers.arxiv_2511_02232.embedAdjacentTwoByTwo`,
  `Papers.arxiv_2511_02232.embedAdjacentTwoByTwo_mem_unitary`,
  `Papers.arxiv_2511_02232.conj_embedAdjacentTwoByTwo_apply_of_notMem`,
  `Papers.arxiv_2511_02232.conj_embedAdjacentTwoByTwo_row_zero_of_notMem`,
  `Papers.arxiv_2511_02232.conj_embedAdjacentTwoByTwo_col_zero_of_notMem`,
  `Papers.arxiv_2511_02232.algSwapAdjacent`,
  `Papers.arxiv_2511_02232.conj_algSwapAdjacent_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.conj_algSwapAdjacent_diag_eq_swap`: embedded consecutive $2 \times 2$
  transformations and adjacent Schur diagonal swaps on `Fin n`.

## Source correspondence

* `allinone.tex`, Section 4.1 (`\label{subsec:swap}`,
  lines 568–680):
  - Equations `\label{eq:Givens-G}`, `\label{eq:swap}` (lines 599–627):
    `twoByTwoUpper`, `twoByTwoUpper_mulVec_sylv_iff`, `swapGivensSin`, `swapGivensCos`,
    `swapGivensMatrix`, `swapGivensMatrix_mem_unitary`,
    `swapGivensMatrix_conjTranspose_mul_twoByTwoUpper`.
  - Theorem 1 (`\label{thm:swap}`, lines 581–642):
    `swapPhase₁`, `swapPhase₂`, `exp_two_mul_arg_mul_I_mul_star`, `swapExactUnitary`,
    `swapExactUnitary_mem_unitary`, `swapExactUnitary_conj_of_isQuatSchurForm`,
    `exists_unitary_swap_twoByTwo`, `exists_unitary_swap_twoByTwo_of_isStandardComplex`.
  - Algorithm 5 (`\label{alg:swap}`, lines 644–649, 657–679):
    `algSwapGivens`, `algSwapMatrix`, `algSwapGivens_mem_unitary`, `algSwapScalarSylv_eq_some`,
    `algSwapGivens_conj_eq_algSwapMatrix`, `isQuatSchurForm_algSwapMatrix`,
    `algSwapMatrix_zero_zero`, `algSwapMatrix_one_one`.
  - Embedded consecutive swaps on `Fin n` (lines 576–577, 650–653):
    `embedAdjacentTwoByTwo`, `embedAdjacentTwoByTwo_mem_unitary`,
    `conj_embedAdjacentTwoByTwo_submatrix`, `conj_embedAdjacentTwoByTwo_apply_of_notMem`,
    `conj_embedAdjacentTwoByTwo_row_zero_of_notMem`,
    `conj_embedAdjacentTwoByTwo_col_zero_of_notMem`, `algSwapAdjacent`,
    `conj_algSwapAdjacent_isQuatSchurForm`, `conj_algSwapAdjacent_diag_eq_swap`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2511_02232

/-! ### 1. Planar $2 \times 2$ upper-triangular blocks and Givens unitary swap -/

private theorem ext_fin_two {M N : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> assumption

/-- Upper-triangular $2 \times 2$ quaternion matrix
$\begin{pmatrix} t_{1,1} & t_{1,2} \\ 0 & t_{2,2} \end{pmatrix}$. -/
def twoByTwoUpper (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => t₁₁
    | 0, 1 => t₁₂
    | 1, 0 => 0
    | 1, 1 => t₂₂

/-- Defining formula for `twoByTwoUpper`. -/
theorem twoByTwoUpper_def (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    twoByTwoUpper t₁₁ t₁₂ t₂₂ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => t₁₁
        | 0, 1 => t₁₂
        | 1, 0 => 0
        | 1, 1 => t₂₂ := by rfl

/-- `(0, 0)` entry of `twoByTwoUpper`. -/
@[simp, grind =]
theorem twoByTwoUpper_zero_zero (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    twoByTwoUpper t₁₁ t₁₂ t₂₂ 0 0 = t₁₁ := by rfl

/-- `(0, 1)` entry of `twoByTwoUpper`. -/
@[simp, grind =]
theorem twoByTwoUpper_zero_one (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    twoByTwoUpper t₁₁ t₁₂ t₂₂ 0 1 = t₁₂ := by rfl

/-- `(1, 0)` entry of `twoByTwoUpper`. -/
@[simp, grind =]
theorem twoByTwoUpper_one_zero (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    twoByTwoUpper t₁₁ t₁₂ t₂₂ 1 0 = 0 := by rfl

/-- `(1, 1)` entry of `twoByTwoUpper`. -/
@[simp, grind =]
theorem twoByTwoUpper_one_one (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    twoByTwoUpper t₁₁ t₁₂ t₂₂ 1 1 = t₂₂ := by rfl

/-- `twoByTwoUpper t₁₁ t₁₂ t₂₂` is upper triangular. -/
theorem isUpperTriangular_twoByTwoUpper (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    (twoByTwoUpper t₁₁ t₁₂ t₂₂).IsUpperTriangular := by
  intro i j hji
  fin_cases i <;> fin_cases j
  · exact absurd hji (lt_irrefl _)
  · exact absurd hji (by decide)
  · rfl
  · exact absurd hji (lt_irrefl _)

/-- Every upper-triangular $2 \times 2$ quaternion matrix `T` equals
`twoByTwoUpper (T 0 0) (T 0 1) (T 1 1)`. -/
theorem eq_twoByTwoUpper_of_isUpperTriangular {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : T.IsUpperTriangular) :
    T = twoByTwoUpper (T 0 0) (T 0 1) (T 1 1) :=
  ext_fin_two rfl rfl (hT (by decide : (0 : Fin 2) < 1)) rfl

/-- `twoByTwoUpper t₁₁ t₁₂ t₂₂` is in quaternion Schur form if and only if both `t₁₁` and `t₂₂`
satisfy `IsStandardComplex`. -/
theorem isQuatSchurForm_twoByTwoUpper_iff (t₁₁ t₁₂ t₂₂ : ℍ[ℝ]) :
    IsQuatSchurForm (twoByTwoUpper t₁₁ t₁₂ t₂₂) ↔
      IsStandardComplex t₁₁ ∧ IsStandardComplex t₂₂ := by
  rw [isQuatSchurForm_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨h 0, h 1⟩, fun ⟨h₁, h₂⟩ ↦ ⟨isUpperTriangular_twoByTwoUpper _ _ _, ?_⟩⟩
  intro i; fin_cases i <;> assumption

/-- Eigenvector reformulation of the $1 \times 1$ Sylvester equation:
`twoByTwoUpper t₁₁ t₁₂ t₂₂ *ᵥ ![χ, 1] = fun i ↦ (![χ, 1] i) * t₂₂` holds if and only if
`t₁₁ * χ - χ * t₂₂ = -t₁₂`. -/
theorem twoByTwoUpper_mulVec_sylv_iff (t₁₁ t₁₂ t₂₂ χ : ℍ[ℝ]) :
    (twoByTwoUpper t₁₁ t₁₂ t₂₂ *ᵥ ![χ, 1] = fun i ↦ (![χ, 1] i) * t₂₂) ↔
      t₁₁ * χ - χ * t₂₂ = -t₁₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have h0 := congr_fun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, twoByTwoUpper_zero_zero,
      twoByTwoUpper_zero_one, mul_one] at h0
    calc
      t₁₁ * χ - χ * t₂₂ = t₁₁ * χ - (t₁₁ * χ + t₁₂) := by rw [h0]
      _ = -t₁₂ := by abel
  · fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, twoByTwoUpper_zero_zero,
        twoByTwoUpper_zero_one, mul_one]
      calc
        t₁₁ * χ + t₁₂ = (t₁₁ * χ - χ * t₂₂) + t₁₂ + χ * t₂₂ := by abel
        _ = -t₁₂ + t₁₂ + χ * t₂₂ := by rw [h]
        _ = χ * t₂₂ := by abel
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Real sine parameter $s = (1 + \|\chi\|^2)^{-1/2}$ of the quaternionic Givens swap matrix. -/
noncomputable def swapGivensSin (χ : ℍ[ℝ]) : ℝ :=
  (Real.sqrt (1 + ‖χ‖ ^ 2))⁻¹

/-- Defining formula for `swapGivensSin`. -/
theorem swapGivensSin_def (χ : ℍ[ℝ]) :
    swapGivensSin χ = (Real.sqrt (1 + ‖χ‖ ^ 2))⁻¹ := by rfl

/-- Quaternionic cosine parameter $c = s\chi$ of the quaternionic Givens swap matrix. -/
noncomputable def swapGivensCos (χ : ℍ[ℝ]) : ℍ[ℝ] :=
  swapGivensSin χ • χ

/-- Defining formula for `swapGivensCos`. -/
theorem swapGivensCos_def (χ : ℍ[ℝ]) :
    swapGivensCos χ = swapGivensSin χ • χ := by rfl

/-- Quaternionic $2 \times 2$ Givens rotation matrix
$\begin{pmatrix} c & -s \\ s & \overline{c} \end{pmatrix}$ associated with $\chi \in \mathbb{H}$. -/
noncomputable def swapGivensMatrix (χ : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => swapGivensCos χ
    | 0, 1 => -(swapGivensSin χ : ℍ[ℝ])
    | 1, 0 => (swapGivensSin χ : ℍ[ℝ])
    | 1, 1 => star (swapGivensCos χ)

/-- Defining formula for `swapGivensMatrix`. -/
theorem swapGivensMatrix_def (χ : ℍ[ℝ]) :
    swapGivensMatrix χ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => swapGivensCos χ
        | 0, 1 => -(swapGivensSin χ : ℍ[ℝ])
        | 1, 0 => (swapGivensSin χ : ℍ[ℝ])
        | 1, 1 => star (swapGivensCos χ) := by rfl

/-- `(0, 0)` entry of `swapGivensMatrix`. -/
@[simp, grind =]
theorem swapGivensMatrix_zero_zero (χ : ℍ[ℝ]) :
    swapGivensMatrix χ 0 0 = swapGivensCos χ := by rfl

/-- `(0, 1)` entry of `swapGivensMatrix`. -/
@[simp, grind =]
theorem swapGivensMatrix_zero_one (χ : ℍ[ℝ]) :
    swapGivensMatrix χ 0 1 = -(swapGivensSin χ : ℍ[ℝ]) := by rfl

/-- `(1, 0)` entry of `swapGivensMatrix`. -/
@[simp, grind =]
theorem swapGivensMatrix_one_zero (χ : ℍ[ℝ]) :
    swapGivensMatrix χ 1 0 = (swapGivensSin χ : ℍ[ℝ]) := by rfl

/-- `(1, 1)` entry of `swapGivensMatrix`. -/
@[simp, grind =]
theorem swapGivensMatrix_one_one (χ : ℍ[ℝ]) :
    swapGivensMatrix χ 1 1 = star (swapGivensCos χ) := by rfl

/-- `swapGivensSin χ` is strictly positive for every `χ : ℍ[ℝ]`. -/
theorem swapGivensSin_pos (χ : ℍ[ℝ]) : 0 < swapGivensSin χ := by
  rw [swapGivensSin_def]; positivity

/-- Normalization identity $s^2 (1 + \|\chi\|^2) = 1$ for `swapGivensSin`. -/
theorem swapGivensSin_sq_mul_one_add_norm_sq (χ : ℍ[ℝ]) :
    swapGivensSin χ ^ 2 * (1 + ‖χ‖ ^ 2) = 1 := by
  have hpos : 0 < 1 + ‖χ‖ ^ 2 := by positivity
  rw [swapGivensSin_def, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private theorem star_mul_self_eq_coe_norm_sq (χ : ℍ[ℝ]) :
    star χ * χ = ((‖χ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private theorem self_mul_star_eq_coe_norm_sq (χ : ℍ[ℝ]) :
    χ * star χ = ((‖χ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private theorem star_cos_eq (χ : ℍ[ℝ]) :
    star (swapGivensCos χ) = swapGivensSin χ • star χ := by
  simp [swapGivensCos_def]

private theorem star_cos_mul_cos_add_sin_sq (χ : ℍ[ℝ]) :
    star (swapGivensCos χ) * swapGivensCos χ +
      (swapGivensSin χ : ℍ[ℝ]) * (swapGivensSin χ : ℍ[ℝ]) = 1 := by
  rw [star_cos_eq, swapGivensCos_def, smul_mul_smul_comm,
    star_mul_self_eq_coe_norm_sq, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
    ← Quaternion.coe_mul, ← Quaternion.coe_add, ← Quaternion.coe_one]
  congr 1
  calc
    swapGivensSin χ * swapGivensSin χ * ‖χ‖ ^ 2 + swapGivensSin χ * swapGivensSin χ =
        swapGivensSin χ ^ 2 * (1 + ‖χ‖ ^ 2) := by ring
    _ = 1 := swapGivensSin_sq_mul_one_add_norm_sq χ

private theorem cos_mul_star_cos_add_sin_sq (χ : ℍ[ℝ]) :
    swapGivensCos χ * star (swapGivensCos χ) +
      (swapGivensSin χ : ℍ[ℝ]) * (swapGivensSin χ : ℍ[ℝ]) = 1 := by
  rw [star_cos_eq, swapGivensCos_def, smul_mul_smul_comm,
    self_mul_star_eq_coe_norm_sq, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
    ← Quaternion.coe_mul, ← Quaternion.coe_add, ← Quaternion.coe_one]
  congr 1
  calc
    swapGivensSin χ * swapGivensSin χ * ‖χ‖ ^ 2 + swapGivensSin χ * swapGivensSin χ =
        swapGivensSin χ ^ 2 * (1 + ‖χ‖ ^ 2) := by ring
    _ = 1 := swapGivensSin_sq_mul_one_add_norm_sq χ

/-- `swapGivensMatrix χ` is unitary for every `χ : ℍ[ℝ]`. -/
theorem swapGivensMatrix_mem_unitary (χ : ℍ[ℝ]) :
    swapGivensMatrix χ ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  refine ⟨ext_fin_two ?_ ?_ ?_ ?_, ext_fin_two ?_ ?_ ?_ ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, star_cos_mul_cos_add_sin_sq]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,
      Quaternion.coe_commutes (swapGivensSin χ) (star (swapGivensCos χ))]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,
      Quaternion.coe_commutes (swapGivensSin χ) (swapGivensCos χ)]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, swapGivensMatrix_zero_one, swapGivensMatrix_one_one,
      star_neg, Quaternion.star_coe, star_star, neg_mul_neg, Matrix.one_apply_eq]
    rw [add_comm]; exact cos_mul_star_cos_add_sin_sq χ
  · simp [Matrix.mul_apply, Fin.sum_univ_two, cos_mul_star_cos_add_sin_sq]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,
      Quaternion.coe_commutes (swapGivensSin χ) (swapGivensCos χ)]
  · simp [Matrix.mul_apply, Fin.sum_univ_two,
      Quaternion.coe_commutes (swapGivensSin χ) (star (swapGivensCos χ))]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, swapGivensMatrix_one_zero, swapGivensMatrix_one_one,
      Quaternion.star_coe, star_star, Matrix.one_apply_eq]
    rw [add_comm]; exact star_cos_mul_cos_add_sin_sq χ

/-- **Planar $2 \times 2$ Givens swap identity**: for all `t₁₁ t₂₂ t₁₂ χ : ℍ[ℝ]` satisfying the
scalar Sylvester equation `t₁₁ * χ - χ * t₂₂ = -t₁₂`, conjugating `twoByTwoUpper t₁₁ t₁₂ t₂₂` by
`swapGivensMatrix χ` swaps `t₁₁` and `t₂₂` while preserving upper triangularity, with new `(0, 1)`
entry `t₂₂ * star χ - star χ * t₁₁`. -/
theorem swapGivensMatrix_conjTranspose_mul_twoByTwoUpper {t₁₁ t₂₂ t₁₂ χ : ℍ[ℝ]}
    (hχ : t₁₁ * χ - χ * t₂₂ = -t₁₂) :
    (swapGivensMatrix χ)ᴴ * twoByTwoUpper t₁₁ t₁₂ t₂₂ * swapGivensMatrix χ =
      twoByTwoUpper t₂₂ (t₂₂ * star χ - star χ * t₁₁) t₁₁ := by
  let s : ℝ := swapGivensSin χ
  have hs_sq : s * s * (1 + ‖χ‖ ^ 2) = 1 := by
    simpa [sq] using swapGivensSin_sq_mul_one_add_norm_sq χ
  have ht₁₂ : t₁₂ = χ * t₂₂ - t₁₁ * χ :=
    (neg_eq_iff_eq_neg.mpr hχ).symm.trans (neg_sub _ _)
  have hTG : twoByTwoUpper t₁₁ t₁₂ t₂₂ * swapGivensMatrix χ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => s • (χ * t₂₂)
        | 0, 1 => s • (-t₁₁ + t₁₂ * star χ)
        | 1, 0 => s • t₂₂
        | 1, 1 => s • (t₂₂ * star χ) := by
    refine ext_fin_two ?_ ?_ ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, twoByTwoUpper_zero_zero,
        twoByTwoUpper_zero_one, swapGivensMatrix_zero_zero, swapGivensMatrix_one_zero,
        swapGivensCos_def, Matrix.of_apply]
      rw [mul_smul_comm, ← Quaternion.coe_commutes s t₁₂, Quaternion.coe_mul_eq_smul,
        ← smul_add, ht₁₂]; congr 1; abel
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, twoByTwoUpper_zero_zero,
        twoByTwoUpper_zero_one, swapGivensMatrix_zero_one, swapGivensMatrix_one_one,
        swapGivensCos_def, mul_neg, Matrix.of_apply]
      have hsc : star (swapGivensSin χ • χ) = s • star χ := star_cos_eq χ
      rw [hsc, ← Quaternion.coe_commutes s t₁₁, Quaternion.coe_mul_eq_smul,
        mul_smul_comm, ← smul_neg, ← smul_add]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, twoByTwoUpper_one_zero,
        twoByTwoUpper_one_one, swapGivensMatrix_zero_zero, swapGivensMatrix_one_zero,
        zero_mul, zero_add, Matrix.of_apply]
      rw [← Quaternion.coe_commutes s t₂₂, Quaternion.coe_mul_eq_smul]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, twoByTwoUpper_one_zero,
        twoByTwoUpper_one_one, swapGivensMatrix_zero_one, swapGivensMatrix_one_one,
        swapGivensCos_def, zero_mul, zero_add, Matrix.of_apply]
      have hsc : star (swapGivensSin χ • χ) = s • star χ := star_cos_eq χ
      rw [hsc, mul_smul_comm]
  rw [Matrix.mul_assoc, hTG]
  have hsc : star (swapGivensSin χ • χ) = s • star χ := star_cos_eq χ
  refine ext_fin_two ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      swapGivensMatrix_zero_zero, swapGivensMatrix_one_zero, swapGivensCos_def,
      Quaternion.star_coe, Matrix.of_apply, twoByTwoUpper_zero_zero]
    rw [hsc, smul_mul_smul_comm, mul_smul_comm, Quaternion.coe_mul_eq_smul,
      smul_smul, ← mul_assoc (star χ) χ t₂₂, star_mul_self_eq_coe_norm_sq,
      Quaternion.coe_mul_eq_smul, smul_smul, ← add_smul]
    have hc : s * s * ‖χ‖ ^ 2 + s * s = 1 := by linarith
    rw [hc, one_smul]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      swapGivensMatrix_zero_zero, swapGivensMatrix_one_zero, swapGivensCos_def,
      Quaternion.star_coe, Matrix.of_apply, twoByTwoUpper_zero_one]
    rw [hsc, smul_mul_smul_comm, mul_smul_comm, Quaternion.coe_mul_eq_smul,
      smul_smul, ← smul_add]
    have hmid : star χ * (-t₁₁ + t₁₂ * star χ) + t₂₂ * star χ =
        (1 + ‖χ‖ ^ 2 : ℝ) • (t₂₂ * star χ - star χ * t₁₁) := by
      rw [ht₁₂, mul_add, mul_neg, sub_mul, mul_sub]
      have h1 : star χ * (χ * t₂₂ * star χ) = ‖χ‖ ^ 2 • (t₂₂ * star χ) := by
        calc
          star χ * (χ * t₂₂ * star χ) = (star χ * χ) * (t₂₂ * star χ) := by simp only [mul_assoc]
          _ = ‖χ‖ ^ 2 • (t₂₂ * star χ) := by
            rw [star_mul_self_eq_coe_norm_sq, Quaternion.coe_mul_eq_smul]
      have h2 : star χ * (t₁₁ * χ * star χ) = ‖χ‖ ^ 2 • (star χ * t₁₁) := by
        calc
          star χ * (t₁₁ * χ * star χ) = (star χ * t₁₁) * (χ * star χ) := by simp only [mul_assoc]
          _ = ‖χ‖ ^ 2 • (star χ * t₁₁) := by
            rw [self_mul_star_eq_coe_norm_sq, ← Quaternion.coe_commutes _ (star χ * t₁₁),
              Quaternion.coe_mul_eq_smul]
      rw [h1, h2, add_smul, one_smul, smul_sub]; abel
    rw [hmid, smul_smul, hs_sq, one_smul]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      swapGivensMatrix_zero_one, swapGivensMatrix_one_one, swapGivensCos_def, star_neg,
      Quaternion.star_coe, star_star, neg_mul, Matrix.of_apply, twoByTwoUpper_one_zero]
    rw [mul_smul_comm, Quaternion.coe_mul_eq_smul, smul_smul, smul_mul_smul_comm, neg_add_cancel]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      swapGivensMatrix_zero_one, swapGivensMatrix_one_one, swapGivensCos_def, star_neg,
      Quaternion.star_coe, star_star, neg_mul, Matrix.of_apply, twoByTwoUpper_one_one]
    rw [mul_smul_comm, Quaternion.coe_mul_eq_smul, smul_smul, ← smul_neg, smul_mul_smul_comm,
      ← smul_add]
    have hbot : -(-t₁₁ + t₁₂ * star χ) + χ * (t₂₂ * star χ) = (1 + ‖χ‖ ^ 2 : ℝ) • t₁₁ := by
      rw [ht₁₂, neg_add_rev, neg_neg, sub_mul]
      have hcancel : χ * (t₂₂ * star χ) + -(χ * t₂₂ * star χ - t₁₁ * χ * star χ) =
          t₁₁ * (χ * star χ) := by simp only [mul_assoc]; abel
      calc
        -(χ * t₂₂ * star χ - t₁₁ * χ * star χ) + t₁₁ + χ * (t₂₂ * star χ) =
            t₁₁ + (χ * (t₂₂ * star χ) + -(χ * t₂₂ * star χ - t₁₁ * χ * star χ)) := by abel
        _ = t₁₁ + t₁₁ * (χ * star χ) := by rw [hcancel]
        _ = (1 + ‖χ‖ ^ 2 : ℝ) • t₁₁ := by
          rw [self_mul_star_eq_coe_norm_sq, ← Quaternion.coe_commutes _ t₁₁,
            Quaternion.coe_mul_eq_smul, add_smul, one_smul]
    rw [hbot, smul_smul, hs_sq, one_smul]

/-! ### 2. Exact off-diagonal-preserving $2 \times 2$ unitary swap -/

/-- First unit-modulus complex phase factor
$\mu_1 = i \exp(-i \arg(\chi_1) - i \arg(t_{1,1} - \overline{t_{2,2}}))$ restoring $t_{1,2}$ after
a $2 \times 2$ Givens swap. -/
noncomputable def swapPhase₁ (χ₁ t₁₁ t₂₂ : ℂ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * Complex.arg χ₁ - Complex.I * Complex.arg (t₁₁ - star t₂₂))

private theorem swapPhase₁_def (χ₁ t₁₁ t₂₂ : ℂ) :
    swapPhase₁ χ₁ t₁₁ t₂₂ =
      Complex.I *
        Complex.exp (-Complex.I * Complex.arg χ₁ - Complex.I * Complex.arg (t₁₁ - star t₂₂)) := by
  rfl

/-- Second unit-modulus complex phase factor
$\mu_2 = i \exp(i \arg(\chi_1) - i \arg(t_{1,1} - \overline{t_{2,2}}))$ restoring $t_{1,2}$ after
a $2 \times 2$ Givens swap. -/
noncomputable def swapPhase₂ (χ₁ t₁₁ t₂₂ : ℂ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * Complex.arg χ₁ - Complex.I * Complex.arg (t₁₁ - star t₂₂))

private theorem swapPhase₂_def (χ₁ t₁₁ t₂₂ : ℂ) :
    swapPhase₂ χ₁ t₁₁ t₂₂ =
      Complex.I *
        Complex.exp (Complex.I * Complex.arg χ₁ - Complex.I * Complex.arg (t₁₁ - star t₂₂)) := by
  rfl

/-- Universal complex argument-conjugation identity: for every complex number `z : ℂ` (including
`z = 0`, where `Complex.arg 0 = 0`), $\exp(2 i \arg z)\,\overline{z} = z$. -/
theorem exp_two_mul_arg_mul_I_mul_star (z : ℂ) :
    Complex.exp (2 * Complex.I * Complex.arg z) * star z = z := by
  have hz := Complex.norm_mul_exp_arg_mul_I z
  have hstar : star z = ↑‖z‖ * Complex.exp (-(↑(Complex.arg z) * Complex.I)) := by
    rw [Complex.star_def]
    calc
      (starRingEnd ℂ) z = (starRingEnd ℂ) (↑‖z‖ * Complex.exp (↑(Complex.arg z) * Complex.I)) := by
        rw [hz]
      _ = ↑‖z‖ * Complex.exp (-(↑(Complex.arg z) * Complex.I)) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg]
  rw [hstar, mul_left_comm, ← Complex.exp_add]
  have hexp : 2 * Complex.I * ↑(Complex.arg z) + -(↑(Complex.arg z) * Complex.I) =
      ↑(Complex.arg z) * Complex.I := by ring
  rw [hexp, hz]

/-- `swapPhase₁ χ₁ t₁₁ t₂₂` has complex modulus `1`. -/
theorem norm_swapPhase₁ (χ₁ t₁₁ t₂₂ : ℂ) : ‖swapPhase₁ χ₁ t₁₁ t₂₂‖ = 1 := by
  rw [swapPhase₁_def, norm_mul, Complex.norm_I, one_mul]
  have harg : -Complex.I * ↑(Complex.arg χ₁) - Complex.I * ↑(Complex.arg (t₁₁ - star t₂₂)) =
      ↑(-Complex.arg χ₁ - Complex.arg (t₁₁ - star t₂₂)) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- `swapPhase₂ χ₁ t₁₁ t₂₂` has complex modulus `1`. -/
theorem norm_swapPhase₂ (χ₁ t₁₁ t₂₂ : ℂ) : ‖swapPhase₂ χ₁ t₁₁ t₂₂‖ = 1 := by
  rw [swapPhase₂_def, norm_mul, Complex.norm_I, one_mul]
  have harg : Complex.I * ↑(Complex.arg χ₁) - Complex.I * ↑(Complex.arg (t₁₁ - star t₂₂)) =
      ↑(Complex.arg χ₁ - Complex.arg (t₁₁ - star t₂₂)) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Phase product identity for the first right complex component:
$\overline{\mu_1}\,\mu_2 = \exp(2 i \arg \chi_1)$. -/
theorem star_swapPhase₁_mul_swapPhase₂ (χ₁ t₁₁ t₂₂ : ℂ) :
    star (swapPhase₁ χ₁ t₁₁ t₂₂) * swapPhase₂ χ₁ t₁₁ t₂₂ =
      Complex.exp (2 * Complex.I * Complex.arg χ₁) := by
  let θ₁ : ℝ := Complex.arg χ₁
  let θ₂ : ℝ := Complex.arg (t₁₁ - star t₂₂)
  change (starRingEnd ℂ) (Complex.I * Complex.exp (-Complex.I * ↑θ₁ - Complex.I * ↑θ₂)) *
      (Complex.I * Complex.exp (Complex.I * ↑θ₁ - Complex.I * ↑θ₂)) =
    Complex.exp (2 * Complex.I * ↑θ₁)
  rw [map_mul, Complex.conj_I, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ) (-Complex.I * ↑θ₁ - Complex.I * ↑θ₂) =
      Complex.I * ↑θ₁ + Complex.I * ↑θ₂ := by simp
  rw [hc]
  calc
    -Complex.I * Complex.exp (Complex.I * ↑θ₁ + Complex.I * ↑θ₂) *
        (Complex.I * Complex.exp (Complex.I * ↑θ₁ - Complex.I * ↑θ₂)) =
      (-Complex.I * Complex.I) * (Complex.exp (Complex.I * ↑θ₁ + Complex.I * ↑θ₂) *
        Complex.exp (Complex.I * ↑θ₁ - Complex.I * ↑θ₂)) := by ring
    _ = Complex.exp (2 * Complex.I * ↑θ₁) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, ← Complex.exp_add]; congr 1; ring

/-- Phase product identity for the second right complex component:
$\overline{\mu_1}\,\overline{\mu_2} = -\exp(2 i \arg(t_{1,1} - \overline{t_{2,2}}))$. -/
theorem star_swapPhase₁_mul_star_swapPhase₂ (χ₁ t₁₁ t₂₂ : ℂ) :
    star (swapPhase₁ χ₁ t₁₁ t₂₂) * star (swapPhase₂ χ₁ t₁₁ t₂₂) =
      -Complex.exp (2 * Complex.I * Complex.arg (t₁₁ - star t₂₂)) := by
  let θ₁ : ℝ := Complex.arg χ₁
  let θ₂ : ℝ := Complex.arg (t₁₁ - star t₂₂)
  change (starRingEnd ℂ) (Complex.I * Complex.exp (-Complex.I * ↑θ₁ - Complex.I * ↑θ₂)) *
      (starRingEnd ℂ) (Complex.I * Complex.exp (Complex.I * ↑θ₁ - Complex.I * ↑θ₂)) =
    -Complex.exp (2 * Complex.I * ↑θ₂)
  rw [map_mul, map_mul, Complex.conj_I, ← Complex.exp_conj, ← Complex.exp_conj]
  have hc₁ : (starRingEnd ℂ) (-Complex.I * ↑θ₁ - Complex.I * ↑θ₂) =
      Complex.I * ↑θ₁ + Complex.I * ↑θ₂ := by simp
  have hc₂ : (starRingEnd ℂ) (Complex.I * ↑θ₁ - Complex.I * ↑θ₂) =
      -Complex.I * ↑θ₁ + Complex.I * ↑θ₂ := by simp
  rw [hc₁, hc₂]
  calc
    -Complex.I * Complex.exp (Complex.I * ↑θ₁ + Complex.I * ↑θ₂) *
        (-Complex.I * Complex.exp (-Complex.I * ↑θ₁ + Complex.I * ↑θ₂)) =
      (-Complex.I * -Complex.I) * (Complex.exp (Complex.I * ↑θ₁ + Complex.I * ↑θ₂) *
        Complex.exp (-Complex.I * ↑θ₁ + Complex.I * ↑θ₂)) := by ring
    _ = -Complex.exp (2 * Complex.I * ↑θ₂) := by
      rw [neg_mul_neg, Complex.I_mul_I, neg_one_mul, ← Complex.exp_add]; congr 2; ring

private theorem star_coeComplex_eq (z : ℂ) :
    star (z : ℍ[ℝ]) = ((star z : ℂ) : ℍ[ℝ]) := by
  ext <;> simp

/-- Exact $2 \times 2$ unitary swap matrix $Q = G(\chi)\,\mathrm{diag}(\mu_1, \mu_2)$ (or $I_2$
when $T_{0,0} = T_{1,1}$) swapping standardized diagonal entries while preserving $T_{0,1}$. -/
noncomputable def swapExactUnitary (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] := by
  classical
  exact if T 0 0 = T 1 1 then 1
    else
      let t₁₁ := Quaternion.cFst (T 0 0)
      let t₂₂ := Quaternion.cFst (T 1 1)
      let χ := complexScalarSylvSolve t₁₁ t₂₂ (-T 0 1)
      swapGivensMatrix χ *
        Matrix.diagonal
          ![(swapPhase₁ (Quaternion.cFst χ) t₁₁ t₂₂ : ℍ[ℝ]),
            (swapPhase₂ (Quaternion.cFst χ) t₁₁ t₂₂ : ℍ[ℝ])]

/-- Defining formula for `swapExactUnitary` when `T 0 0 = T 1 1`. -/
theorem swapExactUnitary_of_eq {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : T 0 0 = T 1 1) :
    swapExactUnitary T = 1 := by
  classical
  unfold swapExactUnitary
  exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

/-- Defining formula for `swapExactUnitary` when `T 0 0 ≠ T 1 1`. -/
theorem swapExactUnitary_of_ne {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : T 0 0 ≠ T 1 1) :
    swapExactUnitary T =
      let t₁₁ := Quaternion.cFst (T 0 0)
      let t₂₂ := Quaternion.cFst (T 1 1)
      let χ := complexScalarSylvSolve t₁₁ t₂₂ (-T 0 1)
      swapGivensMatrix χ *
        Matrix.diagonal
          ![(swapPhase₁ (Quaternion.cFst χ) t₁₁ t₂₂ : ℍ[ℝ]),
            (swapPhase₂ (Quaternion.cFst χ) t₁₁ t₂₂ : ℍ[ℝ])] := by
  classical
  unfold swapExactUnitary
  exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

private theorem diagonal_coeComplex_two_mem_unitary {μ₁ μ₂ : ℂ}
    (h₁ : ‖μ₁‖ = 1) (h₂ : ‖μ₂‖ = 1) :
    Matrix.diagonal ![(μ₁ : ℍ[ℝ]), (μ₂ : ℍ[ℝ])] ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hs₁ : (starRingEnd ℂ) μ₁ * μ₁ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₁, one_pow,
      Complex.ofReal_one]
  have hs₂ : (starRingEnd ℂ) μ₂ * μ₂ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h₂, one_pow,
      Complex.ofReal_one]
  have hDH : (Matrix.diagonal ![(μ₁ : ℍ[ℝ]), (μ₂ : ℍ[ℝ])])ᴴ =
      Matrix.diagonal ![((star μ₁ : ℂ) : ℍ[ℝ]), ((star μ₂ : ℂ) : ℍ[ℝ])] :=
    ext_fin_two (by simp [star_coeComplex_eq]) (by simp) (by simp) (by simp [star_coeComplex_eq])
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hDH, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  exact ⟨ext_fin_two (by simp [← Quaternion.coeComplex_mul, hs₁]) (by simp) (by simp)
      (by simp [← Quaternion.coeComplex_mul, hs₂]),
    ext_fin_two (by simp [← Quaternion.coeComplex_mul, mul_comm μ₁, hs₁]) (by simp) (by simp)
      (by simp [← Quaternion.coeComplex_mul, mul_comm μ₂, hs₂])⟩

/-- `swapExactUnitary T` is unitary for every $2 \times 2$ quaternion matrix `T`. -/
theorem swapExactUnitary_mem_unitary (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    swapExactUnitary T ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  by_cases h : T 0 0 = T 1 1
  · rw [swapExactUnitary_of_eq h]; exact one_mem _
  · rw [swapExactUnitary_of_ne h]
    exact mul_mem (swapGivensMatrix_mem_unitary _)
      (diagonal_coeComplex_two_mem_unitary (norm_swapPhase₁ _ _ _) (norm_swapPhase₂ _ _ _))

private theorem conj_diagonal_twoByTwoUpper (d₁ d₂ x y z : ℍ[ℝ]) :
    (Matrix.diagonal ![d₁, d₂])ᴴ * twoByTwoUpper x y z * Matrix.diagonal ![d₁, d₂] =
      twoByTwoUpper (star d₁ * x * d₁) (star d₁ * y * d₂) (star d₂ * z * d₂) :=
  ext_fin_two (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

private theorem cFst_ne_and_ne_star_of_isQuatSchurForm {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (h : T 0 0 ≠ T 1 1) :
    Quaternion.cFst (T 0 0) ≠ Quaternion.cFst (T 1 1) ∧
      Quaternion.cFst (T 0 0) ≠ star (Quaternion.cFst (T 1 1)) := by
  have ht₁_coe := coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag 0)
  have ht₂_coe := coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag 1)
  have hne : Quaternion.cFst (T 0 0) ≠ Quaternion.cFst (T 1 1) :=
    fun heq ↦ h (by rw [← ht₁_coe, ← ht₂_coe, heq])
  exact (not_isQuatSimilar_coeComplex_iff _ _).mp
    ((not_isQuatSimilar_coeComplex_iff_ne_of_im_nonneg
      (im_cFst_nonneg_of_isStandardComplex (hT.isStandardComplex_diag 0))
      (im_cFst_nonneg_of_isStandardComplex (hT.isStandardComplex_diag 1))).mpr hne)

/-- **Exact off-diagonal-preserving $2 \times 2$ unitary swap**: for any $2 \times 2$ quaternion
matrix `T` in quaternion Schur form, conjugating `T` by `swapExactUnitary T` swaps `T 0 0` and
`T 1 1` while strictly preserving `T 0 1` and upper triangularity. -/
theorem swapExactUnitary_conj_of_isQuatSchurForm {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) :
    (swapExactUnitary T)ᴴ * T * swapExactUnitary T =
      twoByTwoUpper (T 1 1) (T 0 1) (T 0 0) := by
  have hT_eq : T = twoByTwoUpper (T 0 0) (T 0 1) (T 1 1) :=
    eq_twoByTwoUpper_of_isUpperTriangular hT.isUpperTriangular
  by_cases h : T 0 0 = T 1 1
  · rw [swapExactUnitary_of_eq h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hT_eq]
    rw [h]
  · rw [swapExactUnitary_of_ne h]
    let t₁₁ : ℂ := Quaternion.cFst (T 0 0)
    let t₂₂ : ℂ := Quaternion.cFst (T 1 1)
    have ht₁₁_coe : (t₁₁ : ℍ[ℝ]) = T 0 0 :=
      coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag 0)
    have ht₂₂_coe : (t₂₂ : ℍ[ℝ]) = T 1 1 :=
      coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag 1)
    obtain ⟨hne₁, hne₂⟩ := cFst_ne_and_ne_star_of_isQuatSchurForm hT h
    let χ : ℍ[ℝ] := complexScalarSylvSolve t₁₁ t₂₂ (-T 0 1)
    have hχ_sylv : T 0 0 * χ - χ * T 1 1 = -T 0 1 := by
      rw [← ht₁₁_coe, ← ht₂₂_coe]; exact complexScalarSylvSolve_spec hne₁ hne₂ (-T 0 1)
    let μ₁ : ℂ := swapPhase₁ (Quaternion.cFst χ) t₁₁ t₂₂
    let μ₂ : ℂ := swapPhase₂ (Quaternion.cFst χ) t₁₁ t₂₂
    let D : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![(μ₁ : ℍ[ℝ]), (μ₂ : ℍ[ℝ])]
    have hG_swap : (swapGivensMatrix χ)ᴴ * T * swapGivensMatrix χ =
        twoByTwoUpper (T 1 1) (T 1 1 * star χ - star χ * T 0 0) (T 0 0) := by
      conv_lhs => rw [hT_eq]
      exact swapGivensMatrix_conjTranspose_mul_twoByTwoUpper hχ_sylv
    change (swapGivensMatrix χ * D)ᴴ * T * (swapGivensMatrix χ * D) = _
    have hreassoc : (swapGivensMatrix χ * D)ᴴ * T * (swapGivensMatrix χ * D) =
        Dᴴ * ((swapGivensMatrix χ)ᴴ * T * swapGivensMatrix χ) * D := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hreassoc, hG_swap, conj_diagonal_twoByTwoUpper]
    have hμ₁_unit : star μ₁ * μ₁ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_swapPhase₁, one_pow, Complex.ofReal_one]
    have hμ₂_unit : star μ₂ * μ₂ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_swapPhase₂, one_pow, Complex.ofReal_one]
    congr 1
    · rw [← ht₂₂_coe, star_coeComplex_eq, ← Quaternion.coeComplex_mul,
        ← Quaternion.coeComplex_mul]
      congr 1; rw [mul_right_comm, hμ₁_unit, one_mul]
    · rw [star_coeComplex_eq]
      apply Quaternion.ext_cFst_cSnd
      · rw [← ht₁₁_coe, ← ht₂₂_coe]
        simp only [Quaternion.cFst_mul, Quaternion.cSnd_mul, Quaternion.cFst_sub,
          Quaternion.cSnd_sub, Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex,
          Quaternion.cFst_star, Quaternion.cSnd_star, zero_mul, mul_zero, star_zero, sub_zero]
        calc
          star μ₁ * (t₂₂ * star (Quaternion.cFst χ) - star (Quaternion.cFst χ) * t₁₁) * μ₂ =
              (t₂₂ - t₁₁) * ((star μ₁ * μ₂) * star (Quaternion.cFst χ)) := by ring
          _ = (t₂₂ - t₁₁) * Quaternion.cFst χ := by
            rw [star_swapPhase₁_mul_swapPhase₂, exp_two_mul_arg_mul_I_mul_star]
          _ = Quaternion.cFst (T 0 1) := by
            simp only [χ, cFst_complexScalarSylvSolve, Quaternion.cFst_neg]
            calc
              (t₂₂ - t₁₁) * (-Quaternion.cFst (T 0 1) / (t₁₁ - t₂₂)) =
                  (t₁₁ - t₂₂) * (Quaternion.cFst (T 0 1) / (t₁₁ - t₂₂)) := by ring
              _ = Quaternion.cFst (T 0 1) := mul_div_cancel₀ _ (sub_ne_zero.mpr hne₁)
      · rw [← ht₁₁_coe, ← ht₂₂_coe]
        simp only [Quaternion.cFst_mul, Quaternion.cSnd_mul, Quaternion.cFst_sub,
          Quaternion.cSnd_sub, Quaternion.cFst_coeComplex, Quaternion.cSnd_coeComplex,
          Quaternion.cFst_star, Quaternion.cSnd_star, zero_mul, mul_zero, add_zero, zero_add]
        have hdiff : t₂₂ * -Quaternion.cSnd χ - -Quaternion.cSnd χ * star t₁₁ =
            star (t₁₁ - star t₂₂) * Quaternion.cSnd χ := by
          simp only [star_sub, star_star]; ring
        calc
          star μ₁ * (t₂₂ * -Quaternion.cSnd χ - -Quaternion.cSnd χ * star t₁₁) * star μ₂ =
              (star μ₁ * star μ₂) * (t₂₂ * -Quaternion.cSnd χ - -Quaternion.cSnd χ * star t₁₁) := by
            ring
          _ = -((Complex.exp (2 * Complex.I * Complex.arg (t₁₁ - star t₂₂)) *
                star (t₁₁ - star t₂₂))) * Quaternion.cSnd χ := by
            rw [hdiff, star_swapPhase₁_mul_star_swapPhase₂]; ring
          _ = -(t₁₁ - star t₂₂) * Quaternion.cSnd χ := by rw [exp_two_mul_arg_mul_I_mul_star]
          _ = Quaternion.cSnd (T 0 1) := by
            simp only [χ, cSnd_complexScalarSylvSolve, Quaternion.cSnd_neg]
            calc
              -(t₁₁ - star t₂₂) * (-Quaternion.cSnd (T 0 1) / (t₁₁ - star t₂₂)) =
                  (t₁₁ - star t₂₂) * (Quaternion.cSnd (T 0 1) / (t₁₁ - star t₂₂)) := by ring
              _ = Quaternion.cSnd (T 0 1) := mul_div_cancel₀ _ (sub_ne_zero.mpr hne₂)
    · rw [← ht₁₁_coe, star_coeComplex_eq, ← Quaternion.coeComplex_mul,
        ← Quaternion.coeComplex_mul]
      congr 1; rw [mul_right_comm, hμ₂_unit, one_mul]

/-- **Existential $2 \times 2$ unitary swap over $\mathbb{C}_+$**: for any `t₁₁, t₂₂ : ℂ` with
`0 ≤ t₁₁.im` and `0 ≤ t₂₂.im` and any `t₁₂ : ℍ[ℝ]`, there exists a unitary $2 \times 2$ quaternion
matrix `Q` conjugating `twoByTwoUpper (t₁₁ : ℍ[ℝ]) t₁₂ (t₂₂ : ℍ[ℝ])` to
`twoByTwoUpper (t₂₂ : ℍ[ℝ]) t₁₂ (t₁₁ : ℍ[ℝ])`. -/
theorem exists_unitary_swap_twoByTwo {t₁₁ t₂₂ : ℂ} (ht₁ : 0 ≤ t₁₁.im) (ht₂ : 0 ≤ t₂₂.im)
    (t₁₂ : ℍ[ℝ]) :
    ∃ Q ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]),
      Qᴴ * twoByTwoUpper (t₁₁ : ℍ[ℝ]) t₁₂ (t₂₂ : ℍ[ℝ]) * Q =
        twoByTwoUpper (t₂₂ : ℍ[ℝ]) t₁₂ (t₁₁ : ℍ[ℝ]) := by
  let T := twoByTwoUpper (t₁₁ : ℍ[ℝ]) t₁₂ (t₂₂ : ℍ[ℝ])
  have hT : IsQuatSchurForm T :=
    (isQuatSchurForm_twoByTwoUpper_iff _ _ _).mpr
      ⟨isStandardComplex_coeComplex_iff.mpr ht₁, isStandardComplex_coeComplex_iff.mpr ht₂⟩
  exact ⟨swapExactUnitary T, swapExactUnitary_mem_unitary T,
    swapExactUnitary_conj_of_isQuatSchurForm hT⟩

/-- `IsStandardComplex` binder variant of `exists_unitary_swap_twoByTwo`. -/
theorem exists_unitary_swap_twoByTwo_of_isStandardComplex {t₁₁ t₂₂ : ℍ[ℝ]}
    (ht₁ : IsStandardComplex t₁₁) (ht₂ : IsStandardComplex t₂₂) (t₁₂ : ℍ[ℝ]) :
    ∃ Q ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]),
      Qᴴ * twoByTwoUpper t₁₁ t₁₂ t₂₂ * Q = twoByTwoUpper t₂₂ t₁₂ t₁₁ := by
  have hT : IsQuatSchurForm (twoByTwoUpper t₁₁ t₁₂ t₂₂) :=
    (isQuatSchurForm_twoByTwoUpper_iff _ _ _).mpr ⟨ht₁, ht₂⟩
  exact ⟨swapExactUnitary (twoByTwoUpper t₁₁ t₁₂ t₂₂),
    swapExactUnitary_mem_unitary _, swapExactUnitary_conj_of_isQuatSchurForm hT⟩

/-! ### 3. Computational $2 \times 2$ Givens eigenvalue-swapping algorithm -/

/-- Unitary Givens matrix returned by the $2 \times 2$ eigenvalue-swapping algorithm: `1` when
`T 0 0 = T 1 1`, and `swapGivensMatrix χ` for the scalar Sylvester solution `χ` otherwise. -/
noncomputable def algSwapGivens (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] := by
  classical
  exact if T 0 0 = T 1 1 then 1
    else swapGivensMatrix
      (complexScalarSylvSolve (Quaternion.cFst (T 0 0)) (Quaternion.cFst (T 1 1)) (-T 0 1))

/-- Defining formula for `algSwapGivens` when `T 0 0 = T 1 1`. -/
theorem algSwapGivens_of_eq {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : T 0 0 = T 1 1) :
    algSwapGivens T = 1 := by
  classical
  unfold algSwapGivens; exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

/-- Defining formula for `algSwapGivens` when `T 0 0 ≠ T 1 1`. -/
theorem algSwapGivens_of_ne {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : T 0 0 ≠ T 1 1) :
    algSwapGivens T = swapGivensMatrix
      (complexScalarSylvSolve (Quaternion.cFst (T 0 0)) (Quaternion.cFst (T 1 1)) (-T 0 1)) := by
  classical
  unfold algSwapGivens; exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

/-- Overwritten $2 \times 2$ matrix produced on exit by the Givens eigenvalue-swapping algorithm. -/
noncomputable def algSwapMatrix (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] := by
  classical
  exact if T 0 0 = T 1 1 then T
    else
      let χ := complexScalarSylvSolve (Quaternion.cFst (T 0 0)) (Quaternion.cFst (T 1 1)) (-T 0 1)
      twoByTwoUpper (T 1 1) (T 1 1 * star χ - star χ * T 0 0) (T 0 0)

/-- Defining formula for `algSwapMatrix` when `T 0 0 = T 1 1`. -/
theorem algSwapMatrix_of_eq {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : T 0 0 = T 1 1) :
    algSwapMatrix T = T := by
  classical
  unfold algSwapMatrix; exact ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

/-- Defining formula for `algSwapMatrix` when `T 0 0 ≠ T 1 1`. -/
theorem algSwapMatrix_of_ne {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (h : T 0 0 ≠ T 1 1) :
    algSwapMatrix T =
      let χ := complexScalarSylvSolve (Quaternion.cFst (T 0 0)) (Quaternion.cFst (T 1 1)) (-T 0 1)
      twoByTwoUpper (T 1 1) (T 1 1 * star χ - star χ * T 0 0) (T 0 0) := by
  classical
  unfold algSwapMatrix; exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

/-- `algSwapMatrix T` places `T 1 1` at `(0, 0)`. -/
@[simp, grind =]
theorem algSwapMatrix_zero_zero (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    algSwapMatrix T 0 0 = T 1 1 := by
  by_cases h : T 0 0 = T 1 1
  · rw [algSwapMatrix_of_eq h, h]
  · rw [algSwapMatrix_of_ne h, twoByTwoUpper_zero_zero]

/-- `algSwapMatrix T` places `T 0 0` at `(1, 1)`. -/
@[simp, grind =]
theorem algSwapMatrix_one_one (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    algSwapMatrix T 1 1 = T 0 0 := by
  by_cases h : T 0 0 = T 1 1
  · rw [algSwapMatrix_of_eq h, h]
  · rw [algSwapMatrix_of_ne h, twoByTwoUpper_one_one]

/-- `algSwapGivens T` is unitary for every $2 \times 2$ quaternion matrix `T`. -/
theorem algSwapGivens_mem_unitary (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    algSwapGivens T ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  by_cases h : T 0 0 = T 1 1
  · rw [algSwapGivens_of_eq h]; exact one_mem _
  · rw [algSwapGivens_of_ne h]; exact swapGivensMatrix_mem_unitary _

/-- When `IsQuatSchurForm T` and `T 0 0 ≠ T 1 1`, the checked scalar Sylvester solver
`algScalarSylvSolve` succeeds without exception and returns the `χ` used in `algSwapGivens T`. -/
theorem algSwapScalarSylv_eq_some {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (h : T 0 0 ≠ T 1 1) :
    algScalarSylvSolve (Quaternion.cFst (T 0 0)) (Quaternion.cFst (T 1 1)) (-T 0 1) =
      some (complexScalarSylvSolve (Quaternion.cFst (T 0 0))
        (Quaternion.cFst (T 1 1)) (-T 0 1)) := by
  obtain ⟨h₁, h₂⟩ := cFst_ne_and_ne_star_of_isQuatSchurForm hT h
  exact algScalarSylvSolve_of_ne h₁ h₂ (-T 0 1)

/-- For any $2 \times 2$ matrix `T` in quaternion Schur form,
`(algSwapGivens T)ᴴ * T * algSwapGivens T` equals the overwritten matrix `algSwapMatrix T`. -/
theorem algSwapGivens_conj_eq_algSwapMatrix {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) :
    (algSwapGivens T)ᴴ * T * algSwapGivens T = algSwapMatrix T := by
  by_cases h : T 0 0 = T 1 1
  · rw [algSwapGivens_of_eq h, algSwapMatrix_of_eq h, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  · rw [algSwapGivens_of_ne h, algSwapMatrix_of_ne h]
    obtain ⟨h₁, h₂⟩ := cFst_ne_and_ne_star_of_isQuatSchurForm hT h
    let χ := complexScalarSylvSolve (Quaternion.cFst (T 0 0)) (Quaternion.cFst (T 1 1)) (-T 0 1)
    have hχ : T 0 0 * χ - χ * T 1 1 = -T 0 1 := by
      have hspec := complexScalarSylvSolve_spec h₁ h₂ (-T 0 1)
      rwa [coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag 0),
        coeComplex_cFst_of_isStandardComplex (hT.isStandardComplex_diag 1)] at hspec
    conv_lhs => rw [eq_twoByTwoUpper_of_isUpperTriangular hT.isUpperTriangular]
    exact swapGivensMatrix_conjTranspose_mul_twoByTwoUpper hχ

/-- `algSwapMatrix T` preserves `IsQuatSchurForm`. -/
theorem isQuatSchurForm_algSwapMatrix {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) :
    IsQuatSchurForm (algSwapMatrix T) := by
  by_cases h : T 0 0 = T 1 1
  · rwa [algSwapMatrix_of_eq h]
  · rw [algSwapMatrix_of_ne h]
    exact (isQuatSchurForm_twoByTwoUpper_iff _ _ _).mpr
      ⟨hT.isStandardComplex_diag 1, hT.isStandardComplex_diag 0⟩

/-! ### 4. Embedded consecutive swaps on `Fin n` -/

/-- Embeds a $2 \times 2$ quaternion matrix `G` into the adjacent principal block
`{k, ⟨k.val + 1, hk⟩}` of `Matrix (Fin n) (Fin n) ℍ[ℝ]`, acting as the identity on all remaining
coordinates. -/
def embedAdjacentTwoByTwo {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  Matrix.of fun i j ↦
    if i = k then
      if j = k then G 0 0 else if j = k₁ then G 0 1 else 0
    else if i = k₁ then
      if j = k then G 1 0 else if j = k₁ then G 1 1 else 0
    else if i = j then 1 else 0

/-- Defining formula for `embedAdjacentTwoByTwo`. -/
theorem embedAdjacentTwoByTwo_def {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    embedAdjacentTwoByTwo k hk G =
      let k₁ : Fin n := ⟨k.val + 1, hk⟩
      Matrix.of fun i j ↦
        if i = k then
          if j = k then G 0 0 else if j = k₁ then G 0 1 else 0
        else if i = k₁ then
          if j = k then G 1 0 else if j = k₁ then G 1 1 else 0
        else if i = j then 1 else 0 := by rfl

private theorem ne_succ_of_lt {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    k ≠ ⟨k.val + 1, hk⟩ :=
  fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega

/-- `(k, k)` entry of `embedAdjacentTwoByTwo k hk G`. -/
@[simp, grind =]
theorem embedAdjacentTwoByTwo_apply_self_self {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    embedAdjacentTwoByTwo k hk G k k = G 0 0 := by
  simp [embedAdjacentTwoByTwo_def]

/-- `(k, k + 1)` entry of `embedAdjacentTwoByTwo k hk G`. -/
theorem embedAdjacentTwoByTwo_apply_self_succ {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    embedAdjacentTwoByTwo k hk G k ⟨k.val + 1, hk⟩ = G 0 1 := by
  simp [embedAdjacentTwoByTwo_def, (ne_succ_of_lt k hk).symm]

/-- `(k + 1, k)` entry of `embedAdjacentTwoByTwo k hk G`. -/
theorem embedAdjacentTwoByTwo_apply_succ_self {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    embedAdjacentTwoByTwo k hk G ⟨k.val + 1, hk⟩ k = G 1 0 := by
  simp [embedAdjacentTwoByTwo_def, (ne_succ_of_lt k hk).symm]

/-- `(k + 1, k + 1)` entry of `embedAdjacentTwoByTwo k hk G`. -/
theorem embedAdjacentTwoByTwo_apply_succ_succ {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    embedAdjacentTwoByTwo k hk G ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ = G 1 1 := by
  simp [embedAdjacentTwoByTwo_def, (ne_succ_of_lt k hk).symm]

/-- Outside `{k, ⟨k.val + 1, hk⟩}`, row `i` and column `i` of `embedAdjacentTwoByTwo k hk G` agree
with `(1 : Matrix (Fin n) (Fin n) ℍ[ℝ])`. -/
theorem embedAdjacentTwoByTwo_apply_of_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {i : Fin n}
    (hik : i ≠ k) (hik₁ : i ≠ ⟨k.val + 1, hk⟩) (j : Fin n) :
    embedAdjacentTwoByTwo k hk G i j = (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) i j ∧
      embedAdjacentTwoByTwo k hk G j i = (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) j i := by
  refine ⟨by simp [embedAdjacentTwoByTwo_def, hik, hik₁, Matrix.one_apply], ?_⟩
  by_cases hjk : j = k
  · rw [hjk, Matrix.one_apply_ne hik.symm, embedAdjacentTwoByTwo_def]
    simp [hik, hik₁]
  · by_cases hjk₁ : j = ⟨k.val + 1, hk⟩
    · rw [hjk₁, Matrix.one_apply_ne hik₁.symm, embedAdjacentTwoByTwo_def]
      simp [hik, hik₁]
    · simp [embedAdjacentTwoByTwo_def, hjk, hjk₁, Matrix.one_apply]

/-- Principal `{k, k + 1}` submatrix of `embedAdjacentTwoByTwo k hk G` equals `G`. -/
theorem embedAdjacentTwoByTwo_submatrix {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (embedAdjacentTwoByTwo k hk G).submatrix ![k, ⟨k.val + 1, hk⟩] ![k, ⟨k.val + 1, hk⟩] = G :=
  ext_fin_two (embedAdjacentTwoByTwo_apply_self_self k hk G)
    (embedAdjacentTwoByTwo_apply_self_succ k hk G)
    (embedAdjacentTwoByTwo_apply_succ_self k hk G)
    (embedAdjacentTwoByTwo_apply_succ_succ k hk G)

private theorem adjacent_cases {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    {P : Fin n → Prop} (hk0 : P k) (hk1 : P ⟨k.val + 1, hk⟩)
    (hother : ∀ i : Fin n, i ≠ k → i ≠ ⟨k.val + 1, hk⟩ → P i) (i : Fin n) : P i := by
  by_cases h0 : i = k
  · exact h0 ▸ hk0
  · by_cases h1 : i = ⟨k.val + 1, hk⟩
    · exact h1 ▸ hk1
    · exact hother i h0 h1

/-- Embedding `(1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ])` yields `(1 : Matrix (Fin n) (Fin n) ℍ[ℝ])`. -/
theorem embedAdjacentTwoByTwo_one {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    embedAdjacentTwoByTwo k hk 1 = 1 := by
  have hne := ne_succ_of_lt k hk
  refine Matrix.ext fun i j ↦ ?_
  refine adjacent_cases k hk ?_ ?_ (fun i hi0 hi1 ↦
    (embedAdjacentTwoByTwo_apply_of_ne k hk 1 hi0 hi1 j).1) i
  · refine adjacent_cases k hk (by simp) ?_ (fun j hj0 hj1 ↦
      (embedAdjacentTwoByTwo_apply_of_ne k hk 1 hj0 hj1 k).2) j
    rw [embedAdjacentTwoByTwo_apply_self_succ, Matrix.one_apply_ne hne]; simp
  · refine adjacent_cases k hk ?_ ?_ (fun j hj0 hj1 ↦
      (embedAdjacentTwoByTwo_apply_of_ne k hk 1 hj0 hj1 ⟨k.val + 1, hk⟩).2) j
    · rw [embedAdjacentTwoByTwo_apply_succ_self, Matrix.one_apply_ne hne.symm]; simp
    · rw [embedAdjacentTwoByTwo_apply_succ_succ, Matrix.one_apply_eq]; simp

/-- `embedAdjacentTwoByTwo k hk` commutes with conjugate transpose. -/
theorem embedAdjacentTwoByTwo_conjTranspose {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (embedAdjacentTwoByTwo k hk G)ᴴ = embedAdjacentTwoByTwo k hk Gᴴ := by
  have hne := ne_succ_of_lt k hk
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi0 : i = k <;> by_cases hi1 : i = ⟨k.val + 1, hk⟩ <;>
    by_cases hj0 : j = k <;> by_cases hj1 : j = ⟨k.val + 1, hk⟩
  all_goals
    simp only [embedAdjacentTwoByTwo_def, Matrix.conjTranspose_apply, Matrix.of_apply,
      hi0, hi1, hj0, hj1, hne.symm, ↓reduceIte, star_zero]
  · by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem sum_eq_add_adjacent {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (f : Fin n → ℍ[ℝ]) (hf : ∀ r : Fin n, r ≠ k → r ≠ ⟨k.val + 1, hk⟩ → f r = 0) :
    ∑ r : Fin n, f r = f k + f ⟨k.val + 1, hk⟩ := by
  have hsub : ({k, ⟨k.val + 1, hk⟩} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun r _ hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hf r hr.1 hr.2)]
  exact Finset.sum_pair (ne_succ_of_lt k hk)

private theorem mul_embedAdjacentTwoByTwo_of_col_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (i : Fin n) {j : Fin n} (hjk : j ≠ k) (hjk₁ : j ≠ ⟨k.val + 1, hk⟩) :
    (M * embedAdjacentTwoByTwo k hk G) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun r _ ↦ by
    rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G hjk hjk₁ r).2]),
    ← Matrix.mul_apply, Matrix.mul_one]

private theorem mul_embedAdjacentTwoByTwo_col_self {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (i : Fin n) :
    (M * embedAdjacentTwoByTwo k hk G) i k =
      M i k * G 0 0 + M i ⟨k.val + 1, hk⟩ * G 1 0 := by
  rw [Matrix.mul_apply, sum_eq_add_adjacent k hk _ (fun r hr0 hr1 ↦ by
    rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G hr0 hr1 k).1, Matrix.one_apply_ne hr0, mul_zero]),
    embedAdjacentTwoByTwo_apply_self_self, embedAdjacentTwoByTwo_apply_succ_self]

private theorem mul_embedAdjacentTwoByTwo_col_succ {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (i : Fin n) :
    (M * embedAdjacentTwoByTwo k hk G) i ⟨k.val + 1, hk⟩ =
      M i k * G 0 1 + M i ⟨k.val + 1, hk⟩ * G 1 1 := by
  rw [Matrix.mul_apply, sum_eq_add_adjacent k hk _ (fun r hr0 hr1 ↦ by
    rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G hr0 hr1 ⟨k.val + 1, hk⟩).1,
      Matrix.one_apply_ne hr1, mul_zero]),
    embedAdjacentTwoByTwo_apply_self_succ, embedAdjacentTwoByTwo_apply_succ_succ]

private theorem embedAdjacentTwoByTwo_mul_of_row_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ])
    {i : Fin n} (hik : i ≠ k) (hik₁ : i ≠ ⟨k.val + 1, hk⟩) (j : Fin n) :
    (embedAdjacentTwoByTwo k hk G * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun r _ ↦ by
    rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G hik hik₁ r).1]),
    ← Matrix.mul_apply, Matrix.one_mul]

private theorem embedAdjacentTwoByTwo_mul_row_self {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j : Fin n) :
    (embedAdjacentTwoByTwo k hk G * M) k j =
      G 0 0 * M k j + G 0 1 * M ⟨k.val + 1, hk⟩ j := by
  rw [Matrix.mul_apply, sum_eq_add_adjacent k hk _ (fun r hr0 hr1 ↦ by
    rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G hr0 hr1 k).2,
      Matrix.one_apply_ne hr0.symm, zero_mul]),
    embedAdjacentTwoByTwo_apply_self_self, embedAdjacentTwoByTwo_apply_self_succ]

private theorem embedAdjacentTwoByTwo_mul_row_succ {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j : Fin n) :
    (embedAdjacentTwoByTwo k hk G * M) ⟨k.val + 1, hk⟩ j =
      G 1 0 * M k j + G 1 1 * M ⟨k.val + 1, hk⟩ j := by
  rw [Matrix.mul_apply, sum_eq_add_adjacent k hk _ (fun r hr0 hr1 ↦ by
    rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G hr0 hr1 ⟨k.val + 1, hk⟩).2,
      Matrix.one_apply_ne hr1.symm, zero_mul]),
    embedAdjacentTwoByTwo_apply_succ_self, embedAdjacentTwoByTwo_apply_succ_succ]

/-- `embedAdjacentTwoByTwo k hk` preserves matrix multiplication. -/
theorem embedAdjacentTwoByTwo_mul {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    embedAdjacentTwoByTwo k hk G₁ * embedAdjacentTwoByTwo k hk G₂ =
      embedAdjacentTwoByTwo k hk (G₁ * G₂) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi0 : i = k
  · rw [hi0, embedAdjacentTwoByTwo_mul_row_self]
    by_cases hj0 : j = k
    · rw [hj0, embedAdjacentTwoByTwo_apply_self_self, embedAdjacentTwoByTwo_apply_succ_self,
        embedAdjacentTwoByTwo_apply_self_self, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hj1 : j = ⟨k.val + 1, hk⟩
      · rw [hj1, embedAdjacentTwoByTwo_apply_self_succ, embedAdjacentTwoByTwo_apply_succ_succ,
          embedAdjacentTwoByTwo_apply_self_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G₂ hj0 hj1 k).2,
          (embedAdjacentTwoByTwo_apply_of_ne k hk G₂ hj0 hj1 ⟨k.val + 1, hk⟩).2,
          (embedAdjacentTwoByTwo_apply_of_ne k hk (G₁ * G₂) hj0 hj1 k).2,
          Matrix.one_apply_ne (Ne.symm hj0), Matrix.one_apply_ne (Ne.symm hj1),
          mul_zero, mul_zero, add_zero]
  · by_cases hi1 : i = ⟨k.val + 1, hk⟩
    · rw [hi1, embedAdjacentTwoByTwo_mul_row_succ]
      by_cases hj0 : j = k
      · rw [hj0, embedAdjacentTwoByTwo_apply_self_self, embedAdjacentTwoByTwo_apply_succ_self,
          embedAdjacentTwoByTwo_apply_succ_self, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hj1 : j = ⟨k.val + 1, hk⟩
        · rw [hj1, embedAdjacentTwoByTwo_apply_self_succ, embedAdjacentTwoByTwo_apply_succ_succ,
            embedAdjacentTwoByTwo_apply_succ_succ, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [(embedAdjacentTwoByTwo_apply_of_ne k hk G₂ hj0 hj1 k).2,
            (embedAdjacentTwoByTwo_apply_of_ne k hk G₂ hj0 hj1 ⟨k.val + 1, hk⟩).2,
            (embedAdjacentTwoByTwo_apply_of_ne k hk (G₁ * G₂) hj0 hj1 ⟨k.val + 1, hk⟩).2,
            Matrix.one_apply_ne (Ne.symm hj0), Matrix.one_apply_ne (Ne.symm hj1),
            mul_zero, mul_zero, add_zero]
    · rw [embedAdjacentTwoByTwo_mul_of_row_ne k hk G₁ _ hi0 hi1,
        (embedAdjacentTwoByTwo_apply_of_ne k hk G₂ hi0 hi1 j).1,
        (embedAdjacentTwoByTwo_apply_of_ne k hk (G₁ * G₂) hi0 hi1 j).1]

/-- Embedding a unitary $2 \times 2$ matrix into `{k, k + 1}` produces a unitary $n \times n$
matrix. -/
theorem embedAdjacentTwoByTwo_mem_unitary {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    {G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hG : G ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :
    embedAdjacentTwoByTwo k hk G ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hG ⊢
  rw [embedAdjacentTwoByTwo_conjTranspose, embedAdjacentTwoByTwo_mul, embedAdjacentTwoByTwo_mul,
    hG.1, hG.2, embedAdjacentTwoByTwo_one]
  exact ⟨rfl, rfl⟩

/-- On the `{k, k + 1}` principal submatrix, conjugating `M` by `embedAdjacentTwoByTwo k hk G`
agrees with conjugating the `{k, k + 1}` principal submatrix of `M` by `G`. -/
theorem conj_embedAdjacentTwoByTwo_submatrix {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ((embedAdjacentTwoByTwo k hk G)ᴴ * M * embedAdjacentTwoByTwo k hk G).submatrix
        ![k, ⟨k.val + 1, hk⟩] ![k, ⟨k.val + 1, hk⟩] =
      Gᴴ * M.submatrix ![k, ⟨k.val + 1, hk⟩] ![k, ⟨k.val + 1, hk⟩] * G := by
  rw [embedAdjacentTwoByTwo_conjTranspose, Matrix.mul_assoc]
  refine ext_fin_two ?_ ?_ ?_ ?_
  · simp only [Matrix.submatrix_apply, Matrix.cons_val_zero]
    rw [embedAdjacentTwoByTwo_mul_row_self, mul_embedAdjacentTwoByTwo_col_self,
      mul_embedAdjacentTwoByTwo_col_self]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
      mul_assoc]
    abel
  · simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [embedAdjacentTwoByTwo_mul_row_self, mul_embedAdjacentTwoByTwo_col_succ,
      mul_embedAdjacentTwoByTwo_col_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
      mul_assoc]
    abel
  · simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [embedAdjacentTwoByTwo_mul_row_succ, mul_embedAdjacentTwoByTwo_col_self,
      mul_embedAdjacentTwoByTwo_col_self]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
      mul_assoc]
    abel
  · simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [embedAdjacentTwoByTwo_mul_row_succ, mul_embedAdjacentTwoByTwo_col_succ,
      mul_embedAdjacentTwoByTwo_col_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
      mul_assoc]
    abel

/-- Off-block entry preservation: for `i, j ∉ {k, ⟨k.val + 1, hk⟩}`, conjugating `M` by
`embedAdjacentTwoByTwo k hk G` leaves `M i j` unchanged. -/
theorem conj_embedAdjacentTwoByTwo_apply_of_notMem {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) {i j : Fin n}
    (hi : i ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin n)))
    (hj : j ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin n))) :
    ((embedAdjacentTwoByTwo k hk G)ᴴ * M * embedAdjacentTwoByTwo k hk G) i j = M i j := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi hj
  rw [embedAdjacentTwoByTwo_conjTranspose, Matrix.mul_assoc,
    embedAdjacentTwoByTwo_mul_of_row_ne k hk Gᴴ _ hi.1 hi.2,
    mul_embedAdjacentTwoByTwo_of_col_ne k hk M G i hj.1 hj.2]

/-- Off-block row-zero preservation: if `i ∉ {k, ⟨k.val + 1, hk⟩}` and both `M i k = 0` and
`M i ⟨k.val + 1, hk⟩ = 0`, then conjugating `M` by `embedAdjacentTwoByTwo k hk G` preserves both
zeros. -/
theorem conj_embedAdjacentTwoByTwo_row_zero_of_notMem {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) {i : Fin n}
    (hi : i ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin n)))
    (hM : M i k = 0 ∧ M i ⟨k.val + 1, hk⟩ = 0) :
    ((embedAdjacentTwoByTwo k hk G)ᴴ * M * embedAdjacentTwoByTwo k hk G) i k = 0 ∧
      ((embedAdjacentTwoByTwo k hk G)ᴴ * M * embedAdjacentTwoByTwo k hk G) i
        ⟨k.val + 1, hk⟩ = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
  rw [embedAdjacentTwoByTwo_conjTranspose, Matrix.mul_assoc]
  exact ⟨by rw [embedAdjacentTwoByTwo_mul_of_row_ne k hk Gᴴ _ hi.1 hi.2,
      mul_embedAdjacentTwoByTwo_col_self, hM.1, hM.2, zero_mul, zero_mul, add_zero],
    by rw [embedAdjacentTwoByTwo_mul_of_row_ne k hk Gᴴ _ hi.1 hi.2,
      mul_embedAdjacentTwoByTwo_col_succ, hM.1, hM.2, zero_mul, zero_mul, add_zero]⟩

/-- Off-block column-zero preservation: if `j ∉ {k, ⟨k.val + 1, hk⟩}` and both `M k j = 0` and
`M ⟨k.val + 1, hk⟩ j = 0`, then conjugating `M` by `embedAdjacentTwoByTwo k hk G` preserves both
zeros. -/
theorem conj_embedAdjacentTwoByTwo_col_zero_of_notMem {n : ℕ} (k : Fin n) (hk : k.val + 1 < n)
    (G : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) {j : Fin n}
    (hj : j ∉ ({k, ⟨k.val + 1, hk⟩} : Set (Fin n)))
    (hM : M k j = 0 ∧ M ⟨k.val + 1, hk⟩ j = 0) :
    ((embedAdjacentTwoByTwo k hk G)ᴴ * M * embedAdjacentTwoByTwo k hk G) k j = 0 ∧
      ((embedAdjacentTwoByTwo k hk G)ᴴ * M * embedAdjacentTwoByTwo k hk G)
        ⟨k.val + 1, hk⟩ j = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj
  rw [embedAdjacentTwoByTwo_conjTranspose, Matrix.mul_assoc]
  exact ⟨by rw [embedAdjacentTwoByTwo_mul_row_self,
      mul_embedAdjacentTwoByTwo_of_col_ne k hk M G k hj.1 hj.2,
      mul_embedAdjacentTwoByTwo_of_col_ne k hk M G ⟨k.val + 1, hk⟩ hj.1 hj.2,
      hM.1, hM.2, mul_zero, mul_zero, add_zero],
    by rw [embedAdjacentTwoByTwo_mul_row_succ,
      mul_embedAdjacentTwoByTwo_of_col_ne k hk M G k hj.1 hj.2,
      mul_embedAdjacentTwoByTwo_of_col_ne k hk M G ⟨k.val + 1, hk⟩ hj.1 hj.2,
      hM.1, hM.2, mul_zero, mul_zero, add_zero]⟩

/-- Embedded adjacent Givens unitary swap acting on plane `{k, ⟨k.val + 1, hk⟩}` of an
$n \times n$ quaternion matrix `T`. -/
noncomputable def algSwapAdjacent {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) (hk : k.val + 1 < n) : Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  embedAdjacentTwoByTwo k hk
    (algSwapGivens
      (Matrix.of ![![T k k, T k ⟨k.val + 1, hk⟩],
        ![T ⟨k.val + 1, hk⟩ k, T ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩]]))

/-- Defining formula for `algSwapAdjacent`. -/
theorem algSwapAdjacent_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) (hk : k.val + 1 < n) :
    algSwapAdjacent T k hk =
      embedAdjacentTwoByTwo k hk
        (algSwapGivens
          (Matrix.of ![![T k k, T k ⟨k.val + 1, hk⟩],
            ![T ⟨k.val + 1, hk⟩ k, T ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩]])) := by rfl

/-- `algSwapAdjacent T k hk` is unitary for every `T : Matrix (Fin n) (Fin n) ℍ[ℝ]`. -/
theorem algSwapAdjacent_mem_unitary {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (k : Fin n) (hk : k.val + 1 < n) :
    algSwapAdjacent T k hk ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  embedAdjacentTwoByTwo_mem_unitary k hk (algSwapGivens_mem_unitary _)

/-- **Consecutive Schur diagonal swap on `Fin n`**: if `IsQuatSchurForm T`, conjugating `T` by
`algSwapAdjacent T k hk` preserves `IsQuatSchurForm`, swaps `T k k` with
`T ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩`, and leaves every other diagonal entry unchanged. -/
theorem conj_algSwapAdjacent_isQuatSchurForm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (k : Fin n) (hk : k.val + 1 < n) :
    let T' := (algSwapAdjacent T k hk)ᴴ * T * algSwapAdjacent T k hk
    IsQuatSchurForm T' ∧
      T' k k = T ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ ∧
      T' ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ = T k k ∧
      ∀ i : Fin n, i ≠ k → i ≠ ⟨k.val + 1, hk⟩ → T' i i = T i i := by
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hmat_eq :
      Matrix.of ![![T k k, T k k₁], ![T k₁ k, T k₁ k₁]] = T.submatrix ![k, k₁] ![k, k₁] :=
    ext_fin_two rfl rfl rfl rfl
  have hf_mono : StrictMono (![k, k₁] : Fin 2 → Fin n) := by
    intro r s hrs; fin_cases r <;> fin_cases s
    · exact absurd hrs (lt_irrefl _)
    · exact Nat.lt_succ_self k.val
    · exact absurd hrs (by decide)
    · exact absurd hrs (lt_irrefl _)
  have hB : IsQuatSchurForm (T.submatrix ![k, k₁] ![k, k₁]) := hT.submatrix_of_strictMono hf_mono
  let G := algSwapGivens (T.submatrix ![k, k₁] ![k, k₁])
  have hQ_eq : algSwapAdjacent T k hk = embedAdjacentTwoByTwo k hk G := by
    rw [algSwapAdjacent_def, hmat_eq]
  have hsub_conj :
      ((embedAdjacentTwoByTwo k hk G)ᴴ * T * embedAdjacentTwoByTwo k hk G).submatrix
          ![k, k₁] ![k, k₁] =
        algSwapMatrix (T.submatrix ![k, k₁] ![k, k₁]) := by
    rw [conj_embedAdjacentTwoByTwo_submatrix, algSwapGivens_conj_eq_algSwapMatrix hB]
  have hB_swap : IsQuatSchurForm (algSwapMatrix (T.submatrix ![k, k₁] ![k, k₁])) :=
    isQuatSchurForm_algSwapMatrix hB
  have hdiag_k :
      ((embedAdjacentTwoByTwo k hk G)ᴴ * T * embedAdjacentTwoByTwo k hk G) k k = T k₁ k₁ := by
    have h00 := congr_fun₂ hsub_conj 0 0
    rwa [algSwapMatrix_zero_zero, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
  have hdiag_k₁ :
      ((embedAdjacentTwoByTwo k hk G)ᴴ * T * embedAdjacentTwoByTwo k hk G) k₁ k₁ = T k k := by
    have h11 := congr_fun₂ hsub_conj 1 1
    rwa [algSwapMatrix_one_one, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h11
  have hdiag_other : ∀ i : Fin n, i ≠ k → i ≠ k₁ →
      ((embedAdjacentTwoByTwo k hk G)ᴴ * T * embedAdjacentTwoByTwo k hk G) i i = T i i := by
    intro i hik hik₁
    have hi : i ∉ ({k, k₁} : Set (Fin n)) := by simp [hik, hik₁]
    exact conj_embedAdjacentTwoByTwo_apply_of_notMem k hk G T hi hi
  dsimp only
  rw [hQ_eq, isQuatSchurForm_iff]
  refine ⟨⟨?_, ?_⟩, hdiag_k, hdiag_k₁, hdiag_other⟩
  · intro i j hji
    by_cases hi : i ∈ ({k, k₁} : Set (Fin n))
    · by_cases hj : j ∈ ({k, k₁} : Set (Fin n))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
        rcases hi with hi_eq | hi_eq <;> rcases hj with hj_eq | hj_eq
        · rw [hi_eq, hj_eq] at hji; exact absurd hji (lt_irrefl _)
        · rw [hi_eq, hj_eq] at hji; exfalso; simp only [Fin.lt_def, k₁, id] at hji; omega
        · rw [hi_eq, hj_eq]
          have h10 := congr_fun₂ hsub_conj 1 0
          rw [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
          exact h10.trans (hB_swap.isUpperTriangular (by decide : (0 : Fin 2) < 1))
        · rw [hi_eq, hj_eq] at hji; exact absurd hji (lt_irrefl _)
      · have hjk_lt : j < k ∧ j < k₁ := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi hj
          rcases hi with hi_eq | hi_eq
          · rw [hi_eq] at hji
            exact ⟨hji, lt_trans hji (Nat.lt_succ_self k.val)⟩
          · rw [hi_eq] at hji
            have hne : j.val ≠ k.val := fun hv ↦ hj.1 (Fin.ext hv)
            exact ⟨by simp only [Fin.lt_def, k₁, id] at hji ⊢; omega, hji⟩
        have hcols := conj_embedAdjacentTwoByTwo_col_zero_of_notMem k hk G T hj
          ⟨hT.isUpperTriangular hjk_lt.1, hT.isUpperTriangular hjk_lt.2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with hi_eq | hi_eq
        · rw [hi_eq]; exact hcols.1
        · rw [hi_eq]; exact hcols.2
    · by_cases hj : j ∈ ({k, k₁} : Set (Fin n))
      · have hki_lt : k < i ∧ k₁ < i := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi hj
          rcases hj with hj_eq | hj_eq
          · rw [hj_eq] at hji
            have hne : i.val ≠ k.val + 1 := fun hv ↦ hi.2 (Fin.ext hv)
            exact ⟨hji, by simp only [Fin.lt_def, k₁, id] at hji ⊢; omega⟩
          · rw [hj_eq] at hji
            exact ⟨lt_trans (Nat.lt_succ_self k.val) hji, hji⟩
        have hrows := conj_embedAdjacentTwoByTwo_row_zero_of_notMem k hk G T hi
          ⟨hT.isUpperTriangular hki_lt.1, hT.isUpperTriangular hki_lt.2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
        rcases hj with hj_eq | hj_eq
        · rw [hj_eq]; exact hrows.1
        · rw [hj_eq]; exact hrows.2
      · rw [conj_embedAdjacentTwoByTwo_apply_of_notMem k hk G T hi hj]
        exact hT.isUpperTriangular hji
  · refine adjacent_cases k hk ?_ ?_ (fun i hi0 hi1 ↦ ?_)
    · rw [hdiag_k]; exact hT.isStandardComplex_diag k₁
    · rw [hdiag_k₁]; exact hT.isStandardComplex_diag k
    · rw [hdiag_other i hi0 hi1]; exact hT.isStandardComplex_diag i

/-- `Equiv.swap` diagonal formula for `conj_algSwapAdjacent_isQuatSchurForm`. -/
theorem conj_algSwapAdjacent_diag_eq_swap {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (k : Fin n) (hk : k.val + 1 < n) (i : Fin n) :
    ((algSwapAdjacent T k hk)ᴴ * T * algSwapAdjacent T k hk) i i =
      T (Equiv.swap k ⟨k.val + 1, hk⟩ i) (Equiv.swap k ⟨k.val + 1, hk⟩ i) := by
  obtain ⟨_, hk_eq, hk₁_eq, hother⟩ := conj_algSwapAdjacent_isQuatSchurForm hT k hk
  by_cases hik : i = k
  · subst hik; rw [hk_eq, Equiv.swap_apply_left]
  · by_cases hik₁ : i = ⟨k.val + 1, hk⟩
    · subst hik₁; rw [hk₁_eq, Equiv.swap_apply_right]
    · rw [hother i hik hik₁, Equiv.swap_apply_of_ne_of_ne hik hik₁]

end Papers.arxiv_2511_02232
