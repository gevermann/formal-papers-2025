module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import PaperLib.Analysis.TotalPositivity.SignConsistency
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_2503_19126.SparseRecovery

/-!
# Degree-10 Bernstein Polynomial Sampling Example (arXiv:2503.19126)

Formalization under standard Lean axioms of the degree-10 Bernstein polynomial sampling (`4 × 11`)
example from Marmary and Grussler (arXiv:2503.19126): exact rational `4 × 4` minors showing
`det(Δ(Vᵀ)_{[0,1,2,3]}) > 0` and `det(Δ(Vᵀ)_{[0,1,2,6]}) < 0` (hence
`¬ (rowForwardDiff Vᵀ).IsSignConsistent 4`), together with exact verification that `pinvColL1Vec`
remains unimodal (`IsUnimodalFin`) and drops strictly below `1` at `1`-indexed `k = 10`
(`0`-indexed `9`).

## Main declarations

- `Papers.arxiv_2503_19126.bernsteinSampleMatrix`,
  `Papers.arxiv_2503_19126.det_rowForwardDiff_bernsteinSampleMatrix_leading`,
  `Papers.arxiv_2503_19126.det_rowForwardDiff_bernsteinSampleMatrix_0125`,
  `Papers.arxiv_2503_19126.det_rowForwardDiff_bernsteinSampleMatrix_0126`,
  `Papers.arxiv_2503_19126.not_isSignConsistent_rowForwardDiff_bernsteinSampleMatrix`,
  `Papers.arxiv_2503_19126.isUnimodalFin_pinvColL1Vec_bernsteinSampleMatrix`,
  `Papers.arxiv_2503_19126.pinvColL1Vec_bernsteinSampleMatrix_thresholds`.

## Source correspondence

- `\label[example]{example:bernstein}` (`sec_main.tex:255–262`): `bernsteinSampleMatrix`,
  `det_rowForwardDiff_bernsteinSampleMatrix_leading`,
  `det_rowForwardDiff_bernsteinSampleMatrix_0125`,
  `det_rowForwardDiff_bernsteinSampleMatrix_0126`,
  `not_isSignConsistent_rowForwardDiff_bernsteinSampleMatrix`,
  `isUnimodalFin_pinvColL1Vec_bernsteinSampleMatrix`,
  `pinvColL1Vec_bernsteinSampleMatrix_thresholds`.

## Formalization Notes

- `sec_main.tex:259` (`\label[example]{example:bernstein}`): for
  the `1`-indexed row selection `{1, 2, 3, 7}` (`0`-indexed `![0, 1, 2, 6]`), the exact minor is
  `-656865623760122133 / 23841857910156250000000 ≈ -2.7551 × 10⁻⁵ < 0` (whereas `1.9686 × 10⁻⁵`
  is the magnitude of the `{1, 2, 3, 6}` minor, which has positive sign `+1.9686 × 10⁻⁵`); the
  qualitative conclusion `Δ(Vᵀ) ∉ SC_4` holds unchanged
  (`not_isSignConsistent_rowForwardDiff_bernsteinSampleMatrix`).
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

private lemma det_ne_zero_of_mul_eq_one {r : ℕ} {M Minv : Matrix (Fin r) (Fin r) ℝ}
    (hmul : M * Minv = 1) : M.det ≠ 0 := by
  have hd := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

private lemma inv_eq_of_mul_eq_one {r : ℕ} {M Minv : Matrix (Fin r) (Fin r) ℝ}
    (hmul : M * Minv = 1) : M⁻¹ = Minv := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_eq_one hmul)
  calc M⁻¹
      = M⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = M⁻¹ * (M * Minv) := by rw [hmul]
    _ = (M⁻¹ * M) * Minv := (Matrix.mul_assoc _ _ _).symm
    _ = Minv := by rw [M.nonsing_inv_mul hunit, Matrix.one_mul]

private lemma pinv_eq_of_mul_eq_one {r : ℕ} {M Minv : Matrix (Fin r) (Fin r) ℝ}
    (hmul : M * Minv = 1) : M.pinv = Minv := by
  have hunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_eq_one hmul))
  rw [Matrix.IsUnit.pinv_eq_inv hunit, inv_eq_of_mul_eq_one hmul]

/-! ### Degree-10 Bernstein Polynomial Sampling (`4 × 11`) -/

section BernsteinExample

/-- The `4 × 11` matrix obtained by sampling the degree-10 Bernstein basis polynomials
`bernsteinPolynomial ℝ 10 j` (`j ∈ Fin 11`) at `t_i = (i + 1) / 10` (`i ∈ Fin 4`). -/
noncomputable def bernsteinSampleMatrix : Matrix (Fin 4) (Fin 11) ℝ :=
  Matrix.of fun i j ↦ (bernsteinPolynomial ℝ 10 j.1).eval (((i.1 : ℝ) + 1) / 10)

/-- Definitional unfolding of `bernsteinSampleMatrix`. -/
theorem bernsteinSampleMatrix_def :
    bernsteinSampleMatrix =
      Matrix.of fun (i : Fin 4) (j : Fin 11) ↦
        (bernsteinPolynomial ℝ 10 j.1).eval (((i.1 : ℝ) + 1) / 10) := by rfl

/-- Entrywise evaluation of `bernsteinSampleMatrix`. -/
@[simp, grind =]
theorem bernsteinSampleMatrix_apply (i : Fin 4) (j : Fin 11) :
    bernsteinSampleMatrix i j =
      (bernsteinPolynomial ℝ 10 j.1).eval (((i.1 : ℝ) + 1) / 10) := by rfl

private noncomputable def bernsteinExplicitMatrix : Matrix (Fin 4) (Fin 11) ℝ :=
  Matrix.of ![
    ![3486784401 / 10000000000, 387420489 / 1000000000, 387420489 / 2000000000,
      14348907 / 250000000, 11160261 / 1000000000, 3720087 / 2500000000,
      137781 / 1000000000, 2187 / 250000000, 729 / 2000000000,
      9 / 1000000000, 1 / 10000000000],
    ![1048576 / 9765625, 524288 / 1953125, 589824 / 1953125,
      393216 / 1953125, 172032 / 1953125, 258048 / 9765625,
      10752 / 1953125, 1536 / 1953125, 144 / 1953125,
      8 / 1953125, 1 / 9765625],
    ![282475249 / 10000000000, 121060821 / 1000000000, 466948881 / 2000000000,
      66706983 / 250000000, 200120949 / 1000000000, 257298363 / 2500000000,
      36756909 / 1000000000, 2250423 / 250000000, 2893401 / 2000000000,
      137781 / 1000000000, 59049 / 10000000000],
    ![59049 / 9765625, 78732 / 1953125, 236196 / 1953125,
      419904 / 1953125, 489888 / 1953125, 1959552 / 9765625,
      217728 / 1953125, 82944 / 1953125, 20736 / 1953125,
      3072 / 1953125, 1024 / 9765625]]

private lemma bernsteinSampleMatrix_eq_explicit :
    bernsteinSampleMatrix = bernsteinExplicitMatrix := by
  ext i j
  rw [bernsteinSampleMatrix_apply]
  change (((Nat.choose 10 j.1 : Polynomial ℝ) * Polynomial.X ^ j.1 *
      (1 - Polynomial.X) ^ (10 - j.1)).eval (((i.1 : ℝ) + 1) / 10)) =
    bernsteinExplicitMatrix i j
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, bernsteinExplicitMatrix,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Nat.choose]

private lemma det_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
      M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
      M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, even_two, Even.neg_one_pow, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

/-- Exact positive value of the leading `4 × 4` minor of `rowForwardDiff bernsteinSampleMatrixᵀ`
(`≈ +9.3076 × 10⁻⁵`). -/
theorem det_rowForwardDiff_bernsteinSampleMatrix_leading :
    ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 3] id).det =
      1386942655915174869 / 14901161193847656250000 ∧
    0 < ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 3] id).det := by
  have hdet : ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 3] id).det =
      1386942655915174869 / 14901161193847656250000 := by
    rw [bernsteinSampleMatrix_eq_explicit, det_fin_four_eq]
    simp only [Matrix.det_fin_three, submatrix_apply, id_eq, rowForwardDiff_apply,
      transpose_apply, bernsteinExplicitMatrix, Matrix.of_apply, Fin.succAbove]
    norm_num
  exact ⟨hdet, hdet ▸ by norm_num⟩

/-- Exact value of the `![0, 1, 2, 5]` (`1`-indexed `{1, 2, 3, 6}`) `4 × 4` minor of
`rowForwardDiff bernsteinSampleMatrixᵀ` (`≈ +1.9686 × 10⁻⁵`). -/
theorem det_rowForwardDiff_bernsteinSampleMatrix_0125 :
    ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 5] id).det =
      4693488923942959581 / 238418579101562500000000 := by
  rw [bernsteinSampleMatrix_eq_explicit, det_fin_four_eq]
  simp only [Matrix.det_fin_three, submatrix_apply, id_eq, rowForwardDiff_apply,
    transpose_apply, bernsteinExplicitMatrix, Matrix.of_apply, Fin.succAbove]
  norm_num

/-- Exact negative value of the `![0, 1, 2, 6]` (`1`-indexed `{1, 2, 3, 7}`) `4 × 4` minor of
`rowForwardDiff bernsteinSampleMatrixᵀ` (`≈ -2.7551 × 10⁻⁵ < 0`). -/
theorem det_rowForwardDiff_bernsteinSampleMatrix_0126 :
    ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 6] id).det =
      -656865623760122133 / 23841857910156250000000 ∧
    ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 6] id).det < 0 := by
  have hdet : ((rowForwardDiff bernsteinSampleMatrixᵀ).submatrix ![0, 1, 2, 6] id).det =
      -656865623760122133 / 23841857910156250000000 := by
    rw [bernsteinSampleMatrix_eq_explicit, det_fin_four_eq]
    simp only [Matrix.det_fin_three, submatrix_apply, id_eq, rowForwardDiff_apply,
      transpose_apply, bernsteinExplicitMatrix, Matrix.of_apply, Fin.succAbove]
    norm_num
  exact ⟨hdet, hdet ▸ by norm_num⟩

/-- `rowForwardDiff bernsteinSampleMatrixᵀ` fails `4`-sign consistency (`Δ(Vᵀ) ∉ SC_4`). -/
theorem not_isSignConsistent_rowForwardDiff_bernsteinSampleMatrix :
    ¬ (rowForwardDiff bernsteinSampleMatrixᵀ).IsSignConsistent 4 := by
  intro hSC
  let I₁ : Fin 4 ↪o Fin (11 - 1) :=
    OrderEmbedding.ofStrictMono ![0, 1, 2, 3] fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
  let I₂ : Fin 4 ↪o Fin (11 - 1) :=
    OrderEmbedding.ofStrictMono ![0, 1, 2, 6] fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
  let J₀ : Fin 4 ↪o Fin 4 := (OrderIso.refl (Fin 4)).toOrderEmbedding
  have hpos := det_rowForwardDiff_bernsteinSampleMatrix_leading.2
  have hneg := det_rowForwardDiff_bernsteinSampleMatrix_0126.2
  rcases hSC.2.2 with hge | hle
  · have := hge I₂ J₀
    rw [rectCompoundMatrix_apply] at this
    exact not_lt_of_ge this hneg
  · have := hle I₁ J₀
    rw [rectCompoundMatrix_apply] at this
    exact not_lt_of_ge this hpos

private noncomputable def bernsteinLeadInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![40000000 / 4782969, -234375 / 8192, 40000000 / 823543, -78125 / 2187],
    ![-94000000 / 14348907, 1203125 / 32768, -58000000 / 823543, 359375 / 6561],
    ![452000000 / 129140163, -296875 / 12288, 148000000 / 2470629, -3109375 / 59049],
    ![-14000000 / 14348907, 984375 / 131072, -18000000 / 823543, 109375 / 4374]]

private lemma bernsteinLead_mul_inv :
    (bernsteinSampleMatrix.submatrix id (Fin.castLE (by decide : 4 ≤ 11))) *
      bernsteinLeadInv = 1 := by
  rw [bernsteinSampleMatrix_eq_explicit]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, submatrix_apply, id_eq,
    bernsteinExplicitMatrix, bernsteinLeadInv, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private noncomputable def bernsteinPinvProfile : Fin 11 → ℝ :=
  ![1, 1, 1, 1,
    13387 / 1296,
    849953 / 54432,
    979217371 / 82301184,
    196364279269 / 36294822144,
    36634804621147 / 24390120480768,
    6561385343809381 / 27658396625190912,
    229412535298400351 / 13939831899096219648]

private lemma pinvColL1Vec_bernsteinSampleMatrix_eq :
    pinvColL1Vec (by decide : 4 ≤ 11) bernsteinSampleMatrix = bernsteinPinvProfile := by
  ext k
  rw [pinvColL1Vec_apply, pinv_eq_of_mul_eq_one bernsteinLead_mul_inv,
    bernsteinSampleMatrix_eq_explicit]
  simp only [vecL1Norm_def, mulVec, dotProduct, Fin.sum_univ_four, bernsteinLeadInv,
    bernsteinExplicitMatrix, bernsteinPinvProfile, Matrix.of_apply]
  fin_cases k <;> norm_num

/-- Despite `¬ (rowForwardDiff bernsteinSampleMatrixᵀ).IsSignConsistent 4`, the profile
`pinvColL1Vec _ bernsteinSampleMatrix` is unimodal (peaking at `1`-indexed `k = 6`, index `5`). -/
theorem isUnimodalFin_pinvColL1Vec_bernsteinSampleMatrix :
    IsUnimodalFin (pinvColL1Vec (by decide : 4 ≤ 11) bernsteinSampleMatrix) := by
  rw [pinvColL1Vec_bernsteinSampleMatrix_eq]
  refine ⟨⟨5, by decide⟩, IsModeOfFin.of_adjacent (fun i hi hlt ↦ ?_) (fun j hj hle ↦ ?_)⟩
  · (fin_cases i <;> simp [bernsteinPinvProfile] at hlt hi ⊢); all_goals norm_num
  · (fin_cases j <;> simp [bernsteinPinvProfile] at hle hj ⊢); all_goals norm_num

/-- Exact threshold crossings for `bernsteinSampleMatrix`: `p` remains strictly above `1` at
`1`-indexed `k = 9` (`0`-indexed `8`) and drops strictly below `1` at `k = 10` and `k = 11`
(`0`-indexed `9` and `10`). -/
theorem pinvColL1Vec_bernsteinSampleMatrix_thresholds :
    let p := pinvColL1Vec (by decide : 4 ≤ 11) bernsteinSampleMatrix
    1 < p ⟨8, by decide⟩ ∧ p ⟨9, by decide⟩ < 1 ∧ p ⟨10, by decide⟩ < 1 := by
  intro p
  change 1 < pinvColL1Vec _ _ _ ∧ pinvColL1Vec _ _ _ < 1 ∧ pinvColL1Vec _ _ _ < 1
  rw [pinvColL1Vec_bernsteinSampleMatrix_eq]
  simp only [bernsteinPinvProfile]
  norm_num

end BernsteinExample

end Papers.arxiv_2503_19126
