module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya Majumdar, Bojko N. Bakalov, Dror
   Baron, Yuan Liu, "Implementing Finite Impulse Response Filters on Quantum Computers",
   arXiv:2501.10166 (v1), https://arxiv.org/abs/2501.10166v1, DOI:
   https://doi.org/10.1109/ICASSP49660.2025.10887919. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2501_10166.SingleFilter
public import Papers.arxiv_2501_10166.BlockDilation

/-!
# Complex-Coefficient and Complex-Signal Quantum FIR Filter Cascading

Formalizes complex-coefficient and complex-signal 2-tap filter cascading from Section II.B.2
(`\label{ssec:quantum-filter}`, `FIR_on_QC.tex:268–371`) of *Implementing Finite Impulse
Response Filters on Quantum Computers* (`arXiv:2501.10166v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_10166.complexTwoTapNorm`, `literalComplexNormSq`,
  `literalComplexNorm_eq_zero_counterexample`: Euclidean norm vs. literal $a^2 + b^2$.
- `Papers.arxiv_2501_10166.cascadeInputStateLiteral_complex_norm_ne_one`: unit-norm failure
  when replacing $|x_{n-k}|^2$ by $x_{n-k}^2$ (`FIR_on_QC.tex:293`).
- `Papers.arxiv_2501_10166.cascadeMatrixU2ComplexNoConj_not_unitary` and
  `cascadeMatrixU2ComplexLiteral_not_unitary`: non-unitarity witnesses for `\eqref{non-u2}`.
- `Papers.arxiv_2501_10166.cascadeMatrixU1Complex`, `cascadeMatrixU2Complex`,
  `cascadeMatrixU2Complex_mem_unitaryGroup`, `cascadeBlockU2Complex_mem_unitaryGroup`,
  `cascadePauliZ_kronecker_U2Complex_eq`: repaired complex cascade matrices and unitarity.
- `Papers.arxiv_2501_10166.cascadeMatrixU1Complex_not_hermitian_of_ne_zero`,
  `cascadeMatrixU1Complex_not_contraction_of_mul_ne_zero`,
  `not_exists_unitary_blockEncoding_cascadeMatrixU1Complex`,
  `not_isUnitaryBlockEncoding_cascadeMatrixU1Complex`,
  `halmosBlockDilation_cascadeMatrixU1Complex_not_unitary`,
  `halmosBlockDilation_rescaled_cascadeMatrixU1Complex_not_unitary`: $\mathcal{U}_1$ and rescaled
  symmetric Halmos obstructions.
- `Papers.arxiv_2501_10166.rescaledU1Complex_posSemidef`,
  `rescaledBlockU1Complex_mem_unitaryGroup`, `rescaledBlockU1Complex_isUnitaryBlockEncoding`:
  contraction bound and unitary asymmetric Halmos block-encoding.
- `Papers.arxiv_2501_10166.cascadeProductComplex_thirdRow`,
  `cascadeInputStateComplex_eq_ancillaLiftVec`, `isNormalizedState_cascadeInputStateComplex_iff`,
  `cascadeOutputStateComplex`, `isNormalizedState_cascadeOutputStateComplex`,
  `cascadeOutputStateComplex_third_entry`, `cascadeMeasurementExpectationComplex`,
  `complexCascade_nonvacuity_witness`: cascaded input/output states, measurement expectation, and
  non-vacuity witness.

## Source correspondence & errata

Corresponds to `FIR_on_QC.tex` (`arXiv:2501.10166v1`, lines
268–371); see `Papers/arxiv_2501_10166/README.md` (`## Formalization Notes`) for lines 271, 293,
and 298–360.
-/

@[expose] public section

namespace Papers.arxiv_2501_10166

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

private lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']; simp [← Complex.ofReal_pow]

private lemma complex_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star]

/-- Genuine Euclidean norm $\sqrt{\|a\|^2 + \|b\|^2}$ of complex two-tap filter coefficients. -/
noncomputable def complexTwoTapNorm (a b : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

/-- Definitional unfolding of `complexTwoTapNorm`. -/
lemma complexTwoTapNorm_def (a b : ℂ) :
    complexTwoTapNorm a b = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := rfl

/-- `complexTwoTapNorm` is always nonnegative. -/
lemma complexTwoTapNorm_nonneg (a b : ℂ) : 0 ≤ complexTwoTapNorm a b := Real.sqrt_nonneg _

/-- Squaring `complexTwoTapNorm a b` recovers $\|a\|^2 + \|b\|^2$. -/
lemma complexTwoTapNorm_sq (a b : ℂ) : complexTwoTapNorm a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [complexTwoTapNorm_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- When $\|a\|^2 + \|b\|^2 \ne 0$, `complexTwoTapNorm a b` is strictly positive. -/
lemma complexTwoTapNorm_pos {a b : ℂ} (hpos : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0) :
    0 < complexTwoTapNorm a b := by
  rw [complexTwoTapNorm_def, Real.sqrt_pos]
  exact lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hpos.symm

/-- Literal complex sum of squares $a^2 + b^2$ in `\eqref{non-u1}` and `\eqref{non-u2}`. -/
def literalComplexNormSq (a b : ℂ) : ℂ := a ^ 2 + b ^ 2

/-- Source erratum witness (`FIR_on_QC.tex:271, 300–325`): $a^2 + b^2 = 0$ at $a = i, b = 1$. -/
theorem literalComplexNorm_eq_zero_counterexample :
    literalComplexNormSq Complex.I 1 = 0 := by
  simp [literalComplexNormSq, Complex.I_sq]

/-- Non-degeneracy companion: at $a = i, b = 1$, both taps are nonzero with norm $\sqrt{2}$. -/
theorem literalComplexNorm_eq_zero_nonzero_taps :
    literalComplexNormSq Complex.I 1 = 0 ∧
      Complex.I ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ complexTwoTapNorm Complex.I 1 = Real.sqrt 2 := by
  refine ⟨literalComplexNorm_eq_zero_counterexample, Complex.I_ne_zero, one_ne_zero, ?_⟩
  rw [complexTwoTapNorm_def]; norm_num

/-- Source erratum witness (`FIR_on_QC.tex:293`): using
$\sqrt{1 - (x_{n-2}^2 + x_{n-1}^2 + x_n^2)}$ breaks unit-norm state normalization on
$x_{n-2} = x_{n-1} = x_n = i$: $1 - 3i^2 = 4 > 0$, yet the state vector has norm $\sqrt{7} \ne 1$.
-/
theorem cascadeInputStateLiteral_complex_norm_ne_one :
    let η : ℂ :=
      ((Real.sqrt (1 - (Complex.I ^ 2 + Complex.I ^ 2 + Complex.I ^ 2).re) : ℝ) : ℂ)
    let ψ : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![Complex.I, Complex.I, Complex.I, η]
    1 - (Complex.I ^ 2 + Complex.I ^ 2 + Complex.I ^ 2) = 4 ∧
      ‖ψ‖ = Real.sqrt 7 ∧ ¬ QuantumInformation.IsNormalizedState ψ := by
  intro η ψ
  have hrad : 1 - (Complex.I ^ 2 + Complex.I ^ 2 + Complex.I ^ 2) = 4 := by
    rw [Complex.I_sq]; norm_num
  have hη_norm : ‖η‖ ^ 2 = 4 := by
    have hre : (Complex.I ^ 2 + Complex.I ^ 2 + Complex.I ^ 2).re = -3 := by
      rw [Complex.I_sq]; norm_num
    simp only [η, hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
  have hnorm : ‖ψ‖ = Real.sqrt 7 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    change √(‖Complex.I‖ ^ 2 + ‖Complex.I‖ ^ 2 + ‖Complex.I‖ ^ 2 + ‖η‖ ^ 2) = Real.sqrt 7
    rw [Complex.norm_I, hη_norm]; norm_num
  refine ⟨hrad, hnorm, ?_⟩
  rw [QuantumInformation.isNormalizedState_iff, hnorm]
  intro hsqrt
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]

/-- Even under the Section II.A energy bound $\sum_{j=0}^2 \|x_{n-j}\|^2 \le 1$ (with
$x_{n-j} = i / \sqrt{3}$), any root $s$ of $1 - (x_{n-2}^2 + x_{n-1}^2 + x_n^2) = 2$ gives
Euclidean norm $\sqrt{3} \ne 1$. -/
theorem cascadeInputStateLiteral_scaled_norm_ne_one {s : ℂ}
    (hs : let z : ℂ := Complex.I / ((Real.sqrt 3 : ℝ) : ℂ)
      s ^ 2 = 1 - (z ^ 2 + z ^ 2 + z ^ 2)) :
    let z : ℂ := Complex.I / ((Real.sqrt 3 : ℝ) : ℂ)
    3 * ‖z‖ ^ 2 = 1 ∧ ‖WithLp.toLp 2 ![z, z, z, s]‖ = Real.sqrt 3 ∧
      ¬ QuantumInformation.IsNormalizedState (WithLp.toLp 2 ![z, z, z, s]) := by
  intro z
  have hz_norm : ‖z‖ ^ 2 = 1 / 3 := by
    simp [z, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hz_sq : z ^ 2 = -(1 / 3 : ℂ) := by
    have hden : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp only [z]; rw [div_pow, Complex.I_sq, hden]; ring
  have hs_norm : ‖s‖ ^ 2 = 2 := by
    have hs_sq : s ^ 2 = 2 := by dsimp only at hs; rw [hs, hz_sq]; norm_num
    simpa [norm_pow] using congrArg (‖·‖) hs_sq
  have hnorm : ‖(WithLp.toLp 2 ![z, z, z, s] : EuclideanSpace ℂ (Fin 4))‖ = Real.sqrt 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    change √(‖z‖ ^ 2 + ‖z‖ ^ 2 + ‖z‖ ^ 2 + ‖s‖ ^ 2) = Real.sqrt 3
    rw [hz_norm, hs_norm]; norm_num
  refine ⟨by linarith, hnorm, ?_⟩
  rw [QuantumInformation.isNormalizedState_iff, hnorm]
  intro hsqrt
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Complex second-stage matrix using `complexTwoTapNorm` without conjugating row 1. -/
noncomputable def cascadeMatrixU2ComplexNoConj (a₂ b₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := a₂ / ((complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)
  let β : ℂ := b₂ / ((complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => -α | 1, 2 => β | 2, 1 => β | 2, 2 => α | 3, 3 => 1 | _, _ => 0

/-- Source erratum witness (`FIR_on_QC.tex:318–326`): without conjugating row 1 of
$\mathcal{U}_2$, `cascadeMatrixU2ComplexNoConj Complex.I 1` fails unitarity. -/
theorem cascadeMatrixU2ComplexNoConj_not_unitary :
    cascadeMatrixU2ComplexNoConj Complex.I 1 ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro hU
  have hMM := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) 1) 2
  have hn : complexTwoTapNorm Complex.I 1 = Real.sqrt 2 := by
    rw [complexTwoTapNorm_def]; norm_num
  have h12 : (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 2 = 0 := Matrix.one_apply_ne (by decide)
  rw [Matrix.mul_apply, Fin.sum_univ_four, h12] at hMM
  simp only [Matrix.star_apply, cascadeMatrixU2ComplexNoConj, Matrix.of_apply, hn, zero_mul,
    add_zero, zero_add, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal,
    Complex.conj_I] at hMM
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [neg_mul, div_mul_div_comm, div_mul_div_comm, hden] at hMM
  exact Complex.I_ne_zero (by linear_combination -hMM)

/-- Literal `\eqref{non-u2}` matrix (`FIR_on_QC.tex:318–326`) dividing by any complex square root
$s$ satisfying $s^2 = a_2^2 + b_2^2$. -/
noncomputable def cascadeMatrixU2ComplexLiteral (a₂ b₂ s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := a₂ / s
  let β : ℂ := b₂ / s
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => -α | 1, 2 => β | 2, 1 => β | 2, 2 => α | 3, 3 => 1 | _, _ => 0

/-- Source erratum witness (`FIR_on_QC.tex:318–326`): for $a_2 = i, b_2 = 2$ and any $s$ with
$s^2 = a_2^2 + b_2^2 = 3$, the literal `\eqref{non-u2}` fails unitarity (`(M * Mᴴ) 2 2 = 5/3`). -/
theorem cascadeMatrixU2ComplexLiteral_not_unitary {s : ℂ}
    (hs : s ^ 2 = Complex.I ^ 2 + (2 : ℂ) ^ 2) :
    cascadeMatrixU2ComplexLiteral Complex.I 2 s ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro hU
  have hMM := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) 2) 2
  have hs_sq_norm : ‖s‖ ^ 2 = 3 := by
    have h3 : s ^ 2 = 3 := by rw [hs, Complex.I_sq]; norm_num
    simpa [norm_pow] using congrArg (‖·‖) h3
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq] at hMM
  simp only [Matrix.star_apply, cascadeMatrixU2ComplexLiteral, Matrix.of_apply, zero_mul,
    zero_add, add_zero] at hMM
  rw [complex_mul_star ((2 : ℂ) / s), complex_mul_star (Complex.I / s),
    ← Complex.ofReal_add] at hMM
  have hre : ‖(2 : ℂ) / s‖ ^ 2 + ‖Complex.I / s‖ ^ 2 = 1 := Complex.ofReal_inj.mp hMM
  rw [norm_div, norm_div, Complex.norm_I, div_pow, div_pow, hs_sq_norm] at hre
  norm_num at hre

/-- Repaired complex first-stage matrix $\mathcal{U}_1 \in M_4(\mathbb{C})$ using
`complexTwoTapNorm a₁ b₁`. -/
noncomputable def cascadeMatrixU1Complex (a₁ b₁ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := a₁ / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ)
  let β : ℂ := b₁ / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α | 0, 2 => β | 1, 0 => β | 1, 1 => α | 2, 1 => β | 2, 2 => α
    | 3, 3 => 1 | _, _ => 0

/-- Definitional expansion of `cascadeMatrixU1Complex`. -/
lemma cascadeMatrixU1Complex_def (a₁ b₁ : ℂ) :
    cascadeMatrixU1Complex a₁ b₁ =
      let n : ℂ := ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ)
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a₁ / n | 0, 2 => b₁ / n | 1, 0 => b₁ / n | 1, 1 => a₁ / n
        | 2, 1 => b₁ / n | 2, 2 => a₁ / n | 3, 3 => 1 | _, _ => 0 := rfl

/-- Repaired complex second-stage matrix $\mathcal{U}_2 \in M_4(\mathbb{C})$ using
`complexTwoTapNorm a₂ b₂` and complex-conjugated row 1 `[0, -star α₂, star β₂, 0]`. -/
noncomputable def cascadeMatrixU2Complex (a₂ b₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := a₂ / ((complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)
  let β : ℂ := b₂ / ((complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => -star α | 1, 2 => star β | 2, 1 => β | 2, 2 => α
    | 3, 3 => 1 | _, _ => 0

/-- Definitional expansion of `cascadeMatrixU2Complex`. -/
lemma cascadeMatrixU2Complex_def (a₂ b₂ : ℂ) :
    cascadeMatrixU2Complex a₂ b₂ =
      let n : ℂ := ((complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 1, 1 => -star (a₂ / n) | 1, 2 => star (b₂ / n)
        | 2, 1 => b₂ / n | 2, 2 => a₂ / n | 3, 3 => 1 | _, _ => 0 := rfl

private lemma complex_unit_norm_sum {a b : ℂ} (hpos : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0) :
    let α : ℂ := a / ((complexTwoTapNorm a b : ℝ) : ℂ)
    let β : ℂ := b / ((complexTwoTapNorm a b : ℝ) : ℂ)
    α * star α + β * star β = 1 := by
  intro α β
  rw [complex_mul_star α, complex_mul_star β, ← Complex.ofReal_add]
  have hr : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    simp only [α, β, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (complexTwoTapNorm_nonneg a b), div_pow, ← add_div,
      complexTwoTapNorm_sq]
    exact div_self hpos
  rw [hr, Complex.ofReal_one]

/-- Unitarity of the repaired complex second-stage matrix $\mathcal{U}_2 \in U(4)$ whenever
$\|a_2\|^2 + \|b_2\|^2 \ne 0$. -/
theorem cascadeMatrixU2Complex_mem_unitaryGroup {a₂ b₂ : ℂ} (hpos : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0) :
    cascadeMatrixU2Complex a₂ b₂ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hsum := complex_unit_norm_sum hpos
  dsimp only at hsum
  simp only [div_eq_mul_inv, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal] at hsum
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [cascadeMatrixU2Complex_def, Fin.sum_univ_four]
  · linear_combination hsum
  · ring
  · ring
  · linear_combination hsum

/-- Extended block-diagonal second-stage unitary
$U_2 = \mathrm{diag}(\mathcal{U}_2, -\mathcal{U}_2) \in M_{4 \oplus 4}(\mathbb{C})$. -/
noncomputable def cascadeBlockU2Complex (a₂ b₂ : ℂ) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks (cascadeMatrixU2Complex a₂ b₂) 0 0 (-(cascadeMatrixU2Complex a₂ b₂))

/-- Definitional block representation of `cascadeBlockU2Complex`. -/
lemma cascadeBlockU2Complex_def (a₂ b₂ : ℂ) :
    cascadeBlockU2Complex a₂ b₂ =
      Matrix.fromBlocks (cascadeMatrixU2Complex a₂ b₂) 0 0 (-(cascadeMatrixU2Complex a₂ b₂)) :=
  rfl

/-- Unitarity of $U_2 = \mathrm{diag}(\mathcal{U}_2, -\mathcal{U}_2) \in U(4 \oplus 4)$ whenever
$\|a_2\|^2 + \|b_2\|^2 \ne 0$. -/
theorem cascadeBlockU2Complex_mem_unitaryGroup {a₂ b₂ : ℂ} (hpos : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0) :
    cascadeBlockU2Complex a₂ b₂ ∈ Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  have hU2 : cascadeMatrixU2Complex a₂ b₂ * (cascadeMatrixU2Complex a₂ b₂)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (cascadeMatrixU2Complex_mem_unitaryGroup hpos)
  rw [cascadeBlockU2Complex_def, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp [hU2]

/-- Kronecker product equivalence (`\eqref{eqn:u-2}`): $Z \otimes \mathcal{U}_2$ agrees with
`cascadeBlockU2Complex a₂ b₂` under `Fin 2 × Fin 4 ≃ Fin 4 ⊕ Fin 4`. -/
theorem cascadePauliZ_kronecker_U2Complex_eq (a₂ b₂ : ℂ) (i j : Fin 2) (r s : Fin 4) :
    Matrix.kronecker (QuantumInformation.pauliZMat.map Complex.ofRealHom)
        (cascadeMatrixU2Complex a₂ b₂) (i, r) (j, s) =
      cascadeBlockU2Complex a₂ b₂
        ((finSumFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv (i, r)))
        ((finSumFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv (j, s))) := by
  have hL : ∀ k : Fin 4,
      (finSumFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv ((0 : Fin 2), k)) =
        Sum.inl k := fun k ↦ by
    rw [(finSumFinEquiv (m := 4) (n := 4)).symm_apply_eq, finSumFinEquiv_apply_left]
    ext; simp [finProdFinEquiv]
  have hR : ∀ k : Fin 4,
      (finSumFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv ((1 : Fin 2), k)) =
        Sum.inr k := fun k ↦ by
    rw [(finSumFinEquiv (m := 4) (n := 4)).symm_apply_eq, finSumFinEquiv_apply_right]
    ext; simp [finProdFinEquiv]
  rw [cascadeBlockU2Complex_def]
  fin_cases i <;> fin_cases j
  · simp [Matrix.kronecker, QuantumInformation.pauliZMat_apply_zero_zero, hL r, hL s]
  · simp [Matrix.kronecker, QuantumInformation.pauliZMat_apply_zero_one, hL r, hR s]
  · simp [Matrix.kronecker, QuantumInformation.pauliZMat_apply_one_zero, hR r, hL s]
  · simp [Matrix.kronecker, QuantumInformation.pauliZMat_apply_one_one, hR r, hR s]

/-- Whenever $b_1 \ne 0$, `cascadeMatrixU1Complex a₁ b₁` is not Hermitian. -/
theorem cascadeMatrixU1Complex_not_hermitian_of_ne_zero {a₁ b₁ : ℂ} (hb : b₁ ≠ 0) :
    ¬ (cascadeMatrixU1Complex a₁ b₁).IsHermitian := by
  intro hHerm
  have h01 := congrFun (congrFun hHerm.eq 0) 1
  simp only [Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def, Matrix.of_apply] at h01
  have hzero : b₁ / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ) = 0 := star_eq_zero.mp h01
  have hpos : complexTwoTapNorm a₁ b₁ ≠ 0 := (complexTwoTapNorm_pos (by
    have hb2 : 0 < ‖b₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
    linarith [sq_nonneg ‖a₁‖])).ne'
  exact hb ((div_eq_zero_iff.mp hzero).resolve_right (Complex.ofReal_ne_zero.mpr hpos))

/-- Whenever $a_1 \ne 0$ and $b_1 \ne 0$, $I_4 - \mathcal{U}_1 \mathcal{U}_1^\dagger$ is not
positive semidefinite (test vector $v = [a_1, b_1, 0, 0]^T$ gives quadratic form
$-2 \|a_1\|^2 \|b_1\|^2 / (\|a_1\|^2 + \|b_1\|^2) < 0$). -/
theorem cascadeMatrixU1Complex_not_contraction_of_mul_ne_zero {a₁ b₁ : ℂ}
    (ha : a₁ ≠ 0) (hb : b₁ ≠ 0) :
    ¬ (1 - cascadeMatrixU1Complex a₁ b₁ * (cascadeMatrixU1Complex a₁ b₁)ᴴ).PosSemidef := by
  intro hpsd
  let U := cascadeMatrixU1Complex a₁ b₁
  let v : Fin 4 → ℂ := ![a₁, b₁, 0, 0]
  have hre : 0 ≤ (star v ⬝ᵥ ((1 - U * Uᴴ) *ᵥ v)).re :=
    Matrix.PosSemidef.re_dotProduct_nonneg hpsd v
  have hid : (star v ⬝ᵥ ((1 - U * Uᴴ) *ᵥ v)).re =
      (∑ j : Fin 4, ‖v j‖ ^ 2) - ∑ i : Fin 4, ‖((Uᴴ).mulVec v) i‖ ^ 2 := by
    have hdot : star v ⬝ᵥ ((1 - U * Uᴴ) *ᵥ v) =
        star v ⬝ᵥ v - star ((Uᴴ).mulVec v) ⬝ᵥ ((Uᴴ).mulVec v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hnorm : ∀ w : Fin 4 → ℂ, (star w ⬝ᵥ w).re = ∑ i : Fin 4, ‖w i‖ ^ 2 := fun w ↦ by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, complex_star_mul, Complex.ofReal_re]
    rw [hdot, Complex.sub_re, hnorm v, hnorm ((Uᴴ).mulVec v)]
  have hden_pos : 0 < ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := by positivity
  have hn_pos : 0 < complexTwoTapNorm a₁ b₁ := complexTwoTapNorm_pos hden_pos.ne'
  have h0 : ‖((Uᴴ).mulVec v) 0‖ ^ 2 = ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := by
    have hw0 : ((Uᴴ).mulVec v) 0 =
        ((‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 : ℝ) : ℂ) / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ) := by
      simp [U, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        cascadeMatrixU1Complex_def, Fin.sum_univ_four, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← add_div]
    rw [hw0, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hden_pos.le,
      Real.norm_of_nonneg hn_pos.le, div_pow, complexTwoTapNorm_sq, sq,
      mul_div_cancel_right₀ _ hden_pos.ne']
  have h1 : ‖((Uᴴ).mulVec v) 1‖ ^ 2 = ‖a₁‖ ^ 2 * ‖b₁‖ ^ 2 / (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) := by
    have hw1 : ((Uᴴ).mulVec v) 1 =
        (star a₁ * b₁) / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ) := by
      simp [U, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        cascadeMatrixU1Complex_def, Fin.sum_univ_four, Complex.conj_ofReal]; ring
    rw [hw1, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
      div_pow, mul_pow, complexTwoTapNorm_sq]
  have h2 : ‖((Uᴴ).mulVec v) 2‖ ^ 2 = ‖a₁‖ ^ 2 * ‖b₁‖ ^ 2 / (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) := by
    have hw2 : ((Uᴴ).mulVec v) 2 =
        (star b₁ * a₁) / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ) := by
      simp [U, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        cascadeMatrixU1Complex_def, Fin.sum_univ_four, Complex.conj_ofReal]; ring
    rw [hw2, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
      div_pow, mul_pow, complexTwoTapNorm_sq, mul_comm]
  have h3 : ‖((Uᴴ).mulVec v) 3‖ ^ 2 = 0 := by
    simp [U, v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      cascadeMatrixU1Complex_def, Fin.sum_univ_four]
  have hv_sum : ∑ j : Fin 4, ‖v j‖ ^ 2 = ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := by
    rw [Fin.sum_univ_four]; simp [v]
  have hw_sum : ∑ i : Fin 4, ‖((Uᴴ).mulVec v) i‖ ^ 2 =
      (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) + 2 * ‖a₁‖ ^ 2 * ‖b₁‖ ^ 2 / (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
  have ha2 : 0 < ‖a₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hb2 : 0 < ‖b₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have hpos_term : 0 < 2 * ‖a₁‖ ^ 2 * ‖b₁‖ ^ 2 / (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) := by positivity
  linarith

/-- No unitary $2 \times 2$ block matrix over `Fin 4 ⊕ Fin 4` can have unscaled
`cascadeMatrixU1Complex a₁ b₁` as its top-left block whenever $a_1 \ne 0$ and $b_1 \ne 0$. -/
theorem not_exists_unitary_blockEncoding_cascadeMatrixU1Complex {a₁ b₁ : ℂ}
    (ha : a₁ ≠ 0) (hb : b₁ ≠ 0) :
    ¬ ∃ B₁₂ B₂₁ B₂₂ : Matrix (Fin 4) (Fin 4) ℂ,
      Matrix.fromBlocks (cascadeMatrixU1Complex a₁ b₁) B₁₂ B₂₁ B₂₂ ∈
        Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  rintro ⟨B₁₂, B₂₁, B₂₂, hU⟩
  exact cascadeMatrixU1Complex_not_contraction_of_mul_ne_zero ha hb
    (contraction_of_fromBlocks_mem_unitaryGroup hU).1

/-- No unitary matrix over any finite ancilla register $\iota$ can form a $(1, a_0)$-unitary
block encoding of unscaled `cascadeMatrixU1Complex a₁ b₁` whenever $a_1 \ne 0$ and $b_1 \ne 0$. -/
theorem not_isUnitaryBlockEncoding_cascadeMatrixU1Complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anc0 : ι) {a₁ b₁ : ℂ} (ha : a₁ ≠ 0) (hb : b₁ ≠ 0)
    (U : Matrix (ι × Fin 4) (ι × Fin 4) ℂ) :
    ¬ QuantumInformation.IsUnitaryBlockEncoding U anc0 (cascadeMatrixU1Complex a₁ b₁) 1 :=
  not_isUnitaryBlockEncoding_of_not_contraction anc0
    (cascadeMatrixU1Complex_not_contraction_of_mul_ne_zero ha hb) U

/-- In particular, `halmosBlockDilation (cascadeMatrixU1Complex a₁ b₁)` is not unitary whenever
$a_1 \ne 0$ and $b_1 \ne 0$. -/
theorem halmosBlockDilation_cascadeMatrixU1Complex_not_unitary {a₁ b₁ : ℂ}
    (ha : a₁ ≠ 0) (hb : b₁ ≠ 0) :
    halmosBlockDilation (cascadeMatrixU1Complex a₁ b₁) ∉
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  intro hU; rw [halmosBlockDilation_def] at hU
  exact not_exists_unitary_blockEncoding_cascadeMatrixU1Complex ha hb ⟨_, _, _, hU⟩

private lemma cascadeMatrixU1Complex_mul_conjTranspose_eq (a₁ b₁ : ℂ) :
    cascadeMatrixU1Complex a₁ b₁ * (cascadeMatrixU1Complex a₁ b₁)ᴴ =
      (cascadeMatrixU1Complex a₁ b₁)ᴴ * cascadeMatrixU1Complex a₁ b₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def,
      Fin.sum_univ_four] <;> ring

private lemma rescaledU1Complex_normal (a₁ b₁ : ℂ) (γ : ℝ) :
    let A : Matrix (Fin 4) (Fin 4) ℂ := ((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁
    A * Aᴴ = Aᴴ * A := by
  intro A
  simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul]
  rw [cascadeMatrixU1Complex_mul_conjTranspose_eq]

private lemma complex_alpha_beta_norm_sq_eq_one {a b : ℂ} (hp : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0) :
    ‖a / ((complexTwoTapNorm a b : ℝ) : ℂ)‖ ^ 2 +
      ‖b / ((complexTwoTapNorm a b : ℝ) : ℂ)‖ ^ 2 = 1 := by
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (complexTwoTapNorm_nonneg a b),
    div_pow, ← add_div, complexTwoTapNorm_sq, div_self hp]

private lemma cascadeMatrixU1Complex_mulVec_bound {a₁ b₁ : ℂ} (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0)
    (v : Fin 4 → ℂ) :
    ∑ i : Fin 4, ‖((cascadeMatrixU1Complex a₁ b₁).mulVec v) i‖ ^ 2 ≤
      2 * ∑ j : Fin 4, ‖v j‖ ^ 2 := by
  let S : Fin 4 → Finset (Fin 4) := ![{0, 2}, {0, 1}, {1, 2}, {3}]
  simpa using mulVec_norm_sq_le_of_row_l2_col_sparsity (cascadeMatrixU1Complex a₁ b₁) S 2
    (fun i j hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [S, cascadeMatrixU1Complex_def])
    (fun i ↦ by
      have hαβ := (complex_alpha_beta_norm_sq_eq_one hp₁).le
      fin_cases i
      · simpa [S, cascadeMatrixU1Complex_def, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
          using hαβ
      · simpa [S, cascadeMatrixU1Complex_def, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
          add_comm] using hαβ
      · simpa [S, cascadeMatrixU1Complex_def, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
          add_comm] using hαβ
      · simp [S, cascadeMatrixU1Complex_def])
    (fun j ↦ by fin_cases j <;> decide) v

private lemma cascadeMatrixU1Complex_conj_mulVec_bound {a₁ b₁ : ℂ}
    (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0) (v : Fin 4 → ℂ) :
    ∑ i : Fin 4, ‖(((cascadeMatrixU1Complex a₁ b₁)ᴴ).mulVec v) i‖ ^ 2 ≤
      2 * ∑ j : Fin 4, ‖v j‖ ^ 2 := by
  let S : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {0, 2}, {3}]
  simpa using mulVec_norm_sq_le_of_row_l2_col_sparsity ((cascadeMatrixU1Complex a₁ b₁)ᴴ) S 2
    (fun i j hj ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [S, Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def])
    (fun i ↦ by
      have hαβ := (complex_alpha_beta_norm_sq_eq_one hp₁).le
      fin_cases i
      · simpa [S, Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def,
          Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] using hαβ
      · simpa [S, Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def,
          Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using hαβ
      · simpa [S, Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def,
          Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), add_comm] using hαβ
      · simp [S, Matrix.conjTranspose_apply, cascadeMatrixU1Complex_def])
    (fun j ↦ by fin_cases j <;> decide) v

/-- Contraction bound for $\gamma^{-1} \mathcal{U}_1$: for complex $a_1, b_1 \in \mathbb{C}$ with
$\|a_1\|^2 + \|b_1\|^2 \ne 0$ and $\gamma \ge \sqrt{2}$, both
$I_4 - (\gamma^{-1}\mathcal{U}_1)(\gamma^{-1}\mathcal{U}_1)^\dagger$ and
$I_4 - (\gamma^{-1}\mathcal{U}_1)^\dagger(\gamma^{-1}\mathcal{U}_1)$ are positive semidefinite. -/
theorem rescaledU1Complex_posSemidef (a₁ b₁ : ℂ) {γ : ℝ} (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0)
    (hγ : Real.sqrt 2 ≤ γ) :
    let A : Matrix (Fin 4) (Fin 4) ℂ := ((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁
    (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  have hγ_sq : 2 ≤ γ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hγ
    simpa [Real.sq_sqrt zero_le_two] using hsq
  exact rescaled_contraction_of_mulVec_bounds (by norm_num) hγ_pos hγ_sq
    (cascadeMatrixU1Complex_mulVec_bound hp₁) (cascadeMatrixU1Complex_conj_mulVec_bound hp₁)

/-- Symmetric Halmos formula obstruction after rescaling (`FIR_on_QC.tex:308–316`): whenever
$b_1 \ne 0$ and $\gamma \ge \sqrt{2}$, `halmosBlockDilation (γ⁻¹ • cascadeMatrixU1Complex a₁ b₁)`
is still not unitary: unitarity forces $(I_4 - A A^\dagger)(A - A^\dagger) = 0$, contradicting
nonvanishing of either its `(0, 0)` entry (when $\alpha \ne \overline{\alpha}$) or its `(0, 1)`
entry (when $\alpha = \overline{\alpha}$). -/
theorem halmosBlockDilation_rescaled_cascadeMatrixU1Complex_not_unitary {a₁ b₁ : ℂ} {γ : ℝ}
    (hb : b₁ ≠ 0) (hγ : Real.sqrt 2 ≤ γ) :
    halmosBlockDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁) ∉
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  intro hU
  have hb_sq : 0 < ‖b₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0 := by positivity
  have hn_pos : 0 < complexTwoTapNorm a₁ b₁ := complexTwoTapNorm_pos hp₁
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  have hγ_sq : 2 ≤ γ ^ 2 := by
    simpa [Real.sq_sqrt zero_le_two] using sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hγ
  set A : Matrix (Fin 4) (Fin 4) ℂ := ((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁
  set R : Matrix (Fin 4) (Fin 4) ℂ := CFC.sqrt (1 - A * Aᴴ)
  have hContr : (1 - A * Aᴴ).PosSemidef := (rescaledU1Complex_posSemidef a₁ b₁ hp₁ hγ).1
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hR_sq : R * R = 1 - A * Aᴴ := CFC.sqrt_mul_sqrt_self (1 - A * Aᴴ) hContr.nonneg
  have hcomm_inner : (1 - A * Aᴴ) * A = A * (1 - A * Aᴴ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      ← rescaledU1Complex_normal a₁ b₁ γ, ← Matrix.mul_assoc]
  have hcomm : R * A = A * R := by
    have hr : cfc Real.sqrt (1 - A * Aᴴ) = R := by
      rw [show R = CFC.sqrt (1 - A * Aᴴ) from rfl,
        CFC.sqrt_eq_real_sqrt _ hContr.nonneg, cfcₙ_eq_cfc]
    simpa [hr] using
      hContr.isHermitian.cfc_mul_eq_mul_cfc hContr.isHermitian hcomm_inner Real.sqrt
  have hUU := Matrix.mem_unitaryGroup_iff.mp hU
  rw [halmosBlockDilation_def, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    hR_herm.eq, Matrix.conjTranspose_neg, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    at hUU
  have h12 : A * R + R * (-Aᴴ) = 0 := by
    ext i j
    simpa [Matrix.fromBlocks_apply₁₂] using congrFun (congrFun hUU (Sum.inl i)) (Sum.inr j)
  have hRsub : R * (A - Aᴴ) = 0 := by
    rw [Matrix.mul_sub, hcomm, sub_eq_add_neg, ← Matrix.mul_neg]
    exact h12
  have hkill : (1 - A * Aᴴ) * (A - Aᴴ) = 0 := by
    rw [← hR_sq, Matrix.mul_assoc, hRsub, Matrix.mul_zero]
  let α : ℂ := a₁ / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ)
  let β : ℂ := b₁ / ((complexTwoTapNorm a₁ b₁ : ℝ) : ℂ)
  have hαβ_norm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := complex_alpha_beta_norm_sq_eq_one hp₁
  have hαβ_star : α * star α + β * star β = 1 := complex_unit_norm_sum hp₁
  have hβ_pos : 0 < ‖β‖ := by
    dsimp [β]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
    exact div_pos (norm_pos_iff.mpr hb) hn_pos
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_pos.ne'
  have h00_11 : ((γ : ℂ)⁻¹ * α * (star α * (γ : ℂ)⁻¹) +
      (γ : ℂ)⁻¹ * β * (star β * (γ : ℂ)⁻¹)) = ((γ ^ 2 : ℝ) : ℂ)⁻¹ := by
    calc ((γ : ℂ)⁻¹ * α * (star α * (γ : ℂ)⁻¹) +
          (γ : ℂ)⁻¹ * β * (star β * (γ : ℂ)⁻¹))
      _ = (γ : ℂ)⁻¹ ^ 2 * (α * star α + β * star β) := by ring
      _ = ((γ ^ 2 : ℝ) : ℂ)⁻¹ := by rw [hαβ_star, mul_one, inv_pow]; push_cast; rfl
  by_cases hα : α = star α
  · have h01 := congrFun (congrFun hkill 0) 1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, Matrix.zero_apply, A, cascadeMatrixU1Complex_def, Matrix.of_apply,
      Fin.sum_univ_four, star_mul, Complex.star_def, Complex.conj_ofReal] at h01
    norm_num at h01
    have h01' : (1 - ((γ : ℂ)⁻¹ * α * (star α * (γ : ℂ)⁻¹) +
        (γ : ℂ)⁻¹ * β * (star β * (γ : ℂ)⁻¹))) * -(star β * (γ : ℂ)⁻¹) +
        -((γ : ℂ)⁻¹ * α * (star β * (γ : ℂ)⁻¹)) * ((γ : ℂ)⁻¹ * α - star α * (γ : ℂ)⁻¹) +
        -((γ : ℂ)⁻¹ * β * (star α * (γ : ℂ)⁻¹)) * ((γ : ℂ)⁻¹ * β) = 0 := by
      rw [← h01]
      dsimp [α, β]
      simp only [map_div₀, Complex.conj_ofReal]
      ring
    rw [h00_11, ← hα] at h01'
    set u : ℂ := -(star β / (γ : ℂ)) * (1 - 1 / ((γ ^ 2 : ℝ) : ℂ))
    set v : ℂ := -(α * β ^ 2 / ((γ ^ 3 : ℝ) : ℂ))
    have huv : u + v = 0 := by
      rw [← h01']
      dsimp [u, v]
      push_cast
      field_simp [hγC]
      ring
    have hnorm_eq : ‖u‖ = ‖v‖ := by
      rw [eq_neg_of_add_eq_zero_left huv, norm_neg]
    have hfactor : 0 < 1 - 1 / γ ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hu_norm : ‖u‖ = (‖β‖ / γ) * (1 - 1 / γ ^ 2) := by
      dsimp [u]
      rw [norm_mul, norm_neg, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hγ_pos.le]
      have hc : (1 - 1 / ((γ ^ 2 : ℝ) : ℂ)) = ((1 - 1 / γ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hfactor.le]
    have hαβ_le : ‖α‖ * ‖β‖ ≤ 1 / 2 := by
      nlinarith [sq_nonneg (‖α‖ - ‖β‖), hαβ_norm]
    have hv_norm : ‖v‖ = (‖β‖ / γ) * (‖α‖ * ‖β‖ / γ ^ 2) := by
      dsimp [v]
      rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hγ_pos.le 3)]
      ring
    have hv_lt : ‖v‖ < ‖u‖ := by
      rw [hv_norm, hu_norm]
      refine mul_lt_mul_of_pos_left ?_ (div_pos hβ_pos hγ_pos)
      have h1 : ‖α‖ * ‖β‖ / γ ^ 2 ≤ (1 / 2) / 2 := by
        calc ‖α‖ * ‖β‖ / γ ^ 2 ≤ (1 / 2) / γ ^ 2 :=
              div_le_div_of_nonneg_right hαβ_le (by positivity)
          _ ≤ (1 / 2) / 2 := div_le_div_of_nonneg_left (by norm_num) zero_lt_two hγ_sq
      have hhalf_le : (1 / 2 : ℝ) ≤ 1 - 1 / γ ^ 2 := by
        have hdiv : 1 / γ ^ 2 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
        linarith
      linarith
    linarith
  · have h00 := congrFun (congrFun hkill 0) 0
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply, Matrix.zero_apply, A, cascadeMatrixU1Complex_def, Matrix.of_apply,
      Fin.sum_univ_four, star_mul, Complex.star_def, Complex.conj_ofReal] at h00
    norm_num at h00
    have h00' : (1 - ((γ : ℂ)⁻¹ * α * (star α * (γ : ℂ)⁻¹) +
        (γ : ℂ)⁻¹ * β * (star β * (γ : ℂ)⁻¹))) * ((γ : ℂ)⁻¹ * α - star α * (γ : ℂ)⁻¹) +
        -((γ : ℂ)⁻¹ * α * (star β * (γ : ℂ)⁻¹)) * ((γ : ℂ)⁻¹ * β) +
        -((γ : ℂ)⁻¹ * β * (star α * (γ : ℂ)⁻¹)) * -(star β * (γ : ℂ)⁻¹) = 0 := by
      rw [← h00]
      dsimp [α, β]
      simp only [map_div₀, Complex.conj_ofReal]
      ring
    rw [h00_11] at h00'
    have hprod : ((α - star α) / (γ : ℂ)) *
        (1 - ((1 + ‖β‖ ^ 2 : ℝ) : ℂ) / ((γ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [← h00', show ((1 + ‖β‖ ^ 2 : ℝ) : ℂ) = 1 + β * star β by
        rw [complex_mul_star β]; push_cast; rfl]
      push_cast
      field_simp [hγC]
      ring
    have hα_ne : α ≠ 0 := fun h0 ↦ hα (by simp [h0])
    have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα_ne)
    have hβ_lt : 1 + ‖β‖ ^ 2 < γ ^ 2 := by linarith
    have hfac1 : (α - star α) / (γ : ℂ) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα) hγC
    have hfac2 : (1 - ((1 + ‖β‖ ^ 2 : ℝ) : ℂ) / ((γ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      have hreal : 0 < 1 - (1 + ‖β‖ ^ 2) / γ ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]; exact hβ_lt
      intro hzero
      apply hreal.ne'
      apply Complex.ofReal_injective
      simpa using hzero
    exact mul_ne_zero hfac1 hfac2 hprod

/-- Unitary asymmetric Halmos block-encoding of $(1/\gamma)\,\mathcal{U}_1$ in $U(4 \oplus 4)$
for complex taps $a_1, b_1 \in \mathbb{C}$ with $\|a_1\|^2 + \|b_1\|^2 \ne 0$ and scaling factor
$\gamma \ge \sqrt{2}$. -/
theorem rescaledBlockU1Complex_mem_unitaryGroup (a₁ b₁ : ℂ) {γ : ℝ}
    (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ) :
    asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁) ∈
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ :=
  have h := rescaledU1Complex_posSemidef a₁ b₁ hp₁ hγ
  asymmetricHalmosDilation_mem_unitaryGroup h.1 h.2

/-- Reindexing the asymmetric Halmos dilation of $\gamma^{-1} \mathcal{U}_1$ along
`sumEquivProdFinTwo (Fin 4)` produces a $(\gamma, 0)$-unitary block encoding of
`cascadeMatrixU1Complex a₁ b₁` whenever $\|a_1\|^2 + \|b_1\|^2 \ne 0$ and $\gamma \ge \sqrt{2}$. -/
theorem rescaledBlockU1Complex_isUnitaryBlockEncoding {a₁ b₁ : ℂ} {γ : ℝ}
    (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ) :
    QuantumInformation.IsUnitaryBlockEncoding
      ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁)).reindex
        (sumEquivProdFinTwo (Fin 4)) (sumEquivProdFinTwo (Fin 4)))
      (0 : Fin 2) (cascadeMatrixU1Complex a₁ b₁) γ :=
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  have h := rescaledU1Complex_posSemidef a₁ b₁ hp₁ hγ
  isUnitaryBlockEncoding_asymmetricHalmosDilation hγ_pos h.1 h.2

/-- Exact row-3 and row-4 verification of $\mathcal{U}_2 \mathcal{U}_1$ over $\mathbb{C}$
(`\eqref{cascaded-unitaries-eqv}`) whenever both filter norms are nonzero, with nonzero denominator
`complexTwoTapNorm a₁ b₁ * complexTwoTapNorm a₂ b₂`. -/
theorem cascadeProductComplex_thirdRow {a₁ b₁ a₂ b₂ : ℂ}
    (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0) (hp₂ : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0) :
    let den : ℂ := ((complexTwoTapNorm a₁ b₁ * complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)
    let M := cascadeMatrixU2Complex a₂ b₂ * cascadeMatrixU1Complex a₁ b₁
    den ≠ 0 ∧
    M 2 0 = (b₁ * b₂) / den ∧ M 2 1 = (a₁ * b₂ + b₁ * a₂) / den ∧
    M 2 2 = (a₁ * a₂) / den ∧ M 2 3 = 0 ∧
    M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 1 := by
  have h1 : complexTwoTapNorm a₁ b₁ ≠ 0 := (complexTwoTapNorm_pos hp₁).ne'
  have h2 : complexTwoTapNorm a₂ b₂ ≠ 0 := (complexTwoTapNorm_pos hp₂).ne'
  dsimp only
  simp only [Matrix.mul_apply, Fin.sum_univ_four, cascadeMatrixU2Complex_def,
    cascadeMatrixU1Complex_def, Matrix.of_apply]
  refine ⟨Complex.ofReal_ne_zero.mpr (mul_ne_zero h1 h2), by push_cast; ring, by push_cast; ring,
    by push_cast; ring, by simp, by simp, by simp, by simp, by simp⟩

/-- Ancilla-extended complex 3-qubit cascade input state (`FIR_on_QC.tex:283–296`):
$|X_n\rangle = |0\rangle \otimes |X_n^{\mathrm{sig}}\rangle \in \mathbb{C}^{4 \oplus 4}$. -/
noncomputable def cascadeInputStateComplex (x : ℕ → ℂ) (n : ℕ) :
    EuclideanSpace ℂ (Fin 4 ⊕ Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ⊕ Fin 4 ↦
    match k with | Sum.inl i => (encodeSignalState x 3 2 n).ofLp i | Sum.inr _ => 0

/-- Evaluation of `cascadeInputStateComplex` on the top block `Sum.inl i`. -/
@[simp]
lemma cascadeInputStateComplex_apply_inl (x : ℕ → ℂ) (n : ℕ) (i : Fin 4) :
    (cascadeInputStateComplex x n).ofLp (Sum.inl i) = (encodeSignalState x 3 2 n).ofLp i := rfl

/-- Evaluation of `cascadeInputStateComplex` on the ancilla-1 block `Sum.inr i`. -/
@[simp]
lemma cascadeInputStateComplex_apply_inr (x : ℕ → ℂ) (n : ℕ) (i : Fin 4) :
    (cascadeInputStateComplex x n).ofLp (Sum.inr i) = 0 := rfl

/-- Canonical identification of `cascadeInputStateComplex` with
`QuantumInformation.ancillaLiftVec 0` via `sumEquivProdFinTwo (Fin 4)`. -/
theorem cascadeInputStateComplex_eq_ancillaLiftVec (x : ℕ → ℂ) (n : ℕ) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (sumEquivProdFinTwo (Fin 4))
        (cascadeInputStateComplex x n) =
      WithLp.toLp 2
        (QuantumInformation.ancillaLiftVec (0 : Fin 2) (encodeSignalState x 3 2 n).ofLp) := by
  ext ⟨a, i⟩
  fin_cases a <;> simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Normalization preservation for `cascadeInputStateComplex` when the 3-tap window has
energy $\le 1$. -/
theorem isNormalizedState_cascadeInputStateComplex {x : ℕ → ℂ} {n : ℕ}
    (hnorm : signalWindowNormSq x 3 n ≤ 1) :
    QuantumInformation.IsNormalizedState (cascadeInputStateComplex x n) := by
  have hs := isNormalizedState_encodeSignalState (x := x) (d := 3) (m := 2) (n := n)
    (by norm_num) hnorm
  rw [QuantumInformation.isNormalizedState_iff, EuclideanSpace.norm_eq] at hs ⊢
  have hsum : ∑ k : Fin 4 ⊕ Fin 4, ‖(cascadeInputStateComplex x n).ofLp k‖ ^ 2 =
      ∑ i : Fin 4, ‖(encodeSignalState x 3 2 n).ofLp i‖ ^ 2 := by
    rw [Fintype.sum_sum_type]; simp
  rw [hsum]; exact hs

/-- Exact unit-norm characterization for `cascadeInputStateComplex`:
`cascadeInputStateComplex x n` is normalized if and only if `signalWindowNormSq x 3 n ≤ 1`. -/
theorem isNormalizedState_cascadeInputStateComplex_iff (x : ℕ → ℂ) (n : ℕ) :
    QuantumInformation.IsNormalizedState (cascadeInputStateComplex x n) ↔
      signalWindowNormSq x 3 n ≤ 1 := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (sumEquivProdFinTwo (Fin 4))
  rw [← e.isNormalizedState_iff, cascadeInputStateComplex_eq_ancillaLiftVec,
    QuantumInformation.isNormalizedState_iff,
    QuantumInformation.norm_toLp_ancillaLiftVec (0 : Fin 2) (encodeSignalState x 3 2 n),
    ← QuantumInformation.isNormalizedState_iff,
    isNormalizedState_encodeSignalState_iff (d := 3) (m := 2) (by norm_num)]

/-- Complex cascaded quantum output state $|Y_n\rangle = U_2 U_1 |X_n\rangle$ over
`Fin 4 ⊕ Fin 4` (`\eqref{cascaded-filter-result}`). -/
noncomputable def cascadeOutputStateComplex (a₁ b₁ a₂ b₂ : ℂ) (γ : ℝ)
    (x : ℕ → ℂ) (n : ℕ) : EuclideanSpace ℂ (Fin 4 ⊕ Fin 4) :=
  let U₂ := cascadeBlockU2Complex a₂ b₂
  let U₁ := asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁)
  WithLp.toLp 2 ((U₂ * U₁).mulVec (cascadeInputStateComplex x n).ofLp)

/-- Coordinate evaluation of `cascadeOutputStateComplex`. -/
@[simp]
lemma cascadeOutputStateComplex_apply (a₁ b₁ a₂ b₂ : ℂ) (γ : ℝ)
    (x : ℕ → ℂ) (n : ℕ) (k : Fin 4 ⊕ Fin 4) :
    (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n).ofLp k =
      ((cascadeBlockU2Complex a₂ b₂ *
          asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁)).mulVec
        (cascadeInputStateComplex x n).ofLp) k := rfl

/-- Whenever $\|a_1\|^2 + \|b_1\|^2 \ne 0$, $\|a_2\|^2 + \|b_2\|^2 \ne 0$, $\gamma \ge \sqrt{2}$,
and the 3-tap window has energy $\le 1$, `cascadeOutputStateComplex` is a normalized quantum
state. -/
theorem isNormalizedState_cascadeOutputStateComplex {a₁ b₁ a₂ b₂ : ℂ} {γ : ℝ}
    {x : ℕ → ℂ} {n : ℕ} (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0)
    (hpos : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    (hnorm : signalWindowNormSq x 3 n ≤ 1) :
    QuantumInformation.IsNormalizedState (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n) := by
  let U₂ : Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ :=
    ⟨cascadeBlockU2Complex a₂ b₂, cascadeBlockU2Complex_mem_unitaryGroup hpos⟩
  let U₁ : Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ :=
    ⟨asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1Complex a₁ b₁),
      rescaledBlockU1Complex_mem_unitaryGroup a₁ b₁ hp₁ hγ⟩
  exact isNormalizedState_unitary_mulVec (U₂ * U₁)
    (isNormalizedState_cascadeInputStateComplex hnorm)

/-- Complex cascaded output amplitude at coordinate `Sum.inl 2` (`\eqref{cascaded-filter-result}`)
for nonzero filter norms, $\gamma \ge \sqrt{2}$, normalized 3-tap signal window, and causal time
$n \ge 2$: establishes normalization, causal tap bounds ($i \le n$), and the output amplitude
$\gamma^{-1} (a_1 a_2 x_n + (a_1 b_2 + b_1 a_2) x_{n-1} + b_1 b_2 x_{n-2}) /
(\|(a_1, b_1)\|_2 \|(a_2, b_2)\|_2)$. -/
theorem cascadeOutputStateComplex_third_entry {a₁ b₁ a₂ b₂ : ℂ} {γ : ℝ}
    (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0) (hp₂ : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    {x : ℕ → ℂ} {n : ℕ} (hnorm : signalWindowNormSq x 3 n ≤ 1) (hn : 2 ≤ n) :
    QuantumInformation.IsNormalizedState (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n) ∧
      (∀ i < 3, i ≤ n) ∧
      (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2) =
        ((1 / γ : ℝ) : ℂ) *
          ((a₁ * a₂ * x n + (a₁ * b₂ + b₁ * a₂) * x (n - 1) + b₁ * b₂ * x (n - 2)) /
            ((complexTwoTapNorm a₁ b₁ * complexTwoTapNorm a₂ b₂ : ℝ) : ℂ)) := by
  refine ⟨isNormalizedState_cascadeOutputStateComplex hp₁ hp₂ hγ hnorm, fun i hi ↦ by omega, ?_⟩
  rw [cascadeOutputStateComplex_apply, cascadeBlockU2Complex_def, asymmetricCascadeProduct_block]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, cascadeInputStateComplex_apply_inl,
    cascadeInputStateComplex_apply_inr, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.mul_smul, Fin.sum_univ_four]
  have he0 : (encodeSignalState x 3 2 n).ofLp 0 = x (n - 2) :=
    encodeSignalState_apply_tap x 3 2 n (by simp)
  have he1 : (encodeSignalState x 3 2 n).ofLp 1 = x (n - 1) :=
    encodeSignalState_apply_tap x 3 2 n (by simp)
  have he2 : (encodeSignalState x 3 2 n).ofLp 2 = x n :=
    encodeSignalState_apply_tap x 3 2 n (by simp)
  rcases cascadeProductComplex_thirdRow hp₁ hp₂ with ⟨-, h0, h1, h2, h3, -⟩
  simp only [Matrix.smul_apply, smul_eq_mul, he0, he1, he2, h0, h1, h2, h3, mul_zero]
  ring

/-- Equivalence between the `Fin 4 ⊕ Fin 4` rank-one projector at `Sum.inl 2` and
`basisProjector (2 : Fin 8)` under `finSumFinEquiv`. -/
lemma cascadeProjector_eq_basisProjector (k l : Fin 4 ⊕ Fin 4) :
    Matrix.single (Sum.inl (2 : Fin 4)) (Sum.inl (2 : Fin 4)) (1 : ℂ) k l =
      basisProjector (2 : Fin 8) (finSumFinEquiv k) (finSumFinEquiv l) := by
  have hidx : finSumFinEquiv (m := 4) (n := 4) (Sum.inl 2) = (2 : Fin 8) := by decide
  simp [basisProjector_apply, ← hidx, Matrix.single_apply, eq_comm]

/-- Projective measurement expectation at coordinate `Sum.inl 2` for `cascadeOutputStateComplex`
under nonzero filter norms, $\gamma \ge \sqrt{2}$, normalized 3-tap window, and $n \ge 2$:
equals the squared modulus of the scaled 3-tap cascaded FIR output. -/
theorem cascadeMeasurementExpectationComplex {a₁ b₁ a₂ b₂ : ℂ} {γ : ℝ}
    (hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0) (hp₂ : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    {x : ℕ → ℂ} {n : ℕ} (hnorm : signalWindowNormSq x 3 n ≤ 1) (hn : 2 ≤ n) :
    let P : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
      Matrix.single (Sum.inl (2 : Fin 4)) (Sum.inl (2 : Fin 4)) 1
    QuantumInformation.expectationValue (Matrix.toEuclideanLin P)
        (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n) =
      ‖((1 / γ : ℝ) : ℂ) *
        ((a₁ * a₂ * x n + (a₁ * b₂ + b₁ * a₂) * x (n - 1) + b₁ * b₂ * x (n - 2)) /
          ((complexTwoTapNorm a₁ b₁ * complexTwoTapNorm a₂ b₂ : ℝ) : ℂ))‖ ^ 2 := by
  dsimp only
  rw [← basisProjector_def, expectationValue_basisProjector,
    (cascadeOutputStateComplex_third_entry hp₁ hp₂ hγ hnorm hn).2.2]

/-- Unconditional non-degenerate joint-hypothesis witness: for genuinely complex non-real filter
taps $a_1 = 1 + i$, $b_1 = 1 - i$, $a_2 = 2 + i$, $b_2 = 1 + 2i$, scaling $\gamma = 2$, $n = 4$,
and complex signal $x_k = (-i)^k / 4$, all hypotheses hold simultaneously,
`cascadeOutputStateComplex` is normalized, entry `Sum.inl 2` is nonzero, and the measurement
expectation is strictly positive. -/
theorem complexCascade_nonvacuity_witness :
    let a₁ : ℂ := 1 + Complex.I
    let b₁ : ℂ := 1 - Complex.I
    let a₂ : ℂ := 2 + Complex.I
    let b₂ : ℂ := 1 + 2 * Complex.I
    let γ : ℝ := 2
    let n : ℕ := 4
    let x : ℕ → ℂ := fun k ↦ ((-Complex.I) ^ k) / 4
    a₁.im ≠ 0 ∧ b₁.im ≠ 0 ∧ a₂.im ≠ 0 ∧ b₂.im ≠ 0 ∧
      ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0 ∧ ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0 ∧
      Real.sqrt 2 ≤ γ ∧ signalWindowNormSq x 3 n ≤ 1 ∧ 2 ≤ n ∧
      QuantumInformation.IsNormalizedState (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n) ∧
      (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2) ≠ 0 ∧
      0 < QuantumInformation.expectationValue
        (Matrix.toEuclideanLin
          (Matrix.single (Sum.inl (2 : Fin 4)) (Sum.inl (2 : Fin 4)) (1 : ℂ)))
        (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n) := by
  intro a₁ b₁ a₂ b₂ γ n x
  have him₁ : a₁.im ≠ 0 := by simp [a₁]
  have him₂ : b₁.im ≠ 0 := by simp [b₁]
  have him₃ : a₂.im ≠ 0 := by simp [a₂]
  have him₄ : b₂.im ≠ 0 := by simp [b₂]
  have ha₁ : a₁ ≠ 0 := fun h ↦ by simpa [a₁] using congrArg Complex.re h
  have ha₂ : a₂ ≠ 0 := fun h ↦ by simpa [a₂] using congrArg Complex.re h
  have hp₁ : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hp₂ : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hγ : Real.sqrt 2 ≤ γ := by rw [Real.sqrt_le_iff]; norm_num [γ]
  have hnorm : signalWindowNormSq x 3 n ≤ 1 := by
    rw [signalWindowNormSq_def]
    simp [x]
    norm_num
  have hn : 2 ≤ n := by omega
  have hout := cascadeOutputStateComplex_third_entry hp₁ hp₂ hγ hnorm hn
  have hnum_ne : a₁ * a₂ * x n + (a₁ * b₂ + b₁ * a₂) * x (n - 1) + b₁ * b₂ * x (n - 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hi2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hi3 : (-Complex.I) ^ 3 = Complex.I := by
      rw [pow_succ, hi2]; ring
    have hi4 : (-Complex.I) ^ 4 = 1 := by
      rw [pow_succ, hi3, mul_neg, Complex.I_mul_I, neg_neg]
    simp only [x, n, Nat.reduceSub, hi2, hi3, hi4] at hre
    simp only [a₁, b₁, a₂, b₂, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.zero_re] at hre
    norm_num at hre
  have hden_ne : ((complexTwoTapNorm a₁ b₁ * complexTwoTapNorm a₂ b₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (complexTwoTapNorm_pos hp₁).ne' (complexTwoTapNorm_pos hp₂).ne')
  have hγ_ne : ((1 / γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num [γ])
  have hentry_ne : (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2) ≠ 0 := by
    rw [hout.2.2]
    exact mul_ne_zero hγ_ne (div_ne_zero hnum_ne hden_ne)
  have hexp_pos :
      0 < QuantumInformation.expectationValue
        (Matrix.toEuclideanLin
          (Matrix.single (Sum.inl (2 : Fin 4)) (Sum.inl (2 : Fin 4)) (1 : ℂ)))
        (cascadeOutputStateComplex a₁ b₁ a₂ b₂ γ x n) := by
    rw [← basisProjector_def, expectationValue_basisProjector]
    exact sq_pos_of_pos (norm_pos_iff.mpr hentry_ne)
  exact ⟨him₁, him₂, him₃, him₄, hp₁, hp₂, hγ, hnorm, hn, hout.1, hentry_ne, hexp_pos⟩

end Papers.arxiv_2501_10166
