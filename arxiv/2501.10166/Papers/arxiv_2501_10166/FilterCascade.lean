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
# Real Quantum Filter Cascading and 3-Tap High-Pass Filter

Formalizes the real-coefficient 2-tap cascade of Section II.B.2 (`\label{ssec:quantum-filter}`,
`\eqref{cascading-fil1-eqn}`–`\eqref{cascaded-filter-result}`, `FIR_on_QC.tex:268–371`) and
the 3-tap symmetric high-pass filter (`FIR_on_QC.tex:376–378`) of *Implementing Finite Impulse
Response Filters on Quantum Computers* (`arXiv:2501.10166v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_10166.twoTapFir`, `Papers.arxiv_2501_10166.cascadedClassicalFir`,
  `Papers.arxiv_2501_10166.twoTapNorm`: classical 2-tap cascade (`271–279`).
- `Papers.arxiv_2501_10166.cascadeMatrixU1`, `Papers.arxiv_2501_10166.cascadeMatrixU2`,
  `Papers.arxiv_2501_10166.cascadeMatrixU2_mem_unitaryGroup`,
  `Papers.arxiv_2501_10166.cascadePauliZ_kronecker_U2_eq`,
  `Papers.arxiv_2501_10166.cascadeBlockU2_mem_unitaryGroup`: $\mathcal{U}_1$, $\mathcal{U}_2$,
  and $U_2 = Z \otimes \mathcal{U}_2 \in U(8)$ (`297–344`).
- `Papers.arxiv_2501_10166.cascadeMatrixU1_not_hermitian_of_ne_zero`,
  `Papers.arxiv_2501_10166.cascadeMatrixU1_not_contraction_of_mul_ne_zero`,
  `Papers.arxiv_2501_10166.not_exists_unitary_blockEncoding_cascadeMatrixU1`,
  `Papers.arxiv_2501_10166.not_isUnitaryBlockEncoding_cascadeMatrixU1`,
  `Papers.arxiv_2501_10166.halmosBlockDilation_cascadeMatrixU1_not_unitary`,
  `Papers.arxiv_2501_10166.halmosBlockDilation_rescaled_cascadeMatrixU1_not_unitary`:
  $\mathcal{U}_1$ non-unitarity, arbitrary-ancilla block-encoding obstruction, and rescaled
  symmetric Halmos obstruction (`297–316`).
- `Papers.arxiv_2501_10166.rescaledU1_posSemidef`,
  `Papers.arxiv_2501_10166.rescaledBlockU1_mem_unitaryGroup`,
  `Papers.arxiv_2501_10166.rescaledBlockU1_isUnitaryBlockEncoding`: contraction bound, unitary
  asymmetric Halmos dilation, and canonical `IsUnitaryBlockEncoding` bridge for
  $\gamma^{-1}\mathcal{U}_1$ ($\gamma \ge \sqrt{2}$, $a_1^2 + b_1^2 \ne 0$).
- `Papers.arxiv_2501_10166.cascadeProduct_thirdRow`,
  `Papers.arxiv_2501_10166.rescaledCascadeProduct_lowerRight_thirdRow`,
  `Papers.arxiv_2501_10166.cascadeProduct_lowerRight_not_realize`,
  `Papers.arxiv_2501_10166.asymmetricCascadeProduct_lowerRight_not_realize`: row-3 realization
  (`\eqref{block-u1u2}`, `\eqref{cascaded-unitaries-eqv}`) and unscaled/rescaled lower-right
  block discrepancies (`345–364`).
- `Papers.arxiv_2501_10166.cascadeInputState`,
  `Papers.arxiv_2501_10166.cascadeInputState_eq_ancillaLiftVec`,
  `Papers.arxiv_2501_10166.isNormalizedState_cascadeInputState`,
  `Papers.arxiv_2501_10166.isNormalizedState_cascadeInputState_iff`,
  `Papers.arxiv_2501_10166.cascadeOutputState_third_entry`,
  `Papers.arxiv_2501_10166.rescaledCascadeOutputState`,
  `Papers.arxiv_2501_10166.isNormalizedState_rescaledCascadeOutputState`,
  `Papers.arxiv_2501_10166.rescaledCascadeOutputState_third_entry`,
  `Papers.arxiv_2501_10166.rescaledCascade_measurementExpectation`: ancilla-lift input bridge,
  exact state normalization, tap amplitude, and $\Pi_3$-measurement expectation
  (`282–296, 366–371`).
- `Papers.arxiv_2501_10166.highPassCoeffs`,
  `Papers.arxiv_2501_10166.highPassFilter3Tap_realization`,
  `Papers.arxiv_2501_10166.highPassFilter3Tap_eq_classicalFirOutput`,
  `Papers.arxiv_2501_10166.highPassFilter3Tap_dc_zero`,
  `Papers.arxiv_2501_10166.highPassFilter3Tap_nyquist`,
  `Papers.arxiv_2501_10166.highPassFilter3Tap_quantum_measurement`: 3-tap symmetric high-pass
  filter classical convolution, DC/Nyquist frequency response, and quantum realization (`376–378`).
- `Papers.arxiv_2501_10166.filterCascade_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness.

## Source correspondence

- `FIR_on_QC.tex` (`arXiv:2501.10166v1`):
  - Cascaded 2-tap difference equations (`271–279`): `twoTapFir`, `cascadedClassicalFir`
  - Input state (`282–296`) & output `\eqref{cascaded-filter-result}` (`366–371`):
    `cascadeInputState`, `cascadeInputState_eq_ancillaLiftVec`,
    `isNormalizedState_cascadeInputState`, `isNormalizedState_cascadeInputState_iff`,
    `rescaledCascadeOutputState`, `isNormalizedState_rescaledCascadeOutputState`,
    `rescaledCascadeOutputState_third_entry`, `rescaledCascade_measurementExpectation`
  - Matrices `\eqref{non-u1}`, `\eqref{non-u2}`, `\eqref{eqn:u-2}`, `\eqref{block-u1u2}`,
    `\eqref{cascaded-unitaries-eqv}` (`297–365`): `cascadeMatrixU1`, `cascadeMatrixU2`,
    `cascadeMatrixU2_mem_unitaryGroup`, `cascadePauliZ_kronecker_U2_eq`,
    `cascadeBlockU2_mem_unitaryGroup`, `not_isUnitaryBlockEncoding_cascadeMatrixU1`,
    `rescaledU1_posSemidef`, `rescaledBlockU1_mem_unitaryGroup`,
    `rescaledBlockU1_isUnitaryBlockEncoding`, `cascadeProduct_thirdRow`,
    `cascadeProduct_lowerRight_not_realize`, `asymmetricCascadeProduct_lowerRight_not_realize`
  - Simulation 3-tap high-pass filter (`376–378`): `highPassCoeffs`,
    `highPassFilter3Tap_realization`, `highPassFilter3Tap_eq_classicalFirOutput`,
    `highPassFilter3Tap_dc_zero`, `highPassFilter3Tap_nyquist`,
    `highPassFilter3Tap_quantum_measurement`

## Formalization Notes

See `Papers/arxiv_2501_10166/README.md` (`## Formalization Notes`) for the $U_1$
Hermiticity/contraction obstruction (`298–316`) and the lower-right block discrepancy in
`\eqref{block-u1u2}` (`348–364`).
-/

@[expose] public section

namespace Papers.arxiv_2501_10166

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

/-- Classical 2-tap filter evaluation $y[n] = a x[n] + b x[n-1]$. -/
def twoTapFir (a b : ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  a * x n + b * x (n - 1)

/-- Definitional unfolding of `twoTapFir`. -/
lemma twoTapFir_def (a b : ℂ) (x : ℕ → ℂ) (n : ℕ) :
    twoTapFir a b x n = a * x n + b * x (n - 1) :=
  rfl

/-- Classical cascade identity (`FIR_on_QC.tex:272–279`): cascading two 2-tap FIR filters equals
a 3-tap filter with $p = a_1 a_2$, $q = a_1 b_2 + a_2 b_1$, $r = b_1 b_2$ for all $n \ge 2$. -/
theorem cascadedClassicalFir (a₁ b₁ a₂ b₂ : ℂ) (x : ℕ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    twoTapFir a₂ b₂ (twoTapFir a₁ b₁ x) n =
      (a₁ * a₂) * x n + (a₁ * b₂ + a₂ * b₁) * x (n - 1) + (b₁ * b₂) * x (n - 2) := by
  simp only [twoTapFir_def]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]; ring

/-- Real Euclidean norm $\sqrt{a^2 + b^2}$ for two-tap real filter coefficients. -/
noncomputable def twoTapNorm (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2)

/-- Definitional unfolding of `twoTapNorm`. -/
lemma twoTapNorm_def (a b : ℝ) : twoTapNorm a b = Real.sqrt (a ^ 2 + b ^ 2) := rfl

private lemma twoTapNorm_ne_zero_of_ne_right {a b : ℝ} (hb : b ≠ 0) : twoTapNorm a b ≠ 0 := by
  rw [twoTapNorm_def, ne_eq, Real.sqrt_eq_zero (by positivity)]
  intro hsum
  exact hb (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b)))

/-- First filter matrix $\mathcal{U}_1 \in M_4(\mathbb{C})$ (`\eqref{non-u1}`). -/
noncomputable def cascadeMatrixU1 (a₁ b₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := ((a₁ / twoTapNorm a₁ b₁ : ℝ) : ℂ)
  let β : ℂ := ((b₁ / twoTapNorm a₁ b₁ : ℝ) : ℂ)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α | 0, 2 => β | 1, 0 => β | 1, 1 => α | 2, 1 => β | 2, 2 => α | 3, 3 => 1
    | _, _ => 0

/-- Second filter matrix $\mathcal{U}_2 \in M_4(\mathbb{C})$ (`\eqref{non-u2}`). -/
noncomputable def cascadeMatrixU2 (a₂ b₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let α : ℂ := ((a₂ / twoTapNorm a₂ b₂ : ℝ) : ℂ)
  let β : ℂ := ((b₂ / twoTapNorm a₂ b₂ : ℝ) : ℂ)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 1, 1 => -α | 1, 2 => β | 2, 1 => β | 2, 2 => α | 3, 3 => 1
    | _, _ => 0

/-- $\mathcal{U}_1$ is normal: $\mathcal{U}_1 \mathcal{U}_1^\dagger =
\mathcal{U}_1^\dagger \mathcal{U}_1$. -/
lemma cascadeMatrixU1_mul_conjTranspose_eq (a₁ b₁ : ℝ) :
    cascadeMatrixU1 a₁ b₁ * (cascadeMatrixU1 a₁ b₁)ᴴ =
      (cascadeMatrixU1 a₁ b₁)ᴴ * cascadeMatrixU1 a₁ b₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, cascadeMatrixU1, Fin.sum_univ_four,
      Complex.conj_ofReal] <;> ring

private lemma rescaledU1_normal (a₁ b₁ γ : ℝ) :
    let A : Matrix (Fin 4) (Fin 4) ℂ := ((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁
    A * Aᴴ = Aᴴ * A := by
  intro A
  simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul]
  rw [cascadeMatrixU1_mul_conjTranspose_eq]

/-- Unitarity of $\mathcal{U}_2$ (`FIR_on_QC.tex:280, 317–327`) when $a_2^2 + b_2^2 \ne 0$. -/
theorem cascadeMatrixU2_mem_unitaryGroup {a₂ b₂ : ℝ} (hpos : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    cascadeMatrixU2 a₂ b₂ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hnorm_sq : twoTapNorm a₂ b₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg a₂) (sq_nonneg b₂))
  have hunit_sq : (a₂ / twoTapNorm a₂ b₂) ^ 2 + (b₂ / twoTapNorm a₂ b₂) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self hpos]
  have hunit_c : (((a₂ / twoTapNorm a₂ b₂ : ℝ) : ℂ) ^ 2 +
      ((b₂ / twoTapNorm a₂ b₂ : ℝ) : ℂ) ^ 2) = 1 := by exact_mod_cast hunit_sq
  have hnorm_inv : ((a₂ : ℂ) * (↑(twoTapNorm a₂ b₂))⁻¹) ^ 2 +
      ((b₂ : ℂ) * (↑(twoTapNorm a₂ b₂))⁻¹) ^ 2 = 1 := by
    simpa [div_eq_mul_inv] using hunit_c
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [cascadeMatrixU2, Fin.sum_univ_four]
  · linear_combination hnorm_inv
  · ring
  · ring
  · linear_combination hnorm_inv

/-- Kronecker product equivalence (`\eqref{eqn:u-2}`): under `Fin 2 × Fin 4 ≃ Fin 4 ⊕ Fin 4`,
$Z \otimes \mathcal{U}_2$ equals $\begin{bmatrix} \mathcal{U}_2 & 0 \\ 0 & -\mathcal{U}_2
\end{bmatrix}$. -/
theorem cascadePauliZ_kronecker_U2_eq (a₂ b₂ : ℝ) (i j : Fin 2) (r s : Fin 4) :
    Matrix.kronecker (QuantumInformation.pauliZMat.map (Complex.ofRealHom))
        (cascadeMatrixU2 a₂ b₂) (i, r) (j, s) =
      Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂))
        ((finSumFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv (i, r)))
        ((finSumFinEquiv (m := 4) (n := 4)).symm (finProdFinEquiv (j, s))) := by
  have hL : ∀ k : Fin 4, (finSumFinEquiv (m := 4) (n := 4)).symm
      (finProdFinEquiv ((0 : Fin 2), k)) = Sum.inl k := fun k ↦ by
    rw [(finSumFinEquiv (m := 4) (n := 4)).symm_apply_eq, finSumFinEquiv_apply_left]
    ext; simp [finProdFinEquiv]
  have hR : ∀ k : Fin 4, (finSumFinEquiv (m := 4) (n := 4)).symm
      (finProdFinEquiv ((1 : Fin 2), k)) = Sum.inr k := fun k ↦ by
    rw [(finSumFinEquiv (m := 4) (n := 4)).symm_apply_eq, finSumFinEquiv_apply_right]
    ext; simp [finProdFinEquiv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.kronecker, QuantumInformation.pauliZMat_apply_zero_zero,
      QuantumInformation.pauliZMat_apply_zero_one, QuantumInformation.pauliZMat_apply_one_zero,
      QuantumInformation.pauliZMat_apply_one_one, hL, hR]

/-- Unitarity of $U_2 = Z \otimes \mathcal{U}_2 \in U(8)$ (`\eqref{eqn:u-2}`) when
$a_2^2 + b_2^2 \ne 0$. -/
theorem cascadeBlockU2_mem_unitaryGroup {a₂ b₂ : ℝ} (hpos : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂)) ∈
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  have hU₂ : cascadeMatrixU2 a₂ b₂ * (cascadeMatrixU2 a₂ b₂)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (cascadeMatrixU2_mem_unitaryGroup hpos)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp [hU₂]

/-- Source erratum witness 1 (`FIR_on_QC.tex:298–307`): whenever $b_1 \ne 0$, $\mathcal{U}_1$ in
`\eqref{non-u1}` is NOT Hermitian. -/
theorem cascadeMatrixU1_not_hermitian_of_ne_zero {a₁ b₁ : ℝ} (hb : b₁ ≠ 0) :
    ¬ (cascadeMatrixU1 a₁ b₁).IsHermitian := by
  intro hHerm
  have h01 := congrFun (congrFun hHerm.eq 0) 1
  simp only [Matrix.conjTranspose_apply, cascadeMatrixU1, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal] at h01
  exact hb ((div_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h01)).resolve_right
    (twoTapNorm_ne_zero_of_ne_right hb))

/-- Source erratum witness 2 (`FIR_on_QC.tex:298–316`): whenever $a_1 \ne 0$ and $b_1 \ne 0$,
$I_4 - \mathcal{U}_1 \mathcal{U}_1^\dagger$ is not positive semidefinite: on
$v = [1, \mathrm{sgn}(a_1 b_1), 0, 0]^T$,
$v^\dagger (I_4 - \mathcal{U}_1 \mathcal{U}_1^\dagger) v = -2 |a_1 b_1| / (a_1^2 + b_1^2) < 0$. -/
theorem cascadeMatrixU1_not_contraction_of_mul_ne_zero {a₁ b₁ : ℝ} (ha : a₁ ≠ 0) (hb : b₁ ≠ 0) :
    ¬ (1 - cascadeMatrixU1 a₁ b₁ * (cascadeMatrixU1 a₁ b₁)ᴴ).PosSemidef := by
  intro hpsd
  have hnorm_pos : 0 < twoTapNorm a₁ b₁ := by rw [twoTapNorm_def, Real.sqrt_pos]; positivity
  have hnorm_sq : twoTapNorm a₁ b₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg a₁) (sq_nonneg b₁))
  let sgn : ℝ := if 0 ≤ a₁ * b₁ then 1 else -1
  let vfun : Fin 4 → ℂ := ![1, ((sgn : ℝ) : ℂ), 0, 0]
  have hre : 0 ≤ (star vfun ⬝ᵥ ((1 - cascadeMatrixU1 a₁ b₁ *
      (cascadeMatrixU1 a₁ b₁)ᴴ) *ᵥ vfun)).re :=
    Matrix.PosSemidef.re_dotProduct_nonneg hpsd vfun
  let α : ℝ := a₁ / twoTapNorm a₁ b₁
  let β : ℝ := b₁ / twoTapNorm a₁ b₁
  have hunit : α ^ 2 + β ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self (by positivity)]
  have hsplit : star vfun ⬝ᵥ ((1 - cascadeMatrixU1 a₁ b₁ * (cascadeMatrixU1 a₁ b₁)ᴴ) *ᵥ vfun) =
      star vfun ⬝ᵥ vfun -
        star ((cascadeMatrixU1 a₁ b₁)ᴴ *ᵥ vfun) ⬝ᵥ ((cascadeMatrixU1 a₁ b₁)ᴴ *ᵥ vfun) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (cascadeMatrixU1 a₁ b₁),
      ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hquad : (star vfun ⬝ᵥ ((1 - cascadeMatrixU1 a₁ b₁ *
      (cascadeMatrixU1 a₁ b₁)ᴴ) *ᵥ vfun)).re = -(2 * (sgn * (α * β))) := by
    rw [hsplit]
    have hdot₁ : star vfun ⬝ᵥ vfun = ((1 + sgn ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Fin.sum_univ_four]
      simp [vfun, Complex.conj_ofReal]; ring
    have hdot₂ : star ((cascadeMatrixU1 a₁ b₁)ᴴ *ᵥ vfun) ⬝ᵥ ((cascadeMatrixU1 a₁ b₁)ᴴ *ᵥ vfun) =
        (((α + β * sgn) ^ 2 + (α * sgn) ^ 2 + β ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Fin.sum_univ_four]
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, cascadeMatrixU1,
        Fin.sum_univ_four, Complex.conj_ofReal, vfun, α, β]; ring
    rw [hdot₁, hdot₂, ← Complex.ofReal_sub, Complex.ofReal_re,
      show 1 + sgn ^ 2 - ((α + β * sgn) ^ 2 + (α * sgn) ^ 2 + β ^ 2) =
        (1 - (α ^ 2 + β ^ 2)) * (1 + sgn ^ 2) - 2 * (sgn * (α * β)) by ring, hunit]
    ring
  have h2 : sgn * (α * β) = |a₁ * b₁| / (a₁ ^ 2 + b₁ ^ 2) := by
    have hprod : α * β = a₁ * b₁ / (a₁ ^ 2 + b₁ ^ 2) := by
      simp only [α, β]; rw [div_mul_div_comm, ← pow_two, hnorm_sq]
    rw [hprod]
    by_cases hsign : 0 ≤ a₁ * b₁
    · simp [sgn, hsign, abs_of_nonneg hsign]
    · simp [sgn, hsign, abs_of_neg (lt_of_not_ge hsign), neg_div]
  have hneg : -(2 * (sgn * (α * β))) < 0 := by
    rw [h2]; have hab : 0 < |a₁ * b₁| := abs_pos.mpr (mul_ne_zero ha hb)
    linarith [show 0 < 2 * (|a₁ * b₁| / (a₁ ^ 2 + b₁ ^ 2)) by positivity]
  linarith

/-- Strong block-encoding impossibility (`FIR_on_QC.tex:298–316`): when $a_1 \ne 0$ and
$b_1 \ne 0$, NO choice of blocks $B_{12}, B_{21}, B_{22}$ can make
$\begin{bmatrix} \mathcal{U}_1 & B_{12} \\ B_{21} & B_{22} \end{bmatrix}$ unitary. -/
theorem not_exists_unitary_blockEncoding_cascadeMatrixU1 {a₁ b₁ : ℝ}
    (ha : a₁ ≠ 0) (hb : b₁ ≠ 0) (B₁₂ B₂₁ B₂₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.fromBlocks (cascadeMatrixU1 a₁ b₁) B₁₂ B₂₁ B₂₂ ∉
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ :=
  fun hU ↦ cascadeMatrixU1_not_contraction_of_mul_ne_zero ha hb
    (contraction_of_fromBlocks_mem_unitaryGroup hU).1

/-- Arbitrary-ancilla block-encoding obstruction (`FIR_on_QC.tex:298–316`): whenever $a_1 \ne 0$
and $b_1 \ne 0$, no unitary matrix $U$ over any finite ancilla register $\iota$ can form a
$(1, a_0)$-unitary block encoding of $\mathcal{U}_1$. -/
theorem not_isUnitaryBlockEncoding_cascadeMatrixU1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (anc0 : ι) {a₁ b₁ : ℝ} (ha : a₁ ≠ 0) (hb : b₁ ≠ 0)
    (U : Matrix (ι × Fin 4) (ι × Fin 4) ℂ) :
    ¬ QuantumInformation.IsUnitaryBlockEncoding U anc0 (cascadeMatrixU1 a₁ b₁) 1 :=
  not_isUnitaryBlockEncoding_of_not_contraction anc0
    (cascadeMatrixU1_not_contraction_of_mul_ne_zero ha hb) U

/-- Source erratum witness 3 (`FIR_on_QC.tex:298–316`): when $a_1 \ne 0$ and $b_1 \ne 0$, the
literal formula `halmosBlockDilation (cascadeMatrixU1 a₁ b₁)` for $U_1$ is not unitary. -/
theorem halmosBlockDilation_cascadeMatrixU1_not_unitary {a₁ b₁ : ℝ} (ha : a₁ ≠ 0) (hb : b₁ ≠ 0) :
    halmosBlockDilation (cascadeMatrixU1 a₁ b₁) ∉ Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  rw [halmosBlockDilation_def]
  exact not_exists_unitary_blockEncoding_cascadeMatrixU1 ha hb _ _ _

private lemma norm_add_sq_le_two_mul_sum_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]) (norm_add_le x y)
  linarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Contraction bound for $\gamma^{-1} \mathcal{U}_1$ ($\gamma \ge \sqrt{2}$,
$a_1^2 + b_1^2 \ne 0$): both
$I_4 - (\gamma^{-1}\mathcal{U}_1)(\gamma^{-1}\mathcal{U}_1)^\dagger$ and
$I_4 - (\gamma^{-1}\mathcal{U}_1)^\dagger(\gamma^{-1}\mathcal{U}_1)$ are positive semidefinite. -/
theorem rescaledU1_posSemidef {a₁ b₁ γ : ℝ} (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ) :
    let A : Matrix (Fin 4) (Fin 4) ℂ := ((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁
    (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef := by
  intro A
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  have hγ_sq : 2 ≤ γ ^ 2 := by
    simpa [Real.sq_sqrt zero_le_two] using sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hγ
  let α : ℝ := a₁ / twoTapNorm a₁ b₁
  let β : ℝ := b₁ / twoTapNorm a₁ b₁
  have hαβ_sq : α ^ 2 + β ^ 2 = 1 := by
    have hnorm_sq : twoTapNorm a₁ b₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg a₁) (sq_nonneg b₁))
    dsimp only [α, β]; rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self hp₁]
  have hnorm_U1_mulVec : ∀ v : Fin 4 → ℂ,
      ∑ i : Fin 4, ‖((cascadeMatrixU1 a₁ b₁).mulVec v) i‖ ^ 2 ≤ 2 * ∑ j : Fin 4, ‖v j‖ ^ 2 := by
    intro v
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have hrow : ∀ a b : ℝ, ∀ u w : ℂ,
        ‖(a : ℂ) * u + (b : ℂ) * w‖ ^ 2 ≤ 2 * (a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖w‖ ^ 2) :=
      fun a b u w ↦ by
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using
          norm_add_sq_le_two_mul_sum_sq ((a : ℂ) * u) ((b : ℂ) * w)
    have h0 : ((cascadeMatrixU1 a₁ b₁).mulVec v) 0 = (α : ℂ) * v 0 + (β : ℂ) * v 2 := by
      simp [Matrix.mulVec, dotProduct, cascadeMatrixU1, Fin.sum_univ_four, α, β]
    have h1 : ((cascadeMatrixU1 a₁ b₁).mulVec v) 1 = (β : ℂ) * v 0 + (α : ℂ) * v 1 := by
      simp [Matrix.mulVec, dotProduct, cascadeMatrixU1, Fin.sum_univ_four, α, β]
    have h2 : ((cascadeMatrixU1 a₁ b₁).mulVec v) 2 = (β : ℂ) * v 1 + (α : ℂ) * v 2 := by
      simp [Matrix.mulVec, dotProduct, cascadeMatrixU1, Fin.sum_univ_four, α, β]
    have h3 : ((cascadeMatrixU1 a₁ b₁).mulVec v) 3 = v 3 := by
      simp [Matrix.mulVec, dotProduct, cascadeMatrixU1, Fin.sum_univ_four]
    have hb0 := h0 ▸ hrow α β (v 0) (v 2)
    have hb1 := h1 ▸ hrow β α (v 0) (v 1)
    have hb2 := h2 ▸ hrow β α (v 1) (v 2)
    have hαβ_bound : (α ^ 2 + β ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) =
        ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by rw [hαβ_sq, one_mul]
    rw [h3]; linarith [sq_nonneg ‖v 3‖]
  have hA_bound : ∀ v : Fin 4 → ℂ,
      ∑ i : Fin 4, ‖(A.mulVec v) i‖ ^ 2 ≤ ∑ j : Fin 4, ‖v j‖ ^ 2 := by
    intro v
    have hmul (i : Fin 4) : (A.mulVec v) i =
        ((1 / γ : ℝ) : ℂ) * ((cascadeMatrixU1 a₁ b₁).mulVec v) i := by
      simp [A, Matrix.smul_mulVec]
    simp_rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum]
    have hcoef : (1 / γ) ^ 2 * 2 ≤ 1 := by
      rw [div_pow, one_pow, mul_comm, ← div_eq_mul_one_div, div_le_one (by positivity)]
      exact hγ_sq
    nlinarith [hnorm_U1_mulVec v,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖v j‖]
  have hContr2 : (1 - Aᴴ * A).PosSemidef := posSemidef_one_sub_of_mulVec_norm_sq_le hA_bound
  exact ⟨by rwa [rescaledU1_normal a₁ b₁ γ], hContr2⟩

/-- Symmetric Halmos formula obstruction after rescaling (`FIR_on_QC.tex:308–316`): whenever
$b_1 \ne 0$ and $\gamma \ge \sqrt{2}$, `halmosBlockDilation (γ⁻¹ • cascadeMatrixU1 a₁ b₁)` is
still not unitary: unitarity forces $(I - A A^\dagger)(A - A^\dagger) = 0$, whose $(0, 1)$ entry
is strictly nonzero. -/
theorem halmosBlockDilation_rescaled_cascadeMatrixU1_not_unitary {a₁ b₁ γ : ℝ}
    (hb : b₁ ≠ 0) (hγ : Real.sqrt 2 ≤ γ) :
    halmosBlockDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁) ∉
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ := by
  intro hU
  set A : Matrix (Fin 4) (Fin 4) ℂ := ((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁
  set R : Matrix (Fin 4) (Fin 4) ℂ := CFC.sqrt (1 - A * Aᴴ)
  have hContr : (1 - A * Aᴴ).PosSemidef := (rescaledU1_posSemidef (by positivity) hγ).1
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hR_sq : R * R = 1 - A * Aᴴ := CFC.sqrt_mul_sqrt_self (1 - A * Aᴴ) hContr.nonneg
  have hcomm_inner : (1 - A * Aᴴ) * A = A * (1 - A * Aᴴ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      ← rescaledU1_normal a₁ b₁ γ, ← Matrix.mul_assoc]
  have hcomm : R * A = A * R := by
    have hr : cfc Real.sqrt (1 - A * Aᴴ) = R := by
      rw [show R = CFC.sqrt (1 - A * Aᴴ) from rfl,
        CFC.sqrt_eq_real_sqrt _ hContr.nonneg, cfcₙ_eq_cfc]
    simpa [hr] using
      hContr.isHermitian.cfc_mul_eq_mul_cfc hContr.isHermitian hcomm_inner Real.sqrt
  have hUU := Matrix.mem_unitaryGroup_iff.mp hU
  rw [halmosBlockDilation_def, Matrix.star_eq_conjTranspose] at hUU
  rw [Matrix.fromBlocks_conjTranspose, hR_herm.eq, Matrix.conjTranspose_neg,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hUU
  have h12 : A * R + R * (-Aᴴ) = 0 := by
    ext i j
    simpa [Matrix.fromBlocks_apply₁₂] using congrFun (congrFun hUU (Sum.inl i)) (Sum.inr j)
  have hRsub : R * (A - Aᴴ) = 0 := by
    rw [Matrix.mul_sub, hcomm, sub_eq_add_neg, ← Matrix.mul_neg]; exact h12
  have hkill : (1 - A * Aᴴ) * (A - Aᴴ) = 0 := by
    rw [← hR_sq, Matrix.mul_assoc, hRsub, Matrix.mul_zero]
  have h01 := congrFun (congrFun hkill 0) 1
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_apply, Matrix.zero_apply, A, cascadeMatrixU1, Matrix.of_apply,
    Fin.sum_univ_four, Complex.star_def] at h01
  norm_num at h01
  let α : ℝ := a₁ / twoTapNorm a₁ b₁
  let β : ℝ := b₁ / twoTapNorm a₁ b₁
  have h01_real : -((1 - (γ⁻¹ * α * (γ⁻¹ * α) + γ⁻¹ * β * (γ⁻¹ * β))) * (γ⁻¹ * β)) +
      -(γ⁻¹ * β * (γ⁻¹ * α) * (γ⁻¹ * β)) = 0 := by
    apply Complex.ofReal_injective; simpa [α, β] using h01
  have hnorm_pos : 0 < twoTapNorm a₁ b₁ := by rw [twoTapNorm_def, Real.sqrt_pos]; positivity
  have hnorm_sq : twoTapNorm a₁ b₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hunit : α ^ 2 + β ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self (by positivity)]
  have hfact : -(β / γ) * (1 - (1 - α * β) / γ ^ 2) = 0 := by
    rw [show -(β / γ) * (1 - (1 - α * β) / γ ^ 2) =
        -((1 - (γ⁻¹ * α * (γ⁻¹ * α) + γ⁻¹ * β * (γ⁻¹ * β))) * (γ⁻¹ * β)) +
          -(γ⁻¹ * β * (γ⁻¹ * α) * (γ⁻¹ * β)) - (γ⁻¹ ^ 3 * β) * (α ^ 2 + β ^ 2 - 1) by ring,
      h01_real, hunit]
    ring
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  have hγ_sq : 2 ≤ γ ^ 2 := by
    simpa [Real.sq_sqrt zero_le_two] using sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hγ
  have h2ab : -(1 / 2 : ℝ) ≤ α * β := by nlinarith [sq_nonneg (α + β), hunit]
  have hfrac : (1 - α * β) / γ ^ 2 < 1 := by rw [div_lt_one (by positivity)]; linarith
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (div_ne_zero hb hnorm_pos.ne') hγ_pos.ne'))
    (sub_pos.mpr hfrac).ne' hfact

/-- Unitary block-encoding of $(1/\gamma)\,\mathcal{U}_1$ for nonzero filter norm and any
$\gamma \ge \sqrt{2}$. -/
theorem rescaledBlockU1_mem_unitaryGroup {a₁ b₁ γ : ℝ} (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (hγ : Real.sqrt 2 ≤ γ) :
    asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁) ∈
      Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ :=
  asymmetricHalmosDilation_mem_unitaryGroup
    (rescaledU1_posSemidef hp₁ hγ).1 (rescaledU1_posSemidef hp₁ hγ).2

/-- Canonical block-encoding bridge for $\mathcal{U}_1$: for nonzero filter norm and
$\gamma \ge \sqrt{2}$, the reindexed asymmetric Halmos dilation of $\gamma^{-1}\mathcal{U}_1$
forms a $(\gamma, 0)$-unitary block encoding of $\mathcal{U}_1$. -/
theorem rescaledBlockU1_isUnitaryBlockEncoding {a₁ b₁ γ : ℝ} (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (hγ : Real.sqrt 2 ≤ γ) :
    QuantumInformation.IsUnitaryBlockEncoding
      ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁)).reindex
        (sumEquivProdFinTwo (Fin 4)) (sumEquivProdFinTwo (Fin 4)))
      (0 : Fin 2) (cascadeMatrixU1 a₁ b₁) γ :=
  isUnitaryBlockEncoding_asymmetricHalmosDilation
    (lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ)
    (rescaledU1_posSemidef hp₁ hγ).1 (rescaledU1_posSemidef hp₁ hγ).2

/-- Exact row-3 and row-4 verification of $\mathcal{U}_2 \mathcal{U}_1$
(`\eqref{cascaded-unitaries-eqv}`) whenever both filter norms are nonzero, with nonzero denominator
`twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂`. -/
theorem cascadeProduct_thirdRow {a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    let den : ℂ := ((twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂ : ℝ) : ℂ)
    let M := cascadeMatrixU2 a₂ b₂ * cascadeMatrixU1 a₁ b₁
    den ≠ 0 ∧
    M 2 0 = ((b₁ * b₂ : ℝ) : ℂ) / den ∧
    M 2 1 = ((a₁ * b₂ + b₁ * a₂ : ℝ) : ℂ) / den ∧
    M 2 2 = ((a₁ * a₂ : ℝ) : ℂ) / den ∧
    M 2 3 = 0 ∧
    M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 1 := by
  have h1 : twoTapNorm a₁ b₁ ≠ 0 := by
    rw [twoTapNorm_def, Real.sqrt_ne_zero (by positivity)]
    exact hp₁
  have h2 : twoTapNorm a₂ b₂ ≠ 0 := by
    rw [twoTapNorm_def, Real.sqrt_ne_zero (by positivity)]
    exact hp₂
  dsimp only
  simp only [Matrix.mul_apply, Fin.sum_univ_four, cascadeMatrixU2, cascadeMatrixU1,
    Matrix.of_apply]
  exact ⟨Complex.ofReal_ne_zero.mpr (mul_ne_zero h1 h2), by push_cast; ring, by push_cast; ring,
    by push_cast; ring, by simp, by simp, by simp, by simp, by simp⟩

/-- Exact row-3 and row-4 entries of the lower-right adjoint factor
$\mathcal{U}_2 \mathcal{U}_1^\dagger$ occurring in `asymmetricCascadeProduct_block` whenever both
filter norms are nonzero, with nonzero denominator `twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂`. -/
theorem rescaledCascadeProduct_lowerRight_thirdRow {a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    let den : ℂ := ((twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂ : ℝ) : ℂ)
    let M := cascadeMatrixU2 a₂ b₂ * (cascadeMatrixU1 a₁ b₁)ᴴ
    den ≠ 0 ∧
    M 2 0 = ((b₁ * a₂ : ℝ) : ℂ) / den ∧
    M 2 1 = ((a₁ * b₂ : ℝ) : ℂ) / den ∧
    M 2 2 = ((a₁ * a₂ + b₁ * b₂ : ℝ) : ℂ) / den ∧
    M 2 3 = 0 ∧
    M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 ∧ M 3 3 = 1 := by
  have h1 : twoTapNorm a₁ b₁ ≠ 0 := by
    rw [twoTapNorm_def, Real.sqrt_ne_zero (by positivity)]
    exact hp₁
  have h2 : twoTapNorm a₂ b₂ ≠ 0 := by
    rw [twoTapNorm_def, Real.sqrt_ne_zero (by positivity)]
    exact hp₂
  dsimp only
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, cascadeMatrixU2,
    cascadeMatrixU1, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, map_zero]
  exact ⟨Complex.ofReal_ne_zero.mpr (mul_ne_zero h1 h2), by push_cast; ring, by push_cast; ring,
    by push_cast; ring, by simp, by simp, by simp, by simp, by simp⟩

/-- Unscaled lower-right block discrepancy (`FIR_on_QC.tex:348–364`): whenever $b_1 \ne 0$ and
$b_2 \ne 0$, the $(2, 2)$ entry of the adjoint product $\mathcal{U}_2 \mathcal{U}_1^\dagger$
differs from that of $\mathcal{U}_2 \mathcal{U}_1$. -/
theorem cascadeProduct_lowerRight_not_realize {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (cascadeMatrixU2 a₂ b₂ * (cascadeMatrixU1 a₁ b₁)ᴴ) 2 2 ≠
      (cascadeMatrixU2 a₂ b₂ * cascadeMatrixU1 a₁ b₁) 2 2 := by
  have hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
  have hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0 := by positivity
  rcases cascadeProduct_thirdRow hp₁ hp₂ with ⟨hden, -, -, hUL, -⟩
  rcases rescaledCascadeProduct_lowerRight_thirdRow hp₁ hp₂ with ⟨-, -, -, hLR, -⟩
  rw [hLR, hUL]
  intro heq
  have hdiff : ((b₁ * b₂ : ℝ) : ℂ) /
      ((twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂ : ℝ) : ℂ) = 0 := by
    push_cast at heq ⊢
    linear_combination heq
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hb₁ hb₂)) hden hdiff

/-- Whenever $b_1 \ne 0$, $b_2 \ne 0$, and $\gamma \ne 0$, the $(2, 2)$ entry of the lower-right
block of $(Z \otimes \mathcal{U}_2)\, U_1$ differs from that of the upper-left block, refuting
`FIR_on_QC.tex:350, 364`. -/
theorem asymmetricCascadeProduct_lowerRight_not_realize {a₁ b₁ a₂ b₂ γ : ℝ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hγ : γ ≠ 0) :
    let U₁ := asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁)
    let U₂ : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
      Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂))
    (U₂ * U₁) (Sum.inr 2) (Sum.inr 2) ≠ (U₂ * U₁) (Sum.inl 2) (Sum.inl 2) := by
  dsimp only
  rw [asymmetricCascadeProduct_block]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_smul,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply,
    smul_eq_mul]
  intro heq
  exact cascadeProduct_lowerRight_not_realize hb₁ hb₂
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hγ)) heq)

/-- Ancilla-extended 3-qubit cascade input state (`FIR_on_QC.tex:283–296`):
$|X_n\rangle = |0\rangle \otimes [x_{n-2}, x_{n-1}, x_n, \eta_n]^T \in \mathbb{C}^8$. -/
noncomputable def cascadeInputState (x : ℕ → ℂ) (n : ℕ) : EuclideanSpace ℂ (Fin 4 ⊕ Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ⊕ Fin 4 ↦
    match k with
    | Sum.inl i => (encodeSignalState x 3 2 n).ofLp i
    | Sum.inr _ => 0

/-- Left-block coordinate evaluation of `cascadeInputState`. -/
@[simp]
lemma cascadeInputState_apply_inl (x : ℕ → ℂ) (n : ℕ) (i : Fin 4) :
    (cascadeInputState x n).ofLp (Sum.inl i) = (encodeSignalState x 3 2 n).ofLp i := rfl

/-- Right-block coordinate evaluation of `cascadeInputState`. -/
@[simp]
lemma cascadeInputState_apply_inr (x : ℕ → ℂ) (n : ℕ) (i : Fin 4) :
    (cascadeInputState x n).ofLp (Sum.inr i) = 0 := rfl

/-- Canonical bridge identifying `cascadeInputState` with `QuantumInformation.ancillaLiftVec`
under `sumEquivProdFinTwo (Fin 4)`. -/
theorem cascadeInputState_eq_ancillaLiftVec (x : ℕ → ℂ) (n : ℕ) (k : Fin 2 × Fin 4) :
    (cascadeInputState x n).ofLp ((sumEquivProdFinTwo (Fin 4)).symm k) =
      QuantumInformation.ancillaLiftVec (0 : Fin 2) (encodeSignalState x 3 2 n).ofLp k := by
  rcases k with ⟨a, i⟩
  fin_cases a <;> simp

/-- Exact unit-norm characterization for `cascadeInputState`: $|X_n\rangle \in \mathbb{C}^8$ is
normalized if and only if $\sum_{i=0}^{2} \|x_{n-i}\|^2 \le 1$. -/
theorem isNormalizedState_cascadeInputState_iff (x : ℕ → ℂ) (n : ℕ) :
    QuantumInformation.IsNormalizedState (cascadeInputState x n) ↔
      signalWindowNormSq x 3 n ≤ 1 := by
  rw [← isNormalizedState_encodeSignalState_iff (m := 2) (by norm_num)]
  rw [QuantumInformation.isNormalizedState_iff, QuantumInformation.isNormalizedState_iff,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin 4 ⊕ Fin 4, ‖(cascadeInputState x n).ofLp k‖ ^ 2 =
      ∑ i : Fin 4, ‖(encodeSignalState x 3 2 n).ofLp i‖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp
  rw [hsum]
  rfl

/-- If $\sum_{i=0}^{2} \|x_{n-i}\|^2 \le 1$, then `cascadeInputState x n` is normalized. -/
theorem isNormalizedState_cascadeInputState {x : ℕ → ℂ} {n : ℕ}
    (hnorm : signalWindowNormSq x 3 n ≤ 1) :
    QuantumInformation.IsNormalizedState (cascadeInputState x n) :=
  (isNormalizedState_cascadeInputState_iff x n).mpr hnorm

/-- Output amplitude of the cascaded operator (`\eqref{cascaded-filter-result}`) at
coordinate `Sum.inl 2`, for nonzero filter norms, $\gamma \ge \sqrt{2}$, normalized signal window,
and causal time $n \ge 2$, together with input state normalization, $\gamma > 0$, and causal tap
bounds ($i \le n$). -/
theorem cascadeOutputState_third_entry {a₁ b₁ a₂ b₂ γ : ℝ}
    (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    (R₁ R₂ B₂₂ : Matrix (Fin 4) (Fin 4) ℂ) {x : ℕ → ℂ} {n : ℕ}
    (hnorm : signalWindowNormSq x 3 n ≤ 1) (hn : 2 ≤ n) :
    let U₁ : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
      Matrix.fromBlocks (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁) R₁ R₂ B₂₂
    let U₂ : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
      Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂))
    0 < γ ∧ QuantumInformation.IsNormalizedState (cascadeInputState x n) ∧ (∀ i < 3, i ≤ n) ∧
      ((U₂ * U₁).mulVec (cascadeInputState x n).ofLp) (Sum.inl 2) =
        ((1 / γ : ℝ) : ℂ) *
          ((((a₁ * a₂ : ℝ) : ℂ) * x n + ((a₁ * b₂ + b₁ * a₂ : ℝ) : ℂ) * x (n - 1) +
            ((b₁ * b₂ : ℝ) : ℂ) * x (n - 2)) /
            ((twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂ : ℝ) : ℂ)) := by
  refine ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ,
    isNormalizedState_cascadeInputState hnorm, fun i hi ↦ by omega, ?_⟩
  dsimp only
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, mul_zero, Finset.sum_const_zero, add_zero, Matrix.mul_smul,
    Matrix.zero_mul, Fin.sum_univ_four, cascadeInputState_apply_inl, cascadeInputState_apply_inr]
  have he0 : (encodeSignalState x 3 2 n).ofLp 0 = x (n - 2) :=
    encodeSignalState_apply_tap x 3 2 n (by simp)
  have he1 : (encodeSignalState x 3 2 n).ofLp 1 = x (n - 1) :=
    encodeSignalState_apply_tap x 3 2 n (by simp)
  have he2 : (encodeSignalState x 3 2 n).ofLp 2 = x n :=
    encodeSignalState_apply_tap x 3 2 n (by simp)
  rcases cascadeProduct_thirdRow hp₁ hp₂ with ⟨-, h0, h1, h2, h3, -⟩
  simp only [Matrix.smul_apply, smul_eq_mul, he0, he1, he2, h0, h1, h2, h3, mul_zero]
  ring

/-- Repaired 3-qubit quantum cascade output state
$|Y_n\rangle = (Z \otimes \mathcal{U}_2) U_1 |X_n\rangle \in \mathbb{C}^8$
over `Fin 4 ⊕ Fin 4`. -/
noncomputable def rescaledCascadeOutputState (a₁ b₁ a₂ b₂ γ : ℝ) (x : ℕ → ℂ) (n : ℕ) :
    EuclideanSpace ℂ (Fin 4 ⊕ Fin 4) :=
  WithLp.toLp 2 ((Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂)) *
    asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁)).mulVec
    (cascadeInputState x n).ofLp)

/-- Definitional unfolding of `rescaledCascadeOutputState`. -/
lemma rescaledCascadeOutputState_def (a₁ b₁ a₂ b₂ γ : ℝ) (x : ℕ → ℂ) (n : ℕ) :
    rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n =
      WithLp.toLp 2
        (((Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂))) *
          asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁)).mulVec
          (cascadeInputState x n).ofLp) := rfl

/-- Unitarity preserves state normalization for `rescaledCascadeOutputState` whenever both
filter norms are nonzero, $\gamma \ge \sqrt{2}$, and the 3-tap signal window is normalized. -/
theorem isNormalizedState_rescaledCascadeOutputState {a₁ b₁ a₂ b₂ γ : ℝ} {x : ℕ → ℂ} {n : ℕ}
    (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hpos : a₂ ^ 2 + b₂ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    (hnorm : signalWindowNormSq x 3 n ≤ 1) :
    QuantumInformation.IsNormalizedState (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) := by
  let U : Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ :=
    ⟨Matrix.fromBlocks (cascadeMatrixU2 a₂ b₂) 0 0 (-(cascadeMatrixU2 a₂ b₂)) *
      asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 a₁ b₁),
      Submonoid.mul_mem _ (cascadeBlockU2_mem_unitaryGroup hpos)
        (rescaledBlockU1_mem_unitaryGroup hp₁ hγ)⟩
  exact isNormalizedState_unitary_mulVec U (isNormalizedState_cascadeInputState hnorm)

/-- Output amplitude of `rescaledCascadeOutputState` at coordinate `Sum.inl 2` for nonzero filter
norms, $\gamma \ge \sqrt{2}$, normalized 3-tap signal window, and causal time $n \ge 2$, together
with output state normalization and causal tap bounds ($i \le n$). -/
theorem rescaledCascadeOutputState_third_entry {a₁ b₁ a₂ b₂ γ : ℝ}
    (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    {x : ℕ → ℂ} {n : ℕ} (hnorm : signalWindowNormSq x 3 n ≤ 1) (hn : 2 ≤ n) :
    QuantumInformation.IsNormalizedState (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) ∧
      (∀ i < 3, i ≤ n) ∧
      (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2) =
        ((1 / γ : ℝ) : ℂ) *
          ((((a₁ * a₂ : ℝ) : ℂ) * x n + ((a₁ * b₂ + b₁ * a₂ : ℝ) : ℂ) * x (n - 1) +
            ((b₁ * b₂ : ℝ) : ℂ) * x (n - 2)) /
            ((twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂ : ℝ) : ℂ)) := by
  refine ⟨isNormalizedState_rescaledCascadeOutputState hp₁ hp₂ hγ hnorm,
    fun i hi ↦ by omega, ?_⟩
  rw [rescaledCascadeOutputState_def, asymmetricHalmosDilation_def]
  exact (cascadeOutputState_third_entry hp₁ hp₂ hγ _ _ _ hnorm hn).2.2.2

private lemma expectationValue_reindex_basisProjector {m n : ℕ} (k : Fin m ⊕ Fin n)
    (ψ : EuclideanSpace ℂ (Fin m ⊕ Fin n)) :
    let e := finSumFinEquiv (m := m) (n := n)
    QuantumInformation.expectationValue
        (Matrix.toEuclideanLin (Matrix.reindex e.symm e.symm (basisProjector (e k)))) ψ =
      ‖ψ.ofLp k‖ ^ 2 := by
  dsimp only
  set e := finSumFinEquiv (m := m) (n := n)
  have hproj : Matrix.reindex e.symm e.symm (basisProjector (e k)) = basisProjector k := by
    ext i j
    simp [Matrix.reindex_apply, basisProjector_apply]
  rw [hproj]
  exact expectationValue_basisProjector k ψ

/-- Projective $\Pi_3$-measurement expectation (`\eqref{cascaded-filter-result}`) on
`rescaledCascadeOutputState` for nonzero filter norms, $\gamma \ge \sqrt{2}$, normalized 3-tap
signal window, and causal time $n \ge 2$. -/
theorem rescaledCascade_measurementExpectation {a₁ b₁ a₂ b₂ γ : ℝ}
    (hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0) (hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) (hγ : Real.sqrt 2 ≤ γ)
    {x : ℕ → ℂ} {n : ℕ} (hnorm : signalWindowNormSq x 3 n ≤ 1) (hn : 2 ≤ n) :
    let e := finSumFinEquiv (m := 4) (n := 4)
    let proj := Matrix.reindex e.symm e.symm (basisProjector (e (Sum.inl (2 : Fin 4))))
    QuantumInformation.expectationValue (Matrix.toEuclideanLin proj)
        (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) =
      ‖(((a₁ * a₂ : ℝ) : ℂ) * x n + ((a₁ * b₂ + b₁ * a₂ : ℝ) : ℂ) * x (n - 1) +
          ((b₁ * b₂ : ℝ) : ℂ) * x (n - 2)) /
          ((γ * twoTapNorm a₁ b₁ * twoTapNorm a₂ b₂ : ℝ) : ℂ)‖ ^ 2 := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  dsimp only
  rw [expectationValue_reindex_basisProjector (Sum.inl (2 : Fin 4)),
    (rescaledCascadeOutputState_third_entry hp₁ hp₂ hγ hnorm hn).2.2]
  congr 2
  push_cast
  field_simp [hγ_pos.ne']

/-- Tap coefficients $p_0 = -1/4$, $p_1 = 1/2$, $p_2 = -1/4$ of the 3-tap symmetric high-pass
filter (`FIR_on_QC.tex:376–378`). -/
noncomputable def highPassCoeffs : ℕ → ℂ :=
  fun i ↦ match i with | 0 => -1 / 4 | 1 => 1 / 2 | 2 => -1 / 4 | _ => 0

/-- 3-tap symmetric high-pass filter instantiation (`FIR_on_QC.tex:376–378`). -/
theorem highPassFilter3Tap_realization (x : ℕ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    twoTapFir (1 / 2 : ℂ) (-1 / 2 : ℂ) (twoTapFir (-1 / 2 : ℂ) (1 / 2 : ℂ) x) n =
      (-1 / 4 : ℂ) * x n + (1 / 2 : ℂ) * x (n - 1) + (-1 / 4 : ℂ) * x (n - 2) := by
  have h := cascadedClassicalFir (-1 / 2 : ℂ) (1 / 2 : ℂ) (1 / 2 : ℂ) (-1 / 2 : ℂ) x hn
  norm_num at h ⊢; exact h

/-- Equivalence between the cascaded 2-tap realization and `classicalFirOutput highPassCoeffs`
for the 3-tap symmetric high-pass filter (`FIR_on_QC.tex:376–378`). -/
theorem highPassFilter3Tap_eq_classicalFirOutput (x : ℕ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    twoTapFir (1 / 2 : ℂ) (-1 / 2 : ℂ) (twoTapFir (-1 / 2 : ℂ) (1 / 2 : ℂ) x) n =
      classicalFirOutput highPassCoeffs x 3 n := by
  rw [highPassFilter3Tap_realization x hn, classicalFirOutput_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [highPassCoeffs, Nat.sub_zero]

/-- DC rejection of the 3-tap symmetric high-pass filter (`FIR_on_QC.tex:376–378`): any constant
signal $x[k] = c$ is annihilated for all $n \ge 2$. -/
theorem highPassFilter3Tap_dc_zero (c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    classicalFirOutput highPassCoeffs (fun _ ↦ c) 3 n = 0 := by
  rw [← highPassFilter3Tap_eq_classicalFirOutput (fun _ ↦ c) hn,
    highPassFilter3Tap_realization _ hn]
  ring

/-- Nyquist frequency response of the 3-tap symmetric high-pass filter (`FIR_on_QC.tex:376–378`):
the alternating Nyquist sequence $x[k] = (-1)^k$ is passed with unity gain and sign inversion
$-(-1)^n$ for all $n \ge 2$. -/
theorem highPassFilter3Tap_nyquist {n : ℕ} (hn : 2 ≤ n) :
    classicalFirOutput highPassCoeffs (fun k ↦ (-1 : ℂ) ^ k) 3 n = -((-1 : ℂ) ^ n) := by
  rw [← highPassFilter3Tap_eq_classicalFirOutput (fun k ↦ (-1 : ℂ) ^ k) hn,
    highPassFilter3Tap_realization _ hn]
  have hn1 : n = (n - 1) + 1 := by omega
  have hn2 : n = (n - 2) + 2 := by omega
  have h1 : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
    conv_rhs => rw [hn1, pow_succ]
    ring
  have h2 : (-1 : ℂ) ^ (n - 2) = (-1 : ℂ) ^ n := by
    conv_rhs => rw [hn2, pow_add]
    norm_num
  rw [h1, h2]
  ring

/-- Complete quantum unitary and measurement realization of the 3-tap symmetric high-pass filter
(`FIR_on_QC.tex:376–378`) for any $\gamma \ge \sqrt{2}$, normalized 3-tap window, and $n \ge 2$. -/
theorem highPassFilter3Tap_quantum_measurement {x : ℕ → ℂ} {n : ℕ} {γ : ℝ}
    (hγ : Real.sqrt 2 ≤ γ) (hnorm : signalWindowNormSq x 3 n ≤ 1) (hn : 2 ≤ n) :
    let U₁ := asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • cascadeMatrixU1 (-1 / 2) (1 / 2))
    let U₂ : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
      Matrix.fromBlocks (cascadeMatrixU2 (1 / 2) (-1 / 2)) 0 0
        (-(cascadeMatrixU2 (1 / 2) (-1 / 2)))
    let e := finSumFinEquiv (m := 4) (n := 4)
    let proj := Matrix.reindex e.symm e.symm (basisProjector (e (Sum.inl (2 : Fin 4))))
    U₁ ∈ Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ ∧
    U₂ ∈ Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ ∧
    QuantumInformation.expectationValue (Matrix.toEuclideanLin proj)
        (rescaledCascadeOutputState (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) γ x n) =
      (2 / γ) ^ 2 *
        ‖(-1 / 4 : ℂ) * x n + (1 / 2 : ℂ) * x (n - 1) + (-1 / 4 : ℂ) * x (n - 2)‖ ^ 2 := by
  refine ⟨rescaledBlockU1_mem_unitaryGroup (by norm_num) hγ,
    cascadeBlockU2_mem_unitaryGroup (by norm_num), ?_⟩
  rw [rescaledCascade_measurementExpectation (by norm_num) (by norm_num) hγ hnorm hn]
  have hn1 : twoTapNorm (-1 / 2) (1 / 2) = Real.sqrt (1 / 2) := by rw [twoTapNorm_def]; norm_num
  have hn2 : twoTapNorm (1 / 2) (-1 / 2) = Real.sqrt (1 / 2) := by rw [twoTapNorm_def]; norm_num
  have hden : γ * twoTapNorm (-1 / 2) (1 / 2) * twoTapNorm (1 / 2) (-1 / 2) = γ / 2 := by
    rw [hn1, hn2, mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  rw [hden]
  have hnum : (((-1 / 2 * (1 / 2) : ℝ) : ℂ) * x n +
      ((-1 / 2 * (-1 / 2) + 1 / 2 * (1 / 2) : ℝ) : ℂ) * x (n - 1) +
      ((1 / 2 * (-1 / 2) : ℝ) : ℂ) * x (n - 2)) / ((γ / 2 : ℝ) : ℂ) =
      ((2 / γ : ℝ) : ℂ) *
        ((-1 / 4 : ℂ) * x n + (1 / 2 : ℂ) * x (n - 1) + (-1 / 4 : ℂ) * x (n - 2)) := by
    push_cast; ring
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hγ
  rw [hnum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Unconditional non-degenerate joint-hypothesis witness: for real taps $a_1 = -1/2$,
$b_1 = 1/2$, $a_2 = 1/2$, $b_2 = -1/2$, rescaling factor $\gamma = 2 \ge \sqrt{2}$, time index
$n = 4$, and alternating signal $x_k = (-1)^k / 4$, all cascade hypotheses hold simultaneously
with normalized output state, strictly nonzero output amplitude at `Sum.inl 2`, and strictly
positive $\Pi_3$-measurement expectation. -/
theorem filterCascade_nonvacuity_witness :
    let a₁ : ℝ := -1 / 2
    let b₁ : ℝ := 1 / 2
    let a₂ : ℝ := 1 / 2
    let b₂ : ℝ := -1 / 2
    let γ : ℝ := 2
    let n : ℕ := 4
    let x : ℕ → ℂ := fun k ↦ ((-1 : ℂ) ^ k) / 4
    let e := finSumFinEquiv (m := 4) (n := 4)
    let proj := Matrix.reindex e.symm e.symm (basisProjector (e (Sum.inl (2 : Fin 4))))
    a₁ ^ 2 + b₁ ^ 2 ≠ 0 ∧
      a₂ ^ 2 + b₂ ^ 2 ≠ 0 ∧
      Real.sqrt 2 ≤ γ ∧
      signalWindowNormSq x 3 n ≤ 1 ∧
      2 ≤ n ∧
      QuantumInformation.IsNormalizedState (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) ∧
      (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2) ≠ 0 ∧
      0 < QuantumInformation.expectationValue (Matrix.toEuclideanLin proj)
        (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) := by
  intro a₁ b₁ a₂ b₂ γ n x e proj
  have hp₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by norm_num [a₁, b₁]
  have hp₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0 := by norm_num [a₂, b₂]
  have hγ : Real.sqrt 2 ≤ γ := by rw [Real.sqrt_le_iff]; norm_num [γ]
  have hn : 2 ≤ n := by omega
  have hnorm : signalWindowNormSq x 3 n ≤ 1 := by
    rw [signalWindowNormSq_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [x, n, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_ofNat]
    norm_num
  have hstate :
      QuantumInformation.IsNormalizedState (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) :=
    isNormalizedState_rescaledCascadeOutputState hp₁ hp₂ hγ hnorm
  have hmeas :
      QuantumInformation.expectationValue (Matrix.toEuclideanLin proj)
          (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) =
        (2 / γ) ^ 2 *
          ‖(-1 / 4 : ℂ) * x n + (1 / 2 : ℂ) * x (n - 1) + (-1 / 4 : ℂ) * x (n - 2)‖ ^ 2 :=
    (highPassFilter3Tap_quantum_measurement hγ hnorm hn).2.2
  have hlin : (-1 / 4 : ℂ) * x n + (1 / 2 : ℂ) * x (n - 1) + (-1 / 4 : ℂ) * x (n - 2) =
      (-1 / 4 : ℂ) := by
    simp only [x, n]
    norm_num
  have hexp_pos :
      0 < QuantumInformation.expectationValue (Matrix.toEuclideanLin proj)
        (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) := by
    rw [hmeas, hlin]
    norm_num [γ]
  have hamp_ne : (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2) ≠ 0 := by
    intro hzero
    have hsq :
        QuantumInformation.expectationValue (Matrix.toEuclideanLin proj)
            (rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n) =
          ‖(rescaledCascadeOutputState a₁ b₁ a₂ b₂ γ x n).ofLp (Sum.inl 2)‖ ^ 2 :=
      expectationValue_reindex_basisProjector (Sum.inl (2 : Fin 4)) _
    rw [hsq, hzero, norm_zero, zero_pow two_ne_zero] at hexp_pos
    exact lt_irrefl 0 hexp_pos
  exact ⟨hp₁, hp₂, hγ, hnorm, hn, hstate, hamp_ne, hexp_pos⟩

end Papers.arxiv_2501_10166
