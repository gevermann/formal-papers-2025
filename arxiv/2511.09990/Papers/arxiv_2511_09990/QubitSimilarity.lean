module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 3 Qubit Dyson Similarity Transformation

Formalizes Section 3 finite-dimensional pseudo-Hermiticity, Dyson similarity, and the
$\mathcal{PT}$-symmetric qubit Hamiltonian $\mathcal{H}_S^{\mathrm{NH}}$ of Duttatreya, Mohanty,
and Dey (*Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric
Environment*, `arXiv:2511.09990v1`), under standard Lean axioms.

## Main Definitions

* `sigmaX`, `sigmaY`, `sigmaZ`, `sigmaPlus`, `sigmaMinus`: Pauli and fermionic ladder matrices.
* `qubitNHGen`, `qubitNHGenLiteral`, `qubitNH`: Eq. (5) qubit Hamiltonians.
* `qubitE1`, `qubitTheta`, `etaSystem`: $E_1 = \sqrt{1 - \alpha_S^2}$,
  $\vartheta = \frac{1}{2}\mathrm{artanh}(\alpha_S)$, and $\eta_S = \exp(\vartheta \sigma_y)$.

## Main Results

* `pseudoHermitian_metric_posDef`, `pseudoHermitian_metric_intertwine`,
  `eigenvalue_similarity_iff`, `eigenvalue_im_eq_zero_of_isHermitian_similarity`:
  general Dyson similarity and metric-operator theory.
* `qubitNHGen_eq_qubitNH`, `exists_qubitNHGenLiteral_ne` (Eq. (5) typographical note).
* `qubitNH_charpoly`, `qubitNH_eigenvalue_iff`, `qubitNH_eigenvalue_eq_pos_or_neg`,
  `qubitNH_real_spectrum_iff`.
* `exp_smul_sigmaY`, `etaSystem_conj_qubitNH`, `etaSystem_metric` (Eq. (6)).
* `not_exists_conj_qubitNH_exceptional`, `not_exists_isHermitian_similarity_exceptional`
  (Eq. (6) exceptional-point domain note).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open Matrix Complex
open scoped ComplexOrder ComplexConjugate

/-! ### Canonical Pauli Matrices and Ladder Operators -/

/-- The Pauli-$x$ matrix `σ_x = !![0, 1; 1, 0]` via `TauCeti.pauli`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Unapplied definitional equality for `sigmaX`. -/
theorem sigmaX_def : sigmaX = TauCeti.pauli ![1, 0, 0] := by rfl

/-- Entrywise evaluation of `sigmaX`. -/
@[simp] theorem sigmaX_apply (i j : Fin 2) : sigmaX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaX_def, TauCeti.pauli_apply]

/-- The Pauli-$y$ matrix `σ_y = !![0, -i; i, 0]` via `TauCeti.pauli`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Unapplied definitional equality for `sigmaY`. -/
theorem sigmaY_def : sigmaY = TauCeti.pauli ![0, 1, 0] := by rfl

/-- Entrywise evaluation of `sigmaY`. -/
@[simp] theorem sigmaY_apply (i j : Fin 2) :
    sigmaY i j =
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaY_def, TauCeti.pauli_apply]

/-- The Pauli-$z$ matrix `σ_z = !![1, 0; 0, -1]` via `TauCeti.pauli`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Unapplied definitional equality for `sigmaZ`. -/
theorem sigmaZ_def : sigmaZ = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Entrywise evaluation of `sigmaZ`. -/
@[simp] theorem sigmaZ_apply (i j : Fin 2) :
    sigmaZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_def, TauCeti.pauli_apply]

/-- The fermionic raising operator `σ_+ = !![0, 1; 0, 0]`. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Unapplied definitional equality for `sigmaPlus`. -/
theorem sigmaPlus_def :
    sigmaPlus = Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) := by rfl

/-- Entrywise evaluation of `sigmaPlus`. -/
@[simp] theorem sigmaPlus_apply (i j : Fin 2) :
    sigmaPlus i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- The fermionic lowering operator `σ_- = !![0, 0; 1, 0]`. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Unapplied definitional equality for `sigmaMinus`. -/
theorem sigmaMinus_def :
    sigmaMinus = Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℂ) else 0) := by rfl

/-- Entrywise evaluation of `sigmaMinus`. -/
@[simp] theorem sigmaMinus_apply (i j : Fin 2) :
    sigmaMinus i j = if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- `sigmaX` is Hermitian. -/
theorem sigmaX_isHermitian : sigmaX.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]

/-- `sigmaY` is Hermitian. -/
theorem sigmaY_isHermitian : sigmaY.IsHermitian := TauCeti.isHermitian_pauli ![0, 1, 0]

/-- `sigmaZ` is Hermitian. -/
theorem sigmaZ_isHermitian : sigmaZ.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]

/-- Conjugate transpose `σ_+ᴴ = σ_-`. -/
@[simp] theorem sigmaPlus_conjTranspose : sigmaPlusᴴ = sigmaMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugate transpose `σ_-ᴴ = σ_+`. -/
@[simp] theorem sigmaMinus_conjTranspose : sigmaMinusᴴ = sigmaPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `sigmaX` is traceless. -/
@[simp] theorem sigmaX_trace : sigmaX.trace = 0 := TauCeti.trace_pauli ![1, 0, 0]

/-- `sigmaY` is traceless. -/
@[simp] theorem sigmaY_trace : sigmaY.trace = 0 := TauCeti.trace_pauli ![0, 1, 0]

/-- `sigmaZ` is traceless. -/
@[simp] theorem sigmaZ_trace : sigmaZ.trace = 0 := TauCeti.trace_pauli ![0, 0, 1]

/-- Product `σ_x * σ_x = 1`. -/
theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  rw [sigmaX_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

/-- Square `σ_x ^ 2 = 1`. -/
theorem sigmaX_sq : sigmaX ^ 2 = 1 := by rw [sq, sigmaX_mul_self]

/-- Product `σ_y * σ_y = 1`. -/
theorem sigmaY_mul_self : sigmaY * sigmaY = 1 := by
  rw [sigmaY_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

/-- Square `σ_y ^ 2 = 1`. -/
theorem sigmaY_sq : sigmaY ^ 2 = 1 := by rw [sq, sigmaY_mul_self]

/-- Product `σ_z * σ_z = 1`. -/
theorem sigmaZ_mul_self : sigmaZ * sigmaZ = 1 := by
  rw [sigmaZ_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

/-- Square `σ_z ^ 2 = 1`. -/
theorem sigmaZ_sq : sigmaZ ^ 2 = 1 := by rw [sq, sigmaZ_mul_self]

/-- Product `σ_x * σ_y = i σ_z`. -/
theorem sigmaX_mul_sigmaY : sigmaX * sigmaY = Complex.I • sigmaZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Product `σ_y * σ_x = -i σ_z`. -/
theorem sigmaY_mul_sigmaX : sigmaY * sigmaX = (-Complex.I) • sigmaZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Product `σ_y * σ_z = i σ_x`. -/
theorem sigmaY_mul_sigmaZ : sigmaY * sigmaZ = Complex.I • sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Product `σ_z * σ_y = -i σ_x`. -/
theorem sigmaZ_mul_sigmaY : sigmaZ * sigmaY = (-Complex.I) • sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Product `σ_z * σ_x = i σ_y`. -/
theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = Complex.I • sigmaY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Product `σ_x * σ_z = -i σ_y`. -/
theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = (-Complex.I) • sigmaY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `σ_+ + σ_- = σ_x`. -/
theorem sigmaPlus_add_sigmaMinus : sigmaPlus + sigmaMinus = sigmaX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `σ_+ * σ_-` is the upper-left rank-1 projector. -/
theorem sigmaPlus_mul_sigmaMinus :
    sigmaPlus * sigmaMinus = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `σ_- * σ_+` is the lower-right rank-1 projector. -/
theorem sigmaMinus_mul_sigmaPlus :
    sigmaMinus * sigmaPlus = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `σ_+ * σ_- - σ_- * σ_+ = σ_z`. -/
theorem sigmaPlus_mul_sigmaMinus_sub :
    sigmaPlus * sigmaMinus - sigmaMinus * sigmaPlus = sigmaZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaPlus_mul_sigmaMinus, sigmaMinus_mul_sigmaPlus]

/-- `σ_+ * σ_- + σ_- * σ_+ = 1`. -/
theorem sigmaPlus_mul_sigmaMinus_add :
    sigmaPlus * sigmaMinus + sigmaMinus * sigmaPlus = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaPlus_mul_sigmaMinus, sigmaMinus_mul_sigmaPlus]

/-- Nilpotency `σ_+ * σ_+ = 0`. -/
theorem sigmaPlus_mul_self : sigmaPlus * sigmaPlus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Nilpotency `σ_- * σ_- = 0`. -/
theorem sigmaMinus_mul_self : sigmaMinus * sigmaMinus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-! ### General Pseudo-Hermiticity and Dyson Similarity -/

section PseudoHermitian

/-- Every eigenvalue of a pseudo-Hermitian matrix with a positive-definite metric `G` is real. -/
theorem eigenvalue_im_eq_zero_of_metric_posDef {n : Type*} [Fintype n] {G H_NH : Matrix n n ℂ}
    (hG : G.PosDef) (hInt : H_NHᴴ * G = G * H_NH) {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (heig : H_NH *ᵥ v = μ • v) : μ.im = 0 := by
  have hne : star v ⬝ᵥ (G *ᵥ v) ≠ 0 := (hG.dotProduct_mulVec_pos hv).ne'
  have hLHS : star v ⬝ᵥ ((G * H_NH) *ᵥ v) = μ * (star v ⬝ᵥ (G *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hRHS : star v ⬝ᵥ ((H_NHᴴ * G) *ᵥ v) = star μ * (star v ⬝ᵥ (G *ᵥ v)) := by
    calc star v ⬝ᵥ ((H_NHᴴ * G) *ᵥ v) = star v ⬝ᵥ (H_NHᴴ *ᵥ (G *ᵥ v)) := by
          rw [Matrix.mulVec_mulVec]
      _ = (star v ᵥ* H_NHᴴ) ⬝ᵥ (G *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
      _ = star (H_NH *ᵥ v) ⬝ᵥ (G *ᵥ v) := by rw [← Matrix.star_mulVec]
      _ = star μ * (star v ⬝ᵥ (G *ᵥ v)) := by rw [heig, star_smul, smul_dotProduct, smul_eq_mul]
  have hconj : star μ = μ := mul_right_cancel₀ hne (by rw [← hRHS, hInt, hLHS])
  exact Complex.conj_eq_iff_im.mp hconj

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem matrix_inv_mul_of_isUnit {η : Matrix n n ℂ} (hη : IsUnit η) : η⁻¹ * η = 1 := by
  obtain ⟨u, rfl⟩ := hη; rw [← Matrix.coe_units_inv, Units.inv_mul]

private theorem matrix_mul_inv_of_isUnit {η : Matrix n n ℂ} (hη : IsUnit η) : η * η⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := hη; rw [← Matrix.coe_units_inv, Units.mul_inv]

/-- For an invertible similarity `η`, the Dyson metric `G = ηᴴ * η` is positive definite. -/
theorem pseudoHermitian_metric_posDef {η : Matrix n n ℂ} (hη : IsUnit η) : (ηᴴ * η).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self η (Matrix.mulVec_injective_of_isUnit hη)

/-- For an invertible similarity `η`, the Dyson metric `G = ηᴴ * η` is positive semidefinite. -/
theorem pseudoHermitian_metric_posSemidef {η : Matrix n n ℂ} (hη : IsUnit η) :
    (ηᴴ * η).PosSemidef :=
  (pseudoHermitian_metric_posDef hη).posSemidef

/-- If `η` is invertible and `H = η * H_NH * η⁻¹` is Hermitian, then `G = ηᴴ * η` satisfies the
pseudo-Hermiticity intertwining relation `H_NHᴴ * G = G * H_NH`. -/
theorem pseudoHermitian_metric_intertwine {η H_NH : Matrix n n ℂ} (hη : IsUnit η)
    (hH : (η * H_NH * η⁻¹).IsHermitian) : H_NHᴴ * (ηᴴ * η) = (ηᴴ * η) * H_NH := by
  have hinv : η⁻¹ * η = 1 := matrix_inv_mul_of_isUnit hη
  have h1 : ηᴴ * (η * H_NH * η⁻¹) * η = (ηᴴ * η) * H_NH := by
    calc ηᴴ * (η * H_NH * η⁻¹) * η
        = (ηᴴ * η) * H_NH * (η⁻¹ * η) := by simp only [Matrix.mul_assoc]
      _ = (ηᴴ * η) * H_NH := by rw [hinv, Matrix.mul_one]
  have h2 : ηᴴ * (η * H_NH * η⁻¹)ᴴ * η = H_NHᴴ * (ηᴴ * η) := by
    calc ηᴴ * (η * H_NH * η⁻¹)ᴴ * η = (ηᴴ * (η⁻¹)ᴴ) * H_NHᴴ * (ηᴴ * η) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (η⁻¹ * η)ᴴ * H_NHᴴ * (ηᴴ * η) := by rw [← Matrix.conjTranspose_mul]
      _ = H_NHᴴ * (ηᴴ * η) := by rw [hinv, Matrix.conjTranspose_one, Matrix.one_mul]
  rw [← h1, ← h2, hH.eq]

/-- For invertible `η`, `η * H_NH * η⁻¹` is Hermitian iff `G = ηᴴ * η` intertwines `H_NH`. -/
theorem isHermitian_similarity_iff_pseudoHermitian {η H_NH : Matrix n n ℂ} (hη : IsUnit η) :
    (η * H_NH * η⁻¹).IsHermitian ↔ H_NHᴴ * (ηᴴ * η) = (ηᴴ * η) * H_NH := by
  refine ⟨pseudoHermitian_metric_intertwine hη, fun hInt ↦ ?_⟩
  have hmul : η * η⁻¹ = 1 := matrix_mul_inv_of_isUnit hη
  rw [Matrix.IsHermitian]
  calc (η * H_NH * η⁻¹)ᴴ = (η⁻¹)ᴴ * H_NHᴴ * ηᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (η⁻¹)ᴴ * (H_NHᴴ * (ηᴴ * η)) * η⁻¹ := by simp only [Matrix.mul_assoc, hmul, Matrix.mul_one]
    _ = (η⁻¹)ᴴ * ((ηᴴ * η) * H_NH) * η⁻¹ := by rw [hInt]
    _ = ((η * η⁻¹)ᴴ * η) * H_NH * η⁻¹ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = η * H_NH * η⁻¹ := by rw [hmul, Matrix.conjTranspose_one, Matrix.one_mul]

/-- An invertible matrix `η` preserves non-vanishing of vectors. -/
theorem eigenvector_ne_zero_similarity_iff {η : Matrix n n ℂ} (hη : IsUnit η) (v : n → ℂ) :
    v ≠ 0 ↔ η *ᵥ v ≠ 0 :=
  ((Matrix.mulVec_injective_of_isUnit hη).ne_iff' (Matrix.mulVec_zero η)).symm

/-- Eigenvectors of `H_NH` correspond via `v ↦ η *ᵥ v` to eigenvectors of `η * H_NH * η⁻¹`. -/
theorem eigenvalue_similarity_iff {η H_NH : Matrix n n ℂ} (hη : IsUnit η) (v : n → ℂ) (μ : ℂ) :
    H_NH *ᵥ v = μ • v ↔ (η * H_NH * η⁻¹) *ᵥ (η *ᵥ v) = μ • (η *ᵥ v) := by
  have hinv : η⁻¹ * η = 1 := matrix_inv_mul_of_isUnit hη
  have hLHS : (η * H_NH * η⁻¹) *ᵥ (η *ᵥ v) = η *ᵥ (H_NH *ᵥ v) := by
    calc (η * H_NH * η⁻¹) *ᵥ (η *ᵥ v) = ((η * H_NH * η⁻¹) * η) *ᵥ v :=
          Matrix.mulVec_mulVec _ _ _
      _ = (η * H_NH * (η⁻¹ * η)) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = (η * H_NH) *ᵥ v := by rw [hinv, Matrix.mul_one]
      _ = η *ᵥ (H_NH *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [hLHS, ← Matrix.mulVec_smul]
  exact (Matrix.mulVec_injective_of_isUnit hη).eq_iff.symm

/-- Similarity by invertible `η` preserves the full eigenspectrum. -/
theorem exists_eigenvector_similarity_iff {η H_NH : Matrix n n ℂ} (hη : IsUnit η) (μ : ℂ) :
    (∃ v : n → ℂ, v ≠ 0 ∧ H_NH *ᵥ v = μ • v) ↔
      (∃ w : n → ℂ, w ≠ 0 ∧ (η * H_NH * η⁻¹) *ᵥ w = μ • w) := by
  have hinv : η⁻¹ * η = 1 := matrix_inv_mul_of_isUnit hη
  have hmul : η * η⁻¹ = 1 := matrix_mul_inv_of_isUnit hη
  constructor
  · rintro ⟨v, hv, heig⟩
    exact ⟨η *ᵥ v, (eigenvector_ne_zero_similarity_iff hη v).mp hv,
      (eigenvalue_similarity_iff hη v μ).mp heig⟩
  · rintro ⟨w, hw, heig⟩
    refine ⟨η⁻¹ *ᵥ w, fun h0 ↦ hw ?_, ?_⟩
    · calc w = (η * η⁻¹) *ᵥ w := by rw [hmul, Matrix.one_mulVec]
        _ = η *ᵥ (η⁻¹ *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · have h1 : η *ᵥ (η⁻¹ *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      exact (eigenvalue_similarity_iff hη (η⁻¹ *ᵥ w) μ).mpr (by simpa [h1] using heig)

/-- Every eigenvalue of a matrix similar via an invertible `η` to a Hermitian matrix is real. -/
theorem eigenvalue_im_eq_zero_of_isHermitian_similarity {η H_NH : Matrix n n ℂ} (hη : IsUnit η)
    (hH : (η * H_NH * η⁻¹).IsHermitian) {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (heig : H_NH *ᵥ v = μ • v) : μ.im = 0 :=
  eigenvalue_im_eq_zero_of_metric_posDef (pseudoHermitian_metric_posDef hη)
    (pseudoHermitian_metric_intertwine hη hH) hv heig

end PseudoHermitian

/-! ### Non-Hermitian Qubit Hamiltonian Eq. (5) -/

/-- General non-Hermitian qubit Hamiltonian in Eq. (5) of `NH_open.tex:124` (repaired with `+`
before `γ* σ_-`): `α σ_+ σ_- + γ σ_+ + α* σ_- σ_+ + γ* σ_-`. -/
def qubitNHGen (α γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  α • (sigmaPlus * sigmaMinus) + γ • sigmaPlus + star α • (sigmaMinus * sigmaPlus) +
    star γ • sigmaMinus

/-- Unapplied definitional equality for `qubitNHGen`. -/
theorem qubitNHGen_def :
    qubitNHGen = fun α γ ↦ α • (sigmaPlus * sigmaMinus) + γ • sigmaPlus +
      star α • (sigmaMinus * sigmaPlus) + star γ • sigmaMinus := by rfl

/-- Entrywise evaluation of `qubitNHGen`. -/
@[simp] theorem qubitNHGen_apply (α γ : ℂ) (i j : Fin 2) :
    qubitNHGen α γ i j =
      if i = 0 then (if j = 0 then α else γ) else (if j = 0 then star γ else star α) := by
  fin_cases i <;> fin_cases j <;>
    simp [qubitNHGen_def, sigmaPlus_mul_sigmaMinus, sigmaMinus_mul_sigmaPlus]

/-- Literal printed RHS of Eq. (5) in `NH_open.tex:124` (missing `+` before `γ* σ_-`). -/
def qubitNHGenLiteral (α γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  α • (sigmaPlus * sigmaMinus) + γ • sigmaPlus +
    star α • (sigmaMinus * sigmaPlus) * (star γ • sigmaMinus)

/-- Unapplied definitional equality for `qubitNHGenLiteral`. -/
theorem qubitNHGenLiteral_def :
    qubitNHGenLiteral = fun α γ ↦ α • (sigmaPlus * sigmaMinus) + γ • sigmaPlus +
      star α • (sigmaMinus * sigmaPlus) * (star γ • sigmaMinus) := by rfl

/-- Entrywise evaluation of `qubitNHGenLiteral`. -/
@[simp] theorem qubitNHGenLiteral_apply (α γ : ℂ) (i j : Fin 2) :
    qubitNHGenLiteral α γ i j =
      if i = 0 then (if j = 0 then α else γ) else (if j = 0 then star α * star γ else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [qubitNHGenLiteral_def, sigmaPlus_mul_sigmaMinus, sigmaMinus_mul_sigmaPlus,
      Matrix.mul_apply]; ring

/-- Reduced non-Hermitian qubit Hamiltonian `H_S^{NH} = σ_x + i α_S σ_z` for `αS : ℝ`. -/
def qubitNH (αS : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sigmaX + (Complex.I * (αS : ℂ)) • sigmaZ

/-- Unapplied definitional equality for `qubitNH`. -/
theorem qubitNH_def : qubitNH = fun αS : ℝ ↦ sigmaX + (Complex.I * (αS : ℂ)) • sigmaZ := by rfl

/-- Entrywise evaluation of `qubitNH`. -/
@[simp] theorem qubitNH_apply (αS : ℝ) (i j : Fin 2) :
    qubitNH αS i j =
      if i = 0 then (if j = 0 then Complex.I * (αS : ℂ) else 1)
      else (if j = 0 then 1 else -(Complex.I * (αS : ℂ))) := by
  fin_cases i <;> fin_cases j <;> simp [qubitNH_def]

/-- `qubitNH αS` is Hermitian if and only if `αS = 0`. -/
theorem qubitNH_isHermitian_iff (αS : ℝ) : (qubitNH αS).IsHermitian ↔ αS = 0 := by
  constructor
  · intro h
    have h00 := congrArg Complex.im (congrFun₂ h 0 0)
    simp only [Matrix.conjTranspose_apply, qubitNH_apply, ↓reduceIte, star_def, conj_im,
      mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add] at h00
    linarith
  · rintro rfl; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Setting `α = i α_S` and `γ = 1` reduces the repaired Eq. (5) to `qubitNH αS`. -/
theorem qubitNHGen_eq_qubitNH (αS : ℝ) :
    qubitNHGen (Complex.I * (αS : ℂ)) 1 = qubitNH αS := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Eq. (5) literal disproof (general form): literal printed Eq. (5) differs from `qubitNH αS`
for all `αS`. -/
theorem qubitNHGenLiteral_ne_qubitNH (αS : ℝ) :
    qubitNHGenLiteral (Complex.I * (αS : ℂ)) 1 ≠ qubitNH αS := by
  intro h
  have h10 := congrArg Complex.re (congrFun₂ h 1 0)
  simp only [qubitNHGenLiteral_apply, Fin.isValue, one_ne_zero, ↓reduceIte, star_one, mul_one,
    star_mul', Complex.star_def, conj_I, conj_ofReal, neg_mul, neg_re, mul_re, I_re, ofReal_re,
    zero_mul, I_im, ofReal_im, mul_zero, sub_self, neg_zero, qubitNH_apply] at h10
  norm_num at h10

/-- Eq. (5) concrete disproof at `αS = 1/2` (`α = i/2`, `γ = 1`). -/
theorem qubitNHGenLiteral_half_ne :
    qubitNHGenLiteral (Complex.I * ((1 / 2 : ℝ) : ℂ)) 1 ≠ qubitNH (1 / 2) :=
  qubitNHGenLiteral_ne_qubitNH (1 / 2)

/-- Eq. (5) existential witness showing that literal Eq. (5) disagrees with `qubitNH`. -/
theorem exists_qubitNHGenLiteral_ne :
    ∃ αS : ℝ, qubitNHGenLiteral (Complex.I * (αS : ℂ)) 1 ≠ qubitNH αS :=
  ⟨1 / 2, qubitNHGenLiteral_half_ne⟩

/-! ### Eigenvalues and PT-Unbroken Similarity (Eq. (6)) -/

/-- Positive eigenvalue magnitude `E_1 = √(1 - α_S^2)` of the qubit Hamiltonian. -/
def qubitE1 (αS : ℝ) : ℝ := Real.sqrt (1 - αS ^ 2)

/-- Unapplied definitional equality for `qubitE1`. -/
theorem qubitE1_def : qubitE1 = fun αS ↦ Real.sqrt (1 - αS ^ 2) := by rfl

/-- Applied evaluation of `qubitE1`. -/
@[simp] theorem qubitE1_apply (αS : ℝ) : qubitE1 αS = Real.sqrt (1 - αS ^ 2) := by rfl

/-- `E_1` vanishes at `αS = 1`. -/
theorem qubitE1_one : qubitE1 1 = 0 := by simp

/-- `E_1` vanishes at `αS = -1`. -/
theorem qubitE1_neg_one : qubitE1 (-1) = 0 := by simp

/-- `E_1` is strictly positive in the `PT`-unbroken regime `|αS| < 1`. -/
theorem qubitE1_pos_of_abs_lt_one {αS : ℝ} (hα : |αS| < 1) : 0 < qubitE1 αS := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hα; rw [qubitE1_apply, Real.sqrt_pos]; nlinarith

/-- Similarity parameter `ϑ = (1 / 2) * artanh α_S`. -/
def qubitTheta (αS : ℝ) : ℝ := (1 / 2 : ℝ) * Real.artanh αS

/-- Unapplied definitional equality for `qubitTheta`. -/
theorem qubitTheta_def : qubitTheta = fun αS ↦ (1 / 2 : ℝ) * Real.artanh αS := by rfl

/-- Applied evaluation of `qubitTheta`. -/
@[simp] theorem qubitTheta_apply (αS : ℝ) : qubitTheta αS = (1 / 2 : ℝ) * Real.artanh αS := by rfl

private theorem artanh_neg_eq (x : ℝ) : Real.artanh (-x) = -Real.artanh x := by
  rw [Real.artanh, Real.artanh]
  have h : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by rw [inv_div]; ring_nf
  rw [h, Real.sqrt_inv, Real.log_inv]

/-- `qubitTheta` is odd in `αS`. -/
theorem qubitTheta_neg (αS : ℝ) : qubitTheta (-αS) = -qubitTheta αS := by simp [artanh_neg_eq]

/-- Characteristic polynomial `det(μ I - H_S^{NH}) = μ^2 - (1 - α_S^2)`. -/
theorem qubitNH_charpoly (αS : ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitNH αS).det =
      μ ^ 2 - ((1 - αS ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    ↓reduceIte, mul_one, qubitNH_apply, zero_ne_one, mul_zero, one_ne_zero]
  push_cast; linear_combination -(αS : ℂ) ^ 2 * Complex.I_sq

/-- `μ : ℂ` is an eigenvalue of `qubitNH αS` iff `μ^2 = 1 - α_S^2`. -/
theorem qubitNH_eigenvalue_iff (αS : ℝ) (μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ qubitNH αS *ᵥ v = μ • v) ↔
      μ ^ 2 = ((1 - αS ^ 2 : ℝ) : ℂ) := by
  constructor
  · rintro ⟨v, hv, heig⟩
    have hker : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitNH αS) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    by_contra hne
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitNH αS).det ≠ 0 := by
      rw [qubitNH_charpoly]; exact sub_ne_zero.mpr hne
    exact hv (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
      (hker.trans (Matrix.mulVec_zero _).symm))
  · intro hμ
    refine ⟨![1, μ - Complex.I * (αS : ℂ)], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two, qubitNH_apply,
        one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
      calc 1 + -(Complex.I * (αS : ℂ)) * (μ - Complex.I * (αS : ℂ))
          = 1 - (αS : ℂ) ^ 2 - Complex.I * (αS : ℂ) * μ := by
            linear_combination (αS : ℂ) ^ 2 * Complex.I_sq
        _ = μ ^ 2 - Complex.I * (αS : ℂ) * μ := by push_cast at hμ; rw [hμ]
        _ = μ * (μ - Complex.I * (αS : ℂ)) := by ring

/-- For `|αS| ≤ 1`, the eigenvalues of `qubitNH αS` are `±qubitE1 αS`. -/
theorem qubitNH_eigenvalue_eq_pos_or_neg {αS : ℝ} (hα : |αS| ≤ 1) (μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ qubitNH αS *ᵥ v = μ • v) ↔
      μ = (qubitE1 αS : ℂ) ∨ μ = -(qubitE1 αS : ℂ) := by
  rw [qubitNH_eigenvalue_iff]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hα
  have hE1 : ((qubitE1 αS : ℂ) ^ 2) = ((1 - αS ^ 2 : ℝ) : ℂ) := by
    rw [qubitE1_apply]; exact_mod_cast Real.sq_sqrt (by nlinarith)
  rw [← hE1, sq_eq_sq_iff_eq_or_eq_neg]

/-- `qubitNH αS` has an entirely real spectrum if and only if `|αS| ≤ 1`. -/
theorem qubitNH_real_spectrum_iff (αS : ℝ) :
    (∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ qubitNH αS *ᵥ v = μ • v) → μ.im = 0) ↔
      |αS| ≤ 1 := by
  constructor
  · intro hreal; by_contra hlt; rw [not_le] at hlt
    have hpos : 0 < αS ^ 2 - 1 := by rcases lt_abs.mp hlt with h1 | h1 <;> nlinarith
    set r : ℝ := Real.sqrt (αS ^ 2 - 1)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = αS ^ 2 - 1 := Real.sq_sqrt hpos.le
    have hμ : ((r : ℂ) * Complex.I) ^ 2 = ((1 - αS ^ 2 : ℝ) : ℂ) := by
      calc ((r : ℂ) * Complex.I) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by push_cast; ring
        _ = ((αS ^ 2 - 1 : ℝ) : ℂ) * (-1) := by rw [hr2, Complex.I_sq]
        _ = ((1 - αS ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have him := hreal ((r : ℂ) * Complex.I) ((qubitNH_eigenvalue_iff αS _).mpr hμ)
    simp [r] at him; linarith
  · intro hle μ heig
    have hμ := (qubitNH_eigenvalue_iff αS μ).mp heig
    have hre := congrArg Complex.re hμ; have him := congrArg Complex.im hμ
    simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at hre him
    obtain ⟨hlo, hhi⟩ := abs_le.mp hle
    have hnonneg : 0 ≤ 1 - αS ^ 2 := by nlinarith
    rcases mul_eq_zero.mp (show μ.re * μ.im = 0 by linarith) with hre0 | him0
    · rw [hre0] at hre; exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
    · exact him0

private noncomputable def yDiagU : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then Complex.I else -Complex.I

private noncomputable def yDiagV : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then -Complex.I else Complex.I

private theorem yDiagU_mul_yDiagV : yDiagU * yDiagV = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yDiagU, yDiagV, Matrix.mul_apply]
  ring_nf; rw [Complex.I_sq]; norm_num

private theorem yDiagV_mul_yDiagU : yDiagV * yDiagU = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [yDiagV, one_div, Fin.isValue, smul_of, yDiagU, Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, of_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul, mul_ite, mul_one,
      mul_neg, ite_mul, neg_mul, Fin.sum_univ_two, one_ne_zero, zero_ne_one, neg_neg, ne_eq,
      not_false_eq_true, one_apply_eq, one_apply_ne] <;>
    (ring_nf; rw [Complex.I_sq]; norm_num)

private theorem isUnit_yDiagU : IsUnit yDiagU := by
  exact ⟨⟨yDiagU, yDiagV, yDiagU_mul_yDiagV, yDiagV_mul_yDiagU⟩, rfl⟩

private theorem yDiagU_inv : yDiagU⁻¹ = yDiagV := Matrix.inv_eq_right_inv yDiagU_mul_yDiagV

private theorem yDiagU_conj_sigmaZ : yDiagU * sigmaZ * yDiagU⁻¹ = sigmaY := by
  rw [yDiagU_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [yDiagU, yDiagV, Matrix.mul_apply] <;> ring

/-- Exact closed form for the matrix exponential `exp(t σ_y) = cosh t • 1 + sinh t • σ_y`. -/
theorem exp_smul_sigmaY (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • sigmaY) =
      (Real.cosh t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sinh t : ℂ) • sigmaY := by
  have hconj : ((t : ℂ) • sigmaY) = yDiagU * ((t : ℂ) • sigmaZ) * yDiagU⁻¹ := by
    rw [← yDiagU_conj_sigmaZ, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag :
      (t : ℂ) • sigmaZ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (t : ℂ) else -t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, Matrix.exp_conj yDiagU ((t : ℂ) • sigmaZ) isUnit_yDiagU, hdiag, Matrix.exp_diagonal,
    yDiagU_inv]
  have hPi : (NormedSpace.exp fun i : Fin 2 ↦ if i = 0 then (t : ℂ) else -t) =
      fun i : Fin 2 ↦ if i = 0 then Complex.exp t else Complex.exp (-t) := by
    ext i; rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]; fin_cases i <;> simp
  rw [hPi]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [yDiagU, yDiagV, Matrix.mul_apply, Real.cosh_eq, Real.sinh_eq]
  · ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

/-- The Dyson similarity matrix `η_S(α_S) = exp(ϑ(α_S) σ_y)`. -/
def etaSystem (αS : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((qubitTheta αS : ℂ) • sigmaY)

/-- Unapplied definitional equality for `etaSystem`. -/
theorem etaSystem_def :
    etaSystem = fun αS ↦ NormedSpace.exp ((qubitTheta αS : ℂ) • sigmaY) := by rfl

/-- Definitional exponential form of `etaSystem αS`. -/
theorem etaSystem_eq_exp (αS : ℝ) :
    etaSystem αS = NormedSpace.exp ((qubitTheta αS : ℂ) • sigmaY) := by rfl

/-- Closed hyperbolic form `η_S(α_S) = cosh ϑ • 1 + sinh ϑ • σ_y`. -/
theorem etaSystem_eq_cosh_add_sinh (αS : ℝ) :
    etaSystem αS =
      (Real.cosh (qubitTheta αS) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sinh (qubitTheta αS) : ℂ) • sigmaY :=
  exp_smul_sigmaY (qubitTheta αS)

/-- Entrywise evaluation of `etaSystem`. -/
@[simp] theorem etaSystem_apply (αS : ℝ) (i j : Fin 2) :
    etaSystem αS i j =
      if i = j then (Real.cosh (qubitTheta αS) : ℂ)
      else if i = 0 then -(Complex.I * (Real.sinh (qubitTheta αS) : ℂ))
      else Complex.I * (Real.sinh (qubitTheta αS) : ℂ) := by
  rw [etaSystem_eq_cosh_add_sinh]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `etaSystem αS` is Hermitian for every `αS : ℝ`. -/
theorem etaSystem_isHermitian (αS : ℝ) : (etaSystem αS).IsHermitian := by
  rw [etaSystem_eq_exp]
  refine Matrix.IsHermitian.exp ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, sigmaY_isHermitian.eq, star_def,
    Complex.conj_ofReal]

/-- Conjugate transpose of `etaSystem αS`. -/
@[simp] theorem etaSystem_conjTranspose (αS : ℝ) : (etaSystem αS)ᴴ = etaSystem αS :=
  (etaSystem_isHermitian αS).eq

/-- `η_S(α_S) * η_S(-α_S) = 1`. -/
theorem etaSystem_mul_inv (αS : ℝ) : etaSystem αS * etaSystem (-αS) = 1 := by
  rw [etaSystem_eq_exp, etaSystem_eq_exp, qubitTheta_neg, Complex.ofReal_neg, neg_smul]
  exact Matrix.exp_mul_exp_neg _

/-- `η_S(-α_S) * η_S(α_S) = 1`. -/
theorem etaSystem_inv_mul (αS : ℝ) : etaSystem (-αS) * etaSystem αS = 1 := by
  rw [etaSystem_eq_exp, etaSystem_eq_exp, qubitTheta_neg, Complex.ofReal_neg, neg_smul]
  exact Matrix.exp_neg_mul_exp _

/-- `etaSystem αS` is invertible for every `αS : ℝ`. -/
theorem isUnit_etaSystem (αS : ℝ) : IsUnit (etaSystem αS) := by
  exact ⟨⟨etaSystem αS, etaSystem (-αS), etaSystem_mul_inv αS, etaSystem_inv_mul αS⟩, rfl⟩

/-- The inverse of `η_S(α_S)` is `η_S(-α_S)`. -/
@[simp] theorem etaSystem_inv (αS : ℝ) : (etaSystem αS)⁻¹ = etaSystem (-αS) :=
  Matrix.inv_eq_right_inv (etaSystem_mul_inv αS)

/-- Eq. (6) of `NH_open.tex:128`: for `|αS| < 1`, `η_S H_S^{NH} η_S^{-1} = E_1 σ_x`. -/
theorem etaSystem_conj_qubitNH {αS : ℝ} (hα : |αS| < 1) :
    etaSystem αS * qubitNH αS * (etaSystem αS)⁻¹ = (qubitE1 αS : ℂ) • sigmaX := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hα
  have hpos : 0 < 1 - αS ^ 2 := by nlinarith
  have hsqne : Real.sqrt (1 - αS ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h2 : 2 * qubitTheta αS = Real.artanh αS := by simp [qubitTheta_apply]
  have hcosh2 : Real.cosh (qubitTheta αS) ^ 2 + Real.sinh (qubitTheta αS) ^ 2 =
      1 / Real.sqrt (1 - αS ^ 2) := by
    rw [← Real.cosh_two_mul, h2, Real.cosh_artanh ⟨hlo, hhi⟩]
  have hsinh2 : 2 * Real.sinh (qubitTheta αS) * Real.cosh (qubitTheta αS) =
      αS / Real.sqrt (1 - αS ^ 2) := by
    rw [← Real.sinh_two_mul, h2, Real.sinh_artanh ⟨hlo, hhi⟩]
  set c : ℂ := (Real.cosh (qubitTheta αS) : ℂ)
  set s : ℂ := (Real.sinh (qubitTheta αS) : ℂ)
  have hc1' : c ^ 2 + s ^ 2 - (αS : ℂ) * (2 * s * c) = (Real.sqrt (1 - αS ^ 2) : ℂ) := by
    dsimp only [c, s]
    exact_mod_cast (show Real.cosh (qubitTheta αS) ^ 2 + Real.sinh (qubitTheta αS) ^ 2 -
      αS * (2 * Real.sinh (qubitTheta αS) * Real.cosh (qubitTheta αS)) =
      Real.sqrt (1 - αS ^ 2) by
        rw [hcosh2, hsinh2]; field_simp [hsqne]; rw [Real.sq_sqrt hpos.le])
  have hc2' : (αS : ℂ) * (c ^ 2 + s ^ 2) - 2 * s * c = 0 := by
    dsimp only [c, s]
    exact_mod_cast (show αS * (Real.cosh (qubitTheta αS) ^ 2 + Real.sinh (qubitTheta αS) ^ 2) -
      2 * Real.sinh (qubitTheta αS) * Real.cosh (qubitTheta αS) = 0 by
        rw [hcosh2, hsinh2]; ring)
  have hη : etaSystem αS = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY :=
    etaSystem_eq_cosh_add_sinh αS
  have hηinv : (etaSystem αS)⁻¹ = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-s) • sigmaY := by
    rw [etaSystem_inv, etaSystem_eq_cosh_add_sinh, qubitTheta_neg, Real.cosh_neg, Real.sinh_neg,
      Complex.ofReal_neg]
  have hη_sq : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY) *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY) =
      (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * s * c) • sigmaY := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sigmaY_mul_self]; module
  have hX : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY) * sigmaX *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-s) • sigmaY) =
      (c ^ 2 + s ^ 2) • sigmaX - (Complex.I * (2 * s * c)) • sigmaZ := by
    have hcommX : sigmaX * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-s) • sigmaY) =
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY) * sigmaX := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, sigmaX_mul_sigmaY, sigmaY_mul_sigmaX]; module
    rw [Matrix.mul_assoc, hcommX, ← Matrix.mul_assoc, hη_sq]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, sigmaY_mul_sigmaX, smul_smul]
    module
  have hZ : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY) * sigmaZ *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-s) • sigmaY) =
      (c ^ 2 + s ^ 2) • sigmaZ + (Complex.I * (2 * s * c)) • sigmaX := by
    have hcommZ : sigmaZ * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-s) • sigmaY) =
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • sigmaY) * sigmaZ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, sigmaZ_mul_sigmaY, sigmaY_mul_sigmaZ]; module
    rw [Matrix.mul_assoc, hcommZ, ← Matrix.mul_assoc, hη_sq]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, sigmaY_mul_sigmaZ, smul_smul]
    module
  have hQ : qubitNH αS = sigmaX + (Complex.I * (αS : ℂ)) • sigmaZ := by rw [qubitNH_def]
  have hsplit (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      A * (sigmaX + (Complex.I * (αS : ℂ)) • sigmaZ) * B =
        A * sigmaX * B + (Complex.I * (αS : ℂ)) • (A * sigmaZ * B) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hηinv, hη, hQ, hsplit, hX, hZ]
  have hcoeffX : (c ^ 2 + s ^ 2) + (Complex.I * (αS : ℂ)) * (Complex.I * (2 * s * c)) =
      (qubitE1 αS : ℂ) := by
    rw [qubitE1_apply, ← hc1']; linear_combination (2 * s * c * (αS : ℂ)) * Complex.I_sq
  have hcoeffZ : -(Complex.I * (2 * s * c)) + (Complex.I * (αS : ℂ)) * (c ^ 2 + s ^ 2) = 0 := by
    calc -(Complex.I * (2 * s * c)) + (Complex.I * (αS : ℂ)) * (c ^ 2 + s ^ 2)
        = Complex.I * ((αS : ℂ) * (c ^ 2 + s ^ 2) - 2 * s * c) := by ring
      _ = 0 := by rw [hc2', mul_zero]
  calc (c ^ 2 + s ^ 2) • sigmaX - (Complex.I * (2 * s * c)) • sigmaZ +
      (Complex.I * (αS : ℂ)) • ((c ^ 2 + s ^ 2) • sigmaZ + (Complex.I * (2 * s * c)) • sigmaX)
      = ((c ^ 2 + s ^ 2) + (Complex.I * (αS : ℂ)) * (Complex.I * (2 * s * c))) • sigmaX +
          (-(Complex.I * (2 * s * c)) + (Complex.I * (αS : ℂ)) * (c ^ 2 + s ^ 2)) • sigmaZ := by
        module
    _ = (qubitE1 αS : ℂ) • sigmaX := by rw [hcoeffX, hcoeffZ, zero_smul, add_zero]

/-- Explicit closed form for the Dyson metric `G = η_Sᴴ * η_S = exp(artanh(α_S) σ_y)`. -/
theorem etaSystem_metric (αS : ℝ) :
    (etaSystem αS)ᴴ * etaSystem αS = NormedSpace.exp ((Real.artanh αS : ℂ) • sigmaY) := by
  rw [etaSystem_conjTranspose, etaSystem_eq_exp, ← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  congr 1; rw [← add_smul]; congr 1; norm_cast; simp [qubitTheta_apply]; ring

/-- The Dyson metric `η_Sᴴ * η_S` is positive definite for all `αS : ℝ`. -/
theorem etaSystem_metric_posDef (αS : ℝ) : ((etaSystem αS)ᴴ * etaSystem αS).PosDef :=
  pseudoHermitian_metric_posDef (isUnit_etaSystem αS)

/-- On `|αS| < 1`, the Dyson metric `η_Sᴴ * η_S` intertwines `qubitNH αS` and `(qubitNH αS)ᴴ`. -/
theorem etaSystem_metric_intertwine {αS : ℝ} (hα : |αS| < 1) :
    (qubitNH αS)ᴴ * ((etaSystem αS)ᴴ * etaSystem αS) =
      ((etaSystem αS)ᴴ * etaSystem αS) * qubitNH αS := by
  refine pseudoHermitian_metric_intertwine (isUnit_etaSystem αS) ?_
  rw [etaSystem_conj_qubitNH hα, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    sigmaX_isHermitian.eq, star_def, Complex.conj_ofReal]

/-- `qubitNH αS` is never the zero matrix. -/
theorem qubitNH_ne_zero (αS : ℝ) : qubitNH αS ≠ 0 := by
  intro h; have h01 := congrFun₂ h 0 1; simp at h01

/-- `(H_S^{NH})^2 = (1 - α_S^2) • 1` for every `αS : ℝ`. -/
theorem qubitNH_sq (αS : ℝ) : qubitNH αS ^ 2 = ((1 - αS ^ 2 : ℝ) : ℂ) • 1 := by
  have hQ : qubitNH αS = sigmaX + (Complex.I * (αS : ℂ)) • sigmaZ := by rw [qubitNH_def]
  rw [sq, hQ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, sigmaX_mul_self,
    sigmaZ_mul_self, sigmaX_mul_sigmaZ, sigmaZ_mul_sigmaX, smul_smul]
  have hI : (Complex.I * (αS : ℂ)) * (Complex.I * (αS : ℂ)) = -(αS : ℂ) ^ 2 := by
    linear_combination (αS : ℂ) ^ 2 * Complex.I_sq
  rw [smul_add, smul_smul, smul_smul, hI]; push_cast; module

/-- At the exceptional points `αS = ±1`, `qubitNH αS` is nilpotent of index `2`. -/
theorem qubitNH_sq_exceptional {αS : ℝ} (hα : αS = 1 ∨ αS = -1) : qubitNH αS ^ 2 = 0 := by
  rw [qubitNH_sq]; rcases hα with rfl | rfl <;> simp

/-- Exceptional-point obstruction (`NH_open.tex:126–129`): at `αS = ±1` (where `|αS| ≤ 1` and
eigenvalues are real, with `E_1 = 0`), no invertible `η` can conjugate `qubitNH αS` to
`E_1 σ_x = 0`. -/
theorem not_exists_conj_qubitNH_exceptional {αS : ℝ} (hα : αS = 1 ∨ αS = -1) :
    ¬ ∃ η : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit η ∧ η * qubitNH αS * η⁻¹ = (qubitE1 αS : ℂ) • sigmaX := by
  rintro ⟨η, hη, hconj⟩
  have hE1 : qubitE1 αS = 0 := by rcases hα with rfl | rfl <;> simp
  rw [hE1, Complex.ofReal_zero, zero_smul] at hconj
  have hinv : η⁻¹ * η = 1 := matrix_inv_mul_of_isUnit hη
  have hzero : qubitNH αS = 0 := by
    calc qubitNH αS = (η⁻¹ * η) * qubitNH αS * (η⁻¹ * η) := by
          rw [hinv, Matrix.one_mul, Matrix.mul_one]
      _ = η⁻¹ * (η * qubitNH αS * η⁻¹) * η := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hconj, Matrix.mul_zero, Matrix.zero_mul]
  exact qubitNH_ne_zero αS hzero

/-- Stronger exceptional-point obstruction (`NH_open.tex:126–129`): at `αS = ±1`, `qubitNH αS` is
not similar via any invertible `η` to any Hermitian matrix (since it is nonzero and nilpotent). -/
theorem not_exists_isHermitian_similarity_exceptional {αS : ℝ} (hα : αS = 1 ∨ αS = -1) :
    ¬ ∃ η : Matrix (Fin 2) (Fin 2) ℂ, IsUnit η ∧ (η * qubitNH αS * η⁻¹).IsHermitian := by
  rintro ⟨η, hη, hH⟩
  have hinv : η⁻¹ * η = 1 := matrix_inv_mul_of_isUnit hη
  set H : Matrix (Fin 2) (Fin 2) ℂ := η * qubitNH αS * η⁻¹
  have hH2 : H ^ 2 = 0 := by
    calc H ^ 2 = (η * qubitNH αS * η⁻¹) * (η * qubitNH αS * η⁻¹) := sq H
      _ = η * qubitNH αS * ((η⁻¹ * η) * (qubitNH αS * η⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = η * (qubitNH αS ^ 2) * η⁻¹ := by
        rw [hinv, Matrix.one_mul, sq]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [qubitNH_sq_exceptional hα, Matrix.mul_zero, Matrix.zero_mul]
  have hHH : Hᴴ * H = 0 := by rw [hH.eq, ← sq, hH2]
  have hH0 : H = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hHH, Matrix.trace_zero])
  have hzero : qubitNH αS = 0 := by
    calc qubitNH αS = (η⁻¹ * η) * qubitNH αS * (η⁻¹ * η) := by
          rw [hinv, Matrix.one_mul, Matrix.mul_one]
      _ = η⁻¹ * H * η := by simp only [H, Matrix.mul_assoc]
      _ = 0 := by rw [hH0, Matrix.mul_zero, Matrix.zero_mul]
  exact qubitNH_ne_zero αS hzero

end Papers.arxiv_2511_09990

end

end
