module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11741.Geometry

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kinematic, Geometric, and Entropic Counterexamples in Edmondson (arXiv:2506.11741v1)

This module constructs explicit finite-dimensional quantum states and Hermitian observables
demonstrating the kinematic, geometric, and entropic statement discrepancies in Justin K.
Edmondson's *Quantum Resource Complementarity in Finite-Dimensional Systems* (`arXiv:2506.11741v1`)
under standard Lean axioms, stated directly on the shared `Geometry` and `Tradeoff` carriers.

## Main declarations

- **Qubit state and observable helpers**: `ket0`, `ket1`, `ketPlus`, `ketMinus`, `basis00Matrix`,
  `basis11Matrix`, `ketPlusState`, `ketMinusState`, `basis000State`, `plus00State`, `psiPlusKet`,
  `psiPlusState`, `hadamardMatrix`, `maxQuantumFisherInfo_pauliZ`,
  `q3Coherence_diagonal_pauliZ`, `quantumFisherInfo_plusMinusMixture_pauliZ`,
  `q3Coherence_ketPlusState_pauliZ`, and `vonNeumannEntropy_diagonal_fin2`.
- **Literal Haar-average cloning fidelity and dimension-specialized teleportation rescaling**:
  `haarCloneFidelity`, `haarCloneFidelity_eq_inv_card`,
  `erratum_haarCloneFidelity_qubit_exceeds_one`, `erratum_haarCloneFidelity_tendsto_zero`, and
  `erratum_cor1_three_mul_teleFidelity_sub_two_neg_fin3`.
- **Higher-dimensional `d ≥ 4` counterexamples to `q₁² + q₂² + q₃² ≤ 1`**:
  `fin4Bell0Ket`, `fin4Bell0State`, `fin4BlockSwapObs`, `fin4SimpleSpecObs`,
  `q1TeleAdvantage_marginalAB_fin4Bell0State`, `erratum_thm1_fin4_exceeds_one` (`10 / 9 > 1`), and
  `erratum_thm1_fin4_simple_spectrum_exceeds_one` (`5852089 / 5760000 > 1` with simple spectrum).
- **Geometry of `achievableResourceSet H` and non-affinity of `resourceProfile H`**:
  `erratum_cor2_not_convex_achievableResourceSet`, `erratum_cor2_strict_subset_unitBall`, and
  `erratum_cor2_resourceMap_not_affine`.
- **Entropic bounds on Fisher information and pure-state correlations**:
  `erratum_appendixA2_qfi_entropy_bound` and `erratum_appendixA2_pure_q1_add_q2_entropy_bound`.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Appendix A.1.3 (`\label{A13}`, Eq. `\eqref{FidelityClone}`) and Section 2 / Section 3 /
  Corollary `\ref{C1}`: `haarCloneFidelity`, `haarCloneFidelity_eq_inv_card`,
  `erratum_haarCloneFidelity_qubit_exceeds_one`, `erratum_haarCloneFidelity_tendsto_zero`, and
  `erratum_cor1_three_mul_teleFidelity_sub_two_neg_fin3`.
- Section 3 (`\label{S3}`, Theorem `\ref{T1}`, Eq. `\eqref{InfoConstraintTM}`):
  `erratum_thm1_fin4_exceeds_one` and `erratum_thm1_fin4_simple_spectrum_exceeds_one`.
- Section 4 (`\label{S4}`, Corollary `\ref{C2}`): `erratum_cor2_not_convex_achievableResourceSet`,
  `erratum_cor2_strict_subset_unitBall`, and `erratum_cor2_resourceMap_not_affine`.
- Appendix A.2: `erratum_appendixA2_qfi_entropy_bound` and
  `erratum_appendixA2_pure_q1_add_q2_entropy_bound`.

## Formalization Notes

Documents statement discrepancies 1, 2, 3, and 7 catalogued in `README.md#formalization-notes`
for `arXiv:2506.11741v1`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open Matrix

namespace Papers.arxiv_2506_11741

/-! ### Section 1: Qubit States, Pauli Observables, and Spectral Helpers -/

section QubitHelpers

/-- Computational basis ket `|0⟩` on `Fin 2`. -/
def ket0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0

theorem ket0_def : ket0 = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem ket0_apply (i : Fin 2) : ket0 i = if i = 0 then 1 else 0 := by rfl

/-- Computational basis ket `|1⟩` on `Fin 2`. -/
def ket1 : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0

theorem ket1_def : ket1 = fun i : Fin 2 ↦ if i = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem ket1_apply (i : Fin 2) : ket1 i = if i = 1 then 1 else 0 := by rfl

/-- Hadamard plus ket `|+⟩ = (|0⟩ + |1⟩) / √2` on `Fin 2`. -/
def ketPlus : Fin 2 → ℂ := fun _ ↦ ((Real.sqrt 2)⁻¹ : ℂ)

theorem ketPlus_def : ketPlus = fun _ : Fin 2 ↦ ((Real.sqrt 2)⁻¹ : ℂ) := by rfl

@[simp, grind =]
theorem ketPlus_apply (i : Fin 2) : ketPlus i = ((Real.sqrt 2)⁻¹ : ℂ) := by rfl

/-- Hadamard minus ket `|-⟩ = (|0⟩ - |1⟩) / √2` on `Fin 2`. -/
def ketMinus : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else -((Real.sqrt 2)⁻¹ : ℂ)

theorem ketMinus_def :
    ketMinus = fun i : Fin 2 ↦ if i = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else -((Real.sqrt 2)⁻¹ : ℂ) :=
  by rfl

@[simp, grind =]
theorem ketMinus_apply (i : Fin 2) :
    ketMinus i = if i = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else -((Real.sqrt 2)⁻¹ : ℂ) := by rfl

/-- Single-qubit computational projector `|0⟩⟨0|`. -/
def basis00Matrix : Matrix (Fin 2) (Fin 2) ℂ := ketVec ket0

theorem basis00Matrix_def : basis00Matrix = ketVec ket0 := by rfl

@[simp, grind =]
theorem basis00Matrix_apply (i j : Fin 2) : basis00Matrix i j = ket0 i * star (ket0 j) := by rfl

/-- Single-qubit computational projector `|1⟩⟨1|`. -/
def basis11Matrix : Matrix (Fin 2) (Fin 2) ℂ := ketVec ket1

theorem basis11Matrix_def : basis11Matrix = ketVec ket1 := by rfl

@[simp, grind =]
theorem basis11Matrix_apply (i j : Fin 2) : basis11Matrix i j = ket1 i * star (ket1 j) := by rfl

/-- Single-qubit Hadamard plus projector `|+⟩⟨+|`. -/
def ketPlusState : Matrix (Fin 2) (Fin 2) ℂ := ketVec ketPlus

theorem ketPlusState_def : ketPlusState = ketVec ketPlus := by rfl

@[simp, grind =]
theorem ketPlusState_apply (i j : Fin 2) :
    ketPlusState i j = ketPlus i * star (ketPlus j) := by rfl

/-- Single-qubit Hadamard minus projector `|-⟩⟨-|`. -/
def ketMinusState : Matrix (Fin 2) (Fin 2) ℂ := ketVec ketMinus

theorem ketMinusState_def : ketMinusState = ketVec ketMinus := by rfl

@[simp, grind =]
theorem ketMinusState_apply (i j : Fin 2) :
    ketMinusState i j = ketMinus i * star (ketMinus j) := by rfl

/-- Three-qubit computational basis state `|000⟩⟨000|`. -/
def basis000State : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  (basis00Matrix ⊗ₖ basis00Matrix) ⊗ₖ basis00Matrix

theorem basis000State_def :
    basis000State = (basis00Matrix ⊗ₖ basis00Matrix) ⊗ₖ basis00Matrix := by rfl

/-- Three-qubit product state `|+00⟩⟨+00|`. -/
def plus00State : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  (ketPlusState ⊗ₖ basis00Matrix) ⊗ₖ basis00Matrix

theorem plus00State_def :
    plus00State = (ketPlusState ⊗ₖ basis00Matrix) ⊗ₖ basis00Matrix := by rfl

/-- Two-qubit Bell state vector `|Ψ⁺⟩ = (|01⟩ + |10⟩) / √2`. -/
def psiPlusKet : Fin 2 × Fin 2 → ℂ := fun i ↦ if i.1 ≠ i.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem psiPlusKet_def :
    psiPlusKet = fun i : Fin 2 × Fin 2 ↦ if i.1 ≠ i.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

@[simp, grind =]
theorem psiPlusKet_apply (i : Fin 2 × Fin 2) :
    psiPlusKet i = if i.1 ≠ i.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

/-- Two-qubit Bell projector `|Ψ⁺⟩⟨Ψ⁺|`. -/
def psiPlusState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ketVec psiPlusKet

theorem psiPlusState_def : psiPlusState = ketVec psiPlusKet := by rfl

@[simp, grind =]
theorem psiPlusState_apply (i j : Fin 2 × Fin 2) :
    psiPlusState i j = psiPlusKet i * star (psiPlusKet j) := by rfl

/-- Single-qubit Hadamard unitary matrix `2⁻¹/² [[1, 1], [1, -1]]`. -/
def hadamardMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ ((Real.sqrt 2)⁻¹ : ℂ) * if i = 1 ∧ j = 1 then -1 else 1

theorem hadamardMatrix_def :
    hadamardMatrix =
      Matrix.of fun i j : Fin 2 ↦ ((Real.sqrt 2)⁻¹ : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := by rfl

@[simp, grind =]
theorem hadamardMatrix_apply (i j : Fin 2) :
    hadamardMatrix i j = ((Real.sqrt 2)⁻¹ : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := by rfl

private lemma inv_sqrt_two_mul_self_c :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma inv_sqrt_two_sq_c : ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) = 2⁻¹ := by
  rw [sq, inv_sqrt_two_mul_self_c]

private lemma sqrt_two_sq_c : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]

private lemma sqrt_two_cube_c : ((Real.sqrt 2 : ℂ) ^ 3) = 2 * (Real.sqrt 2 : ℂ) := by
  rw [pow_succ, sqrt_two_sq_c]

private lemma inv_pow_three_sqrt_two_c :
    ((Real.sqrt 2 : ℂ) ^ 3)⁻¹ = 2⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) := by rw [sqrt_two_cube_c, mul_inv]

/-- Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : (ρ ⊗ₖ σ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨hρ.posSemidef.kronecker hσ.posSemidef, ?_⟩
  rw [trace_kronecker, hρ.trace, hσ.trace, mul_one]

/-- `basis00Matrix` is a density matrix. -/
theorem isDensityMatrix_basis00Matrix : basis00Matrix.IsDensityMatrix :=
  isDensityMatrix_ketVec (by simp [Fin.sum_univ_two])

/-- `basis11Matrix` is a density matrix. -/
theorem isDensityMatrix_basis11Matrix : basis11Matrix.IsDensityMatrix :=
  isDensityMatrix_ketVec (by simp [Fin.sum_univ_two])

/-- `ketPlusState` is a density matrix. -/
theorem isDensityMatrix_ketPlusState : ketPlusState.IsDensityMatrix :=
  isDensityMatrix_ketVec (by simp only [Fin.sum_univ_two, ketPlus_apply]; norm_num)

/-- `ketMinusState` is a density matrix. -/
theorem isDensityMatrix_ketMinusState : ketMinusState.IsDensityMatrix :=
  isDensityMatrix_ketVec (by simp only [Fin.sum_univ_two, ketMinus_apply]; norm_num)

/-- `basis000State` is a density matrix. -/
theorem isDensityMatrix_basis000State : basis000State.IsDensityMatrix :=
  isDensityMatrix_kronecker
    (isDensityMatrix_kronecker isDensityMatrix_basis00Matrix isDensityMatrix_basis00Matrix)
    isDensityMatrix_basis00Matrix

/-- `plus00State` is a density matrix. -/
theorem isDensityMatrix_plus00State : plus00State.IsDensityMatrix :=
  isDensityMatrix_kronecker
    (isDensityMatrix_kronecker isDensityMatrix_ketPlusState isDensityMatrix_basis00Matrix)
    isDensityMatrix_basis00Matrix

/-- `psiPlusState` is a density matrix. -/
theorem isDensityMatrix_psiPlusState : psiPlusState.IsDensityMatrix :=
  isDensityMatrix_ketVec
    (by simp only [Fintype.sum_prod_type, Fin.sum_univ_two, psiPlusKet_apply]; norm_num)

/-- `hadamardMatrix` belongs to the two-by-two unitary group `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem hadamardMatrix_mem_unitaryGroup :
    hadamardMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, RCLike.star_def, Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamardMatrix_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, and_false,
      (by decide : ¬((0 : Fin 2) = 1)), ↓reduceIte, mul_one, star_mul, hstar] <;>
    ring_nf <;>
    rw [inv_sqrt_two_sq_c] <;>
    norm_num

private lemma marginalAB_kronecker_right_trace_one {dA dB dC : Type*} [Fintype dC]
    (ρAB : Matrix (dA × dB) (dA × dB) ℂ) {ρC : Matrix dC dC ℂ} (hC : ρC.trace = 1) :
    marginalAB (ρAB ⊗ₖ ρC) = ρAB := by
  ext i j
  rw [marginalAB_apply]
  simp only [kroneckerMap_apply, ← Finset.mul_sum]
  have htr : ∑ c : dC, ρC c c = 1 := hC
  rw [htr, mul_one]

private lemma marginalA_kronecker_triple {dA dB dC : Type*} [Fintype dB] [Fintype dC]
    (ρA : Matrix dA dA ℂ) {ρB : Matrix dB dB ℂ} (hB : ρB.trace = 1)
    {ρC : Matrix dC dC ℂ} (hC : ρC.trace = 1) :
    marginalA ((ρA ⊗ₖ ρB) ⊗ₖ ρC) = ρA := by
  ext a₁ a₂
  rw [marginalA_apply]
  have htrC : ∑ c : dC, ρC c c = 1 := hC
  have htrB : ∑ b : dB, ρB b b = 1 := hB
  simp only [kroneckerMap_apply, mul_assoc, ← Finset.mul_sum, htrC, mul_one, htrB]

/-- Maximal pure-state quantum Fisher information of the single-qubit Pauli-Z observable equals `4`.
-/
theorem maxQuantumFisherInfo_pauliZ :
    maxQuantumFisherInfo (TauCeti.pauli ![0, 0, 1]) = 4 := by
  set H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
  rw [maxQuantumFisherInfo_def]
  set S : Set ℝ := { v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ v = pureStateVariance H ψ }
  have hHH : H * H = 1 := by
    rw [TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]
  have hub : ∀ v ∈ S, v ≤ 1 := by
    rintro v ⟨ψ, hψ, rfl⟩
    rw [pureStateVariance_def, hHH, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, hψ]
    simp only [RCLike.ofReal_one, one_pow, RCLike.one_re]
    linarith [sq_nonneg (RCLike.re ⟪ψ, H.toEuclideanLin ψ⟫_ℂ)]
  have hmem : (1 : ℝ) ∈ S := by
    let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ketPlus
    have hnorm : ‖ψ‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [ψ, ketPlus_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs, Fin.sum_univ_two]
      norm_num
    refine ⟨ψ, hnorm, ?_⟩
    rw [pureStateVariance_def, hHH, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, hnorm]
    simp only [RCLike.ofReal_one, one_pow, RCLike.one_re]
    have hexp : ⟪ψ, H.toEuclideanLin ψ⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [ψ, H, Matrix.toLpLin_apply, dotProduct, TauCeti.pauli_apply, ketPlus_apply,
        Fin.sum_univ_two]
    rw [hexp, RCLike.zero_re]
    norm_num
  rw [le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem), mul_one]

/-- Every computational-basis diagonal qubit operator has zero `q3Coherence` relative to Pauli-Z.
-/
theorem q3Coherence_diagonal_pauliZ (a b : ℝ) :
    q3Coherence (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) (TauCeti.pauli ![0, 0, 1]) = 0 := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
  set H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
  set e := EuclideanSpace.basisFun (Fin 2) ℂ
  have heig : ∀ i : Fin 2, D.toEuclideanLin (e i) = (![a, b] i : ℂ) • e i := fun i ↦ by
    ext k
    fin_cases i <;> fin_cases k <;> simp [D, e, Matrix.toLpLin_apply]
  have hfq : quantumFisherInfo D H = 0 := by
    rw [quantumFisherInfo_eq_sum_of_orthonormalBasis e ![a, b] heig]
    have hoff01 : ⟪e 0, H.toEuclideanLin (e 1)⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [H, e, Matrix.toLpLin_apply, TauCeti.pauli_apply, Fin.sum_univ_two]
    have hoff10 : ⟪e 1, H.toEuclideanLin (e 0)⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [H, e, Matrix.toLpLin_apply, TauCeti.pauli_apply, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, hoff01, hoff10]
  rw [q3Coherence_def, hfq, zero_div, ite_self]

/-- Quantum Fisher information of the mixture `p |+⟩⟨+| + (1 - p) |-⟩⟨-|` relative to Pauli-Z equals
`4 * (2 * p - 1) ^ 2`. -/
theorem quantumFisherInfo_plusMinusMixture_pauliZ (p : ℝ) :
    quantumFisherInfo (p • ketPlusState + (1 - p) • ketMinusState)
      (TauCeti.pauli ![0, 0, 1]) = 4 * (2 * p - 1) ^ 2 := by
  set U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩
  set b : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := p • ketPlusState + (1 - p) • ketMinusState
  set H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
  have hb0 : ∀ k : Fin 2, (b 0).ofLp k = ketPlus k := fun k ↦ by
    fin_cases k <;>
      simp [b, U, hadamardMatrix_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have hb1 : ∀ k : Fin 2, (b 1).ofLp k = ketMinus k := fun k ↦ by
    fin_cases k <;>
      simp [b, U, hadamardMatrix_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have heig : ∀ i : Fin 2, ρ.toEuclideanLin (b i) = (![p, 1 - p] i : ℂ) • b i := by
    intro i
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [ρ, hb0, hb1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [inv_pow_three_sqrt_two_c] <;>
      ring
  have hHb1 : H.toEuclideanLin (b 1) = b 0 := by
    ext k
    fin_cases k <;>
      simp [hb0, hb1, H, Matrix.toLpLin_apply, dotProduct, TauCeti.pauli_apply, Fin.sum_univ_two]
  have hHb0 : H.toEuclideanLin (b 0) = b 1 := by
    ext k
    fin_cases k <;>
      simp [hb0, hb1, H, Matrix.toLpLin_apply, dotProduct, TauCeti.pauli_apply, Fin.sum_univ_two]
  have h01 : ‖⟪b 0, H.toEuclideanLin (b 1)⟫_ℂ‖ = 1 := by
    rw [hHb1, b.inner_eq_ite]
    simp
  have h10 : ‖⟪b 1, H.toEuclideanLin (b 0)⟫_ℂ‖ = 1 := by
    rw [hHb0, b.inner_eq_ite]
    simp
  rw [quantumFisherInfo_eq_sum_of_orthonormalBasis b ![p, 1 - p] heig]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ite_self, zero_mul, zero_add,
    add_zero, h01, h10, one_pow, mul_one]
  have hsum1 : p + (1 - p) = 1 := by ring
  have hsum2 : (1 - p) + p = 1 := by ring
  simp only [hsum1, hsum2, one_ne_zero, ↓reduceIte, div_one]
  ring

/-- The Hadamard plus state `|+⟩⟨+|` achieves unit `q3Coherence` relative to Pauli-Z. -/
theorem q3Coherence_ketPlusState_pauliZ :
    q3Coherence ketPlusState (TauCeti.pauli ![0, 0, 1]) = 1 := by
  have hdecomp : ketPlusState = (1 : ℝ) • ketPlusState + (1 - 1 : ℝ) • ketMinusState := by
    simp
  rw [q3Coherence_def, maxQuantumFisherInfo_pauliZ, hdecomp,
    quantumFisherInfo_plusMinusMixture_pauliZ 1]
  norm_num

/-- Von Neumann entropy of a real diagonal two-by-two matrix `diag(a, b)` equals
`Real.negMulLog a + Real.negMulLog b`. -/
theorem vonNeumannEntropy_diagonal_fin2 (a b : ℝ) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).vonNeumannEntropy =
      Real.negMulLog a + Real.negMulLog b := by
  set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
  have hD : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  set e := EuclideanSpace.basisFun (Fin 2) ℂ
  have heig : ∀ i : Fin 2, D.toEuclideanLin (e i) = (![a, b] i : ℂ) • e i := fun i ↦ by
    ext k
    fin_cases i <;> fin_cases k <;> simp [D, e, Matrix.toLpLin_apply]
  have h1 : RCLike.re (cfc Real.negMulLog D).trace =
      ∑ i : Fin 2, RCLike.re ⟪e i, (cfc Real.negMulLog D).toEuclideanLin (e i)⟫_ℂ := by
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    fin_cases i <;> simp [e, Matrix.toLpLin_apply, Fin.sum_univ_two]
  have h2 : ∀ i : Fin 2, (cfc Real.negMulLog D).toEuclideanLin (e i) =
      (Real.negMulLog (![a, b] i) : ℂ) • e i :=
    fun i ↦ hD.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog (heig i)
  rw [vonNeumannEntropy_def, h1]
  simp only [h2, inner_smul_right, e.inner_eq_ite, ↓reduceIte, mul_one, Fin.sum_univ_two]
  rfl

end QubitHelpers

/-! ### Section 2: Discrepancy 1 — Literal Haar-Average Cloning Fidelity and Qutrit Rescaling -/

section Discrepancy1

/-- Unconstrained Haar-average cloning fidelity `sup_σ ∫ dU ⟨ψ₀| U† σ U |ψ₀⟩` over all output
density matrices `σ`. -/
def haarCloneFidelity {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    Matrix (d × d) (d × d) ℂ → ℝ :=
  fun _ ↦ sSup { r : ℝ | ∃ σ : Matrix d d ℂ, σ.IsDensityMatrix ∧
    r = haarPureStateAverage (fun i ↦ if i = Classical.arbitrary d then 1 else 0) σ }

theorem haarCloneFidelity_def {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρAC : Matrix (d × d) (d × d) ℂ) :
    haarCloneFidelity ρAC =
      sSup { r : ℝ | ∃ σ : Matrix d d ℂ, σ.IsDensityMatrix ∧
        r = haarPureStateAverage (fun i ↦ if i = Classical.arbitrary d then 1 else 0) σ } := by
  rfl

/-- For every nonempty finite type `d` and every bipartite state `ρAC`, the unconstrained Haar
average equals `(Fintype.card d : ℝ)⁻¹`. -/
theorem haarCloneFidelity_eq_inv_card {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρAC : Matrix (d × d) (d × d) ℂ) :
    haarCloneFidelity ρAC = (Fintype.card d : ℝ)⁻¹ := by
  let ψ0 : d → ℂ := fun i ↦ if i = Classical.arbitrary d then 1 else 0
  have hψ0 : ∑ i : d, ‖ψ0 i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Classical.arbitrary d)]
    · simp [ψ0]
    · intro i _ hi
      simp [ψ0, hi]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hset :
      { r : ℝ | ∃ σ : Matrix d d ℂ, σ.IsDensityMatrix ∧ r = haarPureStateAverage ψ0 σ } =
        {(Fintype.card d : ℝ)⁻¹} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact haarPureStateAverage_eq_inv_card ψ0 hψ0 hσ
    · rintro rfl
      exact ⟨(Fintype.card d : ℝ)⁻¹ • 1, isDensityMatrix_inv_card_smul_one,
        (haarPureStateAverage_eq_inv_card ψ0 hψ0 isDensityMatrix_inv_card_smul_one).symm⟩
  rw [haarCloneFidelity_def, hset, csSup_singleton]

private lemma bellState_eq_maxEntangledState :
    bellState = maxEntangledState (Fin 2) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [bellState_apply, bellKet_apply, maxEntangledState_apply, inv_sqrt_two_mul_self_c]

/-- On three qubits (`Fin 2`), the state `ρ := bellState ⊗ₖ basis00Matrix` is a density matrix
with `q₁ = 1`, `haarPureStateAverage ket0 (marginalC ρ) = 1 / 2`, and `q₃ = 0`, so substituting the
unconstrained Haar average into `q₁² + q₂² + q₃²` yields `5 / 4 > 1`. -/
theorem erratum_haarCloneFidelity_qubit_exceeds_one :
    let ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      bellState ⊗ₖ basis00Matrix
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    ρ.IsDensityMatrix ∧
      q1TeleAdvantage (marginalAB ρ) = 1 ∧
      haarPureStateAverage ket0 (marginalC ρ) = 1 / 2 ∧
      q3Coherence (marginalA ρ) H = 0 ∧
      q1TeleAdvantage (marginalAB ρ) ^ 2 + haarPureStateAverage ket0 (marginalC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H ^ 2 = 5 / 4 ∧
      (1 : ℝ) < q1TeleAdvantage (marginalAB ρ) ^ 2 + haarPureStateAverage ket0 (marginalC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H ^ 2 := by
  intro ρ H
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_kronecker isDensityMatrix_bellState isDensityMatrix_basis00Matrix
  have hmAB : marginalAB ρ = bellState :=
    marginalAB_kronecker_right_trace_one bellState isDensityMatrix_basis00Matrix.trace
  have hq1 : q1TeleAdvantage (marginalAB ρ) = 1 := by
    rw [hmAB, bellState_eq_maxEntangledState]
    exact q1TeleAdvantage_maxEntangledState (by decide : 2 ≤ Fintype.card (Fin 2))
  have hket0 : ∑ i : Fin 2, ‖ket0 i‖ ^ 2 = 1 := by simp [Fin.sum_univ_two]
  have hhaar : haarPureStateAverage ket0 (marginalC ρ) = 1 / 2 := by
    rw [haarPureStateAverage_eq_inv_card ket0 hket0
      (Papers.arxiv_2506_11741.IsDensityMatrix.marginalC hρ), Fintype.card_fin]
    norm_num
  have hmA : marginalA ρ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [marginalA_def, hmAB, partialTraceRight_bellState]
  have hq3 : q3Coherence (marginalA ρ) H = 0 := by
    rw [hmA]
    simpa [Fintype.card_fin] using q3Coherence_inv_card_smul_one H
  refine ⟨hρ, hq1, hhaar, hq3, ?_, ?_⟩ <;> norm_num [hq1, hhaar, hq3]

/-- For `d n := Fin (n + 2)`, as `n → ∞`, `haarCloneFidelity` converges to `0` rather than `1`. -/
theorem erratum_haarCloneFidelity_tendsto_zero
    (ρAC : ∀ n : ℕ, Matrix (Fin (n + 2) × Fin (n + 2)) (Fin (n + 2) × Fin (n + 2)) ℂ) :
    Filter.Tendsto (fun n : ℕ ↦ haarCloneFidelity (ρAC n)) Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ haarCloneFidelity (ρAC n)) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ := by
    ext n
    rw [haarCloneFidelity_eq_inv_card, Fintype.card_fin]
    push_cast
    rfl
  rw [heq]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  simpa only [one_div] using tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop h1

/-- On two qutrits (`Fin 3`), the separable product state `|00⟩⟨00|` has `q1TeleAdvantage = 0` and
`teleFidelity = 1 / 2`, so the qubit-specialized expression `3 * teleFidelity ρAB - 2` evaluates to
`-(1 / 2) < 0`. -/
theorem erratum_cor1_three_mul_teleFidelity_sub_two_neg_fin3 :
    let ρAB : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      ketVec (fun p : Fin 3 × Fin 3 ↦ if p = (0, 0) then 1 else 0)
    ρAB.IsDensityMatrix ∧
      q1TeleAdvantage ρAB = 0 ∧
      3 * teleFidelity ρAB - 2 = -(1 / 2) ∧
      3 * teleFidelity ρAB - 2 < 0 := by
  intro ρAB
  let e0 : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have he0 : ∑ i : Fin 3, ‖e0 i‖ ^ 2 = 1 := by
    simp [e0, Fin.sum_univ_three]
  have hdm_e0 : (ketVec e0).IsDensityMatrix := isDensityMatrix_ketVec he0
  have hprod : ρAB = ketVec e0 ⊗ₖ ketVec e0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha₁ : a₁ = 0 <;> by_cases hb₁ : b₁ = 0 <;>
      by_cases ha₂ : a₂ = 0 <;> by_cases hb₂ : b₂ = 0 <;>
      simp [ρAB, e0, ketVec_apply, Matrix.kroneckerMap_apply, ha₁, hb₁, ha₂, hb₂]
  have hρAB : ρAB.IsDensityMatrix := hprod ▸ isDensityMatrix_kronecker hdm_e0 hdm_e0
  have hq1 : q1TeleAdvantage ρAB = 0 := by
    rw [hprod]
    exact q1TeleAdvantage_product_zero hdm_e0 hdm_e0
  have hlin := q1TeleAdvantage_eq_linear_teleFidelity (by decide : 2 ≤ Fintype.card (Fin 3)) ρAB
  rw [hq1, Fintype.card_fin] at hlin
  push_cast at hlin
  ring_nf at hlin
  have hfid : teleFidelity ρAB = 1 / 2 := by linarith
  refine ⟨hρAB, hq1, ?_, ?_⟩ <;> linarith

end Discrepancy1

/-! ### Section 3: Discrepancy 2 — Higher-Dimensional Violation of `q₁² + q₂² + q₃² ≤ 1` -/

section Discrepancy2

/-- Normalized three-ququart pure state vector `(|000⟩ + |110⟩) / √2` on `(Fin 4 × Fin 4) × Fin 4`
embedding a two-qubit Bell pair into a two-dimensional subspace of `ℂ⁴ ⊗ ℂ⁴`. -/
def fin4Bell0Ket : (Fin 4 × Fin 4) × Fin 4 → ℂ :=
  fun x ↦ if x = ((0, 0), 0) ∨ x = ((1, 1), 0) then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem fin4Bell0Ket_def :
    fin4Bell0Ket = fun x : (Fin 4 × Fin 4) × Fin 4 ↦
      if x = ((0, 0), 0) ∨ x = ((1, 1), 0) then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

@[simp, grind =]
theorem fin4Bell0Ket_apply (x : (Fin 4 × Fin 4) × Fin 4) :
    fin4Bell0Ket x =
      if x = ((0, 0), 0) ∨ x = ((1, 1), 0) then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

/-- Pure three-ququart density matrix `|ψ⟩⟨ψ|` associated with `fin4Bell0Ket`. -/
def fin4Bell0State : Matrix ((Fin 4 × Fin 4) × Fin 4) ((Fin 4 × Fin 4) × Fin 4) ℂ :=
  ketVec fin4Bell0Ket

theorem fin4Bell0State_def : fin4Bell0State = ketVec fin4Bell0Ket := by rfl

@[simp, grind =]
theorem fin4Bell0State_apply (x y : (Fin 4 × Fin 4) × Fin 4) :
    fin4Bell0State x y = fin4Bell0Ket x * star (fin4Bell0Ket y) := by rfl

/-- `fin4Bell0State` is a normalized three-ququart density matrix. -/
theorem isDensityMatrix_fin4Bell0State : fin4Bell0State.IsDensityMatrix := by
  rw [fin4Bell0State_def]; refine isDensityMatrix_ketVec ?_
  let s : Finset ((Fin 4 × Fin 4) × Fin 4) := {((0, 0), 0), ((1, 1), 0)}
  have hsub : ∑ x : (Fin 4 × Fin 4) × Fin 4, ‖fin4Bell0Ket x‖ ^ 2 =
      ∑ x ∈ s, ‖fin4Bell0Ket x‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_).symm
    have hx' : ¬(x = ((0, 0), 0) ∨ x = ((1, 1), 0)) := by simpa [s] using hx
    simp [fin4Bell0Ket_apply, hx']
  rw [hsub, Finset.sum_pair (by decide : (((0, 0), 0) : (Fin 4 × Fin 4) × Fin 4) ≠ ((1, 1), 0))]
  simp only [fin4Bell0Ket_apply, true_or, or_true, ↓reduceIte, norm_inv, Complex.norm_real,
    Real.norm_eq_abs]; norm_num

private lemma marginalAB_fin4Bell0State_apply (p q : Fin 4 × Fin 4) :
    marginalAB fin4Bell0State p q = fin4Bell0Ket (p, 0) * star (fin4Bell0Ket (q, 0)) := by
  rw [marginalAB_apply]
  refine Finset.sum_eq_single 0 (fun c _ hc ↦ ?_) (fun h0 ↦ (h0 (Finset.mem_univ 0)).elim)
  have hp : fin4Bell0Ket (p, c) = 0 := by simp [fin4Bell0Ket_apply, hc]
  rw [fin4Bell0State_apply, hp, zero_mul]

private lemma marginalA_fin4Bell0State :
    marginalA fin4Bell0State = Matrix.diagonal ![(2⁻¹ : ℂ), 2⁻¹, 0, 0] := by
  ext i j; rw [marginalA_def, Matrix.partialTraceRight_apply]
  simp_rw [marginalAB_fin4Bell0State_apply]
  fin_cases i <;> fin_cases j <;> simp [fin4Bell0Ket_apply, inv_sqrt_two_mul_self_c]

/-- On `Fin 4`, `marginalAB fin4Bell0State` achieves teleportation advantage at least `1 / 3`. -/
theorem q1TeleAdvantage_marginalAB_fin4Bell0State :
    1 / 3 ≤ q1TeleAdvantage (marginalAB fin4Bell0State) := by
  have hover : singletOverlap (1 : Matrix (Fin 4) (Fin 4) ℂ) (marginalAB fin4Bell0State) =
      1 / 2 := by
    rw [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
    have htr : (maxEntangledState (Fin 4) * marginalAB fin4Bell0State).trace = (2⁻¹ : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, maxEntangledState_apply,
        marginalAB_fin4Bell0State_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
        Fintype.card_fin, Nat.cast_ofNat, Complex.ofReal_ofNat]
      simp only [Fin.sum_univ_four, Fin.isValue, fin4Bell0Ket_apply, Prod.mk.injEq, and_self,
        and_true, (by decide : ¬((0 : Fin 4) = 1)), (by decide : ¬((1 : Fin 4) = 0)),
        (by decide : ¬((2 : Fin 4) = 0)), (by decide : ¬((2 : Fin 4) = 1)),
        (by decide : ¬((3 : Fin 4) = 0)), (by decide : ¬((3 : Fin 4) = 1)), or_false, false_or,
        ↓reduceIte, star_zero, mul_zero, zero_mul, add_zero]
      have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, RCLike.star_def, Complex.conj_ofReal]
      rw [hstar, inv_sqrt_two_mul_self_c]; norm_num
    rw [htr]; norm_num
  have hf : 1 / 2 ≤ maxSingletFraction (marginalAB fin4Bell0State) := by
    simpa [hover] using singletOverlap_le_maxSingletFraction (1 : Matrix.unitaryGroup (Fin 4) ℂ)
      (marginalAB fin4Bell0State)
  rw [q1TeleAdvantage_def, Fintype.card_fin]
  refine le_trans ?_ (le_max_right 0 _); push_cast; linarith

private lemma inner_basisFun_toEuclideanLin {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (i j : d) :
    ⟪EuclideanSpace.basisFun d ℂ i, M.toEuclideanLin (EuclideanSpace.basisFun d ℂ j)⟫_ℂ =
      M i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun x _ hx ↦ by
    simp [PiLp.single_apply, hx]).trans (by simp [PiLp.single_apply, Finset.sum_ite_eq'])

private lemma toEuclideanLin_marginalA_fin4Bell0State (i : Fin 4) :
    (marginalA fin4Bell0State).toEuclideanLin (EuclideanSpace.basisFun (Fin 4) ℂ i) =
      (![(2⁻¹ : ℝ), 2⁻¹, 0, 0] i : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ i := by
  rw [marginalA_fin4Bell0State]; ext k
  fin_cases i <;> fin_cases k <;> simp [Matrix.toLpLin_apply]

/-- Four-level Hermitian involution observable `|0⟩⟨2| + |2⟩⟨0| + |1⟩⟨3| + |3⟩⟨1|` on `Fin 4`. -/
def fin4BlockSwapObs : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0

theorem fin4BlockSwapObs_def :
    fin4BlockSwapObs = Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 :=
  by rfl

@[simp, grind =]
theorem fin4BlockSwapObs_apply (i j : Fin 4) :
    fin4BlockSwapObs i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 :=
  by rfl

/-- `fin4BlockSwapObs` is Hermitian. -/
theorem isHermitian_fin4BlockSwapObs : fin4BlockSwapObs.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma maxQuantumFisherInfo_fin4BlockSwapObs :
    maxQuantumFisherInfo fin4BlockSwapObs = 4 := by
  have hHH : fin4BlockSwapObs * fin4BlockSwapObs = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [maxQuantumFisherInfo_def]
  set S : Set ℝ :=
    { v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin 4), ‖ψ‖ = 1 ∧ v = pureStateVariance fin4BlockSwapObs ψ }
  have hub : ∀ v ∈ S, v ≤ 1 := by
    rintro v ⟨ψ, hψ, rfl⟩
    rw [pureStateVariance_def, hHH, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, hψ]
    simp only [RCLike.ofReal_one, one_pow, RCLike.one_re]
    linarith [sq_nonneg (RCLike.re ⟪ψ, fin4BlockSwapObs.toEuclideanLin ψ⟫_ℂ)]
  have hmem : (1 : ℝ) ∈ S := by
    let ψ₀ : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℂ 0
    have hnorm : ‖ψ₀‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.norm_eq_one 0
    refine ⟨ψ₀, hnorm, ?_⟩
    rw [pureStateVariance_def, hHH, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, hnorm, inner_basisFun_toEuclideanLin]; simp
  rw [le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem), mul_one]

private lemma q3Coherence_marginalA_fin4BlockSwapObs :
    q3Coherence (marginalA fin4Bell0State) fin4BlockSwapObs = 1 := by
  have hfq : quantumFisherInfo (marginalA fin4Bell0State) fin4BlockSwapObs = 4 := by
    rw [quantumFisherInfo_eq_sum_of_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℂ)
      ![(2⁻¹ : ℝ), 2⁻¹, 0, 0] toEuclideanLin_marginalA_fin4Bell0State]
    simp_rw [inner_basisFun_toEuclideanLin]; simp only [Fin.sum_univ_four]
    norm_num [fin4BlockSwapObs_apply]
  rw [q3Coherence_def, maxQuantumFisherInfo_fin4BlockSwapObs, hfq]; norm_num

/-- On `Fin 4` (`d = 4`), the pure three-ququart state `fin4Bell0State` and Hermitian observable
`fin4BlockSwapObs` achieve `resourceNorm fin4BlockSwapObs fin4Bell0State ≥ 10 / 9 > 1`, showing
that `q₁² + q₂² + q₃² ≤ 1` does not hold unconditionally beyond `d = 2`. -/
theorem erratum_thm1_fin4_exceeds_one :
    fin4Bell0State.IsDensityMatrix ∧ fin4BlockSwapObs.IsHermitian ∧
      10 / 9 ≤ resourceNorm fin4BlockSwapObs fin4Bell0State ∧
      1 < resourceNorm fin4BlockSwapObs fin4Bell0State := by
  have hq1 := q1TeleAdvantage_marginalAB_fin4Bell0State
  have hq1_sq : (1 / 9 : ℝ) ≤ q1TeleAdvantage (marginalAB fin4Bell0State) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hq1 2; linarith
  have hq2_sq : 0 ≤ q2CloneAdvantage (marginalAC fin4Bell0State) ^ 2 := sq_nonneg _
  have hq3 := q3Coherence_marginalA_fin4BlockSwapObs
  have hnorm : 10 / 9 ≤ resourceNorm fin4BlockSwapObs fin4Bell0State := by
    rw [resourceNorm_def, hq3]; linarith
  exact ⟨isDensityMatrix_fin4Bell0State, isHermitian_fin4BlockSwapObs, hnorm, by linarith⟩

/-- Four-level Hermitian observable `(|0⟩⟨2| + |2⟩⟨0|) + (19/20)(|1⟩⟨3| + |3⟩⟨1|)` on `Fin 4`
with non-degenerate spectrum `{1, 19/20, -19/20, -1}`. -/
def fin4SimpleSpecObs : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 19 / 20 else 0

theorem fin4SimpleSpecObs_def :
    fin4SimpleSpecObs = Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 19 / 20 else 0 := by rfl

@[simp, grind =]
theorem fin4SimpleSpecObs_apply (i j : Fin 4) :
    fin4SimpleSpecObs i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 19 / 20 else 0 := by rfl

/-- `fin4SimpleSpecObs` is Hermitian. -/
theorem isHermitian_fin4SimpleSpecObs : fin4SimpleSpecObs.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exists_eigenvalue_eq_of_mulVec_smul {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {v : d → ℂ} {k : d} (hvk : v k ≠ 0) {μ : ℝ}
    (heig : H *ᵥ v = (μ : ℂ) • v) : ∃ i : d, hH.eigenvalues i = μ := by
  set b := hH.eigenvectorBasis
  let w : EuclideanSpace ℂ d := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hvk (by simpa [w] using congrArg (fun x ↦ x.ofLp k) h0)
  have hex : ∃ i : d, ⟪b i, w⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall; apply hw_ne; rw [← b.sum_repr' w]; simp [hall]
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  have hlin : H.toEuclideanLin w = (μ : ℂ) • w := by
    ext j; simpa [w, Matrix.toLpLin_apply] using congrFun heig j
  have h1 : ⟪b i, H.toEuclideanLin w⟫_ℂ = (μ : ℂ) * ⟪b i, w⟫_ℂ := by rw [hlin, inner_smul_right]
  have h2 : ⟪b i, H.toEuclideanLin w⟫_ℂ = (hH.eigenvalues i : ℂ) * ⟪b i, w⟫_ℂ := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (b i) w,
      hH.toEuclideanLin_eigenvectorBasis i, inner_smul_left, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal]
  exact Complex.ofReal_injective (mul_right_cancel₀ hi (h2.symm.trans h1))

private lemma injective_eigenvalues_fin4SimpleSpecObs :
    Function.Injective isHermitian_fin4SimpleSpecObs.eigenvalues := by
  set hH := isHermitian_fin4SimpleSpecObs
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_of_mulVec_smul hH (v := ![1, 0, 1, 0]) (k := 0)
    (by simp) (μ := 1) (by ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct])
  obtain ⟨i₁, hi₁⟩ := exists_eigenvalue_eq_of_mulVec_smul hH (v := ![1, 0, -1, 0]) (k := 0)
    (by simp) (μ := -1) (by ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct])
  obtain ⟨i₂, hi₂⟩ := exists_eigenvalue_eq_of_mulVec_smul hH (v := ![0, 1, 0, 1]) (k := 1)
    (by simp) (μ := 19 / 20) (by ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct])
  obtain ⟨i₃, hi₃⟩ := exists_eigenvalue_eq_of_mulVec_smul hH (v := ![0, 1, 0, -1]) (k := 1)
    (by simp) (μ := -(19 / 20)) (by ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct])
  let g : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
  have hcomp_inj : Function.Injective (hH.eigenvalues ∘ g) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | (dsimp [g] at hab; linarith [hi₀, hi₁, hi₂, hi₃])
  have hg_surj : Function.Surjective g := Finite.surjective_of_injective hcomp_inj.of_comp
  intro x y hxy
  obtain ⟨a, rfl⟩ := hg_surj x
  obtain ⟨b, rfl⟩ := hg_surj y
  exact congrArg g (hcomp_inj hxy)

private lemma maxQuantumFisherInfo_fin4SimpleSpecObs :
    maxQuantumFisherInfo fin4SimpleSpecObs = 4 := by
  let d : Fin 4 → ℂ := fun i ↦ if i = 0 ∨ i = 2 then 1 else ((361 / 400 : ℝ) : ℂ)
  have hHH : fin4SimpleSpecObs * fin4SimpleSpecObs = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, Matrix.mul_apply, fin4SimpleSpecObs_apply] <;> norm_num
  rw [maxQuantumFisherInfo_def]
  set S : Set ℝ :=
    { v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin 4), ‖ψ‖ = 1 ∧ v = pureStateVariance fin4SimpleSpecObs ψ }
  have hub : ∀ v ∈ S, v ≤ 1 := by
    rintro v ⟨ψ, hψ, rfl⟩
    rw [pureStateVariance_def, hHH]
    have hquad : RCLike.re ⟪ψ, (Matrix.diagonal d).toEuclideanLin ψ⟫_ℂ =
        ‖ψ.ofLp 0‖ ^ 2 + (361 / 400 : ℝ) * ‖ψ.ofLp 1‖ ^ 2 +
          ‖ψ.ofLp 2‖ ^ 2 + (361 / 400 : ℝ) * ‖ψ.ofLp 3‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [d, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.sum_univ_four,
        Fin.isValue, Pi.star_apply, true_or, or_true, (by decide : ¬((1 : Fin 4) = 0)),
        (by decide : ¬((1 : Fin 4) = 2)), (by decide : ¬((3 : Fin 4) = 0)),
        (by decide : ¬((3 : Fin 4) = 2)), or_self, ↓reduceIte, one_mul]
      have hnorm_re : ∀ z : ℂ, RCLike.re (z * star z) = ‖z‖ ^ 2 := fun z ↦ by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
          Complex.ofReal_re]
      have hmul_re : ∀ (r : ℝ) (z : ℂ), RCLike.re ((r : ℂ) * z * star z) = r * ‖z‖ ^ 2 :=
        fun r z ↦ by
          rw [mul_assoc, ← Complex.real_smul, RCLike.smul_re, hnorm_re]
      simp only [map_add, hnorm_re, hmul_re]
    have hnsq : ‖ψ.ofLp 0‖ ^ 2 + ‖ψ.ofLp 1‖ ^ 2 + ‖ψ.ofLp 2‖ ^ 2 + ‖ψ.ofLp 3‖ ^ 2 = 1 := by
      have h2 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h2
      linarith
    rw [hquad]
    nlinarith [sq_nonneg ‖ψ.ofLp 1‖, sq_nonneg ‖ψ.ofLp 3‖,
      sq_nonneg (RCLike.re ⟪ψ, fin4SimpleSpecObs.toEuclideanLin ψ⟫_ℂ)]
  have hmem : (1 : ℝ) ∈ S := by
    let ψ₀ : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℂ 0
    have hnorm : ‖ψ₀‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.norm_eq_one 0
    refine ⟨ψ₀, hnorm, ?_⟩
    rw [pureStateVariance_def, hHH, inner_basisFun_toEuclideanLin, inner_basisFun_toEuclideanLin]
    simp [d]
  rw [le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem), mul_one]

private lemma q3Coherence_marginalA_fin4SimpleSpecObs :
    q3Coherence (marginalA fin4Bell0State) fin4SimpleSpecObs = 761 / 800 := by
  have hfq : quantumFisherInfo (marginalA fin4Bell0State) fin4SimpleSpecObs = 761 / 200 := by
    rw [quantumFisherInfo_eq_sum_of_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℂ)
      ![(2⁻¹ : ℝ), 2⁻¹, 0, 0] toEuclideanLin_marginalA_fin4Bell0State]
    simp_rw [inner_basisFun_toEuclideanLin]
    simp only [Fin.sum_univ_four]
    norm_num [fin4SimpleSpecObs_apply]
  rw [q3Coherence_def, maxQuantumFisherInfo_fin4SimpleSpecObs, hfq]
  norm_num

/-- On `Fin 4` (`d = 4`), `fin4SimpleSpecObs` has non-degenerate (simple) spectrum and the pure
state `fin4Bell0State` achieves `resourceNorm fin4SimpleSpecObs fin4Bell0State ≥ 5852089 / 5760000
> 1`, demonstrating that `q₁² + q₂² + q₃² ≤ 1` fails even for simple-spectrum coherence generators.
-/
theorem erratum_thm1_fin4_simple_spectrum_exceeds_one :
    fin4Bell0State.IsDensityMatrix ∧
      ∃ hH : fin4SimpleSpecObs.IsHermitian,
        Function.Injective hH.eigenvalues ∧
        5852089 / 5760000 ≤ resourceNorm fin4SimpleSpecObs fin4Bell0State ∧
        1 < resourceNorm fin4SimpleSpecObs fin4Bell0State := by
  have hq1 := q1TeleAdvantage_marginalAB_fin4Bell0State
  have hq1_sq : (1 / 9 : ℝ) ≤ q1TeleAdvantage (marginalAB fin4Bell0State) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hq1 2
    linarith
  have hq2_sq : 0 ≤ q2CloneAdvantage (marginalAC fin4Bell0State) ^ 2 := sq_nonneg _
  have hq3 := q3Coherence_marginalA_fin4SimpleSpecObs
  have hnorm : 5852089 / 5760000 ≤ resourceNorm fin4SimpleSpecObs fin4Bell0State := by
    rw [resourceNorm_def, hq3]
    linarith
  exact ⟨isDensityMatrix_fin4Bell0State, isHermitian_fin4SimpleSpecObs,
    injective_eigenvalues_fin4SimpleSpecObs, hnorm, by linarith⟩

end Discrepancy2

/-! ### Section 4: Discrepancy 3 — Non-Convexity, Proper Inclusion, and Non-Affinity -/

section Discrepancy3

/-- For every qubit matrix `H`, `(1, 0, 0)` and `(0, 1, 0)` belong to `achievableResourceSet H`,
their convex combination `(5 / 6, 1 / 6, 0)` does not belong to `achievableResourceSet H`, and hence
`achievableResourceSet H` is not convex. -/
theorem erratum_cor2_not_convex_achievableResourceSet (H : Matrix (Fin 2) (Fin 2) ℂ) :
    (1, 0, 0) ∈ achievableResourceSet H ∧ (0, 1, 0) ∈ achievableResourceSet H ∧
      (5 / 6, 1 / 6, 0) ∉ achievableResourceSet H ∧ ¬ Convex ℝ (achievableResourceSet H) := by
  obtain ⟨hρ1, _, _, _, hprof1, _⟩ := qirc_tight_tele H isDensityMatrix_basis00Matrix
  obtain ⟨hρ2, _, _, _, hprof2, _⟩ := qirc_tight_clone H isDensityMatrix_basis00Matrix
  have h100 : (1, 0, 0) ∈ achievableResourceSet H := by
    rw [achievableResourceSet_def]; exact ⟨_, hρ1, hprof1.symm⟩
  have h010 : (0, 1, 0) ∈ achievableResourceSet H := by
    rw [achievableResourceSet_def]; exact ⟨_, hρ2, hprof2.symm⟩
  have hnotmem : (5 / 6, 1 / 6, 0) ∉ achievableResourceSet H := by
    rw [achievableResourceSet_def]; rintro ⟨ρ, hρ, hq⟩; rw [resourceProfile_def] at hq
    have hq1 : q1TeleAdvantage (marginalAB ρ) = 5 / 6 := (congrArg Prod.fst hq).symm
    have hq2 : q2CloneAdvantage (marginalAC ρ) = 1 / 6 :=
      (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hq).symm
    rw [q1TeleAdvantage_def, Fintype.card_fin] at hq1; push_cast at hq1
    have hfAB : maxSingletFraction (marginalAB ρ) = 11 / 12 := by
      rcases max_choice 0 ((2 * maxSingletFraction (marginalAB ρ) - 1) / (2 - 1)) with
        hmax | hmax <;> rw [hmax] at hq1
      · norm_num at hq1
      · linarith
    rw [q2CloneAdvantage_def, q1TeleAdvantage_def, Fintype.card_fin] at hq2; push_cast at hq2
    have hfAC : maxSingletFraction (marginalAC ρ) = 7 / 12 := by
      rcases max_choice 0 ((2 * maxSingletFraction (marginalAC ρ) - 1) / (2 - 1)) with
        hmax | hmax <;> rw [hmax] at hq2
      · norm_num at hq2
      · linarith
    have hmono := two_mul_maxSingletFraction_add_le hρ; linarith
  refine ⟨h100, h010, hnotmem, fun hconv ↦ hnotmem ?_⟩
  have hcomb : (5 / 6 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      (1 / 6 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (5 / 6, 1 / 6, 0) := by ext <;> norm_num
  rw [← hcomb]; exact hconv h100 h010 (by norm_num) (by norm_num) (by norm_num)

/-- The point `(1 / 2, 0, √3 / 2)` lies in `[0, 1]³` with unit Euclidean norm, yet lies outside
`achievableResourceSet H` for every Hermitian qubit observable `H`. -/
theorem erratum_cor2_strict_subset_unitBall :
    let q : ℝ × ℝ × ℝ := (1 / 2, 0, Real.sqrt 3 / 2)
    0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 ∧
      q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧
      ∀ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian → q ∉ achievableResourceSet H := by
  intro q
  have hsqrt_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt_le : Real.sqrt 3 ≤ 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  refine ⟨by norm_num, by norm_num, le_rfl, zero_le_one, by positivity,
    by dsimp only [q]; linarith, ?_, ?_⟩
  · dsimp only [q]; rw [div_pow (Real.sqrt 3) 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  · intro H hH hmem
    rw [achievableResourceSet_def] at hmem; rcases hmem with ⟨ρ, hρ, hq⟩
    rw [resourceProfile_def] at hq
    have hq1 : q1TeleAdvantage (marginalAB ρ) = 1 / 2 := (congrArg Prod.fst hq).symm
    have hq3 : q3Coherence (marginalA ρ) H = Real.sqrt 3 / 2 :=
      (congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hq).symm
    have hle := qirc_strong_inequality hρ hH
    have hq2_nn : 0 ≤ q2CloneAdvantage (marginalAC ρ) ^ 2 := sq_nonneg _
    rw [hq1, hq3] at hle
    have hsqrt_le' : Real.sqrt 3 ≤ 3 / 2 := by linarith
    have hsq : Real.sqrt 3 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hsqrt_pos hsqrt_le' 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq; norm_num at hsq

private lemma inner_toEuclideanLin_eq_conjTranspose_mul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) (M : Matrix d d ℂ) (i j : d) :
    ⟪hA.eigenvectorBasis i, M.toEuclideanLin (hA.eigenvectorBasis j)⟫_ℂ =
      ((hA.eigenvectorUnitary : Matrix d d ℂ)ᴴ * M *
        (hA.eigenvectorUnitary : Matrix d d ℂ)) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hic : (hA.eigenvectorUnitary : Matrix d d ℂ)ᴴ i c =
      star ((hA.eigenvectorBasis i).ofLp c) := rfl
  have hrj : (hA.eigenvectorUnitary : Matrix d d ℂ) r j = (hA.eigenvectorBasis j).ofLp r := rfl
  have hstar : (star (hA.eigenvectorBasis i).ofLp) c = star ((hA.eigenvectorBasis i).ofLp c) := rfl
  rw [hic, hrj, hstar]; ring

private lemma quantumFisherInfo_eq_re_trace_mul_sq_of_sld {d : Type*} [Fintype d] [DecidableEq d]
    {ρ H L : Matrix d d ℂ} (hρ : ρ.PosDef) (hH : H.IsHermitian)
    (hsld : ρ * L + L * ρ = (2 * Complex.I) • (ρ * H - H * ρ)) :
    quantumFisherInfo ρ H = RCLike.re (ρ * L * L).trace := by
  have hρH : ρ.IsHermitian := hρ.isHermitian
  obtain ⟨U, hU⟩ : ∃ U : Matrix d d ℂ, U = hρH.eigenvectorUnitary := ⟨_, rfl⟩
  set lam : d → ℝ := hρH.eigenvalues
  obtain ⟨D, hD⟩ : ∃ D : Matrix d d ℂ, D = Matrix.diagonal (Complex.ofReal ∘ lam) := ⟨_, rfl⟩
  obtain ⟨Lt, hLt⟩ : ∃ Lt : Matrix d d ℂ, Lt = Uᴴ * L * U := ⟨_, rfl⟩
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Matrix d d ℂ, Ht = Uᴴ * H * U := ⟨_, rfl⟩
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hρH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hρH.eigenvectorUnitary
  have hUU'_mul : ∀ A : Matrix d d ℂ, U * (Uᴴ * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hspec : ρ = U * D * Uᴴ := by
    have hs := hρH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, ← hU, ← hD] at hs
  have hUρU : Uᴴ * ρ * U = D := by
    rw [hspec]; simp only [Matrix.mul_assoc]
    rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hconj_eq : D * Lt + Lt * D = (2 * Complex.I) • (D * Ht - Ht * D) := by
    have h1 : Uᴴ * (ρ * L + L * ρ) * U = D * Lt + Lt * D := by
      rw [← hUρU, hLt]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hUU'_mul]
    have h2 : Uᴴ * ((2 * Complex.I) • (ρ * H - H * ρ)) * U =
        (2 * Complex.I) • (D * Ht - Ht * D) := by
      rw [← hUρU, hHt]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc, hUU'_mul]
    rw [← h1, ← h2, hsld]
  have hsld_eq : sldOperator ρ H = L := by
    rw [sldOperator_of_isHermitian hρH, ← hU]
    suffices hmat :
        (Matrix.of fun i j ↦
          if lam i + lam j = 0 then 0
          else (2 : ℂ) * Complex.I * ((lam i - lam j : ℝ) : ℂ) / ((lam i + lam j : ℝ) : ℂ) *
            ⟪hρH.eigenvectorBasis i, H.toEuclideanLin (hρH.eigenvectorBasis j)⟫_ℂ) = Lt by
      rw [hmat, hLt]; simp only [Matrix.mul_assoc, hUU'_mul, hUU', Matrix.mul_one]
    ext i j
    have hsum_pos : 0 < lam i + lam j := add_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)
    have hsum_c : ((lam i : ℂ) + (lam j : ℂ)) ≠ 0 := by exact_mod_cast hsum_pos.ne'
    have hij := congr_fun₂ hconj_eq i j
    rw [hD] at hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Function.comp_apply, smul_eq_mul] at hij
    have h1 : ((lam i : ℂ) + (lam j : ℂ)) * Lt i j =
        (2 : ℂ) * Complex.I * ((lam i : ℂ) - (lam j : ℂ)) * Ht i j := by linear_combination hij
    have hij_inner :
        ⟪hρH.eigenvectorBasis i, H.toEuclideanLin (hρH.eigenvectorBasis j)⟫_ℂ = Ht i j := by
      rw [hHt, hU]; exact inner_toEuclideanLin_eq_conjTranspose_mul hρH H i j
    simp only [Matrix.of_apply, hsum_pos.ne', ↓reduceIte, hij_inner]; push_cast
    calc (2 : ℂ) * Complex.I * ((lam i : ℂ) - (lam j : ℂ)) / ((lam i : ℂ) + (lam j : ℂ)) * Ht i j
        = ((2 : ℂ) * Complex.I * ((lam i : ℂ) - (lam j : ℂ)) * Ht i j) /
            ((lam i : ℂ) + (lam j : ℂ)) := by ring
      _ = (((lam i : ℂ) + (lam j : ℂ)) * Lt i j) / ((lam i : ℂ) + (lam j : ℂ)) := by rw [h1]
      _ = Lt i j := by field_simp [hsum_c]
  rw [← sld_variational_eq hρ.posSemidef hH, hsld_eq]
  have htr_two : (2 : ℝ) * RCLike.re (Complex.I • (ρ * H - H * ρ) * L).trace =
      2 * RCLike.re (ρ * L * L).trace := by
    have hc : ((2 : ℝ) : ℂ) * (Complex.I • (ρ * H - H * ρ) * L).trace =
        ((2 * Complex.I) • (ρ * H - H * ρ) * L).trace := by
      rw [Complex.ofReal_ofNat, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, smul_smul]
    have hre : (2 : ℝ) * RCLike.re (Complex.I • (ρ * H - H * ρ) * L).trace =
        RCLike.re (((2 : ℝ) : ℂ) * (Complex.I • (ρ * H - H * ρ) * L).trace) := by
      rw [← Complex.real_smul, RCLike.smul_re]
    rw [hre, hc, ← hsld, Matrix.add_mul, Matrix.trace_add, map_add,
      (Matrix.trace_mul_cycle ρ L L).symm]; ring
  linarith

/-- The resource map `ρ ↦ resourceProfile H ρ` is not affine: for `ρ₁ := plus00State` and
`ρ₂ := basis000State` with `H = TauCeti.pauli ![0, 0, 1]`, at `λ = 1 / 2` we have
`q₃(marginalA ((1/2) • ρ₁ + (1/2) • ρ₂), H) = 1 / 4 ≠ 1 / 2`. -/
theorem erratum_cor2_resourceMap_not_affine :
    let ρ₁ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := plus00State
    let ρ₂ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := basis000State
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧
      q3Coherence (marginalA ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂)) H ≠
        (1 / 2 : ℝ) * q3Coherence (marginalA ρ₁) H +
          (1 / 2 : ℝ) * q3Coherence (marginalA ρ₂) H := by
  intro ρ₁ ρ₂ H
  have hρ₁ : ρ₁.IsDensityMatrix := isDensityMatrix_plus00State
  have hρ₂ : ρ₂.IsDensityMatrix := isDensityMatrix_basis000State
  have hm1 : marginalA ρ₁ = ketPlusState :=
    marginalA_kronecker_triple ketPlusState isDensityMatrix_basis00Matrix.trace
      isDensityMatrix_basis00Matrix.trace
  have hm2 : marginalA ρ₂ = basis00Matrix :=
    marginalA_kronecker_triple basis00Matrix isDensityMatrix_basis00Matrix.trace
      isDensityMatrix_basis00Matrix.trace
  have hq3_1 : q3Coherence (marginalA ρ₁) H = 1 := hm1 ▸ q3Coherence_ketPlusState_pauliZ
  have hq3_2 : q3Coherence (marginalA ρ₂) H = 0 := by
    rw [hm2]
    have hdiag : basis00Matrix = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [basis00Matrix_apply]
    rw [hdiag]; exact q3Coherence_diagonal_pauliZ 1 0
  set M : Matrix (Fin 2) (Fin 2) ℂ := marginalA ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂)
  have hM_eq : M = (1 / 2 : ℝ) • ketPlusState + (1 / 2 : ℝ) • basis00Matrix := by
    rw [← hm1, ← hm2]; ext a₁ a₂; simp [M, marginalA_apply, Finset.sum_add_distrib]
  have hM_herm : M.IsHermitian := by
    rw [hM_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, ketPlusState_apply, basis00Matrix_apply]
  have hM_pos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (M *ᵥ x) =
        (((1 / 2 : ℝ) * ‖x 0‖ ^ 2 + (1 / 4 : ℝ) * ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
      have h00 : M 0 0 = 3 / 4 := by rw [hM_eq]; simp [inv_sqrt_two_mul_self_c]; norm_num
      have h01 : M 0 1 = 1 / 4 := by rw [hM_eq]; simp [inv_sqrt_two_mul_self_c]; norm_num
      have h10 : M 1 0 = 1 / 4 := by rw [hM_eq]; simp [inv_sqrt_two_mul_self_c]; norm_num
      have h11 : M 1 1 = 1 / 4 := by rw [hM_eq]; simp [inv_sqrt_two_mul_self_c]; norm_num
      have hn0 : ((‖x 0‖ : ℂ) ^ 2) = star (x 0) * x 0 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hn01 : ((‖x 0 + x 1‖ : ℂ) ^ 2) = star (x 0 + x 1) * (x 0 + x 1) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      push_cast; rw [hn0, hn01]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, h00, h01, h10, h11,
        star_add]
      ring
    rw [hquad]
    have hpos_r : (0 : ℝ) < (1 / 2 : ℝ) * ‖x 0‖ ^ 2 + (1 / 4 : ℝ) * ‖x 0 + x 1‖ ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 0 + x 1‖]
      have hx01 : ‖x 0 + x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 0 + x 1‖]
      have hx0' : x 0 = 0 := norm_eq_zero.mp hx0
      have hx1' : x 1 = 0 := by simpa [hx0'] using norm_eq_zero.mp hx01
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    exact_mod_cast hpos_r
  set L : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
  have hH : H.IsHermitian := TauCeti.isHermitian_pauli _
  have hsld : M * L + L * M = (2 * Complex.I) • (M * H - H * M) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [hM_eq, L, H, TauCeti.pauli_apply, ketPlusState_apply, basis00Matrix_apply,
        inv_sqrt_two_mul_self_c] <;> ring
  have hLL : L * L = 1 := by rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  have htr_MLL : RCLike.re (M * L * L).trace = 1 := by
    rw [Matrix.mul_assoc, hLL, Matrix.mul_one, hM_eq]
    simp [Matrix.trace, Fin.sum_univ_two, ketPlusState_apply, basis00Matrix_apply,
      inv_sqrt_two_mul_self_c]; norm_num
  have hfq_M : quantumFisherInfo M H = 1 :=
    (quantumFisherInfo_eq_re_trace_mul_sq_of_sld hM_pos hH hsld).trans htr_MLL
  have hq3_M : q3Coherence M H = 1 / 4 := by
    rw [q3Coherence_def, maxQuantumFisherInfo_pauliZ, hfq_M]; norm_num
  refine ⟨hρ₁, hρ₂, ?_⟩
  rw [hq3_M, hq3_1, hq3_2]; norm_num

end Discrepancy3

/-! ### Section 5: Discrepancy 7 — Entropic Upper Bounds for Fisher Information and Pure States -/

section Discrepancy7

/-- For the single-qubit mixture `ρA := (3 / 4) |+⟩⟨+| + (1 / 4) |-⟩⟨-|` and Pauli-Z generator `H`,
both `maxQuantumFisherInfo H = 4` and `4 * Var_ρA(H) = 4`, yet
`maxQuantumFisherInfo H * (1 - S(ρA) / log 2) = log(27 / 16) / log 2 < 1 = quantumFisherInfo ρA H`.
-/
theorem erratum_appendixA2_qfi_entropy_bound :
    let ρA : Matrix (Fin 2) (Fin 2) ℂ := (3 / 4 : ℝ) • ketPlusState + (1 / 4 : ℝ) • ketMinusState
    let H : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    ρA.IsDensityMatrix ∧ H.IsHermitian ∧ maxQuantumFisherInfo H = 4 ∧
      4 * (RCLike.re (ρA * (H * H)).trace - (RCLike.re (ρA * H).trace) ^ 2) = 4 ∧
      maxQuantumFisherInfo H * (1 - ρA.vonNeumannEntropy / Real.log (Fintype.card (Fin 2))) <
        quantumFisherInfo ρA H := by
  intro ρA H
  have hρA : ρA.IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix isDensityMatrix_ketPlusState isDensityMatrix_ketMinusState
      (by norm_num) (by norm_num) (by norm_num)
  have hH : H.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]
  have hmax : maxQuantumFisherInfo H = 4 := maxQuantumFisherInfo_pauliZ
  have hHH : H * H = 1 := by rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  have hH_diag : H = Matrix.diagonal ![(1 : ℂ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, TauCeti.pauli_apply]
  have htrH : (ρA * H).trace = 0 := by
    rw [hH_diag, Matrix.trace]
    simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, ρA, Matrix.add_apply, Matrix.smul_apply,
      ketPlusState_apply, ketMinusState_apply, ketPlus_apply, ketMinus_apply, ↓reduceIte,
      (by decide : ¬((1 : Fin 2) = 0)), star_neg, mul_neg]
    ring
  have hvar4 : 4 * (RCLike.re (ρA * (H * H)).trace - (RCLike.re (ρA * H).trace) ^ 2) = 4 := by
    rw [hHH, Matrix.mul_one, hρA.re_trace, htrH, RCLike.zero_re]; norm_num
  have hfq : quantumFisherInfo ρA H = 1 := by
    have hdecomp : ρA = (3 / 4 : ℝ) • ketPlusState + (1 - 3 / 4 : ℝ) • ketMinusState := by
      dsimp only [ρA]; congr 2; norm_num
    rw [hdecomp, quantumFisherInfo_plusMinusMixture_pauliZ (3 / 4)]; norm_num
  have hconj :
      hadamardMatrix * Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)] *
        hadamardMatrixᴴ = ρA := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ρA, Complex.real_smul] <;> ring
  have hW : hadamardMatrixᴴ * hadamardMatrix = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hadamardMatrix_mem_unitaryGroup
  have hent : ρA.vonNeumannEntropy = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
      vonNeumannEntropy_diagonal_fin2, Real.negMulLog, Real.negMulLog]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; norm_num
    have hlog34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), hlog4]
    have hlog14 : Real.log (1 / 4) = -(2 * Real.log 2) := by rw [one_div, Real.log_inv, hlog4]
    rw [hlog34, hlog14]; ring
  refine ⟨hρA, hH, hmax, hvar4, ?_⟩
  rw [hmax, hfq, hent, Fintype.card_fin, Nat.cast_ofNat]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsimp : 4 * (1 - (2 * Real.log 2 - 3 / 4 * Real.log 3) / Real.log 2) =
      (3 * Real.log 3 - 4 * Real.log 2) / Real.log 2 := by field_simp [hlog2.ne']; ring
  rw [hsimp, div_lt_one hlog2]
  have h27_32 : Real.log ((3 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h27_32
  push_cast at h27_32; linarith

/-- For the normalized three-qubit pure state `ψ = (399 / 401) |000⟩ + (40 / 401) |110⟩` and
`ρ := ketVec ψ`, the linear correlation sum `q₁(ρ_AB) + q₂(ρ_AC)` strictly exceeds the entropic
expression `2 * S(ρ_A) / log 2`. -/
theorem erratum_appendixA2_pure_q1_add_q2_entropy_bound :
    let ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun x ↦
      if x = ((0, 0), 0) then 399 / 401 else if x = ((1, 1), 0) then 40 / 401 else 0
    let ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := ketVec ψ
    (∑ x, ‖ψ x‖ ^ 2 = 1) ∧ ρ.IsDensityMatrix ∧
      2 * ((marginalA ρ).vonNeumannEntropy / Real.log (Fintype.card (Fin 2))) <
        q1TeleAdvantage (marginalAB ρ) + q2CloneAdvantage (marginalAC ρ) := by
  intro ψ ρ
  have hψ : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ψ]; norm_num
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_ketVec hψ
  have hover : singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) (marginalAB ρ) = 192721 / 321602 := by
    rw [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, maxEntangledState_apply,
      marginalAB_apply, ρ, ketVec_apply, ψ, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hf : 192721 / 321602 ≤ maxSingletFraction (marginalAB ρ) := by
    simpa [hover] using singletOverlap_le_maxSingletFraction (1 : Matrix.unitaryGroup (Fin 2) ℂ)
      (marginalAB ρ)
  have hq1 : 31920 / 160801 ≤ q1TeleAdvantage (marginalAB ρ) := by
    rw [q1TeleAdvantage_def, Fintype.card_fin]
    refine le_trans ?_ (le_max_right 0 _); push_cast; linarith
  have hq2 : 0 ≤ q2CloneAdvantage (marginalAC ρ) := q2CloneAdvantage_nonneg _
  set p : ℝ := 1600 / 160801
  have hp_pos : 0 < p := by norm_num [p]
  have h1p_pos : 0 < 1 - p := by norm_num [p]
  have hmA : marginalA ρ = Matrix.diagonal ![((1 - p : ℝ) : ℂ), ((p : ℝ) : ℂ)] := by
    have hs399 : (starRingEnd ℂ) 399 = 399 := by simpa using Complex.conj_ofReal 399
    have hs40 : (starRingEnd ℂ) 40 = 40 := by simpa using Complex.conj_ofReal 40
    have hs401 : (starRingEnd ℂ) 401 = 401 := by simpa using Complex.conj_ofReal 401
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, ψ, p, hs399, hs40, hs401, marginalA_apply, ketVec_apply, Fin.sum_univ_two] <;>
      norm_num
  have hent_eq : (marginalA ρ).vonNeumannEntropy =
      Real.negMulLog (1 - p) + Real.negMulLog p := by rw [hmA, vonNeumannEntropy_diagonal_fin2]
  have hbound1 : Real.negMulLog (1 - p) ≤ p := by
    have hneg1 : Real.negMulLog (1 - p) = (1 - p) * (-Real.log (1 - p)) := by
      rw [Real.negMulLog]; ring
    rw [hneg1, ← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
    have hmul := mul_le_mul_of_nonneg_left hle h1p_pos.le
    have hrhs : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp [h1p_pos.ne']; ring
    linarith
  have hbound2 : Real.negMulLog p < 5 * p := by
    have hneg2 : Real.negMulLog p = p * (-Real.log p) := by rw [Real.negMulLog]; ring
    rw [hneg2, ← Real.log_inv]
    have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp5 : (27 / 10 : ℝ) ^ (5 : ℕ) < Real.exp 5 := by
      have hp5 : (27 / 10 : ℝ) ^ (5 : ℕ) < Real.exp 1 ^ (5 : ℕ) :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
      have he5 : Real.exp 1 ^ (5 : ℕ) = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hpinv : p⁻¹ < Real.exp 5 := by
      have hnum : p⁻¹ < (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num [p]
      linarith
    have hlog5 : Real.log p⁻¹ < 5 := (Real.log_lt_iff_lt_exp (inv_pos.mpr hp_pos)).mpr hpinv
    nlinarith
  have hent_lt : (marginalA ρ).vonNeumannEntropy < 9600 / 160801 :=
    calc (marginalA ρ).vonNeumannEntropy
        = Real.negMulLog (1 - p) + Real.negMulLog p := hent_eq
      _ < p + 5 * p := add_lt_add_of_le_of_lt hbound1 hbound2
      _ = 9600 / 160801 := by norm_num [p]
  refine ⟨hψ, hρ, ?_⟩
  rw [Fintype.card_fin, Nat.cast_ofNat, ← mul_div_assoc]
  have hlog2_lb : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [div_lt_iff₀ hlog2_pos]
  nlinarith

end Discrepancy7

end Papers.arxiv_2506_11741
