module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuradha Mahasinghe, Kaushika De Silva,
   Xavier Cadet, Peter Chin, Frederic Cadet, Jingbo Wang, "Hermitian Matrix Function Synthesis
   without Block-Encoding", arXiv:2512.18249, https://arxiv.org/abs/2512.18249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2512_18249.GQSP
public import Papers.arxiv_2512_18249.SymmetricPolynomial

import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases

/-!
# Block-Encoding-Free GQSP Circuit Analysis for Hermitian Matrix Functions

This module formalizes the quantum circuit construction, state evolution, post-selection,
measurement probability analysis, normalization discrepancy counterexamples, and joint non-vacuity
witnesses of `arXiv:2512.18249` (`main.tex`, Section 3.2 and
Figure 1, lines 444–514).

## Main definitions

* `Papers.arxiv_2512_18249.hadamardFirstQubit`: the Hadamard gate
  $(H \otimes I_2) \otimes I_\iota$ acting on the first ancilla qubit.
* `Papers.arxiv_2512_18249.ctrlMux`: the multiplexed controlled unitary applying `G₀` on
  control $|0\rangle$ and `G₁` on control $|1\rangle$ (factoring into commuting 0-controlled and
  1-controlled gates).
* `Papers.arxiv_2512_18249.hermitianSynthesisCircuit`: the full 3-register unitary circuit
  implementing $P(A) = \widetilde{P}(U) + \widetilde{P}(U^\dagger)$ via controlled GQSP blocks.
* `Papers.arxiv_2512_18249.circuitF01`, `circuitF10`, `circuitF11`: the three non-`|00⟩`
  ancilla branch operators (`main.tex:496-505`).
* `Papers.arxiv_2512_18249.literalCircuitState`: the literal final-state expression printed at
  `main.tex:490-493` with prefactor $1/(2\sqrt{2})$.

## Main results

* `Papers.arxiv_2512_18249.hermitianSynthesisCircuit_mem_unitaryGroup`: the circuit is unitary.
* `Papers.arxiv_2512_18249.circuit_stage1_after_first_hadamard`,
  `Papers.arxiv_2512_18249.circuit_stage2_after_ctrl_gqsp`,
  `Papers.arxiv_2512_18249.circuit_final_state`: exact 3-stage state evolution
  (`main.tex:475-505`, with corrected normalization).
* `Papers.arxiv_2512_18249.circuit_condState_zero_zero`,
  `Papers.arxiv_2512_18249.circuit_postMeasure_zero_zero`,
  `Papers.arxiv_2512_18249.circuit_measure_prob_zero_zero`: exact post-selection onto
  $|00\rangle$ producing $P(A)|\psi\rangle$ with probability $\frac{1}{4}\|P(A)|\psi\rangle\|^2$.
* `Papers.arxiv_2512_18249.exists_hermitian_synthesis_circuit`: full end-to-end existence
  theorem combining `exists_complementary_polynomial` (Fejér–Riesz) with the symmetric polynomial
  expansion and circuit analysis.
* `Papers.arxiv_2512_18249.literalCircuitState_norm_sq` and
  `Papers.arxiv_2512_18249.literalPostSelectionProb_ne_actual`: public counterexamples to the
  literal $1/(2\sqrt{2})$ state prefactor (`main.tex:490`) and $1/8$ post-selection probability
  (`main.tex:512`).
* `Papers.arxiv_2512_18249.main_theorem_nonvacuity_witness`: concrete non-degenerate
  $2 \times 2$ Hermitian contraction and complex degree-2 polynomial jointly satisfying all
  main-theorem hypotheses with nonzero post-selection amplitude.
-/

public section

namespace Papers.arxiv_2512_18249

open Matrix Polynomial Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker

section BasicGates

/-- Hadamard gate applied to the first ancilla qubit of the composite register
`(Bool × Bool) × ι`. -/
noncomputable def hadamardFirstQubit (ι : Type*) [DecidableEq ι] :
    Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
  (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ
    (1 : Matrix ι ι ℂ)

/-- `hadamardFirstQubit ι` is self-adjoint (Hermitian). -/
theorem hadamardFirstQubit_conjTranspose (ι : Type*) [DecidableEq ι] :
    (hadamardFirstQubit ι)ᴴ = hadamardFirstQubit ι := by
  rw [hadamardFirstQubit, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_one]
  simpa [star_eq_conjTranspose] using congrArg
    (fun M ↦ (M ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))
    Cslib.Quantum.Gate.star_hadamardMatrix

/-- `hadamardFirstQubit ι` is unitary (in fact involutive). -/
theorem hadamardFirstQubit_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    hadamardFirstQubit ι ∈ Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hadamardFirstQubit_conjTranspose,
    hadamardFirstQubit, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul]
  have hH : Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrix = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    rwa [Cslib.Quantum.Gate.star_hadamardMatrix] at hmem
  rw [hH, one_kronecker_one, one_kronecker_one]

/-- Multiplexed controlled operator on `(Bool × Bool) × ι`: applies `G₀` on `(Bool × ι)` when
the first ancilla qubit is `false` ($|0\rangle$) and `G₁` when it is `true` ($|1\rangle$). -/
def ctrlMux {ι : Type*} (G₀ G₁ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
  Matrix.of fun ⟨⟨a, b⟩, i⟩ ⟨⟨a', b'⟩, j⟩ ↦
    if a = a' then
      match a with
      | false => G₀ (b, i) (b', j)
      | true => G₁ (b, i) (b', j)
    else 0

/-- Multiplication of multiplexed controlled operators acts blockwise. -/
theorem ctrlMux_mul {ι : Type*} [Fintype ι]
    (G₀ G₁ H₀ H₁ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    ctrlMux G₀ G₁ * ctrlMux H₀ H₁ = ctrlMux (G₀ * H₀) (G₁ * H₁) := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨a', b'⟩, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, ctrlMux, Matrix.of_apply]
  cases a <;> cases a' <;> simp

/-- Conjugate transpose of a multiplexed controlled operator acts blockwise. -/
theorem ctrlMux_conjTranspose {ι : Type*} (G₀ G₁ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    (ctrlMux G₀ G₁)ᴴ = ctrlMux G₀ᴴ G₁ᴴ := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨a', b'⟩, j⟩
  simp only [conjTranspose_apply, ctrlMux, Matrix.of_apply]
  cases a <;> cases a' <;> simp

/-- Identity multiplexed controlled operator. -/
theorem ctrlMux_one {ι : Type*} [DecidableEq ι] :
    ctrlMux (1 : Matrix (Bool × ι) (Bool × ι) ℂ) 1 = 1 := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨a', b'⟩, j⟩
  simp only [ctrlMux, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases a <;> cases a' <;> simp

/-- Decomposition of `ctrlMux G₀ G₁` into commuting 0-controlled `G₀` and 1-controlled `G₁`
gates (matching Figure 1, `main.tex:448-452`). -/
theorem ctrlMux_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ G₁ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    ctrlMux G₀ G₁ = ctrlMux G₀ 1 * ctrlMux 1 G₁ ∧
      ctrlMux G₀ G₁ = ctrlMux 1 G₁ * ctrlMux G₀ 1 := by
  constructor <;> rw [ctrlMux_mul, Matrix.mul_one, Matrix.one_mul]

/-- `ctrlMux G₀ G₁` is unitary whenever both `G₀` and `G₁` are unitary. -/
theorem ctrlMux_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G₀ G₁ : Matrix (Bool × ι) (Bool × ι) ℂ}
    (h₀ : G₀ ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (h₁ : G₁ ∈ Matrix.unitaryGroup (Bool × ι) ℂ) :
    ctrlMux G₀ G₁ ∈ Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, ctrlMux_conjTranspose, ctrlMux_mul]
  have h0' : G₀ᴴ * G₀ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h₀
  have h1' : G₁ᴴ * G₁ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h₁
  rw [h0', h1', ctrlMux_one]

end BasicGates

section Circuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block-encoding-free Hermitian polynomial synthesis circuit (`main.tex`, Section 3.2 and
Figure 1, lines 444–514):
$(H \otimes I_2 \otimes I_\iota) \cdot \mathrm{ctrlMux}(G_{\widetilde{P},\widetilde{Q}}(U),
G_{\widetilde{P},\widetilde{Q}}(U^\dagger)) \cdot (H \otimes I_2 \otimes I_\iota)$. -/
noncomputable def hermitianSynthesisCircuit (P Q : ℂ[X]) (U : Matrix ι ι ℂ) :
    Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
  hadamardFirstQubit ι *
    ctrlMux (gqspMatrix P Q U) (gqspMatrix P Q Uᴴ) *
    hadamardFirstQubit ι

/-- `hermitianSynthesisCircuit P Q U` is a genuine unitary matrix whenever `U` is unitary and
`IsGQSPPair P Q`. -/
theorem hermitianSynthesisCircuit_mem_unitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) :
    hermitianSynthesisCircuit P Q U ∈ Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ := by
  have hUH : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hadamardFirstQubit_mem_unitaryGroup
      (ctrlMux_mem_unitaryGroup (gqspMatrix_mem_unitaryGroup hU hPQ)
        (gqspMatrix_mem_unitaryGroup hUH hPQ)))
    hadamardFirstQubit_mem_unitaryGroup

/-- Ancilla-$(0,1)$ branch operator
$F_{01}(U, U^\dagger) = i(\widetilde{Q}(U) + \widetilde{Q}(U^\dagger))$ (`main.tex:497`). -/
noncomputable def circuitF01 (Q : ℂ[X]) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • (aeval U Q + aeval Uᴴ Q)

/-- Ancilla-$(1,0)$ branch operator
$F_{10}(U, U^\dagger) = \widetilde{P}(U) - \widetilde{P}(U^\dagger)$ (`main.tex:500`). -/
noncomputable def circuitF10 (P : ℂ[X]) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  aeval U P - aeval Uᴴ P

/-- Ancilla-$(1,1)$ branch operator
$F_{11}(U, U^\dagger) = i(\widetilde{Q}(U) - \widetilde{Q}(U^\dagger))$ (`main.tex:504`). -/
noncomputable def circuitF11 (Q : ℂ[X]) (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • (aeval U Q - aeval Uᴴ Q)

/-- Stage 1 (`main.tex:475-478`): applying the first Hadamard gate to
$|0\rangle|0\rangle|\psi\rangle$ produces
$\frac{1}{\sqrt{2}}|0\rangle|0\rangle|\psi\rangle +
\frac{1}{\sqrt{2}}|1\rangle|0\rangle|\psi\rangle$. -/
theorem circuit_stage1_after_first_hadamard (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ) (hadamardFirstQubit ι)
        (prodState (ket (false, false)) ψ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket (false, false)) ψ +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket (true, false)) ψ := by
  ext ⟨⟨a, b⟩, i⟩
  simp only [Matrix.ofLp_toEuclideanCLM, hadamardFirstQubit, mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply, Cslib.Quantum.Gate.hadamardMatrix,
    Matrix.one_apply, prodState_apply, ket_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq]
  cases a <;> cases b <;> simp

/-- Stage 2 (`main.tex:480-486`, repaired normalization $1/\sqrt{2}$): applying the controlled
GQSP operations to Stage 1 yields
$\frac{1}{\sqrt{2}}(|00\rangle\widetilde{P}(U)|\psi\rangle +
|01\rangle i\widetilde{Q}(U)|\psi\rangle + |10\rangle\widetilde{P}(U^\dagger)|\psi\rangle +
|11\rangle i\widetilde{Q}(U^\dagger)|\psi\rangle)$. -/
theorem circuit_stage2_after_ctrl_gqsp (P Q : ℂ[X]) (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
        (ctrlMux (gqspMatrix P Q U) (gqspMatrix P Q Uᴴ) * hadamardFirstQubit ι)
        (prodState (ket (false, false)) ψ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (
        prodState (ket (false, false))
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U P) ψ) +
        prodState (ket (false, true))
          (Complex.I • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U Q) ψ) +
        prodState (ket (true, false))
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval Uᴴ P) ψ) +
        prodState (ket (true, true))
          (Complex.I • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval Uᴴ Q) ψ)) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    circuit_stage1_after_first_hadamard]
  ext ⟨⟨a, b⟩, i⟩
  simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool, ctrlMux, Matrix.of_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, ket_apply, Prod.mk.injEq]
  cases a <;> cases b <;>
    simp [gqspMatrix_false_false, gqspMatrix_true_false, Finset.mul_sum, mul_left_comm, mul_assoc]

private lemma hadamardFirstQubit_prodState (a b : Bool) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ) (hadamardFirstQubit ι)
        (prodState (ket (a, b)) v) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket (false, b)) v +
        (if a then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          prodState (ket (true, b)) v := by
  ext ⟨⟨c, d⟩, i⟩
  simp only [Matrix.ofLp_toEuclideanCLM, hadamardFirstQubit, mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply, Cslib.Quantum.Gate.hadamardMatrix,
    Matrix.one_apply, prodState_apply, ket_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq]
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- Stage 3 / Final circuit state (`main.tex:487-505`, repaired normalization $1/2$):
the circuit `hermitianSynthesisCircuit P Q U` maps $|0\rangle|0\rangle|\psi\rangle$ to
$\frac{1}{2}[|00\rangle(\widetilde{P}(U)+\widetilde{P}(U^\dagger))|\psi\rangle +
|01\rangle F_{01}|\psi\rangle + |10\rangle F_{10}|\psi\rangle +
|11\rangle F_{11}|\psi\rangle]$. -/
theorem circuit_final_state (P Q : ℂ[X]) (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
        (hermitianSynthesisCircuit P Q U) (prodState (ket (false, false)) ψ) =
      (2 : ℂ)⁻¹ • (
        prodState (ket (false, false))
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U P + aeval Uᴴ P) ψ) +
        prodState (ket (false, true))
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (circuitF01 Q U) ψ) +
        prodState (ket (true, false))
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (circuitF10 P U) ψ) +
        prodState (ket (true, true))
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (circuitF11 Q U) ψ)) := by
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hermitianSynthesisCircuit, Matrix.mul_assoc, map_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, circuit_stage2_after_ctrl_gqsp]
  simp only [map_smul, map_add, hadamardFirstQubit_prodState, circuitF01, circuitF10, circuitF11,
    map_sub, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply]
  ext ⟨⟨a, b⟩, i⟩
  cases a <;> cases b <;>
    simp [prodState_apply, ket_apply, ← mul_assoc, h2] <;> ring

/-- Conditional (unnormalized post-selection) data state upon measuring the two ancillas in
$|00\rangle$ (`main.tex:507-510`): equals $\frac{1}{2} P(A)|\psi\rangle$. -/
theorem circuit_condState_zero_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (P Q : ℂ[X]) (ψ : EuclideanSpace ℂ ι) :
    condState (false, false)
        (Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
          (hermitianSynthesisCircuit (symmetricLift P) Q (hermitianUnitary A))
          (prodState (ket (false, false)) ψ)) =
      (2 : ℂ)⁻¹ • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ := by
  rw [circuit_final_state, aeval_symmetricLift_add_conjTranspose hA hnorm P]
  ext i
  simp [condState_apply, prodState_apply, ket_apply]

/-- Normalized post-measurement data state upon measuring $|00\rangle$ on the ancilla qubits
(`main.tex:507-510`): equals $P(A)|\psi\rangle / \|P(A)|\psi\rangle\|$
(with $0^{-1}\cdot 0 = 0$). -/
theorem circuit_postMeasure_zero_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (P Q : ℂ[X]) (ψ : EuclideanSpace ℂ ι) :
    postMeasure (false, false)
        (Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
          (hermitianSynthesisCircuit (symmetricLift P) Q (hermitianUnitary A))
          (prodState (ket (false, false)) ψ)) =
      ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ‖⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ := by
  rw [postMeasure_def, circuit_condState_zero_zero hA hnorm P Q ψ, norm_smul,
    show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num, mul_inv, inv_inv, smul_smul]
  congr 1
  push_cast
  ring

private lemma norm_toEuclideanCLM_of_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix κ κ ℂ} (hW : W ∈ Matrix.unitaryGroup κ ℂ) (v : EuclideanSpace ℂ κ) :
    ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v‖ = ‖v‖ := by
  have hinner : inner ℂ (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v)
      (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.ofLp_toEuclideanCLM]
    calc
      (W *ᵥ v.ofLp) ⬝ᵥ star (W *ᵥ v.ofLp)
          = star v.ofLp ⬝ᵥ ((Wᴴ * W) *ᵥ v.ofLp) := by
            simp only [mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
              star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = star v.ofLp ⬝ᵥ v.ofLp := by
            rw [show Wᴴ * W = 1 from by
              simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW,
              Matrix.one_mulVec]
      _ = v.ofLp ⬝ᵥ star v.ofLp := dotProduct_comm _ _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) W v‖ ^ 2 = ‖v‖ ^ 2 := by
    exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The final circuit state preserves norm: `‖Ψ_out‖ = ‖ψ‖`. -/
theorem norm_circuit_final_state {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
        (hermitianSynthesisCircuit P Q U) (prodState (ket (false, false)) ψ)‖ = ‖ψ‖ := by
  rw [norm_toEuclideanCLM_of_unitary (hermitianSynthesisCircuit_mem_unitaryGroup hU hPQ),
    norm_prodState, norm_ket, one_mul]

/-- Exact post-selection probability for measuring the two ancillas in $|00\rangle$
(`main.tex:511-513`, repaired factor $\frac{1}{4}$ instead of $\frac{1}{8}$):
equals $\frac{1}{4}\|P(A)|\psi\rangle\|^2$. -/
theorem circuit_measure_prob_zero_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) {P Q : ℂ[X]} (hPQ : IsGQSPPair (symmetricLift P) Q)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    let Ψ := Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
      (hermitianSynthesisCircuit (symmetricLift P) Q (hermitianUnitary A))
      (prodState (ket (false, false)) ψ)
    have hΨ : ‖Ψ‖ = 1 := by
      rw [norm_circuit_final_state (hermitianUnitary_mem_unitaryGroup hA hnorm) hPQ ψ, hψ]
    (Cslib.Quantum.measure Ψ hΨ).map Prod.fst (false, false) =
      ENNReal.ofReal ((1 / 4 : ℝ) *
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ‖ ^ 2) := by
  intro Ψ hΨ
  rw [Cslib.Quantum.measure_map_fst_apply Ψ hΨ (false, false),
    circuit_condState_zero_zero hA hnorm P Q ψ, norm_smul,
    show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num, mul_pow]
  norm_num

/-- **End-to-End Block-Encoding-Free Hermitian Matrix Function Synthesis Theorem**
(`arXiv:2512.18249`, Sections 2.3 and 3): given ANY Hermitian contraction `A` (`‖A‖ ≤ 1`) and
ANY complex polynomial $P \in \mathbb{C}[X]$ whose symmetric lift $\widetilde{P}$ satisfies the
GQSP normalization $|\widetilde{P}(e^{i\theta})| \le 1$ on the unit circle, there exists a
complementary polynomial $\widetilde{Q} \in \mathbb{C}[X]$ of degree at most $\deg P$ such that:
1. `IsGQSPPair (symmetricLift P) Q̃`,
2. `hermitianSynthesisCircuit (symmetricLift P) Q̃ (hermitianUnitary A)` is a genuine unitary
   quantum circuit on `(Bool × Bool) × ι`,
3. for every input state $\psi$, post-selecting the two ancilla qubits onto $|00\rangle$ yields
   conditional state $\frac{1}{2} P(A)|\psi\rangle$, and
4. for every unit input state $\psi$, measuring the two ancillas yields $|00\rangle$ with exact
   probability $\frac{1}{4} \|P(A)|\psi\rangle\|^2$. -/
theorem exists_hermitian_synthesis_circuit {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (P : ℂ[X])
    (hbound : ∀ θ : ℝ, ‖(symmetricLift P).eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧ IsGQSPPair (symmetricLift P) Q ∧
      hermitianSynthesisCircuit (symmetricLift P) Q (hermitianUnitary A) ∈
        Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ ∧
      (∀ ψ : EuclideanSpace ℂ ι,
        condState (false, false)
          (Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
            (hermitianSynthesisCircuit (symmetricLift P) Q (hermitianUnitary A))
            (prodState (ket (false, false)) ψ)) =
          (2 : ℂ)⁻¹ • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ) ∧
      (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        let Ψ := Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
          (hermitianSynthesisCircuit (symmetricLift P) Q (hermitianUnitary A))
          (prodState (ket (false, false)) ψ)
        ∃ hΨ : ‖Ψ‖ = 1,
          (Cslib.Quantum.measure Ψ hΨ).map Prod.fst (false, false) =
            ENNReal.ofReal ((1 / 4 : ℝ) *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ‖ ^ 2)) := by
  obtain ⟨Q, hQdeg, hPQ⟩ := exists_complementary_polynomial (symmetricLift P) hbound
  rw [symmetricLift_natDegree] at hQdeg
  refine ⟨Q, hQdeg, hPQ,
    hermitianSynthesisCircuit_mem_unitaryGroup (hermitianUnitary_mem_unitaryGroup hA hnorm) hPQ,
    fun ψ ↦ circuit_condState_zero_zero hA hnorm P Q ψ, fun ψ hψ ↦ ?_⟩
  refine ⟨?_, circuit_measure_prob_zero_zero hA hnorm hPQ hψ⟩
  rw [norm_circuit_final_state (hermitianUnitary_mem_unitaryGroup hA hnorm) hPQ ψ, hψ]

/-! ### Counterexamples to the literal $1/(2\sqrt{2})$ state and $1/8$ probability -/

/-- The literal final-state expression printed at `main.tex:490-493`, carrying the prefactor
$\frac{1}{2\sqrt{2}}$ instead of $\frac{1}{2}$. -/
noncomputable def literalCircuitState (P Q : ℂ[X]) (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ((Bool × Bool) × ι) :=
  (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (
    prodState (ket (false, false))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval U P + aeval Uᴴ P) ψ) +
    prodState (ket (false, true))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (circuitF01 Q U) ψ) +
    prodState (ket (true, false))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (circuitF10 P U) ψ) +
    prodState (ket (true, true))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (circuitF11 Q U) ψ))

/-- The literal final state at `main.tex:490-493` has squared norm $\frac{1}{2}\|\psi\|^2$, so it
is not a unit quantum state when $\|\psi\| = 1$. -/
theorem literalCircuitState_norm_sq {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {P Q : ℂ[X]} (hPQ : IsGQSPPair P Q) (ψ : EuclideanSpace ℂ ι) :
    ‖literalCircuitState P Q U ψ‖ ^ 2 = (1 / 2 : ℝ) * ‖ψ‖ ^ 2 := by
  have heq : literalCircuitState P Q U ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (n := (Bool × Bool) × ι) (𝕜 := ℂ)
          (hermitianSynthesisCircuit P Q U) (prodState (ket (false, false)) ψ) := by
    rw [circuit_final_state, smul_smul, literalCircuitState]
    congr 1
    push_cast
    ring
  rw [heq, norm_smul, mul_pow, norm_circuit_final_state hU hPQ ψ, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- Whenever $P(A)|\psi\rangle \neq 0$, the literal post-selection probability
$\frac{1}{8}\|P(A)|\psi\rangle\|^2$ printed at `main.tex:512` disagrees with the true circuit
post-selection probability $\frac{1}{4}\|P(A)|\psi\rangle\|^2$. -/
theorem literalPostSelectionProb_ne_actual {A : Matrix ι ι ℂ} {P : ℂ[X]}
    {ψ : EuclideanSpace ℂ ι}
    (hne : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ ≠ 0) :
    (1 / 8 : ℝ) * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ‖ ^ 2 ≠
      (1 / 4 : ℝ) * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ‖ ^ 2 := by
  have hpos : 0 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (aeval A P) ψ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  linarith

/-! ### Joint Non-Vacuity Witness -/

/-- Concrete non-degenerate joint non-vacuity witness for the main theorems:
a $2 \times 2$ non-diagonal Hermitian contraction
$A = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, a non-real complex degree-2
polynomial $P(x) = \frac{1}{2} + \frac{i}{2} x + \frac{1}{2} x^2$, and unit state
$\psi = |0\rangle$ jointly satisfy every hypothesis of `exists_hermitian_synthesis_circuit` with
$P(A)|\psi\rangle \neq 0$ (also witnessing `literalPostSelectionProb_ne_actual`). -/
theorem main_theorem_nonvacuity_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (P : ℂ[X]) (ψ : EuclideanSpace ℂ (Fin 2)),
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ A ≠ 0 ∧ A ≠ 1 ∧
      P.natDegree = 2 ∧
      (∀ θ : ℝ, ‖(symmetricLift P).eval (Complex.exp (Complex.I * θ))‖ ≤ 1) ∧
      ‖ψ‖ = 1 ∧
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (aeval A P) ψ ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -(2 : ℂ)⁻¹ else (2 : ℂ)⁻¹
  let P : ℂ[X] := C (2⁻¹ : ℂ) + C ((2 : ℂ)⁻¹ * Complex.I) * X + C (2⁻¹ : ℂ) * X ^ 2
  let ψ : EuclideanSpace ℂ (Fin 2) := ket (0 : Fin 2)
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hAsq : A * A = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hnorm : ‖A‖ ≤ 1 := by
    have hcs : ‖A‖ * ‖A‖ = ‖Aᴴ * A‖ :=
      (Matrix.l2_opNorm_conjTranspose_mul_self A).symm
    rw [hA.eq, hAsq, norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num] at hcs
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ ↦ by simp)
    have hsq_le : ‖A‖ ^ 2 ≤ 1 := by
      rw [sq, hcs]
      nlinarith [norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)]
    nlinarith [norm_nonneg A]
  have hne0 : A ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0; simp [A] at this
  have hne1 : A ≠ 1 := by
    intro h; have := congrFun (congrFun h 0) 1; simp [A] at this
  have hPcoeff0 : P.coeff 0 = (2 : ℂ)⁻¹ := by simp [P]
  have hPcoeff1 : P.coeff 1 = (2 : ℂ)⁻¹ * Complex.I := by simp [P]
  have hPcoeff2 : P.coeff 2 = (2 : ℂ)⁻¹ := by simp [P]
  have hPdeg : P.natDegree = 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      simp only [P, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
      have hn0 : n ≠ 0 := by omega
      have hn1 : 1 ≠ n := by omega
      have hn2 : n ≠ 2 := by omega
      simp [hn0, hn1, hn2]
    · rw [hPcoeff2]; norm_num
  have hPlift : symmetricLift P =
      C ((3 / 8 : ℂ)) + C ((4 : ℂ)⁻¹ * Complex.I) * X + C ((8 : ℂ)⁻¹) * X ^ 2 := by
    rw [symmetricLift_eq_sum (le_of_eq hPdeg), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hPcoeff0, hPcoeff1, hPcoeff2, symmetricPowerPoly_zero,
      symmetricPowerPoly_one, symmetricPowerPoly_two]
    ext n
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
    rcases n with _ | _ | _ | n <;> simp <;> ring
  have hbound :
      ∀ θ : ℝ, ‖(symmetricLift P).eval (Complex.exp (Complex.I * θ))‖ ≤ 1 := by
    intro θ
    set z : ℂ := Complex.exp (Complex.I * θ)
    have hz : ‖z‖ = 1 := by
      simp only [z]
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hPlift]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    calc
      ‖(3 / 8 : ℂ) + (4 : ℂ)⁻¹ * Complex.I * z + (8 : ℂ)⁻¹ * z ^ 2‖
          ≤ ‖(3 / 8 : ℂ) + (4 : ℂ)⁻¹ * Complex.I * z‖ + ‖(8 : ℂ)⁻¹ * z ^ 2‖ :=
            norm_add_le _ _
      _ ≤ (‖(3 / 8 : ℂ)‖ + ‖(4 : ℂ)⁻¹ * Complex.I * z‖) +
            ‖(8 : ℂ)⁻¹ * z ^ 2‖ := by
            gcongr; exact norm_add_le _ _
      _ = 3 / 4 := by
            simp only [norm_mul, norm_pow, hz, Complex.norm_I, mul_one, one_pow]
            norm_num
      _ ≤ 1 := by norm_num
  have hψ : ‖ψ‖ = 1 := norm_ket (0 : Fin 2)
  have hPA : aeval A P = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((2 : ℂ)⁻¹ * Complex.I) • A := by
    simp only [P, map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, sq, hAsq, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPAψ : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (aeval A P) ψ ≠ 0 := by
    intro h0
    have hentry := congrFun (congrArg WithLp.ofLp h0) 0
    rw [Matrix.ofLp_toEuclideanCLM, hPA] at hentry
    simp only [WithLp.ofLp_zero, Pi.zero_apply, ψ, mulVec, dotProduct, Fin.sum_univ_two, ket_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A, Matrix.of_apply]
      at hentry
    have hre := congrArg Complex.re hentry
    norm_num at hre
  exact ⟨A, P, ψ, hA, hnorm, hne0, hne1, hPdeg, hbound, hψ, hPAψ⟩

end Circuit

end Papers.arxiv_2512_18249
