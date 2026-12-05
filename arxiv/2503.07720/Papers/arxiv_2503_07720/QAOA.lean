module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Drapeau, Shreya Banerjee, Stefanos
   Kourtis, "Counting with the quantum alternating operator ansatz", arXiv:2503.07720,
   https://arxiv.org/abs/2503.07720, DOI: https://doi.org/10.1088/2058-9565/ae57d6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# QAOA and Grover-Mixer QAOA Uniformity

Formalization of Section 2 (`sec:qaoa`) and the uniformity and success-rate definitions of
Section 4 (`sec:vqcount`) of *Counting with the quantum alternating operator ansatz*
(`arXiv:2503.07720`).

## Main definitions

* `Papers.arxiv_2503_07720.problemUnitary`: diagonal phase-separation unitary
  `U_P(γ) = exp(-i γ H_P)` on `n` qubits (`Cslib.Quantum.Qubits n`).
* `Papers.arxiv_2503_07720.plusState`: uniform computational-basis superposition `|+⟩^{⊗ n}`.
* `Papers.arxiv_2503_07720.xMixerHamiltonian`: transverse-field mixer `H_D^X = ∑_i X_i`
  (Eq. (1), `eq:x-mixer`).
* `Papers.arxiv_2503_07720.xMixerUnitary`: X-mixer evolution `U_D^X(β) = exp(-i β H_D^X)`.
* `Papers.arxiv_2503_07720.groverMixer`: Grover-mixer unitary
  `U_D^{Grover}(β) = U_S (I - (1 - e^{-iβ}) |0⟩⟨0|^{⊗ n}) U_S†` (Eq. (4)).
* `Papers.arxiv_2503_07720.qaoaState` and `gmQaoaState`: depth-`p` QAOA and GM-QAOA output
  states (Eq. (2), `eq:final-state`).
* `Papers.arxiv_2503_07720.energyExpectation`: energy expectation `⟨ψ|H_P|ψ⟩` (Eq. (3),
  `eq:Eexp`).
* `Papers.arxiv_2503_07720.groundStates`, `solutionProjector`, `successRate`: ground-state
  set `G`, projector `P_G = ∑_{x ∈ G} |x⟩⟨x|`, and success rate `r = ⟨ψ|P_G|ψ⟩` (Eq. (10),
  `eq:sucessrate`).
* `Papers.arxiv_2503_07720.nonuniformity` and `postselectMeasure`: total variation distance
  from the uniform distribution on solutions (Eqs. (6)–(7), `eq:tvd`–`eq:nonuniformity`) and
  postselected computational-basis measurement.

## Main results

* `Papers.arxiv_2503_07720.xMixerHamiltonian_mulVec_plusState`: `|+⟩^{⊗ n}` is an eigenstate
  of `H_D^X` with eigenvalue `n`.
* `Papers.arxiv_2503_07720.hasDerivAt_xMixerUnitary`: `U_D^X(β)` satisfies the Schrödinger
  equation `d/dβ U_D^X(β) = -i H_D^X U_D^X(β)`.
* `Papers.arxiv_2503_07720.groverMixer_eq_conj_zeroProj`: `groverMixer` equals the conjugated
  zero-state phase shift of Eq. (4).
* `Papers.arxiv_2503_07720.gmQaoaState_amplitude_eq` and
  `gmQaoaState_groundState_amplitudes_equal`: all ground states acquire exactly equal amplitudes
  under GM-QAOA from any uniform feasible initial state (in particular `|+⟩^{⊗ n}`).
* `Papers.arxiv_2503_07720.postselectMeasure_gmQaoa_eq_uniform` and
  `nonuniformity_postselectMeasure_gmQaoa`: postselected GM-QAOA sampling is exactly uniform on
  the solution space (`η = 0`).
-/

public section

namespace Papers.arxiv_2503_07720

open scoped ComplexInnerProductSpace Cslib.Probability.PMF Matrix
open Cslib.Quantum Finset

/-! ### Phase-separation operator and computational-basis Hamiltonians -/

/-- Phase factor `exp(-i γ E)` on the unit circle. -/
private noncomputable def phaseFactor (γ E : ℝ) : ℂ :=
  Complex.exp (((-(γ * E) : ℝ) : ℂ) * Complex.I)

private theorem norm_phaseFactor (γ E : ℝ) : ‖phaseFactor γ E‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (-(γ * E))

private theorem phaseFactor_mul_neg (γ E : ℝ) :
    phaseFactor (-γ) E * phaseFactor γ E = 1 := by
  simp only [phaseFactor, ← Complex.exp_add]
  have h : (((-((-γ) * E) : ℝ) : ℂ) * Complex.I + ((-(γ * E) : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast; ring
  rw [h, Complex.exp_zero]

private theorem phaseFactor_neg_mul (γ E : ℝ) :
    phaseFactor γ E * phaseFactor (-γ) E = 1 := by
  rw [mul_comm, phaseFactor_mul_neg]

/-- Linear map implementing diagonal phase evolution `|x⟩ ↦ exp(-i γ H(x)) |x⟩`. -/
private noncomputable def problemLinearMap {n : ℕ} (H : (Fin n → Bool) → ℝ) (γ : ℝ) :
    Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ phaseFactor γ (H x) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- The diagonal problem unitary `U_P(γ) = exp(-i γ H_P)` on `n` qubits (`main.tex`, Sec. 2). -/
noncomputable def problemUnitary {n : ℕ} (H : (Fin n → Bool) → ℝ) (γ : ℝ) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (problemLinearMap H γ)
    (problemLinearMap H (-γ))
    (by
      ext ψ x
      simp [problemLinearMap, ← mul_assoc, phaseFactor_neg_mul])
    (by
      ext ψ x
      simp [problemLinearMap, ← mul_assoc, phaseFactor_mul_neg])
  norm_map' ψ := by
    change ‖problemLinearMap H γ ψ‖ = ‖ψ‖
    have hsq : ‖problemLinearMap H γ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [problemLinearMap, norm_phaseFactor]
    nlinarith [norm_nonneg (problemLinearMap H γ ψ), norm_nonneg ψ]

/-- Action of `problemUnitary H γ` on computational-basis amplitudes. -/
@[simp] theorem problemUnitary_apply {n : ℕ} (H : (Fin n → Bool) → ℝ) (γ : ℝ)
    (ψ : Qubits n) (x : Fin n → Bool) :
    (problemUnitary H γ ψ).ofLp x =
      Complex.exp (((-(γ * H x) : ℝ) : ℂ) * Complex.I) * ψ.ofLp x := by
  rfl

/-- Inverse of `problemUnitary H γ` is `problemUnitary H (-γ)`. -/
@[simp] theorem problemUnitary_symm {n : ℕ} (H : (Fin n → Bool) → ℝ) (γ : ℝ) :
    (problemUnitary H γ).symm = problemUnitary H (-γ) := by
  ext ψ x
  rfl

/-- Applying `problemUnitary H 0` leaves any state unchanged. -/
@[simp] theorem problemUnitary_zero {n : ℕ} (H : (Fin n → Bool) → ℝ) (ψ : Qubits n) :
    problemUnitary H 0 ψ = ψ := by
  ext x
  simp

/-- Diagonal operator `H_P` acting on `n`-qubit states by `(H_P ψ)_x = H(x) ψ_x`. -/
noncomputable def diagHamiltonianOp {n : ℕ} (H : (Fin n → Bool) → ℝ) :
    Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ (H x : ℂ) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Coordinate action of `diagHamiltonianOp`. -/
@[simp] theorem diagHamiltonianOp_apply {n : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ : Qubits n) (x : Fin n → Bool) :
    (diagHamiltonianOp H ψ).ofLp x = (H x : ℂ) * ψ.ofLp x := by
  rfl

/-- Energy expectation value `E_P(ψ) = ⟨ψ|H_P|ψ⟩ = ∑_x H(x) |ψ_x|²` (Eq. (3), `eq:Eexp`). -/
noncomputable def energyExpectation {n : ℕ} (H : (Fin n → Bool) → ℝ) (ψ : Qubits n) : ℝ :=
  ∑ x : Fin n → Bool, H x * ‖ψ.ofLp x‖ ^ 2

/-- The complex inner product `⟨ψ, H_P ψ⟩` equals the real energy expectation value. -/
theorem inner_diagHamiltonianOp_eq_energyExpectation {n : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ : Qubits n) :
    ⟪ψ, diagHamiltonianOp H ψ⟫ = (energyExpectation H ψ : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, energyExpectation]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, diagHamiltonianOp_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hnorm : ((‖ψ.ofLp x‖ : ℂ) ^ 2) = ψ.ofLp x * starRingEnd ℂ (ψ.ofLp x) := by
    rw [mul_comm, Complex.conj_mul']
  rw [hnorm]
  ring

/-! ### Uniform superposition state `|+⟩^{⊗ n}` -/

/-- The uniform computational-basis superposition `|+⟩^{⊗ n} = 2^{-n/2} ∑_x |x⟩` on `n` qubits. -/
noncomputable def plusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)

/-- Every computational-basis amplitude of `plusState n` equals `2^{-n/2}`. -/
@[simp] theorem plusState_apply (n : ℕ) (x : Fin n → Bool) :
    (plusState n).ofLp x = (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `plusState n` is a unit vector (`‖|+⟩^{⊗ n}‖ = 1`). -/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt hpos.le]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (plusState n)]

/-- Single-qubit Hadamard gate placed on wire `i`. -/
private noncomputable def hadamardOn {n : ℕ} (i : Fin n) : Cslib.Quantum.PlacedGate n :=
  ⟨1, Cslib.Quantum.Gate.hadamard, ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩⟩

/-- Layer of single-qubit Hadamard gates placed on all `n` wires. -/
noncomputable def hadamardLayer (n : ℕ) : Cslib.Quantum.Circuit n :=
  (List.finRange n).map hadamardOn

private theorem eval_hadamardOn {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardOn i).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then -1 else 1) * ψ.ofLp (Function.update y i true)) := by
  have h : ((hadamardOn i).eval ψ).ofLp y =
      ∑ x : Fin n → Bool,
        (((hadamardOn i).matrix : Matrix _ _ ℂ) y x) * ψ.ofLp x := by
    simp [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
      dotProduct]
  rw [h]
  have hsupp : ∀ x : Fin n → Bool,
      x ≠ Function.update y i false → x ≠ Function.update y i true →
      (((hadamardOn i).matrix : Matrix _ _ ℂ) y x) * ψ.ofLp x = 0 := by
    intro x hx0 hx1
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hneq : ¬ ∀ j : Fin n, (¬ ∃ k : Fin 1, (hadamardOn i).wires k = j) → y j = x j := by
      intro hall
      cases hxi : x i
      · apply hx0; ext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · have hnot : ¬ ∃ k : Fin 1, (hadamardOn i).wires k = j := by
            rintro ⟨_, hk⟩; exact hj hk.symm
          rw [Function.update_of_ne hj, (hall j hnot).symm]
      · apply hx1; ext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · have hnot : ¬ ∃ k : Fin 1, (hadamardOn i).wires k = j := by
            rintro ⟨_, hk⟩; exact hj hk.symm
          rw [Function.update_of_ne hj, (hall j hnot).symm]
    split_ifs with hc
    · exact absurd hc hneq
    · simp
  have hpair : Function.update y i false ≠ Function.update y i true := by
    intro heq
    have := congr_fun heq i
    simp at this
  rw [Finset.sum_eq_add (Function.update y i false) (Function.update y i true) hpair
    (fun x _ hx ↦ hsupp x hx.1 hx.2) (by simp) (by simp)]
  have h0 : ∀ j : Fin n, (¬ ∃ k, (hadamardOn i).wires k = j) →
      y j = Function.update y i false j := by
    intro j hj
    have hji : j ≠ i := fun h ↦ hj ⟨(0 : Fin 1), h.symm⟩
    simp [Function.update, hji]
  have h1 : ∀ j : Fin n, (¬ ∃ k, (hadamardOn i).wires k = j) →
      y j = Function.update y i true j := by
    intro j hj
    have hji : j ≠ i := fun h ↦ hj ⟨(0 : Fin 1), h.symm⟩
    simp [Function.update, hji]
  have hm0 : (((hadamardOn i).matrix : Matrix _ _ ℂ) y (Function.update y i false)) =
      ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hite : (if ∀ j, (¬ ∃ k, (hadamardOn i).wires k = j) →
          y j = Function.update y i false j then
        ((hadamardOn i).gate : Matrix _ _ ℂ)
          (y ∘ (hadamardOn i).wires) (Function.update y i false ∘ (hadamardOn i).wires) else 0) =
        ((hadamardOn i).gate : Matrix _ _ ℂ)
          (y ∘ (hadamardOn i).wires) (Function.update y i false ∘ (hadamardOn i).wires) :=
      ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc
    rw [hite]
    have hcy : y ∘ (hadamardOn i).wires = fun _ ↦ y i := rfl
    have hc0 : Function.update y i false ∘ (hadamardOn i).wires = fun _ ↦ false := by
      ext _; exact Function.update_self i false y
    rw [hcy, hc0]
    simp [hadamardOn, Cslib.Quantum.Gate.hadamard_apply]
  have hm1 : (((hadamardOn i).matrix : Matrix _ _ ℂ) y (Function.update y i true)) =
      (if y i then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
    rw [Cslib.Quantum.PlacedGate.matrix_apply]
    have hite : (if ∀ j, (¬ ∃ k, (hadamardOn i).wires k = j) →
          y j = Function.update y i true j then
        ((hadamardOn i).gate : Matrix _ _ ℂ)
          (y ∘ (hadamardOn i).wires) (Function.update y i true ∘ (hadamardOn i).wires) else 0) =
        ((hadamardOn i).gate : Matrix _ _ ℂ)
          (y ∘ (hadamardOn i).wires) (Function.update y i true ∘ (hadamardOn i).wires) :=
      ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc
    rw [hite]
    have hcy : y ∘ (hadamardOn i).wires = fun _ ↦ y i := rfl
    have hc1 : Function.update y i true ∘ (hadamardOn i).wires = fun _ ↦ true := by
      ext _; exact Function.update_self i true y
    rw [hcy, hc1]
    simp [hadamardOn, Cslib.Quantum.Gate.hadamard_apply]
  rw [hm0, hm1]
  ring

private theorem placedGate_eval_comm {n : ℕ} (g' g : Cslib.Quantum.PlacedGate n)
    (hdisj : ∀ k₁ k₂, g'.wires k₁ ≠ g.wires k₂) (ψ : Qubits n) :
    g'.eval (g.eval ψ) = g.eval (g'.eval ψ) := by
  have hmat : (g'.matrix.1 : Matrix _ _ ℂ) * (g.matrix.1 : Matrix _ _ ℂ) =
      (g.matrix.1 : Matrix _ _ ℂ) * (g'.matrix.1 : Matrix _ _ ℂ) := by
    ext u v
    simp only [Matrix.mul_apply, Cslib.Quantum.PlacedGate.matrix_apply]
    have hmul_eval (a b : Cslib.Quantum.PlacedGate n)
        (hab : ∀ k₁ k₂, a.wires k₁ ≠ b.wires k₂) :
        ∑ w : Fin n → Bool,
          (if ∀ j, (¬ ∃ i, a.wires i = j) → u j = w j then
            (a.gate.1 : Matrix _ _ ℂ) (u ∘ a.wires) (w ∘ a.wires) else 0) *
          (if ∀ j, (¬ ∃ i, b.wires i = j) → w j = v j then
            (b.gate.1 : Matrix _ _ ℂ) (w ∘ b.wires) (v ∘ b.wires) else 0) =
        if ∀ j, (¬ ∃ i, a.wires i = j) → (¬ ∃ i, b.wires i = j) → u j = v j then
          (a.gate.1 : Matrix _ _ ℂ) (u ∘ a.wires) (v ∘ a.wires) *
          (b.gate.1 : Matrix _ _ ℂ) (u ∘ b.wires) (v ∘ b.wires) else 0 := by
      by_cases huv : ∀ j, (¬ ∃ i, a.wires i = j) → (¬ ∃ i, b.wires i = j) → u j = v j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
        let w₀ : Fin n → Bool := fun j ↦ if ∃ i, a.wires i = j then v j else u j
        rw [Finset.sum_eq_single w₀]
        · have h1 : ∀ j, (¬ ∃ i, a.wires i = j) → u j = w₀ j := fun j hj ↦ by
            simp [w₀, hj]
          have h2 : ∀ j, (¬ ∃ i, b.wires i = j) → w₀ j = v j := fun j hj ↦ by
            by_cases hja : ∃ i, a.wires i = j
            · simp [w₀, hja]
            · simp [w₀, hja, huv j hja hj]
          have hw1 : w₀ ∘ a.wires = v ∘ a.wires := by ext k; simp [w₀]
          have hw2 : w₀ ∘ b.wires = u ∘ b.wires := by
            ext k
            have : ¬ ∃ i, a.wires i = b.wires k := fun ⟨i, hi⟩ ↦ hab i k hi
            simp [w₀, this]
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
            ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, hw1, hw2]
        · intro w _ hne
          by_cases h1 : ∀ j, (¬ ∃ i, a.wires i = j) → u j = w j
          · by_cases h2 : ∀ j, (¬ ∃ i, b.wires i = j) → w j = v j
            · exfalso; apply hne; ext j
              by_cases hja : ∃ i, a.wires i = j
              · obtain ⟨i, rfl⟩ := hja
                have hjb : ¬ ∃ k, b.wires k = a.wires i := fun ⟨k, hk⟩ ↦ hab i k hk.symm
                simp [w₀, h2 _ hjb]
              · simp [w₀, hja, (h1 j hja).symm]
            · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, mul_zero]
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases h1 : ∀ j, (¬ ∃ i, a.wires i = j) → u j = w j
        · by_cases h2 : ∀ j, (¬ ∃ i, b.wires i = j) → w j = v j
          · exfalso; exact huv fun j hja hjb ↦ (h1 j hja).trans (h2 j hjb)
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, zero_mul]
    rw [hmul_eval g' g hdisj, hmul_eval g g' (fun k₁ k₂ ↦ (hdisj k₂ k₁).symm)]
    have hiff : (∀ j, (¬ ∃ i, g'.wires i = j) → (¬ ∃ i, g.wires i = j) → u j = v j) ↔
        (∀ j, (¬ ∃ i, g.wires i = j) → (¬ ∃ i, g'.wires i = j) → u j = v j) :=
      ⟨fun h j hb ha ↦ h j ha hb, fun h j ha hb ↦ h j hb ha⟩
    by_cases huv : ∀ j, (¬ ∃ i, g'.wires i = j) → (¬ ∃ i, g.wires i = j) → u j = v j
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd huv hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd (hiff.mp huv) hc, mul_comm]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc huv,
        ite_eq_right_iff.mpr fun hc ↦ absurd (hiff.mpr hc) huv]
  ext z
  have hvec := congr_fun (congr_arg (fun M : Matrix _ _ ℂ ↦ M *ᵥ ψ.ofLp) hmat) z
  simpa [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply,
    Matrix.mulVec_mulVec] using hvec

private theorem circuit_eval_comm_gate {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (g : Cslib.Quantum.PlacedGate n) (hdisj : ∀ g' ∈ C, ∀ k₁ k₂, g'.wires k₁ ≠ g.wires k₂)
    (ψ : Qubits n) :
    Cslib.Quantum.Circuit.eval C (g.eval ψ) = g.eval (Cslib.Quantum.Circuit.eval C ψ) := by
  induction C generalizing ψ with
  | nil => simp
  | cons g' C' ih =>
    rw [Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_cons,
      ← ih (fun h hh ↦ hdisj h (List.mem_cons_of_mem _ hh)),
      placedGate_eval_comm g' g (hdisj g' (List.mem_cons_self ..))]

/-- Applying Hadamard gates to every qubit of `|0⟩^{⊗ n}` prepares `|+⟩^{⊗ n}`. -/
theorem eval_hadamardLayer_ket_zero (n : ℕ) :
    Cslib.Quantum.Circuit.eval (hadamardLayer n) (ket (fun _ : Fin n ↦ false)) = plusState n := by
  have hrec : ∀ (l : List (Fin n)), l.Nodup →
      ∀ y : Fin n → Bool,
      (Cslib.Quantum.Circuit.eval (l.map hadamardOn) (ket (fun _ : Fin n ↦ false))).ofLp y =
      if ∀ j : Fin n, j ∉ l → y j = false then
        (((Real.sqrt (2 ^ l.length : ℕ))⁻¹ : ℝ) : ℂ) else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ y
      simp only [List.map_nil, Cslib.Quantum.Circuit.eval_nil, ket_apply, List.not_mem_nil,
        not_false_eq_true, forall_const, List.length_nil, pow_zero, Nat.cast_one, Real.sqrt_one,
        inv_one, Complex.ofReal_one]
      have hiff : (y = fun _ ↦ false) ↔ ∀ j : Fin n, y j = false :=
        ⟨fun h j ↦ congr_fun h j, fun h ↦ funext h⟩
      by_cases hy : ∀ j, y j = false
      · simp [hiff.mpr hy]
      · simp [hy, mt hiff.mp hy]
    | cons a t ih =>
      intro hnd y
      rw [List.nodup_cons] at hnd
      obtain ⟨hat, hnd_t⟩ := hnd
      rw [List.map_cons, Cslib.Quantum.Circuit.eval_cons]
      have hcomm := circuit_eval_comm_gate (t.map hadamardOn) (hadamardOn a) (by
        intro g' hg' k₁ k₂
        simp only [List.mem_map] at hg'
        obtain ⟨b, hbt, rfl⟩ := hg'
        intro hba
        have hEq : b = a := hba
        exact hat (hEq ▸ hbt)) (ket (fun _ : Fin n ↦ false))
      rw [hcomm, eval_hadamardOn, ih hnd_t, ih hnd_t]
      have hcond_false : (∀ j : Fin n, j ∉ t → Function.update y a false j = false) ↔
          (∀ j : Fin n, j ∉ a :: t → y j = false) := by
        constructor
        · intro h j hj
          have hja : j ≠ a := fun heq ↦ hj (heq ▸ List.mem_cons_self ..)
          have hjt : j ∉ t := fun ht ↦ hj (List.mem_cons_of_mem _ ht)
          simpa [Function.update, hja] using h j hjt
        · intro h j hj
          by_cases hja : j = a
          · subst hja; simp
          · simpa [Function.update, hja] using h j (by simp [hja, hj])
      have hcond_true : ¬ (∀ j : Fin n, j ∉ t → Function.update y a true j = false) := by
        intro h
        have := h a hat
        simp at this
      simp only [hcond_true, ↓reduceIte, mul_zero, add_zero]
      by_cases hy : ∀ j : Fin n, j ∉ a :: t → y j = false
      · have hL : (if ∀ j : Fin n, j ∉ t → Function.update y a false j = false then
            (((Real.sqrt (2 ^ t.length : ℕ))⁻¹ : ℝ) : ℂ) else 0) =
            (((Real.sqrt (2 ^ t.length : ℕ))⁻¹ : ℝ) : ℂ) :=
          ite_eq_left_iff.mpr fun hc ↦ absurd (hcond_false.mpr hy) hc
        have hR : (if ∀ j : Fin n, j ∉ a :: t → y j = false then
            (((Real.sqrt (2 ^ (a :: t).length : ℕ))⁻¹ : ℝ) : ℂ) else 0) =
            (((Real.sqrt (2 ^ (a :: t).length : ℕ))⁻¹ : ℝ) : ℂ) :=
          ite_eq_left_iff.mpr fun hc ↦ absurd hy hc
        rw [hL, hR]
        have hsqrt : Real.sqrt (2 ^ (a :: t).length : ℕ) =
            Real.sqrt 2 * Real.sqrt (2 ^ t.length : ℕ) := by
          simp only [List.length_cons, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
          exact Real.sqrt_mul (by norm_num) _
        rw [hsqrt, mul_inv]
        push_cast
        ring
      · have hL : (if ∀ j : Fin n, j ∉ t → Function.update y a false j = false then
            (((Real.sqrt (2 ^ t.length : ℕ))⁻¹ : ℝ) : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc ↦ absurd (hcond_false.mp hc) hy
        have hR : (if ∀ j : Fin n, j ∉ a :: t → y j = false then
            (((Real.sqrt (2 ^ (a :: t).length : ℕ))⁻¹ : ℝ) : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hy
        rw [hL, hR, mul_zero]
  ext y
  have := hrec (List.finRange n) (List.nodup_finRange n) y
  simp only [List.mem_finRange, not_true_eq_false, IsEmpty.forall_iff, implies_true, ↓reduceIte,
    List.length_finRange] at this
  exact this

/-! ### Transverse-field X-mixer Hamiltonian and unitary -/

/-- Pauli-`X` matrix acting on wire `i` of an `n`-qubit system. -/
noncomputable def pauliXOn {n : ℕ} (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ if y = Function.update x i (!x i) then 1 else 0

/-- Coordinate entry of `pauliXOn i`. -/
@[simp] theorem pauliXOn_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    pauliXOn i y x = if y = Function.update x i (!x i) then 1 else 0 := by
  rfl

private theorem flip_involutive {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i) i)) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update, h]

private theorem flip_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    Function.update (Function.update x i (!x i)) j (!(Function.update x i (!x i) j)) =
      Function.update (Function.update x j (!x j)) i (!(Function.update x j (!x j) i)) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [Function.update, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Function.update, Ne.symm hij]
    · simp [Function.update, hki, hkj]

/-- Each single-qubit Pauli-`X` operator `X_i` is Hermitian. -/
theorem pauliXOn_isHermitian {n : ℕ} (i : Fin n) : (pauliXOn i).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliXOn_apply]
  have hiff : (x = Function.update y i (!y i)) ↔ (y = Function.update x i (!x i)) := by
    constructor <;> intro h
    · subst h; exact (flip_involutive i y).symm
    · subst h; exact (flip_involutive i x).symm
  by_cases h : x = Function.update y i (!y i)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd (hiff.mp h) hc, star_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      ite_eq_right_iff.mpr fun hc ↦ absurd (hiff.mpr hc) h, star_zero]

/-- Action of `pauliXOn i` on an amplitude vector swaps the `i`-th bit. -/
theorem pauliXOn_mulVec {n : ℕ} (i : Fin n) (v : (Fin n → Bool) → ℂ) (y : Fin n → Bool) :
    (pauliXOn i *ᵥ v) y = v (Function.update y i (!y i)) := by
  simp only [Matrix.mulVec, dotProduct, pauliXOn_apply]
  rw [Finset.sum_eq_single (Function.update y i (!y i))]
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (flip_involutive i y).symm hc, one_mul]
  · intro x _ hne
    have : y ≠ Function.update x i (!x i) := by
      intro h
      apply hne
      rw [h]
      exact (flip_involutive i x).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The transverse-field mixer Hamiltonian `H_D^X = ∑_{i=1}^n X_i` (Eq. (1), `eq:x-mixer`). -/
noncomputable def xMixerHamiltonian (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, pauliXOn i

/-- `H_D^X` is Hermitian. -/
theorem xMixerHamiltonian_isHermitian (n : ℕ) : (xMixerHamiltonian n).IsHermitian := by
  rw [xMixerHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ pauliXOn_isHermitian i

/-- `|+⟩^{⊗ n}` is an eigenstate of `H_D^X` with eigenvalue `n` (`main.tex`, Sec. 2, L74). -/
theorem xMixerHamiltonian_mulVec_plusState (n : ℕ) :
    xMixerHamiltonian n *ᵥ (plusState n).ofLp = (n : ℂ) • (plusState n).ofLp := by
  ext y
  rw [xMixerHamiltonian, Matrix.sum_mulVec, Finset.sum_apply]
  simp [pauliXOn_mulVec, plusState_apply]

/-- Single-qubit X-rotation linear map `cos(β) I - i sin(β) X_i`. -/
private noncomputable def rxLinearMap {n : ℕ} (i : Fin n) (β : ℝ) :
    Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    (Real.cos β : ℂ) * ψ.ofLp x -
      Complex.I * (Real.sin β : ℂ) * ψ.ofLp (Function.update x i (!x i))
  map_add' ψ φ := by
    ext x
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext x
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem rxLinearMap_comp_neg {n : ℕ} (i : Fin n) (β : ℝ) (ψ : Qubits n) :
    rxLinearMap i (-β) (rxLinearMap i β ψ) = ψ := by
  ext x
  have hflip : Function.update (Function.update x i (!x i)) i
      (!(Function.update x i (!x i) i)) = x := flip_involutive i x
  simp only [rxLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, hflip]
  have hsc : ((Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq β
  calc
    (Real.cos β : ℂ) *
        ((Real.cos β : ℂ) * ψ.ofLp x -
          Complex.I * (Real.sin β : ℂ) * ψ.ofLp (Function.update x i (!x i))) -
      Complex.I * -(Real.sin β : ℂ) *
        ((Real.cos β : ℂ) * ψ.ofLp (Function.update x i (!x i)) -
          Complex.I * (Real.sin β : ℂ) * ψ.ofLp x)
      = ((Real.cos β : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin β : ℂ) ^ 2) * ψ.ofLp x := by ring
    _ = ((Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2) * ψ.ofLp x := by
          rw [Complex.I_sq]; ring
    _ = ψ.ofLp x := by rw [hsc, one_mul]

private theorem norm_rxLinearMap {n : ℕ} (i : Fin n) (β : ℝ) (ψ : Qubits n) :
    ‖rxLinearMap i β ψ‖ = ‖ψ‖ := by
  have hsq : ‖rxLinearMap i β ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hpair : ∀ a b : ℂ,
        ‖(Real.cos β : ℂ) * a - Complex.I * (Real.sin β : ℂ) * b‖ ^ 2 +
        ‖(Real.cos β : ℂ) * b - Complex.I * (Real.sin β : ℂ) * a‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      intro a b
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have hsc := Real.cos_sq_add_sin_sq β
      linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * hsc
    have h2 : 2 * ∑ x : Fin n → Bool, ‖(rxLinearMap i β ψ).ofLp x‖ ^ 2 =
        2 * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
      let flip : Equiv.Perm (Fin n → Bool) :=
        { toFun := fun x ↦ Function.update x i (!x i)
          invFun := fun x ↦ Function.update x i (!x i)
          left_inv := flip_involutive i
          right_inv := flip_involutive i }
      have hsum_flip : ∑ x : Fin n → Bool, ‖(rxLinearMap i β ψ).ofLp (flip x)‖ ^ 2 =
          ∑ x : Fin n → Bool, ‖(rxLinearMap i β ψ).ofLp x‖ ^ 2 :=
        Equiv.sum_comp flip (fun x ↦ ‖(rxLinearMap i β ψ).ofLp x‖ ^ 2)
      have hsum_flip_ψ : ∑ x : Fin n → Bool, ‖ψ.ofLp (flip x)‖ ^ 2 =
          ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 :=
        Equiv.sum_comp flip (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
      calc
        2 * ∑ x : Fin n → Bool, ‖(rxLinearMap i β ψ).ofLp x‖ ^ 2
            = (∑ x, ‖(rxLinearMap i β ψ).ofLp x‖ ^ 2) +
                (∑ x, ‖(rxLinearMap i β ψ).ofLp (flip x)‖ ^ 2) := by
              rw [hsum_flip, two_mul]
        _ = ∑ x, (‖(rxLinearMap i β ψ).ofLp x‖ ^ 2 + ‖(rxLinearMap i β ψ).ofLp (flip x)‖ ^ 2) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ x, (‖ψ.ofLp x‖ ^ 2 + ‖ψ.ofLp (flip x)‖ ^ 2) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              have hfx : Function.update (flip x) i (!(flip x i)) = x := flip_involutive i x
              change ‖(Real.cos β : ℂ) * ψ.ofLp x -
                  Complex.I * (Real.sin β : ℂ) * ψ.ofLp (flip x)‖ ^ 2 +
                ‖(Real.cos β : ℂ) * ψ.ofLp (flip x) -
                  Complex.I * (Real.sin β : ℂ) *
                    ψ.ofLp (Function.update (flip x) i (!(flip x i)))‖ ^ 2 = _
              rw [hfx]
              exact hpair (ψ.ofLp x) (ψ.ofLp (flip x))
        _ = (∑ x, ‖ψ.ofLp x‖ ^ 2) + (∑ x, ‖ψ.ofLp (flip x)‖ ^ 2) := Finset.sum_add_distrib
        _ = 2 * ∑ x, ‖ψ.ofLp x‖ ^ 2 := by rw [hsum_flip_ψ, two_mul]
    linarith
  nlinarith [norm_nonneg (rxLinearMap i β ψ), norm_nonneg ψ]

/-- Single-qubit Pauli-`X` rotation unitary `exp(-i β X_i) = cos(β) I - i sin(β) X_i`. -/
noncomputable def rxUnitary {n : ℕ} (i : Fin n) (β : ℝ) : Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (rxLinearMap i β)
    (rxLinearMap i (-β))
    (LinearMap.ext fun ψ ↦ by simpa using rxLinearMap_comp_neg i (-β) ψ)
    (LinearMap.ext fun ψ ↦ rxLinearMap_comp_neg i β ψ)
  norm_map' := norm_rxLinearMap i β

/-- Coordinate action of `rxUnitary i β`. -/
@[simp] theorem rxUnitary_apply {n : ℕ} (i : Fin n) (β : ℝ) (ψ : Qubits n) (x : Fin n → Bool) :
    (rxUnitary i β ψ).ofLp x =
      (Real.cos β : ℂ) * ψ.ofLp x -
        Complex.I * (Real.sin β : ℂ) * ψ.ofLp (Function.update x i (!x i)) := by
  rfl

/-- Single-qubit `X`-rotations on any two wires commute. -/
theorem rxUnitary_comm {n : ℕ} (i j : Fin n) (β₁ β₂ : ℝ) (ψ : Qubits n) :
    rxUnitary i β₁ (rxUnitary j β₂ ψ) = rxUnitary j β₂ (rxUnitary i β₁ ψ) := by
  ext x
  simp only [rxUnitary_apply]
  by_cases hij : i = j
  · subst hij
    rw [flip_involutive i x]
    ring
  · rw [flip_comm hij x]
    ring

/-- Product of `rxUnitary` over a list of wires. -/
private noncomputable def rxListUnitary {n : ℕ} :
    List (Fin n) → ℝ → (Qubits n ≃ₗᵢ[ℂ] Qubits n)
  | [], _ => LinearIsometryEquiv.refl ℂ (Qubits n)
  | i :: l, β => (rxListUnitary l β).trans (rxUnitary i β)

/-- The transverse-field X-mixer unitary `U_D^X(β) = exp(-i β H_D^X)` on `n` qubits. -/
noncomputable def xMixerUnitary (n : ℕ) (β : ℝ) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  rxListUnitary (List.finRange n) β

private theorem rxUnitary_plusState {n : ℕ} (i : Fin n) (β : ℝ) :
    rxUnitary i β (plusState n) =
      Complex.exp (((-β : ℝ) : ℂ) * Complex.I) • plusState n := by
  ext x
  simp only [rxUnitary_apply, plusState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `|+⟩^{⊗ n}` evolves by a global phase `exp(-i n β)` under `U_D^X(β)`. -/
theorem xMixerUnitary_plusState (n : ℕ) (β : ℝ) :
    xMixerUnitary n β (plusState n) =
      Complex.exp (((-(n * β) : ℝ) : ℂ) * Complex.I) • plusState n := by
  have hrec : ∀ (l : List (Fin n)),
      rxListUnitary l β (plusState n) =
        Complex.exp (((-(l.length * β) : ℝ) : ℂ) * Complex.I) • plusState n := by
    intro l
    induction l with
    | nil =>
      simp [rxListUnitary]
    | cons i t ih =>
      simp only [rxListUnitary, LinearIsometryEquiv.trans_apply, ih, map_smul,
        rxUnitary_plusState, smul_smul, ← Complex.exp_add, List.length_cons]
      congr 2
      push_cast
      ring
  simpa [xMixerUnitary] using hrec (List.finRange n)

private theorem hasDerivAt_rxListUnitary {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (β : ℝ)
    (ψ : Qubits n) (x : Fin n → Bool) :
    HasDerivAt (fun t ↦ (rxListUnitary l t ψ).ofLp x)
      (-Complex.I * ∑ i ∈ l.toFinset, (pauliXOn i *ᵥ (rxListUnitary l β ψ).ofLp) x) β := by
  induction l generalizing x with
  | nil =>
    simp only [rxListUnitary, LinearIsometryEquiv.coe_refl, id_eq, List.toFinset_nil,
      Finset.sum_empty, mul_zero]
    exact hasDerivAt_const β _
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hat, hnd_t⟩ := hl
    let flipA := Function.update x a (!x a)
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin β : ℂ)) β := by
      have hc := (Real.hasDerivAt_cos β).ofReal_comp
      simpa using hc
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ)) (Real.cos β : ℂ) β := by
      have hs := (Real.hasDerivAt_sin β).ofReal_comp
      simpa using hs
    have hf1 := ih hnd_t x
    have hf2 := ih hnd_t flipA
    have hsub := (h1.mul hf1).sub ((h2.const_mul Complex.I).mul hf2)
    have hfun : (fun u ↦ (rxListUnitary (a :: t) u ψ).ofLp x) =
        fun u ↦ (Real.cos u : ℂ) * (rxListUnitary t u ψ).ofLp x -
          Complex.I * (Real.sin u : ℂ) * (rxListUnitary t u ψ).ofLp flipA := by
      ext u
      simp [rxListUnitary, rxUnitary_apply, flipA]
    rw [hfun]
    have hderiv_eq :
        (-(Real.sin β : ℂ) * (rxListUnitary t β ψ).ofLp x +
          (Real.cos β : ℂ) *
            (-Complex.I * ∑ i ∈ t.toFinset, (pauliXOn i *ᵥ (rxListUnitary t β ψ).ofLp) x)) -
        (Complex.I * (Real.cos β : ℂ) * (rxListUnitary t β ψ).ofLp flipA +
          Complex.I * (Real.sin β : ℂ) *
            (-Complex.I * ∑ i ∈ t.toFinset, (pauliXOn i *ᵥ (rxListUnitary t β ψ).ofLp) flipA)) =
        -Complex.I * ∑ i ∈ (a :: t).toFinset,
          (pauliXOn i *ᵥ (rxListUnitary (a :: t) β ψ).ofLp) x := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hat)]
      have ha_term : (pauliXOn a *ᵥ (rxListUnitary (a :: t) β ψ).ofLp) x =
          (Real.cos β : ℂ) * (rxListUnitary t β ψ).ofLp flipA -
            Complex.I * (Real.sin β : ℂ) * (rxListUnitary t β ψ).ofLp x := by
        rw [pauliXOn_mulVec]
        simp only [rxListUnitary, LinearIsometryEquiv.trans_apply, rxUnitary_apply]
        change (Real.cos β : ℂ) * (rxListUnitary t β ψ).ofLp flipA -
            Complex.I * (Real.sin β : ℂ) *
              (rxListUnitary t β ψ).ofLp (Function.update flipA a (!flipA a)) = _
        rw [show Function.update flipA a (!flipA a) = x from flip_involutive a x]
      have ht_sum : ∑ i ∈ t.toFinset, (pauliXOn i *ᵥ (rxListUnitary (a :: t) β ψ).ofLp) x =
          (Real.cos β : ℂ) * ∑ i ∈ t.toFinset, (pauliXOn i *ᵥ (rxListUnitary t β ψ).ofLp) x -
          Complex.I * (Real.sin β : ℂ) *
            ∑ i ∈ t.toFinset, (pauliXOn i *ᵥ (rxListUnitary t β ψ).ofLp) flipA := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun heq ↦ hat (heq ▸ List.mem_toFinset.mp hi)
        rw [pauliXOn_mulVec, pauliXOn_mulVec, pauliXOn_mulVec]
        simp only [rxListUnitary, LinearIsometryEquiv.trans_apply, rxUnitary_apply]
        have hfc : Function.update (Function.update x i (!x i)) a
            (!(Function.update x i (!x i) a)) = Function.update flipA i (!flipA i) :=
          flip_comm hia x
        rw [hfc]
      rw [ha_term, ht_sum]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← hderiv_eq]
    exact hsub

/-- Schrödinger equation for the X-mixer: `d/dβ (U_D^X(β) ψ)_x = -i (H_D^X U_D^X(β) ψ)_x`. -/
theorem hasDerivAt_xMixerUnitary (n : ℕ) (β : ℝ) (ψ : Qubits n) (x : Fin n → Bool) :
    HasDerivAt (fun t ↦ (xMixerUnitary n t ψ).ofLp x)
      (-Complex.I * (xMixerHamiltonian n *ᵥ (xMixerUnitary n β ψ).ofLp) x) β := by
  have h := hasDerivAt_rxListUnitary (List.finRange n) (List.nodup_finRange n) β ψ x
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [hfin] at h
  have hsum : (xMixerHamiltonian n *ᵥ (xMixerUnitary n β ψ).ofLp) x =
      ∑ i : Fin n, (pauliXOn i *ᵥ (xMixerUnitary n β ψ).ofLp) x := by
    rw [xMixerHamiltonian, Matrix.sum_mulVec, Finset.sum_apply]
  rw [hsum]
  exact h

/-! ### Grover-mixer unitary and GM-QAOA -/

/-- Projection coefficient `1 - e^{-i β}` appearing in the Grover-mixer unitary (Eq. (4)). -/
private noncomputable def groverCoeff (β : ℝ) : ℂ :=
  1 - Complex.exp (((-β : ℝ) : ℂ) * Complex.I)

private theorem groverCoeff_add_conj (β : ℝ) :
    groverCoeff β + starRingEnd ℂ (groverCoeff β) = (‖groverCoeff β‖ : ℂ) ^ 2 := by
  have hconj : starRingEnd ℂ (Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((β : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  have hmul : Complex.exp (((-β : ℝ) : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have : (((-β : ℝ) : ℂ) * Complex.I + (β : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have hnorm : (‖groverCoeff β‖ : ℂ) ^ 2 = groverCoeff β * starRingEnd ℂ (groverCoeff β) := by
    rw [mul_comm, Complex.conj_mul']
  rw [hnorm, groverCoeff, map_sub, map_one, hconj]
  linear_combination -hmul

private theorem groverCoeff_inv (β : ℝ) :
    groverCoeff (-β) + groverCoeff β - groverCoeff (-β) * groverCoeff β = 0 := by
  have hmul : Complex.exp ((β : ℂ) * Complex.I) * Complex.exp (((-β : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have : ((β : ℂ) * Complex.I + ((-β : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  simp only [groverCoeff, neg_neg]
  linear_combination -hmul

private noncomputable def groverMixerLinearMap {n : ℕ} (ψ₀ : Qubits n) (β : ℝ) :
    Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := ψ - (groverCoeff β * ⟪ψ₀, ψ⟫) • ψ₀
  map_add' ψ φ := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c ψ := by
    simp only [inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]
    ring_nf

/-- The Grover-mixer unitary `U_D^{Grover}(β) = I - (1 - e^{-iβ}) |ψ_0⟩⟨ψ_0|` (Eq. (4)). -/
noncomputable def groverMixer {n : ℕ} (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β : ℝ) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (groverMixerLinearMap ψ₀ β)
    (groverMixerLinearMap ψ₀ (-β))
    (LinearMap.ext fun ψ ↦ by
      have hself : ⟪ψ₀, ψ₀⟫ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
      have hinv := groverCoeff_inv (-β)
      rw [neg_neg] at hinv
      simp only [LinearMap.comp_apply, LinearMap.id_apply, groverMixerLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, inner_sub_right, inner_smul_right, hself, mul_one]
      have hsub : ψ - (groverCoeff (-β) * ⟪ψ₀, ψ⟫) • ψ₀ -
          (groverCoeff β * (⟪ψ₀, ψ⟫ - groverCoeff (-β) * ⟪ψ₀, ψ⟫)) • ψ₀ =
          ψ - ((groverCoeff β + groverCoeff (-β) - groverCoeff β * groverCoeff (-β)) *
            ⟪ψ₀, ψ⟫) • ψ₀ := by
        rw [sub_sub, ← add_smul]; congr 2; ring
      rw [hsub, hinv, zero_mul, zero_smul, sub_zero])
    (LinearMap.ext fun ψ ↦ by
      have hself : ⟪ψ₀, ψ₀⟫ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
      have hinv := groverCoeff_inv β
      simp only [LinearMap.comp_apply, LinearMap.id_apply, groverMixerLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, inner_sub_right, inner_smul_right, hself, mul_one]
      have hsub : ψ - (groverCoeff β * ⟪ψ₀, ψ⟫) • ψ₀ -
          (groverCoeff (-β) * (⟪ψ₀, ψ⟫ - groverCoeff β * ⟪ψ₀, ψ⟫)) • ψ₀ =
          ψ - ((groverCoeff (-β) + groverCoeff β - groverCoeff (-β) * groverCoeff β) *
            ⟪ψ₀, ψ⟫) • ψ₀ := by
        rw [sub_sub, ← add_smul]; congr 2; ring
      rw [hsub, hinv, zero_mul, zero_smul, sub_zero])
  norm_map' ψ := by
    change ‖groverMixerLinearMap ψ₀ β ψ‖ = ‖ψ‖
    have hsq : ‖groverMixerLinearMap ψ₀ β ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      set a := groverCoeff β * ⟪ψ₀, ψ⟫
      have hinner : ⟪ψ, a • ψ₀⟫ = a * starRingEnd ℂ ⟪ψ₀, ψ⟫ := by
        rw [inner_smul_right, inner_conj_symm]
      have hnorm : ‖ψ - a • ψ₀‖ ^ 2 =
          ‖ψ‖ ^ 2 - 2 * (⟪ψ, a • ψ₀⟫).re + ‖a • ψ₀‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) ψ (a • ψ₀)
      have hre : 2 * (a * starRingEnd ℂ ⟪ψ₀, ψ⟫).re =
          (groverCoeff β + starRingEnd ℂ (groverCoeff β)).re * ‖⟪ψ₀, ψ⟫‖ ^ 2 := by
        have h1 (z : ℂ) : 2 * z.re = (z + starRingEnd ℂ z).re := by
          simp only [Complex.add_re, Complex.conj_re]
          ring
        rw [h1]
        have h2 : a * starRingEnd ℂ ⟪ψ₀, ψ⟫ +
            starRingEnd ℂ (a * starRingEnd ℂ ⟪ψ₀, ψ⟫) =
            (groverCoeff β + starRingEnd ℂ (groverCoeff β)) * ((‖⟪ψ₀, ψ⟫‖ ^ 2 : ℝ) : ℂ) := by
          have hconj : ((‖⟪ψ₀, ψ⟫‖ ^ 2 : ℝ) : ℂ) =
              ⟪ψ₀, ψ⟫ * starRingEnd ℂ ⟪ψ₀, ψ⟫ := by
            rw [Complex.ofReal_pow, mul_comm, Complex.conj_mul']
          simp only [a, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hconj]
          ring
        rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hcoeff_re : (groverCoeff β + starRingEnd ℂ (groverCoeff β)).re =
          ‖groverCoeff β‖ ^ 2 := by
        rw [groverCoeff_add_conj]
        norm_cast
      change ‖ψ - a • ψ₀‖ ^ 2 = ‖ψ‖ ^ 2
      rw [hnorm, hinner, hre, hcoeff_re, norm_smul, hψ₀, mul_one, norm_mul, mul_pow]
      ring
    nlinarith [norm_nonneg (groverMixerLinearMap ψ₀ β ψ), norm_nonneg ψ]

/-- Action of `groverMixer` on a state vector. -/
@[simp] theorem groverMixer_apply {n : ℕ} (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β : ℝ)
    (ψ : Qubits n) :
    groverMixer ψ₀ hψ₀ β ψ =
      ψ - ((1 - Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) * ⟪ψ₀, ψ⟫) • ψ₀ := by
  rfl

/-- Eq. (4) of `main.tex`: if `U_S |0⟩^{⊗ n} = |ψ_0⟩`, then `groverMixer ψ₀ hψ₀ β` equals
`U_S (I - (1 - e^{-iβ}) |0⟩⟨0|^{⊗ n}) U_S†`. -/
theorem groverMixer_eq_conj_zeroProj {n : ℕ} (U_S : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (hprep : U_S (ket (fun _ : Fin n ↦ false)) = ψ₀)
    (β : ℝ) (ψ : Qubits n) :
    groverMixer ψ₀ hψ₀ β ψ =
      U_S (groverMixer (ket (fun _ : Fin n ↦ false)) (norm_ket _) β (U_S.symm ψ)) := by
  have hinner : ⟪ket (fun _ : Fin n ↦ false), U_S.symm ψ⟫ = ⟪ψ₀, ψ⟫ := by
    rw [← U_S.inner_map_map, hprep, U_S.apply_symm_apply]
  simp only [groverMixer_apply, map_sub, map_smul, U_S.apply_symm_apply, hprep, hinner]

/-! ### Depth-`p` QAOA and GM-QAOA states -/

/-- Depth-`p` QAOA output state
`|ψ(β⃗, γ⃗)⟩ = U_D(β_p) U_P(γ_p) ⋯ U_D(β_1) U_P(γ_1) |ψ_0⟩` (Eq. (2), `eq:final-state`). -/
noncomputable def qaoaState {n : ℕ} (U_P U_D : ℝ → (Qubits n ≃ₗᵢ[ℂ] Qubits n))
    (ψ₀ : Qubits n) : ∀ {p : ℕ}, (Fin p → ℝ) → (Fin p → ℝ) → Qubits n
  | 0, _, _ => ψ₀
  | p + 1, β, γ =>
      U_D (β (Fin.last p)) (U_P (γ (Fin.last p))
        (qaoaState U_P U_D ψ₀ (β ∘ Fin.castSucc) (γ ∘ Fin.castSucc)))

/-- Depth-0 QAOA state equals the initial state. -/
@[simp] theorem qaoaState_zero {n : ℕ} (U_P U_D : ℝ → (Qubits n ≃ₗᵢ[ℂ] Qubits n))
    (ψ₀ : Qubits n) (β γ : Fin 0 → ℝ) :
    qaoaState U_P U_D ψ₀ β γ = ψ₀ := by
  rfl

/-- Inductive step for depth-`(p + 1)` QAOA state. -/
@[simp] theorem qaoaState_succ {n p : ℕ} (U_P U_D : ℝ → (Qubits n ≃ₗᵢ[ℂ] Qubits n))
    (ψ₀ : Qubits n) (β γ : Fin (p + 1) → ℝ) :
    qaoaState U_P U_D ψ₀ β γ =
      U_D (β (Fin.last p)) (U_P (γ (Fin.last p))
        (qaoaState U_P U_D ψ₀ (β ∘ Fin.castSucc) (γ ∘ Fin.castSucc))) := by
  rfl

/-- QAOA evolution preserves state norm. -/
theorem norm_qaoaState {n : ℕ} (U_P U_D : ℝ → (Qubits n ≃ₗᵢ[ℂ] Qubits n))
    (ψ₀ : Qubits n) {p : ℕ} (β γ : Fin p → ℝ) :
    ‖qaoaState U_P U_D ψ₀ β γ‖ = ‖ψ₀‖ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [qaoaState_succ, LinearIsometryEquiv.norm_map]
    exact ih (β ∘ Fin.castSucc) (γ ∘ Fin.castSucc)

/-- Depth-`p` Grover-mixer QAOA (GM-QAOA) output state. -/
noncomputable def gmQaoaState {n : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) {p : ℕ} (β γ : Fin p → ℝ) : Qubits n :=
  qaoaState (problemUnitary H) (groverMixer ψ₀ hψ₀) ψ₀ β γ

/-- Unfolding `gmQaoaState` into `qaoaState`. -/
theorem gmQaoaState_eq_qaoaState {n p : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β γ : Fin p → ℝ) :
    gmQaoaState H ψ₀ hψ₀ β γ =
      qaoaState (problemUnitary H) (groverMixer ψ₀ hψ₀) ψ₀ β γ := by
  rfl

/-- Depth-0 GM-QAOA state equals the initial state. -/
@[simp] theorem gmQaoaState_zero {n : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β γ : Fin 0 → ℝ) :
    gmQaoaState H ψ₀ hψ₀ β γ = ψ₀ := by
  rfl

/-- Depth-`(p + 1)` GM-QAOA recurrence. -/
@[simp] theorem gmQaoaState_succ {n p : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β γ : Fin (p + 1) → ℝ) :
    gmQaoaState H ψ₀ hψ₀ β γ =
      groverMixer ψ₀ hψ₀ (β (Fin.last p))
        (problemUnitary H (γ (Fin.last p))
          (gmQaoaState H ψ₀ hψ₀ (β ∘ Fin.castSucc) (γ ∘ Fin.castSucc))) := by
  rfl

/-- A GM-QAOA state prepared from a unit initial state is a unit vector. -/
theorem norm_gmQaoaState {n : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) {p : ℕ} (β γ : Fin p → ℝ) :
    ‖gmQaoaState H ψ₀ hψ₀ β γ‖ = 1 := by
  rw [gmQaoaState, norm_qaoaState, hψ₀]

/-! ### Ground states, success rate, nonuniformity, and postselection -/

/-- The ground-state (solution) space `G` of a diagonal problem Hamiltonian `H`. -/
noncomputable def groundStates {n : ℕ} (H : (Fin n → Bool) → ℝ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun x ↦ ∀ y : Fin n → Bool, H x ≤ H y

/-- Membership characterization for `groundStates H`. -/
theorem mem_groundStates_iff {n : ℕ} (H : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    x ∈ groundStates H ↔ ∀ y : Fin n → Bool, H x ≤ H y := by
  classical
  simp [groundStates]

/-- Every diagonal Hamiltonian on `n` qubits has at least one ground state. -/
theorem groundStates_nonempty {n : ℕ} (H : (Fin n → Bool) → ℝ) :
    (groundStates H).Nonempty := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ H Finset.univ_nonempty
  exact ⟨x, (mem_groundStates_iff H x).mpr fun y ↦ hx y (Finset.mem_univ y)⟩

/-- All ground states of `H` share the exact same energy. -/
theorem eq_of_mem_groundStates {n : ℕ} {H : (Fin n → Bool) → ℝ} {x y : Fin n → Bool}
    (hx : x ∈ groundStates H) (hy : y ∈ groundStates H) : H x = H y :=
  le_antisymm ((mem_groundStates_iff H x).mp hx y) ((mem_groundStates_iff H y).mp hy x)

/-- Orthogonal projector `P_G = ∑_{x ∈ G} |x⟩⟨x|` onto a solution set `G` (`main.tex`, L176). -/
noncomputable def solutionProjector {n : ℕ} (G : Finset (Fin n → Bool)) :
    Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ if x ∈ G then ψ.ofLp x else 0
  map_add' ψ φ := by
    ext x
    by_cases hx : x ∈ G <;> simp [hx]
  map_smul' c ψ := by
    ext x
    by_cases hx : x ∈ G <;> simp [hx]

/-- Coordinate action of `solutionProjector G`. -/
@[simp] theorem solutionProjector_apply {n : ℕ} (G : Finset (Fin n → Bool))
    (ψ : Qubits n) (x : Fin n → Bool) :
    (solutionProjector G ψ).ofLp x = if x ∈ G then ψ.ofLp x else 0 := by
  rfl

/-- `solutionProjector G` equals the outer-product sum `∑_{x ∈ G} |x⟩⟨x|`. -/
theorem solutionProjector_eq_sum_ket {n : ℕ} (G : Finset (Fin n → Bool)) (ψ : Qubits n) :
    solutionProjector G ψ = ∑ x ∈ G, ⟪ket x, ψ⟫ • ket x := by
  ext y
  have hinner : ∀ x : Fin n → Bool, ⟪ket x, ψ⟫ = ψ.ofLp x := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, ket_apply]
  simp only [solutionProjector_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket_apply, hinner, mul_ite, mul_one, mul_zero]
  by_cases hy : y ∈ G
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hy hc, Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Ne.symm hxy]
    · intro h; exact absurd hy h
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hy]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxy : y ≠ x := fun h ↦ hy (h ▸ hx)
    simp [hxy]

/-- Sampling success rate `r = ⟨ψ|P_G|ψ⟩ = ∑_{x ∈ G} |ψ_x|²` (Eq. (10), `eq:sucessrate`). -/
noncomputable def successRate {n : ℕ} (ψ : Qubits n) (G : Finset (Fin n → Bool)) : ℝ :=
  Cslib.Quantum.measureProb ψ G

/-- `successRate` agrees with `Cslib.Quantum.measureProb`. -/
theorem successRate_eq_measureProb {n : ℕ} (ψ : Qubits n) (G : Finset (Fin n → Bool)) :
    successRate ψ G = Cslib.Quantum.measureProb ψ G := by
  rfl

/-- `successRate ψ G` is nonnegative. -/
theorem successRate_nonneg {n : ℕ} (ψ : Qubits n) (G : Finset (Fin n → Bool)) :
    0 ≤ successRate ψ G :=
  Cslib.Quantum.measureProb_nonneg ψ G

/-- `successRate ψ G ≤ 1` for every unit state `ψ`. -/
theorem successRate_le_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (G : Finset (Fin n → Bool)) :
    successRate ψ G ≤ 1 := by
  calc
    successRate ψ G ≤ Cslib.Quantum.measureProb ψ Finset.univ :=
      Cslib.Quantum.measureProb_le_measureProb_univ ψ G
    _ = ‖ψ‖ ^ 2 := Cslib.Quantum.measureProb_univ ψ
    _ = 1 := by rw [hψ, one_pow]

/-- Expectation-value formula `⟨ψ, P_G ψ⟩ = r` (Eq. (10), `eq:sucessrate`). -/
theorem inner_solutionProjector_eq_successRate {n : ℕ} (ψ : Qubits n)
    (G : Finset (Fin n → Bool)) :
    ⟪ψ, solutionProjector G ψ⟫ = (successRate ψ G : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, successRate, Cslib.Quantum.measureProb]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, solutionProjector_apply,
    Complex.ofReal_sum, Complex.ofReal_pow, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, Complex.conj_mul']

/-- Nonuniformity `η(Q) = ‖U_G - Q‖_{TV}` of a distribution `Q` relative to the uniform
distribution on a nonempty finite set `G` (Eqs. (6)–(7), `eq:tvd`–`eq:nonuniformity`). -/
noncomputable def nonuniformity {α : Type*} [Fintype α]
    (G : Finset α) (hG : G.Nonempty) (Q : PMF α) : ℝ :=
  dist Q (Cslib.Probability.PMF.uniformOfFinset G hG)

/-- `nonuniformity G hG Q` equals the total-variation metric distance to the uniform distribution
on `G`. -/
theorem nonuniformity_eq_dist {α : Type*} [Fintype α]
    (G : Finset α) (hG : G.Nonempty) (Q : PMF α) :
    nonuniformity G hG Q = dist Q (Cslib.Probability.PMF.uniformOfFinset G hG) := by
  rfl

/-- Explicit total-variation formula `η(Q) = (1/2) ∑_x |U_G(x) - Q(x)|` (Eq. (7)). -/
theorem nonuniformity_eq_half_sum {α : Type*} [Fintype α]
    (G : Finset α) (hG : G.Nonempty) (Q : PMF α) :
    nonuniformity G hG Q =
      (∑ x : α,
        |((Cslib.Probability.PMF.uniformOfFinset G hG) x).toReal - (Q x).toReal|) / 2 := by
  rw [nonuniformity, dist_comm, Cslib.Probability.PMF.dist_eq]

/-- Nonuniformity is zero iff `Q` is the uniform distribution on `G`. -/
theorem nonuniformity_eq_zero_iff {α : Type*} [Fintype α]
    (G : Finset α) (hG : G.Nonempty) (Q : PMF α) :
    nonuniformity G hG Q = 0 ↔ Q = Cslib.Probability.PMF.uniformOfFinset G hG :=
  dist_eq_zero

/-- Postselected computational-basis measurement distribution of a unit state `ψ` conditioned on
measuring a solution in `G`. -/
noncomputable def postselectMeasure {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (G : Finset (Fin n → Bool)) (hr : 0 < successRate ψ G) : PMF (Fin n → Bool) :=
  (Cslib.Quantum.measure ψ hψ).filter (G : Set (Fin n → Bool)) <| by
    have hpos :
        0 < ((Cslib.Quantum.measure ψ hψ).toOuterMeasure
          (G : Set (Fin n → Bool))).toReal := by
      rw [Cslib.Quantum.measure_toOuterMeasure_apply,
        ENNReal.toReal_ofReal (Cslib.Quantum.measureProb_nonneg ψ G)]
      exact hr
    exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos

/-- `postselectMeasure` equals `Cslib.Probability.PMF.filter` of `Cslib.Quantum.measure` on `G`. -/
theorem postselectMeasure_eq_filter {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (G : Finset (Fin n → Bool)) (hr : 0 < successRate ψ G)
    (hG : ∃ a ∈ (G : Set (Fin n → Bool)), a ∈ (Cslib.Quantum.measure ψ hψ).support) :
    postselectMeasure ψ hψ G hr =
      (Cslib.Quantum.measure ψ hψ).filter (G : Set (Fin n → Bool)) hG := by
  rfl

/-- Explicit probability of measuring `x` after postselection onto `G`. -/
theorem postselectMeasure_apply_toReal {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (G : Finset (Fin n → Bool)) (hr : 0 < successRate ψ G) (x : Fin n → Bool) :
    (postselectMeasure ψ hψ G hr x).toReal =
      if x ∈ G then ‖ψ.ofLp x‖ ^ 2 / successRate ψ G else 0 := by
  rw [postselectMeasure, Cslib.Probability.PMF.filter_apply_toReal]
  simp only [Finset.mem_coe, Cslib.Quantum.measure_apply,
    Cslib.Quantum.measure_toOuterMeasure_apply,
    ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (Cslib.Quantum.measureProb_nonneg ψ G)]
  rfl

/-! ### Exact uniformity of GM-QAOA (Sec. 2 L95 and Sec. 4 L170) -/

/-- **Amplitude symmetry of GM-QAOA** (`main.tex`, Sec. 2, L95): if two computational-basis states
`x` and `y` have equal initial amplitudes in `ψ₀` and equal problem energies `H(x) = H(y)`, then
they have exactly equal amplitudes in the depth-`p` GM-QAOA state for all parameters `(β⃗, γ⃗)`. -/
theorem gmQaoaState_amplitude_eq {n p : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β γ : Fin p → ℝ) {x y : Fin n → Bool}
    (hinit : ψ₀.ofLp x = ψ₀.ofLp y) (hE : H x = H y) :
    (gmQaoaState H ψ₀ hψ₀ β γ).ofLp x = (gmQaoaState H ψ₀ hψ₀ β γ).ofLp y := by
  induction p with
  | zero =>
    exact hinit
  | succ p ih =>
    have hprev := ih (β ∘ Fin.castSucc) (γ ∘ Fin.castSucc)
    simp only [gmQaoaState, qaoaState_succ, groverMixer_apply, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, problemUnitary_apply] at hprev ⊢
    rw [hE, hprev, hinit]

/-- **Equal ground-state amplitudes under GM-QAOA** (`main.tex`, Sec. 2, L95): starting from
`|+⟩^{⊗ n}` (or any uniform feasible state), all ground states of `H` have identically equal
amplitudes in the GM-QAOA output state at every depth `p` and for all `(β⃗, γ⃗)`. -/
theorem gmQaoaState_groundState_amplitudes_equal {n p : ℕ} (H : (Fin n → Bool) → ℝ)
    (β γ : Fin p → ℝ) {x y : Fin n → Bool}
    (hx : x ∈ groundStates H) (hy : y ∈ groundStates H) :
    (gmQaoaState H (plusState n) (norm_plusState n) β γ).ofLp x =
      (gmQaoaState H (plusState n) (norm_plusState n) β γ).ofLp y :=
  gmQaoaState_amplitude_eq H (plusState n) (norm_plusState n) β γ rfl
    (eq_of_mem_groundStates hx hy)

/-- General uniformity lemma: if a unit state `ψ` has equal amplitude modulus on every `x ∈ G` and
positive success rate `r > 0`, then postselected measurement on `G` is exactly uniform. -/
theorem postselectMeasure_eq_uniform_of_const_norm {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (G : Finset (Fin n → Bool)) (hG : G.Nonempty) (hr : 0 < successRate ψ G)
    (heq : ∀ x ∈ G, ∀ y ∈ G, ‖ψ.ofLp x‖ = ‖ψ.ofLp y‖) :
    postselectMeasure ψ hψ G hr = Cslib.Probability.PMF.uniformOfFinset G hG := by
  ext x
  have hlt1 : postselectMeasure ψ hψ G hr x ≠ ⊤ := PMF.apply_ne_top _ x
  have hlt2 : Cslib.Probability.PMF.uniformOfFinset G hG x ≠ ⊤ := PMF.apply_ne_top _ x
  rw [← ENNReal.ofReal_toReal hlt1, ← ENNReal.ofReal_toReal hlt2]
  congr 1
  rw [postselectMeasure_apply_toReal]
  by_cases hx : x ∈ G
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Cslib.Probability.PMF.uniformOfFinset_apply]
    simp only [hx, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum : successRate ψ G = (G.card : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by
      rw [successRate, Cslib.Quantum.measureProb]
      calc
        ∑ y ∈ G, ‖ψ.ofLp y‖ ^ 2 = ∑ _y ∈ G, ‖ψ.ofLp x‖ ^ 2 :=
          Finset.sum_congr rfl fun y hy ↦ by rw [heq y hy x hx]
        _ = (G.card : ℝ) * ‖ψ.ofLp x‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hnorm_pos : 0 < ‖ψ.ofLp x‖ ^ 2 := by
      by_contra hle
      have h0 : ‖ψ.ofLp x‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
      rw [hsum, h0, mul_zero] at hr
      exact lt_irrefl 0 hr
    rw [hsum, mul_comm, div_mul_eq_div_div, div_self hnorm_pos.ne', one_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, Cslib.Probability.PMF.uniformOfFinset_apply]
    simp only [hx, ↓reduceIte, ENNReal.toReal_zero]

/-- **Exact uniform sampling by GM-QAOA** (`main.tex`, Sec. 4, L170): whenever a GM-QAOA state
(from any unit initial state `ψ₀` that is constant on a nonempty solution set `G` of equal energy)
has positive success rate `r > 0`, postselection onto `G` yields the exact uniform distribution on
`G`. -/
theorem postselectMeasure_gmQaoa_eq_uniform {n p : ℕ} (H : (Fin n → Bool) → ℝ)
    (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (β γ : Fin p → ℝ)
    (G : Finset (Fin n → Bool)) (hG : G.Nonempty)
    (hinit : ∀ x ∈ G, ∀ y ∈ G, ψ₀.ofLp x = ψ₀.ofLp y)
    (hE : ∀ x ∈ G, ∀ y ∈ G, H x = H y)
    (hr : 0 < successRate (gmQaoaState H ψ₀ hψ₀ β γ) G) :
    postselectMeasure (gmQaoaState H ψ₀ hψ₀ β γ) (norm_gmQaoaState H ψ₀ hψ₀ β γ) G hr =
      Cslib.Probability.PMF.uniformOfFinset G hG :=
  postselectMeasure_eq_uniform_of_const_norm _ (norm_gmQaoaState H ψ₀ hψ₀ β γ) G hG hr
    fun x hx y hy ↦ by
      rw [gmQaoaState_amplitude_eq H ψ₀ hψ₀ β γ (hinit x hx y hy) (hE x hx y hy)]

/-- **Zero nonuniformity (`η = 0`) of postselected GM-QAOA** (`main.tex`, Sec. 4, L170). -/
theorem nonuniformity_postselectMeasure_gmQaoa {n p : ℕ} (H : (Fin n → Bool) → ℝ)
    (β γ : Fin p → ℝ)
    (hr : 0 < successRate (gmQaoaState H (plusState n) (norm_plusState n) β γ) (groundStates H)) :
    nonuniformity (groundStates H) (groundStates_nonempty H)
      (postselectMeasure (gmQaoaState H (plusState n) (norm_plusState n) β γ)
        (norm_gmQaoaState H (plusState n) (norm_plusState n) β γ) (groundStates H) hr) = 0 := by
  rw [nonuniformity_eq_zero_iff]
  exact postselectMeasure_gmQaoa_eq_uniform H (plusState n) (norm_plusState n) β γ
    (groundStates H) (groundStates_nonempty H)
    (fun _ _ _ _ ↦ rfl) (fun _ hx _ hy ↦ eq_of_mem_groundStates hx hy) hr

/-- Non-degenerate 3-qubit witness of `nonuniformity_postselectMeasure_gmQaoa`: for the single
positive NAE3SAT clause on `3` variables (6 ground states out of 8) at depth `p = 1` with
`β = γ = 0`, the GM-QAOA state has positive success rate `3 / 4` and exact nonuniformity `0`. -/
theorem witness_gmQaoa_uniformity_three_qubits :
    ∃ (H : (Fin 3 → Bool) → ℝ) (β γ : Fin 1 → ℝ)
      (hr : 0 < successRate (gmQaoaState H (plusState 3) (norm_plusState 3) β γ) (groundStates H)),
      (groundStates H).card = 6 ∧
      nonuniformity (groundStates H) (groundStates_nonempty H)
        (postselectMeasure (gmQaoaState H (plusState 3) (norm_plusState 3) β γ)
          (norm_gmQaoaState H (plusState 3) (norm_plusState 3) β γ) (groundStates H) hr) = 0 := by
  let H : (Fin 3 → Bool) → ℝ := fun x ↦
    if x 0 = x 1 ∧ x 1 = x 2 then 3 else -1
  have hmem : ∀ x : Fin 3 → Bool, x ∈ groundStates H ↔ ¬ (x 0 = x 1 ∧ x 1 = x 2) := by
    intro x
    rw [mem_groundStates_iff]
    constructor
    · intro h heq
      have hle := h (fun i ↦ i = 0)
      simp only [H, heq, Fin.isValue] at hle
      norm_num at hle
    · intro hne y
      simp only [H, hne, ↓reduceIte]
      split_ifs <;> norm_num
  have hcard : (groundStates H).card = 6 := by
    have hfilt : groundStates H = Finset.univ.filter fun x : Fin 3 → Bool ↦
        ¬ (x 0 = x 1 ∧ x 1 = x 2) := by
      ext x; simp [hmem]
    rw [hfilt]
    decide
  let β0 : Fin 1 → ℝ := fun _ ↦ 0
  let γ0 : Fin 1 → ℝ := fun _ ↦ 0
  have hstate : gmQaoaState H (plusState 3) (norm_plusState 3) β0 γ0 = plusState 3 := by
    simp [gmQaoaState, qaoaState_succ, qaoaState_zero, groverMixer_apply, β0, γ0]
  have hr : 0 < successRate
      (gmQaoaState H (plusState 3) (norm_plusState 3) β0 γ0) (groundStates H) := by
    rw [hstate, successRate, Cslib.Quantum.measureProb]
    have hpos_elem : ∀ x ∈ groundStates H, ‖(plusState 3).ofLp x‖ ^ 2 = (1 / 8 : ℝ) := by
      intro x _
      simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [Finset.sum_congr rfl hpos_elem, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  exact ⟨H, β0, γ0, hr, hcard,
    nonuniformity_postselectMeasure_gmQaoa H β0 γ0 hr⟩

end Papers.arxiv_2503_07720
