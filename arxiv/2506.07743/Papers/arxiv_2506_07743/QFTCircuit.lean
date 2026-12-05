module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07743.QuantumRegister2D

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit $n$-Qubit Quantum Fourier Transform Gate Circuit

This module builds on `Papers.«arxiv-2506.07743».QuantumRegister2D` to formalize the explicit
$n$-qubit 1D Quantum Fourier Transform elementary gate circuit (single-qubit Hadamard gates,
two-qubit controlled-phase gates, bit-reversal permutation, concrete gate-list representation,
exact gate count, and circuit-to-unitary equivalence) from G. Intoccia, U. Chirico, G. Pepe, and
S. Cuomo, *"Quantum-Enhanced Spectral Solution of the Poisson Equation"* (`arXiv:2506.07743v1`),
proved unconditionally under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2506.07743v1`)

- **Section 2.1 & Section 4.1 (`lines 153–178`, `398–405`), explicit $n$-qubit QFT gate circuit**:
  `qft1DGateCount`, `two_mul_qft1DGateCount`, `qft1DGateCount_eq`, `qubitHadamardGate`,
  `qubitControlledPhaseGate`, `bitReverseQubitOp`, `QFTGate`, `evalQFTGate`, `evalQFTCircuit`,
  `embedGateLower`, `qftTopPhaseGates`, `qftCircuitGates`, `qftCircuitGates_length`,
  `qftCircuitQubit`, `evalQFTCircuit_qftCircuitGates`, `qftCircuitQubit_ket`,
  `evalQFTCircuit_qftCircuitGates_ket`.
-/

public section

namespace Papers.arxiv_2506_07743

open scoped BigOperators

/-! ### Explicit $n$-qubit QFT gate circuit on `QuantumInformation.QubitSpace n` -/

/-- Elementary Hadamard plus controlled-phase gate count $n + \sum_{i=0}^{n-1} i$ of the standard
$n$-qubit 1D Quantum Fourier Transform circuit. -/
def qft1DGateCount (n : ℕ) : ℕ := n + ∑ i ∈ Finset.range n, i

/-- Definitional expansion of `qft1DGateCount`. -/
theorem qft1DGateCount_def (n : ℕ) : qft1DGateCount n = n + ∑ i ∈ Finset.range n, i := by rfl

/-- Twice `qft1DGateCount n` equals $n(n + 1)$. -/
theorem two_mul_qft1DGateCount (n : ℕ) : 2 * qft1DGateCount n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [qft1DGateCount_def, Finset.sum_range_succ]
    have hstep : 2 * (k + 1 + (∑ x ∈ Finset.range k, x + k)) =
        2 * qft1DGateCount k + 2 * (k + 1) := by rw [qft1DGateCount_def]; ring
    rw [hstep, ih]; ring

/-- Closed-form formula $n(n + 1) / 2$ for the $n$-qubit 1D QFT elementary gate count. -/
theorem qft1DGateCount_eq (n : ℕ) : qft1DGateCount n = n * (n + 1) / 2 := by
  rw [← two_mul_qft1DGateCount n, Nat.mul_div_right _ (by decide)]

private noncomputable def hadamardRaw {n : ℕ} (j : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    ∑ b : Bool, QuantumInformation.hadamardBool (x j) b * ψ (Function.update x j b)

private lemma hadamardRaw_involutive {n : ℕ} (j : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    hadamardRaw j (hadamardRaw j ψ) = ψ := by
  ext x; simp only [hadamardRaw, Function.update_self, Function.update_idem, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul : ∀ c : Bool,
      ∑ b : Bool, QuantumInformation.hadamardBool (x j) b * QuantumInformation.hadamardBool b c =
        if x j = c then 1 else 0 := fun c ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun QuantumInformation.hadamardBool_mul_self (x j)) c
  have hterm : ∀ c : Bool,
      (∑ b : Bool, QuantumInformation.hadamardBool (x j) b *
        (QuantumInformation.hadamardBool b c * ψ (Function.update x j c))) =
      (if x j = c then 1 else 0) * ψ (Function.update x j c) := fun c ↦ by
    simp_rw [← mul_assoc, ← Finset.sum_mul, hmul]
  simp_rw [hterm]; simp

private lemma hadamardRaw_norm_sq {n : ℕ} (j : Fin n) (ψ : QuantumInformation.QubitSpace n) :
    ∑ x : Fin n → Bool, ‖hadamardRaw j ψ x‖ ^ 2 = ∑ x : Fin n → Bool, ‖ψ x‖ ^ 2 := by
  have hnorm2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hpair : ∀ x : Fin n → Bool,
      ‖hadamardRaw j ψ x‖ ^ 2 + ‖hadamardRaw j ψ (QuantumInformation.bitFlip j x)‖ ^ 2 =
        ‖ψ x‖ ^ 2 + ‖ψ (QuantumInformation.bitFlip j x)‖ ^ 2 := fun x ↦ by
    let u := ψ (Function.update x j false)
    let v := ψ (Function.update x j true)
    have huf : Function.update (QuantumInformation.bitFlip j x) j false =
        Function.update x j false := by
      ext i; by_cases hi : i = j
      · subst hi; simp
      · simp [hi, QuantumInformation.bitFlip_ne]
    have hut : Function.update (QuantumInformation.bitFlip j x) j true =
        Function.update x j true := by
      ext i; by_cases hi : i = j
      · subst hi; simp
      · simp [hi, QuantumInformation.bitFlip_ne]
    have hcombo :
        ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u + v)‖ ^ 2 +
          ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u - v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simp only [norm_mul, mul_pow, hnorm2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
    cases hx : x j
    · have hf : Function.update x j false = x := Function.update_eq_self_iff.mpr hx.symm
      have ht : Function.update x j true = QuantumInformation.bitFlip j x := by
        ext i; by_cases hi : i = j
        · subst hi; simp [QuantumInformation.bitFlip_same, hx]
        · simp [hi, QuantumInformation.bitFlip_ne]
      have h0 : hadamardRaw j ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u + v) := by
        simp only [hadamardRaw, Fintype.sum_bool, hx, QuantumInformation.hadamardBool_apply,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, u, v]; ring
      have h1 : hadamardRaw j ψ (QuantumInformation.bitFlip j x) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u - v) := by
        simp only [hadamardRaw, Fintype.sum_bool, QuantumInformation.bitFlip_same, hx,
          Bool.not_false, QuantumInformation.hadamardBool_apply, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, huf, hut, u, v]; ring
      rw [h0, h1, hcombo]; dsimp only [u, v]; rw [hf, ht]
    · have ht : Function.update x j true = x := Function.update_eq_self_iff.mpr hx.symm
      have hf : Function.update x j false = QuantumInformation.bitFlip j x := by
        ext i; by_cases hi : i = j
        · subst hi; simp [QuantumInformation.bitFlip_same, hx]
        · simp [hi, QuantumInformation.bitFlip_ne]
      have h0 : hadamardRaw j ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u - v) := by
        simp only [hadamardRaw, Fintype.sum_bool, hx, QuantumInformation.hadamardBool_apply,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, u, v]; ring
      have h1 : hadamardRaw j ψ (QuantumInformation.bitFlip j x) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u + v) := by
        simp only [hadamardRaw, Fintype.sum_bool, QuantumInformation.bitFlip_same, hx,
          Bool.not_true, QuantumInformation.hadamardBool_apply, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, huf, hut, u, v]; ring
      rw [h0, h1, add_comm, hcombo]; dsimp only [u, v]; rw [hf, ht, add_comm]
  have hflip1 : (∑ x : Fin n → Bool, ‖hadamardRaw j ψ (QuantumInformation.bitFlip j x)‖ ^ 2) =
      ∑ x : Fin n → Bool, ‖hadamardRaw j ψ x‖ ^ 2 :=
    Equiv.sum_comp (QuantumInformation.bitFlipEquiv j) (fun x ↦ ‖hadamardRaw j ψ x‖ ^ 2)
  have hflip2 : (∑ x : Fin n → Bool, ‖ψ (QuantumInformation.bitFlip j x)‖ ^ 2) =
      ∑ x : Fin n → Bool, ‖ψ x‖ ^ 2 :=
    Equiv.sum_comp (QuantumInformation.bitFlipEquiv j) (fun x ↦ ‖ψ x‖ ^ 2)
  have hsum : ∑ x : Fin n → Bool,
      (‖hadamardRaw j ψ x‖ ^ 2 + ‖hadamardRaw j ψ (QuantumInformation.bitFlip j x)‖ ^ 2) =
      ∑ x : Fin n → Bool, (‖ψ x‖ ^ 2 + ‖ψ (QuantumInformation.bitFlip j x)‖ ^ 2) :=
    Finset.sum_congr rfl fun x _ ↦ hpair x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hflip1, hflip2] at hsum; linarith

/-- Single-qubit Hadamard gate $H_j$ acting on qubit $j$ of `QuantumInformation.QubitSpace n`. -/
noncomputable def qubitHadamardGate (n : ℕ) (j : Fin n) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toFun := hadamardRaw j
  invFun := hadamardRaw j
  left_inv := hadamardRaw_involutive j
  right_inv := hadamardRaw_involutive j
  map_add' ψ φ := by ext x; simp [hadamardRaw, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x; simp only [hadamardRaw, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hadamardRaw_norm_sq j ψ

/-- Coordinate evaluation of `qubitHadamardGate` at bitstring `x`. -/
theorem qubitHadamardGate_apply (n : ℕ) (j : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    qubitHadamardGate n j ψ x =
      ∑ b : Bool, QuantumInformation.hadamardBool (x j) b * ψ (Function.update x j b) := by rfl

/-- Action of `qubitHadamardGate n j` on a computational basis ket `QuantumInformation.ket x`. -/
theorem qubitHadamardGate_ket (n : ℕ) (j : Fin n) (x : Fin n → Bool) :
    qubitHadamardGate n j (QuantumInformation.ket x) =
      ∑ b : Bool,
        QuantumInformation.hadamardBool b (x j) •
          QuantumInformation.ket (Function.update x j b) := by
  ext y; rw [qubitHadamardGate_apply, Fintype.sum_bool, Fintype.sum_bool]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
  by_cases hy : y = Function.update x j (y j)
  · have h1 : Function.update y j false = x ↔ x j = false := by
      rw [hy, Function.update_idem]
      exact ⟨fun h ↦ by simpa using (congrFun h j).symm, fun h ↦ h ▸ Function.update_eq_self j x⟩
    have h2 : Function.update y j true = x ↔ x j = true := by
      rw [hy, Function.update_idem]
      exact ⟨fun h ↦ by simpa using (congrFun h j).symm, fun h ↦ h ▸ Function.update_eq_self j x⟩
    have h3 : y = Function.update x j false ↔ y j = false :=
      ⟨fun h ↦ by simpa using congrFun h j, fun h ↦ h ▸ hy⟩
    have h4 : y = Function.update x j true ↔ y j = true :=
      ⟨fun h ↦ by simpa using congrFun h j, fun h ↦ h ▸ hy⟩
    simp only [h1, h2, h3, h4]
    cases hyj : y j <;> cases hxj : x j <;> simp [QuantumInformation.hadamardBool_apply]
  · have h1 : Function.update y j false ≠ x := fun h ↦ hy (by
      have := congrArg (fun f ↦ Function.update f j (y j)) h
      simpa [Function.update_idem, Function.update_eq_self] using this)
    have h2 : Function.update y j true ≠ x := fun h ↦ hy (by
      have := congrArg (fun f ↦ Function.update f j (y j)) h
      simpa [Function.update_idem, Function.update_eq_self] using this)
    have h3 : y ≠ Function.update x j false := fun h ↦ by
      have hc : y j = false := by simpa using congrFun h j
      exact hy (by rw [hc]; exact h)
    have h4 : y ≠ Function.update x j true := fun h ↦ by
      have hc : y j = true := by simpa using congrFun h j
      exact hy (by rw [hc]; exact h)
    simp [h1, h2, h3, h4]

private noncomputable def ctrlPhaseFactor {n : ℕ} (ctrl tgt : Fin n) (φ : ℝ)
    (x : Fin n → Bool) : ℂ :=
  if x ctrl && x tgt then Complex.exp (Complex.I * (φ : ℂ)) else 1

private lemma norm_ctrlPhaseFactor {n : ℕ} (ctrl tgt : Fin n) (φ : ℝ) (x : Fin n → Bool) :
    ‖ctrlPhaseFactor ctrl tgt φ x‖ = 1 := by
  unfold ctrlPhaseFactor; split_ifs
  · exact Complex.norm_exp_I_mul_ofReal φ
  · exact norm_one

/-- Controlled-$R(\varphi)$ phase gate on `QuantumInformation.QubitSpace n` applying phase
$e^{i\varphi}$ when both control qubit `ctrl` and target qubit `tgt` are `true`. -/
noncomputable def qubitControlledPhaseGate (n : ℕ) (ctrl tgt : Fin n) (φ : ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦ ctrlPhaseFactor ctrl tgt φ x * ψ x
  invFun ψ := WithLp.toLp 2 fun x ↦ ctrlPhaseFactor ctrl tgt (-φ) x * ψ x
  left_inv ψ := by
    ext x; simp only [ctrlPhaseFactor, Complex.ofReal_neg]; split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]
      have hz : Complex.I * -(φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, one_mul]
    · simp
  right_inv ψ := by
    ext x; simp only [ctrlPhaseFactor, Complex.ofReal_neg]; split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]
      have hz : Complex.I * (φ : ℂ) + Complex.I * -(φ : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero, one_mul]
    · simp
  map_add' ψ₁ ψ₂ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; simp [norm_ctrlPhaseFactor]

/-- Coordinate evaluation of `qubitControlledPhaseGate` at bitstring `x`. -/
theorem qubitControlledPhaseGate_apply (n : ℕ) (ctrl tgt : Fin n) (φ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    qubitControlledPhaseGate n ctrl tgt φ ψ x =
      (if x ctrl && x tgt then Complex.exp (Complex.I * (φ : ℂ)) else 1) * ψ x := by rfl

/-- Action of `qubitControlledPhaseGate` on a computational basis ket `QuantumInformation.ket x`. -/
theorem qubitControlledPhaseGate_ket (n : ℕ) (ctrl tgt : Fin n) (φ : ℝ) (x : Fin n → Bool) :
    qubitControlledPhaseGate n ctrl tgt φ (QuantumInformation.ket x) =
      (if x ctrl && x tgt then Complex.exp (Complex.I * (φ : ℂ)) else 1) •
        QuantumInformation.ket x := by
  ext y; rw [qubitControlledPhaseGate_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

private def bitRevEquiv (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- Bit-reversal unitary permutation on `QuantumInformation.QubitSpace n` reversing the qubit
ordering $x_0, \dots, x_{n-1} \mapsto x_{n-1}, \dots, x_0$. -/
noncomputable def bitReverseQubitOp (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitRevEquiv n)

/-- Coordinate evaluation of `bitReverseQubitOp` at bitstring `x`. -/
theorem bitReverseQubitOp_apply (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    bitReverseQubitOp n ψ x = ψ (fun i ↦ x i.rev) := by rfl

/-- Action of `bitReverseQubitOp` on a computational basis ket `QuantumInformation.ket x`. -/
theorem bitReverseQubitOp_ket (n : ℕ) (x : Fin n → Bool) :
    bitReverseQubitOp n (QuantumInformation.ket x) =
      QuantumInformation.ket (fun i ↦ x i.rev) := by
  ext y; rw [bitReverseQubitOp_apply]; simp only [QuantumInformation.ket_apply]
  have hiff : ((fun i : Fin n ↦ y i.rev) = x) ↔ (y = fun i : Fin n ↦ x i.rev) :=
    ⟨fun h ↦ by ext i; simpa using congrFun h i.rev, fun h ↦ by ext i; simp [h]⟩
  simp [hiff]

private lemma snoc_eq_snoc_iff {n : ℕ} (y₀ x₀ : Fin n → Bool) (c b : Bool) :
    Fin.snoc (α := fun _ ↦ Bool) y₀ c = Fin.snoc (α := fun _ ↦ Bool) x₀ b ↔ y₀ = x₀ ∧ c = b := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
  · ext i; simpa using congrFun h i.castSucc
  · simpa using congrFun h (Fin.last n)

private noncomputable def liftLowerLinear {n : ℕ}
    (T : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace (n + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (n + 1) where
  toFun ψ := WithLp.toLp 2 fun x : Fin (n + 1) → Bool ↦
    T (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
      ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) (Fin.init x)
  map_add' ψ₁ ψ₂ := by
    ext x
    have hs : (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
        (ψ₁ + ψ₂) (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) =
        (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
          ψ₁ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) +
        (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
          ψ₂ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) := by ext x₀; rfl
    change T (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
        (ψ₁ + ψ₂) (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) (Fin.init x) = _
    rw [hs, map_add]; rfl
  map_smul' c ψ := by
    ext x
    have hs : (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
        (c • ψ) (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) =
        c • (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
          ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) := by ext x₀; rfl
    change T (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
        (c • ψ) (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) (Fin.init x) = _
    rw [hs, map_smul]; rfl

private noncomputable def liftLowerQubitOp {n : ℕ}
    (U : QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1) where
  toLinearEquiv :=
    LinearEquiv.mk (liftLowerLinear U.toLinearMap) (liftLowerLinear U.symm.toLinearMap)
    (fun ψ ↦ by
      ext x
      have hslice : WithLp.toLp 2 (fun x₀ : Fin n → Bool ↦
          liftLowerLinear U.toLinearMap ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) =
          U (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
            ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) := by
              ext x₀; simp [liftLowerLinear]
      change U.symm (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
          liftLowerLinear U.toLinearMap ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n))))
        (Fin.init x) = ψ x
      rw [hslice, LinearIsometryEquiv.symm_apply_apply]; exact congrArg ψ (Fin.snoc_init_self x))
    (fun ψ ↦ by
      ext x
      have hslice : WithLp.toLp 2 (fun x₀ : Fin n → Bool ↦
          liftLowerLinear U.symm.toLinearMap ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) =
          U.symm (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
            ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) := by
              ext x₀; simp [liftLowerLinear]
      change U (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
          liftLowerLinear U.symm.toLinearMap ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n))))
        (Fin.init x) = ψ x
      rw [hslice, LinearIsometryEquiv.apply_symm_apply]; exact congrArg ψ (Fin.snoc_init_self x))
  norm_map' ψ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
        invFun := fun x ↦ (Fin.init x, x (Fin.last n))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun x ↦ Fin.snoc_init_self x }
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : ∑ x₀ : Fin n → Bool, ‖liftLowerLinear U.toLinearMap ψ (e (x₀, b))‖ ^ 2 =
        ‖U (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦ ψ (e (x₀, b)))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      simp [liftLowerLinear, e]
    have h2 : ∑ x₀ : Fin n → Bool, ‖ψ (e (x₀, b))‖ ^ 2 =
        ‖(WithLp.toLp 2 fun x₀ : Fin n → Bool ↦ ψ (e (x₀, b)) :
          QuantumInformation.QubitSpace n)‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    exact h1.trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (U.norm_map _) |>.trans h2.symm)

private lemma liftLowerQubitOp_refl (n : ℕ) :
    liftLowerQubitOp (LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n)) =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (n + 1)) := by
  ext ψ x
  change ψ (Fin.snoc (α := fun _ ↦ Bool) (Fin.init x) (x (Fin.last n))) = ψ x
  exact congrArg ψ (Fin.snoc_init_self x)

private lemma liftLowerQubitOp_trans {n : ℕ}
    (U V : QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :
    liftLowerQubitOp (U.trans V) = (liftLowerQubitOp U).trans (liftLowerQubitOp V) := by
  ext ψ x
  have hslice : WithLp.toLp 2 (fun x₀ : Fin n → Bool ↦
      liftLowerQubitOp U ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) =
      U (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
        ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) := by
    ext x₀; simp [liftLowerQubitOp, liftLowerLinear]
  change V (U (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
      ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n))))) (Fin.init x) =
    V (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
      liftLowerQubitOp U ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) (Fin.init x)
  rw [hslice]

private lemma liftLowerQubitOp_ket_snoc {n : ℕ}
    (U : QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n)
    (x₀ : Fin n → Bool) (b : Bool) :
    liftLowerQubitOp U (QuantumInformation.ket (Fin.snoc (α := fun _ ↦ Bool) x₀ b)) =
      ∑ z₀ : Fin n → Bool,
        (U (QuantumInformation.ket x₀)) z₀ •
          QuantumInformation.ket (Fin.snoc (α := fun _ ↦ Bool) z₀ b) := by
  ext x
  have hslice : WithLp.toLp 2 (fun y₀ : Fin n → Bool ↦
      (QuantumInformation.ket (Fin.snoc (α := fun _ ↦ Bool) x₀ b))
        (Fin.snoc (α := fun _ ↦ Bool) y₀ (x (Fin.last n)))) =
      if x (Fin.last n) = b then QuantumInformation.ket x₀ else 0 := by
    ext y₀; split_ifs with hb
    · simp only [QuantumInformation.ket_apply, snoc_eq_snoc_iff, hb, and_true]
    · simp only [QuantumInformation.ket_apply, snoc_eq_snoc_iff, hb, and_false, ↓reduceIte,
        PiLp.zero_apply]
  change U (WithLp.toLp 2 fun y₀ : Fin n → Bool ↦
      (QuantumInformation.ket (Fin.snoc (α := fun _ ↦ Bool) x₀ b))
        (Fin.snoc (α := fun _ ↦ Bool) y₀ (x (Fin.last n)))) (Fin.init x) = _
  rw [hslice]; split_ifs with hb
  · have hx_snoc : x = Fin.snoc (α := fun _ ↦ Bool) (Fin.init x) b :=
      hb ▸ (Fin.snoc_init_self x).symm
    conv_rhs => rw [hx_snoc]
    simp [Finset.sum_apply, QuantumInformation.ket_apply]
  · simp only [map_zero, PiLp.zero_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply]; symm; refine Finset.sum_eq_zero fun z₀ _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, QuantumInformation.ket_apply]
    have hne : x ≠ Fin.snoc (α := fun _ ↦ Bool) z₀ b :=
      fun h ↦ hb (by simpa using congrFun h (Fin.last n))
    rw [ite_eq_right hne, mul_zero]

private noncomputable def qftTopPhaseChain (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1)
  | 0, _ => LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace (n + 1))
  | m + 1, hm =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      (qftTopPhaseChain n m (Nat.le_of_succ_le hm)).trans
        (qubitControlledPhaseGate (n + 1) ⟨m, Nat.lt_succ_of_lt hmn⟩ (Fin.last n)
          (2 * Real.pi / (2 : ℝ) ^ (n - m + 1)))

private lemma qftTopPhaseChain_ket (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n) (x : Fin (n + 1) → Bool),
      qftTopPhaseChain n m hm (QuantumInformation.ket x) =
        (∏ k ∈ Finset.range m,
          if hkn : k < n then
            if x ⟨k, Nat.lt_succ_of_lt hkn⟩ && x (Fin.last n) then
              Complex.exp (Complex.I * (2 * Real.pi / (2 : ℝ) ^ (n - k + 1)))
            else 1
          else 1) • QuantumInformation.ket x
  | 0, _, x => by simp [qftTopPhaseChain]
  | m + 1, hm, x => by
      have hmn : m < n := Nat.lt_of_succ_le hm
      rw [qftTopPhaseChain, LinearIsometryEquiv.trans_apply,
        qftTopPhaseChain_ket n m (Nat.le_of_succ_le hm) x, map_smul,
        qubitControlledPhaseGate_ket, smul_smul]
      refine congrArg (fun c : ℂ ↦ c • QuantumInformation.ket x) ?_
      simp only [Finset.prod_range_succ, hmn, ↓reduceDIte]
      have hterm :
          (if (x ⟨m, Nat.lt_succ_of_lt hmn⟩ && x (Fin.last n)) = true then
            Complex.exp (Complex.I * ((2 * Real.pi / (2 : ℝ) ^ (n - m + 1) : ℝ) : ℂ)) else 1) =
          if (x ⟨m, Nat.lt_succ_of_lt hmn⟩ && x (Fin.last n)) = true then
            Complex.exp (Complex.I * (2 * Real.pi / (2 : ℝ) ^ (n - m + 1))) else 1 := by
        split_ifs
        · congr 1; push_cast; rfl
        · rfl
      rw [hterm]

private noncomputable def qftStageTop (n : ℕ) :
    QuantumInformation.QubitSpace (n + 1) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace (n + 1) :=
  (qubitHadamardGate (n + 1) (Fin.last n)).trans (qftTopPhaseChain n n (le_refl n))

private lemma qftStageTop_ket (n : ℕ) (x₀ : Fin n → Bool) (b : Bool) :
    qftStageTop n (QuantumInformation.ket (Fin.snoc (α := fun _ ↦ Bool) x₀ b)) =
      ((1 / Real.sqrt 2 : ℂ)) •
        ∑ c : Bool,
          Complex.exp (Complex.I *
            ∑ k : Fin (n + 1),
              if (Fin.snoc (α := fun _ ↦ Bool) x₀ b k) && c then
                2 * Real.pi / (2 : ℝ) ^ (n - k.val + 1)
              else 0) •
            QuantumInformation.ket (Fin.snoc (α := fun _ ↦ Bool) x₀ c) := by
  unfold qftStageTop
  rw [LinearIsometryEquiv.trans_apply, qubitHadamardGate_ket, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hupd : Function.update (Fin.snoc (α := fun _ ↦ Bool) x₀ b) (Fin.last n) c =
      Fin.snoc (α := fun _ ↦ Bool) x₀ c := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have hhad : QuantumInformation.hadamardBool c b =
      ((1 / Real.sqrt 2 : ℂ)) *
        Complex.exp (Complex.I *
          (if (Fin.snoc (α := fun _ ↦ Bool) x₀ b (Fin.last n)) && c then Real.pi else 0)) := by
    rw [QuantumInformation.hadamardBool_apply, Fin.snoc_last, Bool.and_comm c b]
    split_ifs
    · have hexp_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      rw [hexp_pi]; ring
    · rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_div]
  have hprod :
      (∏ k ∈ Finset.range n,
        if hkn : k < n then
          if (Fin.snoc (α := fun _ ↦ Bool) x₀ c ⟨k, Nat.lt_succ_of_lt hkn⟩) &&
              (Fin.snoc (α := fun _ ↦ Bool) x₀ c (Fin.last n)) then
            Complex.exp (Complex.I * (2 * Real.pi / (2 : ℝ) ^ (n - k + 1)))
          else 1
        else 1) =
      Complex.exp (Complex.I *
        ((∑ j : Fin n,
          if (Fin.snoc (α := fun _ ↦ Bool) x₀ b j.castSucc) && c then
            2 * Real.pi / (2 : ℝ) ^ (n - j.castSucc.val + 1)
          else 0) : ℝ)) := by
    rw [← Fin.prod_univ_eq_prod_range]; simp only [Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [j.isLt, ↓reduceDIte, Fin.snoc_last, Fin.val_castSucc]
    have hsnoc_j : Fin.snoc (α := fun _ ↦ Bool) x₀ c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
        Fin.snoc (α := fun _ ↦ Bool) x₀ b j.castSucc := by
      change Fin.snoc (α := fun _ ↦ Bool) x₀ c j.castSucc =
        Fin.snoc (α := fun _ ↦ Bool) x₀ b j.castSucc; simp
    rw [hsnoc_j]; split_ifs <;> simp
  have htop_term :
      (if (Fin.snoc (α := fun _ ↦ Bool) x₀ b (Fin.last n)) && c then
        2 * Real.pi / (2 : ℝ) ^ (n - (Fin.last n).val + 1)
      else 0) =
      if (Fin.snoc (α := fun _ ↦ Bool) x₀ b (Fin.last n)) && c then Real.pi else 0 := by
    simp only [Fin.val_last, Nat.sub_self, zero_add, pow_one]; split_ifs <;> [ring; rfl]
  have hsum_split :
      (∑ k : Fin (n + 1),
        if (Fin.snoc (α := fun _ ↦ Bool) x₀ b k) && c then
          2 * Real.pi / (2 : ℝ) ^ (n - k.val + 1)
        else 0) =
      (if (Fin.snoc (α := fun _ ↦ Bool) x₀ b (Fin.last n)) && c then Real.pi else 0) +
        ∑ j : Fin n,
          if (Fin.snoc (α := fun _ ↦ Bool) x₀ b j.castSucc) && c then
            2 * Real.pi / (2 : ℝ) ^ (n - j.castSucc.val + 1)
          else 0 := by rw [Fin.sum_univ_castSucc, htop_term, add_comm]
  rw [map_smul, hupd, qftTopPhaseChain_ket, smul_smul, Fin.snoc_last, hhad, hprod,
    mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← hsum_split, smul_smul]

/-- Inductive $n$-qubit Quantum Fourier Transform gate circuit on `QuantumInformation.QubitSpace n`
applying $H_j$ and controlled-$R_{j - k + 1}(k, j)$ for $k < j$ across $j = n - 1, \dots, 0$. -/
noncomputable def qftCircuitQubit :
    (n : ℕ) → QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n
  | 0 => LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace 0)
  | n + 1 => (qftStageTop n).trans (liftLowerQubitOp (qftCircuitQubit n))

/-! ### Concrete gate-list representation and exact elementary gate count -/

/-- Elementary gate in an $n$-qubit Quantum Fourier Transform circuit: either a single-qubit
Hadamard gate $H_j$ or a two-qubit controlled-phase gate $CR(\varphi)$ with control `ctrl` and
target `tgt`. -/
inductive QFTGate (n : ℕ) where
  /-- Single-qubit Hadamard gate acting on qubit `j`. -/
  | hadamard (j : Fin n)
  /-- Controlled-phase gate applying $e^{i\varphi}$ when `ctrl` and `tgt` are both `true`. -/
  | controlledPhase (ctrl tgt : Fin n) (φ : ℝ)

/-- Unitary semantics of an elementary `QFTGate` on `QuantumInformation.QubitSpace n`. -/
noncomputable def evalQFTGate {n : ℕ} :
    QFTGate n → (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n)
  | .hadamard j => qubitHadamardGate n j
  | .controlledPhase ctrl tgt φ => qubitControlledPhaseGate n ctrl tgt φ

/-- Evaluating a Hadamard gate returns `qubitHadamardGate`. -/
@[simp]
theorem evalQFTGate_hadamard {n : ℕ} (j : Fin n) :
    evalQFTGate (QFTGate.hadamard j) = qubitHadamardGate n j := by rfl

/-- Evaluating a controlled-phase gate returns `qubitControlledPhaseGate`. -/
@[simp]
theorem evalQFTGate_controlledPhase {n : ℕ} (ctrl tgt : Fin n) (φ : ℝ) :
    evalQFTGate (QFTGate.controlledPhase ctrl tgt φ) =
      qubitControlledPhaseGate n ctrl tgt φ := by rfl

/-- Unitary semantics of a sequential list of elementary `QFTGate`s on
`QuantumInformation.QubitSpace n`, applied left-to-right. -/
noncomputable def evalQFTCircuit {n : ℕ} :
    List (QFTGate n) → (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n)
  | [] => LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n)
  | g :: gs => (evalQFTGate g).trans (evalQFTCircuit gs)

/-- The empty gate list evaluates to the identity unitary. -/
@[simp]
theorem evalQFTCircuit_nil (n : ℕ) :
    evalQFTCircuit ([] : List (QFTGate n)) =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n) := by rfl

/-- Evaluating a cons gate list composes the head gate before the tail circuit. -/
@[simp]
theorem evalQFTCircuit_cons {n : ℕ} (g : QFTGate n) (gs : List (QFTGate n)) :
    evalQFTCircuit (g :: gs) = (evalQFTGate g).trans (evalQFTCircuit gs) := by rfl

/-- Evaluating concatenated gate lists composes their unitaries in sequence. -/
@[simp]
theorem evalQFTCircuit_append {n : ℕ} (gs₁ gs₂ : List (QFTGate n)) :
    evalQFTCircuit (gs₁ ++ gs₂) = (evalQFTCircuit gs₁).trans (evalQFTCircuit gs₂) := by
  induction gs₁ with
  | nil => ext ψ; rfl
  | cons g gs ih =>
    simp only [List.cons_append, evalQFTCircuit_cons, ih]
    ext ψ; rfl

/-- Embed an $n$-qubit elementary gate into the lower $n$ qubits of an $(n + 1)$-qubit register
via `Fin.castSucc`. -/
def embedGateLower {n : ℕ} : QFTGate n → QFTGate (n + 1)
  | .hadamard j => .hadamard j.castSucc
  | .controlledPhase ctrl tgt φ => .controlledPhase ctrl.castSucc tgt.castSucc φ

/-- Embedding a Hadamard gate maps qubit `j` to `j.castSucc`. -/
@[simp]
theorem embedGateLower_hadamard {n : ℕ} (j : Fin n) :
    embedGateLower (QFTGate.hadamard j) = QFTGate.hadamard j.castSucc := by rfl

/-- Embedding a controlled-phase gate maps both `ctrl` and `tgt` via `Fin.castSucc`. -/
@[simp]
theorem embedGateLower_controlledPhase {n : ℕ} (ctrl tgt : Fin n) (φ : ℝ) :
    embedGateLower (QFTGate.controlledPhase ctrl tgt φ) =
      QFTGate.controlledPhase ctrl.castSucc tgt.castSucc φ := by rfl

private lemma evalQFTGate_embedGateLower {n : ℕ} (g : QFTGate n) :
    evalQFTGate (embedGateLower g) = liftLowerQubitOp (evalQFTGate g) := by
  cases g with
  | hadamard j =>
    ext ψ x
    rw [embedGateLower_hadamard, evalQFTGate_hadamard, evalQFTGate_hadamard,
      qubitHadamardGate_apply]
    change _ = hadamardRaw j (WithLp.toLp 2 fun x₀ : Fin n → Bool ↦
      ψ (Fin.snoc (α := fun _ ↦ Bool) x₀ (x (Fin.last n)))) (Fin.init x)
    simp only [hadamardRaw, Fin.init_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine congrArg (fun f ↦ QuantumInformation.hadamardBool (x j.castSucc) b * ψ f) ?_
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Function.update_of_ne (Fin.castSucc_ne_last j).symm]
    · by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.castSucc ≠ j.castSucc := fun h ↦ hkj (Fin.castSucc_injective n h)
        simp [hkj, hne]
  | controlledPhase ctrl tgt φ =>
    ext ψ x
    rw [embedGateLower_controlledPhase, evalQFTGate_controlledPhase, evalQFTGate_controlledPhase,
      qubitControlledPhaseGate_apply]
    change _ =
      (if Fin.init x ctrl && Fin.init x tgt then Complex.exp (Complex.I * (φ : ℂ)) else 1) *
        ψ (Fin.snoc (α := fun _ ↦ Bool) (Fin.init x) (x (Fin.last n)))
    rw [Fin.snoc_init_self]
    simp only [Fin.init_def]
    rfl

private lemma evalQFTCircuit_map_embedGateLower {n : ℕ} (gs : List (QFTGate n)) :
    evalQFTCircuit (gs.map embedGateLower) = liftLowerQubitOp (evalQFTCircuit gs) := by
  induction gs with
  | nil => simp [liftLowerQubitOp_refl]
  | cons g gs ih =>
    simp only [List.map_cons, evalQFTCircuit_cons, evalQFTGate_embedGateLower, ih,
      liftLowerQubitOp_trans]

/-- Sequence of `m` controlled-phase gates targeting qubit `n` (the most significant qubit) with
control qubits $0, \dots, m - 1$ and angles $2\pi / 2^{n - k + 1}$. -/
noncomputable def qftTopPhaseGates (n : ℕ) : ∀ m : ℕ, m ≤ n → List (QFTGate (n + 1))
  | 0, _ => []
  | m + 1, hm =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      qftTopPhaseGates n m (Nat.le_of_succ_le hm) ++
        [QFTGate.controlledPhase ⟨m, Nat.lt_succ_of_lt hmn⟩ (Fin.last n)
          (2 * Real.pi / (2 : ℝ) ^ (n - m + 1))]

/-- The top-qubit controlled-phase gate list `qftTopPhaseGates n m hm` has length `m`. -/
@[simp]
theorem qftTopPhaseGates_length (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (qftTopPhaseGates n m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
      simp [qftTopPhaseGates, qftTopPhaseGates_length n m (Nat.le_of_succ_le hm)]

private lemma evalQFTCircuit_qftTopPhaseGates (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), evalQFTCircuit (qftTopPhaseGates n m hm) = qftTopPhaseChain n m hm
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [qftTopPhaseGates, qftTopPhaseChain, evalQFTCircuit_append,
        evalQFTCircuit_qftTopPhaseGates n m (Nat.le_of_succ_le hm), evalQFTCircuit_cons,
        evalQFTCircuit_nil, evalQFTGate_controlledPhase]
      ext ψ; rfl

/-- Concrete list of elementary Hadamard and controlled-phase gates implementing the standard
$n$-qubit 1D Quantum Fourier Transform circuit `qftCircuitQubit n`. -/
noncomputable def qftCircuitGates : (n : ℕ) → List (QFTGate n)
  | 0 => []
  | n + 1 =>
      [QFTGate.hadamard (Fin.last n)] ++ qftTopPhaseGates n n (le_refl n) ++
        (qftCircuitGates n).map embedGateLower

/-- The concrete $n$-qubit QFT gate list `qftCircuitGates n` contains exactly
`qft1DGateCount n` elementary Hadamard and controlled-phase gates. -/
theorem qftCircuitGates_length (n : ℕ) : (qftCircuitGates n).length = qft1DGateCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qftCircuitGates, List.length_append, List.length_cons, List.length_nil,
      List.length_map, qftTopPhaseGates_length, ih, qft1DGateCount_def, Finset.sum_range_succ]
    ring

/-- Evaluating the concrete elementary gate list `qftCircuitGates n` yields the inductive
unitary `qftCircuitQubit n`. -/
theorem evalQFTCircuit_qftCircuitGates (n : ℕ) :
    evalQFTCircuit (qftCircuitGates n) = qftCircuitQubit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qftCircuitGates, evalQFTCircuit_append, evalQFTCircuit_cons, evalQFTCircuit_nil,
      evalQFTGate_hadamard, evalQFTCircuit_qftTopPhaseGates, evalQFTCircuit_map_embedGateLower,
      ih, qftCircuitQubit, qftStageTop]
    ext ψ; rfl

/-! ### Circuit-to-unitary equivalence on computational basis states -/

private lemma qftCircuitQubit_ket_phase (n : ℕ) (x : Fin n → Bool) :
    qftCircuitQubit n (QuantumInformation.ket x) =
      ((1 / Real.sqrt (2 ^ n) : ℂ)) •
        ∑ z : Fin n → Bool,
          Complex.exp (Complex.I *
            ∑ j : Fin n, ∑ k : Fin n,
              if k ≤ j ∧ x k && z j then
                2 * Real.pi / (2 : ℝ) ^ (j.val - k.val + 1)
              else 0) •
            QuantumInformation.ket z := by
  induction n with
  | zero =>
      ext z
      have h1 : z = default := Subsingleton.elim z default
      have h2 : x = default := Subsingleton.elim x default
      rw [h1, h2, qftCircuitQubit]
      change (QuantumInformation.ket default).ofLp default = _
      simp only [QuantumInformation.ket_apply, Finset.univ_unique, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.sum_empty, PiLp.smul_apply, smul_eq_mul, pow_zero,
        Real.sqrt_one, Complex.ofReal_one, div_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, ↓reduceIte]
      rw [ite_eq_left (Subsingleton.elim _ _)]
  | succ n ih =>
      let x₀ : Fin n → Bool := Fin.init x
      let b : Bool := x (Fin.last n)
      have hx : Fin.snoc (α := fun _ ↦ Bool) x₀ b = x := Fin.snoc_init_self x
      rw [← hx, qftCircuitQubit, LinearIsometryEquiv.trans_apply, qftStageTop_ket,
        map_smul, map_sum]
      let e : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
          invFun := fun z ↦ (Fin.init z, z (Fin.last n))
          left_inv := fun p ↦ by ext <;> simp
          right_inv := fun z ↦ Fin.snoc_init_self z }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcoeff : ∀ z₀ : Fin n → Bool,
          ((1 / Real.sqrt (2 ^ n) : ℂ) •
            ∑ z : Fin n → Bool,
              Complex.exp (Complex.I *
                ∑ j : Fin n, ∑ k : Fin n,
                  if k ≤ j ∧ x₀ k && z j then
                    2 * Real.pi / (2 : ℝ) ^ (j.val - k.val + 1)
                  else 0) •
                QuantumInformation.ket z) z₀ =
          (1 / Real.sqrt (2 ^ n) : ℂ) *
            Complex.exp (Complex.I *
              ∑ j : Fin n, ∑ k : Fin n,
                if k ≤ j ∧ x₀ k && z₀ j then
                  2 * Real.pi / (2 : ℝ) ^ (j.val - k.val + 1)
                else 0) := fun z₀ ↦ by
        simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
          QuantumInformation.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [map_smul, liftLowerQubitOp_ket_snoc, ih x₀]
      simp_rw [hcoeff]
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
      have he_apply : e (z₀, c) = Fin.snoc (α := fun _ ↦ Bool) z₀ c := rfl
      simp only [he_apply, smul_smul]
      refine congrArg (· • QuantumInformation.ket (Fin.snoc z₀ c)) ?_
      have hnorm :
          (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt (2 ^ n) : ℂ) =
            (1 / Real.sqrt (2 ^ (n + 1)) : ℂ) := by
        have hreal :
            (1 / Real.sqrt 2) * (1 / Real.sqrt ((2 : ℝ) ^ n)) =
              1 / Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
          rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity), pow_succ']
        exact_mod_cast hreal
      have hexp_sum :
          (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
            if k ≤ j ∧ (Fin.snoc (α := fun _ ↦ Bool) x₀ b k) &&
                (Fin.snoc (α := fun _ ↦ Bool) z₀ c j) then
              2 * Real.pi / (2 : ℝ) ^ (j.val - k.val + 1)
            else 0) =
          (∑ k : Fin (n + 1),
            if (Fin.snoc (α := fun _ ↦ Bool) x₀ b k) && c then
              2 * Real.pi / (2 : ℝ) ^ (n - k.val + 1)
            else 0) +
          (∑ j : Fin n, ∑ k : Fin n,
            if k ≤ j ∧ x₀ k && z₀ j then
              2 * Real.pi / (2 : ℝ) ^ (j.val - k.val + 1)
            else 0) := by
        rw [Fin.sum_univ_castSucc, add_comm]; congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hle : k ≤ Fin.last n := Fin.le_last k; simp [hle]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fin.sum_univ_castSucc]
          have hnot_le : ¬ (Fin.last n ≤ j.castSucc) := not_le.mpr (Fin.castSucc_lt_last j)
          simp [hnot_le, x₀]
      rw [hexp_sum, Complex.ofReal_add, mul_add, Complex.exp_add, ← hnorm]
      ring

private lemma exp_qft_phase_eq_bitsToNat (n : ℕ) (x y : Fin n → Bool) :
    Complex.exp (Complex.I *
      ∑ j : Fin n, ∑ k : Fin n,
        if k ≤ j.rev ∧ x k && y j then
          2 * Real.pi / (2 : ℝ) ^ (j.rev.val - k.val + 1)
        else 0) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((QuantumInformation.bitsToNat x : ℂ) * (QuantumInformation.bitsToNat y : ℂ)) /
          (2 ^ n : ℂ)) := by
  have htwo_pow_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hterm_eq : ∀ (j k : Fin n),
      Complex.exp (Complex.I *
        ((if k ≤ j.rev ∧ x k && y j then
          2 * Real.pi / (2 : ℝ) ^ (j.rev.val - k.val + 1)
        else 0) : ℝ)) =
      Complex.exp (Complex.I *
        (((if x k then (2 : ℝ) ^ k.val else 0) * (if y j then (2 : ℝ) ^ j.val else 0) *
          (2 * Real.pi / (2 : ℝ) ^ n)) : ℝ)) := by
    intro j k
    have hrev : j.rev.val + j.val + 1 = n := by have := Fin.val_rev j; omega
    by_cases hxy : x k && y j
    · obtain ⟨hxk, hyj⟩ := Bool.and_eq_true_iff.mp hxy
      by_cases hkj : k ≤ j.rev
      · have hexp_pow : (2 : ℝ) ^ (j.rev.val - k.val + 1) * ((2 : ℝ) ^ k.val * (2 : ℝ) ^ j.val) =
            (2 : ℝ) ^ n := by
          rw [← pow_add, ← pow_add]; congr 1; have : k.val ≤ j.rev.val := hkj; omega
        have hreal_eq : 2 * Real.pi / (2 : ℝ) ^ (j.rev.val - k.val + 1) =
            (2 : ℝ) ^ k.val * (2 : ℝ) ^ j.val * (2 * Real.pi / (2 : ℝ) ^ n) := by
          calc 2 * Real.pi / (2 : ℝ) ^ (j.rev.val - k.val + 1)
              = 2 * Real.pi * ((2 : ℝ) ^ k.val * (2 : ℝ) ^ j.val) /
                  ((2 : ℝ) ^ (j.rev.val - k.val + 1) * ((2 : ℝ) ^ k.val * (2 : ℝ) ^ j.val)) := by
                rw [mul_div_mul_right _ _ (by positivity)]
            _ = (2 : ℝ) ^ k.val * (2 : ℝ) ^ j.val * (2 * Real.pi / (2 : ℝ) ^ n) := by
                rw [hexp_pow]; ring
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hkj, hxy⟩)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxk)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyj))]
        congr 2; exact_mod_cast hreal_eq
      · have hkj_gt : n ≤ k.val + j.val := by have : ¬ (k.val ≤ j.rev.val) := hkj; omega
        let d : ℕ := k.val + j.val - n
        have hd : k.val + j.val = n + d := by omega
        have hnat_eq :
            ((if x k then (2 : ℝ) ^ k.val else 0) * (if y j then (2 : ℝ) ^ j.val else 0) *
              (2 * Real.pi / (2 : ℝ) ^ n)) =
            (2 ^ d : ℕ) * (2 * Real.pi) := by
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxk)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyj)),
            Nat.cast_pow, Nat.cast_ofNat, ← pow_add, hd, pow_add]
          field_simp [htwo_pow_ne]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj h.1)), Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, hnat_eq]
        have hpow_pi : Complex.I * (((2 ^ d : ℕ) * (2 * Real.pi) : ℝ) : ℂ) =
            ((2 ^ d : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [hpow_pi, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    · have hnot : ¬ (x k = true ∧ y j = true) := fun ⟨h1, h2⟩ ↦ by simp [h1, h2] at hxy
      by_cases hxk : x k = true
      · have hyj : y j = false := Bool.eq_false_iff.mpr fun h ↦ hnot ⟨hxk, h⟩; simp [hxk, hyj]
      · have hxk' : x k = false := Bool.eq_false_iff.mpr hxk; simp [hxk']
  have hrhs :
      Complex.exp (2 * Real.pi * Complex.I *
        ((QuantumInformation.bitsToNat x : ℂ) * (QuantumInformation.bitsToNat y : ℂ)) /
          (2 ^ n : ℂ)) =
      ∏ j : Fin n, Complex.exp (∑ k : Fin n, Complex.I *
        (((if x k then (2 : ℝ) ^ k.val else 0) * (if y j then (2 : ℝ) ^ j.val else 0) *
          (2 * Real.pi / (2 : ℝ) ^ n)) : ℝ)) := by
    rw [← Complex.exp_sum]; congr 1
    simp only [QuantumInformation.bitsToNat_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_zero, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    cases x k <;> cases y j <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hrhs]; simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ hterm_eq j k

/-- Circuit-to-unitary equivalence: bit-reversing the output of `qftCircuitQubit n` on any
computational basis ket `QuantumInformation.ket x` reproduces `qft1D n` on `RegisterSpace n`. -/
theorem qftCircuitQubit_ket (n : ℕ) (x : Fin n → Bool) :
    qubitRegisterEquiv n (bitReverseQubitOp n (qftCircuitQubit n (QuantumInformation.ket x))) =
      qft1D n (qubitRegisterEquiv n (QuantumInformation.ket x)) := by
  rw [qftCircuitQubit_ket_phase, map_smul, map_sum, map_smul, map_sum,
    qubitRegisterEquiv_ket, qft1D_basisKet]
  refine congrArg ((1 / Real.sqrt (2 ^ n) : ℂ) • ·) ?_
  rw [← Equiv.sum_comp (bitRevEquiv n), ← Equiv.sum_comp (QuantumInformation.bitsFinEquiv n)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, bitReverseQubitOp_ket, qubitRegisterEquiv_ket]
  have hrev_bits :
      QuantumInformation.bitsFinEquiv n (fun i : Fin n ↦ bitRevEquiv n y i.rev) =
        QuantumInformation.bitsFinEquiv n y := by congr 1; ext i; simp [bitRevEquiv]
  rw [hrev_bits]
  refine congrArg (· • basisKet n (QuantumInformation.bitsFinEquiv n y)) ?_
  have hphase := exp_qft_phase_eq_bitsToNat n x y
  have hsum_rev :
      (∑ j : Fin n, ∑ k : Fin n,
        if k ≤ j ∧ x k && bitRevEquiv n y j then
          2 * Real.pi / (2 : ℝ) ^ (j.val - k.val + 1)
        else 0) =
      ∑ j : Fin n, ∑ k : Fin n,
        if k ≤ j.rev ∧ x k && y j then
          2 * Real.pi / (2 : ℝ) ^ (j.rev.val - k.val + 1)
        else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [bitRevEquiv]
  rw [hsum_rev, hphase]
  simp only [QuantumInformation.bitsFinEquiv_apply]; congr 1; ring

/-- Gate-list-to-unitary equivalence: bit-reversing the output of
`evalQFTCircuit (qftCircuitGates n)` on any computational basis ket `QuantumInformation.ket x`
reproduces `qft1D n` on `RegisterSpace n`. -/
theorem evalQFTCircuit_qftCircuitGates_ket (n : ℕ) (x : Fin n → Bool) :
    qubitRegisterEquiv n
      (bitReverseQubitOp n (evalQFTCircuit (qftCircuitGates n) (QuantumInformation.ket x))) =
      qft1D n (qubitRegisterEquiv n (QuantumInformation.ket x)) := by
  rw [evalQFTCircuit_qftCircuitGates]
  exact qftCircuitQubit_ket n x

end Papers.arxiv_2506_07743
