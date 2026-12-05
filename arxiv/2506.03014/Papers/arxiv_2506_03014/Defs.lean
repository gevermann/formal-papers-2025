module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartung, Karl Jansen, "Convergence
   and efficiency proof of quantum imaginary time evolution for bounded order systems",
   arXiv:2506.03014, https://arxiv.org/abs/2506.03014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import PaperLib.Computability.Quantum.HermitianPauli
public import PaperLib.Computability.Quantum.ImaginaryTimeEvolution

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for `arXiv:2506.03014`

This module defines the paper-facing carriers and canonical recall aliases for *Convergence and
efficiency proof of quantum imaginary time evolution for bounded order systems* by Tobias Hartung
and Karl Jansen (`arXiv:2506.03014`), reusing `Cslib.Quantum` and `PaperLib.Quantum`.

## Main definitions

* `Papers.arxiv_2506_03014.QubitSpace`, `Papers.arxiv_2506_03014.BoundedOrderHamiltonian`,
  `Papers.arxiv_2506_03014.PauliZHamiltonian`: `Q`-qubit Hilbert space, `B`-bounded-order Pauli
  Hamiltonians, and combinatorial-optimisation Pauli-`Z` Hamiltonians.
* `Papers.arxiv_2506_03014.iteUnnorm`, `Papers.arxiv_2506_03014.iteState`,
  `Papers.arxiv_2506_03014.iteCoeff`, `Papers.arxiv_2506_03014.iteEnergy`,
  `Papers.arxiv_2506_03014.iteFidelity`, `Papers.arxiv_2506_03014.sphereTangentProj`:
  canonical recalls of the ITE objects from `PaperLib.Quantum`.
* `Papers.arxiv_2506_03014.uniformSuperposition`,
  `Papers.arxiv_2506_03014.multiShotSuccessProb`: the `Q`-qubit equal superposition `|+⟩^{⊗ Q}`
  and `S`-shot success probability `1 - (1 - n / S)^S`.
* `Papers.arxiv_2506_03014.twoQubitBell`, `Papers.arxiv_2506_03014.hamiltonianZ0Z1`,
  `Papers.arxiv_2506_03014.hamiltonianThreeQubit`, `Papers.arxiv_2506_03014.omegaFunctional`:
  explicit bounded-order Hamiltonians, Bell state, and the compilation overlap functional `Ω(δ, U)`
  used in the convergence and local-circuit obstruction theorems.
-/

public section

namespace Papers.arxiv_2506_03014

open PaperLib Matrix Finset
open scoped InnerProductSpace

/-! ### Canonical recalls from `Cslib.Quantum` and `PaperLib` -/

/-- The `Q`-qubit Hilbert space `ℂ^{{0,1}^Q}`. -/
abbrev QubitSpace (Q : ℕ) := Cslib.Quantum.Qubits Q

/-- A `B`-bounded-order Hermitian Pauli Hamiltonian on `Q` qubits. -/
abbrev BoundedOrderHamiltonian (Q B : ℕ) :=
  PaperLib.Quantum.BoundedOrderHamiltonian Q B

/-- A combinatorial-optimisation (Pauli-`Z`) Hamiltonian on `Q` qubits of order at most `B`. -/
abbrev PauliZHamiltonian (Q B : ℕ) :=
  PaperLib.Quantum.PauliZHamiltonian Q B

/-- Sorted eigenvalues `λ₀ ≤ λ₁ ≤ ... ≤ λ_{2^Q - 1}` of a Hermitian `Q`-qubit Hamiltonian. -/
noncomputable abbrev sortedEigenvalues {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) :=
  PaperLib.Quantum.sortedEigenvalues hH

/-- Orthonormal eigenbasis of a Hermitian `Q`-qubit Hamiltonian ordered by increasing energy. -/
noncomputable abbrev sortedEigenbasis {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) :=
  PaperLib.Quantum.sortedEigenbasis hH

/-- Ground-state energy `λ₀` of a Hermitian `Q`-qubit Hamiltonian. -/
noncomputable abbrev groundEnergy {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) : ℝ :=
  PaperLib.Quantum.groundEnergy hH

/-- Ground-state multiplicity `μ` of a Hermitian `Q`-qubit Hamiltonian. -/
noncomputable abbrev groundMultiplicity {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) : ℕ :=
  PaperLib.Quantum.groundMultiplicity hH

/-- Spectral (energy) gap `Δ = λ_μ - λ₀` of a Hermitian `Q`-qubit Hamiltonian. -/
noncomputable abbrev spectralGap {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) : ℝ :=
  PaperLib.Quantum.spectralGap hH

/-- Orthogonal projection `P₀` onto the ground eigenspace of a Hermitian `Q`-qubit Hamiltonian. -/
noncomputable abbrev groundProjection {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) :=
  PaperLib.Quantum.groundProjection hH

/-- Unnormalized imaginary time evolution `exp (-t H) ψ₀`. -/
noncomputable abbrev iteUnnorm {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    (ψ₀ : QubitSpace Q) : QubitSpace Q :=
  PaperLib.Quantum.iteUnnorm H t ψ₀

/-- Normalized imaginary time evolution `‖exp (-t H) ψ₀‖⁻¹ exp (-t H) ψ₀`. -/
noncomputable abbrev iteState {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    (ψ₀ : QubitSpace Q) : QubitSpace Q :=
  PaperLib.Quantum.iteState H t ψ₀

/-- Eigenbasis amplitude `α_j(t) = ⟨ψ_j, ψ(t)⟩` along imaginary time evolution. -/
noncomputable abbrev iteCoeff {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) (ψ₀ : QubitSpace Q) :=
  PaperLib.Quantum.iteCoeff hH t ψ₀

/-- Expectation energy `E(t) = Re ⟨ψ(t), H ψ(t)⟩` along imaginary time evolution. -/
noncomputable abbrev iteEnergy {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    (ψ₀ : QubitSpace Q) : ℝ :=
  PaperLib.Quantum.iteEnergy H t ψ₀

/-- Ground-state fidelity `f(t) = ∑_{j < μ} |α_j(t)|²` along imaginary time evolution. -/
noncomputable abbrev iteFidelity {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) (ψ₀ : QubitSpace Q) : ℝ :=
  PaperLib.Quantum.iteFidelity hH t ψ₀

/-- Orthogonal projection onto the tangent space of the unit sphere at `ψ`. -/
noncomputable abbrev sphereTangentProj {Q : ℕ} (ψ w : QubitSpace Q) : QubitSpace Q :=
  PaperLib.Quantum.sphereTangentProj ψ w

/-! ### Canonical API recalls from `PaperLib.Quantum` -/

/-- Sorted eigenvalues are monotonically increasing. -/
theorem sortedEigenvalues_monotone {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) : Monotone (sortedEigenvalues hH) :=
  PaperLib.Quantum.sortedEigenvalues_monotone hH

/-- Every sorted eigenvalue is at least the ground energy. -/
theorem groundEnergy_le {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (j : Fin (Fintype.card (Fin Q → Bool))) :
    groundEnergy hH ≤ sortedEigenvalues hH j :=
  PaperLib.Quantum.groundEnergy_le hH j

/-- Ground-state multiplicity is strictly positive. -/
theorem groundMultiplicity_pos {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) : 0 < groundMultiplicity hH :=
  PaperLib.Quantum.groundMultiplicity_pos hH

/-- Ground-state multiplicity is at most the Hilbert-space dimension. -/
theorem groundMultiplicity_le_card {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) : groundMultiplicity hH ≤ Fintype.card (Fin Q → Bool) :=
  PaperLib.Quantum.groundMultiplicity_le_card hH

/-- Characterization of ground-eigenspace indices: `λ_j = λ₀` iff `j.val < μ`. -/
theorem sortedEigenvalues_eq_groundEnergy_iff {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (j : Fin (Fintype.card (Fin Q → Bool))) :
    sortedEigenvalues hH j = groundEnergy hH ↔ j.val < groundMultiplicity hH :=
  PaperLib.Quantum.sortedEigenvalues_eq_groundEnergy_iff hH j

/-- Explicit formula `Δ = λ_μ - λ₀` when `μ < 2^Q`. -/
theorem spectralGap_eq_sub {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (hμ : groundMultiplicity hH < Fintype.card (Fin Q → Bool)) :
    spectralGap hH = sortedEigenvalues hH ⟨groundMultiplicity hH, hμ⟩ - groundEnergy hH :=
  PaperLib.Quantum.spectralGap_eq_sub hH hμ

/-- `groundProjection` is additive. -/
theorem groundProjection_add {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (x y : QubitSpace Q) :
    groundProjection hH (x + y) = groundProjection hH x + groundProjection hH y :=
  PaperLib.Quantum.groundProjection_add hH x y

/-- `groundProjection` commutes with complex scalar multiplication. -/
theorem groundProjection_smul {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (c : ℂ) (x : QubitSpace Q) :
    groundProjection hH (c • x) = c • groundProjection hH x :=
  PaperLib.Quantum.groundProjection_smul hH c x

/-- Eigenbasis coordinates of `groundProjection hH ψ`. -/
theorem inner_sortedEigenbasis_groundProjection {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian) (ψ : QubitSpace Q)
    (j : Fin (Fintype.card (Fin Q → Bool))) :
    @inner ℂ _ _ (sortedEigenbasis hH j) (groundProjection hH ψ) =
      if j.val < groundMultiplicity hH then @inner ℂ _ _ (sortedEigenbasis hH j) ψ else 0 :=
  PaperLib.Quantum.inner_sortedEigenbasis_groundProjection hH ψ j

/-- Componentwise evaluation of unnormalized ITE. -/
theorem iteUnnorm_apply {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    (ψ₀ : QubitSpace Q) (x : Fin Q → Bool) :
    (iteUnnorm H t ψ₀).ofLp x = (NormedSpace.exp ((-(t : ℂ)) • H) *ᵥ ψ₀.ofLp) x :=
  PaperLib.Quantum.iteUnnorm_apply H t ψ₀ x

/-- Normalized ITE always has unit `ℓ²`-norm when `ψ₀ ≠ 0`. -/
theorem norm_iteState {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    ‖iteState H t ψ₀‖ = 1 :=
  PaperLib.Quantum.norm_iteState H t hψ₀

/-- At `t = 0`, normalized ITE of a unit state `ψ₀` equals `ψ₀`. -/
theorem iteState_zero {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1) :
    iteState H 0 ψ₀ = ψ₀ :=
  PaperLib.Quantum.iteState_zero H hψ₀

/-- Componentwise evaluation of normalized ITE. -/
theorem iteState_apply {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    (ψ₀ : QubitSpace Q) (x : Fin Q → Bool) :
    (iteState H t ψ₀).ofLp x = (‖iteUnnorm H t ψ₀‖⁻¹ : ℂ) * (iteUnnorm H t ψ₀).ofLp x :=
  PaperLib.Quantum.iteState_apply H t ψ₀ x

/-- Composing normalized ITE drops the intermediate normalization factor. -/
theorem iteState_iteState {Q : ℕ} (H₁ H₂ : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t₁ t₂ : ℝ)
    {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    iteState H₂ t₂ (iteState H₁ t₁ ψ₀) = iteState H₂ t₂ (iteUnnorm H₁ t₁ ψ₀) :=
  PaperLib.Quantum.iteState_iteState H₁ H₂ t₁ t₂ hψ₀

/-- Initial eigenbasis amplitude `α_j(0) = ⟨ψ_j, ψ₀⟩` for a unit vector `ψ₀`. -/
theorem iteCoeff_zero {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1) (j : Fin (Fintype.card (Fin Q → Bool))) :
    iteCoeff hH 0 ψ₀ j = @inner ℂ _ _ (sortedEigenbasis hH j) ψ₀ :=
  PaperLib.Quantum.iteCoeff_zero hH hψ₀ j

/-- Parseval identity for eigenbasis amplitudes: `∑_k |α_k(t)|² = 1` whenever `ψ₀ ≠ 0`. -/
theorem sum_norm_sq_iteCoeff {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    ∑ k : Fin (Fintype.card (Fin Q → Bool)), ‖iteCoeff hH t ψ₀ k‖ ^ 2 = 1 :=
  PaperLib.Quantum.sum_norm_sq_iteCoeff hH t hψ₀

/-- Expectation energy at `t = 0` for a unit initial state. -/
theorem iteEnergy_zero {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1) :
    iteEnergy H 0 ψ₀ = RCLike.re (@inner ℂ _ _ ψ₀ (WithLp.toLp 2 (H *ᵥ ψ₀.ofLp))) :=
  PaperLib.Quantum.iteEnergy_zero H hψ₀

/-- Spectral expansion of expectation energy: `E(t) = ∑_k λ_k |α_k(t)|²`. -/
theorem iteEnergy_eq_sum_eigenvalues {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) (ψ₀ : QubitSpace Q) :
    iteEnergy H t ψ₀ =
      ∑ k : Fin (Fintype.card (Fin Q → Bool)),
        sortedEigenvalues hH k * ‖iteCoeff hH t ψ₀ k‖ ^ 2 :=
  PaperLib.Quantum.iteEnergy_eq_sum_eigenvalues hH t ψ₀

/-- Ground-state fidelity at `t = 0` for a unit initial state. -/
theorem iteFidelity_zero {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1) :
    iteFidelity hH 0 ψ₀ = ‖groundProjection hH ψ₀‖ ^ 2 :=
  PaperLib.Quantum.iteFidelity_zero hH hψ₀

/-! ### Explicit summation helpers on 1- and 2-qubit bitstrings -/

/-- Expand a finite sum over `Fin 1 → Bool` into its two basis strings. -/
theorem sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Expand a finite sum over `Fin 2 → Bool` into its four basis strings. -/
theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ x : Fin 2 → Bool, f x =
      f (fun _ ↦ false) + f (fun i ↦ i == 1) + f (fun i ↦ i == 0) + f (fun _ ↦ true) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {fun _ ↦ false, fun i ↦ i == 1, fun i ↦ i == 0, fun _ ↦ true} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  abel

/-! ### States, multi-shot probability, and explicit bounded-order Hamiltonians -/

/-- The `Q`-qubit uniform superposition `|+⟩^{⊗ Q} = 2^{-Q/2} ∑_x |x⟩`. -/
@[expose] noncomputable def uniformSuperposition (Q : ℕ) : QubitSpace Q :=
  WithLp.toLp 2 (fun _ : Fin Q → Bool ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q)

/-- Componentwise amplitude of `uniformSuperposition Q`. -/
theorem uniformSuperposition_apply (Q : ℕ) (x : Fin Q → Bool) :
    (uniformSuperposition Q).ofLp x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q :=
  rfl

/-- Expansion of `uniformSuperposition Q` in the computational basis. -/
theorem uniformSuperposition_eq_sum (Q : ℕ) :
    uniformSuperposition Q =
      ∑ z : Fin Q → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q • Cslib.Quantum.ket z := by
  ext y
  simp [uniformSuperposition, Cslib.Quantum.ket_apply]

/-- Each computational-basis amplitude of `uniformSuperposition Q` has squared norm `2^{-Q}`. -/
theorem norm_sq_uniformSuperposition_apply (Q : ℕ) (x : Fin Q → Bool) :
    ‖(uniformSuperposition Q).ofLp x‖ ^ 2 = ((2 : ℝ) ^ Q)⁻¹ := by
  simp only [uniformSuperposition, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  rw [← pow_mul, mul_comm Q 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

/-- The `Q`-qubit uniform superposition has unit `ℓ²`-norm. -/
theorem norm_uniformSuperposition (Q : ℕ) : ‖uniformSuperposition Q‖ = 1 := by
  have hsq : ‖uniformSuperposition Q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [norm_sq_uniformSuperposition_apply Q]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero Q (by norm_num : (2 : ℝ) ≠ 0))
  nlinarith [norm_nonneg (uniformSuperposition Q)]

/-- Multi-shot measurement success probability `1 - (1 - n / S)^S` with `S` shots and
expected hits `n`. -/
@[expose] noncomputable def multiShotSuccessProb (n : ℝ) (S : ℕ) : ℝ :=
  1 - (1 - n / (S : ℝ)) ^ S

/-- Single-qubit Pauli-`Z` operator acting on qubit `q` of a `Q`-qubit register. -/
@[expose] noncomputable def pauliZOnQubit (Q : ℕ) (q : Fin Q) :
    Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ :=
  PaperLib.Quantum.hermitianPauliString (fun _ ↦ false) (fun i ↦ i == q)

/-- Single-qubit Pauli-`Z` is diagonal with entries `signVal (z q)`. -/
theorem pauliZOnQubit_eq_diagonal {Q : ℕ} (q : Fin Q) :
    pauliZOnQubit Q q = Matrix.diagonal (fun z : Fin Q → Bool ↦
      (Cslib.BitString.signVal (z q) : ℂ)) := by
  ext y z
  rw [pauliZOnQubit, show (fun _ : Fin Q ↦ false) = (0 : Fin Q → Bool) from rfl,
    PaperLib.Quantum.hermitianPauliString_zero_left,
    Cslib.Quantum.pauliZPow_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h
    have hdot : (fun i : Fin Q ↦ i == q) ⬝ᵥ y = y q := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single q]
      · simp only [BEq.rfl]; cases y q <;> decide
      · intro i _ hi
        have h : (i == q) = false := beq_false_of_ne hi
        simp only [h]; cases y i <;> decide
      · intro hnot; exact absurd (Finset.mem_univ q) hnot
    simp [hdot]
  · simp [h]

/-- Two-qubit Pauli-`Z` operator `Z_{q₁} Z_{q₂}` (when `q₁ ≠ q₂`). -/
@[expose] noncomputable def pauliZZOnQubits (Q : ℕ) (q₁ q₂ : Fin Q) :
    Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ :=
  PaperLib.Quantum.hermitianPauliString (fun _ ↦ false) (fun i ↦ (i == q₁) || (i == q₂))

/-- Two-qubit Pauli-`ZZ` is diagonal with entries `signVal (z q₁ ^^ z q₂)`. -/
theorem pauliZZOnQubits_eq_diagonal {Q : ℕ} {q₁ q₂ : Fin Q} (hq : q₁ ≠ q₂) :
    pauliZZOnQubits Q q₁ q₂ = Matrix.diagonal (fun z : Fin Q → Bool ↦
      (Cslib.BitString.signVal (Bool.xor (z q₁) (z q₂)) : ℂ)) := by
  ext y z
  rw [pauliZZOnQubits, show (fun _ : Fin Q ↦ false) = (0 : Fin Q → Bool) from rfl,
    PaperLib.Quantum.hermitianPauliString_zero_left,
    Cslib.Quantum.pauliZPow_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h
    have hdot : (fun i : Fin Q ↦ (i == q₁) || (i == q₂)) ⬝ᵥ y = Bool.xor (y q₁) (y q₂) := by
      simp only [dotProduct]
      rw [Finset.sum_eq_add q₁ q₂ hq]
      · simp only [BEq.rfl, Bool.true_or, Bool.or_true]; cases y q₁ <;> cases y q₂ <;> decide
      · intro i _ ⟨hi1, hi2⟩
        have h1 : (i == q₁) = false := beq_false_of_ne hi1
        have h2 : (i == q₂) = false := beq_false_of_ne hi2
        simp only [h1, h2, Bool.or_self]; cases y i <;> decide
      · intro hnot; exact absurd (Finset.mem_univ q₁) hnot
      · intro hnot; exact absurd (Finset.mem_univ q₂) hnot
    simp [hdot]
  · simp [h]

/-- The two-qubit Bell state `(|00⟩ + |11⟩) / √2`. -/
@[expose] noncomputable def twoQubitBell : QubitSpace 2 :=
  WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    if x 0 = x 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)

/-- Componentwise amplitude of `twoQubitBell`. -/
theorem twoQubitBell_apply (x : Fin 2 → Bool) :
    twoQubitBell.ofLp x = if x 0 = x 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

/-- The two-qubit Bell state has unit `ℓ²`-norm. -/
theorem norm_twoQubitBell : ‖twoQubitBell‖ = 1 := by
  have hsq : ‖twoQubitBell‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
    simp [twoQubitBell]
    norm_num
  nlinarith [norm_nonneg twoQubitBell]

/-- Wire embedding placing a 1-qubit gate on qubit `0` of a 2-qubit register. -/
@[expose] def qubit0Emb : Fin 1 ↪ Fin 2 :=
  ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Wire embedding placing a 2-qubit gate on qubits `{0, 1}` of a 3-qubit register. -/
@[expose] def qubit01Emb : Fin 2 ↪ Fin 3 :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Compilation overlap functional
`Ω(δ, V) = Re ⟨ψ, exp (-δ a S) V ψ⟩` for a step generator `a S` and trial unitary matrix `V`. -/
@[expose] noncomputable def omegaFunctional {Q : ℕ} (S : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (a δ : ℝ) (V : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (ψ : QubitSpace Q) : ℝ :=
  RCLike.re (@inner ℂ _ _ ψ
    (WithLp.toLp 2 ((NormedSpace.exp ((-(δ * a : ℝ) : ℂ) • S) * V) *ᵥ ψ.ofLp)))

/-- Evaluating `omegaFunctional` via sequential matrix-vector application `exp (-δ a S) (V ψ)`. -/
theorem omegaFunctional_eq_re_inner {Q : ℕ} (S : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)
    (a δ : ℝ) (V : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (ψ : QubitSpace Q) :
    omegaFunctional S a δ V ψ =
      RCLike.re (@inner ℂ _ _ ψ
        (WithLp.toLp 2 (NormedSpace.exp ((-(δ * a : ℝ) : ℂ) • S) *ᵥ (V *ᵥ ψ.ofLp)))) := by
  rw [omegaFunctional, Matrix.mulVec_mulVec]

/-- The 1-local combinatorial-optimisation Hamiltonian `H = Z₀ + Z₁` on 2 qubits (`B = 1`). -/
@[expose] def hamiltonianZ0Z1Z : PauliZHamiltonian 2 1 where
  coeff b :=
    (if b = (fun i : Fin 2 ↦ i == 0) then (1 : ℝ) else 0) +
    (if b = (fun i : Fin 2 ↦ i == 1) then (1 : ℝ) else 0)
  weight_le := by
    intro b hb
    by_cases h0 : b = (fun i : Fin 2 ↦ i == 0)
    · subst h0; decide
    · by_cases h1 : b = (fun i : Fin 2 ↦ i == 1)
      · subst h1; decide
      · simp [h0, h1] at hb

/-- The 1-local bounded-order Hamiltonian `H = Z₀ + Z₁` on 2 qubits (`B = 1`). -/
@[expose] def hamiltonianZ0Z1 : BoundedOrderHamiltonian 2 1 :=
  hamiltonianZ0Z1Z.toBoundedOrder

/-- The 2-local combinatorial-optimisation Hamiltonian
`H = Z₀ Z₂ + Z₁ Z₂ + Z₀ + Z₁` on 3 qubits (`B = 2`), with unique ground state `|110⟩`
(`λ₀ = -4`, `Δ = 4`). -/
@[expose] def hamiltonianThreeQubitZ : PauliZHamiltonian 3 2 where
  coeff b :=
    (if b = (fun i : Fin 3 ↦ (i == 0) || (i == 2)) then (1 : ℝ) else 0) +
    (if b = (fun i : Fin 3 ↦ (i == 1) || (i == 2)) then (1 : ℝ) else 0) +
    (if b = (fun i : Fin 3 ↦ i == 0) then (1 : ℝ) else 0) +
    (if b = (fun i : Fin 3 ↦ i == 1) then (1 : ℝ) else 0)
  weight_le := by
    intro b hb
    by_cases h02 : b = (fun i : Fin 3 ↦ (i == 0) || (i == 2))
    · subst h02; decide
    · by_cases h12 : b = (fun i : Fin 3 ↦ (i == 1) || (i == 2))
      · subst h12; decide
      · by_cases h0 : b = (fun i : Fin 3 ↦ i == 0)
        · subst h0; decide
        · by_cases h1 : b = (fun i : Fin 3 ↦ i == 1)
          · subst h1; decide
          · simp [h02, h12, h0, h1] at hb

/-- The bounded-order view of the 3-qubit Hamiltonian `H = Z₀ Z₂ + Z₁ Z₂ + Z₀ + Z₁`. -/
@[expose] def hamiltonianThreeQubit : BoundedOrderHamiltonian 3 2 :=
  hamiltonianThreeQubitZ.toBoundedOrder

/-- The matrix of `hamiltonianThreeQubit` is diagonal with entries
`hamiltonianThreeQubitZ.energy z`. -/
theorem hamiltonianThreeQubit_toMatrix :
    hamiltonianThreeQubit.toMatrix =
      Matrix.diagonal (fun z : Fin 3 → Bool ↦ (hamiltonianThreeQubitZ.energy z : ℂ)) :=
  hamiltonianThreeQubitZ.toMatrix_eq_diagonal

/-- Explicit diagonal energy of `hamiltonianZ0Z1Z` on computational basis states. -/
theorem hamiltonianZ0Z1Z_energy (x : Fin 2 → Bool) :
    hamiltonianZ0Z1Z.energy x =
      Cslib.BitString.signVal (x 0) + Cslib.BitString.signVal (x 1) := by
  let b0 : Fin 2 → Bool := fun i ↦ i == 0
  let b1 : Fin 2 → Bool := fun i ↦ i == 1
  rw [PaperLib.Quantum.PauliZHamiltonian.energy_eq_sum_of_support hamiltonianZ0Z1Z (S := {b0, b1})
    (fun b hb ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push Not at h
      simp [hamiltonianZ0Z1Z, b0, b1, h.1, h.2] at hb)]
  rw [Finset.sum_pair (by decide : b0 ≠ b1)]
  have hb0 : b0 ⬝ᵥ x = x 0 := by
    simp only [b0, dotProduct, Fin.sum_univ_two]; cases x 0 <;> cases x 1 <;> decide
  have hb1 : b1 ⬝ᵥ x = x 1 := by
    simp only [b1, dotProduct, Fin.sum_univ_two]; cases x 0 <;> cases x 1 <;> decide
  have hne : b0 ≠ b1 := by decide
  simp [hamiltonianZ0Z1Z, hb0, hb1, b0, b1, hne, hne.symm]

/-- Explicit diagonal energy of `hamiltonianThreeQubitZ` on computational basis states. -/
theorem hamiltonianThreeQubitZ_energy (x : Fin 3 → Bool) :
    hamiltonianThreeQubitZ.energy x =
      (Cslib.BitString.signVal (x 0) + Cslib.BitString.signVal (x 1)) *
        (1 + Cslib.BitString.signVal (x 2)) := by
  let b02 : Fin 3 → Bool := fun i ↦ (i == 0) || (i == 2)
  let b12 : Fin 3 → Bool := fun i ↦ (i == 1) || (i == 2)
  let b0 : Fin 3 → Bool := fun i ↦ i == 0
  let b1 : Fin 3 → Bool := fun i ↦ i == 1
  rw [PaperLib.Quantum.PauliZHamiltonian.energy_eq_sum_of_support hamiltonianThreeQubitZ
    (S := {b02, b12, b0, b1})
    (fun b hb ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push Not at h
      simp [hamiltonianThreeQubitZ, b02, b12, b0, b1, h.1, h.2.1, h.2.2.1, h.2.2.2] at hb)]
  rw [Finset.sum_insert (by decide : b02 ∉ ({b12, b0, b1} : Finset _)),
    Finset.sum_insert (by decide : b12 ∉ ({b0, b1} : Finset _)),
    Finset.sum_pair (by decide : b0 ≠ b1)]
  have h02 : b02 ⬝ᵥ x = Bool.xor (x 0) (x 2) := by
    simp only [b02, dotProduct, Fin.sum_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have h12 : b12 ⬝ᵥ x = Bool.xor (x 1) (x 2) := by
    simp only [b12, dotProduct, Fin.sum_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have h0 : b0 ⬝ᵥ x = x 0 := by
    simp only [b0, dotProduct, Fin.sum_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have h1 : b1 ⬝ᵥ x = x 1 := by
    simp only [b1, dotProduct, Fin.sum_univ_three]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  have hc02 : hamiltonianThreeQubitZ.coeff b02 = 1 := by
    simp only [hamiltonianThreeQubitZ, show (fun i : Fin 3 ↦ (i == 0) || (i == 2)) = b02 from rfl,
      show (fun i : Fin 3 ↦ (i == 1) || (i == 2)) = b12 from rfl,
      show (fun i : Fin 3 ↦ i == 0) = b0 from rfl, show (fun i : Fin 3 ↦ i == 1) = b1 from rfl,
      show b02 ≠ b12 by decide, show b02 ≠ b0 by decide, show b02 ≠ b1 by decide,
      ↓reduceIte, add_zero]
  have hc12 : hamiltonianThreeQubitZ.coeff b12 = 1 := by
    simp only [hamiltonianThreeQubitZ, show (fun i : Fin 3 ↦ (i == 0) || (i == 2)) = b02 from rfl,
      show (fun i : Fin 3 ↦ (i == 1) || (i == 2)) = b12 from rfl,
      show (fun i : Fin 3 ↦ i == 0) = b0 from rfl, show (fun i : Fin 3 ↦ i == 1) = b1 from rfl,
      show b12 ≠ b02 by decide, show b12 ≠ b0 by decide, show b12 ≠ b1 by decide,
      ↓reduceIte, add_zero, zero_add]
  have hc0 : hamiltonianThreeQubitZ.coeff b0 = 1 := by
    simp only [hamiltonianThreeQubitZ, show (fun i : Fin 3 ↦ (i == 0) || (i == 2)) = b02 from rfl,
      show (fun i : Fin 3 ↦ (i == 1) || (i == 2)) = b12 from rfl,
      show (fun i : Fin 3 ↦ i == 0) = b0 from rfl, show (fun i : Fin 3 ↦ i == 1) = b1 from rfl,
      show b0 ≠ b02 by decide, show b0 ≠ b12 by decide, show b0 ≠ b1 by decide,
      ↓reduceIte, add_zero, zero_add]
  have hc1 : hamiltonianThreeQubitZ.coeff b1 = 1 := by
    simp only [hamiltonianThreeQubitZ, show (fun i : Fin 3 ↦ (i == 0) || (i == 2)) = b02 from rfl,
      show (fun i : Fin 3 ↦ (i == 1) || (i == 2)) = b12 from rfl,
      show (fun i : Fin 3 ↦ i == 0) = b0 from rfl, show (fun i : Fin 3 ↦ i == 1) = b1 from rfl,
      show b1 ≠ b02 by decide, show b1 ≠ b12 by decide, show b1 ≠ b0 by decide,
      ↓reduceIte, zero_add]
  rw [hc02, hc12, hc0, hc1, h02, h12, h0, h1]
  simp only [one_mul]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> norm_num

end Papers.arxiv_2506_03014
