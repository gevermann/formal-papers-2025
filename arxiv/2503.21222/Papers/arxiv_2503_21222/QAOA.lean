module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Czégel, Boglárka G. -Tóth, "A
   Quantum Constraint Generation Framework for Binary Linear Programs", arXiv:2503.21222,
   https://arxiv.org/abs/2503.21222, DOI: https://doi.org/10.1140/epjqt/s40507-025-00364-z.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2503_21222.Algorithm
public import Papers.arxiv_2503_21222.BigM
public import Papers.arxiv_2503_21222.CouplingCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard `p = 1` QAOA and Refutation of Statement 1 (Appendix D)

This module formalizes the `p = 1` QAOA variational quantum subroutine (Sections 2.3.1 and 2.5)
on top of `Cslib.Quantum` (`CslibFrontier`), and provides the standard-Lean-axioms
refutation of Appendix D, Statement 1 (`main.tex:587-592`) of Czégel and G.-Tóth
(`arXiv:2503.21222`):

* `rxMatrix`, `mixerMatrix`, `costMatrix`, `qaoa1Unitary`, `uniformState`, `qaoa1State`,
  `qaoa1Measure`: genuine `p = 1` QAOA circuit on `Cslib.Quantum.Qubits n` built from
  `Cslib.Quantum.pauliX`, `Cslib.Quantum.unitaryEquiv`, and `Cslib.Quantum.measure`;
* `expectedEnergy`, `qaoa1OptEnergy`, `expectedMinEnergyShots`: expected energy `⟨ψ | H | ψ⟩`,
  optimal `p = 1` QAOA expected energy, and `q`-shot expected minimum measured energy;
* `statement1_standing_hypotheses_inhabited`: non-vacuity witness showing all standing
  hypotheses of Section 2 and Appendix B hold on a concrete nonnegative 0-1 integer BLP with
  strict big-`M` separation and nonzero ground energies;
* `statement1_refuted_qaoa1`: refutation of Statement 1 (`main.tex:587-592`), proving
  `A(RPH^{(0)}) / OPT(RPH^{(0)}) = 1 > A(RPH^{(1)}) / OPT(RPH^{(1)})` both for optimal expected
  energy and for `q`-shot least measured energy at every `(γ, β)` and every `q ≥ 1`;
* `statement1_reversed_refuted_qaoa1`: disproof of even the reversed / relative-error version,
  showing `p = 1` QAOA can be strictly suboptimal on `RPH^{(0)}` (`0` couplings) yet `100%` exact
  on `RPH^{(1)}` (`1` coupling) for a concrete nonnegative integer BLP.
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

/-! ### Part 1: Standard `p = 1` QAOA on `Cslib.Quantum` (`CslibFrontier`) -/

/-- Single-qubit X-rotation matrix `exp(-i β X) = cos(β) I - i sin(β) X`, built from
`Cslib.Quantum.pauliX`. -/
noncomputable def rxMatrix (β : ℝ) : Matrix Bool Bool ℂ :=
  (Complex.cos β : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * Complex.sin β) • Cslib.Quantum.pauliX

/-- Entrywise formula for `rxMatrix β`. -/
theorem rxMatrix_apply (β : ℝ) (b a : Bool) :
    rxMatrix β b a = if b = a then Complex.cos β else -(Complex.I * Complex.sin β) := by
  cases b <;> cases a <;> simp [rxMatrix, Cslib.Quantum.pauliX_apply]

/-- The conjugate transpose of `rxMatrix β` is `rxMatrix (-β)`. -/
theorem conjTranspose_rxMatrix (β : ℝ) : (rxMatrix β)ᴴ = rxMatrix (-β) := by
  ext b a
  simp only [Matrix.conjTranspose_apply, rxMatrix_apply, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]
  have hcos : star (Complex.cos (β : ℂ)) = Complex.cos (β : ℂ) := by
    rw [← Complex.ofReal_cos]; exact Complex.conj_ofReal _
  have hsin : star (Complex.sin (β : ℂ)) = Complex.sin (β : ℂ) := by
    rw [← Complex.ofReal_sin]; exact Complex.conj_ofReal _
  cases b <;> cases a <;> simp [hcos, hsin]

/-- `rxMatrix (-β)` is the left inverse of `rxMatrix β`. -/
theorem rxMatrix_neg_mul (β : ℝ) : rxMatrix (-β) * rxMatrix β = 1 := by
  ext b a
  simp only [Matrix.mul_apply, Fintype.sum_bool, rxMatrix_apply, Matrix.one_apply,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  cases b <;> cases a
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    have hsq : Complex.cos (β : ℂ) ^ 2 + Complex.sin (β : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    linear_combination hsq - Complex.I_sq * Complex.sin (β : ℂ) ^ 2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Bool.true_eq_false, ↓reduceIte]
    ring
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    have hsq : Complex.cos (β : ℂ) ^ 2 + Complex.sin (β : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    linear_combination hsq - Complex.I_sq * Complex.sin (β : ℂ) ^ 2

/-- `rxMatrix β` is unitary (`∈ Matrix.unitaryGroup Bool ℂ`). -/
theorem rxMatrix_mem_unitaryGroup (β : ℝ) : rxMatrix β ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_rxMatrix, rxMatrix_neg_mul]

/-- `rxMatrix β` is `2π`-periodic in `β`. -/
theorem rxMatrix_add_two_pi (β : ℝ) : rxMatrix (β + 2 * Real.pi) = rxMatrix β := by
  ext b a
  rw [rxMatrix_apply, rxMatrix_apply]
  have hc : Complex.cos ((β + 2 * Real.pi : ℝ) : ℂ) = Complex.cos (β : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Real.cos_add_two_pi]
  have hs : Complex.sin ((β + 2 * Real.pi : ℝ) : ℂ) = Complex.sin (β : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.sin_add_two_pi]
  rw [hc, hs]

/-- `n`-qubit QAOA mixer unitary `U_B(β) = ⨂_{i = 1}^n exp(-i β X_i)`. -/
noncomputable def mixerMatrix (n : ℕ) (β : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x ↦ ∏ i : Fin n, rxMatrix β (y i) (x i)

/-- Entrywise formula for `mixerMatrix`. -/
theorem mixerMatrix_apply (n : ℕ) (β : ℝ) (y x : Fin n → Bool) :
    mixerMatrix n β y x = ∏ i : Fin n, rxMatrix β (y i) (x i) := by
  rfl

/-- Conjugate transpose of `mixerMatrix n β` is `mixerMatrix n (-β)`. -/
theorem conjTranspose_mixerMatrix (n : ℕ) (β : ℝ) :
    (mixerMatrix n β)ᴴ = mixerMatrix n (-β) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, mixerMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congrFun (congrFun (conjTranspose_rxMatrix β) (y i)) (x i)
  simpa [Matrix.conjTranspose_apply] using h

/-- `mixerMatrix n (-β) * mixerMatrix n β = 1`. -/
theorem mixerMatrix_neg_mul (n : ℕ) (β : ℝ) :
    mixerMatrix n (-β) * mixerMatrix n β = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  have hprod :
      (∑ x : Fin n → Bool, mixerMatrix n (-β) y x * mixerMatrix n β x z) =
        ∏ i : Fin n, ∑ b : Bool, rxMatrix (-β) (y i) b * rxMatrix β b (z i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [mixerMatrix_apply, ← Finset.prod_mul_distrib]
  rw [hprod]
  have hcoord (i : Fin n) :
      (∑ b : Bool, rxMatrix (-β) (y i) b * rxMatrix β b (z i)) =
        if y i = z i then 1 else 0 := by
    have h := congrFun (congrFun (rxMatrix_neg_mul β) (y i)) (z i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hcoord]
  by_cases hyz : y = z
  · subst hyz
    simp
  · have hex : ∃ i : Fin n, y i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hyz (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Matrix.one_apply_ne hyz]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- `mixerMatrix n β` is unitary (`∈ Matrix.unitaryGroup (Fin n → Bool) ℂ`). -/
theorem mixerMatrix_mem_unitaryGroup (n : ℕ) (β : ℝ) :
    mixerMatrix n β ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mixerMatrix,
    mixerMatrix_neg_mul]

/-- `mixerMatrix n β` is `2π`-periodic in `β`. -/
theorem mixerMatrix_add_two_pi (n : ℕ) (β : ℝ) :
    mixerMatrix n (β + 2 * Real.pi) = mixerMatrix n β := by
  ext y x
  simp only [mixerMatrix_apply, rxMatrix_add_two_pi]

/-- Diagonal cost unitary `U_C(H, γ) = exp(-i γ H)` of an Ising Hamiltonian `H`. -/
noncomputable def costMatrix {n : ℕ} (H : IsingHamiltonian n) (γ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (H.energy x : ℂ))

/-- `costMatrix H γ` is unitary (`∈ Matrix.unitaryGroup (Fin n → Bool) ℂ`). -/
theorem costMatrix_mem_unitaryGroup {n : ℕ} (H : IsingHamiltonian n) (γ : ℝ) :
    costMatrix H γ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, costMatrix,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    have hconj : star (Complex.exp (-Complex.I * (γ : ℂ) * (H.energy y : ℂ))) =
        Complex.exp (Complex.I * (γ : ℂ) * (H.energy y : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hconj, ← Complex.exp_add]
    have hzero : Complex.I * (γ : ℂ) * (H.energy y : ℂ) +
        -Complex.I * (γ : ℂ) * (H.energy y : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- If `H` has integer-valued energies, then `costMatrix H γ` is `2π`-periodic in `γ`. -/
theorem costMatrix_add_two_pi_of_int {n : ℕ} (H : IsingHamiltonian n)
    (hint : ∀ x : Fin n → Bool, ∃ k : ℤ, H.energy x = (k : ℝ)) (γ : ℝ) :
    costMatrix H (γ + 2 * Real.pi) = costMatrix H γ := by
  ext y x
  simp only [costMatrix, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    obtain ⟨k, hk⟩ := hint y
    have harg : -Complex.I * ((γ + 2 * Real.pi : ℝ) : ℂ) * (H.energy y : ℂ) =
        -Complex.I * (γ : ℂ) * (H.energy y : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hk]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

/-- Standard `p = 1` QAOA unitary `U(γ, β) = U_B(β) U_C(H, γ)`. -/
noncomputable def qaoa1Unitary {n : ℕ} (H : IsingHamiltonian n) (γ β : ℝ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨mixerMatrix n β, mixerMatrix_mem_unitaryGroup n β⟩ *
    ⟨costMatrix H γ, costMatrix_mem_unitaryGroup H γ⟩

/-- Initial uniform superposition state `|+⟩^{⊗n} ∈ Cslib.Quantum.Qubits n`. -/
noncomputable def uniformState (n : ℕ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))

/-- The uniform superposition state `|+⟩^{⊗n}` is a unit vector. -/
theorem norm_uniformState (n : ℕ) : ‖uniformState n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ‖uniformState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformState, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (le_of_lt hpos), Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  nlinarith [norm_nonneg (uniformState n)]

/-- Final state `|ψ(γ, β)⟩ = U_B(β) U_C(H, γ) |+⟩^{⊗n}` of `p = 1` QAOA (`main.tex:208, 334`). -/
noncomputable def qaoa1State {n : ℕ} (H : IsingHamiltonian n) (γ β : ℝ) :
    Cslib.Quantum.Qubits n :=
  Cslib.Quantum.unitaryEquiv (qaoa1Unitary H γ β) (uniformState n)

/-- Every `p = 1` QAOA state is a unit vector in `Cslib.Quantum.Qubits n`. -/
theorem norm_qaoa1State {n : ℕ} (H : IsingHamiltonian n) (γ β : ℝ) :
    ‖qaoa1State H γ β‖ = 1 := by
  rw [qaoa1State, LinearIsometryEquiv.norm_map, norm_uniformState]

/-- Amplitude formula for `qaoa1State H γ β`. -/
theorem qaoa1State_ofLp {n : ℕ} (H : IsingHamiltonian n) (γ β : ℝ) (y : Fin n → Bool) :
    (qaoa1State H γ β).ofLp y =
      ∑ x : Fin n → Bool,
        mixerMatrix n β y x *
          (Complex.exp (-Complex.I * (γ : ℂ) * (H.energy x : ℂ)) *
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) := by
  simp only [qaoa1State, qaoa1Unitary, Cslib.Quantum.unitaryEquiv_apply, Submonoid.coe_mul,
    Matrix.mulVec, dotProduct, costMatrix, Matrix.mul_diagonal, uniformState]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [mul_assoc]

/-- Computational-basis measurement distribution of `p = 1` QAOA (`Cslib.Quantum.measure`). -/
noncomputable def qaoa1Measure {n : ℕ} (H : IsingHamiltonian n) (γ β : ℝ) :
    PMF (Fin n → Bool) :=
  Cslib.Quantum.measure (qaoa1State H γ β) (norm_qaoa1State H γ β)

/-- Expected Ising energy `⟨ψ | H | ψ⟩ = ∑_x |ψ_x|² H(x)` of a state `ψ`. -/
noncomputable def expectedEnergy {n : ℕ} (H : IsingHamiltonian n)
    (ψ : Cslib.Quantum.Qubits n) : ℝ :=
  ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.energy x

/-- For any unit state `ψ`, `H.groundEnergy ≤ expectedEnergy H ψ`. -/
theorem groundEnergy_le_expectedEnergy {n : ℕ} (H : IsingHamiltonian n)
    {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1) :
    H.groundEnergy ≤ expectedEnergy H ψ := by
  have hsum1 : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  calc
    H.groundEnergy = (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2) * H.groundEnergy := by
      rw [hsum1, one_mul]
    _ = ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.groundEnergy := Finset.sum_mul _ _ _
    _ ≤ ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.energy x :=
      Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (H.groundEnergy_le x) (sq_nonneg _)

/-- A unit state `ψ` attains `expectedEnergy H ψ = H.groundEnergy` iff every basis state with
nonzero amplitude is a ground state of `H`. -/
theorem expectedEnergy_eq_groundEnergy_iff {n : ℕ} (H : IsingHamiltonian n)
    {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1) :
    expectedEnergy H ψ = H.groundEnergy ↔
      ∀ x : Fin n → Bool, ψ.ofLp x ≠ 0 → H.energy x = H.groundEnergy := by
  have hsum1 : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hdiff :
      expectedEnergy H ψ - H.groundEnergy =
        ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * (H.energy x - H.groundEnergy) := by
    rw [expectedEnergy]
    calc
      (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.energy x) - H.groundEnergy
          = (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.energy x) -
              (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2) * H.groundEnergy := by
            rw [hsum1, one_mul]
      _ = (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.energy x) -
              ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * H.groundEnergy := by
            rw [Finset.sum_mul]
      _ = ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 * (H.energy x - H.groundEnergy) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [← sub_eq_zero, hdiff,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (H.groundEnergy_le x)))]
  constructor
  · intro h x hx
    have h0 := h x (Finset.mem_univ x)
    rcases mul_eq_zero.mp h0 with hnorm | hed
    · exact absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)) hx
    · exact sub_eq_zero.mp hed
  · intro h x _
    by_cases hx : ψ.ofLp x = 0
    · simp [hx]
    · rw [h x hx, sub_self, mul_zero]

/-- Optimal achievable `p = 1` QAOA expected energy `inf_{γ, β} ⟨ψ(γ, β) | H | ψ(γ, β)⟩`. -/
noncomputable def qaoa1OptEnergy {n : ℕ} (H : IsingHamiltonian n) : ℝ :=
  sInf (Set.range fun p : ℝ × ℝ ↦ expectedEnergy H (qaoa1State H p.1 p.2))

/-- `H.groundEnergy ≤ qaoa1OptEnergy H`. -/
theorem groundEnergy_le_qaoa1OptEnergy {n : ℕ} (H : IsingHamiltonian n) :
    H.groundEnergy ≤ qaoa1OptEnergy H := by
  refine le_csInf ⟨expectedEnergy H (qaoa1State H 0 0), ⟨(0, 0), rfl⟩⟩ ?_
  rintro _ ⟨⟨γ, β⟩, rfl⟩
  exact groundEnergy_le_expectedEnergy H (norm_qaoa1State H γ β)

/-- `qaoa1OptEnergy H ≤ expectedEnergy H (qaoa1State H γ β)` for every `(γ, β)`. -/
theorem qaoa1OptEnergy_le {n : ℕ} (H : IsingHamiltonian n) (γ β : ℝ) :
    qaoa1OptEnergy H ≤ expectedEnergy H (qaoa1State H γ β) := by
  refine csInf_le ⟨H.groundEnergy, ?_⟩ ⟨(γ, β), rfl⟩
  rintro _ ⟨⟨γ', β'⟩, rfl⟩
  exact groundEnergy_le_expectedEnergy H (norm_qaoa1State H γ' β')

/-- Exact expectation of the least energy observed across `q` independent computational-basis
measurements of state `ψ` (`main.tex:591`). -/
noncomputable def expectedMinEnergyShots {n : ℕ} (H : IsingHamiltonian n)
    (ψ : Cslib.Quantum.Qubits n) (q : ℕ) (hq : 0 < q) : ℝ :=
  ∑ X : Fin q → (Fin n → Bool),
    (∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) *
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun k ↦ H.energy (X k))

/-- Product normalization of `q` independent computational-basis measurements of a unit state. -/
private theorem sum_prod_sq_norm_eq_one {n : ℕ} {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1)
    (q : ℕ) :
    ∑ X : Fin q → (Fin n → Bool), ∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2 = 1 := by
  have hsum1 : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hprod := Fintype.prod_sum (fun (_ : Fin q) (x : Fin n → Bool) ↦ ‖ψ.ofLp x‖ ^ 2)
  rw [← hprod]
  simp [hsum1]

/-- If a unit state `ψ` is supported strictly on ground states, then `q`-shot least measured
energy equals `H.groundEnergy`. -/
theorem expectedMinEnergyShots_eq_groundEnergy_of_support {n : ℕ} (H : IsingHamiltonian n)
    {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1)
    (hsupp : ∀ x : Fin n → Bool, ψ.ofLp x ≠ 0 → H.energy x = H.groundEnergy)
    (q : ℕ) (hq : 0 < q) :
    expectedMinEnergyShots H ψ q hq = H.groundEnergy := by
  have hprod1 := sum_prod_sq_norm_eq_one hψ q
  rw [expectedMinEnergyShots]
  calc
    (∑ X : Fin q → (Fin n → Bool),
        (∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) *
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun k ↦ H.energy (X k)))
        = ∑ X : Fin q → (Fin n → Bool), (∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) * H.groundEnergy := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          by_cases hzero : ∃ k : Fin q, ψ.ofLp (X k) = 0
          · obtain ⟨k₀, hk₀⟩ := hzero
            have hp : ∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2 = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
            rw [hp, zero_mul, zero_mul]
          · push Not at hzero
            congr 1
            apply le_antisymm
            · exact le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq⟩))
                (le_of_eq (hsupp (X ⟨0, hq⟩) (hzero ⟨0, hq⟩)))
            · rw [Finset.le_inf'_iff]
              intro k _
              exact H.groundEnergy_le (X k)
    _ = (∑ X : Fin q → (Fin n → Bool), ∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) * H.groundEnergy := by
          rw [← Finset.sum_mul]
    _ = H.groundEnergy := by rw [hprod1, one_mul]

/-- If a unit state `ψ` places nonzero amplitude on a non-ground state `y`, then for every shot
count `q ≥ 1`, the expected least measured energy strictly exceeds `H.groundEnergy`. -/
theorem groundEnergy_lt_expectedMinEnergyShots_of_nonGround {n : ℕ} (H : IsingHamiltonian n)
    {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1) {y : Fin n → Bool}
    (hy_amp : ψ.ofLp y ≠ 0) (hy_gt : H.groundEnergy < H.energy y)
    (q : ℕ) (hq : 0 < q) :
    H.groundEnergy < expectedMinEnergyShots H ψ q hq := by
  have hprod1 := sum_prod_sq_norm_eq_one hψ q
  have hterm_le (X : Fin q → (Fin n → Bool)) :
      (∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) * H.groundEnergy ≤
        (∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) *
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun k ↦ H.energy (X k)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ sq_nonneg _)
    rw [Finset.le_inf'_iff]
    intro k _
    exact H.groundEnergy_le (X k)
  let Y : Fin q → (Fin n → Bool) := fun _ ↦ y
  have hY_wt_pos : 0 < ∏ k : Fin q, ‖ψ.ofLp (Y k)‖ ^ 2 :=
    Finset.prod_pos fun k _ ↦ pow_pos (norm_pos_iff.mpr hy_amp) 2
  have hY_inf :
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun k ↦ H.energy (Y k)) =
        H.energy y := by
    apply le_antisymm
    · exact Finset.inf'_le (fun k ↦ H.energy (Y k)) (Finset.mem_univ ⟨0, hq⟩)
    · rw [Finset.le_inf'_iff]
      intro _ _
      exact le_rfl
  have hY_lt :
      (∏ k : Fin q, ‖ψ.ofLp (Y k)‖ ^ 2) * H.groundEnergy <
        (∏ k : Fin q, ‖ψ.ofLp (Y k)‖ ^ 2) *
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun k ↦ H.energy (Y k)) := by
    rw [hY_inf]
    exact mul_lt_mul_of_pos_left hy_gt hY_wt_pos
  calc
    H.groundEnergy
        = (∑ X : Fin q → (Fin n → Bool), ∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) * H.groundEnergy := by
          rw [hprod1, one_mul]
    _ = ∑ X : Fin q → (Fin n → Bool), (∏ k : Fin q, ‖ψ.ofLp (X k)‖ ^ 2) * H.groundEnergy := by
          rw [Finset.sum_mul]
    _ < expectedMinEnergyShots H ψ q hq :=
          Finset.sum_lt_sum (fun X _ ↦ hterm_le X) ⟨Y, Finset.mem_univ Y, hY_lt⟩

/-- Finite products of continuous functions into `ℂ` are continuous. -/
private theorem continuous_finset_prod_complex {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : α ↦ (1 : ℂ))
  | insert i s hi ih =>
    have hfun : (fun a ↦ ∏ j ∈ insert i s, f j a) = fun a ↦ f i a * ∏ j ∈ s, f j a := by
      funext a
      exact Finset.prod_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite sums of continuous functions into an additive topological monoid are continuous. -/
private theorem continuous_finset_sum_aux {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : α ↦ (0 : β))
  | insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `p = 1` QAOA expected energy in `(γ, β) ∈ ℝ × ℝ`. -/
private theorem continuous_expectedEnergy_qaoa1 {n : ℕ} (H : IsingHamiltonian n) :
    Continuous (fun p : ℝ × ℝ ↦ expectedEnergy H (qaoa1State H p.1 p.2)) := by
  have hrx (b a : Bool) : Continuous (fun β : ℝ ↦ rxMatrix β b a) := by
    have hfun : (fun β : ℝ ↦ rxMatrix β b a) =
        fun β : ℝ ↦ if b = a then Complex.cos (β : ℂ) else -(Complex.I * Complex.sin (β : ℂ)) := by
      funext β
      exact rxMatrix_apply β b a
    rw [hfun]
    split_ifs
    · exact Complex.continuous_cos.comp Complex.continuous_ofReal
    · exact (continuous_const.mul (Complex.continuous_sin.comp Complex.continuous_ofReal)).neg
  have hmix (y x : Fin n → Bool) : Continuous (fun β : ℝ ↦ mixerMatrix n β y x) := by
    have hfun : (fun β : ℝ ↦ mixerMatrix n β y x) =
        fun β : ℝ ↦ ∏ i : Fin n, rxMatrix β (y i) (x i) := rfl
    rw [hfun]
    exact continuous_finset_prod_complex _ _ fun i _ ↦ hrx (y i) (x i)
  have hamp (y : Fin n → Bool) :
      Continuous (fun p : ℝ × ℝ ↦ (qaoa1State H p.1 p.2).ofLp y) := by
    have hfun : (fun p : ℝ × ℝ ↦ (qaoa1State H p.1 p.2).ofLp y) =
        fun p : ℝ × ℝ ↦ ∑ x : Fin n → Bool,
          mixerMatrix n p.2 y x *
            (Complex.exp (-Complex.I * (p.1 : ℂ) * (H.energy x : ℂ)) *
              (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) := by
      funext p
      exact qaoa1State_ofLp H p.1 p.2 y
    rw [hfun]
    refine continuous_finset_sum_aux _ _ fun x _ ↦
      Continuous.mul ((hmix y x).comp continuous_snd) ?_
    refine Continuous.mul ?_ continuous_const
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)
  rw [show (fun p : ℝ × ℝ ↦ expectedEnergy H (qaoa1State H p.1 p.2)) =
      fun p : ℝ × ℝ ↦ ∑ y : Fin n → Bool, ‖(qaoa1State H p.1 p.2).ofLp y‖ ^ 2 * H.energy y from rfl]
  exact continuous_finset_sum_aux _ _ fun y _ ↦
    ((continuous_norm.comp (hamp y)).pow 2).mul continuous_const

/-- Compactness reduction for integer-energy Ising Hamiltonians: if every `(γ, β)` yields
`expectedEnergy > H.groundEnergy`, then `qaoa1OptEnergy H > H.groundEnergy` strictly. -/
theorem groundEnergy_lt_qaoa1OptEnergy_of_int_energies {n : ℕ} (H : IsingHamiltonian n)
    (hint : ∀ x : Fin n → Bool, ∃ k : ℤ, H.energy x = (k : ℝ))
    (hstrict : ∀ γ β : ℝ, H.groundEnergy < expectedEnergy H (qaoa1State H γ β)) :
    H.groundEnergy < qaoa1OptEnergy H := by
  let f : ℝ × ℝ → ℝ := fun p ↦ expectedEnergy H (qaoa1State H p.1 p.2)
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty :=
    ⟨(0, 0), ⟨le_rfl, le_of_lt h2pi_pos⟩, ⟨le_rfl, le_of_lt h2pi_pos⟩⟩
  obtain ⟨p₀, _, hp₀min⟩ := hK_compact.exists_isMinOn hK_nonempty
    (continuous_expectedEnergy_qaoa1 H).continuousOn
  have hper1 (γ β : ℝ) : f (γ + 2 * Real.pi, β) = f (γ, β) := by
    have hU : qaoa1Unitary H (γ + 2 * Real.pi) β = qaoa1Unitary H γ β := by
      apply Subtype.ext
      simp only [qaoa1Unitary, Submonoid.coe_mul, costMatrix_add_two_pi_of_int H hint γ]
    exact congrArg (expectedEnergy H) (by rw [qaoa1State, qaoa1State, hU])
  have hper2 (γ β : ℝ) : f (γ, β + 2 * Real.pi) = f (γ, β) := by
    have hU : qaoa1Unitary H γ (β + 2 * Real.pi) = qaoa1Unitary H γ β := by
      apply Subtype.ext
      simp only [qaoa1Unitary, Submonoid.coe_mul, mixerMatrix_add_two_pi n β]
    exact congrArg (expectedEnergy H) (by rw [qaoa1State, qaoa1State, hU])
  have hper1_int (k : ℤ) (γ β : ℝ) : f (γ - (k : ℝ) * (2 * Real.pi), β) = f (γ, β) := by
    have hp : Function.Periodic (fun t ↦ f (t, β)) (2 * Real.pi) := fun t ↦ hper1 t β
    simpa [sub_eq_add_neg, neg_mul] using hp.int_mul (-k) γ
  have hper2_int (l : ℤ) (γ β : ℝ) : f (γ, β - (l : ℝ) * (2 * Real.pi)) = f (γ, β) := by
    have hp : Function.Periodic (fun t ↦ f (γ, t)) (2 * Real.pi) := fun t ↦ hper2 γ t
    simpa [sub_eq_add_neg, neg_mul] using hp.int_mul (-l) β
  have hglobal : ∀ p : ℝ × ℝ, f p₀ ≤ f p := by
    rintro ⟨γ, β⟩
    let k : ℤ := ⌊γ / (2 * Real.pi)⌋
    let l : ℤ := ⌊β / (2 * Real.pi)⌋
    let γ' : ℝ := γ - (k : ℝ) * (2 * Real.pi)
    let β' : ℝ := β - (l : ℝ) * (2 * Real.pi)
    have hγ'_mem : γ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (k : ℝ) ≤ γ / (2 * Real.pi) := Int.floor_le _
      have h2 : γ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ h2pi_pos] at h1
      rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hβ'_mem : β' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (l : ℝ) ≤ β / (2 * Real.pi) := Int.floor_le _
      have h2 : β / (2 * Real.pi) < (l : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ h2pi_pos] at h1
      rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hmem : (γ', β') ∈ K := ⟨hγ'_mem, hβ'_mem⟩
    have hle : f p₀ ≤ f (γ', β') := hp₀min hmem
    have heq : f (γ', β') = f (γ, β) := by
      calc
        f (γ', β') = f (γ', β) := hper2_int l γ' β
        _ = f (γ, β) := hper1_int k γ β
    linarith
  have hle_inf : f p₀ ≤ qaoa1OptEnergy H := by
    refine le_csInf ⟨f (0, 0), ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact hglobal p
  exact lt_of_lt_of_le (hstrict p₀.1 p₀.2) hle_inf

/-- Key algebraic lemma for 2-qubit `p = 1` QAOA: if `qaoa1State H γ β` is supported solely on
a single basis state `gs`, then `U_C(H, γ) |+⟩^{⊗2} = ω • U_B(-β) |gs⟩` with `ω = ψ(gs)`. -/
private theorem qaoa1State_single_support_eq {H : IsingHamiltonian 2} {γ β : ℝ}
    {gs : Fin 2 → Bool} (hsupp : ∀ y : Fin 2 → Bool, y ≠ gs → (qaoa1State H γ β).ofLp y = 0)
    (x : Fin 2 → Bool) :
    Complex.exp (-Complex.I * (γ : ℂ) * (H.energy x : ℂ)) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) =
      mixerMatrix 2 (-β) x gs * (qaoa1State H γ β).ofLp gs := by
  have hsqrt : Real.sqrt (2 ^ 2 : ℝ) = 2 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  have hback :
      (mixerMatrix 2 (-β) *ᵥ (qaoa1State H γ β).ofLp) x =
        Complex.exp (-Complex.I * (γ : ℂ) * (H.energy x : ℂ)) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    have huniv : (qaoa1State H γ β).ofLp =
        mixerMatrix 2 β *ᵥ (costMatrix H γ *ᵥ (uniformState 2).ofLp) := by
      simp [qaoa1State, qaoa1Unitary, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec_mulVec]
    rw [huniv, Matrix.mulVec_mulVec, mixerMatrix_neg_mul, Matrix.one_mulVec]
    simp [costMatrix, Matrix.mulVec_diagonal, uniformState, hsqrt]
  rw [← hback, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single gs]
  · intro y _ hy
    rw [hsupp y hy, mul_zero]
  · intro h
    exact (h (Finset.mem_univ gs)).elim

/-- Helper: `Finset.univ` on `Fin 2 → Bool` enumerates the four 2-bit strings. -/
private theorem univ_fin2_bool :
    (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![true, false], ![false, true], ![true, true]} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases h0 : x 0 <;> cases h1 : x 1
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [h0, h1]

/-! ### Part 2: Refutation of Statement 1 (`main.tex:587-592`) and Non-Vacuity -/

/-- Counterexample BLP `P₁` for Statement 1: `min {x₁ + 5 x₂ | x₁ + x₂ = 1, x ∈ {0, 1}²}`
(a nonnegative 0-1 integer Weighted Exact Cover BLP). -/
def stmt1CounterexampleBLP : BLP 1 2 where
  c := ![1, 5]
  A := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ 1

/-- Explicit energy values of `stmt1CounterexampleBLP.toRPH 7 ∅`. -/
private theorem stmt1_H0_energy (x : Fin 2 → Bool) :
    (stmt1CounterexampleBLP.toRPH 7 ∅).energy x =
      (1 / 2 : ℝ) * (toSpin x 0 + 5 * toSpin x 1) := by
  rw [BLP.rph_empty_energy, dotProduct, Fin.sum_univ_two]
  simp [stmt1CounterexampleBLP]

/-- Explicit energy values of `stmt1CounterexampleBLP.toRPH 7 Finset.univ`. -/
private theorem stmt1_H1_energy (x : Fin 2 → Bool) :
    (stmt1CounterexampleBLP.toRPH 7 Finset.univ).energy x =
      (toBinary x 0 + 5 * toBinary x 1 + 7 * (toBinary x 0 + toBinary x 1 - 1) ^ 2) - 3 := by
  have hconv := stmt1CounterexampleBLP.rqpEval_eq_rph_energy_add_const 7 Finset.univ x
  have hrqp : stmt1CounterexampleBLP.rqpEval 7 Finset.univ x =
      toBinary x 0 + 5 * toBinary x 1 + 7 * (toBinary x 0 + toBinary x 1 - 1) ^ 2 := by
    rw [BLP.rqpEval_eq, BLP.relaxed_univ, BLP.objective_eq_sum, BLP.penaltySq_eq_sum_sq,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [stmt1CounterexampleBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hconst : stmt1CounterexampleBLP.rphConst 7 Finset.univ = 3 := by
    rw [BLP.rphConst_eq]
    simp [stmt1CounterexampleBLP, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    norm_num
  linarith

/-- **Non-vacuity of Statement 1 standing hypotheses**: `stmt1CounterexampleBLP` with `M = 7`
satisfies every standing assumption of Section 2 and Appendix B (nonnegative 0-1 integer matrix,
strict big-`M` separation, nonempty feasible and infeasible sets, and nonzero ground energies
`OPT(RPH^{(0)}) = -3`, `OPT(RPH^{(1)}) = -2`). -/
theorem statement1_standing_hypotheses_inhabited :
    (∀ j i, 0 ≤ stmt1CounterexampleBLP.A j i) ∧
    (∀ j i, ∃ k : ℤ, stmt1CounterexampleBLP.A j i = (k : ℝ)) ∧
    (∀ j, ∃ k : ℤ, stmt1CounterexampleBLP.b j = (k : ℝ)) ∧
    (∑ i : Fin 2, |stmt1CounterexampleBLP.c i| < 7) ∧
    stmt1CounterexampleBLP.Separates 7 ∧
    stmt1CounterexampleBLP.feasibleSet.Nonempty ∧
    stmt1CounterexampleBLP.infeasibleSet.Nonempty ∧
    (stmt1CounterexampleBLP.toRPH 7 ∅).groundEnergy = -3 ∧
    (stmt1CounterexampleBLP.toRPH 7 Finset.univ).groundEnergy = -2 := by
  let P := stmt1CounterexampleBLP
  have hA_nn : ∀ j i, 0 ≤ P.A j i := fun _ _ ↦ by simp [P, stmt1CounterexampleBLP]
  have hA_int : ∀ j i, ∃ k : ℤ, P.A j i = (k : ℝ) := fun _ _ ↦
    ⟨1, by simp [P, stmt1CounterexampleBLP]⟩
  have hb_int : ∀ j, ∃ k : ℤ, P.b j = (k : ℝ) := fun _ ↦
    ⟨1, by simp [P, stmt1CounterexampleBLP]⟩
  have hsum_abs : ∑ i : Fin 2, |P.c i| < 7 := by
    rw [Fin.sum_univ_two]
    simp [P, stmt1CounterexampleBLP]
    norm_num
  have hsep : P.Separates 7 :=
    P.separates_of_gt_inv_kappa_mul_sum_abs one_pos
      (fun x' hx' ↦ P.penaltySq_ge_one_of_int hA_int hb_int hx') (by simpa using hsum_abs)
  have hfeas : P.IsFeasible ![true, false] := by
    rw [BLP.isFeasible_iff_forall, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [P, stmt1CounterexampleBLP, toBinary_apply]
  have hinfeas : ¬ P.IsFeasible ![false, false] := by
    rw [BLP.isFeasible_iff_forall]
    intro h
    have h0 := h 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    simp [P, stmt1CounterexampleBLP, toBinary_apply] at h0
  have hopt0 : (P.toRPH 7 ∅).groundEnergy = -3 := by
    rw [BLP.rph_empty_groundEnergy, Fin.sum_univ_two]
    simp [P, stmt1CounterexampleBLP]
    norm_num
  have hopt1 : (P.toRPH 7 Finset.univ).groundEnergy = -2 := by
    apply le_antisymm
    · have hle := (P.toRPH 7 Finset.univ).groundEnergy_le ![true, false]
      have hv : (P.toRPH 7 Finset.univ).energy ![true, false] = -2 := by
        rw [stmt1_H1_energy]; simp [toBinary_apply]; norm_num
      linarith
    · obtain ⟨x, hx⟩ := (P.toRPH 7 Finset.univ).exists_groundState
      rw [← hx, stmt1_H1_energy]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] <;> norm_num
  exact ⟨hA_nn, hA_int, hb_int, hsum_abs, hsep,
    ⟨![true, false], BLP.mem_feasibleSet.mpr hfeas⟩,
    ⟨![false, false], BLP.mem_infeasibleSet.mpr hinfeas⟩, hopt0, hopt1⟩

/-- Helper: `p = 1` QAOA at `(π / 2, -π / 4)` prepares the exact ground state `![false, false]`
of `stmt1CounterexampleBLP.toRPH 7 ∅`. -/
private theorem stmt1_H0_qaoa1_exact :
    let H0 := stmt1CounterexampleBLP.toRPH 7 ∅
    expectedEnergy H0 (qaoa1State H0 (Real.pi / 2) (-(Real.pi / 4))) = H0.groundEnergy ∧
    qaoa1OptEnergy H0 = H0.groundEnergy ∧
    ∀ (q : ℕ) (hq : 0 < q),
      expectedMinEnergyShots H0 (qaoa1State H0 (Real.pi / 2) (-(Real.pi / 4))) q hq =
        H0.groundEnergy := by
  intro H0
  have hopt0 : H0.groundEnergy = -3 := statement1_standing_hypotheses_inhabited.2.2.2.2.2.2.2.1
  have hE00 : H0.energy ![false, false] = -3 := by
    rw [stmt1_H0_energy]; simp [toSpin_apply]; norm_num
  have hE10 : H0.energy ![true, false] = -2 := by
    rw [stmt1_H0_energy]; simp [toSpin_apply]; norm_num
  have hE01 : H0.energy ![false, true] = 2 := by
    rw [stmt1_H0_energy]; simp [toSpin_apply]; norm_num
  have hE11 : H0.energy ![true, true] = 3 := by
    rw [stmt1_H0_energy]; simp [toSpin_apply]; norm_num
  have hcos : Complex.cos ((-(Real.pi / 4) : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
  have hsin : Complex.sin ((-(Real.pi / 4) : ℝ) : ℂ) = -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four, Complex.ofReal_neg]
  have hexp00 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-3 : ℝ) : ℂ)) =
      -Complex.I := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-3 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  have hexp10 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ)) = -1 := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hexp01 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) = -1 := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hexp11 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ)) =
      Complex.I := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
    rw [inv_eq_iff_eq_inv]
    simp
  have hsupp : ∀ y : Fin 2 → Bool,
      (qaoa1State H0 (Real.pi / 2) (-(Real.pi / 4))).ofLp y ≠ 0 →
        H0.energy y = H0.groundEnergy := by
    intro y hy
    have hsum :
        (qaoa1State H0 (Real.pi / 2) (-(Real.pi / 4))).ofLp y =
          (mixerMatrix 2 (-(Real.pi / 4)) y ![false, false] * (-Complex.I) +
            mixerMatrix 2 (-(Real.pi / 4)) y ![true, false] * (-1) +
            mixerMatrix 2 (-(Real.pi / 4)) y ![false, true] * (-1) +
            mixerMatrix 2 (-(Real.pi / 4)) y ![true, true] * Complex.I) *
            (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [qaoa1State_ofLp, univ_fin2_bool, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hE00, hE10, hE01, hE11, hexp00, hexp10, hexp01, hexp11]
      ring
    cases hy0 : y 0 <;> cases hy1 : y 1
    · have hy_eq : y = ![false, false] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hy_eq, hE00, hopt0]
    · exfalso; apply hy
      have hy_eq : y = ![false, true] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hsum, hy_eq]
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      ring_nf; simp [Complex.I_sq]
    · exfalso; apply hy
      have hy_eq : y = ![true, false] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hsum, hy_eq]
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      ring_nf; simp [Complex.I_sq]
    · exfalso; apply hy
      have hy_eq : y = ![true, true] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hsum, hy_eq]
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, ↓reduceIte, Bool.true_eq_false]
      ring_nf; simp
  have hexp_eq :
      expectedEnergy H0 (qaoa1State H0 (Real.pi / 2) (-(Real.pi / 4))) = H0.groundEnergy :=
    (expectedEnergy_eq_groundEnergy_iff H0 (norm_qaoa1State H0 _ _)).mpr hsupp
  have hopt_eq : qaoa1OptEnergy H0 = H0.groundEnergy :=
    le_antisymm (hexp_eq ▸ qaoa1OptEnergy_le H0 (Real.pi / 2) (-(Real.pi / 4)))
      (groundEnergy_le_qaoa1OptEnergy H0)
  refine ⟨hexp_eq, hopt_eq, fun q hq ↦ ?_⟩
  exact expectedMinEnergyShots_eq_groundEnergy_of_support H0 (norm_qaoa1State H0 _ _) hsupp q hq

/-- Helper: no `p = 1` QAOA parameter pair `(γ, β)` can prepare the unique ground state
`![true, false]` of `stmt1CounterexampleBLP.toRPH 7 Finset.univ` with probability `1`. -/
private theorem stmt1_H1_qaoa1_strict (γ β : ℝ) :
    let H1 := stmt1CounterexampleBLP.toRPH 7 Finset.univ
    H1.groundEnergy < expectedEnergy H1 (qaoa1State H1 γ β) ∧
      ∃ y : Fin 2 → Bool, (qaoa1State H1 γ β).ofLp y ≠ 0 ∧ H1.groundEnergy < H1.energy y := by
  intro H1
  have hopt1 : H1.groundEnergy = -2 := statement1_standing_hypotheses_inhabited.2.2.2.2.2.2.2.2
  have hE00 : H1.energy ![false, false] = 4 := by
    rw [stmt1_H1_energy]; simp [toBinary_apply]; norm_num
  have hE10 : H1.energy ![true, false] = -2 := by
    rw [stmt1_H1_energy]; simp [toBinary_apply]; norm_num
  have hE01 : H1.energy ![false, true] = 2 := by
    rw [stmt1_H1_energy]; simp [toBinary_apply]; norm_num
  have hE11 : H1.energy ![true, true] = 10 := by
    rw [stmt1_H1_energy]; simp [toBinary_apply]; norm_num
  have huniq : ∀ y : Fin 2 → Bool, H1.energy y = H1.groundEnergy → y = ![true, false] := by
    intro y hy
    rw [hopt1] at hy
    cases h0 : y 0 <;> cases h1 : y 1
    · have hy_eq : y = ![false, false] := by funext i; fin_cases i <;> simp [h0, h1]
      rw [hy_eq, hE00] at hy; norm_num at hy
    · have hy_eq : y = ![false, true] := by funext i; fin_cases i <;> simp [h0, h1]
      rw [hy_eq, hE01] at hy; norm_num at hy
    · funext i; fin_cases i <;> simp [h0, h1]
    · have hy_eq : y = ![true, true] := by funext i; fin_cases i <;> simp [h0, h1]
      rw [hy_eq, hE11] at hy; norm_num at hy
  have hnot_exact : expectedEnergy H1 (qaoa1State H1 γ β) ≠ H1.groundEnergy := by
    intro heq
    have hsupp := (expectedEnergy_eq_groundEnergy_iff H1 (norm_qaoa1State H1 γ β)).mp heq
    have hzero : ∀ y : Fin 2 → Bool, y ≠ ![true, false] → (qaoa1State H1 γ β).ofLp y = 0 := by
      intro y hy
      by_contra hne
      exact hy (huniq y (hsupp y hne))
    have eq00 := qaoa1State_single_support_eq hzero ![false, false]
    have eq10 := qaoa1State_single_support_eq hzero ![true, false]
    have eq11 := qaoa1State_single_support_eq hzero ![true, true]
    rw [hE00] at eq00
    rw [hE10] at eq10
    rw [hE11] at eq11
    have hmix_eq :
        mixerMatrix 2 (-β) ![false, false] ![true, false] =
          mixerMatrix 2 (-β) ![true, true] ![true, false] := by
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      ring
    have hexp_eq :
        Complex.exp (-Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (γ : ℂ) * ((10 : ℝ) : ℂ)) := by
      have hmul :
          Complex.exp (-Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ)) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) =
            Complex.exp (-Complex.I * (γ : ℂ) * ((10 : ℝ) : ℂ)) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [eq00, eq11, hmix_eq]
      exact mul_right_cancel₀ (by norm_num) hmul
    have hexp6 : Complex.exp (-Complex.I * (γ : ℂ) * ((6 : ℝ) : ℂ)) = 1 := by
      have hmul :
          Complex.exp (-Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (γ : ℂ) * ((6 : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ)) * 1 := by
        rw [← Complex.exp_add, mul_one]
        have harg : -Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ) +
            -Complex.I * (γ : ℂ) * ((6 : ℝ) : ℂ) =
            -Complex.I * (γ : ℂ) * ((10 : ℝ) : ℂ) := by push_cast; ring
        rw [harg, hexp_eq]
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
    have hexp00_eq_10 :
        Complex.exp (-Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (γ : ℂ) * ((-2 : ℝ) : ℂ)) := by
      calc
        Complex.exp (-Complex.I * (γ : ℂ) * ((4 : ℝ) : ℂ))
            = Complex.exp (-Complex.I * (γ : ℂ) * ((-2 : ℝ) : ℂ) +
                -Complex.I * (γ : ℂ) * ((6 : ℝ) : ℂ)) := by
              congr 1; push_cast; ring
        _ = Complex.exp (-Complex.I * (γ : ℂ) * ((-2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (γ : ℂ) * ((6 : ℝ) : ℂ)) := Complex.exp_add _ _
        _ = Complex.exp (-Complex.I * (γ : ℂ) * ((-2 : ℝ) : ℂ)) := by rw [hexp6, mul_one]
    have hmix_00_10 :
        mixerMatrix 2 (-β) ![false, false] ![true, false] *
            (qaoa1State H1 γ β).ofLp ![true, false] =
          mixerMatrix 2 (-β) ![true, false] ![true, false] *
            (qaoa1State H1 γ β).ofLp ![true, false] := by
      rw [← eq00, ← eq10, hexp00_eq_10]
    have hω_ne : (qaoa1State H1 γ β).ofLp ![true, false] ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at eq10
      exact mul_ne_zero (Complex.exp_ne_zero _) (by norm_num) eq10
    have hmix_cancel := mul_right_cancel₀ hω_ne hmix_00_10
    simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, mul_neg, neg_neg] at hmix_cancel
    have hcos_ne : Complex.cos (β : ℂ) ≠ 0 := by
      intro hcos0
      have h0 : mixerMatrix 2 (-β) ![true, false] ![true, false] = 0 := by
        simp [mixerMatrix_apply, rxMatrix_apply, Complex.ofReal_neg, Complex.cos_neg, hcos0]
      rw [h0, zero_mul] at eq10
      exact mul_ne_zero (Complex.exp_ne_zero _) (by norm_num) eq10
    have hisin : Complex.I * Complex.sin (β : ℂ) = Complex.cos (β : ℂ) :=
      mul_right_cancel₀ hcos_ne hmix_cancel
    have hre := congrArg Complex.re hisin
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero] at hre
    exact hcos_ne (by rw [← Complex.ofReal_cos, ← hre, Complex.ofReal_zero])
  have hgt : H1.groundEnergy < expectedEnergy H1 (qaoa1State H1 γ β) :=
    lt_of_le_of_ne (groundEnergy_le_expectedEnergy H1 (norm_qaoa1State H1 γ β)) (Ne.symm hnot_exact)
  refine ⟨hgt, ?_⟩
  have hnot_all : ¬ ∀ y : Fin 2 → Bool, (qaoa1State H1 γ β).ofLp y ≠ 0 →
      H1.energy y = H1.groundEnergy :=
    mt (expectedEnergy_eq_groundEnergy_iff H1 (norm_qaoa1State H1 γ β)).mpr hnot_exact
  push Not at hnot_all
  obtain ⟨y, hy_ne, hy_ene⟩ := hnot_all
  exact ⟨y, hy_ne, lt_of_le_of_ne (H1.groundEnergy_le y) (Ne.symm hy_ene)⟩

/-- **Algorithm 1 transition witness for Statement 1**: on `stmt1CounterexampleBLP` (`M = 7`),
measuring `qaoa1State (RPH^{(0)}) (π / 2) (-π / 4)` outputs `![false, false]` with probability `1`;
the resulting `q`-shot sample batch (`q ≥ 1`) gives violation score `ν_0 = 1`, so Algorithm 1
transitions from `I⁽⁰⁾ = ∅` to `I⁽¹⁾ = Finset.univ` (`RPH^{(0)} → RPH^{(1)}`) for every threshold
`t ≤ 1`. -/
theorem statement1_algorithm_step (q : ℕ) (hq : 0 < q) (t : ℝ) (ht : t ≤ 1) :
    Cslib.Quantum.measureProb
        (qaoa1State (stmt1CounterexampleBLP.toRPH 7 ∅) (Real.pi / 2) (-(Real.pi / 4)))
        {![false, false]} = 1 ∧
      stmt1CounterexampleBLP.violationScore
          (⟨fun _ ↦ ![false, false], fun _ ↦ q⟩ : SampleBatch 2 1) 0 = 1 ∧
      nextActiveSet ∅
          (stmt1CounterexampleBLP.violationScore
            (⟨fun _ ↦ ![false, false], fun _ ↦ q⟩ : SampleBatch 2 1)) t =
        Finset.univ := by
  set H0 := stmt1CounterexampleBLP.toRPH 7 ∅
  set ψ := qaoa1State H0 (Real.pi / 2) (-(Real.pi / 4))
  have hnorm : ‖ψ‖ = 1 := norm_qaoa1State H0 _ _
  have hopt0 : H0.groundEnergy = -3 := statement1_standing_hypotheses_inhabited.2.2.2.2.2.2.2.1
  have hexp0 : expectedEnergy H0 ψ = H0.groundEnergy := stmt1_H0_qaoa1_exact.1
  have hsupp := (expectedEnergy_eq_groundEnergy_iff H0 hnorm).mp hexp0
  have hzero : ∀ y : Fin 2 → Bool, y ≠ ![false, false] → ψ.ofLp y = 0 := by
    intro y hy
    by_contra hne
    have hgy := hsupp y hne
    rw [hopt0, stmt1_H0_energy] at hgy
    cases h0 : y 0 <;> cases h1 : y 1
    · exact hy (by funext i; fin_cases i <;> simp [h0, h1])
    · simp [h0, h1] at hgy; norm_num at hgy
    · simp [h0, h1] at hgy; norm_num at hgy
    · simp [h0, h1] at hgy; norm_num at hgy
  have hprob : Cslib.Quantum.measureProb ψ {![false, false]} = 1 := by
    have huniv := Cslib.Quantum.measureProb_univ ψ
    rw [hnorm, one_pow] at huniv
    rw [← huniv, Cslib.Quantum.measureProb, Cslib.Quantum.measureProb, Finset.sum_singleton]
    symm
    refine Finset.sum_eq_single ![false, false] ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
    intro y _ hy
    rw [hzero y hy, norm_zero, zero_pow two_ne_zero]
  have hviol : (stmt1CounterexampleBLP.A *ᵥ toBinary ![false, false]) 0 ≠
      stmt1CounterexampleBLP.b 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [stmt1CounterexampleBLP, toBinary_apply]
  have hscore : stmt1CounterexampleBLP.violationScore
      (⟨fun _ ↦ ![false, false], fun _ ↦ q⟩ : SampleBatch 2 1) 0 = 1 := by
    have htot : 0 < (⟨fun _ ↦ ![false, false], fun _ ↦ q⟩ : SampleBatch 2 1).totalSamples := by
      simpa [SampleBatch.totalSamples_eq_sum] using hq
    exact stmt1CounterexampleBLP.violationScore_eq_one_of_forall_violated _ htot 0 (fun _ ↦ hviol)
  refine ⟨hprob, hscore, ?_⟩
  ext j
  fin_cases j
  simp [mem_nextActiveSet, hscore, ht]

/-- **Refutation of Appendix D, Statement 1** (`main.tex:587-592`): on the concrete
nonnegative 0-1 integer BLP `stmt1CounterexampleBLP` (`min {x₁ + 5 x₂ | x₁ + x₂ = 1}`) with
strict big-`M = 7`, standard `p = 1` QAOA achieves ratio `1` on `RPH^{(0)}` (`OPT = -3 < 0`)
and strictly smaller ratio `< 1` on `RPH^{(1)}` (`OPT = -2 < 0`), refuting
`A(RPH^{(0)}) / OPT(RPH^{(0)}) ≤ A(RPH^{(1)}) / OPT(RPH^{(1)})` both for optimal expected
energy and for `q`-shot least measured energy at every parameter pair `(γ, β)` and every `q ≥ 1`. -/
theorem statement1_refuted_qaoa1 :
    qaoa1OptEnergy (stmt1CounterexampleBLP.toRPH 7 ∅) /
        (stmt1CounterexampleBLP.toRPH 7 ∅).groundEnergy = 1 ∧
    qaoa1OptEnergy (stmt1CounterexampleBLP.toRPH 7 Finset.univ) /
        (stmt1CounterexampleBLP.toRPH 7 Finset.univ).groundEnergy <
      qaoa1OptEnergy (stmt1CounterexampleBLP.toRPH 7 ∅) /
        (stmt1CounterexampleBLP.toRPH 7 ∅).groundEnergy ∧
    ∀ (γ β : ℝ) (q : ℕ) (hq : 0 < q),
      expectedMinEnergyShots (stmt1CounterexampleBLP.toRPH 7 Finset.univ)
          (qaoa1State (stmt1CounterexampleBLP.toRPH 7 Finset.univ) γ β) q hq /
          (stmt1CounterexampleBLP.toRPH 7 Finset.univ).groundEnergy <
        expectedMinEnergyShots (stmt1CounterexampleBLP.toRPH 7 ∅)
          (qaoa1State (stmt1CounterexampleBLP.toRPH 7 ∅) (Real.pi / 2) (-(Real.pi / 4))) q hq /
          (stmt1CounterexampleBLP.toRPH 7 ∅).groundEnergy := by
  let P := stmt1CounterexampleBLP
  let H0 := P.toRPH 7 ∅
  let H1 := P.toRPH 7 Finset.univ
  have hopt0 : H0.groundEnergy = -3 := statement1_standing_hypotheses_inhabited.2.2.2.2.2.2.2.1
  have hopt1 : H1.groundEnergy = -2 := statement1_standing_hypotheses_inhabited.2.2.2.2.2.2.2.2
  have ⟨_, hq0_opt, hq0_shots⟩ := stmt1_H0_qaoa1_exact
  have hratio0 : qaoa1OptEnergy H0 / H0.groundEnergy = 1 := by
    rw [hq0_opt, hopt0]; norm_num
  have hint1 : ∀ x : Fin 2 → Bool, ∃ k : ℤ, H1.energy x = (k : ℝ) := by
    intro x
    rw [stmt1_H1_energy]
    cases h0 : x 0 <;> cases h1 : x 1
    · exact ⟨4, by simp [h0, h1]; norm_num⟩
    · exact ⟨2, by simp [h0, h1]; norm_num⟩
    · exact ⟨-2, by simp [h0, h1]; norm_num⟩
    · exact ⟨10, by simp [h0, h1]; norm_num⟩
  have hlt_opt1 : H1.groundEnergy < qaoa1OptEnergy H1 :=
    groundEnergy_lt_qaoa1OptEnergy_of_int_energies H1 hint1 fun γ β ↦ (stmt1_H1_qaoa1_strict γ β).1
  have hratio1_lt : qaoa1OptEnergy H1 / H1.groundEnergy < 1 := by
    rw [hopt1] at hlt_opt1 ⊢
    linarith
  refine ⟨hratio0, by linarith, fun γ β q hq ↦ ?_⟩
  obtain ⟨_, y, hy_amp, hy_gt⟩ := stmt1_H1_qaoa1_strict γ β
  have hshots1 : H1.groundEnergy < expectedMinEnergyShots H1 (qaoa1State H1 γ β) q hq :=
    groundEnergy_lt_expectedMinEnergyShots_of_nonGround H1 (norm_qaoa1State H1 γ β)
      hy_amp hy_gt q hq
  rw [hq0_shots q hq, hopt0, hopt1]
  rw [hopt1] at hshots1
  linarith

/-- **Negated universal disproof of Appendix D, Statement 1** (`main.tex:587-592`): it is false
that for every nonnegative integer BLP `P` with strict big-`M` separation and nonempty feasible
and infeasible sets, standard `p = 1` QAOA satisfies
`A(RPH^{(0)}) / OPT(RPH^{(0)}) ≤ A(RPH^{(1)}) / OPT(RPH^{(1)})`. -/
theorem not_statement1_universal_qaoa1 :
    ¬ (∀ (P : BLP 1 2) (M : ℝ),
        (∀ j i, 0 ≤ P.A j i) →
        (∀ j i, ∃ k : ℤ, P.A j i = (k : ℝ)) →
        (∀ j, ∃ k : ℤ, P.b j = (k : ℝ)) →
        P.Separates M →
        P.feasibleSet.Nonempty →
        P.infeasibleSet.Nonempty →
        qaoa1OptEnergy (P.toRPH M ∅) / (P.toRPH M ∅).groundEnergy ≤
          qaoa1OptEnergy (P.toRPH M Finset.univ) / (P.toRPH M Finset.univ).groundEnergy) := by
  intro hall
  have hst := statement1_standing_hypotheses_inhabited
  have hle := hall stmt1CounterexampleBLP 7 hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.2.1
    hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.1
  linarith [statement1_refuted_qaoa1.2.1]

/-- Second counterexample BLP `P₂` (disproving even the reversed / relative-error version of
Statement 1): `min {x₁ + 3 x₂ | x₁ + 2 x₂ = 0, x ∈ {0, 1}²}` with `M = 10`. -/
def stmt1ReversedCounterexampleBLP : BLP 1 2 where
  c := ![1, 3]
  A := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 2
  b := fun _ ↦ 0

/-- **Disproof of even the reversed / relative-error version of Statement 1**: on the nonnegative
integer BLP `min {x₁ + 3 x₂ | x₁ + 2 x₂ = 0}` with strict big-`M = 10`, `p = 1` QAOA is strictly
suboptimal on `RPH^{(0)}` (which has `0` two-body couplings) yet `100%` exact on `RPH^{(1)}`
(which has `1` two-body coupling). Thus neither direction of Statement 1 holds universally. -/
theorem statement1_reversed_refuted_qaoa1 :
    stmt1ReversedCounterexampleBLP.Separates 10 ∧
    aboveDiagNonzeroCount (stmt1ReversedCounterexampleBLP.toRPH 10 ∅).J = 0 ∧
    aboveDiagNonzeroCount (stmt1ReversedCounterexampleBLP.toRPH 10 Finset.univ).J = 1 ∧
    (stmt1ReversedCounterexampleBLP.toRPH 10 ∅).groundEnergy <
      qaoa1OptEnergy (stmt1ReversedCounterexampleBLP.toRPH 10 ∅) ∧
    qaoa1OptEnergy (stmt1ReversedCounterexampleBLP.toRPH 10 Finset.univ) =
      (stmt1ReversedCounterexampleBLP.toRPH 10 Finset.univ).groundEnergy ∧
    |qaoa1OptEnergy (stmt1ReversedCounterexampleBLP.toRPH 10 Finset.univ) /
        (stmt1ReversedCounterexampleBLP.toRPH 10 Finset.univ).groundEnergy - 1| <
      |qaoa1OptEnergy (stmt1ReversedCounterexampleBLP.toRPH 10 ∅) /
        (stmt1ReversedCounterexampleBLP.toRPH 10 ∅).groundEnergy - 1| := by
  let P := stmt1ReversedCounterexampleBLP
  let H0 := P.toRPH 10 ∅
  let H1 := P.toRPH 10 Finset.univ
  have hA_int : ∀ j i, ∃ k : ℤ, P.A j i = (k : ℝ) := fun _ i ↦ by
    fin_cases i
    · exact ⟨1, by simp [P, stmt1ReversedCounterexampleBLP]⟩
    · exact ⟨2, by simp [P, stmt1ReversedCounterexampleBLP]⟩
  have hb_int : ∀ j, ∃ k : ℤ, P.b j = (k : ℝ) := fun _ ↦
    ⟨0, by simp [P, stmt1ReversedCounterexampleBLP]⟩
  have hsep : P.Separates 10 :=
    P.separates_of_gt_inv_kappa_mul_sum_abs one_pos
      (fun x' hx' ↦ P.penaltySq_ge_one_of_int hA_int hb_int hx')
      (by rw [Fin.sum_univ_two]; simp [P, stmt1ReversedCounterexampleBLP]; norm_num)
  have hnz0 : aboveDiagNonzeroCount H0.J = 0 := by
    rw [show H0.J = 0 from P.rph_empty_J 10, aboveDiagNonzeroCount_zero]
  have hnz1 : aboveDiagNonzeroCount H1.J = 1 := by
    rw [aboveDiagNonzeroCount_fin2]
    have h01 : H1.J 0 1 ≠ 0 := by
      rw [show H1 = P.toRPH 10 Finset.univ from rfl, P.toRPH_J_apply]
      simp [P, stmt1ReversedCounterexampleBLP]
    simp [h01]
  have hH0_energy (x : Fin 2 → Bool) :
      H0.energy x = (1 / 2 : ℝ) * (toSpin x 0 + 3 * toSpin x 1) := by
    rw [BLP.rph_empty_energy, dotProduct, Fin.sum_univ_two]
    simp [P, stmt1ReversedCounterexampleBLP]
  have hopt0 : H0.groundEnergy = -2 := by
    rw [BLP.rph_empty_groundEnergy, Fin.sum_univ_two]
    simp [P, stmt1ReversedCounterexampleBLP]
    norm_num
  have hE0_00 : H0.energy ![false, false] = -2 := by
    rw [hH0_energy]; simp [toSpin_apply]; norm_num
  have hE0_10 : H0.energy ![true, false] = -1 := by
    rw [hH0_energy]; simp [toSpin_apply]; norm_num
  have hE0_01 : H0.energy ![false, true] = 1 := by
    rw [hH0_energy]; simp [toSpin_apply]; norm_num
  have hE0_11 : H0.energy ![true, true] = 2 := by
    rw [hH0_energy]; simp [toSpin_apply]; norm_num
  have hint0 : ∀ x : Fin 2 → Bool, ∃ k : ℤ, H0.energy x = (k : ℝ) := by
    intro x
    cases h0 : x 0 <;> cases h1 : x 1
    · have : x = ![false, false] := by funext i; fin_cases i <;> simp [h0, h1]
      exact ⟨-2, by rw [this, hE0_00]; norm_num⟩
    · have : x = ![false, true] := by funext i; fin_cases i <;> simp [h0, h1]
      exact ⟨1, by rw [this, hE0_01]; norm_num⟩
    · have : x = ![true, false] := by funext i; fin_cases i <;> simp [h0, h1]
      exact ⟨-1, by rw [this, hE0_10]; norm_num⟩
    · have : x = ![true, true] := by funext i; fin_cases i <;> simp [h0, h1]
      exact ⟨2, by rw [this, hE0_11]; norm_num⟩
  have hH0_strict : ∀ γ β : ℝ, H0.groundEnergy < expectedEnergy H0 (qaoa1State H0 γ β) := by
    intro γ β
    refine lt_of_le_of_ne (groundEnergy_le_expectedEnergy H0 (norm_qaoa1State H0 γ β)) (Ne.symm ?_)
    intro heq
    have hsupp := (expectedEnergy_eq_groundEnergy_iff H0 (norm_qaoa1State H0 γ β)).mp heq
    have hzero : ∀ y : Fin 2 → Bool, y ≠ ![false, false] → (qaoa1State H0 γ β).ofLp y = 0 := by
      intro y hy
      by_contra hne
      have hgy := hsupp y hne
      rw [hopt0] at hgy
      cases h0 : y 0 <;> cases h1 : y 1
      · exact hy (by funext i; fin_cases i <;> simp [h0, h1])
      · have : y = ![false, true] := by funext i; fin_cases i <;> simp [h0, h1]
        rw [this, hE0_01] at hgy; norm_num at hgy
      · have : y = ![true, false] := by funext i; fin_cases i <;> simp [h0, h1]
        rw [this, hE0_10] at hgy; norm_num at hgy
      · have : y = ![true, true] := by funext i; fin_cases i <;> simp [h0, h1]
        rw [this, hE0_11] at hgy; norm_num at hgy
    have eq00 := qaoa1State_single_support_eq hzero ![false, false]
    have eq10 := qaoa1State_single_support_eq hzero ![true, false]
    have eq01 := qaoa1State_single_support_eq hzero ![false, true]
    rw [hE0_00] at eq00
    rw [hE0_10] at eq10
    rw [hE0_01] at eq01
    have hmix_eq :
        mixerMatrix 2 (-β) ![true, false] ![false, false] =
          mixerMatrix 2 (-β) ![false, true] ![false, false] := by
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Bool.true_eq_false, ↓reduceIte]
      ring
    have hexp_eq :
        Complex.exp (-Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (γ : ℂ) * ((1 : ℝ) : ℂ)) := by
      have hmul :
          Complex.exp (-Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ)) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) =
            Complex.exp (-Complex.I * (γ : ℂ) * ((1 : ℝ) : ℂ)) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [eq10, eq01, hmix_eq]
      exact mul_right_cancel₀ (by norm_num) hmul
    have hexp2 : (Complex.exp (-Complex.I * (γ : ℂ))) ^ 2 = 1 := by
      have hmul :
          Complex.exp (-Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (γ : ℂ))) ^ 2 =
            Complex.exp (-Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ)) * 1 := by
        rw [sq, ← Complex.exp_add, ← Complex.exp_add, mul_one]
        have harg : -Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ) +
            (-Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ)) =
            -Complex.I * (γ : ℂ) * ((1 : ℝ) : ℂ) := by push_cast; ring
        rw [harg, hexp_eq]
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
    have hpm : Complex.exp (-Complex.I * (γ : ℂ)) = 1 ∨
        Complex.exp (-Complex.I * (γ : ℂ)) = -1 := sq_eq_one_iff.mp hexp2
    have hω_ne : (qaoa1State H0 γ β).ofLp ![false, false] ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at eq00
      exact mul_ne_zero (Complex.exp_ne_zero _) (by norm_num) eq00
    have hcos_ne : Complex.cos (β : ℂ) ≠ 0 := by
      intro hcos0
      have h0 : mixerMatrix 2 (-β) ![false, false] ![false, false] = 0 := by
        simp [mixerMatrix_apply, rxMatrix_apply, Complex.ofReal_neg, Complex.cos_neg, hcos0]
      rw [h0, zero_mul] at eq00
      exact mul_ne_zero (Complex.exp_ne_zero _) (by norm_num) eq00
    have hrel :
        Complex.exp (-Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (γ : ℂ) * ((-2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (γ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hmix_rel :
        mixerMatrix 2 (-β) ![true, false] ![false, false] =
          mixerMatrix 2 (-β) ![false, false] ![false, false] *
            Complex.exp (-Complex.I * (γ : ℂ)) := by
      have hmul :
          mixerMatrix 2 (-β) ![true, false] ![false, false] *
              (qaoa1State H0 γ β).ofLp ![false, false] =
            (mixerMatrix 2 (-β) ![false, false] ![false, false] *
              Complex.exp (-Complex.I * (γ : ℂ))) *
              (qaoa1State H0 γ β).ofLp ![false, false] := by
        calc
          mixerMatrix 2 (-β) ![true, false] ![false, false] *
              (qaoa1State H0 γ β).ofLp ![false, false]
              = Complex.exp (-Complex.I * (γ : ℂ) * ((-1 : ℝ) : ℂ)) *
                  (((2 : ℝ)⁻¹ : ℝ) : ℂ) := eq10.symm
          _ = (Complex.exp (-Complex.I * (γ : ℂ) * ((-2 : ℝ) : ℂ)) *
                  (((2 : ℝ)⁻¹ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (γ : ℂ)) := by
                rw [hrel]; ring
          _ = (mixerMatrix 2 (-β) ![false, false] ![false, false] *
                  (qaoa1State H0 γ β).ofLp ![false, false]) *
                Complex.exp (-Complex.I * (γ : ℂ)) := by rw [eq00]
          _ = (mixerMatrix 2 (-β) ![false, false] ![false, false] *
                  Complex.exp (-Complex.I * (γ : ℂ))) *
                (qaoa1State H0 γ β).ofLp ![false, false] := by ring
      exact mul_right_cancel₀ hω_ne hmul
    simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Bool.true_eq_false, ↓reduceIte, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, mul_neg, neg_neg] at hmix_rel
    rcases hpm with h1 | hm1
    · rw [h1, mul_one] at hmix_rel
      have hisin : Complex.I * Complex.sin (β : ℂ) = Complex.cos (β : ℂ) :=
        mul_right_cancel₀ hcos_ne hmix_rel
      have hre := congrArg Complex.re hisin
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero] at hre
      exact hcos_ne (by rw [← Complex.ofReal_cos, ← hre, Complex.ofReal_zero])
    · rw [hm1] at hmix_rel
      have hisin : Complex.I * Complex.sin (β : ℂ) = -Complex.cos (β : ℂ) := by
        have h' : (Complex.I * Complex.sin (β : ℂ)) * Complex.cos (β : ℂ) =
            (-Complex.cos (β : ℂ)) * Complex.cos (β : ℂ) := by
          linear_combination hmix_rel
        exact mul_right_cancel₀ hcos_ne h'
      have hre := congrArg Complex.re hisin
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, zero_mul, one_mul,
        sub_zero] at hre
      exact hcos_ne (by rw [← Complex.ofReal_cos]; simp [neg_eq_zero.mp hre.symm])
  have hlt0 : H0.groundEnergy < qaoa1OptEnergy H0 :=
    groundEnergy_lt_qaoa1OptEnergy_of_int_energies H0 hint0 hH0_strict
  have hH1_energy (x : Fin 2 → Bool) :
      H1.energy x =
        (toBinary x 0 + 3 * toBinary x 1 + 10 * (toBinary x 0 + 2 * toBinary x 1) ^ 2) -
          (49 / 2 : ℝ) := by
    have hconv := P.rqpEval_eq_rph_energy_add_const 10 Finset.univ x
    have hrqp : P.rqpEval 10 Finset.univ x =
        toBinary x 0 + 3 * toBinary x 1 + 10 * (toBinary x 0 + 2 * toBinary x 1) ^ 2 := by
      rw [BLP.rqpEval_eq, BLP.relaxed_univ, BLP.objective_eq_sum, BLP.penaltySq_eq_sum_sq,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp [P, stmt1ReversedCounterexampleBLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hconst : P.rphConst 10 Finset.univ = (49 / 2 : ℝ) := by
      rw [BLP.rphConst_eq]
      simp [P, stmt1ReversedCounterexampleBLP, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_two]
      norm_num
    linarith
  have hE1_00 : H1.energy ![false, false] = -(49 / 2 : ℝ) := by
    rw [hH1_energy]; simp [toBinary_apply]
  have hE1_10 : H1.energy ![true, false] = -(27 / 2 : ℝ) := by
    rw [hH1_energy]; simp [toBinary_apply]; norm_num
  have hE1_01 : H1.energy ![false, true] = (37 / 2 : ℝ) := by
    rw [hH1_energy]; simp [toBinary_apply]; norm_num
  have hE1_11 : H1.energy ![true, true] = (139 / 2 : ℝ) := by
    rw [hH1_energy]; simp [toBinary_apply]; norm_num
  have hopt1 : H1.groundEnergy = -(49 / 2 : ℝ) := by
    apply le_antisymm
    · exact hE1_00 ▸ H1.groundEnergy_le ![false, false]
    · obtain ⟨x, hx⟩ := H1.exists_groundState
      rw [← hx, hH1_energy]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] <;> norm_num
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  let ζ : ℂ := Complex.exp ((Real.pi : ℂ) / 4 * Complex.I)
  have hexp1_00 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-(49 / 2) : ℝ) : ℂ)) =
      ζ := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-(49 / 2) : ℝ) : ℂ) =
        (Real.pi : ℂ) / 4 * Complex.I + ((6 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp1_10 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-(27 / 2) : ℝ) : ℂ)) =
      ζ * Complex.I := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-(27 / 2) : ℝ) : ℂ) =
        (Real.pi : ℂ) / 4 * Complex.I + (Real.pi : ℂ) / 2 * Complex.I +
          ((3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_div_two_mul_I, mul_one]
  have hexp1_01 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((37 / 2 : ℝ) : ℂ)) =
      ζ * Complex.I := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((37 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 4 * Complex.I + (Real.pi : ℂ) / 2 * Complex.I +
          ((-5 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_div_two_mul_I, mul_one]
  have hexp1_11 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((139 / 2 : ℝ) : ℂ)) =
      -ζ := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((139 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 4 * Complex.I + (Real.pi : ℂ) * Complex.I +
          ((-18 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    ring
  have hsupp1 : ∀ y : Fin 2 → Bool,
      (qaoa1State H1 (Real.pi / 2) (Real.pi / 4)).ofLp y ≠ 0 → H1.energy y = H1.groundEnergy := by
    intro y hy
    have hsum :
        (qaoa1State H1 (Real.pi / 2) (Real.pi / 4)).ofLp y =
          (mixerMatrix 2 (Real.pi / 4) y ![false, false] * ζ +
            mixerMatrix 2 (Real.pi / 4) y ![true, false] * (ζ * Complex.I) +
            mixerMatrix 2 (Real.pi / 4) y ![false, true] * (ζ * Complex.I) +
            mixerMatrix 2 (Real.pi / 4) y ![true, true] * (-ζ)) *
            (((Real.sqrt (2 ^ 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [qaoa1State_ofLp, univ_fin2_bool, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hE1_00, hE1_10, hE1_01, hE1_11, hexp1_00, hexp1_10, hexp1_01, hexp1_11]
      ring
    cases hy0 : y 0 <;> cases hy1 : y 1
    · have hy_eq : y = ![false, false] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hy_eq, hE1_00, hopt1]
    · exfalso; apply hy
      have hy_eq : y = ![false, true] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hsum, hy_eq]
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      ring_nf; simp
    · exfalso; apply hy
      have hy_eq : y = ![true, false] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hsum, hy_eq]
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      ring_nf; simp
    · exfalso; apply hy
      have hy_eq : y = ![true, true] := by funext i; fin_cases i <;> simp [hy0, hy1]
      rw [hsum, hy_eq]
      simp only [mixerMatrix_apply, Fin.prod_univ_two, rxMatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hcos, hsin, ↓reduceIte, Bool.true_eq_false]
      ring_nf; simp [Complex.I_sq]
  have hexp1_eq :
      expectedEnergy H1 (qaoa1State H1 (Real.pi / 2) (Real.pi / 4)) = H1.groundEnergy :=
    (expectedEnergy_eq_groundEnergy_iff H1 (norm_qaoa1State H1 _ _)).mpr hsupp1
  have hq1_opt : qaoa1OptEnergy H1 = H1.groundEnergy :=
    le_antisymm (hexp1_eq ▸ qaoa1OptEnergy_le H1 (Real.pi / 2) (Real.pi / 4))
      (groundEnergy_le_qaoa1OptEnergy H1)
  refine ⟨hsep, hnz0, hnz1, hlt0, hq1_opt, ?_⟩
  rw [hq1_opt, hopt1, hopt0]
  rw [hopt0] at hlt0
  have h0_ne : qaoa1OptEnergy H0 / (-2 : ℝ) - 1 ≠ 0 := by
    intro h0
    linarith
  have habs_pos : 0 < |qaoa1OptEnergy H0 / (-2 : ℝ) - 1| := abs_pos.mpr h0_ne
  have h1_zero : |-(49 / 2 : ℝ) / -(49 / 2 : ℝ) - 1| = 0 := by norm_num
  rw [h1_zero]
  exact habs_pos

/-- **Negated universal disproof of the reversed / relative-error version of Statement 1**: it
is false that for every nonnegative integer BLP `P` with strict big-`M` separation, `p = 1` QAOA
always achieves smaller or equal relative error on `RPH^{(0)}` than on `RPH^{(1)}`. -/
theorem not_statement1_reversed_universal_qaoa1 :
    ¬ (∀ (P : BLP 1 2) (M : ℝ),
        (∀ j i, 0 ≤ P.A j i) →
        P.Separates M →
        |qaoa1OptEnergy (P.toRPH M ∅) / (P.toRPH M ∅).groundEnergy - 1| ≤
          |qaoa1OptEnergy (P.toRPH M Finset.univ) /
              (P.toRPH M Finset.univ).groundEnergy - 1|) := by
  intro hall
  have hnn : ∀ j i, 0 ≤ stmt1ReversedCounterexampleBLP.A j i := fun _ i ↦ by
    fin_cases i <;> simp [stmt1ReversedCounterexampleBLP]
  have hrev := statement1_reversed_refuted_qaoa1
  have hle := hall stmt1ReversedCounterexampleBLP 10 hnn hrev.1
  linarith [hrev.2.2.2.2.2]

end Papers.arxiv_2503_21222
