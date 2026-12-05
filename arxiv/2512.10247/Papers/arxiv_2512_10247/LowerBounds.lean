module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM
public import Papers.arxiv_2512_10247.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower Bounds for Catalytic Ground State Tomography (`arXiv:2512.10247`, Section 5)

This module formalizes Section 5 ("Lower bounds") of Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`):

## Main definitions

* `pauliX`, `pauliY`: single-qubit Pauli `X` and `Y` matrices on `Bool`.
* `singleQubitHam`, `singleQubitGroundState`: the `Δ`-gapped single-qubit family
  `H(θ) = -Δ (cos θ X + sin θ Y)` and ground state `|ψ₀(θ)⟩ = (|0⟩ + e^{iθ} |1⟩) / √2`.
* `controlledTimeEvolution`, `HamEvolStep`, `HamEvolAlgorithm`: adaptive black-box quantum query
  algorithms with controlled forwards/backwards Hamiltonian evolution `∑_k |k⟩⟨k| ⊗ e^{i H t_k}`,
  arbitrary intermediate unitaries, and a final POVM measurement.

## Main results

* `isGappedGroundState_singleQubitHam`: `singleQubitHam Δ θ` is `Δ`-gapped with ground state
  `singleQubitGroundState θ`.
* `lowerbound_hamiltonian_evolution_time`: Fact `fact:lowerbound_ham` (Section 5.1, lines 525–530):
  any adaptive black-box algorithm learning `⟨ψ₀|A|ψ₀⟩` to precision `ε` with constant confidence
  `p > 1/2` from one copy of `|ψ₀⟩` and controlled Hamiltonian evolution uses total evolution
  time at least `(2p - 1) / (8 Δ ε)` (and `1 / (24 Δ ε)` at `p = 2/3`).
* `local_decay_correlation`: Lemma `lem:local_decay_correlation` (Section 5.2, lines 537–558):
  quasi-local asymmetric filtering `‖[B, Â_f]‖ ≤ η` implies ground-state correlation decay
  `|⟨ψ₀|BA|ψ₀⟩ - ⟨ψ₀|B|ψ₀⟩⟨ψ₀|A|ψ₀⟩| ≤ η` (generalized without unnecessary norm/Hermiticity
  bounds on `A, B`).
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator
open Matrix MeasureTheory

section SingleQubitFamily

/-- Single-qubit Pauli `X` matrix indexed by `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- Single-qubit Pauli `Y` matrix indexed by `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Pauli `X` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [pauliX]

/-- Pauli `Y` is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [pauliY]

/-- Pauli `Y` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_pauliY.eq]
  ext i j
  cases i <;> cases j <;> simp [pauliY, Matrix.mul_apply]

/-- Pauli `Y` has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_pauliY_le_one : ‖pauliY‖ ≤ 1 :=
  l2_opNorm_unitary_le_one pauliY_mem_unitaryGroup

/-- Single-qubit `Δ`-gapped Hamiltonian `H(θ) = -Δ (cos θ X + sin θ Y)` (Section 5.1). -/
noncomputable def singleQubitHam (Δ θ : ℝ) : Matrix Bool Bool ℂ :=
  (-(Δ : ℂ)) • ((Real.cos θ : ℂ) • pauliX + (Real.sin θ : ℂ) • pauliY)

/-- Explicit entries of `singleQubitHam Δ θ`. -/
theorem singleQubitHam_apply (Δ θ : ℝ) (i j : Bool) :
    singleQubitHam Δ θ i j = match i, j with
      | false, true => -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
      | true, false => -(Δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      | _, _ => 0 := by
  cases i <;> cases j
  · simp [singleQubitHam, pauliX, pauliY]
  · simp only [singleQubitHam, Matrix.smul_apply, Matrix.add_apply, pauliX, pauliY,
      Matrix.of_apply, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, smul_eq_mul,
      mul_one]
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  · simp only [singleQubitHam, Matrix.smul_apply, Matrix.add_apply, pauliX, pauliY,
      Matrix.of_apply, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, smul_eq_mul,
      mul_one]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    push_cast
    ring
  · simp [singleQubitHam, pauliX, pauliY]

/-- `singleQubitHam Δ θ` is Hermitian. -/
theorem isHermitian_singleQubitHam (Δ θ : ℝ) : (singleQubitHam Δ θ).IsHermitian := by
  ext i j
  cases i <;> cases j <;>
    simp [singleQubitHam_apply, Matrix.conjTranspose_apply, ← Complex.exp_conj]

/-- Ground state `|ψ₀(θ)⟩ = (|0⟩ + e^{iθ} |1⟩) / √2` of `singleQubitHam Δ θ` (Section 5.1). -/
noncomputable def singleQubitGroundState (θ : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b : Bool ↦
    match b with
    | false => ((Real.sqrt 2)⁻¹ : ℂ)
    | true => ((Real.sqrt 2)⁻¹ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- The single-qubit ground state is normalized (`‖ψ₀(θ)‖ = 1`). -/
theorem norm_singleQubitGroundState (θ : ℝ) : ‖singleQubitGroundState θ‖ = 1 := by
  have hsq : ‖singleQubitGroundState θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, singleQubitGroundState, WithLp.ofLp_toLp, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  nlinarith [norm_nonneg (singleQubitGroundState θ)]

/-- `singleQubitHam Δ θ` is `Δ`-gapped with ground state `singleQubitGroundState θ`. -/
theorem isGappedGroundState_singleQubitHam {Δ : ℝ} (hΔ : 0 ≤ Δ) (θ : ℝ) :
    IsGappedGroundState (singleQubitHam Δ θ) (singleQubitGroundState θ) Δ := by
  refine ⟨isHermitian_singleQubitHam Δ θ, norm_singleQubitGroundState θ, hΔ, -Δ, ?_, ?_⟩
  · ext b
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      singleQubitHam_apply, singleQubitGroundState, PiLp.smul_apply, smul_eq_mul]
    cases b
    · simp only [zero_mul, add_zero, Complex.ofReal_neg]
      have hprod : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        simp
      calc
        -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ)))
          = -(Δ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ *
              (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
        _ = -(Δ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by rw [hprod, mul_one]
    · simp only [zero_mul, zero_add, Complex.ofReal_neg]
      ring
  · intro v hv
    have horth : v.ofLp true = -Complex.exp (Complex.I * (θ : ℂ)) * v.ofLp false := by
      have h1 : inner ℂ (singleQubitGroundState θ) v = 0 := hv
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool,
        singleQubitGroundState, Pi.star_apply, Complex.star_def, map_mul, map_inv₀,
        Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I] at h1
      have hrt : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
      have h2 : v.ofLp true * Complex.exp (-Complex.I * (θ : ℂ)) + v.ofLp false = 0 := by
        apply mul_left_cancel₀ hrt
        linear_combination h1
      have h3 : v.ofLp true * Complex.exp (-Complex.I * (θ : ℂ)) = -v.ofLp false :=
        eq_neg_of_add_eq_zero_left h2
      have hmul := congrArg (· * Complex.exp (Complex.I * (θ : ℂ))) h3
      have hcancel : Complex.exp (-Complex.I * (θ : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [mul_assoc, hcancel, mul_one] at hmul
      rw [hmul]
      ring
    have hv_eig : (singleQubitHam Δ θ).toEuclideanLin v = (Δ : ℂ) • v := by
      ext b
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Fintype.sum_bool, singleQubitHam_apply, PiLp.smul_apply, smul_eq_mul]
      cases b
      · rw [horth]
        have hcancel : Complex.exp (-Complex.I * (θ : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        calc
          -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
              (-Complex.exp (Complex.I * (θ : ℂ)) * v.ofLp false) + 0 * v.ofLp false
            = (Δ : ℂ) * v.ofLp false *
                (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
          _ = (Δ : ℂ) * v.ofLp false := by rw [hcancel, mul_one]
      · rw [horth]
        ring
    have hinner : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hv_eig, inner_smul_right, hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖v‖]

/-- Ground-state expectation of Pauli `Y` on `singleQubitGroundState θ` is `sin θ`. -/
theorem expectationRe_pauliY_singleQubit (θ : ℝ) :
    expectationRe pauliY (singleQubitGroundState θ) = Real.sin θ := by
  have hexp : expectation pauliY (singleQubitGroundState θ) = (Real.sin θ : ℂ) := by
    rw [expectation_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, singleQubitGroundState,
      WithLp.ofLp_toLp, pauliY, Matrix.of_apply, Pi.star_apply, Complex.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsin : (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
        (2 * Complex.I) = (Real.sin θ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have he1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      have he2 : -Complex.I * (θ : ℂ) = -((θ : ℂ) * Complex.I) := by ring
      rw [he1, he2]
      field_simp [Complex.I_ne_zero]
      ring_nf
      simp
      ring
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-Complex.I * (θ : ℂ)) *
          (0 * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ))) +
            Complex.I * (Real.sqrt 2 : ℂ)⁻¹) +
        (Real.sqrt 2 : ℂ)⁻¹ *
          (-Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ))) +
            0 * (Real.sqrt 2 : ℂ)⁻¹)
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.I * (Complex.exp (-Complex.I * (θ : ℂ)) -
              Complex.exp (Complex.I * (θ : ℂ)))) := by ring
      _ = (2 : ℂ)⁻¹ * (Complex.I * (Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ)))) := by rw [hsq]
      _ = (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
            (2 * Complex.I) := by
          field_simp [Complex.I_ne_zero]
          ring_nf
          simp
      _ = (Real.sin θ : ℂ) := hsin
  exact expectationRe_eq_of_expectation_eq hexp

/-- Elementary bound `‖1 - e^{i θ}‖ ≤ |θ|`. -/
theorem norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      (Complex.exp (Complex.I * (s : ℂ)) * Complex.I) s := fun s ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I s := by
      simpa using h0.const_mul Complex.I
    simpa using h1.cexp
  have hftc : ∫ s in (0 : ℝ)..θ, Complex.exp (Complex.I * (s : ℂ)) * Complex.I =
      Complex.exp (Complex.I * (θ : ℂ)) - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((Continuous.mul (by fun_prop) continuous_const).intervalIntegrable 0 θ)
    simpa using h
  rw [norm_sub_rev, ← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) * Complex.I)
    (a := (0 : ℝ)) (b := θ) (C := 1) fun s _ ↦ by
      rw [norm_mul, Complex.norm_I, mul_one, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa using hbd

/-- Distance between `singleQubitGroundState 0` and `singleQubitGroundState θ` is at most
`|θ| / √2`. -/
theorem norm_singleQubitGroundState_sub_le (θ : ℝ) :
    ‖singleQubitGroundState 0 - singleQubitGroundState θ‖ ≤ |θ| / Real.sqrt 2 := by
  have hsq : ‖singleQubitGroundState 0 - singleQubitGroundState θ‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, PiLp.sub_apply, singleQubitGroundState,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hfac : (Real.sqrt 2 : ℂ)⁻¹ - (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.sqrt 2 : ℂ)⁻¹ * ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))) := by ring
    rw [hfac, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hle : ‖singleQubitGroundState 0 - singleQubitGroundState θ‖ ^ 2 ≤
      (|θ| / Real.sqrt 2) ^ 2 := by
    rw [hsq, div_pow, Real.sq_sqrt (by norm_num)]
    have hb := norm_one_sub_exp_mul_I_le θ
    have hsqb : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ |θ| ^ 2 := by
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))), abs_nonneg θ]
    linarith
  nlinarith [norm_nonneg (singleQubitGroundState 0 - singleQubitGroundState θ),
    div_nonneg (abs_nonneg θ) (Real.sqrt_nonneg 2)]

/-- Operator norm difference `‖H(0) - H(θ)‖ ≤ Δ |θ|` for `0 ≤ Δ`. -/
theorem l2_opNorm_singleQubitHam_sub_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (θ : ℝ) :
    ‖singleQubitHam Δ 0 - singleQubitHam Δ θ‖ ≤ Δ * |θ| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hΔ (abs_nonneg θ)) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (singleQubitHam Δ 0 - singleQubitHam Δ θ) v‖ ^ 2 ≤
      (Δ * |θ| * ‖v‖) ^ 2 := by
    rw [toEuclideanCLM_apply_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fintype.sum_bool, Matrix.sub_apply, singleQubitHam_apply, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, sub_self, zero_mul, add_zero, zero_add]
    have h1 : ‖-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ ≤ Δ * |θ| := by
      have harg : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
      have heq : -(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) =
          -(Δ : ℂ) * ((1 : ℂ) - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) := by
        rw [harg]; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hΔ]
      calc
        Δ * ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))‖
          ≤ Δ * |-θ| := mul_le_mul_of_nonneg_left (norm_one_sub_exp_mul_I_le (-θ)) hΔ
        _ = Δ * |θ| := by rw [abs_neg]
    have h2 : ‖-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ Δ * |θ| := by
      have heq : -(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
          -(Δ : ℂ) * ((1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))) := by ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hΔ]
      exact mul_le_mul_of_nonneg_left (norm_one_sub_exp_mul_I_le θ) hΔ
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have h1sq : ‖-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 ≤ (Δ * |θ|) ^ 2 := by
      nlinarith [norm_nonneg (-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))),
        mul_nonneg hΔ (abs_nonneg θ)]
    have h2sq : ‖-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ (Δ * |θ|) ^ 2 := by
      nlinarith [norm_nonneg (-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))),
        mul_nonneg hΔ (abs_nonneg θ)]
    have h3 :
        ‖-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 * ‖v.ofLp false‖ ^ 2 +
          ‖-(Δ : ℂ) - -(Δ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 * ‖v.ofLp true‖ ^ 2 ≤
        (Δ * |θ|) ^ 2 * ‖v.ofLp false‖ ^ 2 + (Δ * |θ|) ^ 2 * ‖v.ofLp true‖ ^ 2 := by
      gcongr
    have hv_eq : ‖v‖ ^ 2 = ‖v.ofLp true‖ ^ 2 + ‖v.ofLp false‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [mul_pow, hv_eq]
    linarith
  nlinarith [
    norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (singleQubitHam Δ 0 - singleQubitHam Δ θ) v),
    mul_nonneg (mul_nonneg hΔ (abs_nonneg θ)) (norm_nonneg v)]

end SingleQubitFamily

section ControlledEvolTime

variable {κ : Type*} [Fintype κ]

/-- Evolution-time cost of a controlled Hamiltonian evolution query: `max_k |t_k|`. -/
noncomputable def controlledEvolTime (times : κ → ℝ) : ℝ :=
  ((Finset.univ.sup fun k : κ ↦ ‖times k‖₊ : NNReal) : ℝ)

/-- Every controlled time `|t_k|` is bounded by `controlledEvolTime times`. -/
theorem abs_le_controlledEvolTime (times : κ → ℝ) (k : κ) :
    |times k| ≤ controlledEvolTime times := by
  have h : ‖times k‖₊ ≤ Finset.univ.sup fun j : κ ↦ ‖times j‖₊ :=
    Finset.le_sup (f := fun j : κ ↦ ‖times j‖₊) (Finset.mem_univ k)
  simpa [controlledEvolTime, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h)

/-- `controlledEvolTime` is always nonnegative. -/
theorem controlledEvolTime_nonneg (times : κ → ℝ) : 0 ≤ controlledEvolTime times :=
  NNReal.coe_nonneg _

end ControlledEvolTime

section ControlledTimeEvol

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Controlled forwards/backwards Hamiltonian evolution `∑_k |k⟩⟨k| ⊗ e^{i H t_k}` on `κ × ι`. -/
noncomputable def controlledTimeEvolution (H : Matrix ι ι ℂ) (times : κ → ℝ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then timeEvolution H (times p.1) p.2 q.2 else 0

/-- Controlled time evolution of a Hermitian Hamiltonian is unitary. -/
theorem controlledTimeEvolution_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (times : κ → ℝ) :
    controlledTimeEvolution H times ∈ Matrix.unitaryGroup (κ × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledTimeEvolution,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · have hsum : ∑ k : κ, ∑ j : ι,
        (if p.1 = k then timeEvolution H (times p.1) p.2 j else 0) *
        star (if q.1 = k then timeEvolution H (times q.1) q.2 j else 0) =
        ∑ j : ι, timeEvolution H (times p.1) p.2 j *
          star (timeEvolution H (times p.1) q.2 j) := by
      rw [Finset.sum_eq_single p.1]
      · simp [hpq]
      · intro k _ hkp
        simp [Ne.symm hkp]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    rw [hsum]
    have hunit := Matrix.mem_unitaryGroup_iff.mp (timeEvolution_mem_unitaryGroup hH (times p.1))
    have hent := congrFun (congrFun hunit p.2) q.2
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hent
    rw [hent]
    by_cases hp2 : p.2 = q.2
    · have hpq_eq : p = q := Prod.ext hpq hp2
      simp [hpq_eq]
    · have hpq_ne : p ≠ q := fun h ↦ hp2 (congrArg Prod.snd h)
      simp [hp2, hpq_ne]
  · have hpq_ne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
    simp only [hpq_ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : p.1 = k
    · have h2 : q.1 ≠ k := fun hk ↦ hpq (h1.trans hk.symm)
      simp [h1, h2]
    · simp [h1]

/-- Sensitivity of controlled Hamiltonian evolution:
`‖c-e^{i H₁ t} - c-e^{i H₂ t}‖ ≤ (max_k |t_k|) * ‖H₁ - H₂‖`. -/
theorem l2_opNorm_controlledTimeEvolution_sub_le {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (times : κ → ℝ) :
    ‖controlledTimeEvolution H₁ times - controlledTimeEvolution H₂ times‖ ≤
      controlledEvolTime times * ‖H₁ - H₂‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (controlledEvolTime_nonneg times) (norm_nonneg _)) fun Ψ ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (controlledTimeEvolution H₁ times - controlledTimeEvolution H₂ times) Ψ‖ ^ 2 ≤
      (controlledEvolTime times * ‖H₁ - H₂‖ * ‖Ψ‖) ^ 2 := by
    rw [toEuclideanCLM_apply_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hblock : ∀ k : κ,
        ∑ i : ι, ‖((controlledTimeEvolution H₁ times -
            controlledTimeEvolution H₂ times).toEuclideanLin Ψ).ofLp (k, i)‖ ^ 2 ≤
          (controlledEvolTime times * ‖H₁ - H₂‖) ^ 2 * ‖Cslib.Quantum.condState k Ψ‖ ^ 2 := by
      intro k
      have hvec : (WithLp.toLp 2 fun i : ι ↦
          ((controlledTimeEvolution H₁ times -
            controlledTimeEvolution H₂ times).toEuclideanLin Ψ).ofLp (k, i)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))
            (Cslib.Quantum.condState k Ψ) := by
        ext i
        rw [toEuclideanCLM_apply_eq]
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
          Matrix.sub_apply, controlledTimeEvolution, Matrix.of_apply, Cslib.Quantum.condState_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          simp [Ne.symm hk']
        · intro h; exact absurd (Finset.mem_univ k) h
      have hnorm : ∑ i : ι, ‖((controlledTimeEvolution H₁ times -
            controlledTimeEvolution H₂ times).toEuclideanLin Ψ).ofLp (k, i)‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))
            (Cslib.Quantum.condState k Ψ)‖ ^ 2 := by
        rw [← hvec, EuclideanSpace.norm_sq_eq]
      rw [hnorm]
      have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))
          (Cslib.Quantum.condState k Ψ)‖ ≤
          controlledEvolTime times * ‖H₁ - H₂‖ * ‖Cslib.Quantum.condState k Ψ‖ := by
        calc
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))
              (Cslib.Quantum.condState k Ψ)‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
                (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))‖ *
                ‖Cslib.Quantum.condState k Ψ‖ :=
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))).le_opNorm
                (Cslib.Quantum.condState k Ψ)
          _ = ‖timeEvolution H₁ (times k) - timeEvolution H₂ (times k)‖ *
                ‖Cslib.Quantum.condState k Ψ‖ := by
              rw [Matrix.l2_opNorm_toEuclideanCLM]
          _ ≤ (|times k| * ‖H₁ - H₂‖) * ‖Cslib.Quantum.condState k Ψ‖ := by
              gcongr
              exact l2_opNorm_timeEvolution_sub_le hH₁ hH₂ (times k)
          _ ≤ (controlledEvolTime times * ‖H₁ - H₂‖) * ‖Cslib.Quantum.condState k Ψ‖ := by
              gcongr
              exact abs_le_controlledEvolTime times k
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (timeEvolution H₁ (times k) - timeEvolution H₂ (times k))
          (Cslib.Quantum.condState k Ψ)),
        mul_nonneg (mul_nonneg (controlledEvolTime_nonneg times) (norm_nonneg (H₁ - H₂)))
          (norm_nonneg (Cslib.Quantum.condState k Ψ))]
    calc
      ∑ k : κ, ∑ i : ι, ‖((controlledTimeEvolution H₁ times -
          controlledTimeEvolution H₂ times).toEuclideanLin Ψ).ofLp (k, i)‖ ^ 2
        ≤ ∑ k : κ, (controlledEvolTime times * ‖H₁ - H₂‖) ^ 2 *
            ‖Cslib.Quantum.condState k Ψ‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hblock k
      _ = (controlledEvolTime times * ‖H₁ - H₂‖) ^ 2 *
            ∑ k : κ, ‖Cslib.Quantum.condState k Ψ‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (controlledEvolTime times * ‖H₁ - H₂‖ * ‖Ψ‖) ^ 2 := by
          have hsum : ∑ k : κ, ‖Cslib.Quantum.condState k Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
            simp_rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.condState_apply]
            exact (Fintype.sum_prod_type fun p : κ × ι ↦ ‖Ψ.ofLp p‖ ^ 2).symm
          rw [hsum]
          ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (controlledTimeEvolution H₁ times - controlledTimeEvolution H₂ times) Ψ),
    mul_nonneg (mul_nonneg (controlledEvolTime_nonneg times) (norm_nonneg (H₁ - H₂)))
      (norm_nonneg Ψ)]

end ControlledTimeEvol

/-- One elementary step in an adaptive black-box Hamiltonian evolution algorithm: either an
arbitrary `H`-independent unitary on `κ × ι`, or a controlled forwards/backwards Hamiltonian
evolution query. -/
inductive HamEvolStep (κ ι : Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] where
  /-- An arbitrary `H`-independent unitary gate on `κ × ι`. -/
  | unitary (U : Matrix.unitaryGroup (κ × ι) ℂ)
  /-- A controlled Hamiltonian evolution query `∑_k |k⟩⟨k| ⊗ e^{i H t_k}`. -/
  | controlledEvol (times : κ → ℝ)

/-- Adaptive black-box quantum query algorithm given one copy of `|ψ₀⟩` and black-box access to
controlled forwards/backwards Hamiltonian evolution `e^{± i H t}` (Section 5.1). -/
structure HamEvolAlgorithm (κ ι α : Type*)
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype α] where
  /-- Initial ancilla computational basis state. -/
  initAncilla : κ
  /-- Sequence of intermediate unitaries and controlled Hamiltonian evolutions. -/
  steps : List (HamEvolStep κ ι)
  /-- Final POVM measurement on `κ × ι`. -/
  measurement : Cslib.Quantum.POVM α (κ × ι)
  /-- Classical post-processing map from measurement outcomes to real estimates. -/
  estimate : α → ℝ

section BlackBoxLowerBound

variable {κ ι α : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Unitary matrix implemented by a single step on Hamiltonian `H`. -/
noncomputable def HamEvolStep.eval (step : HamEvolStep κ ι) (H : Matrix ι ι ℂ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  match step with
  | .unitary U => (U : Matrix (κ × ι) (κ × ι) ℂ)
  | .controlledEvol times => controlledTimeEvolution H times

/-- Hamiltonian evolution time cost of a single step. -/
noncomputable def HamEvolStep.timeCost (step : HamEvolStep κ ι) : ℝ :=
  match step with
  | .unitary _ => 0
  | .controlledEvol times => controlledEvolTime times

/-- Every step has nonnegative Hamiltonian evolution time cost. -/
theorem HamEvolStep.timeCost_nonneg (step : HamEvolStep κ ι) : 0 ≤ step.timeCost := by
  cases step with
  | unitary _ => exact le_refl 0
  | controlledEvol times => exact controlledEvolTime_nonneg times

/-- The time cost of a controlled evolution step is `controlledEvolTime times`. -/
theorem HamEvolStep.timeCost_controlledEvol (times : κ → ℝ) :
    (HamEvolStep.controlledEvol (ι := ι) times).timeCost = controlledEvolTime times := by
  rfl

/-- Every step evaluates to a unitary matrix for Hermitian `H`. -/
theorem HamEvolStep.eval_mem_unitaryGroup (step : HamEvolStep κ ι)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    step.eval H ∈ Matrix.unitaryGroup (κ × ι) ℂ := by
  cases step with
  | unitary U => exact U.2
  | controlledEvol times => exact controlledTimeEvolution_mem_unitaryGroup hH times

/-- Sensitivity of a single step with respect to the Hamiltonian. -/
theorem HamEvolStep.l2_opNorm_eval_sub_le (step : HamEvolStep κ ι)
    {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    ‖step.eval H₁ - step.eval H₂‖ ≤ step.timeCost * ‖H₁ - H₂‖ := by
  cases step with
  | unitary U => simp [HamEvolStep.eval, HamEvolStep.timeCost]
  | controlledEvol times =>
    exact l2_opNorm_controlledTimeEvolution_sub_le hH₁ hH₂ times

/-- Total Hamiltonian evolution time used across all steps of the algorithm. -/
noncomputable def HamEvolAlgorithm.totalEvolutionTime (alg : HamEvolAlgorithm κ ι α) : ℝ :=
  (alg.steps.map HamEvolStep.timeCost).sum

/-- The evolution time of any individual step in `alg.steps` bounds `alg.totalEvolutionTime`
from below. -/
theorem HamEvolAlgorithm.timeCost_le_totalEvolutionTime (alg : HamEvolAlgorithm κ ι α)
    {step : HamEvolStep κ ι} (hstep : step ∈ alg.steps) :
    step.timeCost ≤ alg.totalEvolutionTime := by
  unfold HamEvolAlgorithm.totalEvolutionTime
  exact List.single_le_sum (fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact s.timeCost_nonneg) step.timeCost (List.mem_map_of_mem hstep)

/-- State evolution along a list of steps. -/
noncomputable def runSteps (steps : List (HamEvolStep κ ι)) (H : Matrix ι ι ℂ)
    (Ψ : EuclideanSpace ℂ (κ × ι)) : EuclideanSpace ℂ (κ × ι) :=
  steps.foldl (fun state step ↦ (step.eval H).toEuclideanLin state) Ψ

/-- Final joint state before measurement when running `alg` on `(H, ψ₀)`. -/
noncomputable def HamEvolAlgorithm.finalState (alg : HamEvolAlgorithm κ ι α)
    (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (κ × ι) :=
  runSteps alg.steps H (Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₀)

/-- Applying a unitary matrix via `toEuclideanLin` preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_unitary {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (κ × ι) ℂ) (Ψ : EuclideanSpace ℂ (κ × ι)) :
    ‖U.toEuclideanLin Ψ‖ = ‖Ψ‖ := by
  have h1 : ‖U.toEuclideanLin Ψ‖ ≤ ‖Ψ‖ := by
    calc
      ‖U.toEuclideanLin Ψ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U Ψ‖ := by
        rw [toEuclideanCLM_apply_eq]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖Ψ‖ := (Matrix.toEuclideanCLM (𝕜 := ℂ) U).le_opNorm _
      _ = ‖U‖ * ‖Ψ‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 1 * ‖Ψ‖ := by gcongr; exact l2_opNorm_unitary_le_one hU
      _ = ‖Ψ‖ := one_mul _
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (κ × ι) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : ‖Ψ‖ ≤ ‖U.toEuclideanLin Ψ‖ := by
    calc
      ‖Ψ‖ = ‖(Uᴴ * U).toEuclideanLin Ψ‖ := by rw [hUU, toEuclideanLin_one_apply]
      _ = ‖Uᴴ.toEuclideanLin (U.toEuclideanLin Ψ)‖ := by rw [toEuclideanLin_mul_apply]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ (U.toEuclideanLin Ψ)‖ := by
        rw [toEuclideanCLM_apply_eq]
      _ ≤ ‖Uᴴ‖ * ‖U.toEuclideanLin Ψ‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ).le_opNorm _
      _ ≤ 1 * ‖U.toEuclideanLin Ψ‖ := by gcongr; exact l2_opNorm_unitary_le_one hUstar
      _ = ‖U.toEuclideanLin Ψ‖ := one_mul _
  exact le_antisymm h1 h2

/-- Running unitary steps preserves the norm of the state. -/
theorem norm_runSteps (steps : List (HamEvolStep κ ι)) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (Ψ : EuclideanSpace ℂ (κ × ι)) :
    ‖runSteps steps H Ψ‖ = ‖Ψ‖ := by
  induction steps generalizing Ψ with
  | nil => rfl
  | cons step rest ih =>
    change ‖runSteps rest H ((step.eval H).toEuclideanLin Ψ)‖ = ‖Ψ‖
    rw [ih, norm_toEuclideanLin_unitary (step.eval_mem_unitaryGroup hH)]

/-- Hybrid sensitivity bound over an arbitrary sequence of steps. -/
theorem norm_runSteps_sub_le (steps : List (HamEvolStep κ ι))
    {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {Ψ₁ Ψ₂ : EuclideanSpace ℂ (κ × ι)} (hΨ₂ : ‖Ψ₂‖ = 1) :
    ‖runSteps steps H₁ Ψ₁ - runSteps steps H₂ Ψ₂‖ ≤
      ‖Ψ₁ - Ψ₂‖ + (steps.map HamEvolStep.timeCost).sum * ‖H₁ - H₂‖ := by
  induction steps generalizing Ψ₁ Ψ₂ with
  | nil => simp [runSteps]
  | cons step rest ih =>
    change ‖runSteps rest H₁ ((step.eval H₁).toEuclideanLin Ψ₁) -
        runSteps rest H₂ ((step.eval H₂).toEuclideanLin Ψ₂)‖ ≤
      ‖Ψ₁ - Ψ₂‖ + (step.timeCost + (rest.map HamEvolStep.timeCost).sum) * ‖H₁ - H₂‖
    have hΨ₂' : ‖(step.eval H₂).toEuclideanLin Ψ₂‖ = 1 := by
      rw [norm_toEuclideanLin_unitary (step.eval_mem_unitaryGroup hH₂), hΨ₂]
    have hstep := ih (Ψ₁ := (step.eval H₁).toEuclideanLin Ψ₁) hΨ₂'
    have htri : ‖(step.eval H₁).toEuclideanLin Ψ₁ - (step.eval H₂).toEuclideanLin Ψ₂‖ ≤
        ‖Ψ₁ - Ψ₂‖ + step.timeCost * ‖H₁ - H₂‖ := by
      have hsplit : (step.eval H₁).toEuclideanLin Ψ₁ - (step.eval H₂).toEuclideanLin Ψ₂ =
          (step.eval H₁).toEuclideanLin (Ψ₁ - Ψ₂) +
            (step.eval H₁ - step.eval H₂).toEuclideanLin Ψ₂ := by
        simp [map_sub]
      rw [hsplit]
      calc
        ‖(step.eval H₁).toEuclideanLin (Ψ₁ - Ψ₂) +
            (step.eval H₁ - step.eval H₂).toEuclideanLin Ψ₂‖
          ≤ ‖(step.eval H₁).toEuclideanLin (Ψ₁ - Ψ₂)‖ +
              ‖(step.eval H₁ - step.eval H₂).toEuclideanLin Ψ₂‖ := norm_add_le _ _
        _ = ‖Ψ₁ - Ψ₂‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (step.eval H₁ - step.eval H₂) Ψ₂‖ := by
            rw [norm_toEuclideanLin_unitary (step.eval_mem_unitaryGroup hH₁),
              toEuclideanCLM_apply_eq]
        _ ≤ ‖Ψ₁ - Ψ₂‖ + ‖step.eval H₁ - step.eval H₂‖ * ‖Ψ₂‖ := by
            gcongr
            rw [← Matrix.l2_opNorm_toEuclideanCLM]
            exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (step.eval H₁ - step.eval H₂)).le_opNorm Ψ₂
        _ ≤ ‖Ψ₁ - Ψ₂‖ + step.timeCost * ‖H₁ - H₂‖ := by
            rw [hΨ₂, mul_one]
            gcongr
            exact step.l2_opNorm_eval_sub_le hH₁ hH₂
    linarith

/-- Probability that `alg` outputs an estimate within `ε` of `target` on `(H, ψ₀)`. -/
noncomputable def HamEvolAlgorithm.successProb (alg : HamEvolAlgorithm κ ι α)
    (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (target ε : ℝ) : ℝ :=
  let _ := Classical.decPred (fun a : α ↦ |alg.estimate a - target| ≤ ε)
  ∑ a with |alg.estimate a - target| ≤ ε, alg.measurement.prob (alg.finalState H ψ₀) a

/-- **Fact (Lower bounds on black-box Hamiltonian evolution time)** (`fact:lowerbound_ham`,
Section 5.1, lines 525–530 of `arXiv:2512.10247`): any adaptive black-box quantum algorithm
using one copy of `|ψ₀⟩` and controlled forwards/backwards Hamiltonian evolution that learns
`⟨ψ₀ | A | ψ₀⟩` to precision `ε` with confidence `p > 1/2` (for `ε ≤ (2p - 1) / 12`) must use
total Hamiltonian evolution time at least `(2p - 1) / (8 Δ ε)`. -/
theorem lowerbound_hamiltonian_evolution_time
    (alg : HamEvolAlgorithm κ Bool α) {Δ p ε : ℝ}
    (hΔ : 0 < Δ) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε_small : ε ≤ (2 * p - 1) / 12)
    (hlearn : ∀ (H : Matrix Bool Bool ℂ) (ψ₀ : EuclideanSpace ℂ Bool),
      IsGappedGroundState H ψ₀ Δ →
      p ≤ alg.successProb H ψ₀ (expectationRe pauliY ψ₀) ε) :
    (2 * p - 1) / (8 * Δ * ε) ≤ alg.totalEvolutionTime := by
  classical
  set θ : ℝ := 4 * ε
  set H₀ := singleQubitHam Δ 0
  set H₁ := singleQubitHam Δ θ
  set ψ₀ := singleQubitGroundState 0
  set ψ₁ := singleQubitGroundState θ
  have hg₀ : IsGappedGroundState H₀ ψ₀ Δ := isGappedGroundState_singleQubitHam hΔ.le 0
  have hg₁ : IsGappedGroundState H₁ ψ₁ Δ := isGappedGroundState_singleQubitHam hΔ.le θ
  have hsucc₀ : p ≤ alg.successProb H₀ ψ₀ 0 ε := by
    simpa [H₀, ψ₀, expectationRe_pauliY_singleQubit, Real.sin_zero] using hlearn H₀ ψ₀ hg₀
  have hsucc₁ : p ≤ alg.successProb H₁ ψ₁ (Real.sin θ) ε := by
    simpa [H₁, ψ₁, expectationRe_pauliY_singleQubit] using hlearn H₁ ψ₁ hg₁
  have hsin_gt : 2 * ε < Real.sin θ := by
    have hθ_pos : 0 < θ := by positivity
    have hθ_le : θ ≤ Real.pi / 2 := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      linarith
    have hsin_ge := Real.mul_le_sin (le_of_lt hθ_pos) hθ_le
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hcoef : (1 / 2 : ℝ) < 2 / Real.pi := by
      rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
      linarith
    have hmul : (1 / 2 : ℝ) * θ < (2 / Real.pi) * θ := mul_lt_mul_of_pos_right hcoef hθ_pos
    linarith
  set S₀ : Finset α := Finset.univ.filter fun a : α ↦ |alg.estimate a - 0| ≤ ε
  set S₁ : Finset α := Finset.univ.filter fun a : α ↦ |alg.estimate a - Real.sin θ| ≤ ε
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro a ha₀ ha₁
    have h0 : |alg.estimate a - 0| ≤ ε := (Finset.mem_filter.mp ha₀).2
    have h1 : |alg.estimate a - Real.sin θ| ≤ ε := (Finset.mem_filter.mp ha₁).2
    have htri : |Real.sin θ - 0| ≤ |alg.estimate a - 0| + |alg.estimate a - Real.sin θ| := by
      have heq : Real.sin θ - 0 = (alg.estimate a - 0) - (alg.estimate a - Real.sin θ) := by ring
      rw [heq]
      exact abs_sub _ _
    have hsin_nn : 0 ≤ Real.sin θ := by linarith
    rw [sub_zero, abs_of_nonneg hsin_nn] at htri
    linarith
  set Ψ₀ := alg.finalState H₀ ψ₀
  set Ψ₁ := alg.finalState H₁ ψ₁
  have hnormΨ₀ : ‖Ψ₀‖ = 1 := by
    change ‖runSteps alg.steps H₀
      (Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₀)‖ = 1
    rw [norm_runSteps _ hg₀.isHermitian,
      Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hg₀.norm_ground, mul_one]
  have hnormΨ₁ : ‖Ψ₁‖ = 1 := by
    change ‖runSteps alg.steps H₁
      (Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₁)‖ = 1
    rw [norm_runSteps _ hg₁.isHermitian,
      Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hg₁.norm_ground, mul_one]
  have hprob_eq : ∀ (Ψ : EuclideanSpace ℂ (κ × Bool)) (a : α),
      alg.measurement.densityProb (Cslib.Quantum.pureState Ψ) a = alg.measurement.prob Ψ a := by
    intro Ψ a
    rw [Cslib.Quantum.POVM.densityProb_pureState]
  have hS₀_prob₀ : p ≤ ∑ a ∈ S₀, alg.measurement.densityProb (Cslib.Quantum.pureState Ψ₀) a := by
    simp_rw [hprob_eq]
    simpa [HamEvolAlgorithm.successProb, S₀, Ψ₀] using hsucc₀
  have hS₁_prob₁ : p ≤ ∑ a ∈ S₁, alg.measurement.densityProb (Cslib.Quantum.pureState Ψ₁) a := by
    simp_rw [hprob_eq]
    simpa [HamEvolAlgorithm.successProb, S₁, Ψ₁] using hsucc₁
  have hS₀_prob₁ :
      ∑ a ∈ S₀, alg.measurement.densityProb (Cslib.Quantum.pureState Ψ₁) a ≤ 1 - p := by
    have htot : ∑ a : α, alg.measurement.prob Ψ₁ a = 1 := by
      rw [alg.measurement.sum_prob, hnormΨ₁, one_pow]
    have hsub : ∑ a ∈ S₀ ∪ S₁, alg.measurement.prob Ψ₁ a ≤ ∑ a : α, alg.measurement.prob Ψ₁ a :=
      Finset.sum_le_univ_sum_of_nonneg fun a ↦ alg.measurement.prob_nonneg Ψ₁ a
    rw [Finset.sum_union hdisj, htot] at hsub
    simp_rw [hprob_eq] at hS₁_prob₁ ⊢
    linarith
  have htd_lb : 2 * p - 1 ≤
      Cslib.Quantum.traceDistance (Cslib.Quantum.pureState Ψ₀) (Cslib.Quantum.pureState Ψ₁) := by
    have hhel := alg.measurement.abs_sum_densityProb_sub_le_traceDistance S₀
      (Cslib.Quantum.isDensityMatrix_pureState hnormΨ₀)
      (Cslib.Quantum.isDensityMatrix_pureState hnormΨ₁)
    have hdiff : 2 * p - 1 ≤
        (∑ a ∈ S₀, alg.measurement.densityProb (Cslib.Quantum.pureState Ψ₀) a) -
        (∑ a ∈ S₀, alg.measurement.densityProb (Cslib.Quantum.pureState Ψ₁) a) := by linarith
    exact hdiff.trans ((le_abs_self _).trans hhel)
  have hnorm_ub : ‖Ψ₀ - Ψ₁‖ ≤ θ / Real.sqrt 2 + alg.totalEvolutionTime * (Δ * θ) := by
    have hinit : ‖Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₀ -
        Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₁‖ ≤ θ / Real.sqrt 2 := by
      have hsub : Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₀ -
          Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₁ =
          Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) (ψ₀ - ψ₁) := by
        ext p
        simp [Cslib.Quantum.prodState_apply, mul_sub]
      rw [hsub, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
      have hbd := norm_singleQubitGroundState_sub_le θ
      rwa [abs_of_pos (by positivity : 0 < θ)] at hbd
    have hprod_norm : ‖Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₁‖ = 1 := by
      rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hg₁.norm_ground, mul_one]
    have hhyb := norm_runSteps_sub_le alg.steps hg₀.isHermitian hg₁.isHermitian
      (Ψ₁ := Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₀) hprod_norm
    have hHdiff : ‖H₀ - H₁‖ ≤ Δ * θ := by
      have hbd := l2_opNorm_singleQubitHam_sub_le hΔ.le θ
      rwa [abs_of_pos (by positivity : 0 < θ)] at hbd
    have ht_nn : 0 ≤ alg.totalEvolutionTime := by
      unfold HamEvolAlgorithm.totalEvolutionTime
      refine List.sum_nonneg fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨step, _, rfl⟩ := hx
      cases step with
      | unitary _ => exact le_refl 0
      | controlledEvol times => exact controlledEvolTime_nonneg times
    calc
      ‖Ψ₀ - Ψ₁‖ ≤ ‖Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₀ -
            Cslib.Quantum.prodState (Cslib.Quantum.ket alg.initAncilla) ψ₁‖ +
            alg.totalEvolutionTime * ‖H₀ - H₁‖ := hhyb
      _ ≤ θ / Real.sqrt 2 + alg.totalEvolutionTime * (Δ * θ) := by gcongr
  have hcomb : 2 * p - 1 ≤ θ / Real.sqrt 2 + alg.totalEvolutionTime * (Δ * θ) :=
    htd_lb.trans ((traceDistance_pureState_le_norm_sub hnormΨ₀ hnormΨ₁).trans hnorm_ub)
  have hinit_small : θ / Real.sqrt 2 ≤ (2 * p - 1) / 2 := by
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hdiv : θ / Real.sqrt 2 ≤ θ := div_le_self (by positivity) hrt2.le
    linarith
  have hprod_lb : (2 * p - 1) / 2 ≤ alg.totalEvolutionTime * (4 * Δ * ε) := by
    have : alg.totalEvolutionTime * (Δ * θ) = alg.totalEvolutionTime * (4 * Δ * ε) := by
      simp only [θ]; ring
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Specialization of `lowerbound_hamiltonian_evolution_time` to standard constant confidence
`p = 2/3` (`T ≥ 1 / (24 Δ ε)` for `ε ∈ (0, 1/36]`). -/
theorem lowerbound_hamiltonian_evolution_time_two_thirds
    (alg : HamEvolAlgorithm κ Bool α) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hε_small : ε ≤ 1 / 36)
    (hlearn : ∀ (H : Matrix Bool Bool ℂ) (ψ₀ : EuclideanSpace ℂ Bool),
      IsGappedGroundState H ψ₀ Δ →
      (2 / 3 : ℝ) ≤ alg.successProb H ψ₀ (expectationRe pauliY ψ₀) ε) :
    1 / (24 * Δ * ε) ≤ alg.totalEvolutionTime := by
  have h := lowerbound_hamiltonian_evolution_time alg hΔ (p := 2 / 3) (by norm_num)
    hε (by linarith) hlearn
  have heq : (2 * (2 / 3 : ℝ) - 1) / (8 * Δ * ε) = 1 / (24 * Δ * ε) := by ring
  rwa [heq] at h

end BlackBoxLowerBound

section CorrelationDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma (Quasi-local filtering implies decay of correlation)**
(`lem:local_decay_correlation`, Section 5.2, lines 537–558 of `arXiv:2512.10247`):
for a `Δ`-gapped Hamiltonian `H` (`Δ > 0`) with ground state `ψ₀`, commuting operators `A, B`,
and an integrable filter `f` satisfying `f̂(-ν) = 0` for Bohr frequencies `ν ≥ Δ` and
`f̂(-ν) = 1` for Bohr frequencies `ν ≤ 0`, if `‖[B, Â_f]‖ ≤ η`, then
`|⟨ψ₀ | B A | ψ₀⟩ - ⟨ψ₀ | B | ψ₀⟩ ⟨ψ₀ | A | ψ₀⟩| ≤ η`.
(Holds without requiring Hermiticity or unit norm bounds on `A, B`.) -/
theorem local_decay_correlation {H A B : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ η : ℝ} {f : ℝ → ℂ}
    (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ)
    (hcomm : A * B = B * A)
    (hf : Integrable f)
    (hpos : ∀ ν ∈ bohrFreqs h.isHermitian, Δ ≤ ν → fourierTransform f (-ν) = 0)
    (hneg : ∀ ν ∈ bohrFreqs h.isHermitian, ν ≤ 0 → fourierTransform f (-ν) = 1)
    (hfilt : ‖B * filteredOp H A f - filteredOp H A f * B‖ ≤ η) :
    ‖expectation (B * A) ψ₀ - expectation B ψ₀ * expectation A ψ₀‖ ≤ η := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  set Af : Matrix ι ι ℂ := filteredOp H A f
  -- Step 1: Â_f |ψ₀⟩⟨ψ₀| = ⟨ψ₀|A|ψ₀⟩ |ψ₀⟩⟨ψ₀|
  have h0_mem : (0 : ℝ) ∈ bohrFreqs h.isHermitian := by
    have hex : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h0 : ‖ψ₀‖ = 0 := by rw [Subsingleton.elim ψ₀ 0, norm_zero]
      linarith [h.norm_ground]
    obtain ⟨i⟩ := hex
    simpa [sub_self] using sub_eigenvalues_mem_bohrFreqs h.isHermitian i i
  have hf0 : fourierTransform f 0 = 1 := by
    simpa using hneg 0 h0_mem (le_refl 0)
  have hright : Af * P₀ = expectation A ψ₀ • P₀ :=
    filteredOp_mul_pureState_of_fourier h hΔ A hf hpos hf0
  -- Step 2: |ψ₀⟩⟨ψ₀| (A - Â_f) = 0
  have hleft : P₀ * Af = P₀ * A :=
    pureState_mul_filteredOp_of_fourier h A hf hneg
  -- Step 3: ⟨ψ₀|BA|ψ₀⟩ - ⟨ψ₀|B|ψ₀⟩⟨ψ₀|A|ψ₀⟩ = -⟨ψ₀|[B, Â_f]|ψ₀⟩
  have hcorr_eq :
      expectation (B * A) ψ₀ - expectation B ψ₀ * expectation A ψ₀ =
        -expectation (B * Af - Af * B) ψ₀ := by
    have htr1 : expectation (B * A) ψ₀ = (B * A * P₀).trace :=
      expectation_eq_trace_mul_pureState (B * A) ψ₀
    have htr2 : expectation B ψ₀ * expectation A ψ₀ = (B * Af * P₀).trace := by
      rw [Matrix.mul_assoc, hright, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← expectation_eq_trace_mul_pureState, mul_comm]
    have htr3 : (Af * B * P₀).trace = (A * B * P₀).trace := by
      calc
        (Af * B * P₀).trace = (P₀ * (Af * B)).trace := Matrix.trace_mul_comm _ _
        _ = (P₀ * Af * B).trace := by rw [Matrix.mul_assoc]
        _ = (P₀ * A * B).trace := by rw [hleft]
        _ = (P₀ * (A * B)).trace := by rw [Matrix.mul_assoc]
        _ = (A * B * P₀).trace := Matrix.trace_mul_comm _ _
    have htr4 : expectation (B * Af - Af * B) ψ₀ = (B * Af * P₀).trace - (Af * B * P₀).trace := by
      rw [expectation_eq_trace_mul_pureState, Matrix.sub_mul, Matrix.trace_sub]
    rw [htr1, htr2, htr4, htr3, hcomm]
    ring
  rw [hcorr_eq, norm_neg]
  calc
    ‖expectation (B * Af - Af * B) ψ₀‖
      ≤ ‖B * Af - Af * B‖ * ‖ψ₀‖ ^ 2 := norm_expectation_le _ _
    _ = ‖B * Af - Af * B‖ := by rw [h.norm_ground, one_pow, mul_one]
    _ ≤ η := hfilt

end CorrelationDecay

end Papers.arxiv_2512_10247
