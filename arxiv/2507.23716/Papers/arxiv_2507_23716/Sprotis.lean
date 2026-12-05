module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avatar Tulsi, "Sandwich test for Quantum
   Phase Estimation", arXiv:2507.23716, https://arxiv.org/abs/2507.23716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The SPROTIS Operator, Projective Measurements, and the Hadamard Test

This module formalizes the Selective Phase Rotation Of The Initial State (SPROTIS) operator
`R_ψ^φ = I + Φ |ψ⟩⟨ψ|` introduced in Section I (`main.tex:75-82`, Eq. `SPROTIS`) of
Avatar Tulsi, *"Sandwich test for Quantum Phase Estimation"* (`arXiv:2507.23716`), together with
its state-preparation conjugation identity `R_ψ^φ = W R_{0^n}^φ W†`, its realization on
`n`-qubit registers (`Cslib.Quantum.Qubits n`), the projective measurement protocol onto
`|ψ⟩⟨ψ|` via `W†` (`main.tex:134`), and the single-ancilla Hadamard test on `n + 1` qubits
(`main.tex:37, 162, 185`).

## Main definitions

* `Papers.arxiv_2507_23716.sprotisPhase`: the complex phase factor `Φ(φ) = exp(2 i φ) - 1`.
* `Papers.arxiv_2507_23716.sprotisOp`: the unitary SPROTIS operator `R_ψ^φ : H ≃ₗᵢ[ℂ] H`
  on any complex inner product space `H`.
* `Papers.arxiv_2507_23716.zeroBitString`, `Papers.arxiv_2507_23716.zeroState`:
  the all-zero bit string `0^n` and computational basis state `|0^n⟩`.
* `Papers.arxiv_2507_23716.sprotisMatrix`: the diagonal unitary matrix of `R_{0^n}^φ`.
* `Papers.arxiv_2507_23716.controlledUnitary`: the `(n + 1)`-qubit controlled-`U` operator
  `c-U` with ancilla control wire `0`.
* `Papers.arxiv_2507_23716.hadamardTestReState`, `Papers.arxiv_2507_23716.hadamardTestImState`:
  the final `(n + 1)`-qubit states of the real-part and imaginary-part Hadamard tests.

## Main results

* `Papers.arxiv_2507_23716.sprotisPhase_eq_two_sin_mul_exp`:
  `Φ(φ) = 2 sin(φ) exp(i(φ + π/2))` (`main.tex:81`).
* `Papers.arxiv_2507_23716.sprotisOp_eq_conj` and
  `Papers.arxiv_2507_23716.sprotisOp_qubits_eq_conj`:
  `R_ψ^φ = W R_{0^n}^φ W†` (`main.tex:77`).
* `Papers.arxiv_2507_23716.measureProb_proj_zeroState` and
  `Papers.arxiv_2507_23716.measure_proj_zeroState`:
  measuring `W† V W |0^n⟩` in the computational basis yields `0^n` with probability
  `|⟨ψ | V | ψ⟩|²` (`main.tex:134`).
* `Papers.arxiv_2507_23716.hadamardTestRe_measureProb` and
  `Papers.arxiv_2507_23716.hadamardTestIm_measureProb`:
  the ancilla `|0⟩` probabilities are `(1 + Re ⟨ψ | U | ψ⟩)/2` and
  `(1 + Im ⟨ψ | U | ψ⟩)/2` (`main.tex:37, 162`).
-/

public section

namespace Papers.arxiv_2507_23716

open Cslib.Quantum
open scoped InnerProductSpace

/-! ### The SPROTIS Phase Factor -/

/-- The complex phase factor `Φ(φ) = exp(2 i φ) - 1` appearing in the SPROTIS operator
`R_ψ^φ = I + Φ |ψ⟩⟨ψ|` (`main.tex:81`). -/
noncomputable def sprotisPhase (φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * (φ : ℂ))) - 1

/-- Exponential difference representation `Φ(φ) = exp(2 i φ) - 1` (`main.tex:81`). -/
theorem sprotisPhase_eq_exp_sub_one (φ : ℝ) :
    sprotisPhase φ = Complex.exp (Complex.I * (2 * (φ : ℂ))) - 1 := by
  rfl

/-- Adding `1` to `sprotisPhase φ` recovers the phase rotation `exp(2 i φ)`. -/
@[simp]
theorem one_add_sprotisPhase (φ : ℝ) :
    1 + sprotisPhase φ = Complex.exp (Complex.I * (2 * (φ : ℂ))) := by
  simp [sprotisPhase]

/-- At `φ = 0`, the SPROTIS phase factor vanishes. -/
@[simp]
theorem sprotisPhase_zero : sprotisPhase 0 = 0 := by
  simp [sprotisPhase]

/-- Complex conjugation negates the angle in `sprotisPhase`. -/
theorem star_sprotisPhase (φ : ℝ) : star (sprotisPhase φ) = sprotisPhase (-φ) := by
  simp only [sprotisPhase, star_sub, star_one, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- Unitarity scalar identity: `Φ(φ₁) + Φ(φ₂) + Φ(φ₁) Φ(φ₂) = Φ(φ₁ + φ₂)`. -/
theorem sprotisPhase_mul_add (φ₁ φ₂ : ℝ) :
    sprotisPhase φ₁ + sprotisPhase φ₂ + sprotisPhase φ₁ * sprotisPhase φ₂ =
      sprotisPhase (φ₁ + φ₂) := by
  simp only [sprotisPhase]
  have hexp :
      Complex.exp (Complex.I * (2 * (φ₁ : ℂ))) * Complex.exp (Complex.I * (2 * (φ₂ : ℂ))) =
        Complex.exp (Complex.I * (2 * ((φ₁ + φ₂ : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination hexp

/-- Unitarity cancellation identity: `conj(Φ(φ)) + Φ(φ) + conj(Φ(φ)) Φ(φ) = 0`. -/
theorem star_sprotisPhase_add_mul (φ : ℝ) :
    star (sprotisPhase φ) + sprotisPhase φ + star (sprotisPhase φ) * sprotisPhase φ = 0 := by
  rw [star_sprotisPhase, sprotisPhase_mul_add, neg_add_cancel, sprotisPhase_zero]

/-- Polar form of the SPROTIS phase factor: `Φ(φ) = 2 sin(φ) exp(i(φ + π/2))`
(`main.tex:81`). -/
theorem sprotisPhase_eq_two_sin_mul_exp (φ : ℝ) :
    sprotisPhase φ =
      2 * (Real.sin φ : ℂ) * Complex.exp (Complex.I * ((φ + Real.pi / 2 : ℝ) : ℂ)) := by
  have hpi : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
    rw [mul_comm]
    exact Complex.exp_pi_div_two_mul_I
  have h1 : Complex.exp (Complex.I * ((φ + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.I := by
    push_cast
    rw [mul_add, Complex.exp_add, hpi]
  have hsin : (2 : ℂ) * (Real.sin φ : ℂ) * Complex.I =
      Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))) := by
    have hcsin : (Real.sin φ : ℂ) = Complex.sin (φ : ℂ) := Complex.ofReal_sin φ
    rw [hcsin, Complex.sin]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp
    field_simp [h2I]
    have hneg : -((φ : ℂ) * Complex.I) = -(Complex.I * (φ : ℂ)) := by ring
    have hpos : (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) := by ring
    rw [hneg, hpos, Complex.I_sq]
    ring
  rw [h1]
  calc
    sprotisPhase φ = Complex.exp (Complex.I * (2 * (φ : ℂ))) - 1 := rfl
    _ = Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2
      ring
    _ = Complex.exp (Complex.I * (φ : ℂ)) * (2 * (Real.sin φ : ℂ) * Complex.I) := by
      rw [hsin]
    _ = 2 * (Real.sin φ : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.I) := by ring

/-- Modulus of the SPROTIS phase factor: `‖Φ(φ)‖ = 2 |sin φ|`. -/
theorem norm_sprotisPhase (φ : ℝ) : ‖sprotisPhase φ‖ = 2 * |Real.sin φ| := by
  rw [sprotisPhase_eq_two_sin_mul_exp, norm_mul, norm_mul,
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

/-! ### The SPROTIS Unitary Operator on a General Complex Hilbert Space -/

section HilbertSprotis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Underlying linear map of the SPROTIS operator: `v ↦ v + Φ(φ) ⟨ψ, v⟩ ψ`. -/
private noncomputable def sprotisLinearMap (ψ : H) (φ : ℝ) : H →ₗ[ℂ] H where
  toFun v := v + sprotisPhase φ • (⟪ψ, v⟫_ℂ • ψ)
  map_add' u v := by
    rw [inner_add_right, add_smul, smul_add]
    abel
  map_smul' c v := by
    simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul]
    congr 2
    ring

private theorem sprotisLinearMap_comp (ψ : H) (hψ : ‖ψ‖ = 1) (φ₁ φ₂ : ℝ) (v : H) :
    sprotisLinearMap ψ φ₂ (sprotisLinearMap ψ φ₁ v) = sprotisLinearMap ψ (φ₁ + φ₂) v := by
  have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  simp only [sprotisLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hinner, mul_one]
  calc
    v + sprotisPhase φ₁ • (⟪ψ, v⟫_ℂ • ψ) +
        sprotisPhase φ₂ • ((⟪ψ, v⟫_ℂ + sprotisPhase φ₁ * ⟪ψ, v⟫_ℂ) • ψ)
      = v + (sprotisPhase φ₁ + sprotisPhase φ₂ + sprotisPhase φ₁ * sprotisPhase φ₂) •
          (⟪ψ, v⟫_ℂ • ψ) := by
        simp only [smul_smul, add_assoc]
        congr 1
        rw [← add_smul]
        congr 1
        ring
    _ = v + sprotisPhase (φ₁ + φ₂) • (⟪ψ, v⟫_ℂ • ψ) := by
      rw [sprotisPhase_mul_add]

private theorem inner_sprotisLinearMap (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) (u v : H) :
    ⟪sprotisLinearMap ψ φ u, sprotisLinearMap ψ φ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  simp only [sprotisLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hinner]
  have hconj : starRingEnd ℂ ⟪ψ, u⟫_ℂ = ⟪u, ψ⟫_ℂ := inner_conj_symm u ψ
  have hstar : starRingEnd ℂ (sprotisPhase φ) = star (sprotisPhase φ) := rfl
  rw [hconj, hstar]
  have hzero := star_sprotisPhase_add_mul φ
  calc
    ⟪u, v⟫_ℂ + sprotisPhase φ * (⟪ψ, v⟫_ℂ * ⟪u, ψ⟫_ℂ) +
        (star (sprotisPhase φ) * (⟪u, ψ⟫_ℂ * ⟪ψ, v⟫_ℂ) +
          star (sprotisPhase φ) * (⟪u, ψ⟫_ℂ * (sprotisPhase φ * (⟪ψ, v⟫_ℂ * 1))))
      = ⟪u, v⟫_ℂ +
          (star (sprotisPhase φ) + sprotisPhase φ + star (sprotisPhase φ) * sprotisPhase φ) *
            (⟪u, ψ⟫_ℂ * ⟪ψ, v⟫_ℂ) := by ring
    _ = ⟪u, v⟫_ℂ := by rw [hzero, zero_mul, add_zero]

/-- The SPROTIS unitary operator `R_ψ^φ = I + Φ(φ) |ψ⟩⟨ψ|` (`main.tex:77`, Eq. `SPROTIS`)
acting as a linear isometric equivalence on any complex inner product space `H`. -/
noncomputable def sprotisOp (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { toLinearMap := sprotisLinearMap ψ φ
      invFun := sprotisLinearMap ψ (-φ)
      left_inv v := by
        change sprotisLinearMap ψ (-φ) (sprotisLinearMap ψ φ v) = v
        rw [sprotisLinearMap_comp ψ hψ φ (-φ) v, add_neg_cancel]
        simp [sprotisLinearMap]
      right_inv v := by
        change sprotisLinearMap ψ φ (sprotisLinearMap ψ (-φ) v) = v
        rw [sprotisLinearMap_comp ψ hψ (-φ) φ v, neg_add_cancel]
        simp [sprotisLinearMap] }
  norm_map' v := by
    change ‖sprotisLinearMap ψ φ v‖ = ‖v‖
    have hsq : ‖sprotisLinearMap ψ φ v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 := inner_sprotisLinearMap ψ hψ φ v v
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1
    nlinarith [norm_nonneg (sprotisLinearMap ψ φ v), norm_nonneg v]

/-- Action of the SPROTIS operator: `R_ψ^φ v = v + Φ(φ) ⟨ψ, v⟩ ψ` (`main.tex:77`). -/
theorem sprotisOp_apply (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) (v : H) :
    sprotisOp ψ hψ φ v = v + sprotisPhase φ • (⟪ψ, v⟫_ℂ • ψ) := by
  rfl

/-- `|ψ⟩` is an eigenstate of `R_ψ^φ` with eigenvalue `exp(2 i φ)`. -/
theorem sprotisOp_self (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    sprotisOp ψ hψ φ ψ = Complex.exp (Complex.I * (2 * (φ : ℂ))) • ψ := by
  have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  rw [sprotisOp_apply, hinner, one_smul, ← one_add_sprotisPhase, add_smul, one_smul]

/-- Vectors orthogonal to `|ψ⟩` are fixed by `R_ψ^φ`. -/
theorem sprotisOp_of_inner_eq_zero (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) {v : H}
    (hv : ⟪ψ, v⟫_ℂ = 0) : sprotisOp ψ hψ φ v = v := by
  rw [sprotisOp_apply, hv, zero_smul, smul_zero, add_zero]

/-- At `φ = 0`, `R_ψ^0` is the identity operator. -/
@[simp]
theorem sprotisOp_zero (ψ : H) (hψ : ‖ψ‖ = 1) :
    sprotisOp ψ hψ 0 = LinearIsometryEquiv.refl ℂ H := by
  ext v
  simp [sprotisOp_apply]

/-- Composition of SPROTIS operators adds their angles: `R_ψ^{φ₂} R_ψ^{φ₁} = R_ψ^{φ₁ + φ₂}`. -/
theorem sprotisOp_trans (ψ : H) (hψ : ‖ψ‖ = 1) (φ₁ φ₂ : ℝ) :
    (sprotisOp ψ hψ φ₁).trans (sprotisOp ψ hψ φ₂) = sprotisOp ψ hψ (φ₁ + φ₂) := by
  ext v
  exact sprotisLinearMap_comp ψ hψ φ₁ φ₂ v

/-- The inverse (adjoint) of `R_ψ^φ` is `R_ψ^{-φ}`. -/
@[simp]
theorem sprotisOp_symm (ψ : H) (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    (sprotisOp ψ hψ φ).symm = sprotisOp ψ hψ (-φ) := by
  ext v
  rfl

/-- State-preparation conjugation identity (`main.tex:77`, Eq. `SPROTIS`):
if a unitary `W` prepares `ψ = W e₀` from a unit reference state `e₀`, then
`R_ψ^φ = W R_{e₀}^φ W†`. -/
theorem sprotisOp_eq_conj (W : H ≃ₗᵢ[ℂ] H) {e₀ ψ : H} (he₀ : ‖e₀‖ = 1) (hψ : ‖ψ‖ = 1)
    (hW : W e₀ = ψ) (φ : ℝ) :
    sprotisOp ψ hψ φ = W.symm.trans ((sprotisOp e₀ he₀ φ).trans W) := by
  ext v
  simp only [LinearIsometryEquiv.trans_apply, sprotisOp_apply, map_add, map_smul, hW]
  have hinner : ⟪e₀, W.symm v⟫_ℂ = ⟪ψ, v⟫_ℂ := by
    rw [← W.inner_map_map e₀ (W.symm v), hW, LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, LinearIsometryEquiv.apply_symm_apply]

end HilbertSprotis

/-! ### `n`-Qubit Realization, Conjugation by `W`, and Projective Measurement -/

/-- The all-zero bit string `0^n : Fin n → Bool`. -/
def zeroBitString (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Every coordinate of `zeroBitString n` is `false`. -/
@[simp]
theorem zeroBitString_apply (n : ℕ) (i : Fin n) : zeroBitString n i = false := by
  rfl

/-- The all-zero computational basis state `|0^n⟩` in `Cslib.Quantum.Qubits n`. -/
noncomputable def zeroState (n : ℕ) : Qubits n := ket (zeroBitString n)

/-- Coordinate representation of `|0^n⟩`: `|0^n⟩_x = 1` if `x = 0^n` and `0` otherwise. -/
theorem zeroState_ofLp (n : ℕ) (x : Fin n → Bool) :
    (zeroState n).ofLp x = if x = zeroBitString n then 1 else 0 := by
  simp [zeroState, ket_apply]

/-- `|0^n⟩` has unit norm. -/
theorem norm_zeroState (n : ℕ) : ‖zeroState n‖ = 1 :=
  norm_ket (zeroBitString n)

/-- Explicit diagonal unitary matrix of the selective phase rotation `R_{0^n}^φ` on `n` qubits
(`main.tex:77`). -/
noncomputable def sprotisMatrix (n : ℕ) (φ : ℝ) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal (fun x ↦ if x = zeroBitString n then
      Complex.exp (Complex.I * (2 * (φ : ℂ))) else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        by_cases hy0 : y = zeroBitString n
        · simp only [hy0, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have h0 : (starRingEnd ℂ) (Complex.I * (2 * (φ : ℂ))) +
              Complex.I * (2 * (φ : ℂ)) = 0 := by
            simp only [map_mul, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
            ring
          rw [h0, Complex.exp_zero]
        · simp [hy0]
      · simp [hyx, Ne.symm hyx]
    · intro b _ hbx
      simp [hbx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx⟩

/-- Matrix entries of `sprotisMatrix n φ`. -/
theorem sprotisMatrix_apply (n : ℕ) (φ : ℝ) (y x : Fin n → Bool) :
    (sprotisMatrix n φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x = zeroBitString n then Complex.exp (Complex.I * (2 * (φ : ℂ))) else 1)
      else 0 := by
  by_cases h : y = x
  · subst h
    simp [sprotisMatrix]
  · simp [sprotisMatrix, h]

/-- `unitaryEquiv` turns the diagonal matrix `sprotisMatrix n φ` into `sprotisOp |0^n⟩ φ`. -/
theorem unitaryEquiv_sprotisMatrix (n : ℕ) (φ : ℝ) :
    unitaryEquiv (sprotisMatrix n φ) = sprotisOp (zeroState n) (norm_zeroState n) φ := by
  ext ψ y
  have hinner : ⟪zeroState n, ψ⟫_ℂ = ψ.ofLp (zeroBitString n) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (zeroBitString n)]
    · simp [zeroState]
    · intro x _ hx
      simp [zeroState, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [unitaryEquiv_apply, sprotisOp_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hinner, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · simp only [sprotisMatrix_apply, ↓reduceIte, zeroState, ket_apply]
    by_cases hy : y = zeroBitString n
    · subst hy
      simp only [↓reduceIte, mul_one, ← one_add_sprotisPhase]
      ring
    · simp [hy]
  · intro x _ hxy
    simp [sprotisMatrix_apply, Ne.symm hxy]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- `n`-qubit state-preparation conjugation identity (`main.tex:77`, Eq. `SPROTIS`):
if `W` prepares `ψ = W |0^n⟩`, then `R_ψ^φ = W R_{0^n}^φ W†`. -/
theorem sprotisOp_qubits_eq_conj (n : ℕ) (W : Matrix.unitaryGroup (Fin n → Bool) ℂ) (φ : ℝ) :
    sprotisOp (unitaryEquiv W (zeroState n))
      (by rw [LinearIsometryEquiv.norm_map, norm_zeroState]) φ =
      unitaryEquiv (W * sprotisMatrix n φ * W⁻¹) := by
  have hW_inv : (unitaryEquiv W).symm = unitaryEquiv W⁻¹ := by
    ext ψ y
    have h1 : unitaryEquiv W (unitaryEquiv W⁻¹ ψ) = ψ := by
      rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]
    have h2 := congrArg (fun v ↦ ((unitaryEquiv W).symm v).ofLp y) h1
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h2.symm
  rw [sprotisOp_eq_conj (unitaryEquiv W) (norm_zeroState n)
    (by rw [LinearIsometryEquiv.norm_map, norm_zeroState]) rfl φ]
  ext ψ y
  simp only [LinearIsometryEquiv.trans_apply, hW_inv, ← unitaryEquiv_sprotisMatrix,
    unitaryEquiv_mul, mul_assoc]

/-- Inner product of `|x⟩` with a state `ψ` is the coordinate `ψ_x`. -/
theorem inner_ket_left {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι)
    (ψ : EuclideanSpace ℂ ι) : ⟪ket x, ψ⟫_ℂ = ψ.ofLp x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Projective measurement onto `|ψ⟩⟨ψ|` implemented by applying `W†` and measuring in the
computational basis (`main.tex:134`): for `ψ = W |0^n⟩`, measuring `W† V |ψ⟩ = W† V W |0^n⟩`
yields `0^n` with probability `|⟨ψ | V | ψ⟩|²`. -/
theorem measureProb_proj_zeroState (n : ℕ)
    (W V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    measureProb (unitaryEquiv (W⁻¹ * V * W) (zeroState n)) {zeroBitString n} =
      ‖⟪unitaryEquiv W (zeroState n), unitaryEquiv V (unitaryEquiv W (zeroState n))⟫_ℂ‖ ^ 2 := by
  simp only [measureProb, Finset.sum_singleton]
  have hamp :
      (unitaryEquiv (W⁻¹ * V * W) (zeroState n)).ofLp (zeroBitString n) =
        ⟪unitaryEquiv W (zeroState n), unitaryEquiv V (unitaryEquiv W (zeroState n))⟫_ℂ := by
    rw [← inner_ket_left]
    change ⟪zeroState n, unitaryEquiv (W⁻¹ * V * W) (zeroState n)⟫_ℂ = _
    rw [← (unitaryEquiv W).inner_map_map]
    simp only [← unitaryEquiv_mul, mul_assoc, mul_inv_cancel_left]
  rw [hamp]

/-- `PMF` form of `measureProb_proj_zeroState` (`main.tex:134`). -/
theorem measure_proj_zeroState (n : ℕ)
    (W V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    measure (unitaryEquiv (W⁻¹ * V * W) (zeroState n))
      (by rw [LinearIsometryEquiv.norm_map, norm_zeroState]) (zeroBitString n) =
      ENNReal.ofReal
        (‖⟪unitaryEquiv W (zeroState n),
            unitaryEquiv V (unitaryEquiv W (zeroState n))⟫_ℂ‖ ^ 2) := by
  rw [measure_apply]
  have h := measureProb_proj_zeroState n W V
  simp only [measureProb, Finset.sum_singleton] at h
  rw [h]

/-! ### Controlled Unitaries and the Hadamard Test -/

/-- Equivalence splitting an `(n + 1)`-qubit bit string into its ancilla head and `n`-qubit tail. -/
private def headTailEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons (α := fun _ ↦ Bool) p.1 p.2
  invFun k := (k 0, Fin.tail k)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv k := by
    ext i
    exact Fin.cons_self_tail k ▸ rfl

/-- The `(n + 1)`-qubit controlled unitary `c-U` (`main.tex:39, 51, 65`) with ancilla control
wire `0` and `n`-qubit target register on wires `1, ..., n`. -/
noncomputable def controlledUnitary {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  ⟨Matrix.of fun y x ↦
    if y 0 = x 0 then
      if x 0 then (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (Fin.tail y) (Fin.tail x)
      else if Fin.tail y = Fin.tail x then 1 else 0
    else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    have hU : star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp U.2
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hsum :
        ∑ k : Fin (n + 1) → Bool,
          star (if k 0 = y 0 then
            if y 0 then (U : Matrix _ _ ℂ) (Fin.tail k) (Fin.tail y)
            else if Fin.tail k = Fin.tail y then 1 else 0 else 0) *
          (if k 0 = x 0 then
            if x 0 then (U : Matrix _ _ ℂ) (Fin.tail k) (Fin.tail x)
            else if Fin.tail k = Fin.tail x then 1 else 0 else 0) =
        if y 0 = x 0 then
          if x 0 then
            (star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (Fin.tail y) (Fin.tail x)
          else if Fin.tail y = Fin.tail x then 1 else 0
        else 0 := by
      rw [← Fintype.sum_equiv (headTailEquiv n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp only [headTailEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
      by_cases hyx0 : y 0 = x 0
      · simp only [hyx0, ↓reduceIte]
        rw [Finset.sum_eq_single (x 0)]
        · simp only [↓reduceIte]
          by_cases hx0 : x 0 = true
          · simp only [hx0, ↓reduceIte, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_apply]
          · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.sum_eq_single (Fin.tail x)]
            · by_cases hty : Fin.tail x = Fin.tail y
              · simp [hty]
              · simp [hty, Ne.symm hty]
            · intro b _ hb
              simp [hb]
            · intro hx
              exact absurd (Finset.mem_univ _) hx
        · intro b _ hbx
          simp [hbx]
        · intro hx
          exact absurd (Finset.mem_univ _) hx
      · simp only [hyx0, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hbx : b = x 0
        · have hby : b ≠ y 0 := fun h ↦ hyx0 (h.symm.trans hbx)
          simp [hby]
        · simp [hbx]
    rw [hsum, hU]
    by_cases hyx : y = x
    · subst hyx
      simp
    · simp only [hyx, ↓reduceIte]
      by_cases h0 : y 0 = x 0
      · have htail : Fin.tail y ≠ Fin.tail x := by
          intro ht
          apply hyx
          ext i
          refine Fin.cases h0 (fun j ↦ congrFun ht j) i
        simp [h0, htail]
      · simp [h0]⟩

/-- Matrix entry formula for `controlledUnitary`. -/
theorem controlledUnitary_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (y x : Fin (n + 1) → Bool) :
    (controlledUnitary U : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (Fin.tail y) (Fin.tail x)
        else if Fin.tail y = Fin.tail x then 1 else 0
      else 0 := by
  simp [controlledUnitary]

/-- `controlledUnitary` preserves the identity. -/
@[simp]
theorem controlledUnitary_one {n : ℕ} :
    controlledUnitary (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) = 1 := by
  apply Subtype.ext
  ext y x
  simp only [controlledUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    by_cases h0 : y 0 = x 0
    · have ht : Fin.tail y ≠ Fin.tail x := by
        intro h
        exact hyx (funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun h j) i)
      simp [h0, ht]
    · simp [h0]

/-- `controlledUnitary` is a monoid homomorphism: `c-(U V) = (c-U)(c-V)`. -/
theorem controlledUnitary_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    controlledUnitary (U * V) = controlledUnitary U * controlledUnitary V := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, controlledUnitary_apply]
  rw [← Fintype.sum_equiv (headTailEquiv n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [headTailEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_eq_single (x 0)]
    · simp only [↓reduceIte]
      by_cases hx0 : x 0 = true
      · simp [hx0]
      · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single (Fin.tail x)]
        · by_cases hty : Fin.tail y = Fin.tail x <;> simp [hty]
        · intro b _ hb
          simp [hb]
        · intro hx
          exact absurd (Finset.mem_univ _) hx
    · intro b _ hbx
      simp [hbx]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · simp only [h0, ↓reduceIte]
    refine (Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_).symm
    by_cases hbx : b = x 0
    · have hby : y 0 ≠ b := fun h ↦ h0 (h.trans hbx)
      simp [hby]
    · simp [hbx]

/-- Power compatibility of controlled unitaries: `c-(U^k) = (c-U)^k` (`main.tex:51`). -/
theorem controlledUnitary_pow {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (k : ℕ) :
    controlledUnitary (U ^ k) = (controlledUnitary U) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, controlledUnitary_mul, ih]

/-- Product state `|b⟩ ⊗ |ψ⟩` in `Cslib.Quantum.Qubits (n + 1)` with ancilla in `|b⟩`. -/
noncomputable def ancillaState {n : ℕ} (b : Bool) (ψ : Qubits n) : Qubits (n + 1) :=
  WithLp.toLp 2 fun x ↦ if x 0 = b then ψ.ofLp (Fin.tail x) else 0

/-- Applying `controlledUnitary U` to `φ` leaves the `y 0 = false` branch unchanged and applies
`U` to the `y 0 = true` branch. -/
theorem unitaryEquiv_controlledUnitary_apply {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (φ : Qubits (n + 1)) (y : Fin (n + 1) → Bool) :
    (unitaryEquiv (controlledUnitary U) φ).ofLp y =
      if y 0 then
        ∑ v : Fin n → Bool,
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (Fin.tail y) v *
            φ.ofLp (Fin.cons (α := fun _ ↦ Bool) true v)
      else φ.ofLp y := by
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, controlledUnitary_apply]
  rw [← Fintype.sum_equiv (headTailEquiv n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [headTailEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_eq_single (y 0)]
  · simp only [↓reduceIte]
    by_cases hy0 : y 0 = true
    · simp [hy0]
    · simp only [hy0, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single (Fin.tail y)]
      · simp only [↓reduceIte, one_mul]
        have hyf : y 0 = false := Bool.eq_false_iff.mpr hy0
        have hcons : Fin.cons (α := fun _ ↦ Bool) false (Fin.tail y) = y := by
          rw [← hyf, Fin.cons_self_tail]
        rw [hcons]
      · intro v _ hv
        simp [Ne.symm hv]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Single-qubit adjoint phase gate `S† = diag(1, -i)` used in the imaginary-part Hadamard test. -/
noncomputable def phaseSDag : Gate 1 :=
  ⟨Matrix.diagonal (fun x ↦ if x 0 then -Complex.I else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        by_cases hy0 : y 0 = true
        · simp [hy0]
        · simp [hy0]
      · simp [hyx, Ne.symm hyx]
    · intro b _ hbx
      simp [hbx]
    · intro hx
      exact absurd (Finset.mem_univ _) hx⟩

/-- Embedding of the single ancilla control wire `0` into `Fin (n + 1)`. -/
def ancillaWire (n : ℕ) : Fin 1 ↪ Fin (n + 1) :=
  ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩

/-- `ancillaWire n` maps the sole wire to `0`. -/
@[simp]
theorem ancillaWire_apply (n : ℕ) (i : Fin 1) : ancillaWire n i = 0 := by
  rfl

/-- The `(n + 1)`-qubit Hadamard gate placed on ancilla wire `0`. -/
noncomputable def ancillaHadamard (n : ℕ) : PlacedGate (n + 1) :=
  ⟨1, Gate.hadamard, ancillaWire n⟩

/-- The `(n + 1)`-qubit `S†` gate placed on ancilla wire `0`. -/
noncomputable def ancillaPhaseSDag (n : ℕ) : PlacedGate (n + 1) :=
  ⟨1, phaseSDag, ancillaWire n⟩

private theorem ancillaHadamard_eval_apply {n : ℕ} (φ : Qubits (n + 1))
    (y : Fin (n + 1) → Bool) :
    ((ancillaHadamard n).eval φ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (φ.ofLp (Fin.cons (α := fun _ ↦ Bool) false (Fin.tail y)) +
          (if y 0 then (-1 : ℂ) else 1) *
            φ.ofLp (Fin.cons (α := fun _ ↦ Bool) true (Fin.tail y))) := by
  simp only [PlacedGate.eval, ancillaHadamard, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply]
  have hcond (b : Bool) (v : Fin n → Bool) :
      (∀ j : Fin (n + 1),
          (¬∃ i : Fin 1, ancillaWire n i = j) → y j = (headTailEquiv n (b, v)) j) ↔
        v = Fin.tail y := by
    constructor
    · intro h
      ext j
      have hj := h j.succ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero j hi.symm)
      simpa [headTailEquiv, Fin.tail] using hj.symm
    · intro hv j
      refine Fin.cases ?_ (fun k _ ↦ by simp [headTailEquiv, hv, Fin.tail]) j
      intro hj
      exact absurd ⟨0, rfl⟩ hj
  rw [← Fintype.sum_equiv (headTailEquiv n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hstep (b : Bool) :
      ∑ v : Fin n → Bool,
        (if ∀ j, (¬∃ i, ancillaWire n i = j) → y j = (headTailEquiv n (b, v)) j then
          (Gate.hadamard : Matrix _ _ ℂ) (y ∘ ancillaWire n)
            (headTailEquiv n (b, v) ∘ ancillaWire n)
        else 0) * φ.ofLp (headTailEquiv n (b, v)) =
      (if y 0 && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        φ.ofLp (Fin.cons (α := fun _ ↦ Bool) b (Fin.tail y)) := by
    rw [Finset.sum_eq_single (Fin.tail y)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hcond b (Fin.tail y)).mpr rfl)),
        Gate.hadamard_apply]
      simp [headTailEquiv]
    · intro v _ hv
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hv ((hcond b v).mp h))), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Fintype.sum_bool, hstep true, hstep false]
  by_cases hy0 : y 0 = true <;> simp [hy0] <;> ring

private theorem ancillaPhaseSDag_eval_apply {n : ℕ} (φ : Qubits (n + 1))
    (y : Fin (n + 1) → Bool) :
    ((ancillaPhaseSDag n).eval φ).ofLp y =
      (if y 0 then -Complex.I else 1) * φ.ofLp y := by
  simp only [PlacedGate.eval, ancillaPhaseSDag, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    PlacedGate.matrix_apply]
  rw [Finset.sum_eq_single y]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ ↦ rfl))]
    simp [phaseSDag]
  · intro x _ hxy
    by_cases htail : ∀ j, (¬∃ i, ancillaWire n i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htail)]
      have h0 : y 0 ≠ x 0 := by
        intro h0
        apply hxy
        ext i
        refine Fin.cases h0.symm (fun k ↦ (htail k.succ (by
          rintro ⟨_, hi⟩; exact Fin.succ_ne_zero k hi.symm)).symm) i
      have hneq : (y ∘ ancillaWire n) ≠ (x ∘ ancillaWire n) := fun h ↦ h0 (congrFun h 0)
      simp [phaseSDag, hneq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htail), zero_mul]
  · intro hy
    exact absurd (Finset.mem_univ _) hy

/-- Final `(n + 1)`-qubit state of the real-part Hadamard test `H · (c-U) · H (|0⟩ ⊗ |ψ⟩)`
(`main.tex:37, 162`). -/
noncomputable def hadamardTestReState {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : Qubits (n + 1) :=
  (ancillaHadamard n).eval
    (unitaryEquiv (controlledUnitary U) ((ancillaHadamard n).eval (ancillaState false ψ)))

/-- Final `(n + 1)`-qubit state of the imaginary-part Hadamard test
`H · S† · (c-U) · H (|0⟩ ⊗ |ψ⟩)` (`main.tex:37, 162`). -/
noncomputable def hadamardTestImState {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : Qubits (n + 1) :=
  (ancillaHadamard n).eval
    ((ancillaPhaseSDag n).eval
      (unitaryEquiv (controlledUnitary U) ((ancillaHadamard n).eval (ancillaState false ψ))))

/-- The subset of `(n + 1)`-qubit computational basis outcomes with ancilla wire `0` equal to
`false` (`|0⟩`). -/
def ancillaZeroOutcomes (n : ℕ) : Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun x ↦ x 0 = false

private theorem norm_add_sq_sum {n : ℕ} (ψ : Qubits n) (φ : Qubits n) (c : ℂ) (hc : ‖c‖ = 1) :
    ∑ v : Fin n → Bool, ‖((1 / 2 : ℂ) * (ψ.ofLp v + c * φ.ofLp v))‖ ^ 2 =
      (‖ψ‖ ^ 2 + ‖φ‖ ^ 2 + 2 * (c * ⟪ψ, φ⟫_ℂ).re) / 4 := by
  have hterm (v : Fin n → Bool) :
      ‖((1 / 2 : ℂ) * (ψ.ofLp v + c * φ.ofLp v))‖ ^ 2 =
        (‖ψ.ofLp v‖ ^ 2 + ‖φ.ofLp v‖ ^ 2 + 2 * (c * (starRingEnd ℂ (ψ.ofLp v) * φ.ofLp v)).re) /
          4 := by
    rw [norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hhalf]
    have hsq : ‖ψ.ofLp v + c * φ.ofLp v‖ ^ 2 =
        ‖ψ.ofLp v‖ ^ 2 + ‖φ.ofLp v‖ ^ 2 +
          2 * (c * (starRingEnd ℂ (ψ.ofLp v) * φ.ofLp v)).re := by
      have hns := Complex.normSq_add (ψ.ofLp v) (c * φ.ofLp v)
      simp only [Complex.normSq_eq_norm_sq, norm_mul, hc, one_mul] at hns
      rw [hns]
      have hre : (ψ.ofLp v * starRingEnd ℂ (c * φ.ofLp v)).re =
          (c * (starRingEnd ℂ (ψ.ofLp v) * φ.ofLp v)).re := by
        have hconj : starRingEnd ℂ (ψ.ofLp v * starRingEnd ℂ (c * φ.ofLp v)) =
            c * (starRingEnd ℂ (ψ.ofLp v) * φ.ofLp v) := by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [← hconj, Complex.conj_re]
      rw [hre]
    rw [hsq]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.mul_sum]
  rw [← EuclideanSpace.norm_sq_eq ψ, ← EuclideanSpace.norm_sq_eq φ]
  have hinner : ⟪ψ, φ⟫_ℂ = ∑ v : Fin n → Bool, starRingEnd ℂ (ψ.ofLp v) * φ.ofLp v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [mul_comm]
  rw [hinner]

/-- Real-part Hadamard test probability (`main.tex:37, 162`): measuring ancilla wire `0` of
`hadamardTestReState U ψ` gives `0` with probability `(1 + Re ⟨ψ | U | ψ⟩) / 2`. -/
theorem hadamardTestRe_measureProb {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    measureProb (hadamardTestReState U ψ) (ancillaZeroOutcomes n) =
      (1 + (⟪ψ, unitaryEquiv U ψ⟫_ℂ).re) / 2 := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hamp (v : Fin n → Bool) :
      (hadamardTestReState U ψ).ofLp (Fin.cons (α := fun _ ↦ Bool) false v) =
        (1 / 2 : ℂ) * (ψ.ofLp v + (unitaryEquiv U ψ).ofLp v) := by
    simp only [hadamardTestReState]
    rw [ancillaHadamard_eval_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [unitaryEquiv_controlledUnitary_apply, unitaryEquiv_controlledUnitary_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ancillaHadamard_eval_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hsum :
        ∑ w : Fin n → Bool,
          (U : Matrix _ _ ℂ) v w *
            ((ancillaHadamard n).eval (ancillaState false ψ)).ofLp
              (Fin.cons (α := fun _ ↦ Bool) true w) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U ψ).ofLp v := by
      simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ancillaHadamard_eval_apply]
      simp only [Fin.cons_zero, Fin.tail_cons, ↓reduceIte, ancillaState, Bool.true_eq_false,
        mul_zero, add_zero]
      ring
    rw [hsum]
    simp only [ancillaState, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, Bool.true_eq_false,
      add_zero]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U ψ).ofLp v)
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (ψ.ofLp v + (unitaryEquiv U ψ).ofLp v) := by ring
      _ = (1 / 2 : ℂ) * (ψ.ofLp v + (unitaryEquiv U ψ).ofLp v) := by rw [hsqrt]
  rw [measureProb]
  have hbij :
      ∑ y ∈ ancillaZeroOutcomes n, ‖(hadamardTestReState U ψ).ofLp y‖ ^ 2 =
        ∑ v : Fin n → Bool,
          ‖(hadamardTestReState U ψ).ofLp (Fin.cons (α := fun _ ↦ Bool) false v)‖ ^ 2 := by
    refine Finset.sum_bij (fun y _ ↦ Fin.tail y) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ htail
      have h1 : y₁ 0 = false := (Finset.mem_filter.mp hy₁).2
      have h2 : y₂ 0 = false := (Finset.mem_filter.mp hy₂).2
      ext i
      exact Fin.cases (h1.trans h2.symm) (fun j ↦ congrFun htail j) i
    · intro v _
      exact ⟨Fin.cons (α := fun _ ↦ Bool) false v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Fin.tail_cons _ _⟩
    · intro y hy
      have h0 : y 0 = false := (Finset.mem_filter.mp hy).2
      have heq : Fin.cons (α := fun _ ↦ Bool) false (Fin.tail y) = y := by
        rw [← h0, Fin.cons_self_tail]
      rw [heq]
  rw [hbij]
  simp_rw [hamp]
  have h1 := norm_add_sq_sum ψ (unitaryEquiv U ψ) 1 (by simp)
  simp only [one_mul] at h1
  rw [h1, LinearIsometryEquiv.norm_map, hψ]
  ring

/-- Imaginary-part Hadamard test probability (`main.tex:37, 162`): measuring ancilla wire `0` of
`hadamardTestImState U ψ` gives `0` with probability `(1 + Im ⟨ψ | U | ψ⟩) / 2`. -/
theorem hadamardTestIm_measureProb {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    measureProb (hadamardTestImState U ψ) (ancillaZeroOutcomes n) =
      (1 + (⟪ψ, unitaryEquiv U ψ⟫_ℂ).im) / 2 := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hamp (v : Fin n → Bool) :
      (hadamardTestImState U ψ).ofLp (Fin.cons (α := fun _ ↦ Bool) false v) =
        (1 / 2 : ℂ) * (ψ.ofLp v + (-Complex.I) * (unitaryEquiv U ψ).ofLp v) := by
    simp only [hadamardTestImState]
    rw [ancillaHadamard_eval_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [ancillaPhaseSDag_eval_apply, ancillaPhaseSDag_eval_apply]
    simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [unitaryEquiv_controlledUnitary_apply, unitaryEquiv_controlledUnitary_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ancillaHadamard_eval_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hsum :
        ∑ w : Fin n → Bool,
          (U : Matrix _ _ ℂ) v w *
            ((ancillaHadamard n).eval (ancillaState false ψ)).ofLp
              (Fin.cons (α := fun _ ↦ Bool) true w) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U ψ).ofLp v := by
      simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ancillaHadamard_eval_apply]
      simp only [Fin.cons_zero, Fin.tail_cons, ↓reduceIte, ancillaState, Bool.true_eq_false,
        mul_zero, add_zero]
      ring
    rw [hsum]
    simp only [ancillaState, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, Bool.true_eq_false,
      add_zero]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v +
            -Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv U ψ).ofLp v))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (ψ.ofLp v + (-Complex.I) * (unitaryEquiv U ψ).ofLp v) := by ring
      _ = (1 / 2 : ℂ) * (ψ.ofLp v + (-Complex.I) * (unitaryEquiv U ψ).ofLp v) := by rw [hsqrt]
  rw [measureProb]
  have hbij :
      ∑ y ∈ ancillaZeroOutcomes n, ‖(hadamardTestImState U ψ).ofLp y‖ ^ 2 =
        ∑ v : Fin n → Bool,
          ‖(hadamardTestImState U ψ).ofLp (Fin.cons (α := fun _ ↦ Bool) false v)‖ ^ 2 := by
    refine Finset.sum_bij (fun y _ ↦ Fin.tail y) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ htail
      have h1 : y₁ 0 = false := (Finset.mem_filter.mp hy₁).2
      have h2 : y₂ 0 = false := (Finset.mem_filter.mp hy₂).2
      ext i
      exact Fin.cases (h1.trans h2.symm) (fun j ↦ congrFun htail j) i
    · intro v _
      exact ⟨Fin.cons (α := fun _ ↦ Bool) false v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Fin.tail_cons _ _⟩
    · intro y hy
      have h0 : y 0 = false := (Finset.mem_filter.mp hy).2
      have heq : Fin.cons (α := fun _ ↦ Bool) false (Fin.tail y) = y := by
        rw [← h0, Fin.cons_self_tail]
      rw [heq]
  rw [hbij]
  simp_rw [hamp]
  have h1 := norm_add_sq_sum ψ (unitaryEquiv U ψ) (-Complex.I) (by simp)
  rw [h1, LinearIsometryEquiv.norm_map, hψ]
  have hre : (-Complex.I * ⟪ψ, unitaryEquiv U ψ⟫_ℂ).re = (⟪ψ, unitaryEquiv U ψ⟫_ℂ).im := by
    simp
  rw [hre]
  ring

end Papers.arxiv_2507_23716

end
