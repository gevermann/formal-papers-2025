module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chiaro, Yaxing Zhang, "Active Leakage
   Cancellation in Single Qubit Gates", arXiv:2503.14731, https://arxiv.org/abs/2503.14731, DOI:
   https://doi.org/10.1103/4kz9-w97h. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active Leakage Cancellation in Single Qubit Gates — Shared Core Definitions

Shared mathematical definitions and basic API lemmas for the Lean 4 formalization of
Ben Chiaro and Yaxing Zhang, *"Active Leakage Cancellation in Single Qubit Gates"*
(`arXiv:2503.14731`, DOI: `10.1103/4kz9-w97h`).

## Main definitions

* `bosonicAnnih`, `bosonicCreate`, `numberOp`, `kerrOp`: truncated bosonic ladder, number, and
  Kerr operators on `Matrix (Fin N) (Fin N) ℂ` (`main.tex:54`).
* `rwaHamiltonian`: rotating-frame RWA Hamiltonian `H(t) / h` from Eq. (1)
  (`eq:hamiltonian`, `main.tex:58-59`).
* `mainDrive`, `alcDrive`, `raisedCosine`: primary DRAG drive, active leakage cancellation (ALC)
  drive, and full raised-cosine pulse envelope (`eq:main_drive`, `eq:raised_cosine`,
  `eq:AL_drive`, `main.tex:65, 71, 77`).
* `pauliX`, `idealBlochUnitary`: Pauli `X` matrix via `TauCeti.pauli` and the ideal
  single-qubit `X`-rotation unitary `R_x(θ) = exp(-i (θ / 2) σ_x)` in `SU(2)`.
-/

public section

namespace Papers.arxiv_2503_14731

open Complex Matrix Real
open scoped Matrix ComplexConjugate

/-! ### Truncated bosonic operators and RWA Hamiltonian -/

/-- Truncated bosonic annihilation operator `a` on an `N`-level Fock space, acting as
`a |k⟩ = √k |k - 1⟩` for `1 ≤ k < N` and `a |0⟩ = 0` (`main.tex:54`). -/
noncomputable def bosonicAnnih (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ if j.val + 1 = k.val then (Real.sqrt k.val : ℂ) else 0

/-- Truncated bosonic creation operator `a†` on an `N`-level Fock space (`main.tex:54`). -/
noncomputable def bosonicCreate (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (bosonicAnnih N)ᴴ

/-- Truncated bosonic number operator `a† a` (`main.tex:54`). -/
noncomputable def numberOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  bosonicCreate N * bosonicAnnih N

/-- Truncated Kerr anharmonicity operator `(a†)² a²` (`main.tex:54`). -/
noncomputable def kerrOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  bosonicCreate N ^ 2 * bosonicAnnih N ^ 2

/-- Rotating-frame RWA Hamiltonian `H(t) / h` from Eq. (1) (`eq:hamiltonian`, `main.tex:58-59`)
for total complex drive envelope `Ω(t) = Ω_main(t) + Ω_alc(t)`. -/
noncomputable def rwaHamiltonian (N : ℕ) (η : ℝ) (Ω : ℝ → ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  -((η / 2 : ℝ) : ℂ) • kerrOp N +
    ((1 / 2 : ℂ) * Ω t) • bosonicAnnih N +
    ((1 / 2 : ℂ) * conj (Ω t)) • bosonicCreate N

/-! ### Primary DRAG drive, ALC drive, and raised-cosine pulse envelope -/

/-- Complex envelope `Ω_main(t)` of the primary DRAG drive (`eq:main_drive`, `main.tex:65`). -/
noncomputable def mainDrive (F : ℝ → ℝ) (A_main α Δ δ_main t : ℝ) : ℂ :=
  (A_main : ℂ) * ((F t : ℂ) + I * ((α / (2 * π * Δ) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ)) *
    Complex.exp ((2 * π * δ_main * t : ℝ) * I)

/-- Complex envelope `Ω_alc(t)` of the active leakage cancellation drive (`eq:AL_drive`,
`main.tex:77`). -/
noncomputable def alcDrive (F : ℝ → ℝ) (A_alc δ_alc φ_alc t : ℝ) : ℂ :=
  I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
    Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I)

/-- Full raised-cosine pulse envelope `F(t)` supported on `[-t_gate / 2, t_gate / 2]`
(`eq:raised_cosine`, `main.tex:71-73`). -/
noncomputable def raisedCosine (t_gate t : ℝ) : ℝ :=
  if |t| ≤ t_gate / 2 then 1 - Real.cos (2 * π * (t + t_gate / 2) / t_gate) else 0

/-! ### Pauli X and ideal single-qubit X-rotation unitary -/

/-- Pauli X matrix `σ_x` in `Matrix (Fin 2) (Fin 2) ℂ` via `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Ideal single-qubit `X`-rotation unitary `R_x(θ) = exp(-i (θ / 2) σ_x)` in `SU(2)`. -/
noncomputable def idealBlochUnitary (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (((-(θ / 2) : ℝ) * I) • pauliX)

/-! ### Semantic API lemmas -/

/-- Entry formula for the truncated bosonic annihilation operator. -/
theorem bosonicAnnih_apply (N : ℕ) (j k : Fin N) :
    bosonicAnnih N j k = if j.val + 1 = k.val then (Real.sqrt k.val : ℂ) else 0 := by
  rfl

/-- Entry formula for the truncated bosonic creation operator. -/
theorem bosonicCreate_apply (N : ℕ) (j k : Fin N) :
    bosonicCreate N j k = if k.val + 1 = j.val then (Real.sqrt j.val : ℂ) else 0 := by
  simp only [bosonicCreate, Matrix.conjTranspose_apply, bosonicAnnih_apply]
  split_ifs with h
  · exact Complex.conj_ofReal _
  · exact star_zero ℂ

/-- The conjugate transpose of `bosonicAnnih N` is `bosonicCreate N`. -/
theorem bosonicAnnih_conjTranspose (N : ℕ) : (bosonicAnnih N)ᴴ = bosonicCreate N := by
  rfl

/-- The conjugate transpose of `bosonicCreate N` is `bosonicAnnih N`. -/
@[simp]
theorem bosonicCreate_conjTranspose (N : ℕ) : (bosonicCreate N)ᴴ = bosonicAnnih N := by
  exact Matrix.conjTranspose_conjTranspose _

/-- The number operator `a† a` is diagonal with eigenvalues `0, 1, …, N - 1`. -/
theorem numberOp_eq_diagonal (N : ℕ) :
    numberOp N = Matrix.diagonal (fun n : Fin N ↦ (n.val : ℂ)) := by
  ext i j
  simp only [numberOp, Matrix.mul_apply, bosonicCreate_apply, bosonicAnnih_apply,
    Matrix.diagonal_apply]
  by_cases hi : i.val = 0
  · have hsum : ∑ k : Fin N,
        (if k.val + 1 = i.val then (Real.sqrt i.val : ℂ) else 0) *
          (if k.val + 1 = j.val then (Real.sqrt j.val : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : k.val + 1 ≠ i.val := by omega
      simp [hne]
    rw [hsum]
    split_ifs with hij
    · simp [hi]
    · rfl
  · let k₀ : Fin N := ⟨i.val - 1, by omega⟩
    have hk₀ : k₀.val + 1 = i.val := by simp [k₀]; omega
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀, ↓reduceIte]
      split_ifs with hkj hij hij
      · rw [hij, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      · exfalso
        apply hij
        ext
        omega
      · exfalso
        exact hkj (congrArg Fin.val hij)
      · ring
    · intro k _ hkne
      have hne : k.val + 1 ≠ i.val := by
        intro h
        apply hkne
        ext
        simp only [k₀]
        omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ k₀) h

/-- The Kerr operator `(a†)² a²` is diagonal with eigenvalues `n(n - 1)` for `0 ≤ n < N`. -/
theorem kerrOp_eq_diagonal (N : ℕ) :
    kerrOp N = Matrix.diagonal (fun n : Fin N ↦ ((n.val * (n.val - 1) : ℕ) : ℂ)) := by
  have ha2 : ∀ j k : Fin N, (bosonicAnnih N ^ 2) j k =
      if j.val + 2 = k.val then (Real.sqrt (k.val * (k.val - 1) : ℕ) : ℂ) else 0 := by
    intro j k
    rw [sq, Matrix.mul_apply]
    simp only [bosonicAnnih_apply]
    by_cases hjk : j.val + 2 = k.val
    · let m : Fin N := ⟨j.val + 1, by omega⟩
      rw [Finset.sum_eq_single m]
      · have hm1 : j.val + 1 = m.val := rfl
        have hm2 : m.val + 1 = k.val := by simp [m]; omega
        simp only [hm1, hm2, ↓reduceIte, hjk]
        have hmval : (m.val : ℝ) = ((k.val - 1 : ℕ) : ℝ) := by
          simp only [m]
          exact_mod_cast (by omega : j.val + 1 = k.val - 1)
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), hmval]
        congr 1
        rw [Nat.cast_mul, mul_comm]
      · intro x _ hxm
        have hne : j.val + 1 ≠ x.val := by
          intro h
          apply hxm
          ext
          exact h.symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ m) h
    · simp only [hjk, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : j.val + 1 = x.val
      · have h2 : x.val + 1 ≠ k.val := by omega
        simp [h1, h2]
      · simp [h1]
  have hac2 : ∀ i j : Fin N, (bosonicCreate N ^ 2) i j =
      if j.val + 2 = i.val then (Real.sqrt (i.val * (i.val - 1) : ℕ) : ℂ) else 0 := by
    intro i j
    have hct : bosonicCreate N ^ 2 = (bosonicAnnih N ^ 2)ᴴ := by
      rw [sq, sq, ← bosonicAnnih_conjTranspose, Matrix.conjTranspose_mul]
    rw [hct, Matrix.conjTranspose_apply, ha2 j i]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero ℂ
  ext i j
  simp only [kerrOp, Matrix.mul_apply, hac2, ha2, Matrix.diagonal_apply]
  by_cases hi : i.val < 2
  · have hsum : ∑ k : Fin N,
        (if k.val + 2 = i.val then (Real.sqrt (i.val * (i.val - 1) : ℕ) : ℂ) else 0) *
          (if k.val + 2 = j.val then (Real.sqrt (j.val * (j.val - 1) : ℕ) : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : k.val + 2 ≠ i.val := by omega
      simp [hne]
    rw [hsum]
    split_ifs with hij
    · have hzero : i.val * (i.val - 1) = 0 := by
        interval_cases i.val <;> simp
      simp [hzero]
    · rfl
  · let k₀ : Fin N := ⟨i.val - 2, by omega⟩
    have hk₀ : k₀.val + 2 = i.val := by simp [k₀]; omega
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀, ↓reduceIte]
      split_ifs with hkj hij hij
      · rw [hij, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      · exfalso
        apply hij
        ext
        omega
      · exfalso
        exact hkj (congrArg Fin.val hij)
      · ring
    · intro k _ hkne
      have hne : k.val + 2 ≠ i.val := by
        intro h
        apply hkne
        ext
        simp only [k₀]
        omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ k₀) h

/-- The number operator is Hermitian. -/
theorem numberOp_isHermitian (N : ℕ) : (numberOp N).IsHermitian := by
  rw [numberOp_eq_diagonal]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- The Kerr operator is Hermitian. -/
theorem kerrOp_isHermitian (N : ℕ) : (kerrOp N).IsHermitian := by
  rw [kerrOp_eq_diagonal]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- Explicit expansion of `rwaHamiltonian` in terms of Kerr and ladder operators. -/
theorem rwaHamiltonian_eq (N : ℕ) (η : ℝ) (Ω : ℝ → ℂ) (t : ℝ) :
    rwaHamiltonian N η Ω t =
      -((η / 2 : ℝ) : ℂ) • kerrOp N +
        ((1 / 2 : ℂ) * Ω t) • bosonicAnnih N +
        ((1 / 2 : ℂ) * conj (Ω t)) • bosonicCreate N := by
  rfl

/-- Action of the 3-level RWA Hamiltonian on the `|2⟩` component of a qutrit state vector
(`main.tex:174-176`). -/
theorem rwaHamiltonian_mulVec_two (η : ℝ) (Ω : ℝ → ℂ) (t : ℝ) (ψ : Fin 3 → ℂ) :
    (rwaHamiltonian 3 η Ω t *ᵥ ψ) 2 =
      -(η : ℂ) * ψ 2 + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * conj (Ω t) * ψ 1 := by
  rw [rwaHamiltonian_eq, Matrix.add_mulVec, Matrix.add_mulVec]
  simp only [Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, kerrOp_eq_diagonal,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, bosonicAnnih_apply, bosonicCreate_apply,
    Matrix.diagonal_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Formula for the primary DRAG drive envelope `mainDrive`. -/
theorem mainDrive_eq (F : ℝ → ℝ) (A_main α Δ δ_main t : ℝ) :
    mainDrive F A_main α Δ δ_main t =
      (A_main : ℂ) * ((F t : ℂ) + I * ((α / (2 * π * Δ) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ)) *
        Complex.exp ((2 * π * δ_main * t : ℝ) * I) := by
  rfl

/-- Formula for the ALC drive envelope `alcDrive`. -/
theorem alcDrive_eq (F : ℝ → ℝ) (A_alc δ_alc φ_alc t : ℝ) :
    alcDrive F A_alc δ_alc φ_alc t =
      I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
        Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I) := by
  rfl

/-- Shifting the ALC phase by `π` is equivalent to negating the ALC drive amplitude. -/
theorem alcDrive_add_pi (F : ℝ → ℝ) (A_alc δ_alc φ_alc t : ℝ) :
    alcDrive F (-A_alc) δ_alc (φ_alc + π) t = alcDrive F A_alc δ_alc φ_alc t := by
  rw [alcDrive_eq, alcDrive_eq]
  have hexp : Complex.exp ((2 * π * δ_alc * t + (φ_alc + π) : ℝ) * I) =
      -Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I) := by
    push_cast
    rw [show (2 * (π : ℂ) * δ_alc * t + (φ_alc + π)) * I =
        (2 * (π : ℂ) * δ_alc * t + φ_alc) * I + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hexp]
  push_cast
  ring

/-- Value of `raisedCosine t_gate t` inside the pulse support `|t| ≤ t_gate / 2`. -/
theorem raisedCosine_of_abs_le {t_gate t : ℝ} (ht : |t| ≤ t_gate / 2) :
    raisedCosine t_gate t = 1 - Real.cos (2 * π * (t + t_gate / 2) / t_gate) := by
  simp [raisedCosine, ht]

/-- Value of `raisedCosine t_gate t` outside the pulse support `t_gate / 2 < |t|`. -/
theorem raisedCosine_of_abs_gt {t_gate t : ℝ} (ht : t_gate / 2 < |t|) :
    raisedCosine t_gate t = 0 := by
  simp [raisedCosine, not_le.mpr ht]

/-- Entry formula for the Pauli X matrix `pauliX`. -/
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by
  have h : pauliX = !![(0 : ℂ), 1; 1, 0] := by
    simp [pauliX, TauCeti.pauli_apply]
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliX` squares to the identity matrix. -/
theorem pauliX_sq : pauliX ^ 2 = 1 := by
  rw [sq, pauliX, TauCeti.pauli_mul_self]
  simp only [dotProduct, Fin.sum_univ_three]
  norm_num

/-- `pauliX` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli ![1, 0, 0]

/-- Explicit matrix formula `R_x(θ) = cos(θ/2) I - i sin(θ/2) σ_x` for `idealBlochUnitary θ`. -/
theorem idealBlochUnitary_eq (θ : ℝ) :
    idealBlochUnitary θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (I * (Real.sin (θ / 2) : ℂ)) • pauliX := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • P
  have hPPinv : P * Pinv = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  have hPinvP : Pinv * P = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  have hPunit : IsUnit P := isUnit_iff_exists.mpr ⟨Pinv, hPPinv, hPinvP⟩
  have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  let d : Fin 2 → ℂ := fun i ↦ if i = 0 then (-(θ / 2) : ℝ) * I else ((θ / 2) : ℝ) * I
  have hdiag : (((-(θ / 2) : ℝ) * I) • pauliX) = P * Matrix.diagonal d * P⁻¹ := by
    rw [hPinv_eq]
    ext i j
    simp only [P, Pinv, d, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, pauliX_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  rw [idealBlochUnitary, hdiag, Matrix.exp_conj P (Matrix.diagonal d) hPunit,
    Matrix.exp_diagonal d, hPinv_eq]
  have hexp_eval : ∀ k : Fin 2, NormedSpace.exp d k = Complex.exp (d k) := by
    intro k
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (f := Pi.evalRingHom (fun _ : Fin 2 ↦ ℂ) k) (continuous_apply k) d
  have hcos : (Real.cos (θ / 2) : ℂ) = (Complex.exp (d 0) + Complex.exp (d 1)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [d, ↓reduceIte, Fin.isValue, one_ne_zero]
    congr 1
    rw [add_comm]
    congr 2
    push_cast
    ring
  have hsin : I * (Real.sin (θ / 2) : ℂ) = (Complex.exp (d 1) - Complex.exp (d 0)) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [d, ↓reduceIte, Fin.isValue, one_ne_zero]
    have harg0 : ((-(θ / 2) : ℝ) : ℂ) * I = -(((θ / 2 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [harg0, neg_mul]
    set e1 := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
    set e0 := Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I))
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * (e0 - e1) * hI2
  ext i j
  simp only [P, Pinv, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.one_apply, pauliX_apply, smul_eq_mul, Fin.sum_univ_two,
    hexp_eval, hcos, hsin]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      and_self, and_false, false_and] <;> ring

/-- Multiplicative homomorphism property `R_x(θ₁ + θ₂) = R_x(θ₁) R_x(θ₂)`. -/
theorem idealBlochUnitary_add (θ₁ θ₂ : ℝ) :
    idealBlochUnitary (θ₁ + θ₂) = idealBlochUnitary θ₁ * idealBlochUnitary θ₂ := by
  rw [idealBlochUnitary_eq, idealBlochUnitary_eq, idealBlochUnitary_eq]
  have h1 : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) -
        (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add]
    push_cast
    ring
  have h2 : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.sin (θ₁ / 2) : ℂ) * (Real.cos (θ₂ / 2) : ℂ) +
        (Real.cos (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]
    push_cast
    ring
  rw [h1, h2]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← sq, pauliX_sq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    -(Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
      Complex.I_sq

/-- `idealBlochUnitary 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem idealBlochUnitary_zero : idealBlochUnitary 0 = 1 := by
  simp [idealBlochUnitary_eq]

/-- `idealBlochUnitary θ` belongs to `SU(2)`. -/
theorem idealBlochUnitary_mem_specialUnitaryGroup (θ : ℝ) :
    idealBlochUnitary θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have hct : star (idealBlochUnitary θ) = idealBlochUnitary (-θ) := by
      rw [idealBlochUnitary_eq, idealBlochUnitary_eq]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, pauliX_isHermitian.eq, star_def, Complex.conj_ofReal, map_mul,
        Complex.conj_I, neg_div, Real.cos_neg, Real.sin_neg]
      ext i j
      simp [Matrix.sub_apply, Matrix.smul_apply]
    rw [hct, ← idealBlochUnitary_add]
    simp
  · rw [idealBlochUnitary_eq, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliX_apply, smul_eq_mul]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

end Papers.arxiv_2503_14731
