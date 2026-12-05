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
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2503_14731.Defs

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lab-Frame and Rotating-Frame Transmon Hamiltonians (Section 2 & Appendix A)

Formalizes the Kerr nonlinear oscillator (transmon) energy spectrum, the lab-frame Hamiltonian
(`eq:H_lab`, `main.tex:151-155`), the unitary transformation to the frame rotating at qubit
frequency `f₁₀`, and the exact decomposition into the rotating-wave approximation (RWA)
Hamiltonian (`eq:hamiltonian`, `main.tex:56-59`) plus counter-rotating terms oscillating at
`±2 f₁₀`.

## Main definitions

* `bareTransmonHamiltonian`, `transmonEnergy`: bare Kerr oscillator Hamiltonian and Fock energies
  (`main.tex:54`).
* `rotFrameUnitary`: rotating-frame unitary `U(t) = exp(-i 2π f₁₀ t a† a)` (`main.tex:55, 156`).
* `labDrive`, `labHamiltonian`: real lab-frame microwave drive and Hamiltonian (`eq:H_lab`,
  `main.tex:151-155`).
* `counterRotHamiltonian`: counter-rotating terms dropped under the RWA (`main.tex:55, 156`).

## Main results

* `bareTransmonHamiltonian_eq_diagonal`, `transmonEnergy_anharmonicity`: transmon level energies
  and anharmonicity relation `η = f₁₀ - f₂₁` (`main.tex:54`).
* `labDrive_eq_envelope_real_part`: exact decomposition of the real lab-frame drive into complex
  rotating envelopes `Ω_main + Ω_alc` (`eq:H_lab`, `eq:main_drive`, `eq:AL_drive`).
* `lab_to_rotating_frame_decomposition`: exact rotating-frame transformation of `eq:H_lab` into
  `eq:hamiltonian` plus counter-rotating terms (`main.tex:151-156`).
* `schrodinger_rotating_frame`: equivalence between the lab-frame and rotating-frame Schrödinger
  equations.
-/

public section

namespace Papers.arxiv_2503_14731

open Complex Matrix Real
open scoped Matrix ComplexConjugate

/-! ### Definitions -/

/-- Bare Kerr nonlinear oscillator (transmon) Hamiltonian `H_q / h = f₁₀ a† a - (η / 2) (a†)² a²`
(`main.tex:54`). -/
noncomputable def bareTransmonHamiltonian (N : ℕ) (f₁₀ η : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (f₁₀ : ℂ) • numberOp N - ((η / 2 : ℝ) : ℂ) • kerrOp N

/-- Bare energy (in frequency units `Eₙ / h`) of the `n`-th transmon Fock state (`main.tex:54`). -/
noncomputable def transmonEnergy (f₁₀ η : ℝ) (n : ℕ) : ℝ :=
  f₁₀ * n - (η / 2) * (n * (n - 1) : ℕ)

/-- Rotating-frame unitary `U(t) = exp(-i 2π f₁₀ t a† a)` transforming from the frame rotating at
frequency `f₁₀` to the lab frame (`main.tex:55, 156`). -/
noncomputable def rotFrameUnitary (N : ℕ) (f₁₀ t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (((-2 * π * f₁₀ * t : ℝ) * I) • numberOp N)

/-- Real-valued microwave drive signal in the lab frame from Appendix A (`eq:H_lab`,
`main.tex:152-153`), including an optional ALC phase offset `φ_alc` (set to `0` in `eq:H_lab`). -/
noncomputable def labDrive (F : ℝ → ℝ) (A_main α Δ f_main A_alc δ_alc f_alc φ_alc t : ℝ) : ℝ :=
  A_main * F t * Real.cos (2 * π * f_main * t) -
    A_main * (α / (2 * π * Δ)) * deriv F t * Real.sin (2 * π * f_main * t) -
    A_alc * (1 / (2 * π * δ_alc)) * deriv F t * Real.sin (2 * π * f_alc * t + φ_alc)

/-- Lab-frame Hamiltonian `H_lab(t) / h` of the driven transmon (`eq:H_lab`,
`main.tex:151-155`). -/
noncomputable def labHamiltonian (N : ℕ) (f₁₀ η : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  bareTransmonHamiltonian N f₁₀ η + (u t : ℂ) • (bosonicAnnih N + bosonicCreate N)

/-- Counter-rotating terms dropped in the rotating-wave approximation when transforming `eq:H_lab`
into `eq:hamiltonian` (`main.tex:55, 156`). -/
noncomputable def counterRotHamiltonian (N : ℕ) (f₁₀ : ℝ) (Ω : ℝ → ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℂ) * Ω t * Complex.exp ((4 * π * f₁₀ * t : ℝ) * I)) • bosonicCreate N +
    ((1 / 2 : ℂ) * conj (Ω t) * Complex.exp ((-4 * π * f₁₀ * t : ℝ) * I)) • bosonicAnnih N

/-! ### Bare transmon spectrum and Hermiticity -/

/-- The bare transmon Hamiltonian is diagonal in the Fock basis with eigenvalues
`transmonEnergy f₁₀ η n`. -/
theorem bareTransmonHamiltonian_eq_diagonal (N : ℕ) (f₁₀ η : ℝ) :
    bareTransmonHamiltonian N f₁₀ η =
      Matrix.diagonal (fun n : Fin N ↦ (transmonEnergy f₁₀ η n.val : ℂ)) := by
  ext i j
  simp only [bareTransmonHamiltonian, numberOp_eq_diagonal, kerrOp_eq_diagonal, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, transmonEnergy]
  split_ifs
  · push_cast
    ring
  · ring

/-- The `|0⟩ → |1⟩` transition frequency is `f₁₀` (`main.tex:54`). -/
theorem transmonEnergy_transition_zero_one (f₁₀ η : ℝ) :
    transmonEnergy f₁₀ η 1 - transmonEnergy f₁₀ η 0 = f₁₀ := by
  simp [transmonEnergy]

/-- The `|1⟩ → |2⟩` transition frequency is `f₂₁ = f₁₀ - η` (`main.tex:54`). -/
theorem transmonEnergy_transition_one_two (f₁₀ η : ℝ) :
    transmonEnergy f₁₀ η 2 - transmonEnergy f₁₀ η 1 = f₁₀ - η := by
  simp [transmonEnergy]
  ring

/-- The anharmonicity satisfies `η = f₁₀ - f₂₁` (`main.tex:54`). -/
theorem transmonEnergy_anharmonicity (f₁₀ η : ℝ) :
    (transmonEnergy f₁₀ η 1 - transmonEnergy f₁₀ η 0) -
      (transmonEnergy f₁₀ η 2 - transmonEnergy f₁₀ η 1) = η := by
  rw [transmonEnergy_transition_zero_one, transmonEnergy_transition_one_two]
  ring

/-- The bare transmon Hamiltonian is Hermitian. -/
theorem bareTransmonHamiltonian_isHermitian (N : ℕ) (f₁₀ η : ℝ) :
    (bareTransmonHamiltonian N f₁₀ η).IsHermitian := by
  rw [bareTransmonHamiltonian_eq_diagonal]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- The lab-frame Hamiltonian is Hermitian for any real drive `u`. -/
theorem labHamiltonian_isHermitian (N : ℕ) (f₁₀ η : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    (labHamiltonian N f₁₀ η u t).IsHermitian := by
  change (bareTransmonHamiltonian N f₁₀ η + (u t : ℂ) • (bosonicAnnih N + bosonicCreate N))ᴴ =
    bareTransmonHamiltonian N f₁₀ η + (u t : ℂ) • (bosonicAnnih N + bosonicCreate N)
  rw [Matrix.conjTranspose_add, (bareTransmonHamiltonian_isHermitian N f₁₀ η).eq,
    Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal, Matrix.conjTranspose_add,
    bosonicAnnih_conjTranspose, bosonicCreate_conjTranspose, add_comm (bosonicCreate N)]

/-- The rotating-frame RWA Hamiltonian (`eq:hamiltonian`) is Hermitian. -/
theorem rwaHamiltonian_isHermitian (N : ℕ) (η : ℝ) (Ω : ℝ → ℂ) (t : ℝ) :
    (rwaHamiltonian N η Ω t).IsHermitian := by
  change (rwaHamiltonian N η Ω t)ᴴ = rwaHamiltonian N η Ω t
  rw [rwaHamiltonian_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    (kerrOp_isHermitian N).eq, bosonicAnnih_conjTranspose, bosonicCreate_conjTranspose]
  simp only [star_def, map_neg, Complex.conj_ofReal, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_conj]
  rw [add_assoc, add_comm (((1 / 2 : ℂ) * conj (Ω t)) • bosonicCreate N), ← add_assoc]

/-- The counter-rotating Hamiltonian is Hermitian. -/
theorem counterRotHamiltonian_isHermitian (N : ℕ) (f₁₀ : ℝ) (Ω : ℝ → ℂ) (t : ℝ) :
    (counterRotHamiltonian N f₁₀ Ω t).IsHermitian := by
  change (counterRotHamiltonian N f₁₀ Ω t)ᴴ = counterRotHamiltonian N f₁₀ Ω t
  unfold counterRotHamiltonian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    bosonicCreate_conjTranspose, bosonicAnnih_conjTranspose]
  have hexp1 : conj (Complex.exp ((4 * π * f₁₀ * t : ℝ) * I)) =
      Complex.exp ((-4 * π * f₁₀ * t : ℝ) * I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hexp2 : conj (Complex.exp ((-4 * π * f₁₀ * t : ℝ) * I)) =
      Complex.exp ((4 * π * f₁₀ * t : ℝ) * I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp only [star_def, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_conj, hexp1, hexp2]
  rw [add_comm]

/-! ### Rotating-frame unitary and operator conjugation -/

/-- Explicit diagonal form of `rotFrameUnitary N f₁₀ t` in the Fock basis. -/
theorem rotFrameUnitary_eq_diagonal (N : ℕ) (f₁₀ t : ℝ) :
    rotFrameUnitary N f₁₀ t =
      Matrix.diagonal (fun n : Fin N ↦ Complex.exp ((-2 * π * f₁₀ * t * n.val : ℝ) * I)) := by
  let d : Fin N → ℂ := fun n ↦ ((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I
  have hsmul : (((-2 * π * f₁₀ * t : ℝ) * I) • numberOp N) = Matrix.diagonal d := by
    rw [numberOp_eq_diagonal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, d]
    split_ifs
    · push_cast
      ring
    · ring
  rw [rotFrameUnitary, hsmul, Matrix.exp_diagonal d]
  congr 1
  funext k
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (f := Pi.evalRingHom (fun _ : Fin N ↦ ℂ) k) (continuous_apply k) d

/-- `rotFrameUnitary N f₁₀ t` is unitary. -/
theorem rotFrameUnitary_mem_unitaryGroup (N : ℕ) (f₁₀ t : ℝ) :
    rotFrameUnitary N f₁₀ t ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', rotFrameUnitary_eq_diagonal]
  ext i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply,
    star_def]
  split_ifs with hij
  · rw [← Complex.exp_conj, ← Complex.exp_add]
    have hzero : conj (((-2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I) +
        ((-2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I = 0 := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hzero, Complex.exp_zero]
  · rfl

/-- Conjugation by `rotFrameUnitary` preserves the number operator. -/
theorem rotFrameUnitary_conj_numberOp (N : ℕ) (f₁₀ t : ℝ) :
    (rotFrameUnitary N f₁₀ t)ᴴ * numberOp N * rotFrameUnitary N f₁₀ t = numberOp N := by
  rw [rotFrameUnitary_eq_diagonal, numberOp_eq_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  simp only [Pi.star_apply, star_def]
  rw [← Complex.exp_conj]
  have hmul : Complex.exp (conj (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I)) * (n.val : ℂ) *
      Complex.exp (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) =
      (n.val : ℂ) * Complex.exp (conj (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) +
        ((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add]
    ring
  rw [hmul]
  have hzero : conj (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) +
      ((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hzero, Complex.exp_zero, mul_one]

/-- Conjugation by `rotFrameUnitary` preserves the Kerr operator. -/
theorem rotFrameUnitary_conj_kerrOp (N : ℕ) (f₁₀ t : ℝ) :
    (rotFrameUnitary N f₁₀ t)ᴴ * kerrOp N * rotFrameUnitary N f₁₀ t = kerrOp N := by
  rw [rotFrameUnitary_eq_diagonal, kerrOp_eq_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  simp only [Pi.star_apply, star_def]
  rw [← Complex.exp_conj]
  have hmul : Complex.exp (conj (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I)) *
      ((n.val * (n.val - 1) : ℕ) : ℂ) *
      Complex.exp (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) =
      ((n.val * (n.val - 1) : ℕ) : ℂ) *
        Complex.exp (conj (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) +
          ((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add]
    ring
  rw [hmul]
  have hzero : conj (((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I) +
      ((-2 * π * f₁₀ * t * n.val : ℝ) : ℂ) * I = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hzero, Complex.exp_zero, mul_one]

/-- Conjugation by `rotFrameUnitary` multiplies the annihilation operator by `exp(-i 2π f₁₀ t)`. -/
theorem rotFrameUnitary_conj_bosonicAnnih (N : ℕ) (f₁₀ t : ℝ) :
    (rotFrameUnitary N f₁₀ t)ᴴ * bosonicAnnih N * rotFrameUnitary N f₁₀ t =
      Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) • bosonicAnnih N := by
  rw [rotFrameUnitary_eq_diagonal, Matrix.diagonal_conjTranspose]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    bosonicAnnih_apply, Pi.star_apply, star_def]
  split_ifs with hij
  · rw [← Complex.exp_conj]
    have hexp : Complex.exp (conj (((-2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I)) *
        (Real.sqrt j.val : ℂ) * Complex.exp (((-2 * π * f₁₀ * t * j.val : ℝ) : ℂ) * I) =
        Complex.exp (conj (((-2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I) +
          ((-2 * π * f₁₀ * t * j.val : ℝ) : ℂ) * I) * (Real.sqrt j.val : ℂ) := by
      rw [Complex.exp_add]
      ring
    rw [hexp]
    congr 2
    have hj : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast hij.symm
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [hj]
    ring
  · ring

/-- Conjugation by `rotFrameUnitary` multiplies the creation operator by `exp(i 2π f₁₀ t)`. -/
theorem rotFrameUnitary_conj_bosonicCreate (N : ℕ) (f₁₀ t : ℝ) :
    (rotFrameUnitary N f₁₀ t)ᴴ * bosonicCreate N * rotFrameUnitary N f₁₀ t =
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) • bosonicCreate N := by
  have h := congrArg Matrix.conjTranspose (rotFrameUnitary_conj_bosonicAnnih N f₁₀ t)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    bosonicAnnih_conjTranspose, Matrix.conjTranspose_smul, star_def] at h
  rw [← Matrix.mul_assoc] at h
  rw [h]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Entrywise time derivative of `rotFrameUnitary N f₁₀`. -/
theorem hasDerivAt_rotFrameUnitary_apply (N : ℕ) (f₁₀ t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ rotFrameUnitary N f₁₀ s i j)
      ((((-2 * π * f₁₀ : ℝ) * I) • (numberOp N * rotFrameUnitary N f₁₀ t)) i j) t := by
  have hfun : (fun s ↦ rotFrameUnitary N f₁₀ s i j) =
      fun s ↦ if i = j then Complex.exp (((-2 * π * f₁₀ * s * i.val : ℝ) : ℂ) * I) else 0 := by
    funext s
    simp [rotFrameUnitary_eq_diagonal, Matrix.diagonal_apply]
  rw [hfun]
  have hrhs : ((((-2 * π * f₁₀ : ℝ) * I) • (numberOp N * rotFrameUnitary N f₁₀ t)) i j) =
      if i = j then
        ((-2 * π * f₁₀ * i.val : ℝ) * I) *
          Complex.exp (((-2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I)
      else 0 := by
    rw [numberOp_eq_diagonal, rotFrameUnitary_eq_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · push_cast
      ring
    · ring
  rw [hrhs]
  split_ifs with hij
  · have hlin : HasDerivAt (fun s : ℝ ↦ (((-2 * π * f₁₀ * s * i.val : ℝ) : ℂ) * I))
        (((-2 * π * f₁₀ * i.val : ℝ) : ℂ) * I) t := by
      have h1 : (fun s : ℝ ↦ (((-2 * π * f₁₀ * s * i.val : ℝ) : ℂ) * I)) =
          fun s : ℝ ↦ ((s : ℂ) * (((-2 * π * f₁₀ * i.val : ℝ) : ℂ) * I)) := by
        funext s
        push_cast
        ring
      rw [h1]
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const
        (((-2 * π * f₁₀ * i.val : ℝ) : ℂ) * I))
    simpa [mul_comm] using hlin.cexp
  · exact hasDerivAt_const t (0 : ℂ)

/-- Entrywise time derivative of `(rotFrameUnitary N f₁₀)ᴴ`. -/
theorem hasDerivAt_rotFrameUnitary_conjTranspose_apply (N : ℕ) (f₁₀ t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ (rotFrameUnitary N f₁₀ s)ᴴ i j)
      ((((2 * π * f₁₀ : ℝ) * I) • ((rotFrameUnitary N f₁₀ t)ᴴ * numberOp N)) i j) t := by
  have hfun : (fun s ↦ (rotFrameUnitary N f₁₀ s)ᴴ i j) =
      fun s ↦ if i = j then Complex.exp (((2 * π * f₁₀ * s * i.val : ℝ) : ℂ) * I) else 0 := by
    funext s
    rw [rotFrameUnitary_eq_diagonal, Matrix.diagonal_conjTranspose]
    simp only [Matrix.diagonal_apply, Pi.star_apply, star_def]
    split_ifs
    · rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    · rfl
  rw [hfun]
  have hrhs : ((((2 * π * f₁₀ : ℝ) * I) • ((rotFrameUnitary N f₁₀ t)ᴴ * numberOp N)) i j) =
      if i = j then
        ((2 * π * f₁₀ * i.val : ℝ) * I) *
          Complex.exp (((2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I)
      else 0 := by
    rw [rotFrameUnitary_eq_diagonal, Matrix.diagonal_conjTranspose, numberOp_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Pi.star_apply, star_def]
    split_ifs
    · rw [← Complex.exp_conj]
      have harg : conj (((-2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I) =
          ((2 * π * f₁₀ * t * i.val : ℝ) : ℂ) * I := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [harg]
      push_cast
      ring
    · ring
  rw [hrhs]
  split_ifs with hij
  · have hlin : HasDerivAt (fun s : ℝ ↦ (((2 * π * f₁₀ * s * i.val : ℝ) : ℂ) * I))
        (((2 * π * f₁₀ * i.val : ℝ) : ℂ) * I) t := by
      have h1 : (fun s : ℝ ↦ (((2 * π * f₁₀ * s * i.val : ℝ) : ℂ) * I)) =
          fun s : ℝ ↦ ((s : ℂ) * (((2 * π * f₁₀ * i.val : ℝ) : ℂ) * I)) := by
        funext s
        push_cast
        ring
      rw [h1]
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const
        (((2 * π * f₁₀ * i.val : ℝ) : ℂ) * I))
    simpa [mul_comm] using hlin.cexp
  · exact hasDerivAt_const t (0 : ℂ)

/-! ### Lab-to-rotating frame transformation and RWA decomposition (Appendix A) -/

/-- Exact decomposition of the real lab-frame microwave drive (`eq:H_lab`, `main.tex:152-153`)
as `Re[(Ω_main(t) + Ω_alc(t)) exp(i 2π f₁₀ t)]`. -/
theorem labDrive_eq_envelope_real_part (F : ℝ → ℝ)
    (A_main α Δ f₁₀ f_main A_alc δ_alc f_alc φ_alc t : ℝ)
    (hδ_alc : δ_alc = f_alc - f₁₀) :
    (labDrive F A_main α Δ f_main A_alc δ_alc f_alc φ_alc t : ℂ) =
      (1 / 2 : ℂ) *
        ((mainDrive F A_main α Δ (f_main - f₁₀) t + alcDrive F A_alc δ_alc φ_alc t) *
          Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) +
        conj (mainDrive F A_main α Δ (f_main - f₁₀) t + alcDrive F A_alc δ_alc φ_alc t) *
          Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I)) := by
  rw [labDrive, mainDrive_eq, alcDrive_eq]
  have hmain_exp : Complex.exp ((2 * π * (f_main - f₁₀) * t : ℝ) * I) *
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) =
      Complex.exp ((2 * π * f_main * t : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have halc_exp : Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I) *
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) =
      Complex.exp ((2 * π * f_alc * t + φ_alc : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hδ_alc]
    push_cast
    ring
  have hconj_exp : ∀ θ : ℝ, conj (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-(θ : ℂ) * I) := by
    intro θ
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmain_conj_exp :
      conj (Complex.exp ((2 * π * (f_main - f₁₀) * t : ℝ) * I)) *
        Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) =
        Complex.exp (-((2 * π * f_main * t : ℝ) : ℂ) * I) := by
    rw [hconj_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have halc_conj_exp :
      conj (Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I)) *
        Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) =
        Complex.exp (-((2 * π * f_alc * t + φ_alc : ℝ) : ℂ) * I) := by
    rw [hconj_exp, ← Complex.exp_add]
    congr 1
    rw [hδ_alc]
    push_cast
    ring
  have hcos_sin : ∀ x y θ : ℝ,
      (x : ℂ) * (Real.cos θ : ℂ) - (y : ℂ) * (Real.sin θ : ℂ) =
        (1 / 2 : ℂ) * (((x : ℂ) + I * (y : ℂ)) * Complex.exp ((θ : ℂ) * I) +
          ((x : ℂ) - I * (y : ℂ)) * Complex.exp (-(θ : ℂ) * I)) := by
    intro x y θ
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin, neg_mul]
    ring
  have hsin_only : ∀ y θ : ℝ,
      -((y : ℂ) * (Real.sin θ : ℂ)) =
        (1 / 2 : ℂ) * ((I * (y : ℂ)) * Complex.exp ((θ : ℂ) * I) +
          (-(I * (y : ℂ))) * Complex.exp (-(θ : ℂ) * I)) := by
    intro y θ
    have h0 := hcos_sin 0 y θ
    simpa using h0
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h1 : (A_main : ℂ) * ((F t : ℂ) + I * ((α / (2 * π * Δ) : ℝ) : ℂ) *
      ((deriv F t : ℝ) : ℂ)) * Complex.exp ((2 * π * (f_main - f₁₀) * t : ℝ) * I) *
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) =
      (((A_main * F t : ℝ) : ℂ) +
        I * ((A_main * (α / (2 * π * Δ)) * deriv F t : ℝ) : ℂ)) *
        Complex.exp ((2 * π * f_main * t : ℝ) * I) := by
    rw [mul_assoc, hmain_exp]
    push_cast
    ring
  have h2 : (A_main : ℂ) * ((F t : ℂ) + -I * ((α / (2 * π * Δ) : ℝ) : ℂ) *
      ((deriv F t : ℝ) : ℂ)) * conj (Complex.exp ((2 * π * (f_main - f₁₀) * t : ℝ) * I)) *
      Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) =
      (((A_main * F t : ℝ) : ℂ) -
        I * ((A_main * (α / (2 * π * Δ)) * deriv F t : ℝ) : ℂ)) *
        Complex.exp (-((2 * π * f_main * t : ℝ) : ℂ) * I) := by
    rw [mul_assoc, hmain_conj_exp]
    push_cast
    ring
  have h3 : I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
      Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I) *
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) =
      (I * ((A_alc * (1 / (2 * π * δ_alc)) * deriv F t : ℝ) : ℂ)) *
        Complex.exp ((2 * π * f_alc * t + φ_alc : ℝ) * I) := by
    rw [mul_assoc, halc_exp]
    push_cast
    ring
  have h4 : -I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ) *
      conj (Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I)) *
      Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) =
      (-(I * ((A_alc * (1 / (2 * π * δ_alc)) * deriv F t : ℝ) : ℂ))) *
        Complex.exp (-((2 * π * f_alc * t + φ_alc : ℝ) : ℂ) * I) := by
    rw [mul_assoc, halc_conj_exp]
    push_cast
    ring
  have hmain_part := hcos_sin (A_main * F t)
    (A_main * (α / (2 * π * Δ)) * deriv F t) (2 * π * f_main * t)
  have halc_part := hsin_only
    (A_alc * (1 / (2 * π * δ_alc)) * deriv F t) (2 * π * f_alc * t + φ_alc)
  calc
    ((A_main * F t * Real.cos (2 * π * f_main * t) -
        A_main * (α / (2 * π * Δ)) * deriv F t * Real.sin (2 * π * f_main * t) -
        A_alc * (1 / (2 * π * δ_alc)) * deriv F t * Real.sin (2 * π * f_alc * t + φ_alc) : ℝ) : ℂ)
      = ((A_main * F t : ℝ) : ℂ) * (Real.cos (2 * π * f_main * t) : ℂ) -
          ((A_main * (α / (2 * π * Δ)) * deriv F t : ℝ) : ℂ) *
            (Real.sin (2 * π * f_main * t) : ℂ) +
          -(((A_alc * (1 / (2 * π * δ_alc)) * deriv F t : ℝ) : ℂ) *
            (Real.sin (2 * π * f_alc * t + φ_alc) : ℂ)) := by
        push_cast
        ring
    _ = (1 / 2 : ℂ) *
          ((((A_main * F t : ℝ) : ℂ) +
            I * ((A_main * (α / (2 * π * Δ)) * deriv F t : ℝ) : ℂ)) *
              Complex.exp ((2 * π * f_main * t : ℝ) * I) +
          (((A_main * F t : ℝ) : ℂ) -
            I * ((A_main * (α / (2 * π * Δ)) * deriv F t : ℝ) : ℂ)) *
              Complex.exp (-((2 * π * f_main * t : ℝ) : ℂ) * I)) +
        (1 / 2 : ℂ) *
          ((I * ((A_alc * (1 / (2 * π * δ_alc)) * deriv F t : ℝ) : ℂ)) *
              Complex.exp ((2 * π * f_alc * t + φ_alc : ℝ) * I) +
          (-(I * ((A_alc * (1 / (2 * π * δ_alc)) * deriv F t : ℝ) : ℂ))) *
              Complex.exp (-((2 * π * f_alc * t + φ_alc : ℝ) : ℂ) * I)) := by
        rw [hmain_part, halc_part]
    _ = _ := by
        rw [← h1, ← h2, ← h3, ← h4]
        ring

/-- **Appendix A (`sec:lab_frame`, `eq:H_lab` → `eq:hamiltonian`, `main.tex:151-156`)**:
Transforming the lab-frame Hamiltonian `H_lab(t) / h` into the frame rotating at frequency `f₁₀`
via `U(t) = exp(-i 2π f₁₀ t a† a)` cancels the `f₁₀ a† a` term and decomposes the transformed
Hamiltonian exactly into the rotating-wave Hamiltonian `rwaHamiltonian` (`eq:hamiltonian`) plus
the counter-rotating terms `counterRotHamiltonian` oscillating at `±2 f₁₀`. -/
theorem lab_to_rotating_frame_decomposition (N : ℕ) (F : ℝ → ℝ)
    (A_main α Δ f₁₀ η f_main A_alc δ_alc f_alc φ_alc t : ℝ)
    (hδ_alc : δ_alc = f_alc - f₁₀) :
    (rotFrameUnitary N f₁₀ t)ᴴ *
        labHamiltonian N f₁₀ η (labDrive F A_main α Δ f_main A_alc δ_alc f_alc φ_alc) t *
        rotFrameUnitary N f₁₀ t -
        (f₁₀ : ℂ) • numberOp N =
      rwaHamiltonian N η
          (fun s ↦ mainDrive F A_main α Δ (f_main - f₁₀) s + alcDrive F A_alc δ_alc φ_alc s) t +
        counterRotHamiltonian N f₁₀
          (fun s ↦ mainDrive F A_main α Δ (f_main - f₁₀) s + alcDrive F A_alc δ_alc φ_alc s) t := by
  let Ω : ℝ → ℂ := fun s ↦
    mainDrive F A_main α Δ (f_main - f₁₀) s + alcDrive F A_alc δ_alc φ_alc s
  let u : ℝ → ℝ := labDrive F A_main α Δ f_main A_alc δ_alc f_alc φ_alc
  change (rotFrameUnitary N f₁₀ t)ᴴ * labHamiltonian N f₁₀ η u t * rotFrameUnitary N f₁₀ t -
      (f₁₀ : ℂ) • numberOp N =
    rwaHamiltonian N η Ω t + counterRotHamiltonian N f₁₀ Ω t
  have hu : (u t : ℂ) = (1 / 2 : ℂ) *
      (Ω t * Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) +
        conj (Ω t) * Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I)) :=
    labDrive_eq_envelope_real_part F A_main α Δ f₁₀ f_main A_alc δ_alc f_alc φ_alc t hδ_alc
  have h1 : (rotFrameUnitary N f₁₀ t)ᴴ * labHamiltonian N f₁₀ η u t * rotFrameUnitary N f₁₀ t =
      (f₁₀ : ℂ) • numberOp N - ((η / 2 : ℝ) : ℂ) • kerrOp N +
        (u t : ℂ) • (Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) • bosonicAnnih N +
          Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) • bosonicCreate N) := by
    unfold labHamiltonian bareTransmonHamiltonian
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, rotFrameUnitary_conj_numberOp, rotFrameUnitary_conj_kerrOp,
      rotFrameUnitary_conj_bosonicAnnih, rotFrameUnitary_conj_bosonicCreate]
  rw [h1, hu, rwaHamiltonian_eq, counterRotHamiltonian]
  have hexp_cancel_pos : Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) *
      Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) = 1 := by
    rw [← Complex.exp_add]
    have h0 : ((2 * π * f₁₀ * t : ℝ) : ℂ) * I + ((-2 * π * f₁₀ * t : ℝ) : ℂ) * I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  have hexp_cancel_neg : Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) *
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) = 1 := by
    rw [mul_comm, hexp_cancel_pos]
  have hexp_double_pos : Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) *
      Complex.exp ((2 * π * f₁₀ * t : ℝ) * I) =
      Complex.exp ((4 * π * f₁₀ * t : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_double_neg : Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) *
      Complex.exp ((-2 * π * f₁₀ * t : ℝ) * I) =
      Complex.exp ((-4 * π * f₁₀ * t : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    (1 / 2 : ℂ) * Ω t * bosonicAnnih N i j * hexp_cancel_pos +
    (1 / 2 : ℂ) * conj (Ω t) * bosonicCreate N i j * hexp_cancel_neg +
    (1 / 2 : ℂ) * Ω t * bosonicCreate N i j * hexp_double_pos +
    (1 / 2 : ℂ) * conj (Ω t) * bosonicAnnih N i j * hexp_double_neg

/-- **Schrödinger equation transformation to the rotating frame**:
If `ψ_lab` satisfies the lab-frame Schrödinger equation
`i d/dt ψ_lab(t) = 2π (H_lab(t)/h) ψ_lab(t)` at time `t`, then
`ψ_rot(t) = U(t)† ψ_lab(t)` satisfies the rotating-frame Schrödinger equation with
`H_rot(t)/h = U(t)† (H_lab(t)/h) U(t) - f₁₀ a† a`. -/
theorem schrodinger_rotating_frame (N : ℕ) (f₁₀ η : ℝ) (u : ℝ → ℝ) (ψ_lab : ℝ → Fin N → ℂ)
    (t : ℝ)
    (hψ : ∀ k : Fin N, HasDerivAt (fun s ↦ ψ_lab s k)
      ((-2 * π * I) * (labHamiltonian N f₁₀ η u t *ᵥ ψ_lab t) k) t)
    (k : Fin N) :
    HasDerivAt (fun s ↦ ((rotFrameUnitary N f₁₀ s)ᴴ *ᵥ ψ_lab s) k)
      ((-2 * π * I) *
        ((((rotFrameUnitary N f₁₀ t)ᴴ * labHamiltonian N f₁₀ η u t * rotFrameUnitary N f₁₀ t -
          (f₁₀ : ℂ) • numberOp N) *ᵥ ((rotFrameUnitary N f₁₀ t)ᴴ *ᵥ ψ_lab t)) k)) t := by
  let ψ_rot : ℝ → Fin N → ℂ := fun s ↦ (rotFrameUnitary N f₁₀ s)ᴴ *ᵥ ψ_lab s
  let H_rot : Matrix (Fin N) (Fin N) ℂ :=
    (rotFrameUnitary N f₁₀ t)ᴴ * labHamiltonian N f₁₀ η u t * rotFrameUnitary N f₁₀ t -
      (f₁₀ : ℂ) • numberOp N
  change HasDerivAt (fun s ↦ ψ_rot s k) ((-2 * π * I) * (H_rot *ᵥ ψ_rot t) k) t
  have hfun : (fun s ↦ ψ_rot s k) =
      fun s ↦ ∑ j : Fin N, (rotFrameUnitary N f₁₀ s)ᴴ k j * ψ_lab s j := by
    funext s
    simp [ψ_rot, Matrix.mulVec, dotProduct]
  rw [hfun]
  have hsum : HasDerivAt
      (fun s ↦ ∑ j : Fin N, (rotFrameUnitary N f₁₀ s)ᴴ k j * ψ_lab s j)
      (∑ j : Fin N,
        (((((2 * π * f₁₀ : ℝ) * I) • ((rotFrameUnitary N f₁₀ t)ᴴ * numberOp N)) k j) *
            ψ_lab t j +
          (rotFrameUnitary N f₁₀ t)ᴴ k j *
            ((-2 * π * I) * (labHamiltonian N f₁₀ η u t *ᵥ ψ_lab t) j))) t :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_rotFrameUnitary_conjTranspose_apply N f₁₀ t k j).mul (hψ j)
  convert hsum using 1
  have hU_unit : rotFrameUnitary N f₁₀ t * (rotFrameUnitary N f₁₀ t)ᴴ = 1 := by
    have hmem := rotFrameUnitary_mem_unitaryGroup N f₁₀ t
    rw [Matrix.mem_unitaryGroup_iff] at hmem
    simpa [Matrix.star_eq_conjTranspose] using hmem
  have hcomm : (rotFrameUnitary N f₁₀ t)ᴴ * numberOp N =
      numberOp N * (rotFrameUnitary N f₁₀ t)ᴴ := by
    rw [rotFrameUnitary_eq_diagonal, Matrix.diagonal_conjTranspose, numberOp_eq_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext n
    ring
  have hterm1 : ∑ j : Fin N,
      ((((2 * π * f₁₀ : ℝ) * I) • ((rotFrameUnitary N f₁₀ t)ᴴ * numberOp N)) k j) *
        ψ_lab t j =
      ((2 * π * f₁₀ : ℝ) * I) * (numberOp N *ᵥ ψ_rot t) k := by
    rw [hcomm]
    have hpull : ∑ j : Fin N,
        ((((2 * π * f₁₀ : ℝ) * I) • (numberOp N * (rotFrameUnitary N f₁₀ t)ᴴ)) k j) *
          ψ_lab t j =
        ((2 * π * f₁₀ : ℝ) * I) *
          ∑ j : Fin N, (numberOp N * (rotFrameUnitary N f₁₀ t)ᴴ) k j * ψ_lab t j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hpull]
    congr 1
    change ((numberOp N * (rotFrameUnitary N f₁₀ t)ᴴ) *ᵥ ψ_lab t) k =
      (numberOp N *ᵥ ((rotFrameUnitary N f₁₀ t)ᴴ *ᵥ ψ_lab t)) k
    rw [Matrix.mulVec_mulVec]
  have hterm2 : ∑ j : Fin N,
      (rotFrameUnitary N f₁₀ t)ᴴ k j *
        ((-2 * π * I) * (labHamiltonian N f₁₀ η u t *ᵥ ψ_lab t) j) =
      (-2 * π * I) *
        (((rotFrameUnitary N f₁₀ t)ᴴ * labHamiltonian N f₁₀ η u t *
          rotFrameUnitary N f₁₀ t) *ᵥ ψ_rot t) k := by
    have hpull : ∑ j : Fin N,
        (rotFrameUnitary N f₁₀ t)ᴴ k j *
          ((-2 * π * I) * (labHamiltonian N f₁₀ η u t *ᵥ ψ_lab t) j) =
        (-2 * π * I) *
          ∑ j : Fin N, (rotFrameUnitary N f₁₀ t)ᴴ k j *
            (labHamiltonian N f₁₀ η u t *ᵥ ψ_lab t) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hpull]
    congr 1
    change ((rotFrameUnitary N f₁₀ t)ᴴ *ᵥ (labHamiltonian N f₁₀ η u t *ᵥ ψ_lab t)) k =
      (((rotFrameUnitary N f₁₀ t)ᴴ * labHamiltonian N f₁₀ η u t *
        rotFrameUnitary N f₁₀ t) *ᵥ ((rotFrameUnitary N f₁₀ t)ᴴ *ᵥ ψ_lab t)) k
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hU_unit, Matrix.mul_one]
  rw [Finset.sum_add_distrib, hterm1, hterm2]
  simp only [H_rot, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

end Papers.arxiv_2503_14731
