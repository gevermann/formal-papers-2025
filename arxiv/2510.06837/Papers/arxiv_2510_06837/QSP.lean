module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2510_06837.FejerRiesz
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

/-!
# Quantum Signal Processing (`arXiv:2510.06837`, Appendix A)

This module formalizes Appendix A (`sec:qsp`) of Abhishek Setty,
*A Quantum Linear Systems Pathway for Solving Differential Equations* (`arXiv:2510.06837`),
under standard Lean axioms:

- Single-qubit Pauli gates (bridged to `TauCeti.pauli`), $R_X$, $R_Y$, and $S_Z(\phi) = e^{i\phi Z}$
  rotations, and the signal operators $W_X(a)$ and $R(a)$ (`sec:W_x_convention`,
  `sec:reflection_convention`).
- Exact identities $W_X(a) = R_X(-2\arccos a)$ and $R(a) = X R_Y(2\arcsin a)$ for $a \in [-1, 1]$.
- The $(W_X, S_Z, \langle + | \cdot | + \rangle)$-QSP characterization theorem (`theorem_qsp`,
  `eq:Poly_a`), proved unconditionally via `exists_real_qsp_completion` and inductive phase peeling.
- Reflection-convention QSP (`eq:reflection_convention`), including a determinant-based disproof
  showing literal equality in Appendix A.2 fails for every odd degree $d$, together with the
  exact phase-conversion identity $U_{\mathrm{Reflection}}(\vec{\phi})(a) =
  (-i)^d U_{W_X}(\vec{\phi'})(a)$ (exact without global phase for all even $d$) and the real-part
  LCU construction used in QSVT (`fig:2_QSVT`).

## Main definitions

- `Papers.arxiv_2510_06837.signalWX`: the $W_X(a)$ signal operator.
- `Papers.arxiv_2510_06837.signalReflection`: the reflection signal operator $R(a)$.
- `Papers.arxiv_2510_06837.qspWX`: the $W_X$-convention QSP unitary `eq:W_x_convention`.
- `Papers.arxiv_2510_06837.qspReflection`: the reflection-convention QSP unitary
  `eq:reflection_convention`.

## Main results

- `Papers.arxiv_2510_06837.theorem_qsp`: Theorem 1 (`theorem_qsp`, `eq:Poly_a`).
- `Papers.arxiv_2510_06837.qspReflection_ne_qspWX_of_odd`: disproof of literal Appendix A.2
  equality for odd `d`.
- `Papers.arxiv_2510_06837.qspReflection_eq_neg_I_pow_mul_qspWX`: exact conversion identity
  between reflection and $W_X$ conventions.
- `Papers.arxiv_2510_06837.exists_qspReflection_realPart_eq`: realizing any bounded real
  polynomial of definite parity as $\frac{1}{2}(\langle 0 | U_{\vec{\phi}} | 0 \rangle +
  \langle 0 | U_{-\vec{\phi}} | 0 \rangle)$.
-/

public section

namespace Papers.arxiv_2510_06837

open Complex Real Polynomial Matrix

/-! ### Single-Qubit Gates and Signal Operators -/

/-- Pauli-$X$ matrix on `Fin 2`, defined via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Pauli-$Y$ matrix on `Fin 2`, defined via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Pauli-$Z$ matrix on `Fin 2`, defined via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Entrywise values of `pauliX`. -/
lemma pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliX, TauCeti.pauli_apply]

/-- Entrywise values of `pauliZ`. -/
lemma pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ, TauCeti.pauli_apply]

/-- Single-qubit $R_X(\theta) = \cos(\theta/2) I - i \sin(\theta/2) X$ rotation gate. -/
noncomputable def rxGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Single-qubit $R_Y(\theta) = \cos(\theta/2) I - i \sin(\theta/2) Y$ rotation gate. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos (θ / 2) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => -(Real.sin (θ / 2) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => (Real.sin (θ / 2) : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => (Real.cos (θ / 2) : ℂ)

/-- Signal-processing $Z$-phase rotation $S(\phi) = e^{i \phi Z}$. -/
noncomputable def rzPhase (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (φ : ℂ)), Complex.exp (-Complex.I * (φ : ℂ))]

/-- `rzPhase φ` equals the matrix exponential $\exp(i \phi Z)$. -/
theorem rzPhase_eq_exp (φ : ℝ) :
    rzPhase φ = NormedSpace.exp ((Complex.I * (φ : ℂ)) • pauliZ) := by
  have hdiag : (Complex.I * (φ : ℂ)) • pauliZ =
      Matrix.diagonal ![Complex.I * (φ : ℂ), -Complex.I * (φ : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ_apply, Matrix.diagonal]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzPhase, Matrix.diagonal, Complex.exp_eq_exp_ℂ]

/-- `rzPhase φ` is unitary. -/
theorem rzPhase_mem_unitaryGroup (φ : ℝ) : rzPhase φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzPhase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

/-- The determinant of `rzPhase φ` is `1`. -/
theorem det_rzPhase (φ : ℝ) : (rzPhase φ).det = 1 := by
  simp [rzPhase, Matrix.det_diagonal, ← Complex.exp_add]

/-- Multiplicativity of `rzPhase`. -/
theorem rzPhase_mul (φ ψ : ℝ) : rzPhase φ * rzPhase ψ = rzPhase (φ + ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzPhase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- `rzPhase 0 = 1`. -/
theorem rzPhase_zero : rzPhase 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rzPhase, Matrix.diagonal]

/-- Adjoint of `rzPhase φ` is `rzPhase (-φ)`. -/
theorem rzPhase_conjTranspose (φ : ℝ) : (rzPhase φ)ᴴ = rzPhase (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzPhase, Matrix.conjTranspose_apply, ← Complex.exp_conj]

/-- Entrywise complex conjugate of `rzPhase φ` is `rzPhase (-φ)`. -/
theorem rzPhase_map_conj (φ : ℝ) : (rzPhase φ).map (starRingEnd ℂ) = rzPhase (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzPhase, ← Complex.exp_conj]

/-- The $W_X$ signal operator $W_X(a)$ (Appendix A.1). -/
noncomputable def signalWX (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (a : ℂ) else Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ)

/-- Entrywise values of `signalWX`. -/
lemma signalWX_apply (a : ℝ) (i j : Fin 2) :
    signalWX a i j = if i = j then (a : ℂ) else Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ) := by
  simp [signalWX]

/-- For $a \in [-1, 1]$, $W_X(a) = R_X(-2 \arccos a)$ (Appendix A.1). -/
theorem signalWX_eq_rxGate {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    signalWX a = rxGate (-2 * Real.arccos a) := by
  have hcos : Real.cos (-2 * Real.arccos a / 2) = a := by
    rw [show -2 * Real.arccos a / 2 = -Real.arccos a by ring, Real.cos_neg,
      Real.cos_arccos ha.1 ha.2]
  have hsin : Real.sin (-2 * Real.arccos a / 2) = -Real.sqrt (1 - a ^ 2) := by
    rw [show -2 * Real.arccos a / 2 = -Real.arccos a by ring, Real.sin_neg, Real.sin_arccos]
  ext i j
  simp only [signalWX, rxGate, Matrix.of_apply]
  rw [hcos, hsin]
  split_ifs <;> simp

/-- For $a \in [-1, 1]$, $W_X(a)$ is unitary. -/
theorem signalWX_mem_unitaryGroup {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    signalWX a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hs : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, signalWX_apply,
      Matrix.one_apply, Fin.mk_zero, Fin.mk_one, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, RCLike.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
  · calc (a : ℂ) * (a : ℂ) +
        Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ) * (-Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ))
        = (a : ℂ) * (a : ℂ) +
          (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) := by
            ring_nf; simp [Complex.I_sq]
      _ = 1 := by rw [hs]; push_cast; ring
  · ring
  · ring
  · calc Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ) * (-Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ)) +
        (a : ℂ) * (a : ℂ)
        = (a : ℂ) * (a : ℂ) +
          (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) := by
            ring_nf; simp [Complex.I_sq]
      _ = 1 := by rw [hs]; push_cast; ring

/-- For $a \in [-1, 1]$, $\det(W_X(a)) = 1$. -/
theorem det_signalWX {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : (signalWX a).det = 1 := by
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hs : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1
  rw [Matrix.det_fin_two]
  simp only [signalWX_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]
  calc (a : ℂ) * (a : ℂ) -
      Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ) * (Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ))
      = (a : ℂ) * (a : ℂ) +
        (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) := by
          ring_nf; simp [Complex.I_sq]
    _ = 1 := by rw [hs]; push_cast; ring

/-- The reflection signal operator $R(a)$ (Appendix A.2). -/
noncomputable def signalReflection (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (a : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => (Real.sqrt (1 - a ^ 2) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => (Real.sqrt (1 - a ^ 2) : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => -(a : ℂ)

/-- For $a \in [-1, 1]$, $R(a) = X R_Y(2 \arcsin a)$ (Appendix A.2). -/
theorem signalReflection_eq_pauliX_mul_ryGate {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    signalReflection a = pauliX * ryGate (2 * Real.arcsin a) := by
  have hsin : Real.sin (2 * Real.arcsin a / 2) = a := by
    rw [show 2 * Real.arcsin a / 2 = Real.arcsin a by ring, Real.sin_arcsin ha.1 ha.2]
  have hcos : Real.cos (2 * Real.arcsin a / 2) = Real.sqrt (1 - a ^ 2) := by
    rw [show 2 * Real.arcsin a / 2 = Real.arcsin a by ring, Real.cos_arcsin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [signalReflection, pauliX_apply, ryGate, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, hsin, hcos, Fin.mk_zero, Fin.mk_one, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, zero_mul, one_mul,
      zero_add, add_zero]

/-- $R(a)$ is Hermitian for all $a \in \mathbb{R}$. -/
theorem signalReflection_isHermitian (a : ℝ) : (signalReflection a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signalReflection, Matrix.conjTranspose_apply]

/-- For $a \in [-1, 1]$, $R(a)$ is an involution: $R(a) R(a) = I$. -/
theorem signalReflection_mul_self {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    signalReflection a * signalReflection a = 1 := by
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hs : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, signalReflection, Matrix.of_apply,
      Matrix.one_apply]
  · rw [hs]; push_cast; ring
  · simp; ring
  · simp; ring
  · rw [hs]; push_cast; ring

/-- For $a \in [-1, 1]$, $R(a)$ is unitary. -/
theorem signalReflection_mem_unitaryGroup {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    signalReflection a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  calc signalReflection a * (signalReflection a)ᴴ
      = signalReflection a * signalReflection a := by rw [(signalReflection_isHermitian a).eq]
    _ = 1 := signalReflection_mul_self ha

/-- For $a \in [-1, 1]$, $\det(R(a)) = -1$. -/
theorem det_signalReflection {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    (signalReflection a).det = -1 := by
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hs : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1
  rw [Matrix.det_fin_two]
  simp only [signalReflection, Matrix.of_apply]
  rw [hs]; push_cast; ring

/-- Entrywise complex conjugate of `signalReflection a` is itself (it is a real matrix). -/
theorem signalReflection_map_conj (a : ℝ) :
    (signalReflection a).map (starRingEnd ℂ) = signalReflection a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signalReflection]

/-- Fundamental relation between $R(a)$ and $W_X(a)$:
$R(a) = (-i) e^{i (\pi/4) Z} W_X(a) e^{i (\pi/4) Z}$. -/
theorem signalReflection_eq_neg_I_smul_signalWX (a : ℝ) :
    signalReflection a =
      (-Complex.I) • (rzPhase (Real.pi / 4) * signalWX a * rzPhase (Real.pi / 4)) := by
  set p4 : ℂ := ((Real.pi / 4 : ℝ) : ℂ)
  have h1 : Complex.exp (Complex.I * p4) * Complex.exp (Complex.I * p4) = Complex.I := by
    rw [← Complex.exp_add]
    have : Complex.I * p4 + Complex.I * p4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [p4]; push_cast; ring
    rw [this, Complex.exp_mul_I]; simp
  have h2 : Complex.exp (-Complex.I * p4) * Complex.exp (-Complex.I * p4) = -Complex.I := by
    rw [← Complex.exp_add]
    have : -Complex.I * p4 + -Complex.I * p4 = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      simp only [p4]; push_cast; ring
    rw [this, Complex.exp_mul_I]; simp
  have h3 : Complex.exp (Complex.I * p4) * Complex.exp (-Complex.I * p4) = 1 := by
    rw [← Complex.exp_add]; simp
  have h4 : Complex.exp (-Complex.I * p4) * Complex.exp (Complex.I * p4) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, signalReflection,
      signalWX_apply, rzPhase, Matrix.of_apply, Matrix.diagonal, smul_eq_mul, Fin.mk_zero,
      Fin.mk_one, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
  · calc (a : ℂ)
        = (-Complex.I) * (Complex.I * (a : ℂ)) := by ring_nf; simp [Complex.I_sq]
      _ = (-Complex.I) * (Complex.exp (Complex.I * p4) * Complex.exp (Complex.I * p4) *
            (a : ℂ)) := by rw [h1]
      _ = _ := by simp only [p4]; ring
  · calc (Real.sqrt (1 - a ^ 2) : ℂ)
        = (-Complex.I) * (Complex.I * 1 * (Real.sqrt (1 - a ^ 2) : ℂ)) := by
            ring_nf; simp [Complex.I_sq]
      _ = (-Complex.I) * (Complex.I * (Complex.exp (Complex.I * p4) *
            Complex.exp (-Complex.I * p4)) * (Real.sqrt (1 - a ^ 2) : ℂ)) := by rw [h3]
      _ = _ := by simp only [p4]; ring
  · calc (Real.sqrt (1 - a ^ 2) : ℂ)
        = (-Complex.I) * (Complex.I * 1 * (Real.sqrt (1 - a ^ 2) : ℂ)) := by
            ring_nf; simp [Complex.I_sq]
      _ = (-Complex.I) * (Complex.I * (Complex.exp (-Complex.I * p4) *
            Complex.exp (Complex.I * p4)) * (Real.sqrt (1 - a ^ 2) : ℂ)) := by rw [h4]
      _ = _ := by simp only [p4]; ring
  · calc -(a : ℂ)
        = (-Complex.I) * ((-Complex.I) * (a : ℂ)) := by ring_nf; simp [Complex.I_sq]
      _ = (-Complex.I) * (Complex.exp (-Complex.I * p4) * Complex.exp (-Complex.I * p4) *
            (a : ℂ)) := by rw [h2]
      _ = _ := by simp only [p4]; ring

/-- The $|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ state vector. -/
noncomputable def plusState : Fin 2 → ℂ :=
  fun _ ↦ ((Real.sqrt 2)⁻¹ : ℂ)

/-- The expectation value $\langle + | U | + \rangle$ of a $2 \times 2$ matrix $U$. -/
noncomputable def plusExpect (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  star plusState ⬝ᵥ (U *ᵥ plusState)

/-- Explicit formula for $\langle + | U | + \rangle$. -/
theorem plusExpect_eq (U : Matrix (Fin 2) (Fin 2) ℂ) :
    plusExpect U = (1 / 2 : ℂ) * (U 0 0 + U 0 1 + U 1 0 + U 1 1) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h2]; push_cast; rfl
  simp only [plusExpect, plusState, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (U 0 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + U 0 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (U 1 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + U 1 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          (U 0 0 + U 0 1 + U 1 0 + U 1 1) := by ring
    _ = (1 / 2 : ℂ) * (U 0 0 + U 0 1 + U 1 0 + U 1 1) := by rw [hs]

/-- For any unitary matrix $U$, $|\langle + | U | + \rangle| \le 1$. -/
theorem norm_plusExpect_le_one {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : ‖plusExpect U‖ ≤ 1 := by
  have hnorm_plus : ∑ i : Fin 2, ‖plusState i‖ ^ 2 = 1 := by
    simp only [plusState, Fin.sum_univ_two, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm_Uplus : ∑ i : Fin 2, ‖(U *ᵥ plusState) i‖ ^ 2 = 1 := by
    have hdot : star (U *ᵥ plusState) ⬝ᵥ (U *ᵥ plusState) = 1 := by
      have h1 : star (U *ᵥ plusState) ⬝ᵥ (U *ᵥ plusState) =
          star plusState ⬝ᵥ ((Uᴴ * U) *ᵥ plusState) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [h1, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mulVec]
      simp only [dotProduct, plusState, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
        map_inv₀, Complex.conj_ofReal]
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
          (1 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add, h2, Complex.ofReal_one]
    have hre : (star (U *ᵥ plusState) ⬝ᵥ (U *ᵥ plusState)).re =
        ∑ i : Fin 2, ‖(U *ᵥ plusState) i‖ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
      have hc : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z ↦ by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp [hc]
    rw [← hre, hdot]; simp
  have hcs : ‖plusExpect U‖ ≤
      Real.sqrt (∑ i : Fin 2, ‖plusState i‖ ^ 2) *
      Real.sqrt (∑ i : Fin 2, ‖(U *ᵥ plusState) i‖ ^ 2) := by
    calc ‖plusExpect U‖
        = ‖∑ i : Fin 2, star (plusState i) * (U *ᵥ plusState) i‖ := rfl
      _ ≤ ∑ i : Fin 2, ‖star (plusState i) * (U *ᵥ plusState) i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 2, ‖plusState i‖ * ‖(U *ᵥ plusState) i‖ := by simp
      _ ≤ Real.sqrt (∑ i : Fin 2, ‖plusState i‖ ^ 2) *
          Real.sqrt (∑ i : Fin 2, ‖(U *ᵥ plusState) i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  rw [hnorm_plus, hnorm_Uplus] at hcs
  simpa using hcs

/-! ### QSP Operators in the $W_X$ and Reflection Conventions -/

/-- The $W_X$-convention QSP operator (`eq:W_x_convention`):
$U_{W_X}(\vec{\phi'})(a) = e^{i \phi'_0 Z} \prod_{k=1}^d W_X(a) e^{i \phi'_k Z}$. -/
noncomputable def qspWX : {d : ℕ} → (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, φ, _ => rzPhase (φ 0)
  | _ + 1, φ, a =>
      qspWX (fun i ↦ φ i.castSucc) a * signalWX a * rzPhase (φ (Fin.last _))

/-- The reflection-convention QSP operator (`eq:reflection_convention`):
$U_{\mathrm{Reflection}}(\vec{\phi})(a) = e^{i \phi_0 Z} \prod_{k=1}^d R(a) e^{i \phi_k Z}$. -/
noncomputable def qspReflection : {d : ℕ} → (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, φ, _ => rzPhase (φ 0)
  | _ + 1, φ, a =>
      qspReflection (fun i ↦ φ i.castSucc) a * signalReflection a * rzPhase (φ (Fin.last _))

/-- `qspWX` is unitary for all $a \in [-1, 1]$. -/
theorem qspWX_mem_unitaryGroup {d : ℕ} (φ : Fin (d + 1) → ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    qspWX φ a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction d with
  | zero => exact rzPhase_mem_unitaryGroup (φ 0)
  | succ d ih =>
    simp only [qspWX]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ih (fun i ↦ φ i.castSucc)) (signalWX_mem_unitaryGroup ha))
      (rzPhase_mem_unitaryGroup _)

/-- `qspReflection` is unitary for all $a \in [-1, 1]$. -/
theorem qspReflection_mem_unitaryGroup {d : ℕ} (φ : Fin (d + 1) → ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    qspReflection φ a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction d with
  | zero => exact rzPhase_mem_unitaryGroup (φ 0)
  | succ d ih =>
    simp only [qspReflection]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ih (fun i ↦ φ i.castSucc)) (signalReflection_mem_unitaryGroup ha))
      (rzPhase_mem_unitaryGroup _)

/-- For all $a \in [-1, 1]$, $\det(U_{W_X}(\vec{\phi'})(a)) = 1$. -/
theorem det_qspWX {d : ℕ} (φ : Fin (d + 1) → ℝ) {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    (qspWX φ a).det = 1 := by
  induction d with
  | zero => exact det_rzPhase (φ 0)
  | succ d ih =>
    simp only [qspWX, Matrix.det_mul, ih (fun i ↦ φ i.castSucc), det_signalWX ha,
      det_rzPhase, mul_one]

/-- For all $a \in [-1, 1]$, $\det(U_{\mathrm{Reflection}}(\vec{\phi})(a)) = (-1)^d$. -/
theorem det_qspReflection {d : ℕ} (φ : Fin (d + 1) → ℝ) {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    (qspReflection φ a).det = (-1 : ℂ) ^ d := by
  induction d with
  | zero => simp [qspReflection, det_rzPhase]
  | succ d ih =>
    simp only [qspReflection, Matrix.det_mul, ih (fun i ↦ φ i.castSucc),
      det_signalReflection ha, det_rzPhase, mul_one, pow_succ]

/-- Entrywise action of `rzPhase φ * signalReflection a * M` on column 0. -/
theorem rzPhase_mul_signalReflection_mul_col0 (φ a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (rzPhase φ * signalReflection a * M) 0 0 =
      Complex.exp (Complex.I * (φ : ℂ)) *
        ((a : ℂ) * M 0 0 + (Real.sqrt (1 - a ^ 2) : ℂ) * M 1 0) ∧
    (rzPhase φ * signalReflection a * M) 1 0 =
      Complex.exp (-(Complex.I * (φ : ℂ))) *
        ((Real.sqrt (1 - a ^ 2) : ℂ) * M 0 0 - (a : ℂ) * M 1 0) := by
  constructor <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rzPhase, signalReflection, Matrix.diagonal] <;>
    ring

/-- Base-case evaluation of `qspReflection` for degree $d = 0$. -/
theorem qspReflection_zero_entries (φ : Fin 1 → ℝ) (a : ℝ) :
    qspReflection φ a 0 0 = Complex.exp (Complex.I * (φ 0 : ℂ)) ∧
    qspReflection φ a 1 0 = 0 := by
  simp [qspReflection, rzPhase, Matrix.diagonal]

/-- Left-step recurrence for `qspReflection`: peeling the leftmost phase and reflection. -/
theorem qspReflection_succ_left :
    ∀ {d : ℕ} (φ : Fin (d + 2) → ℝ) (a : ℝ),
      qspReflection φ a =
        rzPhase (φ 0) * signalReflection a * qspReflection (fun i ↦ φ i.succ) a
  | 0, φ, a => by
    simp [qspReflection]
  | d + 1, φ, a => by
    have hih := qspReflection_succ_left (fun i : Fin (d + 2) ↦ φ i.castSucc) a
    have h1 : qspReflection φ a =
        qspReflection (fun i ↦ φ i.castSucc) a * signalReflection a *
          rzPhase (φ (Fin.last (d + 2))) := rfl
    have h2 : qspReflection (fun i ↦ φ i.succ) a =
        qspReflection (fun i : Fin (d + 1) ↦ φ i.castSucc.succ) a * signalReflection a *
          rzPhase (φ (Fin.last (d + 2))) := by
      simp [qspReflection, Fin.succ_last]
    rw [h1, hih, h2]
    have hfun : (fun i : Fin (d + 1) ↦ (fun j : Fin (d + 2) ↦ φ j.castSucc) i.succ) =
        (fun i : Fin (d + 1) ↦ φ i.castSucc.succ) := by
      ext i; simp [Fin.castSucc_succ]
    rw [hfun, Fin.castSucc_zero]
    simp only [Matrix.mul_assoc]

/-- Conjugate symmetry of `qspReflection`: negating phases conjugates every entry. -/
theorem qspReflection_neg {d : ℕ} (φ : Fin (d + 1) → ℝ) (a : ℝ) :
    qspReflection (-φ) a = (qspReflection φ a).map (starRingEnd ℂ) := by
  induction d with
  | zero =>
    simp only [qspReflection, Pi.neg_apply]
    exact (rzPhase_map_conj (φ 0)).symm
  | succ d ih =>
    simp only [qspReflection]
    have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
        (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := fun A B ↦ by
      ext i j; simp [Matrix.mul_apply, map_mul]
    rw [hmul, hmul, ← ih (fun i ↦ φ i.castSucc), signalReflection_map_conj a,
      rzPhase_map_conj (φ (Fin.last _))]
    rfl

/-! ### Phase Conversion Between Reflection and $W_X$ Conventions (Appendix A.2) -/

/-- Explicit phase conversion from reflection convention $\vec{\phi}$ to $W_X$ convention
$\vec{\phi'}$: for $d = 0$, $\phi'_0 = \phi_0$; for $d \ge 1$,
$\phi'_0 = \phi_0 + \pi/4$, $\phi'_k = \phi_k + \pi/2$ ($0 < k < d$), and
$\phi'_d = \phi_d + \pi/4$. -/
noncomputable def reflectionToWXPhases {d : ℕ} (φ : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  if d = 0 then φ
  else fun k ↦
    if k.val = 0 then φ k + Real.pi / 4
    else if k.val = d then φ k + Real.pi / 4
    else φ k + Real.pi / 2

/-- Inverse phase conversion from $W_X$ convention $\vec{\phi'}$ to reflection convention
$\vec{\phi}$. -/
noncomputable def wxToReflectionPhases {d : ℕ} (φ' : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  if d = 0 then φ'
  else fun k ↦
    if k.val = 0 then φ' k - Real.pi / 4
    else if k.val = d then φ' k - Real.pi / 4
    else φ' k - Real.pi / 2

/-- `reflectionToWXPhases` and `wxToReflectionPhases` are inverses. -/
theorem reflectionToWXPhases_wxToReflectionPhases {d : ℕ} (φ' : Fin (d + 1) → ℝ) :
    reflectionToWXPhases (wxToReflectionPhases φ') = φ' := by
  by_cases hd : d = 0
  · simp [reflectionToWXPhases, wxToReflectionPhases, hd]
  · ext k
    simp only [reflectionToWXPhases, wxToReflectionPhases, hd, ↓reduceIte]
    split_ifs <;> ring

private theorem qspReflection_mul_rzPhase_pi_div_four {d : ℕ} (φ : Fin (d + 1) → ℝ) (a : ℝ) :
    qspReflection φ a * rzPhase (Real.pi / 4) =
      ((-Complex.I) ^ d) •
        qspWX (fun k ↦ if k.val = 0 then φ k + Real.pi / 4 else φ k + Real.pi / 2) a := by
  induction d with
  | zero =>
    simp [qspReflection, qspWX, rzPhase_mul]
  | succ d ih =>
    simp only [qspReflection, qspWX]
    have hlast : (Fin.last (d + 1)).val ≠ 0 := by simp
    have hcast : ∀ i : Fin (d + 1),
        (if i.castSucc.val = 0 then φ i.castSucc + Real.pi / 4
          else φ i.castSucc + Real.pi / 2) =
        (if i.val = 0 then φ i.castSucc + Real.pi / 4 else φ i.castSucc + Real.pi / 2) :=
      fun _ ↦ rfl
    calc qspReflection (fun i ↦ φ i.castSucc) a * signalReflection a *
          rzPhase (φ (Fin.last (d + 1))) * rzPhase (Real.pi / 4)
        = qspReflection (fun i ↦ φ i.castSucc) a *
          ((-Complex.I) • (rzPhase (Real.pi / 4) * signalWX a * rzPhase (Real.pi / 4))) *
          (rzPhase (φ (Fin.last (d + 1))) * rzPhase (Real.pi / 4)) := by
            rw [← signalReflection_eq_neg_I_smul_signalWX, Matrix.mul_assoc]
      _ = (-Complex.I) •
          ((qspReflection (fun i ↦ φ i.castSucc) a * rzPhase (Real.pi / 4)) *
            signalWX a * (rzPhase (Real.pi / 4) *
              (rzPhase (φ (Fin.last (d + 1))) * rzPhase (Real.pi / 4)))) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (-Complex.I) •
          (((-Complex.I) ^ d •
            qspWX (fun k ↦ if k.val = 0 then φ k.castSucc + Real.pi / 4
              else φ k.castSucc + Real.pi / 2) a) *
            signalWX a * rzPhase (φ (Fin.last (d + 1)) + Real.pi / 2)) := by
            rw [ih (fun i ↦ φ i.castSucc), rzPhase_mul, rzPhase_mul]
            congr 3
            ring
      _ = ((-Complex.I) ^ (d + 1)) •
          (qspWX (fun i ↦ if i.castSucc.val = 0 then φ i.castSucc + Real.pi / 4
              else φ i.castSucc + Real.pi / 2) a *
            signalWX a *
            rzPhase (if (Fin.last (d + 1)).val = 0 then φ (Fin.last (d + 1)) + Real.pi / 4
              else φ (Fin.last (d + 1)) + Real.pi / 2)) := by
            simp only [hlast, ↓reduceIte, hcast, Matrix.smul_mul, smul_smul, pow_succ']

/-- Exact phase conversion between reflection and $W_X$ conventions (repaired Appendix A.2):
$U_{\mathrm{Reflection}}(\vec{\phi})(a) = (-i)^d U_{W_X}(\vec{\phi'})(a)$ for all $d \in \mathbb{N}$
and $a \in \mathbb{R}$, where $\vec{\phi'} = \mathrm{reflectionToWXPhases}(\vec{\phi})$. -/
theorem qspReflection_eq_neg_I_pow_mul_qspWX {d : ℕ} (φ : Fin (d + 1) → ℝ) (a : ℝ) :
    qspReflection φ a = ((-Complex.I) ^ d) • qspWX (reflectionToWXPhases φ) a := by
  cases d with
  | zero =>
    simp [qspReflection, qspWX, reflectionToWXPhases]
  | succ d =>
    have hmul := qspReflection_mul_rzPhase_pi_div_four φ a
    have hcancel : qspReflection φ a =
        (qspReflection φ a * rzPhase (Real.pi / 4)) * rzPhase (-(Real.pi / 4)) := by
      rw [Matrix.mul_assoc, rzPhase_mul]
      have : Real.pi / 4 + -(Real.pi / 4) = 0 := by ring
      rw [this, rzPhase_zero, Matrix.mul_one]
    rw [hcancel, hmul, Matrix.smul_mul]
    congr 1
    simp only [qspWX, reflectionToWXPhases, Nat.succ_ne_zero, ↓reduceIte, Matrix.mul_assoc,
      rzPhase_mul]
    have hcast : (fun i : Fin (d + 1) ↦
        if i.castSucc.val = 0 then φ i.castSucc + Real.pi / 4
        else if i.castSucc.val = d + 1 then φ i.castSucc + Real.pi / 4
        else φ i.castSucc + Real.pi / 2) =
      (fun i : Fin (d + 1) ↦
        if i.castSucc.val = 0 then φ i.castSucc + Real.pi / 4
        else φ i.castSucc + Real.pi / 2) := by
      ext i
      have hi : i.castSucc.val ≠ d + 1 := Nat.ne_of_lt i.isLt
      simp only [hi, ↓reduceIte]
    have hlastd : (Fin.last (d + 1)).val = d + 1 := rfl
    rw [hcast]
    have hr : φ (Fin.last (d + 1)) + Real.pi / 2 + -(Real.pi / 4) =
        φ (Fin.last (d + 1)) + Real.pi / 4 := by ring
    simp only [hlastd, Nat.succ_ne_zero, ↓reduceIte, hr]

/-- Disproof of literal equality in Appendix A.2 (`main.tex:427`) for every odd degree $d$:
for any odd $d$, any $a \in [-1, 1]$, and any phase sequences $\vec{\phi}, \vec{\phi'}$,
$\det U_{\mathrm{Reflection}}(\vec{\phi})(a) = -1 \ne 1 = \det U_{W_X}(\vec{\phi'})(a)$. -/
theorem qspReflection_ne_qspWX_of_odd {d : ℕ} (hd : Odd d) (φ φ' : Fin (d + 1) → ℝ)
    {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    qspReflection φ a ≠ qspWX φ' a := by
  intro h
  have hdet := congrArg Matrix.det h
  rw [det_qspReflection φ ha, det_qspWX φ' ha, hd.neg_one_pow] at hdet
  norm_num at hdet

/-- For every even degree $d$, exact equality $U_{\mathrm{Reflection}}(\vec{\phi})(a) =
U_{W_X}(\vec{\phi'})(a)$ holds without global phase by shifting $\phi'_0$ by $(d/2)\pi$. -/
theorem exists_qspReflection_eq_qspWX_of_even {d : ℕ} (hd : Even d) (φ' : Fin (d + 1) → ℝ) :
    ∃ φ : Fin (d + 1) → ℝ, ∀ a : ℝ, qspReflection φ a = qspWX φ' a := by
  obtain ⟨m, rfl⟩ := hd
  let φ0 : Fin (m + m + 1) → ℝ := wxToReflectionPhases φ'
  let φ : Fin (m + m + 1) → ℝ := fun k ↦ if k.val = 0 then φ0 k + (m : ℝ) * Real.pi else φ0 k
  refine ⟨φ, fun a ↦ ?_⟩
  rw [qspReflection_eq_neg_I_pow_mul_qspWX]
  have hshift : ∀ {n : ℕ} (ψ : Fin (n + 1) → ℝ) (c : ℝ),
      qspWX (fun k ↦ if k.val = 0 then ψ k + c else ψ k) a = rzPhase c * qspWX ψ a := by
    intro n
    induction n with
    | zero =>
      intro ψ c
      simp [qspWX, rzPhase_mul, add_comm]
    | succ n ih =>
      intro ψ c
      simp only [qspWX]
      have hlast : (Fin.last (n + 1)).val ≠ 0 := by simp
      simp only [hlast, ↓reduceIte]
      have hsub := ih (fun i ↦ ψ i.castSucc) c
      simp only [Fin.val_castSucc] at hsub ⊢
      rw [hsub]
      simp only [Matrix.mul_assoc]
  have hconv : reflectionToWXPhases φ =
      fun k ↦ if k.val = 0 then φ' k + (m : ℝ) * Real.pi else φ' k := by
    have hinv := reflectionToWXPhases_wxToReflectionPhases φ'
    by_cases hm : m + m = 0
    · have hm0 : m = 0 := by omega
      ext k
      have hk : k.val = 0 := by omega
      simp [reflectionToWXPhases, wxToReflectionPhases, φ, φ0, hk, hm0]
    · ext k
      have hk_eq := congrFun hinv k
      simp only [reflectionToWXPhases, hm, ↓reduceIte] at hk_eq ⊢
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte, φ] at hk_eq ⊢; linarith
      · simp only [hk0, ↓reduceIte, φ] at hk_eq ⊢; exact hk_eq
  rw [hconv, hshift φ' ((m : ℝ) * Real.pi)]
  have hnegI : (-Complex.I) ^ (m + m) = (-1 : ℂ) ^ m := by
    rw [← two_mul, pow_mul]
    have : (-Complex.I) ^ 2 = (-1 : ℂ) := by ring_nf; simp [Complex.I_sq]
    rw [this]
  have hrz : rzPhase ((m : ℝ) * Real.pi) = ((-1 : ℂ) ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hexp1 : Complex.exp (Complex.I * ((m : ℂ) * (Real.pi : ℂ))) = (-1 : ℂ) ^ m := by
      have : Complex.I * ((m : ℂ) * (Real.pi : ℂ)) = (m : ℂ) * (Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hexp2 : Complex.exp (-(Complex.I * ((m : ℂ) * (Real.pi : ℂ)))) = (-1 : ℂ) ^ m := by
      have : -(Complex.I * ((m : ℂ) * (Real.pi : ℂ))) = (m : ℂ) * (-(Real.pi * Complex.I)) := by
        ring
      rw [this, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rzPhase, Matrix.diagonal, hexp1, hexp2]
  rw [hnegI, hrz, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← mul_pow]
  simp

/-! ### QSP Polynomial Matrix Structure, Phase Peeling, and Theorem 1 -/

/-- Entrywise complex conjugate of a polynomial $P \in \mathbb{C}[X]$. -/
noncomputable def conjPoly (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

private lemma conjPoly_eval_real (P : ℂ[X]) (a : ℝ) :
    (conjPoly P).eval (a : ℂ) = starRingEnd ℂ (P.eval (a : ℂ)) := by
  have h := Polynomial.eval_map_apply (p := P) (f := starRingEnd ℂ) (a : ℂ)
  simpa [conjPoly] using h

private lemma conjPoly_coeff (P : ℂ[X]) (k : ℕ) :
    (conjPoly P).coeff k = starRingEnd ℂ (P.coeff k) := by
  simp [conjPoly]

private lemma conjPoly_add (P Q : ℂ[X]) : conjPoly (P + Q) = conjPoly P + conjPoly Q := by
  simp [conjPoly]

private lemma conjPoly_sub (P Q : ℂ[X]) : conjPoly (P - Q) = conjPoly P - conjPoly Q := by
  simp [conjPoly]

private lemma conjPoly_neg (P : ℂ[X]) : conjPoly (-P) = -conjPoly P := by
  simp [conjPoly]

private lemma conjPoly_mul (P Q : ℂ[X]) : conjPoly (P * Q) = conjPoly P * conjPoly Q := by
  simp [conjPoly]

private lemma conjPoly_C (c : ℂ) : conjPoly (C c) = C (starRingEnd ℂ c) := by
  simp [conjPoly]

private lemma conjPoly_X : conjPoly (X : ℂ[X]) = X := by
  simp [conjPoly]

private lemma conjPoly_one : conjPoly (1 : ℂ[X]) = 1 := by
  simp [conjPoly]

private lemma conjPoly_zero : conjPoly (0 : ℂ[X]) = 0 := by
  simp [conjPoly]

private lemma conjPoly_pow (P : ℂ[X]) (n : ℕ) : conjPoly (P ^ n) = conjPoly P ^ n := by
  simp [conjPoly]

private lemma natDegree_conjPoly (P : ℂ[X]) : (conjPoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective P

/-- Canonical $W_X$-QSP polynomial matrix associated to a pair $(P, Q) \in \mathbb{C}[X]^2$. -/
noncomputable def qspPolyMatrix (P Q : ℂ[X]) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => P.eval (a : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => Complex.I * Q.eval (a : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => Complex.I * (conjPoly Q).eval (a : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => (conjPoly P).eval (a : ℂ)

private lemma plusExpect_qspPolyMatrix (P Q : ℂ[X]) (a : ℝ) :
    plusExpect (qspPolyMatrix P Q a) =
      ((P.eval (a : ℂ)).re : ℂ) +
        Complex.I * ((Q.eval (a : ℂ)).re : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) := by
  rw [plusExpect_eq]
  simp only [qspPolyMatrix, Matrix.of_apply, conjPoly_eval_real]
  have hre : ∀ z : ℂ, z + starRingEnd ℂ z = (2 : ℂ) * (z.re : ℂ) := fun z ↦ by
    rw [Complex.add_conj]; push_cast; rfl
  calc (1 / 2 : ℂ) *
        (P.eval ↑a + Complex.I * Q.eval ↑a * ↑√(1 - a ^ 2) +
          Complex.I * (starRingEnd ℂ) (Q.eval ↑a) * ↑√(1 - a ^ 2) +
          (starRingEnd ℂ) (P.eval ↑a))
      = (1 / 2 : ℂ) *
        ((P.eval ↑a + (starRingEnd ℂ) (P.eval ↑a)) +
          Complex.I * (Q.eval ↑a + (starRingEnd ℂ) (Q.eval ↑a)) * ↑√(1 - a ^ 2)) := by ring
    _ = (1 / 2 : ℂ) *
        ((2 : ℂ) * ((P.eval ↑a).re : ℂ) +
          Complex.I * ((2 : ℂ) * ((Q.eval ↑a).re : ℂ)) * ↑√(1 - a ^ 2)) := by
        rw [hre, hre]
    _ = ((P.eval ↑a).re : ℂ) + Complex.I * ((Q.eval ↑a).re : ℂ) * ↑√(1 - a ^ 2) := by ring

private lemma qspPolyMatrix_mul_step (P Q : ℂ[X]) (ψ : ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    qspPolyMatrix P Q a * signalWX a * rzPhase ψ =
      qspPolyMatrix
        (C (Complex.exp (Complex.I * ψ)) * (X * P - (1 - X ^ 2) * Q))
        (C (Complex.exp (-Complex.I * ψ)) * (P + X * Q)) a := by
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hs : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) = ((1 - a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [qspPolyMatrix, signalWX_apply, rzPhase, Matrix.mul_apply, Matrix.of_apply,
      Matrix.diagonal, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, conjPoly_mul, conjPoly_add,
      conjPoly_sub, conjPoly_C, conjPoly_X, conjPoly_one, conjPoly_pow, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add]
  · calc (P.eval ↑a * ↑a +
            Complex.I * Q.eval ↑a * ↑√(1 - a ^ 2) * (Complex.I * ↑√(1 - a ^ 2))) *
            Complex.exp (Complex.I * ↑ψ)
        = Complex.exp (Complex.I * ↑ψ) *
            (↑a * P.eval ↑a -
              ((Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ)) * Q.eval ↑a) := by
            ring_nf; simp [Complex.I_sq]; ring
      _ = Complex.exp (Complex.I * ↑ψ) * (↑a * P.eval ↑a - (1 - ↑a ^ 2) * Q.eval ↑a) := by
            rw [hs]; push_cast; ring
  · ring
  · rw [← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  · rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc (Complex.I * (conjPoly Q).eval ↑a * ↑√(1 - a ^ 2) * (Complex.I * ↑√(1 - a ^ 2)) +
            (conjPoly P).eval ↑a * ↑a) * Complex.exp (-Complex.I * ↑ψ)
        = Complex.exp (-Complex.I * ↑ψ) *
            (↑a * (conjPoly P).eval ↑a -
              ((Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ)) *
                (conjPoly Q).eval ↑a) := by
            ring_nf; simp [Complex.I_sq]
      _ = Complex.exp (-Complex.I * ↑ψ) *
            (↑a * (conjPoly P).eval ↑a - (1 - ↑a ^ 2) * (conjPoly Q).eval ↑a) := by
            rw [hs]; push_cast; ring

/-- Forward polynomial representation of `qspWX`: every phase sequence $\vec{\phi'} \in
\mathbb{R}^{d+1}$ yields polynomials $P, Q \in \mathbb{C}[X]$ of degrees $\le d, d - 1$ and
parities $d, d - 1 \bmod 2$ representing $U_{W_X}(\vec{\phi'})(a)$ on $[-1, 1]$. -/
theorem qspWX_exists_poly_matrix {d : ℕ} (φ : Fin (d + 1) → ℝ) :
    ∃ P Q : ℂ[X],
      P.natDegree ≤ d ∧ HasParity d P ∧
      (d = 0 → Q = 0) ∧
      (0 < d → Q.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q) ∧
      ∀ a ∈ Set.Icc (-1 : ℝ) 1, qspWX φ a = qspPolyMatrix P Q a := by
  induction d with
  | zero =>
    refine ⟨C (Complex.exp (Complex.I * φ 0)), 0, by simp, ?_, fun _ ↦ rfl, by omega, ?_⟩
    · rw [hasParity_iff]
      intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => simp
    · intro a _
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qspWX, rzPhase, qspPolyMatrix, Matrix.diagonal, conjPoly_C, conjPoly_zero,
          ← Complex.exp_conj]
  | succ d ih =>
    obtain ⟨P, Q, hPdeg, hPpar, hQ0, hQpos, hmat⟩ := ih (fun i ↦ φ i.castSucc)
    let ψ := φ (Fin.last (d + 1))
    let P' := C (Complex.exp (Complex.I * ψ)) * (X * P - (1 - X ^ 2) * Q)
    let Q' := C (Complex.exp (-Complex.I * ψ)) * (P + X * Q)
    have hXQ_deg : (X * Q).natDegree ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hQ0 rfl]
      · calc (X * Q).natDegree ≤ X.natDegree + Q.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + (d - 1) := by simp [(hQpos hd).1]
          _ = d := by omega
    have h1X2Q_deg : ((1 - X ^ 2) * Q).natDegree ≤ d + 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [hQ0 rfl]
      · have hdeg12 : (1 - X ^ 2 : ℂ[X]).natDegree ≤ 2 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        calc ((1 - X ^ 2) * Q).natDegree ≤ (1 - X ^ 2 : ℂ[X]).natDegree + Q.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 2 + (d - 1) := Nat.add_le_add hdeg12 (hQpos hd).1
          _ = d + 1 := by omega
    have hXP_deg : (X * P).natDegree ≤ d + 1 := by
      calc (X * P).natDegree ≤ X.natDegree + P.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + d := by simp [hPdeg]
        _ = d + 1 := by omega
    have hP'_deg : P'.natDegree ≤ d + 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by omega))
    have hQ'_deg : Q'.natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (by omega))
    have hQ_par_d1 : HasParity (d + 1) Q := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [hQ0 rfl]; exact hasParity_zero 1
      · exact hasParity_mod_eq (by omega) (hQpos hd).2
    have hP'_par : HasParity (d + 1) P' :=
      hasParity_C_mul _ (hasParity_sub (hasParity_X_mul hPpar)
        (hasParity_one_sub_X_sq_mul hQ_par_d1))
    have hQ'_par : HasParity d Q' := by
      have hXQ_par : HasParity d (X * Q) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · rw [hQ0 rfl, mul_zero]; exact hasParity_zero 0
        · exact hasParity_mod_eq (by omega) (hasParity_X_mul (hQpos hd).2)
      exact hasParity_C_mul _ (hasParity_add hPpar hXQ_par)
    refine ⟨P', Q', hP'_deg, hP'_par, by omega, fun _ ↦ ⟨hQ'_deg, hQ'_par⟩, fun a ha ↦ ?_⟩
    simp only [qspWX]
    rw [hmat a ha, qspPolyMatrix_mul_step P Q ψ ha]

/-- Inductive phase peeling: any polynomial pair $(P, Q) \in \mathbb{C}[X]^2$ of degrees
$\le d, d - 1$, parities $d, d - 1 \bmod 2$, satisfying $P P^* + (1 - X^2) Q Q^* = 1$
is realized by `qspWX φ` for some phase sequence $\vec{\phi} \in \mathbb{R}^{d+1}$. -/
theorem exists_qspWX_eq_poly_matrix :
    ∀ (d : ℕ) (P Q : ℂ[X]),
      P.natDegree ≤ d → HasParity d P →
      (d = 0 → Q = 0) →
      (0 < d → Q.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q) →
      P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q) = 1 →
      ∃ φ : Fin (d + 1) → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1, qspWX φ a = qspPolyMatrix P Q a := by
  intro d
  induction d with
  | zero =>
    intro P Q hPdeg _ hQ0 _ hunit
    have hQ : Q = 0 := hQ0 rfl
    have hP : P = C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hPdeg)
    have hnorm : ‖P.coeff 0‖ = 1 := by
      have h0 := congrArg (fun f : ℂ[X] ↦ f.coeff 0) hunit
      rw [hQ, zero_mul, mul_zero, add_zero, hP, conjPoly_C, ← map_mul, Polynomial.coeff_C_zero,
        Complex.mul_conj] at h0
      simp only [Polynomial.coeff_one, ↓reduceIte] at h0
      have hnsq : Complex.normSq (P.coeff 0) = 1 := by exact_mod_cast h0
      rw [Complex.normSq_eq_norm_sq] at hnsq
      nlinarith [norm_nonneg (P.coeff 0)]
    let φ0 : ℝ := Complex.arg (P.coeff 0)
    have hexp : Complex.exp (Complex.I * (φ0 : ℂ)) = P.coeff 0 := by
      have h := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h
      exact h
    have hexp_neg : Complex.exp (-(Complex.I * (φ0 : ℂ))) = starRingEnd ℂ (P.coeff 0) := by
      rw [← hexp, ← Complex.exp_conj]; simp
    refine ⟨fun _ ↦ φ0, fun a _ ↦ ?_⟩
    rw [hP, hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qspWX, rzPhase, qspPolyMatrix, conjPoly_C, conjPoly_zero, Matrix.diagonal,
        hexp, hexp_neg]
  | succ d ih =>
    intro P Q hPdeg hPpar _ hQpos hunit
    obtain ⟨hQdeg, hQpar⟩ := hQpos (Nat.succ_pos d)
    simp only [Nat.add_sub_cancel] at hQdeg hQpar
    have hlead_eq : Complex.normSq (P.coeff (d + 1)) = Complex.normSq (Q.coeff d) := by
      have hc := congrArg (fun f : ℂ[X] ↦ f.coeff (2 * (d + 1))) hunit
      have h1_c : (1 : ℂ[X]).coeff (2 * (d + 1)) = 0 := by
        rw [Polynomial.coeff_one]; simp [show 2 * (d + 1) ≠ 0 by omega]
      have hP_c : (P * conjPoly P).coeff (2 * (d + 1)) =
          P.coeff (d + 1) * starRingEnd ℂ (P.coeff (d + 1)) := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single (d + 1)]
        · rw [show 2 * (d + 1) - (d + 1) = d + 1 by omega, conjPoly_coeff]
        · intro k hk hne
          have hk_le : k ≤ 2 * (d + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hgt' : d + 1 < 2 * (d + 1) - k := by omega
            rw [conjPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hgt'),
              map_zero, mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hgt), zero_mul]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      have hQ_c : ((1 - X ^ 2) * (Q * conjPoly Q)).coeff (2 * (d + 1)) =
          -(Q.coeff d * starRingEnd ℂ (Q.coeff d)) := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
        have hQdeg2 : (Q * conjPoly Q).natDegree ≤ 2 * d := by
          calc (Q * conjPoly Q).natDegree ≤ Q.natDegree + (conjPoly Q).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 2 * Q.natDegree := by rw [natDegree_conjPoly]; ring
            _ ≤ 2 * d := Nat.mul_le_mul_left 2 hQdeg
        have hzero : (Q * conjPoly Q).coeff (2 * (d + 1)) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg2.trans_lt (by omega))
        rw [hzero, zero_sub, show (if 2 ≤ 2 * (d + 1) then (Q * conjPoly Q).coeff (2 * (d + 1) - 2)
          else 0) = (Q * conjPoly Q).coeff (2 * d) by
            simp only [show 2 ≤ 2 * (d + 1) by omega, ↓reduceIte,
              show 2 * (d + 1) - 2 = 2 * d by omega]]
        congr 1
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single d]
        · rw [show 2 * d - d = d by omega, conjPoly_coeff]
        · intro k hk hne
          have hk_le : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hgt' : d < 2 * d - k := by omega
            rw [conjPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hgt'),
              map_zero, mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hgt), zero_mul]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      rw [Polynomial.coeff_add, hP_c, hQ_c, h1_c, Complex.mul_conj, Complex.mul_conj] at hc
      have : (Complex.normSq (P.coeff (d + 1)) : ℂ) = (Complex.normSq (Q.coeff d) : ℂ) := by
        linear_combination hc
      exact_mod_cast this
    let ψ : ℝ := if P.coeff (d + 1) = 0 then 0 else Complex.arg (P.coeff (d + 1) / Q.coeff d) / 2
    have hpeel_coeff : Complex.exp (-Complex.I * (ψ : ℂ)) * P.coeff (d + 1) =
        Complex.exp (Complex.I * (ψ : ℂ)) * Q.coeff d := by
      by_cases hp0 : P.coeff (d + 1) = 0
      · have hq0 : Q.coeff d = 0 := by
          rw [hp0, map_zero] at hlead_eq
          exact Complex.normSq_eq_zero.mp hlead_eq.symm
        simp [hp0, hq0]
      · have hq0 : Q.coeff d ≠ 0 := by
          intro h; rw [h, map_zero] at hlead_eq
          exact hp0 (Complex.normSq_eq_zero.mp hlead_eq)
        have hnorm1 : ‖P.coeff (d + 1) / Q.coeff d‖ = 1 := by
          rw [norm_div]
          have hnorm_eq : ‖P.coeff (d + 1)‖ = ‖Q.coeff d‖ := by
            have := hlead_eq
            rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
            nlinarith [norm_nonneg (P.coeff (d + 1)), norm_nonneg (Q.coeff d)]
          rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hq0)]
        have hexp2 : Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) =
            P.coeff (d + 1) / Q.coeff d := by
          rw [← Complex.exp_add]
          have harg : Complex.I * (ψ : ℂ) + Complex.I * (ψ : ℂ) =
              (Complex.arg (P.coeff (d + 1) / Q.coeff d) : ℂ) * Complex.I := by
            simp only [ψ, hp0, ↓reduceIte]; push_cast; ring
          rw [harg]
          have h := Complex.norm_mul_exp_arg_mul_I (P.coeff (d + 1) / Q.coeff d)
          rw [hnorm1, Complex.ofReal_one, one_mul] at h
          exact h
        have hcancel : Complex.exp (-Complex.I * (ψ : ℂ)) *
            Complex.exp (Complex.I * (ψ : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have hmul_eq : Complex.exp (Complex.I * (ψ : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) *
            Q.coeff d = P.coeff (d + 1) := by
          rw [hexp2, div_mul_cancel₀ _ hq0]
        calc Complex.exp (-Complex.I * ↑ψ) * P.coeff (d + 1)
            = Complex.exp (-Complex.I * ↑ψ) *
                (Complex.exp (Complex.I * ↑ψ) * Complex.exp (Complex.I * ↑ψ) * Q.coeff d) := by
                rw [hmul_eq]
          _ = (Complex.exp (-Complex.I * ↑ψ) * Complex.exp (Complex.I * ↑ψ)) *
                (Complex.exp (Complex.I * ↑ψ) * Q.coeff d) := by ring
          _ = Complex.exp (Complex.I * ↑ψ) * Q.coeff d := by rw [hcancel, one_mul]
    let P' : ℂ[X] := C (Complex.exp (-Complex.I * ψ)) * (X * P) +
      C (Complex.exp (Complex.I * ψ)) * ((1 - X ^ 2) * Q)
    let Q' : ℂ[X] := -C (Complex.exp (-Complex.I * ψ)) * P +
      C (Complex.exp (Complex.I * ψ)) * (X * Q)
    have hP'_par : HasParity d P' := by
      have h1 : HasParity d (X * P) := hasParity_mod_eq (by omega) (hasParity_X_mul hPpar)
      have h2 : HasParity d ((1 - X ^ 2) * Q) := hasParity_one_sub_X_sq_mul hQpar
      exact hasParity_add (hasParity_C_mul _ h1) (hasParity_C_mul _ h2)
    have hP'_deg : P'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hk2 : k = d + 2
      · subst hk2
        simp only [P', Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
          show 2 ≤ d + 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hQd2 : Q.coeff (d + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hQd2, zero_sub, mul_neg, hpeel_coeff, add_neg_cancel]
      · by_cases hk1 : k = d + 1
        · subst hk1; exact hP'_par.coeff_eq_zero (by omega)
        · have hk3 : d + 3 ≤ k := by omega
          simp only [P', Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, one_mul,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', show 2 ≤ k by omega, ↓reduceIte]
          have hPk : (X * P).coeff k = 0 := by
            cases k with
            | zero => omega
            | succ k =>
              rw [Polynomial.coeff_X_mul]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQk : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQk2 : Q.coeff (k - 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hPk, hQk, hQk2]
    have hQ'_coeff_zero_gt : ∀ k : ℕ, d < k → Q'.coeff k = 0 := by
      intro k hk
      by_cases hk1 : k = d + 1
      · subst hk1
        simp only [Q', Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have h1 : Complex.exp (-(Complex.I * (ψ : ℂ))) * P.coeff (d + 1) =
            Complex.exp (Complex.I * (ψ : ℂ)) * Q.coeff d := by rwa [← neg_mul]
        linear_combination -h1
      · have hk2 : d + 2 ≤ k := by omega
        simp only [Q', Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
        have hPk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hXQk : (X * Q).coeff k = 0 := by
          cases k with
          | zero => omega
          | succ k =>
            rw [Polynomial.coeff_X_mul]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hPk, hXQk]
    have hQ'_par_all : HasParity (d + 1) Q' :=
      hasParity_add (by rw [neg_mul]; exact hasParity_neg (hasParity_C_mul _ hPpar))
        (hasParity_C_mul _ (hasParity_X_mul hQpar))
    have hQ'0 : d = 0 → Q' = 0 := by
      intro hd0; subst hd0
      ext k
      cases k with
      | zero => exact hQ'_par_all.coeff_eq_zero (by omega)
      | succ k => exact hQ'_coeff_zero_gt (k + 1) (by omega)
    have hQ'pos : 0 < d → Q'.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q' := by
      intro hd
      have hpar' : HasParity (d - 1) Q' := hasParity_mod_eq (by omega) hQ'_par_all
      refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, hpar'⟩
      by_cases hkd : k = d
      · subst hkd; exact hpar'.coeff_eq_zero (by omega)
      · exact hQ'_coeff_zero_gt k (by omega)
    have hunit' : P' * conjPoly P' + (1 - X ^ 2) * (Q' * conjPoly Q') = 1 := by
      have hexp_mul : Complex.exp (Complex.I * (ψ : ℂ)) *
          Complex.exp (-Complex.I * (ψ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have hC_mul : C (Complex.exp (Complex.I * (ψ : ℂ))) *
          C (Complex.exp (-Complex.I * (ψ : ℂ))) = (1 : ℂ[X]) := by
        rw [← map_mul, hexp_mul, map_one]
      have hconj_ep : starRingEnd ℂ (Complex.exp (Complex.I * (ψ : ℂ))) =
          Complex.exp (-Complex.I * (ψ : ℂ)) := by
        rw [← Complex.exp_conj]; simp
      have hconj_em : starRingEnd ℂ (Complex.exp (-Complex.I * (ψ : ℂ))) =
          Complex.exp (Complex.I * (ψ : ℂ)) := by
        rw [← Complex.exp_conj]; simp
      have hP'conj : conjPoly P' = C (Complex.exp (Complex.I * ψ)) * (X * conjPoly P) +
          C (Complex.exp (-Complex.I * ψ)) * ((1 - X ^ 2) * conjPoly Q) := by
        simp only [P', conjPoly_add, conjPoly_mul, conjPoly_sub, conjPoly_C, conjPoly_X,
          conjPoly_one, conjPoly_pow, hconj_ep, hconj_em]
      have hQ'conj : conjPoly Q' = -C (Complex.exp (Complex.I * ψ)) * conjPoly P +
          C (Complex.exp (-Complex.I * ψ)) * (X * conjPoly Q) := by
        simp only [Q', conjPoly_add, conjPoly_mul, conjPoly_neg, conjPoly_C, conjPoly_X,
          hconj_ep, hconj_em]
      rw [hP'conj, hQ'conj]
      calc (C (Complex.exp (-Complex.I * ↑ψ)) * (X * P) +
              C (Complex.exp (Complex.I * ↑ψ)) * ((1 - X ^ 2) * Q)) *
            (C (Complex.exp (Complex.I * ↑ψ)) * (X * conjPoly P) +
              C (Complex.exp (-Complex.I * ↑ψ)) * ((1 - X ^ 2) * conjPoly Q)) +
            (1 - X ^ 2) *
            ((-C (Complex.exp (-Complex.I * ↑ψ)) * P +
              C (Complex.exp (Complex.I * ↑ψ)) * (X * Q)) *
             (-C (Complex.exp (Complex.I * ↑ψ)) * conjPoly P +
              C (Complex.exp (-Complex.I * ↑ψ)) * (X * conjPoly Q)))
          = (C (Complex.exp (Complex.I * ↑ψ)) * C (Complex.exp (-Complex.I * ↑ψ))) *
              (P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q)) := by ring
        _ = 1 := by rw [hC_mul, hunit, one_mul]
    obtain ⟨φ', hφ'⟩ := ih P' Q' hP'_deg hP'_par hQ'0 hQ'pos hunit'
    refine ⟨Fin.snoc φ' ψ, fun a ha ↦ ?_⟩
    simp only [qspWX, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hφ' a ha, qspPolyMatrix_mul_step P' Q' ψ ha]
    have hC_mul : C (Complex.exp (Complex.I * (ψ : ℂ))) *
        C (Complex.exp (-Complex.I * (ψ : ℂ))) = (1 : ℂ[X]) := by
      rw [← map_mul, ← Complex.exp_add]; simp
    have hrecP : C (Complex.exp (Complex.I * ↑ψ)) * (X * P' - (1 - X ^ 2) * Q') = P := by
      simp only [P', Q']
      calc C (Complex.exp (Complex.I * ↑ψ)) *
            (X * (C (Complex.exp (-Complex.I * ↑ψ)) * (X * P) +
                C (Complex.exp (Complex.I * ↑ψ)) * ((1 - X ^ 2) * Q)) -
              (1 - X ^ 2) * (-C (Complex.exp (-Complex.I * ↑ψ)) * P +
                C (Complex.exp (Complex.I * ↑ψ)) * (X * Q)))
          = (C (Complex.exp (Complex.I * ↑ψ)) * C (Complex.exp (-Complex.I * ↑ψ))) * P := by ring
        _ = P := by rw [hC_mul, one_mul]
    have hrecQ : C (Complex.exp (-Complex.I * ↑ψ)) * (P' + X * Q') = Q := by
      simp only [P', Q']
      calc C (Complex.exp (-Complex.I * ↑ψ)) *
            (C (Complex.exp (-Complex.I * ↑ψ)) * (X * P) +
              C (Complex.exp (Complex.I * ↑ψ)) * ((1 - X ^ 2) * Q) +
              X * (-C (Complex.exp (-Complex.I * ↑ψ)) * P +
                C (Complex.exp (Complex.I * ↑ψ)) * (X * Q)))
          = (C (Complex.exp (Complex.I * ↑ψ)) * C (Complex.exp (-Complex.I * ↑ψ))) * Q := by ring
        _ = Q := by rw [hC_mul, one_mul]
    rw [hrecP, hrecQ]

/-- **Theorem 1 (`theorem_qsp`, `eq:Poly_a`, Appendix A.1)**:
For any degree bound $d \in \mathbb{N}$ and any real polynomial $\mathrm{Poly} \in \mathbb{R}[X]$,
there exists a phase sequence $\vec{\phi'} \in \mathbb{R}^{d+1}$ such that
$\mathrm{Poly}(a) = \langle + | U_{W_X}(\vec{\phi'})(a) | + \rangle$ for all $a \in [-1, 1]$
if and only if:
(i) $\deg(\mathrm{Poly}) \le d$,
(ii) $\mathrm{Poly}$ has parity $d \bmod 2$, and
(iii) $|\mathrm{Poly}(a)| \le 1$ for all $a \in [-1, 1]$. -/
theorem theorem_qsp (d : ℕ) (Poly : ℝ[X]) :
    (∃ φ' : Fin (d + 1) → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      ((Poly.eval a : ℝ) : ℂ) = plusExpect (qspWX φ' a)) ↔
    Poly.natDegree ≤ d ∧ HasParity d Poly ∧
      ∀ a ∈ Set.Icc (-1 : ℝ) 1, |Poly.eval a| ≤ 1 := by
  constructor
  · rintro ⟨φ', hφ'⟩
    obtain ⟨P, Q, hPdeg, hPpar, _, _, hmat⟩ := qspWX_exists_poly_matrix φ'
    let PRe : ℝ[X] := ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k).re * X ^ k
    have hPRe_coeff : ∀ k : ℕ, PRe.coeff k = (P.coeff k).re := by
      intro k
      simp only [PRe, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk
      · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_re]
    have hPRe_deg : PRe.natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hPRe_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]
    have hPRe_eval : ∀ a : ℝ, PRe.eval a = (P.eval (a : ℂ)).re := by
      intro a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPRe_deg),
        Polynomial.eval_eq_sum_range, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hPRe_coeff, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have hPoly_eq : Poly = PRe := by
      set D : ℝ[X] := Poly - PRe
      suffices hD : D = 0 by exact sub_eq_zero.mp hD
      by_contra hne
      have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (D.roots.toFinset : Set ℝ) := by
        intro a ha
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def, D, Polynomial.eval_sub, sub_eq_zero]
        have h1 := congrArg Complex.re (hφ' a ha)
        rw [hmat a ha, plusExpect_qspPolyMatrix] at h1
        simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, Complex.ofReal_im, zero_sub, neg_zero, mul_zero, add_zero] at h1
        rw [h1, hPRe_eval a]
      exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
        ((D.roots.toFinset.finite_toSet).subset hsub)
    refine ⟨?_, ?_, ?_⟩
    · rw [hPoly_eq]; exact hPRe_deg.trans hPdeg
    · rw [hPoly_eq, hasParity_iff]
      intro k hk; rw [hPRe_coeff, hPpar.coeff_eq_zero hk, Complex.zero_re]
    · intro a ha
      have hnorm : ‖((Poly.eval a : ℝ) : ℂ)‖ = |Poly.eval a| := Complex.norm_real _
      rw [← hnorm, hφ' a ha]
      exact norm_plusExpect_le_one (qspWX_mem_unitaryGroup φ' ha)
  · rintro ⟨hdeg, hpar, hbdd⟩
    obtain ⟨C_poly, B_poly, hCdeg, hCpar, hB0, hBpos, hsum⟩ :=
      exists_real_qsp_completion Poly hdeg hpar hbdd
    let P : ℂ[X] := Poly.map (algebraMap ℝ ℂ) + C Complex.I * C_poly.map (algebraMap ℝ ℂ)
    let Q : ℂ[X] := C Complex.I * B_poly.map (algebraMap ℝ ℂ)
    have hPdeg : P.natDegree ≤ d := by
      have h1 : (Poly.map (algebraMap ℝ ℂ)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hdeg
      have h2 : (C Complex.I * C_poly.map (algebraMap ℝ ℂ)).natDegree ≤ d :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans hCdeg)
      exact (Polynomial.natDegree_add_le _ _).trans (by omega)
    have hPpar : HasParity d P :=
      hasParity_add (hasParity_map_real_complex hpar)
        (hasParity_C_mul _ (hasParity_map_real_complex hCpar))
    have hQ0 : d = 0 → Q = 0 := fun hd0 ↦ by simp [Q, hB0 hd0]
    have hQpos : 0 < d → Q.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q := fun hd ↦
      ⟨(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans (hBpos hd).1),
       hasParity_C_mul _ (hasParity_map_real_complex (hBpos hd).2)⟩
    have hconj_real : ∀ f : ℝ[X], conjPoly (f.map (algebraMap ℝ ℂ)) = f.map (algebraMap ℝ ℂ) := by
      intro f; simp only [conjPoly, Polynomial.map_map]; congr 1; ext x; simp
    have hunit : P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q) = 1 := by
      have hPconj : conjPoly P =
          Poly.map (algebraMap ℝ ℂ) - C Complex.I * C_poly.map (algebraMap ℝ ℂ) := by
        simp only [P, conjPoly_add, conjPoly_mul, conjPoly_C, Complex.conj_I, hconj_real,
          map_neg, neg_mul, sub_eq_add_neg]
      have hQconj : conjPoly Q = -C Complex.I * B_poly.map (algebraMap ℝ ℂ) := by
        simp only [Q, conjPoly_mul, conjPoly_C, Complex.conj_I, hconj_real, map_neg, neg_mul]
      rw [hPconj, hQconj]
      have hCI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      have hmap_sum := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hsum
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.map_X] at hmap_sum
      calc (Poly.map (algebraMap ℝ ℂ) + C Complex.I * C_poly.map (algebraMap ℝ ℂ)) *
              (Poly.map (algebraMap ℝ ℂ) - C Complex.I * C_poly.map (algebraMap ℝ ℂ)) +
            (1 - X ^ 2) *
              (C Complex.I * B_poly.map (algebraMap ℝ ℂ) *
                (-C Complex.I * B_poly.map (algebraMap ℝ ℂ)))
          = Poly.map (algebraMap ℝ ℂ) ^ 2 -
              (C Complex.I : ℂ[X]) ^ 2 * C_poly.map (algebraMap ℝ ℂ) ^ 2 -
              (C Complex.I : ℂ[X]) ^ 2 * ((1 - X ^ 2) * B_poly.map (algebraMap ℝ ℂ) ^ 2) := by ring
        _ = Poly.map (algebraMap ℝ ℂ) ^ 2 + C_poly.map (algebraMap ℝ ℂ) ^ 2 +
            (1 - X ^ 2) * B_poly.map (algebraMap ℝ ℂ) ^ 2 := by rw [hCI2]; ring
        _ = 1 := hmap_sum
    obtain ⟨φ', hφ'⟩ := exists_qspWX_eq_poly_matrix d P Q hPdeg hPpar hQ0 hQpos hunit
    refine ⟨φ', fun a ha ↦ ?_⟩
    rw [hφ' a ha, plusExpect_qspPolyMatrix]
    have hevalR : ∀ f : ℝ[X], (f.map (algebraMap ℝ ℂ)).eval (a : ℂ) = ((f.eval a : ℝ) : ℂ) := by
      intro f; rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
    have hPre : (P.eval (a : ℂ)).re = Poly.eval a := by
      simp [P, hevalR]
    have hQre : (Q.eval (a : ℂ)).re = 0 := by
      simp [Q, hevalR]
    rw [hPre, hQre]
    simp

/-- Polynomial structure of the $(0, 0)$ entry of `qspReflection`: for any phase sequence
$\vec{\phi} \in \mathbb{R}^{d+1}$, there is a polynomial $P_{\mathrm{Refl}} \in \mathbb{C}[X]$
of degree $\le d$ and parity $d \bmod 2$ such that
$(U_{\mathrm{Reflection}}(\vec{\phi})(a))_{0,0} = P_{\mathrm{Refl}}(a)$ for all $a \in [-1, 1]$. -/
theorem qspReflection_exists_topLeft_poly {d : ℕ} (φ : Fin (d + 1) → ℝ) :
    ∃ P : ℂ[X], P.natDegree ≤ d ∧ HasParity d P ∧
      ∀ a ∈ Set.Icc (-1 : ℝ) 1, qspReflection φ a 0 0 = P.eval (a : ℂ) := by
  obtain ⟨P, _, hPdeg, hPpar, _, _, hmat⟩ := qspWX_exists_poly_matrix (reflectionToWXPhases φ)
  refine ⟨C ((-Complex.I) ^ d) * P, (Polynomial.natDegree_C_mul_le _ _).trans hPdeg,
    hasParity_C_mul _ hPpar, fun a ha ↦ ?_⟩
  rw [qspReflection_eq_neg_I_pow_mul_qspWX φ a, Matrix.smul_apply, hmat a ha]
  simp [qspPolyMatrix, smul_eq_mul]

/-- Real-part reflection QSP realization (matching the $|\mathrm{QSP}\rangle$ ancilla LCU in
`fig:2_QSVT`): any real polynomial $\mathrm{Poly} \in \mathbb{R}[X]$ satisfying Theorem 1's
conditions (i)--(iii) is realized as
$\frac{1}{2}((U_{\mathrm{Reflection}}(\vec{\phi})(a))_{0,0} +
(U_{\mathrm{Reflection}}(-\vec{\phi})(a))_{0,0})$ for some $\vec{\phi} \in \mathbb{R}^{d+1}$. -/
theorem exists_qspReflection_realPart_eq (d : ℕ) (Poly : ℝ[X])
    (hdeg : Poly.natDegree ≤ d) (hpar : HasParity d Poly)
    (hbdd : ∀ a ∈ Set.Icc (-1 : ℝ) 1, |Poly.eval a| ≤ 1) :
    ∃ φ : Fin (d + 1) → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      ((Poly.eval a : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (qspReflection φ a 0 0 + qspReflection (-φ) a 0 0) := by
  obtain ⟨C_poly, B_poly, hCdeg, hCpar, hB0, hBpos, hsum⟩ :=
    exists_real_qsp_completion Poly hdeg hpar hbdd
  let P : ℂ[X] := C (Complex.I ^ d) *
    (Poly.map (algebraMap ℝ ℂ) + C Complex.I * C_poly.map (algebraMap ℝ ℂ))
  let Q : ℂ[X] := C (Complex.I ^ d) * (C Complex.I * B_poly.map (algebraMap ℝ ℂ))
  have hPdeg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h1 : (Poly.map (algebraMap ℝ ℂ)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hdeg
    have h2 : (C Complex.I * C_poly.map (algebraMap ℝ ℂ)).natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans hCdeg)
    exact (Polynomial.natDegree_add_le _ _).trans (by omega)
  have hPpar : HasParity d P :=
    hasParity_C_mul _ (hasParity_add (hasParity_map_real_complex hpar)
      (hasParity_C_mul _ (hasParity_map_real_complex hCpar)))
  have hQ0 : d = 0 → Q = 0 := fun hd0 ↦ by simp [Q, hB0 hd0]
  have hQpos : 0 < d → Q.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q := fun hd ↦
    ⟨(Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_map_le.trans (hBpos hd).1)),
     hasParity_C_mul _ (hasParity_C_mul _ (hasParity_map_real_complex (hBpos hd).2))⟩
  have hconj_real : ∀ f : ℝ[X], conjPoly (f.map (algebraMap ℝ ℂ)) = f.map (algebraMap ℝ ℂ) := by
    intro f; simp only [conjPoly, Polynomial.map_map]; congr 1; ext x; simp
  have hId_mul : (Complex.I ^ d) * ((-Complex.I) ^ d) = 1 := by
    rw [← mul_pow]; simp
  have hunit : P * conjPoly P + (1 - X ^ 2) * (Q * conjPoly Q) = 1 := by
    have hconjId : starRingEnd ℂ (Complex.I ^ d) = (-Complex.I) ^ d := by
      rw [map_pow, Complex.conj_I]
    have hCId : C (Complex.I ^ d) * C ((-Complex.I) ^ d) = (1 : ℂ[X]) := by
      rw [← map_mul, hId_mul, map_one]
    have hPconj : conjPoly P = C ((-Complex.I) ^ d) *
        (Poly.map (algebraMap ℝ ℂ) - C Complex.I * C_poly.map (algebraMap ℝ ℂ)) := by
      simp only [P, conjPoly_add, conjPoly_mul, conjPoly_C, hconjId, Complex.conj_I, hconj_real,
        map_neg, neg_mul, sub_eq_add_neg]
    have hQconj : conjPoly Q = C ((-Complex.I) ^ d) *
        (-C Complex.I * B_poly.map (algebraMap ℝ ℂ)) := by
      simp only [Q, conjPoly_mul, conjPoly_C, hconjId, Complex.conj_I, hconj_real, map_neg, neg_mul]
    rw [hPconj, hQconj]
    have hCI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hmap_sum := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hsum
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X] at hmap_sum
    calc (C (Complex.I ^ d) *
            (Poly.map (algebraMap ℝ ℂ) + C Complex.I * C_poly.map (algebraMap ℝ ℂ))) *
          (C ((-Complex.I) ^ d) *
            (Poly.map (algebraMap ℝ ℂ) - C Complex.I * C_poly.map (algebraMap ℝ ℂ))) +
          (1 - X ^ 2) *
          ((C (Complex.I ^ d) * (C Complex.I * B_poly.map (algebraMap ℝ ℂ))) *
           (C ((-Complex.I) ^ d) * (-C Complex.I * B_poly.map (algebraMap ℝ ℂ))))
        = (C (Complex.I ^ d) * C ((-Complex.I) ^ d)) *
          (Poly.map (algebraMap ℝ ℂ) ^ 2 -
            (C Complex.I : ℂ[X]) ^ 2 * C_poly.map (algebraMap ℝ ℂ) ^ 2 -
            (C Complex.I : ℂ[X]) ^ 2 * ((1 - X ^ 2) * B_poly.map (algebraMap ℝ ℂ) ^ 2)) := by ring
      _ = Poly.map (algebraMap ℝ ℂ) ^ 2 + C_poly.map (algebraMap ℝ ℂ) ^ 2 +
          (1 - X ^ 2) * B_poly.map (algebraMap ℝ ℂ) ^ 2 := by rw [hCId, one_mul, hCI2]; ring
      _ = 1 := hmap_sum
  obtain ⟨φ', hφ'⟩ := exists_qspWX_eq_poly_matrix d P Q hPdeg hPpar hQ0 hQpos hunit
  let φ : Fin (d + 1) → ℝ := wxToReflectionPhases φ'
  refine ⟨φ, fun a ha ↦ ?_⟩
  rw [qspReflection_neg φ a, Matrix.map_apply, qspReflection_eq_neg_I_pow_mul_qspWX φ a,
    reflectionToWXPhases_wxToReflectionPhases, Matrix.smul_apply, hφ' a ha]
  have hevalR : ∀ f : ℝ[X], (f.map (algebraMap ℝ ℂ)).eval (a : ℂ) = ((f.eval a : ℝ) : ℂ) := by
    intro f; rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
  simp only [qspPolyMatrix, Matrix.of_apply, smul_eq_mul, P, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, hevalR]
  have hprod : (-Complex.I) ^ d * (Complex.I ^ d *
      (((Poly.eval a : ℝ) : ℂ) + Complex.I * ((C_poly.eval a : ℝ) : ℂ))) =
      ((Poly.eval a : ℝ) : ℂ) + Complex.I * ((C_poly.eval a : ℝ) : ℂ) := by
    rw [← mul_assoc, mul_comm ((-Complex.I) ^ d), hId_mul, one_mul]
  rw [hprod]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Joint non-vacuity witness for `theorem_qsp` and `qspReflection_ne_qspWX_of_odd`:
for degree `d = 3`, the cubic polynomial `T_3(x) / 2 = 2x^3 - (3/2)x` satisfies all hypotheses of
`theorem_qsp`, is realized in both QSP conventions, and demonstrates the odd-degree determinant
obstruction in Appendix A.2. -/
theorem theorem_qsp_nonvacuity_witness :
    (∃ φ' : Fin 4 → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      (((2 : ℝ) * a ^ 3 - (3 / 2 : ℝ) * a : ℝ) : ℂ) = plusExpect (qspWX φ' a)) ∧
    (∀ φ φ' : Fin 4 → ℝ, qspReflection φ (1 / 2) ≠ qspWX φ' (1 / 2)) := by
  let p : ℝ[X] := C (2 : ℝ) * X ^ 3 - C (3 / 2 : ℝ) * X
  have hp_deg : p.natDegree ≤ 3 := by
    have h1 : (C (2 : ℝ) * X ^ 3).natDegree ≤ 3 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (C (3 / 2 : ℝ) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have hp_par : HasParity 3 p := by
    rw [hasParity_iff]
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · simp [p]
    · omega
    · simp [p]
    · omega
    · simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X]
      simp
  have hp_bdd : ∀ a ∈ Set.Icc (-1 : ℝ) 1, |p.eval a| ≤ 1 := by
    intro a ha
    have hT3 : p.eval a = (1 / 2 : ℝ) * (Polynomial.Chebyshev.T ℝ 3).eval a := by
      have h3 : Polynomial.Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
        rw [show (3 : ℤ) = (1 : ℤ) + 2 by norm_num, Polynomial.Chebyshev.T_add_two]
        simp [Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
        ring
      simp [p, h3]; ring
    rw [hT3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcos : (Polynomial.Chebyshev.T ℝ 3).eval a = Real.cos (3 * Real.arccos a) := by
      have := Polynomial.Chebyshev.T_real_cos (n := 3) (θ := Real.arccos a)
      rw [Real.cos_arccos ha.1 ha.2] at this
      simpa using this
    rw [hcos]
    linarith [Real.abs_cos_le_one (3 * Real.arccos a)]
  refine ⟨?_, fun φ φ' ↦ qspReflection_ne_qspWX_of_odd ⟨1, rfl⟩ φ φ' (by norm_num)⟩
  obtain ⟨φ', hφ'⟩ := (theorem_qsp 3 p).mpr ⟨hp_deg, hp_par, hp_bdd⟩
  refine ⟨φ', fun a ha ↦ ?_⟩
  simpa [p] using hφ' a ha

end Papers.arxiv_2510_06837
