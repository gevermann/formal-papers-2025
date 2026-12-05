module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Adaptive vs. Non-Adaptive Quantum Phase Estimation

This module defines the mathematical objects studied in Noah Linden and Ronald de Wolf,
*Adaptive quantum phase estimation can be better than non-adaptive* (`arXiv:2511.05372`):

- The circular distance `circDist` on `ℝ / ℤ` and minimum phase separation `minPhaseGap`.
- The single-qubit phase gate `phaseGate φ` (`U_φ = diag(1, e^{2πiφ})`, eq. (3)), the
  controlled phase gate `ctrlPhaseGate φ` (`C(U_φ)`, Appendix A), Hadamard and QFT unitaries,
  and the state angle `stateAngle a b = arccos |⟨a|b⟩|` (Appendix A).
- Genuine non-adaptive quantum phase-estimation algorithms `NonAdaptiveAlgorithm F N W` using
  `U_φ^{⊗ N} ⊗ I_W` and a final `Cslib.Quantum.POVM` (Section 2.2, eq. (5)), together with the
  reduced `(N + 1)`-dimensional phase state (eq. (7)).
- Genuine adaptive quantum phase-estimation algorithms, both as coherent unitary circuits
  `AdaptiveCircuit F N W` and as general adaptive protocols `AdaptiveProtocol F W N` allowing
  intermediate Kraus measurements with classical branching (Section 1.1).
- The 4-phase set `fourPhaseSet k` (`F = F₁`, Section 2, eq. (4)) and general `2^{ℓ+1}`-phase
  sets `generalPhaseSet ℓ k` (`F_ℓ`, Section 3, eq. (24)).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

section CircularDistance

/-- Circular distance on `ℝ / ℤ`, defined as `|(φ - ψ) - round (φ - ψ)| ∈ [0, 1/2]`. -/
noncomputable def circDist (φ ψ : ℝ) : ℝ :=
  |(φ - ψ) - round (φ - ψ)|

/-- Circular distance is nonnegative. -/
theorem circDist_nonneg (φ ψ : ℝ) : 0 ≤ circDist φ ψ :=
  abs_nonneg _

/-- Circular distance is at most `1 / 2`. -/
theorem circDist_le_half (φ ψ : ℝ) : circDist φ ψ ≤ 1 / 2 :=
  abs_sub_round (φ - ψ)

/-- Explicit rounding formula for `circDist`. -/
theorem circDist_eq (φ ψ : ℝ) : circDist φ ψ = |φ - ψ - (round (φ - ψ) : ℝ)| := by
  unfold circDist; rfl

/-- Circular distance from a phase to itself is zero. -/
@[simp] theorem circDist_self (φ : ℝ) : circDist φ φ = 0 := by
  simp [circDist]

/-- Circular distance is invariant under shifting the first argument by an integer. -/
theorem circDist_add_int (φ ψ : ℝ) (m : ℤ) : circDist (φ + m) ψ = circDist φ ψ := by
  unfold circDist
  have h1 : φ + (m : ℝ) - ψ = (φ - ψ) + (m : ℝ) := by ring
  rw [h1, round_add_intCast]
  push_cast
  ring_nf

/-- Circular distance is invariant under shifting the second argument by an integer. -/
theorem circDist_sub_int (φ ψ : ℝ) (m : ℤ) : circDist φ (ψ + m) = circDist φ ψ := by
  unfold circDist
  have h1 : φ - (ψ + (m : ℝ)) = (φ - ψ) - (m : ℝ) := by ring
  rw [h1, round_sub_intCast]
  push_cast
  ring_nf

/-- `circDist φ ψ` minimizes `|φ - ψ - m|` over all integers `m`. -/
theorem circDist_le_abs_sub_int (φ ψ : ℝ) (m : ℤ) : circDist φ ψ ≤ |φ - ψ - m| := by
  unfold circDist
  by_cases hm : m = round (φ - ψ)
  · rw [hm]
  · have hge1 : (1 : ℝ) ≤ |((round (φ - ψ) : ℤ) - m : ℝ)| := by
      have hne : round (φ - ψ) - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
      have h1 : (1 : ℤ) ≤ |round (φ - ψ) - m| := Int.one_le_abs hne
      exact_mod_cast h1
    have htri : |((round (φ - ψ) : ℤ) - m : ℝ)| ≤
        |(φ - ψ) - (round (φ - ψ) : ℝ)| + |(φ - ψ) - (m : ℝ)| := by
      have heq : ((round (φ - ψ) : ℤ) - m : ℝ) =
          ((φ - ψ) - (m : ℝ)) - ((φ - ψ) - (round (φ - ψ) : ℝ)) := by ring
      rw [heq]
      linarith [abs_sub ((φ - ψ) - (m : ℝ)) ((φ - ψ) - (round (φ - ψ) : ℝ))]
    have hhalf : |(φ - ψ) - (round (φ - ψ) : ℝ)| ≤ 1 / 2 := abs_sub_round (φ - ψ)
    linarith

/-- Circular distance is symmetric. -/
theorem circDist_comm (φ ψ : ℝ) : circDist φ ψ = circDist ψ φ := by
  apply le_antisymm
  · have h := circDist_le_abs_sub_int φ ψ (-round (ψ - φ))
    have h2 : φ - ψ - ((-round (ψ - φ) : ℤ) : ℝ) = -((ψ - φ) - round (ψ - φ)) := by
      push_cast; ring
    rw [h2, abs_neg] at h
    exact h
  · have h := circDist_le_abs_sub_int ψ φ (-round (φ - ψ))
    have h2 : ψ - φ - ((-round (φ - ψ) : ℤ) : ℝ) = -((φ - ψ) - round (φ - ψ)) := by
      push_cast; ring
    rw [h2, abs_neg] at h
    exact h

/-- Circular distance of `φ₂ - φ₁` from `0` equals `circDist φ₁ φ₂`. -/
theorem circDist_sub_zero (φ₁ φ₂ : ℝ) : circDist (φ₂ - φ₁) 0 = circDist φ₁ φ₂ := by
  rw [circDist_comm φ₁ φ₂]
  unfold circDist
  simp

/-- Circular distance satisfies the triangle inequality. -/
theorem circDist_triangle (φ ψ χ : ℝ) : circDist φ χ ≤ circDist φ ψ + circDist ψ χ := by
  let m₁ : ℤ := round (φ - ψ)
  let m₂ : ℤ := round (ψ - χ)
  calc
    circDist φ χ ≤ |φ - χ - ((m₁ + m₂ : ℤ) : ℝ)| := circDist_le_abs_sub_int φ χ (m₁ + m₂)
    _ = |((φ - ψ) - m₁) + ((ψ - χ) - m₂)| := by push_cast; ring_nf
    _ ≤ |(φ - ψ) - m₁| + |(ψ - χ) - m₂| := abs_add_le _ _
    _ = circDist φ ψ + circDist ψ χ := rfl

/-- When `|φ - ψ| ≤ 1 / 2`, circular distance equals ordinary absolute difference. -/
theorem circDist_eq_of_abs_le_half {φ ψ : ℝ} (h : |φ - ψ| ≤ 1 / 2) :
    circDist φ ψ = |φ - ψ| := by
  apply le_antisymm
  · simpa using circDist_le_abs_sub_int φ ψ 0
  · unfold circDist
    by_cases hm : round (φ - ψ) = 0
    · simp [hm]
    · have h1 : (1 : ℝ) ≤ |(round (φ - ψ) : ℝ)| := by
        have hge : (1 : ℤ) ≤ |round (φ - ψ)| := Int.one_le_abs hm
        exact_mod_cast hge
      have htri : |(round (φ - ψ) : ℝ)| ≤
          |φ - ψ| + |(φ - ψ) - (round (φ - ψ) : ℝ)| := by
        calc
          |(round (φ - ψ) : ℝ)| = |(φ - ψ) - ((φ - ψ) - (round (φ - ψ) : ℝ))| := by ring_nf
          _ ≤ |φ - ψ| + |(φ - ψ) - (round (φ - ψ) : ℝ)| := abs_sub _ _
      linarith

/-- Cosine of `π * circDist φ ψ` equals `|cos (π * (φ - ψ))|`. -/
theorem cos_pi_circDist (φ ψ : ℝ) :
    Real.cos (Real.pi * circDist φ ψ) = |Real.cos (Real.pi * (φ - ψ))| := by
  unfold circDist
  have hle : |(φ - ψ) - round (φ - ψ)| ≤ 1 / 2 := abs_sub_round (φ - ψ)
  have hpi_nn : 0 ≤ Real.pi * |(φ - ψ) - round (φ - ψ)| := by positivity
  have hcos_nn : 0 ≤ Real.cos (Real.pi * |(φ - ψ) - round (φ - ψ)|) := by
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_eq : Real.cos (Real.pi * |(φ - ψ) - round (φ - ψ)|) =
      Real.cos (Real.pi * ((φ - ψ) - round (φ - ψ))) := by
    rw [show Real.pi * |(φ - ψ) - round (φ - ψ)| =
        |Real.pi * ((φ - ψ) - round (φ - ψ))| by rw [abs_mul, abs_of_pos Real.pi_pos]]
    exact Real.cos_abs _
  have hshift : Real.pi * (φ - ψ) =
      Real.pi * ((φ - ψ) - round (φ - ψ)) + (round (φ - ψ) : ℤ) * Real.pi := by
    ring
  rw [hshift, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    ← hcos_eq, abs_of_nonneg hcos_nn]

/-- Circular distance vanishes iff the phases differ by an integer. -/
theorem circDist_eq_zero_iff (φ ψ : ℝ) : circDist φ ψ = 0 ↔ ∃ m : ℤ, φ - ψ = m := by
  constructor
  · intro h
    refine ⟨round (φ - ψ), ?_⟩
    unfold circDist at h
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨m, hm⟩
    apply le_antisymm _ (circDist_nonneg φ ψ)
    have h := circDist_le_abs_sub_int φ ψ m
    rwa [hm, sub_self, abs_zero] at h

/-- Distinct phases in `[0, 1)` have strictly positive circular distance. -/
theorem circDist_pos_of_mem_Ico_ne {φ ψ : ℝ} (hφ : φ ∈ Set.Ico (0 : ℝ) 1)
    (hψ : ψ ∈ Set.Ico (0 : ℝ) 1) (hne : φ ≠ ψ) : 0 < circDist φ ψ := by
  refine lt_of_le_of_ne (circDist_nonneg φ ψ) (Ne.symm ?_)
  intro h0
  rcases (circDist_eq_zero_iff φ ψ).mp h0 with ⟨m, hm⟩
  have hlt : -1 < (m : ℝ) := by linarith [hφ.1, hψ.2]
  have hgt : (m : ℝ) < 1 := by linarith [hφ.2, hψ.1]
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by exact_mod_cast hlt
    have h2 : m < (1 : ℤ) := by exact_mod_cast hgt
    omega
  subst hm0
  exact hne (sub_eq_zero.mp (by simpa using hm))

/-- Minimum circular separation `δ = min { circDist φ φ' | φ ≠ φ' ∈ F }` of a finite set of
phases `F` (Section 4). Takes the value `0` when `F` has fewer than two elements. -/
noncomputable def minPhaseGap (F : Finset ℝ) : ℝ :=
  if h : F.offDiag.Nonempty then F.offDiag.inf' h (fun p ↦ circDist p.1 p.2) else 0

/-- `minPhaseGap F` is nonnegative. -/
theorem minPhaseGap_nonneg (F : Finset ℝ) : 0 ≤ minPhaseGap F := by
  unfold minPhaseGap
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun p _ ↦ circDist_nonneg p.1 p.2
  · exact le_rfl

/-- Any two distinct phases in `F` have circular distance at least `minPhaseGap F`. -/
theorem minPhaseGap_le {F : Finset ℝ} {φ ψ : ℝ} (hφ : φ ∈ F) (hψ : ψ ∈ F) (hne : φ ≠ ψ) :
    minPhaseGap F ≤ circDist φ ψ := by
  have hmem : (φ, ψ) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hφ, hψ, hne⟩
  have hne' : F.offDiag.Nonempty := ⟨(φ, ψ), hmem⟩
  unfold minPhaseGap
  simp only [hne', ↓reduceDIte]
  exact Finset.inf'_le (fun p : ℝ × ℝ ↦ circDist p.1 p.2) hmem

/-- When `2 ≤ F.card`, `minPhaseGap F` is attained by a pair of distinct phases in `F`. -/
theorem exists_circDist_eq_minPhaseGap {F : Finset ℝ} (hcard : 2 ≤ F.card) :
    ∃ φ ∈ F, ∃ ψ ∈ F, φ ≠ ψ ∧ circDist φ ψ = minPhaseGap F := by
  have h1 : 1 < F.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  have hne' : F.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  rcases Finset.exists_mem_eq_inf' hne' (fun p : ℝ × ℝ ↦ circDist p.1 p.2) with ⟨⟨φ, ψ⟩, hmem, heq⟩
  rcases Finset.mem_offDiag.mp hmem with ⟨hφ, hψ, hne⟩
  refine ⟨φ, hφ, ψ, hψ, hne, ?_⟩
  unfold minPhaseGap
  simp only [hne', ↓reduceDIte]
  exact heq.symm

/-- If `F ⊆ [0, 1)` has at least two elements, its minimum circular gap is strictly positive. -/
theorem minPhaseGap_pos {F : Finset ℝ} (hcard : 2 ≤ F.card)
    (hIco : ∀ φ ∈ F, φ ∈ Set.Ico (0 : ℝ) 1) : 0 < minPhaseGap F := by
  rcases exists_circDist_eq_minPhaseGap hcard with ⟨φ, hφ, ψ, hψ, hne, heq⟩
  rw [← heq]
  exact circDist_pos_of_mem_Ico_ne (hIco φ hφ) (hIco ψ hψ) hne

end CircularDistance

section QuantumGates

/-- Complex phase factor `e^{2π i θ}`. -/
noncomputable def phaseExp (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

/-- `phaseExp 0 = 1`. -/
@[simp] theorem phaseExp_zero : phaseExp 0 = 1 := by
  simp [phaseExp]

/-- `phaseExp` turns addition into multiplication. -/
theorem phaseExp_add (θ₁ θ₂ : ℝ) : phaseExp (θ₁ + θ₂) = phaseExp θ₁ * phaseExp θ₂ := by
  unfold phaseExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `phaseExp (-θ)` is the inverse of `phaseExp θ`. -/
theorem phaseExp_neg (θ : ℝ) : phaseExp (-θ) = (phaseExp θ)⁻¹ := by
  unfold phaseExp
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Complex conjugate of `phaseExp θ` is `phaseExp (-θ)`. -/
theorem star_phaseExp (θ : ℝ) : star (phaseExp θ) = phaseExp (-θ) := by
  unfold phaseExp
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- `phaseExp θ` lies on the unit circle. -/
@[simp] theorem norm_phaseExp (θ : ℝ) : ‖phaseExp θ‖ = 1 := by
  unfold phaseExp
  have h : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- `phaseExp m = 1` for every integer `m`. -/
theorem phaseExp_int (m : ℤ) : phaseExp (m : ℝ) = 1 := by
  unfold phaseExp
  have h : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ)) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [Complex.ofReal_intCast, h, Complex.exp_int_mul_two_pi_mul_I]

/-- `phaseExp (1 / 2) = -1`. -/
theorem phaseExp_half : phaseExp (1 / 2) = -1 := by
  unfold phaseExp
  have h : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-- Natural-number power of `phaseExp`. -/
theorem phaseExp_pow (θ : ℝ) (n : ℕ) : phaseExp θ ^ n = phaseExp (n * θ) := by
  unfold phaseExp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Real and imaginary parts of `phaseExp θ`. -/
theorem phaseExp_eq_cos_add_sin (θ : ℝ) :
    phaseExp θ = Real.cos (2 * Real.pi * θ) + Real.sin (2 * Real.pi * θ) * Complex.I := by
  unfold phaseExp
  have h : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Real part of `phaseExp θ` is `cos (2π θ)`. -/
@[simp] theorem phaseExp_re (θ : ℝ) : (phaseExp θ).re = Real.cos (2 * Real.pi * θ) := by
  rw [phaseExp_eq_cos_add_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Imaginary part of `phaseExp θ` is `sin (2π θ)`. -/
@[simp] theorem phaseExp_im (θ : ℝ) : (phaseExp θ).im = Real.sin (2 * Real.pi * θ) := by
  rw [phaseExp_eq_cos_add_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- Apply a matrix `A : Matrix m n ℂ` to a quantum state vector `ψ : EuclideanSpace ℂ n`. -/
noncomputable def applyMatrix {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) : EuclideanSpace ℂ m :=
  WithLp.toLp 2 (A *ᵥ ψ.ofLp)

/-- Coordinate evaluation of `applyMatrix`. -/
@[simp] theorem applyMatrix_apply {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (ψ : EuclideanSpace ℂ n) (i : m) : (applyMatrix A ψ).ofLp i = (A *ᵥ ψ.ofLp) i := by
  unfold applyMatrix
  rfl

/-- Applying the identity matrix leaves a state unchanged. -/
@[simp] theorem applyMatrix_one {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : EuclideanSpace ℂ n) : applyMatrix (1 : Matrix n n ℂ) ψ = ψ := by
  ext i
  simp [applyMatrix]

/-- Applying a matrix product equals sequential application. -/
theorem applyMatrix_mul {l m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (ψ : EuclideanSpace ℂ n) :
    applyMatrix (A * B) ψ = applyMatrix A (applyMatrix B ψ) := by
  ext i
  simp [applyMatrix, Matrix.mulVec_mulVec]

/-- Applying a diagonal matrix multiplies each coordinate by the corresponding diagonal entry. -/
theorem applyMatrix_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (ψ : EuclideanSpace ℂ n) (i : n) :
    (applyMatrix (Matrix.diagonal d) ψ).ofLp i = d i * ψ.ofLp i := by
  simp [applyMatrix, Matrix.mulVec_diagonal]

/-- Applying a matrix is linear in the state vector (addition). -/
theorem applyMatrix_add {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (ψ φ : EuclideanSpace ℂ n) :
    applyMatrix A (ψ + φ) = applyMatrix A ψ + applyMatrix A φ := by
  ext i
  simp [applyMatrix, Matrix.mulVec_add]

/-- Applying a matrix is linear in the state vector (scalar multiplication). -/
theorem applyMatrix_smul {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (c : ℂ)
    (ψ : EuclideanSpace ℂ n) : applyMatrix A (c • ψ) = c • applyMatrix A ψ := by
  ext i
  simp [applyMatrix, Matrix.mulVec_smul]

/-- Applying a unitary matrix preserves the Euclidean norm of a state. -/
theorem norm_applyMatrix_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ : EuclideanSpace ℂ n) :
    ‖applyMatrix U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  exact Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hUU ψ

/-- Applying a unitary matrix preserves inner products between states. -/
theorem inner_applyMatrix_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ φ : EuclideanSpace ℂ n) :
    inner ℂ (applyMatrix U ψ) (applyMatrix U φ) = inner ℂ ψ φ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [PiLp.inner_apply, RCLike.inner_apply, applyMatrix_apply]
  have h1 : ∀ v w : n → ℂ, ∑ i, w i * (starRingEnd ℂ) (v i) = star v ⬝ᵥ w := by
    intro v w
    simp [dotProduct, mul_comm]
  rw [h1, h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU,
    Matrix.vecMul_one]

/-- Applying a Kronecker product of matrices to a product state acts factorwise. -/
theorem applyMatrix_kronecker_prodState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    applyMatrix (A ⊗ₖ B) (prodState ψ φ) = prodState (applyMatrix A ψ) (applyMatrix B φ) := by
  ext p
  simp [applyMatrix, kronecker_mulVec_prodState, prodState_apply]

/-- A diagonal matrix with unit-modulus diagonal entries is unitary. -/
theorem diagonal_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) : Matrix.diagonal d ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply, Complex.star_def]
  rw [Complex.conj_mul']
  norm_cast
  simp [hd i]

/-- Kronecker product of unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- The single-qubit phase gate `U_φ = diag(1, e^{2πiφ})` (Section 1.2, eq. (3)). -/
noncomputable def phaseGate (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then phaseExp φ else 1

/-- Entrywise formula for `phaseGate`. -/
theorem phaseGate_eq_diagonal (φ : ℝ) :
    phaseGate φ = Matrix.diagonal fun b ↦ if b then phaseExp φ else 1 := by
  unfold phaseGate; rfl

/-- `phaseGate φ` is a unitary matrix. -/
theorem phaseGate_mem_unitaryGroup (φ : ℝ) : phaseGate φ ∈ Matrix.unitaryGroup Bool ℂ :=
  diagonal_mem_unitaryGroup fun b ↦ by cases b <;> simp

/-- Power of `phaseGate φ` equals `phaseGate (m * φ)`. -/
theorem phaseGate_pow (φ : ℝ) (m : ℕ) : phaseGate φ ^ m = phaseGate (m * φ) := by
  unfold phaseGate
  rw [Matrix.diagonal_pow]
  congr 1
  funext b
  cases b
  · simp
  · simp [phaseExp_pow]

/-- The two-qubit controlled phase gate `C(U_φ)` (Appendix A, eq. (38)), acting by `e^{2πiφ}`
on `|11⟩` and as the identity on `|00⟩, |01⟩, |10⟩`. -/
noncomputable def ctrlPhaseGate (φ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun p ↦ if p.1 && p.2 then phaseExp φ else 1

/-- Diagonal representation of `C(U_φ) ⊗ I_W`. -/
theorem ctrlPhaseGate_kronecker_one (φ : ℝ) (W : Type*) [DecidableEq W] :
    ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ) =
      Matrix.diagonal (fun p : (Bool × Bool) × W ↦
        if p.1.1 && p.1.2 then phaseExp φ else 1) := by
  ext ⟨⟨a₁, b₁⟩, w₁⟩ ⟨⟨a₂, b₂⟩, w₂⟩
  simp only [Matrix.kroneckerMap_apply, ctrlPhaseGate, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hw : w₁ = w₂
  · subst hw
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp
  · have hne : ((a₁, b₁), w₁) ≠ ((a₂, b₂), w₂) := fun h ↦ hw (Prod.mk.inj h).2
    simp [hw, hne]

/-- Composition law `C(U_{φ₁}) * C(U_{φ₂}) = C(U_{φ₁ + φ₂})`. -/
theorem ctrlPhaseGate_mul (φ₁ φ₂ : ℝ) :
    ctrlPhaseGate φ₁ * ctrlPhaseGate φ₂ = ctrlPhaseGate (φ₁ + φ₂) := by
  unfold ctrlPhaseGate
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [phaseExp_add]

/-- `C(U_0) = 1`. -/
theorem ctrlPhaseGate_zero : ctrlPhaseGate 0 = 1 := by
  unfold ctrlPhaseGate
  rw [← Matrix.diagonal_one]
  congr 1
  funext p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp

/-- `ctrlPhaseGate φ` is a unitary matrix. -/
theorem ctrlPhaseGate_mem_unitaryGroup (φ : ℝ) :
    ctrlPhaseGate φ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  diagonal_mem_unitaryGroup fun p ↦ by
    cases p with
    | mk a b => cases a <;> cases b <;> simp

/-- Controlled-swap permutation on `(control, target, ancilla)` that swaps `target` and `ancilla`
when `control = false` (Section 1.2). -/
def cswapZeroPerm : Equiv.Perm ((Bool × Bool) × Bool) where
  toFun p := if p.1.1 then p else ((p.1.1, p.2), p.1.2)
  invFun p := if p.1.1 then p else ((p.1.1, p.2), p.1.2)
  left_inv p := by rcases p with ⟨⟨c, t⟩, a⟩; cases c <;> simp
  right_inv p := by rcases p with ⟨⟨c, t⟩, a⟩; cases c <;> simp

/-- Unitary matrix implementing `cswapZeroPerm`. -/
noncomputable def cswapZeroGate : Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ :=
  Matrix.of fun p q ↦ if cswapZeroPerm p = q then 1 else 0

/-- `cswapZeroGate` is unitary. -/
theorem cswapZeroGate_mem_unitaryGroup :
    cswapZeroGate ∈ Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [cswapZeroGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hsum : ∑ r : (Bool × Bool) × Bool,
      star (if cswapZeroPerm r = p then (1 : ℂ) else 0) *
        (if cswapZeroPerm r = q then (1 : ℂ) else 0) =
      if p = q then 1 else 0 := by
    rw [Finset.sum_eq_single (cswapZeroPerm.symm p)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
    · intro r _ hr
      have hne : cswapZeroPerm r ≠ p := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact hsum

/-- Section 1.2: controlled-`U_φ` can be implemented from a single call to `U_φ` on the target
qubit and an ancilla qubit initialized to `|0⟩`, conjugated by the `φ`-independent unitary
`cswapZeroGate`. -/
theorem ctrlPhaseGate_via_single_phaseGate (φ : ℝ) (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    applyMatrix (cswapZeroGate * (((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseGate φ) ⊗ₖ
        (1 : Matrix Bool Bool ℂ)) * cswapZeroGate) (prodState ψ (ket false)) =
      prodState (applyMatrix (ctrlPhaseGate φ) ψ) (ket false) := by
  ext ⟨⟨c, t⟩, a⟩
  simp only [applyMatrix_mul, applyMatrix_apply]
  have hcswap : ∀ (v : EuclideanSpace ℂ ((Bool × Bool) × Bool)) (p : (Bool × Bool) × Bool),
      (cswapZeroGate *ᵥ v.ofLp) p = v.ofLp (cswapZeroPerm p) := by
    intro v p
    simp only [cswapZeroGate, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (cswapZeroPerm p)]
    · simp
    · intro r _ hr
      have hne : cswapZeroPerm p ≠ r := Ne.symm hr
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdiag : ((1 : Matrix Bool Bool ℂ) ⊗ₖ phaseGate φ) ⊗ₖ (1 : Matrix Bool Bool ℂ) =
      Matrix.diagonal (fun p : (Bool × Bool) × Bool ↦ if p.1.2 then phaseExp φ else 1) := by
    ext ⟨⟨c1, t1⟩, a1⟩ ⟨⟨c2, t2⟩, a2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, phaseGate, Matrix.diagonal_apply]
    cases c1 <;> cases c2 <;> cases t1 <;> cases t2 <;> cases a1 <;> cases a2 <;> simp
  rw [hcswap, hdiag]
  change (Matrix.diagonal (fun p : (Bool × Bool) × Bool ↦ if p.1.2 then phaseExp φ else 1) *ᵥ
      (applyMatrix cswapZeroGate (prodState ψ (ket false))).ofLp) (cswapZeroPerm ((c, t), a)) = _
  rw [Matrix.mulVec_diagonal, applyMatrix_apply, hcswap]
  simp only [cswapZeroPerm, Equiv.coe_fn_mk, prodState_apply, ket_apply, ctrlPhaseGate,
    Matrix.mulVec_diagonal, applyMatrix_apply]
  cases c <;> cases t <;> cases a <;> simp

/-- Single-qubit state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun _ ↦ ((Real.sqrt 2)⁻¹ : ℂ))

/-- Coordinate evaluation of `|+⟩`. -/
theorem ketPlus_apply (b : Bool) : ketPlus.ofLp b = ((Real.sqrt 2)⁻¹ : ℂ) := by
  unfold ketPlus; rfl

/-- Single-qubit state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun b ↦ if b then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ))

/-- Coordinate evaluation of `|-⟩`. -/
theorem ketMinus_apply (b : Bool) :
    ketMinus.ofLp b = if b then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ) := by
  unfold ketMinus; rfl

/-- `|+⟩` is a unit vector. -/
@[simp] theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, ketPlus, WithLp.ofLp_toLp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

/-- `|-⟩` is a unit vector. -/
@[simp] theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_bool, ketMinus, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true,
      norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg ketMinus]

/-- `|+⟩` and `|-⟩` are orthogonal. -/
@[simp] theorem inner_ketPlus_ketMinus : inner ℂ ketPlus ketMinus = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp only [ketPlus, ketMinus, WithLp.ofLp_toLp, RCLike.inner_apply, ↓reduceIte,
    Bool.false_eq_true, map_inv₀, Complex.conj_ofReal]
  ring

/-- The single-qubit Hadamard gate `H`. -/
noncomputable def hadamardGate : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    if a && b then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ)

/-- `hadamardGate` is self-inverse (`H * H = 1`). -/
theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamardGate, Matrix.of_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp [h2] <;> ring

/-- `hadamardGate` is Hermitian. -/
theorem hadamardGate_isHermitian : hadamardGate.IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, hadamardGate, Matrix.of_apply]
  cases a <;> cases b <;> simp

/-- `hadamardGate` is unitary. -/
theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamardGate_isHermitian.eq,
    hadamardGate_mul_self]

/-- `H |0⟩ = |+⟩`. -/
theorem applyMatrix_hadamard_ket_false : applyMatrix hadamardGate (ket false) = ketPlus := by
  ext b
  simp only [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_bool, hadamardGate,
    Matrix.of_apply, ket_apply, ketPlus, WithLp.ofLp_toLp]
  cases b <;> simp

/-- `H |1⟩ = |-⟩`. -/
theorem applyMatrix_hadamard_ket_true : applyMatrix hadamardGate (ket true) = ketMinus := by
  ext b
  simp only [applyMatrix_apply, Matrix.mulVec, dotProduct, Fintype.sum_bool, hadamardGate,
    Matrix.of_apply, ket_apply, ketMinus, WithLp.ofLp_toLp]
  cases b <;> simp

/-- `H |+⟩ = |0⟩`. -/
theorem applyMatrix_hadamard_ketPlus : applyMatrix hadamardGate ketPlus = ket false := by
  rw [← applyMatrix_hadamard_ket_false, ← applyMatrix_mul, hadamardGate_mul_self, applyMatrix_one]

/-- `H |-⟩ = |1⟩`. -/
theorem applyMatrix_hadamard_ketMinus : applyMatrix hadamardGate ketMinus = ket true := by
  rw [← applyMatrix_hadamard_ket_true, ← applyMatrix_mul, hadamardGate_mul_self, applyMatrix_one]

/-- The `k`-qubit Quantum Fourier Transform matrix `Q` on `Fin (2 ^ k)` with entries
`Q_{j,a} = 2^{-k/2} e^{2π i j a / 2^k}` (Section 1.1). -/
noncomputable def qftMatrix (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun j a ↦
    ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℂ) * phaseExp ((j.1 * a.1 : ℕ) / (2 : ℝ) ^ k)

/-- Entrywise evaluation of `qftMatrix`. -/
theorem qftMatrix_apply (k : ℕ) (j a : Fin (2 ^ k)) :
    qftMatrix k j a =
      ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℂ) * phaseExp ((j.1 * a.1 : ℕ) / (2 : ℝ) ^ k) := by
  unfold qftMatrix; rfl

/-- Geometric sum of `M`-th roots of unity: `∑_{j=0}^{M-1} e^{2π i j d / M} = 0` when
`¬ (M ∣ d)` (with `d : ℤ`, `0 < M`). -/
theorem sum_phaseExp_div_eq_zero {M : ℕ} (hM : 0 < M) {d : ℤ} (hd : ¬ ((M : ℤ) ∣ d)) :
    ∑ j : Fin M, phaseExp ((j.1 : ℝ) * (d : ℝ) / (M : ℝ)) = 0 := by
  let ω : ℂ := phaseExp ((d : ℝ) / (M : ℝ))
  have hω : ω ≠ 1 := by
    intro h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : ((d : ℝ) / (M : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      simpa [mul_comm, mul_left_comm, mul_assoc] using hm
    have hdivR : (d : ℝ) / (M : ℝ) = (m : ℝ) := by
      have := congr_arg Complex.re hdiv
      simpa using this
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hdm : (d : ℝ) = (m : ℝ) * (M : ℝ) := (div_eq_iff hM0).mp hdivR
    have hdm' : d = m * (M : ℤ) := by exact_mod_cast hdm
    exact hd ⟨m, by rw [hdm', mul_comm]⟩
  have hsum : ∑ j : Fin M, phaseExp ((j.1 : ℝ) * (d : ℝ) / (M : ℝ)) =
      ∑ j ∈ Finset.range M, ω ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ phaseExp ((j : ℝ) * (d : ℝ) / (M : ℝ))) M]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ω, phaseExp_pow]
    congr 1
    ring
  rw [hsum, geom_sum_eq hω]
  have hpow : ω ^ M = 1 := by
    simp only [ω, phaseExp_pow]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have : (M : ℝ) * ((d : ℝ) / (M : ℝ)) = (d : ℝ) := by field_simp
    rw [this, phaseExp_int]
  rw [hpow, sub_self, zero_div]

/-- `qftMatrix k` is unitary (`Qᴴ * Q = 1`). -/
theorem qftMatrix_mem_unitaryGroup (k : ℕ) :
    qftMatrix k ∈ Matrix.unitaryGroup (Fin (2 ^ k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qftMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsq : (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ k : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    push_cast
    rfl
  have hterm : ∀ j : Fin (2 ^ k),
      star (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 * a.1 : ℕ) / (2 : ℝ) ^ k)) *
        (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 * b.1 : ℕ) / (2 : ℝ) ^ k)) =
      (((2 : ℝ) ^ k : ℂ)⁻¹) *
        phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k) := by
    intro j
    rw [star_mul', star_phaseExp, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    calc
      ↑(Real.sqrt ((2 : ℝ) ^ k))⁻¹ * phaseExp (-((j.1 * a.1 : ℕ) / (2 : ℝ) ^ k)) *
          (↑(Real.sqrt ((2 : ℝ) ^ k))⁻¹ * phaseExp ((j.1 * b.1 : ℕ) / (2 : ℝ) ^ k))
        = (↑(Real.sqrt ((2 : ℝ) ^ k))⁻¹ * ↑(Real.sqrt ((2 : ℝ) ^ k))⁻¹) *
            (phaseExp (-((j.1 * a.1 : ℕ) / (2 : ℝ) ^ k)) *
              phaseExp ((j.1 * b.1 : ℕ) / (2 : ℝ) ^ k)) := by ring
      _ = (((2 : ℝ) ^ k : ℂ)⁻¹) *
            phaseExp (-((j.1 * a.1 : ℕ) / (2 : ℝ) ^ k) + (j.1 * b.1 : ℕ) / (2 : ℝ) ^ k) := by
          rw [hsq, ← phaseExp_add]
      _ = (((2 : ℝ) ^ k : ℂ)⁻¹) *
            phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k) := by
          congr 2
          push_cast
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, phaseExp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hne : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ hne
  · simp only [hab, ↓reduceIte]
    have hMpos : 0 < 2 ^ k := by positivity
    have hndiv : ¬ (((2 ^ k : ℕ) : ℤ) ∣ ((b.1 : ℤ) - (a.1 : ℤ))) := by
      rintro ⟨m, hm⟩
      have ha : (a.1 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast a.2
      have hb : (b.1 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast b.2
      have hne' : (b.1 : ℤ) - (a.1 : ℤ) ≠ 0 := by
        intro h0
        exact hab (Fin.ext (by omega))
      have hm0 : m = 0 := by nlinarith
      subst hm0
      exact hne' (by simpa using hm)
    have hzero := sum_phaseExp_div_eq_zero hMpos hndiv
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hzero
    rw [hzero, mul_zero]

/-- Angle `θ(a, b) = arccos |⟨a|b⟩| ∈ [0, π/2]` between two quantum states
(Appendix A, eq. (36)). -/
noncomputable def stateAngle {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) : ℝ :=
  Real.arccos ‖inner ℂ a b‖

/-- Upper bound `stateAngle a b ≤ θ` from `cos θ ≤ |⟨a|b⟩|` when `θ ∈ [0, π]`. -/
theorem stateAngle_le_of_cos_le {ι : Type*} [Fintype ι] {a b : EuclideanSpace ℂ ι} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (hcos : Real.cos θ ≤ ‖inner ℂ a b‖) :
    stateAngle a b ≤ θ := by
  unfold stateAngle
  calc
    Real.arccos ‖inner ℂ a b‖ ≤ Real.arccos (Real.cos θ) := Real.arccos_le_arccos hcos
    _ = θ := Real.arccos_cos hθ0 hθpi

/-- `stateAngle` is nonnegative. -/
theorem stateAngle_nonneg {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) :
    0 ≤ stateAngle a b :=
  Real.arccos_nonneg _

/-- `stateAngle` is at most `π / 2`. -/
theorem stateAngle_le_pi_div_two {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) :
    stateAngle a b ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (norm_nonneg _)

/-- For normalized states `a` and `b`, `cos (stateAngle a b) = |⟨a|b⟩|`. -/
theorem cos_stateAngle {ι : Type*} [Fintype ι] {a b : EuclideanSpace ℂ ι}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : Real.cos (stateAngle a b) = ‖inner ℂ a b‖ := by
  unfold stateAngle
  apply Real.cos_arccos
  · linarith [norm_nonneg (inner ℂ a b)]
  · calc
      ‖inner ℂ a b‖ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm a b
      _ = 1 := by rw [ha, hb, mul_one]

/-- `stateAngle` is symmetric. -/
theorem stateAngle_comm {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) :
    stateAngle a b = stateAngle b a := by
  unfold stateAngle
  rw [← inner_conj_symm, RCLike.norm_conj]

/-- `stateAngle a a = 0` for any normalized state `a`. -/
theorem stateAngle_self {ι : Type*} [Fintype ι] {a : EuclideanSpace ℂ ι} (ha : ‖a‖ = 1) :
    stateAngle a a = 0 := by
  unfold stateAngle
  rw [inner_self_eq_norm_sq_to_K, ha]
  simp

/-- Unitary transformations preserve `stateAngle`. -/
theorem stateAngle_applyMatrix_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a b : EuclideanSpace ℂ ι) :
    stateAngle (applyMatrix U a) (applyMatrix U b) = stateAngle a b := by
  unfold stateAngle
  rw [inner_applyMatrix_of_mem_unitaryGroup hU]

end QuantumGates

section AlgorithmModels

universe u

/-- Hamming weight `|x|` of an `N`-bit string `x : Fin N → Bool`. -/
def hammingWeight {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ x i = true).card

/-- Card formula for `hammingWeight`. -/
theorem hammingWeight_eq {N : ℕ} (x : Fin N → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin N ↦ x i = true).card := by
  unfold hammingWeight; rfl

/-- Hamming weight of an `N`-bit string is at most `N`. -/
theorem hammingWeight_le {N : ℕ} (x : Fin N → Bool) : hammingWeight x ≤ N := by
  calc
    hammingWeight x ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = N := Fintype.card_fin N

/-- The `N`-fold parallel phase unitary `U_φ^{⊗ N}` acting on `N` qubits (Section 2.2, eq. (5)). -/
noncomputable def parallelPhaseGate (N : ℕ) (φ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x ↦ phaseExp ((hammingWeight x : ℝ) * φ)

/-- Diagonal representation of `U_φ^{⊗ N} ⊗ I_W`. -/
theorem parallelPhaseGate_kronecker_one (N : ℕ) (φ : ℝ) (W : Type*) [DecidableEq W] :
    parallelPhaseGate N φ ⊗ₖ (1 : Matrix W W ℂ) =
      Matrix.diagonal (fun p : (Fin N → Bool) × W ↦
        phaseExp ((hammingWeight p.1 : ℝ) * φ)) := by
  ext ⟨x₁, w₁⟩ ⟨x₂, w₂⟩
  simp only [Matrix.kroneckerMap_apply, parallelPhaseGate, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : x₁ = x₂ ∧ w₁ = w₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : (x₁, w₁) ≠ (x₂, w₂) := fun heq ↦ h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    by_cases hx : x₁ = x₂
    · have hw : w₁ ≠ w₂ := fun hw ↦ h ⟨hx, hw⟩
      simp [hx, hw]
    · simp [hx, hne]

/-- Entrywise characterization confirming `parallelPhaseGate N φ` is literally the `N`-fold
tensor product `U_φ^{⊗ N}`. -/
theorem parallelPhaseGate_eq_prod_phaseGate (N : ℕ) (φ : ℝ) (x y : Fin N → Bool) :
    parallelPhaseGate N φ x y = ∏ i : Fin N, phaseGate φ (x i) (y i) := by
  unfold parallelPhaseGate phaseGate
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    have hprod : (∏ i : Fin N, if x i = true then phaseExp φ else 1) =
        phaseExp φ ^ hammingWeight x := by
      unfold hammingWeight
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simpa [phaseExp_pow] using hprod.symm
  · rw [Matrix.diagonal_apply_ne _ hxy]
    have hex : ∃ i : Fin N, x i ≠ y i := Function.ne_iff.mp hxy
    rcases hex with ⟨i, hi⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- Coordinate action of `parallelPhaseGate N φ`. -/
theorem applyMatrix_parallelPhaseGate (N : ℕ) (φ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin N → Bool)) (x : Fin N → Bool) :
    (applyMatrix (parallelPhaseGate N φ) ψ).ofLp x =
      phaseExp ((hammingWeight x : ℝ) * φ) * ψ.ofLp x := by
  unfold parallelPhaseGate
  exact applyMatrix_diagonal _ ψ x

/-- `parallelPhaseGate N φ` is unitary. -/
theorem parallelPhaseGate_mem_unitaryGroup (N : ℕ) (φ : ℝ) :
    parallelPhaseGate N φ ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  diagonal_mem_unitaryGroup fun _ ↦ norm_phaseExp _

/-- A non-adaptive quantum phase-estimation algorithm for a finite phase set `F` using `N`
parallel applications of `U_φ` (`U_φ^{⊗ N} ⊗ I_W`) on an arbitrary finite workspace `W`,
followed by a POVM with outcomes in `F` (Section 2.2, eq. (5)). -/
@[ext] structure NonAdaptiveAlgorithm (F : Finset ℝ) (N : ℕ) (W : Type u)
    [Fintype W] [DecidableEq W] where
  /-- Initial normalized state on `N` query qubits and the auxiliary register `W`. -/
  initState : EuclideanSpace ℂ ((Fin N → Bool) × W)
  /-- The initial state is normalized. -/
  norm_initState : ‖initState‖ = 1
  /-- Final POVM outputting an estimate in `F`. -/
  measurement : POVM F ((Fin N → Bool) × W)

/-- Final state `(U_φ^{⊗ N} ⊗ I_W) |ψ⟩` of a non-adaptive algorithm on phase `φ`. -/
noncomputable def NonAdaptiveAlgorithm.finalState {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : ℝ) :
    EuclideanSpace ℂ ((Fin N → Bool) × W) :=
  applyMatrix (parallelPhaseGate N φ ⊗ₖ (1 : Matrix W W ℂ)) alg.initState

/-- Coordinate evaluation of `NonAdaptiveAlgorithm.finalState`. -/
theorem NonAdaptiveAlgorithm.finalState_apply {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : ℝ)
    (p : (Fin N → Bool) × W) :
    (alg.finalState φ).ofLp p = phaseExp ((hammingWeight p.1 : ℝ) * φ) * alg.initState.ofLp p := by
  unfold NonAdaptiveAlgorithm.finalState
  rw [parallelPhaseGate_kronecker_one, applyMatrix_diagonal]

/-- The final state of a non-adaptive algorithm is normalized. -/
theorem NonAdaptiveAlgorithm.norm_finalState {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : ℝ) :
    ‖alg.finalState φ‖ = 1 := by
  unfold NonAdaptiveAlgorithm.finalState
  rw [norm_applyMatrix_of_mem_unitaryGroup
    (kronecker_mem_unitaryGroup (parallelPhaseGate_mem_unitaryGroup N φ) (one_mem _)),
    alg.norm_initState]

/-- Probability that a non-adaptive algorithm outputs `a : F` when the true phase is `φ`. -/
noncomputable def NonAdaptiveAlgorithm.outcomeProb {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : ℝ) (a : F) : ℝ :=
  alg.measurement.prob (alg.finalState φ) a

/-- Formula for `NonAdaptiveAlgorithm.outcomeProb`. -/
theorem NonAdaptiveAlgorithm.outcomeProb_eq {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : ℝ) (a : F) :
    alg.outcomeProb φ a = alg.measurement.prob (alg.finalState φ) a := by
  unfold NonAdaptiveAlgorithm.outcomeProb; rfl

/-- Error probability `1 - Pr[output = φ]` of a non-adaptive algorithm on `φ ∈ F`. -/
noncomputable def NonAdaptiveAlgorithm.errorProb {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : F) : ℝ :=
  1 - alg.outcomeProb φ.1 φ

/-- Formula for `NonAdaptiveAlgorithm.errorProb`. -/
theorem NonAdaptiveAlgorithm.errorProb_eq {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (φ : F) :
    alg.errorProb φ = 1 - alg.outcomeProb φ.1 φ := by
  unfold NonAdaptiveAlgorithm.errorProb; rfl

/-- A non-adaptive algorithm has worst-case error probability at most `κ` on `F`. -/
def NonAdaptiveAlgorithm.HasErrorAtMost {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : NonAdaptiveAlgorithm F N W) (κ : ℝ) : Prop :=
  ∀ φ : F, alg.errorProb φ ≤ κ

/-- Characterization of `NonAdaptiveAlgorithm.HasErrorAtMost`. -/
theorem NonAdaptiveAlgorithm.hasErrorAtMost_iff {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] {alg : NonAdaptiveAlgorithm F N W} {κ : ℝ} :
    alg.HasErrorAtMost κ ↔ ∀ φ : F, alg.errorProb φ ≤ κ := by
  unfold NonAdaptiveAlgorithm.HasErrorAtMost; rfl

/-- Relation between `HasErrorAtMost` and measurement success probability for non-adaptive
algorithms. -/
theorem NonAdaptiveAlgorithm.prob_ge_of_hasErrorAtMost {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] {alg : NonAdaptiveAlgorithm F N W} {κ : ℝ}
    (h : alg.HasErrorAtMost κ) (φ : F) :
    1 - κ ≤ alg.measurement.prob (alg.finalState φ.1) φ := by
  have hφ := h φ
  unfold NonAdaptiveAlgorithm.errorProb NonAdaptiveAlgorithm.outcomeProb at hφ
  linarith

/-- Reduced `(N + 1)`-dimensional non-adaptive state `|ψ_φ⟩ = ∑_{j=0}^N β_j e^{2π i j φ} |j⟩`
(Section 2.2, eq. (7)). -/
noncomputable def reducedPhaseState (N : ℕ) (β : EuclideanSpace ℂ (Fin (N + 1))) (φ : ℝ) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 fun j : Fin (N + 1) ↦ β.ofLp j * phaseExp ((j.1 : ℝ) * φ)

/-- Coordinate evaluation of `reducedPhaseState`. -/
@[simp] theorem reducedPhaseState_apply (N : ℕ) (β : EuclideanSpace ℂ (Fin (N + 1)))
    (φ : ℝ) (j : Fin (N + 1)) :
    (reducedPhaseState N β φ).ofLp j = β.ofLp j * phaseExp ((j.1 : ℝ) * φ) := by
  unfold reducedPhaseState
  rfl

/-- `reducedPhaseState` preserves the norm of `β`. -/
theorem norm_reducedPhaseState (N : ℕ) (β : EuclideanSpace ℂ (Fin (N + 1))) (φ : ℝ) :
    ‖reducedPhaseState N β φ‖ = ‖β‖ := by
  have hsq : ‖reducedPhaseState N β φ‖ ^ 2 = ‖β‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [reducedPhaseState]
  nlinarith [norm_nonneg (reducedPhaseState N β φ), norm_nonneg β]

/-- Inner product between two reduced phase states. -/
theorem inner_reducedPhaseState (N : ℕ) (β : EuclideanSpace ℂ (Fin (N + 1))) (φ₁ φ₂ : ℝ) :
    inner ℂ (reducedPhaseState N β φ₁) (reducedPhaseState N β φ₂) =
      ∑ j : Fin (N + 1), ((‖β.ofLp j‖ ^ 2 : ℝ) : ℂ) * phaseExp ((j.1 : ℝ) * (φ₂ - φ₁)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [reducedPhaseState_apply, RCLike.inner_apply]
  rw [mul_comm (β.ofLp j * phaseExp ((j.1 : ℝ) * φ₂))]
  have hconj : (starRingEnd ℂ) (β.ofLp j * phaseExp ((j.1 : ℝ) * φ₁)) =
      (starRingEnd ℂ) (β.ofLp j) * phaseExp (-((j.1 : ℝ) * φ₁)) := by
    rw [map_mul, ← Complex.star_def, star_phaseExp]
  rw [hconj]
  calc
    (starRingEnd ℂ) (β.ofLp j) * phaseExp (-((j.1 : ℝ) * φ₁)) *
        (β.ofLp j * phaseExp ((j.1 : ℝ) * φ₂))
      = ((starRingEnd ℂ) (β.ofLp j) * β.ofLp j) *
          (phaseExp (-((j.1 : ℝ) * φ₁)) * phaseExp ((j.1 : ℝ) * φ₂)) := by ring
    _ = ((‖β.ofLp j‖ ^ 2 : ℝ) : ℂ) * phaseExp ((j.1 : ℝ) * (φ₂ - φ₁)) := by
        rw [Complex.conj_mul', ← phaseExp_add]
        push_cast
        congr 2
        ring

/-- A coherent (unitary) adaptive quantum phase-estimation circuit with `N` controlled-`U_φ`
queries interleaved with arbitrary `φ`-independent unitaries on workspace `W` (Section 1.1). -/
@[ext] structure AdaptiveCircuit (F : Finset ℝ) (N : ℕ) (W : Type u)
    [Fintype W] [DecidableEq W] where
  /-- Initial normalized state on `(control, target, workspace)`. -/
  initState : EuclideanSpace ℂ ((Bool × Bool) × W)
  /-- Normalization of the initial state. -/
  norm_initState : ‖initState‖ = 1
  /-- `φ`-independent unitary applied after the `t`-th controlled-`U_φ` query. -/
  stepUnitary : Fin N → Matrix ((Bool × Bool) × W) ((Bool × Bool) × W) ℂ
  /-- Each step matrix is unitary. -/
  stepUnitary_mem : ∀ t, stepUnitary t ∈ Matrix.unitaryGroup ((Bool × Bool) × W) ℂ
  /-- Final POVM outputting an estimate in `F`. -/
  measurement : POVM F ((Bool × Bool) × W)

/-- State of an `AdaptiveCircuit` after `t ≤ N` controlled-`U_φ` queries. -/
noncomputable def AdaptiveCircuit.stateAt {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) :
    (t : ℕ) → t ≤ N → EuclideanSpace ℂ ((Bool × Bool) × W)
  | 0, _ => alg.initState
  | t + 1, ht =>
      applyMatrix (alg.stepUnitary ⟨t, ht⟩)
        (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ))
          (alg.stateAt φ t (Nat.le_of_succ_le ht)))

/-- Initial state equation `stateAt φ 0 = initState`. -/
@[simp] theorem AdaptiveCircuit.stateAt_zero {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) (h0 : 0 ≤ N) :
    alg.stateAt φ 0 h0 = alg.initState := by
  unfold AdaptiveCircuit.stateAt; rfl

/-- Recurrence equation for `AdaptiveCircuit.stateAt`. -/
theorem AdaptiveCircuit.stateAt_succ {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) (t : ℕ)
    (ht : t + 1 ≤ N) :
    alg.stateAt φ (t + 1) ht =
      applyMatrix (alg.stepUnitary ⟨t, ht⟩)
        (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ))
          (alg.stateAt φ t (Nat.le_of_succ_le ht))) := by
  conv_lhs => unfold AdaptiveCircuit.stateAt

/-- Final state of an `AdaptiveCircuit` after all `N` queries. -/
noncomputable def AdaptiveCircuit.finalState {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) :
    EuclideanSpace ℂ ((Bool × Bool) × W) :=
  alg.stateAt φ N le_rfl

/-- Characterization of `AdaptiveCircuit.finalState`. -/
theorem AdaptiveCircuit.finalState_eq_stateAt {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) :
    alg.finalState φ = alg.stateAt φ N le_rfl := by
  unfold AdaptiveCircuit.finalState; rfl

/-- Every intermediate state of an `AdaptiveCircuit` is normalized. -/
theorem AdaptiveCircuit.norm_stateAt {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) :
    ∀ (t : ℕ) (ht : t ≤ N), ‖alg.stateAt φ t ht‖ = 1
  | 0, _ => alg.norm_initState
  | t + 1, ht => by
      simp only [AdaptiveCircuit.stateAt]
      rw [norm_applyMatrix_of_mem_unitaryGroup (alg.stepUnitary_mem ⟨t, ht⟩),
        norm_applyMatrix_of_mem_unitaryGroup
          (kronecker_mem_unitaryGroup (ctrlPhaseGate_mem_unitaryGroup φ) (one_mem _))]
      exact alg.norm_stateAt φ t (Nat.le_of_succ_le ht)

/-- Final state of an `AdaptiveCircuit` is normalized. -/
theorem AdaptiveCircuit.norm_finalState {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) :
    ‖alg.finalState φ‖ = 1 :=
  alg.norm_stateAt φ N le_rfl

/-- Probability that an `AdaptiveCircuit` outputs `a : F` on phase `φ`. -/
noncomputable def AdaptiveCircuit.outcomeProb {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) (a : F) : ℝ :=
  alg.measurement.prob (alg.finalState φ) a

/-- Error probability of an `AdaptiveCircuit` on `φ ∈ F`. -/
noncomputable def AdaptiveCircuit.errorProb {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : F) : ℝ :=
  1 - alg.outcomeProb φ.1 φ

/-- An `AdaptiveCircuit` has worst-case error probability at most `κ` on `F`. -/
def AdaptiveCircuit.HasErrorAtMost {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (κ : ℝ) : Prop :=
  ∀ φ : F, alg.errorProb φ ≤ κ

/-- Characterization of `AdaptiveCircuit.HasErrorAtMost`. -/
theorem AdaptiveCircuit.hasErrorAtMost_iff {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] {alg : AdaptiveCircuit F N W} {κ : ℝ} :
    alg.HasErrorAtMost κ ↔ ∀ φ : F, alg.errorProb φ ≤ κ := by
  unfold AdaptiveCircuit.HasErrorAtMost; rfl

/-- Relation between `AdaptiveCircuit.outcomeProb` and `POVM.prob`. -/
theorem AdaptiveCircuit.outcomeProb_eq {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : ℝ) (a : F) :
    alg.outcomeProb φ a = alg.measurement.prob (alg.finalState φ) a := by
  unfold AdaptiveCircuit.outcomeProb; rfl

/-- Relation between `AdaptiveCircuit.errorProb` and `AdaptiveCircuit.outcomeProb`. -/
theorem AdaptiveCircuit.errorProb_eq {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ : F) :
    alg.errorProb φ = 1 - alg.outcomeProb φ.1 φ := by
  unfold AdaptiveCircuit.errorProb; rfl

/-- Relation between `HasErrorAtMost` and measurement success probability for adaptive circuits. -/
theorem AdaptiveCircuit.prob_ge_of_hasErrorAtMost {F : Finset ℝ} {N : ℕ} {W : Type u}
    [Fintype W] [DecidableEq W] {alg : AdaptiveCircuit F N W} {κ : ℝ}
    (h : alg.HasErrorAtMost κ) (φ : F) :
    1 - κ ≤ alg.measurement.prob (alg.finalState φ.1) φ := by
  have hφ := h φ
  unfold AdaptiveCircuit.errorProb AdaptiveCircuit.outcomeProb at hφ
  linarith

/-- General adaptive quantum phase-estimation protocol allowing arbitrary `φ`-independent
unitaries, controlled-`U_φ` queries, and intermediate Kraus measurements with classical
branching, with worst-case query budget `N` (Section 1.1). -/
inductive AdaptiveProtocol (F : Finset ℝ) (W : Type u) [Fintype W] [DecidableEq W] :
    ℕ → Type (u + 1) where
  /-- Terminate and perform a final POVM outputting an estimate in `F` (0 queries). -/
  | halt (M : POVM F ((Bool × Bool) × W)) : AdaptiveProtocol F W 0
  /-- Apply a `φ`-independent unitary `V` (0 queries) and continue. -/
  | applyUnitary {N : ℕ} (V : Matrix ((Bool × Bool) × W) ((Bool × Bool) × W) ℂ)
      (hV : V ∈ Matrix.unitaryGroup ((Bool × Bool) × W) ℂ)
      (next : AdaptiveProtocol F W N) : AdaptiveProtocol F W N
  /-- Apply one controlled-`U_φ` query (`C(U_φ) ⊗ I_W`) and continue. -/
  | query {N : ℕ} (next : AdaptiveProtocol F W N) : AdaptiveProtocol F W (N + 1)
  /-- Perform an intermediate measurement with Kraus operators `K_a` (`∑_a K_aᴴ K_a = 1`) and
  branch classically on the outcome `a : A`, using at most `N` remaining queries per branch. -/
  | measure {N : ℕ} (A : Type u) [Fintype A] [DecidableEq A]
      (K : A → Matrix ((Bool × Bool) × W) ((Bool × Bool) × W) ℂ)
      (hK : ∑ a, (K a)ᴴ * K a = 1)
      (branch : A → AdaptiveProtocol F W N) : AdaptiveProtocol F W N
  /-- Pad the query budget by one (allowing branches with fewer than `N` queries). -/
  | pad {N : ℕ} (next : AdaptiveProtocol F W N) : AdaptiveProtocol F W (N + 1)

/-- Outcome probability `Pr[output = f]` of an `AdaptiveProtocol` run on a (possibly
sub-normalized) quantum state `ψ` at phase `φ`. -/
noncomputable def AdaptiveProtocol.outcomeProb {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] :
    {N : ℕ} → AdaptiveProtocol F W N → ℝ → EuclideanSpace ℂ ((Bool × Bool) × W) → F → ℝ
  | _, .halt M, _, ψ, f => M.prob ψ f
  | _, .applyUnitary V _ next, φ, ψ, f => next.outcomeProb φ (applyMatrix V ψ) f
  | _, .query next, φ, ψ, f =>
      next.outcomeProb φ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) ψ) f
  | _, @AdaptiveProtocol.measure _ _ _ _ _ A instA _ K _ branch, φ, ψ, f =>
      @Finset.sum A ℝ _ (@Finset.univ A instA) fun a ↦
        (branch a).outcomeProb φ (applyMatrix (K a) ψ) f
  | _, .pad next, φ, ψ, f => next.outcomeProb φ ψ f

/-- Apply `m` consecutive controlled-`U_φ` queries in an `AdaptiveProtocol`. -/
def AdaptiveProtocol.queryPow {F : Finset ℝ} {W : Type u} [Fintype W] [DecidableEq W] :
    (m : ℕ) → {N : ℕ} → AdaptiveProtocol F W N → AdaptiveProtocol F W (N + m)
  | 0, _, next => next
  | m + 1, _, next => AdaptiveProtocol.query (AdaptiveProtocol.queryPow m next)

/-- Pad an `AdaptiveProtocol` by `m` unused queries. -/
def AdaptiveProtocol.padMany {F : Finset ℝ} {W : Type u} [Fintype W] [DecidableEq W] :
    (m : ℕ) → {N : ℕ} → AdaptiveProtocol F W N → AdaptiveProtocol F W (N + m)
  | 0, _, next => next
  | m + 1, _, next => AdaptiveProtocol.pad (AdaptiveProtocol.padMany m next)

/-- Error probability of an `AdaptiveProtocol` starting from normalized state `ψ₀` on `φ ∈ F`. -/
noncomputable def AdaptiveProtocol.errorProb {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (P : AdaptiveProtocol F W N)
    (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)) (φ : F) : ℝ :=
  1 - P.outcomeProb φ.1 ψ₀ φ

/-- Outcome probability equation for `halt`. -/
@[simp] theorem AdaptiveProtocol.outcomeProb_halt {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] (M : POVM F ((Bool × Bool) × W)) (φ : ℝ)
    (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.halt M).outcomeProb φ ψ f = M.prob ψ f := by
  conv_lhs => unfold AdaptiveProtocol.outcomeProb

/-- Outcome probability equation for `applyUnitary`. -/
@[simp] theorem AdaptiveProtocol.outcomeProb_applyUnitary {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (V : Matrix ((Bool × Bool) × W) ((Bool × Bool) × W) ℂ)
    (hV : V ∈ Matrix.unitaryGroup ((Bool × Bool) × W) ℂ) (next : AdaptiveProtocol F W N)
    (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.applyUnitary V hV next).outcomeProb φ ψ f =
      next.outcomeProb φ (applyMatrix V ψ) f := by
  conv_lhs => unfold AdaptiveProtocol.outcomeProb

/-- Outcome probability equation for `query`. -/
@[simp] theorem AdaptiveProtocol.outcomeProb_query {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (next : AdaptiveProtocol F W N)
    (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.query next).outcomeProb φ ψ f =
      next.outcomeProb φ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) ψ) f := by
  conv_lhs => unfold AdaptiveProtocol.outcomeProb

/-- Outcome probability equation for `measure`. -/
@[simp] theorem AdaptiveProtocol.outcomeProb_measure {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (A : Type u) [Fintype A] [DecidableEq A]
    (K : A → Matrix ((Bool × Bool) × W) ((Bool × Bool) × W) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (branch : A → AdaptiveProtocol F W N)
    (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.measure A K hK branch).outcomeProb φ ψ f =
      ∑ a : A, (branch a).outcomeProb φ (applyMatrix (K a) ψ) f := by
  conv_lhs => unfold AdaptiveProtocol.outcomeProb

/-- Outcome probability equation for `pad`. -/
@[simp] theorem AdaptiveProtocol.outcomeProb_pad {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (next : AdaptiveProtocol F W N)
    (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.pad next).outcomeProb φ ψ f = next.outcomeProb φ ψ f := by
  conv_lhs => unfold AdaptiveProtocol.outcomeProb

/-- Outcome probability equation for `queryPow`. -/
theorem AdaptiveProtocol.outcomeProb_queryPow {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] (m : ℕ) {N : ℕ} (next : AdaptiveProtocol F W N)
    (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.queryPow m next).outcomeProb φ ψ f =
      next.outcomeProb φ (applyMatrix (ctrlPhaseGate (m * φ) ⊗ₖ (1 : Matrix W W ℂ)) ψ) f := by
  induction m generalizing ψ with
  | zero =>
    have h0 : ((0 : ℕ) : ℝ) * φ = 0 := by simp
    rw [h0, ctrlPhaseGate_zero, Matrix.one_kronecker_one, applyMatrix_one]
    rfl
  | succ m ih =>
    conv_lhs => unfold AdaptiveProtocol.queryPow
    rw [outcomeProb_query, ih]
    congr 1
    rw [← applyMatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ctrlPhaseGate_mul]
    congr 3
    push_cast
    ring

/-- Outcome probability equation for `padMany`. -/
theorem AdaptiveProtocol.outcomeProb_padMany {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] (m : ℕ) {N : ℕ} (next : AdaptiveProtocol F W N)
    (φ : ℝ) (ψ : EuclideanSpace ℂ ((Bool × Bool) × W)) (f : F) :
    (AdaptiveProtocol.padMany m next).outcomeProb φ ψ f = next.outcomeProb φ ψ f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => unfold AdaptiveProtocol.padMany
    rw [outcomeProb_pad, ih]

/-- Relation between `AdaptiveProtocol.errorProb` and `AdaptiveProtocol.outcomeProb`. -/
theorem AdaptiveProtocol.errorProb_eq {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (P : AdaptiveProtocol F W N)
    (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)) (φ : F) :
    P.errorProb ψ₀ φ = 1 - P.outcomeProb φ.1 ψ₀ φ := by
  unfold AdaptiveProtocol.errorProb; rfl

/-- An `AdaptiveProtocol` started in `ψ₀` has worst-case error probability at most `κ` on `F`. -/
def AdaptiveProtocol.HasErrorAtMost {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} (P : AdaptiveProtocol F W N)
    (ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)) (κ : ℝ) : Prop :=
  ∀ φ : F, P.errorProb ψ₀ φ ≤ κ

/-- Characterization of `AdaptiveProtocol.HasErrorAtMost`. -/
theorem AdaptiveProtocol.hasErrorAtMost_iff {F : Finset ℝ} {W : Type u}
    [Fintype W] [DecidableEq W] {N : ℕ} {P : AdaptiveProtocol F W N}
    {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} {κ : ℝ} :
    P.HasErrorAtMost ψ₀ κ ↔ ∀ φ : F, P.errorProb ψ₀ φ ≤ κ := by
  unfold AdaptiveProtocol.HasErrorAtMost; rfl

end AlgorithmModels

section PhaseSets

/-- Predicate stating that `φ` is an exact `k`-bit phase in `[0, 1)`, i.e., `φ = a / 2^k` for
some `a ∈ {0, …, 2^k - 1}` (Section 1.1, Section 4). -/
def IsKBitPhase (k : ℕ) (φ : ℝ) : Prop :=
  ∃ a : Fin (2 ^ k), φ = (a.1 : ℝ) / (2 : ℝ) ^ k

/-- Characterization of `IsKBitPhase`. -/
theorem isKBitPhase_iff (k : ℕ) (φ : ℝ) :
    IsKBitPhase k φ ↔ ∃ a : Fin (2 ^ k), φ = (a.1 : ℝ) / (2 : ℝ) ^ k := by
  unfold IsKBitPhase; rfl

/-- The 4-phase set `F = {0, 2^{-k}, 1/2, 1/2 + 2^{-k+1}}` (Section 2, eq. (4)). -/
noncomputable def fourPhaseSet (k : ℕ) : Finset ℝ :=
  {0, 1 / (2 : ℝ) ^ k, 1 / 2, 1 / 2 + 2 / (2 : ℝ) ^ k}

/-- The general `2^{ℓ+1}`-phase set
`F_ℓ = {r · 2^{-ℓ}, r · 2^{-ℓ} + (r + 1) · 2^{-k} | 0 ≤ r < 2^ℓ}` (Section 3, eq. (24)). -/
noncomputable def generalPhaseSet (ℓ k : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ ℓ)).image (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ ℓ) ∪
    (Finset.range (2 ^ ℓ)).image
      (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)

/-- Characterization of membership in `fourPhaseSet k`. -/
theorem mem_fourPhaseSet_iff (k : ℕ) (φ : ℝ) :
    φ ∈ fourPhaseSet k ↔
      φ = 0 ∨ φ = 1 / (2 : ℝ) ^ k ∨ φ = 1 / 2 ∨ φ = 1 / 2 + 2 / (2 : ℝ) ^ k := by
  unfold fourPhaseSet
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Characterization of membership in `generalPhaseSet ℓ k`. -/
theorem mem_generalPhaseSet_iff (ℓ k : ℕ) (φ : ℝ) :
    φ ∈ generalPhaseSet ℓ k ↔
      (∃ r : ℕ, r < 2 ^ ℓ ∧ φ = (r : ℝ) / (2 : ℝ) ^ ℓ) ∨
        (∃ r : ℕ, r < 2 ^ ℓ ∧ φ = (r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
  unfold generalPhaseSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, eq_comm]

/-- `F₁` coincides with the 4-phase set `fourPhaseSet k` (Section 3.1). -/
theorem generalPhaseSet_one_eq_fourPhaseSet (k : ℕ) :
    generalPhaseSet 1 k = fourPhaseSet k := by
  ext x
  rw [mem_generalPhaseSet_iff, mem_fourPhaseSet_iff]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> interval_cases r
    · left; norm_num
    · right; right; left; norm_num
    · right; left; norm_num
    · right; right; right; norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · left; exact ⟨0, by norm_num, by norm_num⟩
    · right; exact ⟨0, by norm_num, by norm_num⟩
    · left; exact ⟨1, by norm_num, by norm_num⟩
    · right; exact ⟨1, by norm_num, by norm_num⟩

/-- Left element `r · 2^{-ℓ}` belongs to `generalPhaseSet ℓ k` for `r < 2^ℓ`. -/
theorem mem_generalPhaseSet_left {ℓ k r : ℕ} (hr : r < 2 ^ ℓ) :
    (r : ℝ) / (2 : ℝ) ^ ℓ ∈ generalPhaseSet ℓ k :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩)

/-- Right element `r · 2^{-ℓ} + (r + 1) · 2^{-k}` belongs to `generalPhaseSet ℓ k` for `r < 2^ℓ`. -/
theorem mem_generalPhaseSet_right {ℓ k r : ℕ} (hr : r < 2 ^ ℓ) :
    (r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k ∈ generalPhaseSet ℓ k :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩)

/-- Every phase in `generalPhaseSet ℓ k` is an exact `k`-bit phase when `2ℓ + 1 ≤ k`. -/
theorem generalPhaseSet_isKBit {ℓ k : ℕ} (hk : 2 * ℓ + 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ generalPhaseSet ℓ k) : IsKBitPhase k φ := by
  have hℓk : ℓ ≤ k := by omega
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (k - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓk]
  rcases (mem_generalPhaseSet_iff ℓ k φ).mp hφ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · have ha : r * 2 ^ (k - ℓ) < 2 ^ k := by
      calc r * 2 ^ (k - ℓ) < 2 ^ ℓ * 2 ^ (k - ℓ) := Nat.mul_lt_mul_of_pos_right hr (by positivity)
        _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hℓk]
    refine ⟨⟨r * 2 ^ (k - ℓ), ha⟩, ?_⟩
    rw [hpow]; push_cast; field_simp
  · have hstep : 2 ^ ℓ < 2 ^ (k - ℓ) := Nat.pow_lt_pow_right (by omega) (by omega)
    have ha : r * 2 ^ (k - ℓ) + (r + 1) < 2 ^ k := by
      calc r * 2 ^ (k - ℓ) + (r + 1) < (r + 1) * 2 ^ (k - ℓ) := by nlinarith
        _ ≤ 2 ^ ℓ * 2 ^ (k - ℓ) := Nat.mul_le_mul_right _ hr
        _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hℓk]
    refine ⟨⟨r * 2 ^ (k - ℓ) + (r + 1), ha⟩, ?_⟩
    rw [hpow]; push_cast; field_simp

/-- Every phase in `generalPhaseSet ℓ k` lies in `[0, 1)` when `2ℓ + 1 ≤ k`. -/
theorem generalPhaseSet_subset_Ico {ℓ k : ℕ} (hk : 2 * ℓ + 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ generalPhaseSet ℓ k) : φ ∈ Set.Ico (0 : ℝ) 1 := by
  rcases generalPhaseSet_isKBit hk hφ with ⟨a, rfl⟩
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast a.2)⟩

/-- When `2ℓ + 1 ≤ k`, `generalPhaseSet ℓ k` has exactly `2^{ℓ+1}` distinct phases. -/
theorem card_generalPhaseSet {ℓ k : ℕ} (hk : 2 * ℓ + 1 ≤ k) :
    (generalPhaseSet ℓ k).card = 2 ^ (ℓ + 1) := by
  unfold generalPhaseSet
  have hℓk : ℓ ≤ k := by omega
  have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (k - ℓ) := by
    rw [← pow_add, Nat.add_sub_of_le hℓk]
  have hdisj : Disjoint
      ((Finset.range (2 ^ ℓ)).image (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ ℓ))
      ((Finset.range (2 ^ ℓ)).image
        (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨r₂, hr₂, heq⟩
    have hr₂' : r₂ < 2 ^ ℓ := Finset.mem_range.mp hr₂
    have hpow : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ (k - ℓ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (by omega : ℓ < k - ℓ)
    have h2ℓ : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hlt : ((r₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k < 1 / (2 : ℝ) ^ ℓ := by
      rw [hsplit, div_lt_div_iff₀ (by positivity) h2ℓ]
      have hnum : ((r₂ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hr₂'
      nlinarith
    have hdiff : ((r₁ : ℝ) - (r₂ : ℝ)) / (2 : ℝ) ^ ℓ = ((r₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      rw [sub_div]; linarith
    have hpos : (0 : ℝ) < ((r₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
    have hgt0 : (0 : ℝ) < (r₁ : ℝ) - (r₂ : ℝ) :=
      (div_pos_iff_of_pos_right h2ℓ).mp (by linarith)
    have hlt1 : (r₁ : ℝ) - (r₂ : ℝ) < 1 := (div_lt_div_iff_of_pos_right h2ℓ).mp (by linarith)
    have h1 : (r₂ : ℤ) < (r₁ : ℤ) := by exact_mod_cast sub_pos.mp hgt0
    have h2 : (r₁ : ℤ) < (r₂ : ℤ) + 1 := by exact_mod_cast (by linarith : (r₁ : ℝ) < (r₂ : ℝ) + 1)
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hinjL : Set.InjOn (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ ℓ) (Finset.range (2 ^ ℓ)) :=
    fun _ _ _ _ h ↦ Nat.cast_injective ((div_left_inj₀ (by positivity)).mp h)
  have hinjR : Set.InjOn
      (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)
      (Finset.range (2 ^ ℓ)) := by
    intro r₁ _ r₂ _ h
    have h' := congr_arg (fun t ↦ t * (2 : ℝ) ^ k) h
    dsimp only at h'
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [add_mul, add_mul, div_mul_cancel₀ _ h2k, div_mul_cancel₀ _ h2k, hsplit] at h'
    have hcancel : ∀ r : ℕ, (r : ℝ) / (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (k - ℓ)) =
        (r : ℝ) * (2 : ℝ) ^ (k - ℓ) := fun r ↦ by field_simp
    simp_rw [hcancel] at h'
    have hnat : r₁ * (2 ^ (k - ℓ) + 1) + 1 = r₂ * (2 ^ (k - ℓ) + 1) + 1 :=
      Nat.cast_injective (R := ℝ) (by push_cast at h' ⊢; linarith)
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_right_cancel hnat)
  rw [Finset.card_image_of_injOn hinjL, Finset.card_image_of_injOn hinjR, Finset.card_range]
  ring

/-- The minimum circular distance of `generalPhaseSet ℓ k` is `2^{-k}` for `1 ≤ ℓ` and
`2ℓ + 1 ≤ k` (Section 4). -/
theorem minPhaseGap_generalPhaseSet {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 1 ≤ k) :
    minPhaseGap (generalPhaseSet ℓ k) = 1 / (2 : ℝ) ^ k := by
  have h0mem : (0 : ℝ) ∈ generalPhaseSet ℓ k := by
    simpa using mem_generalPhaseSet_left (ℓ := ℓ) (k := k) (r := 0) (by positivity)
  have h1mem : 1 / (2 : ℝ) ^ k ∈ generalPhaseSet ℓ k := by
    simpa using mem_generalPhaseSet_right (ℓ := ℓ) (k := k) (r := 0) (by positivity)
  have hne01 : (0 : ℝ) ≠ 1 / (2 : ℝ) ^ k := by positivity
  have hk3 : 3 ≤ k := by omega
  have hle_half : |(0 : ℝ) - 1 / (2 : ℝ) ^ k| ≤ 1 / 2 := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ≤ 2 ^ k := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h2
  apply le_antisymm
  · calc
      minPhaseGap (generalPhaseSet ℓ k) ≤ circDist 0 (1 / (2 : ℝ) ^ k) :=
        minPhaseGap_le h0mem h1mem hne01
      _ = |(0 : ℝ) - 1 / (2 : ℝ) ^ k| := circDist_eq_of_abs_le_half hle_half
      _ = 1 / (2 : ℝ) ^ k := by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  · have hcard : 2 ≤ (generalPhaseSet ℓ k).card := by
      rw [card_generalPhaseSet hk]
      have : 4 ≤ 2 ^ (ℓ + 1) := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases exists_circDist_eq_minPhaseGap hcard with ⟨φ, hφ, ψ, hψ, hne, heq⟩
    rw [← heq]
    rcases generalPhaseSet_isKBit hk hφ with ⟨a, rfl⟩
    rcases generalPhaseSet_isKBit hk hψ with ⟨b, rfl⟩
    unfold circDist
    let m : ℤ := round ((a.1 : ℝ) / (2 : ℝ) ^ k - (b.1 : ℝ) / (2 : ℝ) ^ k)
    have hnum_ne : (a.1 : ℤ) - (b.1 : ℤ) - m * (2 ^ k : ℕ) ≠ 0 := by
      intro h0
      have heq' : (a.1 : ℝ) / (2 : ℝ) ^ k - (b.1 : ℝ) / (2 : ℝ) ^ k = (m : ℝ) := by
        have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [← sub_div, div_eq_iff h2]
        have h0' : ((a.1 : ℤ) - (b.1 : ℤ) : ℝ) = (m : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
          exact_mod_cast sub_eq_zero.mp h0
        simpa [Nat.cast_pow] using h0'
      have ha_lt : (a.1 : ℝ) / (2 : ℝ) ^ k < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast a.2
      have hb_lt : (b.1 : ℝ) / (2 : ℝ) ^ k < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast b.2
      have hm0 : m = 0 := by
        have h1 : (-1 : ℤ) < m := by
          have : (-1 : ℝ) < (m : ℝ) := by
            linarith [show (0 : ℝ) ≤ (a.1 : ℝ) / (2 : ℝ) ^ k by positivity]
          exact_mod_cast this
        have h2 : m < (1 : ℤ) := by
          have : (m : ℝ) < 1 := by
            linarith [show (0 : ℝ) ≤ (b.1 : ℝ) / (2 : ℝ) ^ k by positivity]
          exact_mod_cast this
        omega
      rw [hm0] at heq'
      exact hne (sub_eq_zero.mp (by simpa using heq'))
    have hge1 : (1 : ℝ) ≤ |((a.1 : ℤ) - (b.1 : ℤ) - m * (2 ^ k : ℕ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(a.1 : ℤ) - (b.1 : ℤ) - m * (2 ^ k : ℕ)| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have heq2 : (a.1 : ℝ) / (2 : ℝ) ^ k - (b.1 : ℝ) / (2 : ℝ) ^ k - (m : ℝ) =
        ((a.1 : ℤ) - (b.1 : ℤ) - m * (2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      have h2 : (2 : ℝ) ^ k ≠ 0 := h2pos.ne'
      field_simp
      push_cast
      ring
    change 1 / (2 : ℝ) ^ k ≤ |(a.1 : ℝ) / (2 : ℝ) ^ k - (b.1 : ℝ) / (2 : ℝ) ^ k - (m : ℝ)|
    rw [heq2, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right hge1 h2pos.le

end PhaseSets

end Papers.arxiv_2511_05372
