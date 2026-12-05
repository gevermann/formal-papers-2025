module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barizien, Hugo Jacinto, Nicolas
   Sangouard, "Accessible Quantum Gates on Classical Stabilizer Codes", arXiv:2507.05408,
   https://arxiv.org/abs/2507.05408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05408.NonUniversality
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Concrete Gate Examples, Counterexamples, and Non-Vacuity Witnesses

This module formalizes the concrete logical gate examples from `main.tex` line 223 of Barizien,
Jacinto, and Sangouard (*Accessible Quantum Gates on Classical Stabilizer Codes*,
`arXiv:2507.05408`), together with compiling witnesses for two subtle discrepancies in `main.tex`
line 223 and joint non-vacuity witnesses for both **Theorem 1** (`noGo_classicalStabilizerCode` /
`noGo_classicalStabilizerCode_canonical`) and its biased-noise CSS extension (`noGo_biasedCSSCode`).

## Main definitions

* `Papers.arxiv_2507_05408.singlePauliY`: single-qubit Hermitian Pauli `Y^(j) = i X^(j) Z^(j)`.
* `Papers.arxiv_2507_05408.logicalRootX`, `logicalSqrtX`, `logicalFourthRootX`: principal
  `q`-th root of `X^(j)`, `√X^(j)`, and `√√X^(j)` acting on logical qubit `j`.
* `Papers.arxiv_2507_05408.physicalLift`: canonical codespace-preserving physical unitary
  `S U_L Sᴴ + (1 - Π_C)` implementing any logical unitary `U_L`.
* `Papers.arxiv_2507_05408.shor61CSS`: asymmetric `[[6, 1]]` Shor-type CSS code on
  `Fin 2 × Fin 3` with `Z`-error distance `d_Z = C₀.distX = 2` and `X`-error distance
  `d_X = C₀.distZ = 3`.

## Main results

* `logicalRootX_pow_eq_singlePauliX`: `(logicalRootX q j) ^ q = (singlePauliX j).toMatrix` for
  all `q : ℕ` with `1 ≤ q`.
* `logicalRootX_conj_singlePauliZ`:
  `√[q]{X} Z (√[q]{X})ᴴ = cos(π / q) Z - sin(π / q) Y`, with specializations
  `logicalSqrtX_conj_singlePauliZ` (`-Y`) and `logicalFourthRootX_conj_singlePauliZ`
  (`cos(π / 4) Z - sin(π / 4) Y`).
* `noGo_logicalHadamard`, `noGo_logicalRootX`, `noGo_logicalSqrtX`, `noGo_logicalFourthRootX`:
  **Theorem 1** applies to `H`, `√X`, `√√X`, and `√[q]{X}` for all real `q > 1` (hence all
  integers `q ≥ 2`).
* Counterexamples to two imprecise statements in `main.tex` line 223:
  - `logicalRootX_one_mem_vzPreservingSubgroup` and `repetitionCode_three_logicalX_oneTransversal`:
    at `q = 1`, `√[1]{X} = X` maps `Z ↦ -Z ∈ V_Z` and is 1-transversally implementable on the
    `[3, 1, 3]` repetition code with `c^(h-1) r^h = 1 < 3 = d`.
  - `fourthRootX_paper_formula_impossible`: no unitary `U` can satisfy
    `U Z Uᴴ = cos(π / 4) I + i sin(π / 4) Y` (the RHS has nonzero trace `2^k cos(π / 4)`).
* Joint non-vacuity witnesses:
  - `witness_classical_noGo_twoBlocks_rep3`: 2-block `[3, 1, 3]` repetition code (`c = 2, d = 3,
    k = 2`) with explicit physical unitary implementing `H^(0,0)`, satisfying all hypotheses of
    `noGo_classicalStabilizerCode_canonical`.
  - `witness_biasedCSS_shor61`: `[[6, 1]]` asymmetric CSS code (`d_Z = 2, d_X = 3, c = 1`) with
    explicit encoding isometry and physical unitary implementing `H`, satisfying all hypotheses
    of `noGo_biasedCSSCode` at `d_Z * c^(1-1) * 1^1 = 2 < 3 = d_X`.
-/

public section

noncomputable section

open Complex Finset Matrix InformationTheory.Coding TauCeti
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2507_05408

/-! ### 1. Single-qubit Pauli `Y` and `q`-th roots of `X` (`main.tex` line 223) -/

section RootXGates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Single-qubit Hermitian Pauli `Y` operator `Y^(j) = i X^(j) Z^(j)` on qubit `j`. -/
def singlePauliY (j : κ) : PauliOp κ :=
  hermPauli (Pi.single j (1, 1))

theorem singlePauliY_toMatrix_eq (j : κ) :
    (singlePauliY j).toMatrix =
      Complex.I • ((singlePauliX j).toMatrix * (singlePauliZ j).toMatrix) := by
  rw [← PauliOp.toMatrix_mul]
  ext u v
  have hxY : (singlePauliY j).xVec = (singlePauliX j * singlePauliZ j).xVec := by
    ext q
    rw [singlePauliY, xVec_hermPauli, PauliOp.xVec_mul, singlePauliX_xVec, singlePauliZ_xVec,
      Pi.add_apply, Pi.zero_apply, add_zero]
    by_cases hqj : q = j
    · subst hqj; simp
    · simp [Pi.single_eq_of_ne hqj]
  have hzY : (singlePauliY j).zVec = (singlePauliX j * singlePauliZ j).zVec := by
    ext q
    rw [singlePauliY, zVec_hermPauli, PauliOp.zVec_mul, singlePauliX_zVec, singlePauliZ_zVec,
      Pi.add_apply, Pi.zero_apply, zero_add]
    by_cases hqj : q = j
    · subst hqj; simp
    · simp [Pi.single_eq_of_ne hqj]
  have hphY : (singlePauliY j).phase = 1 := by
    rw [singlePauliY, phase_hermPauli]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one, ZMod.natCast_val]; decide
    · intro q _ hqj; simp [Pi.single_eq_of_ne hqj]
    · intro hmem; exact (hmem (mem_univ j)).elim
  have hphXZ : (singlePauliX j * singlePauliZ j).phase = 0 := by
    simp [PauliOp.phase_mul]
  have hval1 : (1 : ZMod 4).val = 1 := rfl
  simp only [Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply, hxY, hzY, hphY, hphXZ,
    hval1, pow_one, ZMod.val_zero, pow_zero, one_mul, mul_ite, mul_zero]

theorem singlePauliY_toMatrix_isHermitian (j : κ) : (singlePauliY j).toMatrix.IsHermitian := by
  rw [singlePauliY, ← hermPauliMat_eq]
  exact hermPauliMat_isHermitian _

theorem trace_singlePauliZ (j : κ) : (singlePauliZ j).toMatrix.trace = 0 := by
  rw [PauliOp.trace_toMatrix]
  simp

theorem trace_singlePauliY (j : κ) : (singlePauliY j).toMatrix.trace = 0 := by
  rw [PauliOp.trace_toMatrix]
  have hne : (singlePauliY j).xVec ≠ 0 := by
    intro h0
    have := congrFun h0 j
    simp [singlePauliY] at this
  simp [hne]

private def rxMat (θ : ℝ) (j : κ) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) -
    (Complex.I * Real.sin θ) • (singlePauliX j).toMatrix

private lemma rxMat_mul (θ₁ θ₂ : ℝ) (j : κ) :
    rxMat θ₁ j * rxMat θ₂ j = rxMat (θ₁ + θ₂) j := by
  have hX2 : (singlePauliX j).toMatrix * (singlePauliX j).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, singlePauliX_mul_self, PauliOp.toMatrix_one]
  have hmul : ∀ a b c d : ℂ,
      (a • (1 : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) - b • (singlePauliX j).toMatrix) *
          (c • 1 - d • (singlePauliX j).toMatrix) =
        (a * c + b * d) • 1 - (b * c + a * d) • (singlePauliX j).toMatrix := by
    intro a b c d
    rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hX2, smul_smul, smul_smul, smul_smul,
      smul_smul]
    rw [add_smul, add_smul]
    abel
  rw [rxMat, rxMat, rxMat, hmul, Real.cos_add, Real.sin_add,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  have hc : (Real.cos θ₁ : ℂ) * Real.cos θ₂ +
      Complex.I * Real.sin θ₁ * (Complex.I * Real.sin θ₂) =
      (Real.cos θ₁ : ℂ) * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ := by
    calc (Real.cos θ₁ : ℂ) * Real.cos θ₂ +
          Complex.I * Real.sin θ₁ * (Complex.I * Real.sin θ₂)
        = (Real.cos θ₁ : ℂ) * Real.cos θ₂ +
            (Complex.I * Complex.I) * (Real.sin θ₁ * Real.sin θ₂) := by ring
      _ = (Real.cos θ₁ : ℂ) * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ := by
            rw [Complex.I_mul_I]; ring
  have hs : Complex.I * Real.sin θ₁ * Real.cos θ₂ +
      (Real.cos θ₁ : ℂ) * (Complex.I * Real.sin θ₂) =
      Complex.I * (Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂) := by ring
  rw [hc, hs]

private lemma rxMat_conjTranspose (θ : ℝ) (j : κ) : (rxMat θ j)ᴴ = rxMat (-θ) j := by
  simp only [rxMat, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (singlePauliX_toMatrix_isHermitian j).eq, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have h1 : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h2 : star (Complex.I * (Real.sin θ : ℂ)) = -(Complex.I * (Real.sin θ : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [h1, h2]
  simp only [mul_neg, neg_smul, sub_neg_eq_add]

private lemma rxMat_zero (j : κ) : rxMat 0 j = 1 := by
  simp [rxMat]

private lemma rxMat_pow (θ : ℝ) (j : κ) (n : ℕ) : (rxMat θ j) ^ n = rxMat (n * θ) j := by
  induction n with
  | zero => simp [rxMat_zero]
  | succ m ih =>
    rw [pow_succ, ih, rxMat_mul, Nat.cast_succ]
    congr 1; ring

private lemma rxMat_conj_singlePauliZ (θ : ℝ) (j : κ) :
    rxMat θ j * (singlePauliZ j).toMatrix * (rxMat θ j)ᴴ =
      (Real.cos (2 * θ) : ℂ) • (singlePauliZ j).toMatrix -
        (Real.sin (2 * θ) : ℂ) • (singlePauliY j).toMatrix := by
  rw [rxMat_conjTranspose]
  have hX2 : (singlePauliX j).toMatrix * (singlePauliX j).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, singlePauliX_mul_self, PauliOp.toMatrix_one]
  have hanti := singlePauliX_mul_singlePauliZ_anticomm j
  have hZX : (singlePauliZ j).toMatrix * (singlePauliX j).toMatrix =
      Complex.I • (singlePauliY j).toMatrix := by
    rw [singlePauliY_toMatrix_eq, smul_smul, Complex.I_mul_I, hanti]
    simp
  have hXZ : (singlePauliX j).toMatrix * (singlePauliZ j).toMatrix =
      (-Complex.I) • (singlePauliY j).toMatrix := by
    rw [hanti, hZX, neg_smul]
  have hXZX : (singlePauliX j).toMatrix * (singlePauliZ j).toMatrix * (singlePauliX j).toMatrix =
      -(singlePauliZ j).toMatrix := by
    rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, hX2, Matrix.mul_one]
  have hconj : ∀ a b : ℂ,
      (a • (1 : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) - b • (singlePauliX j).toMatrix) *
          (singlePauliZ j).toMatrix * (a • 1 + b • (singlePauliX j).toMatrix) =
        (a * a + b * b) • (singlePauliZ j).toMatrix +
          (2 * a * b * Complex.I) • (singlePauliY j).toMatrix := by
    intro a b
    rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, mul_add, sub_mul, sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hXZX, hZX, hXZ, smul_neg, smul_neg]
    simp only [smul_smul]
    have h1 : a * b * Complex.I + a * b * Complex.I = 2 * a * b * Complex.I := by ring
    have h2 : b * (a * -Complex.I) = -(a * b * Complex.I) := by ring
    have h3 : a * (b * Complex.I) = a * b * Complex.I := by ring
    rw [h2, h3, ← h1, add_smul, add_smul, neg_smul]
    abel
  simp only [rxMat, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add]
  rw [hconj (Real.cos θ : ℂ) (Complex.I * Real.sin θ)]
  have hcos : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
    rw [two_mul, Real.cos_add]
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
    rw [two_mul, Real.sin_add]; ring
  rw [hcos, hsin, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hc : (Real.cos θ : ℂ) * Real.cos θ +
      Complex.I * Real.sin θ * (Complex.I * Real.sin θ) =
      (Real.cos θ : ℂ) * Real.cos θ - Real.sin θ * Real.sin θ := by
    calc (Real.cos θ : ℂ) * Real.cos θ +
          Complex.I * Real.sin θ * (Complex.I * Real.sin θ)
        = (Real.cos θ : ℂ) * Real.cos θ +
            (Complex.I * Complex.I) * (Real.sin θ * Real.sin θ) := by ring
      _ = (Real.cos θ : ℂ) * Real.cos θ - Real.sin θ * Real.sin θ := by
            rw [Complex.I_mul_I]; ring
  have hs : 2 * (Real.cos θ : ℂ) * (Complex.I * Real.sin θ) * Complex.I =
      -(2 * (Real.sin θ : ℂ) * Real.cos θ) := by
    calc 2 * (Real.cos θ : ℂ) * (Complex.I * Real.sin θ) * Complex.I
        = (Complex.I * Complex.I) * (2 * Real.sin θ * Real.cos θ) := by ring
      _ = -(2 * (Real.sin θ : ℂ) * Real.cos θ) := by rw [Complex.I_mul_I]; ring
  rw [hc, hs, neg_smul, ← sub_eq_add_neg]

/-- Principal `q`-th root of logical Pauli `X^(j)`:
`√[q]{X}^(j) = exp(i π / (2 q)) (cos(π / (2 q)) I - i sin(π / (2 q)) X^(j))`
(`main.tex` line 223). -/
def logicalRootX (q : ℝ) (j : κ) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  Complex.exp (Complex.I * (Real.pi / (2 * q) : ℝ)) • rxMat (Real.pi / (2 * q)) j

/-- Logical `√X^(j)` gate (`q = 2`, `main.tex` line 223). -/
def logicalSqrtX (j : κ) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  logicalRootX 2 j

/-- Logical `√√X^(j)` gate (`q = 4`, `main.tex` line 223). -/
def logicalFourthRootX (j : κ) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  logicalRootX 4 j

theorem logicalRootX_mem_unitaryGroup (q : ℝ) (j : κ) :
    logicalRootX q j ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, logicalRootX,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    rxMat_conjTranspose, rxMat_mul, add_neg_cancel, rxMat_zero]
  have hphase : Complex.exp (Complex.I * (Real.pi / (2 * q) : ℝ)) *
      star (Complex.exp (Complex.I * (Real.pi / (2 * q) : ℝ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have h0 : Complex.I * (Real.pi / (2 * q) : ℝ) +
        -Complex.I * (Real.pi / (2 * q) : ℝ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [hphase, one_smul]

/-- For every integer `q ≥ 1`, `(logicalRootX q j) ^ q = X^(j)`. -/
theorem logicalRootX_pow_eq_singlePauliX {q : ℕ} (hq : 1 ≤ q) (j : κ) :
    (logicalRootX (q : ℝ) j) ^ q = (singlePauliX j).toMatrix := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [logicalRootX, smul_pow, ← Complex.exp_nat_mul, rxMat_pow]
  have hang : (q : ℝ) * (Real.pi / (2 * (q : ℝ))) = Real.pi / 2 := by field_simp [hq0]
  have hangC : (q : ℂ) * (Complex.I * (Real.pi / (2 * (q : ℝ)) : ℝ)) =
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
    calc (q : ℂ) * (Complex.I * (Real.pi / (2 * (q : ℝ)) : ℝ))
        = Complex.I * (((q : ℝ) * (Real.pi / (2 * (q : ℝ))) : ℝ) : ℂ) := by
            push_cast; ring
      _ = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by rw [hang]
  rw [hang, hangC]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  rw [hexp, rxMat, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_one, mul_one, zero_sub, smul_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- At `q = 1`, `logicalRootX 1 j = (singlePauliX j).toMatrix`. -/
theorem logicalRootX_one_eq (j : κ) : logicalRootX 1 j = (singlePauliX j).toMatrix := by
  simpa using logicalRootX_pow_eq_singlePauliX (q := 1) le_rfl j

/-- Exact conjugation identity:
`√[q]{X}^(j) Z^(j) (√[q]{X}^(j))ᴴ = cos(π / q) Z^(j) - sin(π / q) Y^(j)`. -/
theorem logicalRootX_conj_singlePauliZ {q : ℝ} (hq : q ≠ 0) (j : κ) :
    logicalRootX q j * (singlePauliZ j).toMatrix * (logicalRootX q j)ᴴ =
      (Real.cos (Real.pi / q) : ℂ) • (singlePauliZ j).toMatrix -
        (Real.sin (Real.pi / q) : ℂ) • (singlePauliY j).toMatrix := by
  rw [logicalRootX, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hphase : Complex.exp (Complex.I * (Real.pi / (2 * q) : ℝ)) *
      star (Complex.exp (Complex.I * (Real.pi / (2 * q) : ℝ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    have h0 : Complex.I * (Real.pi / (2 * q) : ℝ) +
        -Complex.I * (Real.pi / (2 * q) : ℝ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [hphase, one_smul, rxMat_conj_singlePauliZ]
  have hang : 2 * (Real.pi / (2 * q)) = Real.pi / q := by field_simp [hq]
  rw [hang]

/-- `√X^(j) Z^(j) (√X^(j))ᴴ = -Y^(j)` (`main.tex` line 223). -/
theorem logicalSqrtX_conj_singlePauliZ (j : κ) :
    logicalSqrtX j * (singlePauliZ j).toMatrix * (logicalSqrtX j)ᴴ =
      -(singlePauliY j).toMatrix := by
  rw [logicalSqrtX, logicalRootX_conj_singlePauliZ (by norm_num : (2 : ℝ) ≠ 0),
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Corrected identity for `√√X` (`main.tex` line 223):
`√√X^(j) Z^(j) (√√X^(j))ᴴ = cos(π / 4) Z^(j) - sin(π / 4) Y^(j)`. -/
theorem logicalFourthRootX_conj_singlePauliZ (j : κ) :
    logicalFourthRootX j * (singlePauliZ j).toMatrix * (logicalFourthRootX j)ᴴ =
      (Real.cos (Real.pi / 4) : ℂ) • (singlePauliZ j).toMatrix -
        (Real.sin (Real.pi / 4) : ℂ) • (singlePauliY j).toMatrix :=
  logicalRootX_conj_singlePauliZ (by norm_num : (4 : ℝ) ≠ 0) j

/-- Counterexample to the typo in `main.tex` line 223 (`√√X Z √√X† = cos(π/4) I + i sin(π/4) Y`):
no unitary operator `U` can conjugate `Z^(j)` to `cos(π/4) I + i sin(π/4) Y^(j)`, because
`Tr(U Z^(j) Uᴴ) = Tr(Z^(j)) = 0` whereas `Tr(cos(π/4) I + i sin(π/4) Y^(j)) = 2^k cos(π/4) ≠ 0`. -/
theorem fourthRootX_paper_formula_impossible
    {U : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ) (j : κ) :
    U * (singlePauliZ j).toMatrix * Uᴴ ≠
      (Real.cos (Real.pi / 4) : ℂ) • (1 : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) +
        (Complex.I * Real.sin (Real.pi / 4)) • (singlePauliY j).toMatrix := by
  intro heq
  have htr := congrArg Matrix.trace heq
  have hlhs : (U * (singlePauliZ j).toMatrix * Uᴴ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, trace_singlePauliZ]
  have hrhs : ((Real.cos (Real.pi / 4) : ℂ) • (1 : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) +
      (Complex.I * Real.sin (Real.pi / 4)) • (singlePauliY j).toMatrix).trace =
      (Real.cos (Real.pi / 4) : ℂ) * (2 ^ Fintype.card κ : ℂ) := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_singlePauliY,
      smul_zero, add_zero, smul_eq_mul]
    simp [Matrix.trace]
  rw [hlhs, hrhs] at htr
  have hcos_ne : (Real.cos (Real.pi / 4) : ℂ) ≠ 0 := by
    rw [Real.cos_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow_ne : (2 ^ Fintype.card κ : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hcos_ne hpow_ne htr.symm

/-- For every real `q > 1`, `√[q]{X}^(j) Z^(j) (√[q]{X}^(j))ᴴ ∉ vzSubalgebra κ`. -/
theorem logicalRootX_conj_singlePauliZ_notMem_vzSubalgebra {q : ℝ} (hq : 1 < q) (j : κ) :
    logicalRootX q j * (singlePauliZ j).toMatrix * (logicalRootX q j)ᴴ ∉ vzSubalgebra κ := by
  have hq0 : q ≠ 0 := by linarith
  rw [logicalRootX_conj_singlePauliZ hq0, mem_vzSubalgebra_iff_isDiag]
  intro hdiag
  have hne : (Pi.single j (1 : ZMod 2) : κ → ZMod 2) ≠ 0 := by
    intro h0; have := congrFun h0 j; simp at this
  have h0 := hdiag (Pi.single j 1) 0 hne
  have hZ0 : (singlePauliZ j).toMatrix (Pi.single j 1) 0 = 0 := by
    simp [PauliOp.toMatrix_apply, hne]
  have hY0 : (singlePauliY j).toMatrix (Pi.single j 1) 0 = Complex.I := by
    rw [singlePauliY_toMatrix_eq, Matrix.smul_apply, smul_eq_mul, ← PauliOp.toMatrix_mul,
      PauliOp.toMatrix_apply]
    have hx : (singlePauliX j * singlePauliZ j).xVec = Pi.single j 1 := by
      ext i; simp
    have hph : (singlePauliX j * singlePauliZ j).phase = 0 := by
      simp [PauliOp.phase_mul]
    simp [hx, hph]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hZ0, hY0, mul_zero, zero_sub,
    neg_eq_zero] at h0
  have hsin_pos : 0 < Real.sin (Real.pi / q) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
      (div_lt_self Real.pi_pos hq)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin_pos.ne') Complex.I_ne_zero h0

theorem logicalRootX_conj_not_realSpan_pauliZ {q : ℝ} (hq : 1 < q) (j : κ) :
    ¬ ∃ b : (κ → ZMod 2) → ℝ,
      logicalRootX q j * (singlePauliZ j).toMatrix * (logicalRootX q j)ᴴ =
        ∑ α : κ → ZMod 2, (b α : ℂ) • (PauliOp.pauliZ α).toMatrix := by
  rintro ⟨b, hb⟩
  exact logicalRootX_conj_singlePauliZ_notMem_vzSubalgebra hq j
    (mem_vzSubalgebra_iff_exists_sum.mpr ⟨fun α ↦ (b α : ℂ), hb⟩)

theorem logicalHadamard_conj_not_realSpan_pauliZ (j : κ) :
    ¬ ∃ b : (κ → ZMod 2) → ℝ,
      logicalHadamard j * (singlePauliZ j).toMatrix * (logicalHadamard j)ᴴ =
        ∑ α : κ → ZMod 2, (b α : ℂ) • (PauliOp.pauliZ α).toMatrix := by
  rintro ⟨b, hb⟩
  rw [logicalHadamard_conj_singlePauliZ] at hb
  exact singlePauliX_notMem_vzSubalgebra j
    (mem_vzSubalgebra_iff_exists_sum.mpr ⟨fun α ↦ (b α : ℂ), hb⟩)

/-- **Theorem 1** applied to the logical Hadamard gate `H^(j)` (`main.tex` line 223). -/
theorem noGo_logicalHadamard {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {L : LinearCode (ZMod 2) ι} {s : Finset (β × ι)}
    (h : IsInformationSet (blockClassicalCode β L) (s : Set (β × ι)))
    (j : s) {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp (canonicalIsometry h) U = logicalHadamard j) :
    (∀ hL r : ℕ, (Fintype.card β) ^ (hL - 1) * r ^ hL <
        Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst hL r U) ∧
    (∀ hL r : ℕ, hL * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst hL r U) :=
  noGo_classicalStabilizerCode_canonical h ⟨j, logicalHadamard_conj_not_realSpan_pauliZ j⟩
    hpres himpl

/-- **Theorem 1** applied to `√[q]{X}^(j)` for every real `q > 1` (`main.tex` line 223,
sharpened from the paper's imprecise `q ≥ 1` — see `repetitionCode_three_logicalX_oneTransversal`
for the `q = 1` counterexample). -/
theorem noGo_logicalRootX {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {L : LinearCode (ZMod 2) ι} {s : Finset (β × ι)}
    (h : IsInformationSet (blockClassicalCode β L) (s : Set (β × ι)))
    {q : ℝ} (hq : 1 < q) (j : s) {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp (canonicalIsometry h) U = logicalRootX q j) :
    (∀ hL r : ℕ, (Fintype.card β) ^ (hL - 1) * r ^ hL <
        Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst hL r U) ∧
    (∀ hL r : ℕ, hL * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst hL r U) :=
  noGo_classicalStabilizerCode_canonical h ⟨j, logicalRootX_conj_not_realSpan_pauliZ hq j⟩
    hpres himpl

/-- **Theorem 1** applied to `√X^(j)` (`main.tex` line 223). -/
theorem noGo_logicalSqrtX {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {L : LinearCode (ZMod 2) ι} {s : Finset (β × ι)}
    (h : IsInformationSet (blockClassicalCode β L) (s : Set (β × ι)))
    (j : s) {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp (canonicalIsometry h) U = logicalSqrtX j) :
    (∀ hL r : ℕ, (Fintype.card β) ^ (hL - 1) * r ^ hL <
        Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst hL r U) ∧
    (∀ hL r : ℕ, hL * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst hL r U) :=
  noGo_logicalRootX h (by norm_num : (1 : ℝ) < 2) j hpres himpl

/-- **Theorem 1** applied to `√√X^(j)` (`main.tex` line 223). -/
theorem noGo_logicalFourthRootX {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {L : LinearCode (ZMod 2) ι} {s : Finset (β × ι)}
    (h : IsInformationSet (blockClassicalCode β L) (s : Set (β × ι)))
    (j : s) {U : Matrix (β × ι → ZMod 2) (β × ι → ZMod 2) ℂ}
    (hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode β L)) U)
    (himpl : logicalOp (canonicalIsometry h) U = logicalFourthRootX j) :
    (∀ hL r : ℕ, (Fintype.card β) ^ (hL - 1) * r ^ hL <
        Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsTransversalCircuit Prod.fst hL r U) ∧
    (∀ hL r : ℕ, hL * r < Set.hammingMinDist (L : Set (ι → ZMod 2)) →
      ¬ IsConsecutiveCircuit Prod.fst hL r U) :=
  noGo_logicalRootX h (by norm_num : (1 : ℝ) < 4) j hpres himpl

/-- Counterexample to `q = 1` in `main.tex` line 223 ("`√[q]{X}` for `q ≥ 1`"): at `q = 1`,
`√[1]{X}^(j) = X^(j)` satisfies `X^(j) Z^(k) X^(j)ᴴ = ±Z^(k) ∈ V_Z`, so it belongs to
`vzPreservingSubgroup κ` and does NOT satisfy the hypothesis of **Theorem 1**. -/
theorem logicalRootX_one_mem_vzPreservingSubgroup (j : κ) :
    (⟨logicalRootX 1 j, logicalRootX_mem_unitaryGroup 1 j⟩ :
      Matrix.unitaryGroup (κ → ZMod 2) ℂ) ∈ vzPreservingSubgroup κ := by
  rw [mem_vzPreservingSubgroup_iff, ← conj_singlePauliZ_mem_iff_conj_vzSubalgebra
    (logicalRootX_mem_unitaryGroup 1 j)]
  intro k
  rw [logicalRootX_one_eq, (singlePauliX_toMatrix_isHermitian j).eq]
  by_cases hkj : k = j
  · subst hkj
    refine ⟨fun α ↦ if α = Pi.single k 1 then -1 else 0, ?_⟩
    have hX2 : (singlePauliX k).toMatrix * (singlePauliX k).toMatrix = 1 := by
      rw [← PauliOp.toMatrix_mul, singlePauliX_mul_self, PauliOp.toMatrix_one]
    have hconj : (singlePauliX k).toMatrix * (singlePauliZ k).toMatrix *
        (singlePauliX k).toMatrix = -(singlePauliZ k).toMatrix := by
      rw [singlePauliX_mul_singlePauliZ_anticomm, Matrix.neg_mul, Matrix.mul_assoc, hX2,
        Matrix.mul_one]
    rw [hconj, Finset.sum_eq_single (Pi.single k 1)]
    · have hs : singlePauliZ k = PauliOp.pauliZ (Pi.single k 1) := by ext <;> simp
      simp [hs]
    · intro α _ hne; simp [hne]
    · intro hmem; exact (hmem (mem_univ _)).elim
  · refine ⟨fun α ↦ if α = Pi.single k 1 then 1 else 0, ?_⟩
    have hcomm : Commute (singlePauliX j).toMatrix (singlePauliZ k).toMatrix := by
      apply commute_of_disjoint_opSupport
      rw [opSupport_pauliOp, opSupport_pauliOp, singlePauliX_support, singlePauliZ_support]
      exact Finset.disjoint_singleton.mpr (Ne.symm hkj)
    have hX2 : (singlePauliX j).toMatrix * (singlePauliX j).toMatrix = 1 := by
      rw [← PauliOp.toMatrix_mul, singlePauliX_mul_self, PauliOp.toMatrix_one]
    have hconj : (singlePauliX j).toMatrix * (singlePauliZ k).toMatrix *
        (singlePauliX j).toMatrix = (singlePauliZ k).toMatrix := by
      rw [hcomm.eq, Matrix.mul_assoc, hX2, Matrix.mul_one]
    rw [hconj, Finset.sum_eq_single (Pi.single k 1)]
    · have hs : singlePauliZ k = PauliOp.pauliZ (Pi.single k 1) := by ext <;> simp
      simp [hs]
    · intro α _ hne; simp [hne]
    · intro hmem; exact (hmem (mem_univ _)).elim

end RootXGates

/-! ### 2. Physical lift and repetition-code witnesses -/

section PhysicalLift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lift any logical unitary `U_L` to a codespace-preserving physical unitary
`S U_L Sᴴ + (1 - Π_C)` acting as `U_L` on the codespace and as `I` on its orthogonal complement. -/
def physicalLift {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  S.mat * U_L * S.matᴴ + (1 - codeProj C)

theorem physicalLift_mem_unitaryGroup {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    {U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ}
    (hUL : U_L ∈ Matrix.unitaryGroup (κ → ZMod 2) ℂ) :
    physicalLift S U_L ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, physicalLift]
  have hPS : codeProj C * S.mat = S.mat := by
    rw [← S.proj, Matrix.mul_assoc, S.isometry, Matrix.mul_one]
  have hSHP : S.matᴴ * codeProj C = S.matᴴ := by
    rw [← S.proj, ← Matrix.mul_assoc, S.isometry, Matrix.one_mul]
  have h1PS : (1 - codeProj C) * S.mat = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPS, sub_self]
  have hSH1P : S.matᴴ * (1 - codeProj C) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hSHP, sub_self]
  have h1P_herm : (1 - codeProj C)ᴴ = 1 - codeProj C := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, codeProj_conjTranspose]
  have h1P_idem : (1 - codeProj C) * (1 - codeProj C) = 1 - codeProj C := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, codeProj_mul_self]
    abel
  rw [Matrix.conjTranspose_add, h1P_herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [add_mul, mul_add, mul_add, h1P_idem]
  have ht1 : S.mat * U_L * S.matᴴ * (S.mat * (U_Lᴴ * S.matᴴ)) = codeProj C := by
    calc S.mat * U_L * S.matᴴ * (S.mat * (U_Lᴴ * S.matᴴ))
        = S.mat * U_L * (S.matᴴ * S.mat) * U_Lᴴ * S.matᴴ := by simp only [Matrix.mul_assoc]
      _ = S.mat * (U_L * U_Lᴴ) * S.matᴴ := by
            rw [S.isometry, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = codeProj C := by
            rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hUL, Matrix.mul_one,
              S.proj]
  have ht2 : S.mat * U_L * S.matᴴ * (1 - codeProj C) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hSH1P, Matrix.mul_zero, Matrix.mul_zero]
  have ht3 : (1 - codeProj C) * (S.mat * (U_Lᴴ * S.matᴴ)) = 0 := by
    rw [← Matrix.mul_assoc, h1PS, Matrix.zero_mul]
  rw [ht1, ht2, ht3, add_zero, zero_add, add_sub_cancel]

theorem preservesCode_physicalLift {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) :
    PreservesCode C (physicalLift S U_L) := by
  rw [preservesCode_iff_codeProj_mul, physicalLift]
  have hPS : codeProj C * S.mat = S.mat := by
    rw [← S.proj, Matrix.mul_assoc, S.isometry, Matrix.mul_one]
  have hSHP : S.matᴴ * codeProj C = S.matᴴ := by
    rw [← S.proj, ← Matrix.mul_assoc, S.isometry, Matrix.one_mul]
  have h1PP : (1 - codeProj C) * codeProj C = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, codeProj_mul_self, sub_self]
  have hP1P : codeProj C * (1 - codeProj C) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, codeProj_mul_self, sub_self]
  rw [add_mul, h1PP, add_zero, mul_add, hP1P, add_zero]
  calc codeProj C * (S.mat * U_L * S.matᴴ) * codeProj C
      = (codeProj C * S.mat) * U_L * (S.matᴴ * codeProj C) := by simp only [Matrix.mul_assoc]
    _ = S.mat * U_L * (S.matᴴ * codeProj C) := by rw [hPS]
    _ = S.mat * U_L * S.matᴴ * codeProj C := by simp only [Matrix.mul_assoc]

theorem logicalOp_physicalLift {C : StabilizerCode ι} (S : EncodingIsometry (κ := κ) C)
    (U_L : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) :
    logicalOp S (physicalLift S U_L) = U_L := by
  rw [logicalOp_eq, physicalLift]
  have hPS : codeProj C * S.mat = S.mat := by
    rw [← S.proj, Matrix.mul_assoc, S.isometry, Matrix.mul_one]
  have h1PS : (1 - codeProj C) * S.mat = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPS, sub_self]
  have hzero : S.matᴴ * (1 - codeProj C) * S.mat = 0 := by
    rw [Matrix.mul_assoc, h1PS, Matrix.mul_zero]
  rw [Matrix.mul_add, Matrix.add_mul, hzero, add_zero]
  calc S.matᴴ * (S.mat * U_L * S.matᴴ) * S.mat
      = (S.matᴴ * S.mat) * U_L * (S.matᴴ * S.mat) := by simp only [Matrix.mul_assoc]
    _ = U_L := by rw [S.isometry, Matrix.one_mul, Matrix.mul_one]

end PhysicalLift

section RepetitionCodeWitnesses

/-- `{0}` is an information set for the binary repetition code `repetitionCode (ZMod 2) (Fin 3)`. -/
theorem isInformationSet_repetitionCode_three :
    IsInformationSet (TauCeti.repetitionCode (ZMod 2) (Fin 3))
      (({(0 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3)) := by
  rw [TauCeti.isInformationSet_iff_existsUnique]
  intro y
  let a : ZMod 2 := y ⟨0, by simp⟩
  have ha_mem : Function.const (Fin 3) a ∈ TauCeti.repetitionCode (ZMod 2) (Fin 3) := by
    rw [TauCeti.mem_repetitionCode]
    exact ⟨a, rfl⟩
  refine ⟨⟨Function.const (Fin 3) a, ha_mem⟩, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rfl
  · intro x hx
    have hxmem : (x : Fin 3 → ZMod 2) ∈ TauCeti.repetitionCode (ZMod 2) (Fin 3) := x.2
    rw [TauCeti.mem_repetitionCode] at hxmem
    obtain ⟨b, hb⟩ := hxmem
    have hba : b = a := by
      have h0 := hx ⟨0, by simp⟩
      simpa [← hb] using h0
    apply Subtype.ext
    rw [← hb, hba]

/-- Concrete physical counterexample to the `q = 1` case of `main.tex` line 223 ("`√[q]{X}` for
`q ≥ 1`"): on the `[3, 1, 3]` repetition code (`c = 1` block, `d = 3`), the transversal physical
Pauli operator `X ⊗ X ⊗ X` preserves the codespace, implements `logicalRootX 1 = X_L` under the
canonical isometry, and IS a `1`-layer `1`-transversal circuit satisfying
`c^(h - 1) * r^h = 1 < 3 = d`. -/
theorem repetitionCode_three_logicalX_oneTransversal :
    let L := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    let s : Finset (Fin 1 × Fin 3) := (Finset.univ : Finset (Fin 1)) ×ˢ ({(0 : Fin 3)} : Finset _)
    let hinfo := blockInformationSet (β := Fin 1) isInformationSet_repetitionCode_three
    let U : Matrix (Fin 1 × Fin 3 → ZMod 2) (Fin 1 × Fin 3 → ZMod 2) ℂ :=
      (PauliOp.pauliX (fun _ : Fin 1 × Fin 3 ↦ (1 : ZMod 2))).toMatrix
    let j₀ : s := ⟨(0, 0), by simp [s]⟩
    PreservesCode (classicalStabilizerCode (blockClassicalCode (Fin 1) L)) U ∧
    logicalOp (canonicalIsometry hinfo) U = logicalRootX 1 j₀ ∧
    (Fintype.card (Fin 1)) ^ (1 - 1) * 1 ^ 1 < Set.hammingMinDist (L : Set (Fin 3 → ZMod 2)) ∧
    IsTransversalCircuit Prod.fst 1 1 U := by
  intro L s hinfo U j₀
  have hdist : Set.hammingMinDist (L : Set (Fin 3 → ZMod 2)) = 3 := by
    simp [L]
  have hrow : hinfo.generatorMatrix j₀ = fun _ : Fin 1 × Fin 3 ↦ (1 : ZMod 2) := by
    have hmem : hinfo.generatorMatrix j₀ ∈ blockClassicalCode (Fin 1) L := by
      have hm := hinfo.generatorMatrix.row_mem_generatedBy j₀
      rwa [hinfo.generatedBy_generatorMatrix] at hm
    have hblk := mem_blockClassicalCode_iff.mp hmem 0
    rw [TauCeti.mem_repetitionCode] at hblk
    obtain ⟨a, ha⟩ := hblk
    have h0 : hinfo.generatorMatrix j₀ (0, 0) = 1 := by
      simpa [j₀, Matrix.submatrix_apply, Matrix.one_apply] using
        congrFun₂ hinfo.generatorMatrix_submatrix j₀ j₀
    have ha1 : a = 1 := (congrFun ha 0).trans h0
    ext ⟨m, q⟩
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    exact (congrFun ha q).symm.trans ha1
  have hU_eq : U = (PauliOp.pauliX (hinfo.generatorMatrix j₀)).toMatrix := by
    simp only [U, hrow]
  have hconjX := canonicalIsometry_conj_logicalX hinfo j₀
  have hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode (Fin 1) L)) U := by
    rw [hU_eq]; exact hconjX.1
  have himpl : logicalOp (canonicalIsometry hinfo) U = logicalRootX 1 j₀ := by
    rw [logicalRootX_one_eq, logicalOp_eq, hU_eq]
    exact hconjX.2
  have h1trans : IsTransversalCircuit Prod.fst 1 1 U := by
    rw [isTransversalCircuit_one_iff]
    let P : RTransversalPartition (Prod.fst : Fin 1 × Fin 3 → Fin 1) 1 :=
      { parts :=
          { parts := (Finset.univ : Finset (Fin 1 × Fin 3)).image singleton
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]
              intro x hx y hy hne
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.disjoint_singleton.mpr (fun hab ↦ hne (hab ▸ rfl))
            sup_parts := by
              ext q
              simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image,
                mem_univ, true_and, id_eq, iff_true]
              exact ⟨{q}, ⟨q, rfl⟩, mem_singleton_self q⟩
            bot_notMem := by
              intro h
              obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
              exact Finset.singleton_ne_empty q hq }
        card_inter_block_le := fun p hp m ↦ by
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
          exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp) }
    let gate : Finset (Fin 1 × Fin 3) →
        Matrix (Fin 1 × Fin 3 → ZMod 2) (Fin 1 × Fin 3 → ZMod 2) ℂ :=
      fun p ↦ (PauliOp.pauliX (fun q ↦ if q ∈ p then 1 else 0)).toMatrix
    have hunit : ∀ p ∈ P.parts.parts,
        gate p ∈ Matrix.unitaryGroup (Fin 1 × Fin 3 → ZMod 2) ℂ := fun p _ ↦
      Matrix.mem_unitaryGroup_iff'.mpr (PauliOp.toMatrix_conjTranspose_mul_self _)
    have hsupp : ∀ p ∈ P.parts.parts, opSupport (gate p) ⊆ p := fun p _ q hq ↦ by
      rw [opSupport_pauliOp, PauliOp.mem_support_iff, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX]
        at hq
      by_contra hnot
      simp [hnot] at hq
    refine isRTransversal_of_noncommProd P gate hunit hsupp ?_
    have hprod_sub : ∀ (t : Finset (Fin 1 × Fin 3))
        (hcomm : ((t.image singleton : Finset (Finset (Fin 1 × Fin 3))) : Set _).Pairwise
          (Function.onFun Commute gate)),
        (t.image singleton).noncommProd gate hcomm =
          (PauliOp.pauliX (fun q ↦ if q ∈ t then 1 else 0)).toMatrix := by
      intro t
      induction t using Finset.induction with
      | empty =>
        intro hcomm
        have hzero : (fun _ : Fin 1 × Fin 3 ↦ (0 : ZMod 2)) = 0 := rfl
        simp only [Finset.image_empty, Finset.noncommProd_empty, notMem_empty, ↓reduceIte, hzero,
          PauliOp.pauliX_zero, PauliOp.toMatrix_one]
      | insert a t' hat' ih =>
        intro hcomm
        have hnot : ({a} : Finset (Fin 1 × Fin 3)) ∉ t'.image singleton := by
          intro hmem
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
          have : b = a := Finset.singleton_injective hba
          exact hat' (this ▸ hb)
        have hcomm_ins :
            ((insert ({a} : Finset (Fin 1 × Fin 3)) (t'.image singleton) :
              Finset (Finset (Fin 1 × Fin 3))) : Set _).Pairwise
              (Function.onFun Commute gate) := by
          simpa [Finset.image_insert] using hcomm
        have hcomm' : ((t'.image singleton : Finset (Finset (Fin 1 × Fin 3))) : Set _).Pairwise
            (Function.onFun Commute gate) :=
          hcomm_ins.mono (by intro x hx; exact mem_insert_of_mem hx)
        have hstep : ((insert a t').image singleton).noncommProd gate hcomm =
            gate {a} * (t'.image singleton).noncommProd gate hcomm' := by
          calc ((insert a t').image singleton).noncommProd gate hcomm
              = (insert ({a} : Finset (Fin 1 × Fin 3)) (t'.image singleton)).noncommProd
                  gate hcomm_ins :=
                Finset.noncommProd_congr (Finset.image_insert singleton a t') (fun _ _ ↦ rfl) _
            _ = gate {a} * (t'.image singleton).noncommProd gate hcomm' :=
                Finset.noncommProd_insert_of_notMem _ _ gate _ hnot
        rw [hstep, ih hcomm', ← PauliOp.toMatrix_mul, PauliOp.pauliX_mul_pauliX]
        congr 2
        ext q
        by_cases hqa : q = a
        · subst hqa; simp [hat']
        · by_cases hqt : q ∈ t'
          · simp [hqa, hqt]
          · simp [hqa, hqt]
    change U = ((Finset.univ : Finset (Fin 1 × Fin 3)).image singleton).noncommProd gate _
    rw [hprod_sub Finset.univ _]
    simp [U]
  exact ⟨hpres, himpl, by rw [hdist]; norm_num, h1trans⟩

/-- Joint non-vacuity witness for **Theorem 1** (`noGo_classicalStabilizerCode_canonical`):
on `c = 2` codeblocks of the `[3, 1, 3]` binary repetition code (`d = 3`, `k = 2` logical qubits),
the logical Hadamard gate `H^(0,0)` admits an explicit codespace-preserving physical unitary
implementation `U = physicalLift (canonicalIsometry hinfo) (logicalHadamard j₀)` that jointly
satisfies every hypothesis of `noGo_classicalStabilizerCode_canonical`, ruling out `(h=1, r=1)`,
`(h=1, r=2)`, `(h=2, r=1)` transversal layers and `(h=1, r=1)`, `(h=2, r=1)` consecutive gates. -/
theorem witness_classical_noGo_twoBlocks_rep3 :
    let L := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    let s : Finset (Fin 2 × Fin 3) := (Finset.univ : Finset (Fin 2)) ×ˢ ({(0 : Fin 3)} : Finset _)
    let hinfo := blockInformationSet (β := Fin 2) isInformationSet_repetitionCode_three
    let j₀ : s := ⟨(0, 0), by simp [s]⟩
    let U_L := logicalHadamard j₀
    let U := physicalLift (canonicalIsometry hinfo) U_L
    Set.hammingMinDist (L : Set (Fin 3 → ZMod 2)) = 3 ∧
    s.card = 2 ∧
    U ∈ Matrix.unitaryGroup (Fin 2 × Fin 3 → ZMod 2) ℂ ∧
    PreservesCode (classicalStabilizerCode (blockClassicalCode (Fin 2) L)) U ∧
    logicalOp (canonicalIsometry hinfo) U = U_L ∧
    ¬ IsTransversalCircuit Prod.fst 1 1 U ∧
    ¬ IsTransversalCircuit Prod.fst 1 2 U ∧
    ¬ IsTransversalCircuit Prod.fst 2 1 U ∧
    ¬ IsConsecutiveCircuit Prod.fst 1 1 U ∧
    ¬ IsConsecutiveCircuit Prod.fst 2 1 U := by
  intro L s hinfo j₀ U_L U
  have hdist : Set.hammingMinDist (L : Set (Fin 3 → ZMod 2)) = 3 := by
    simp [L]
  have hcard : s.card = 2 := by decide
  have hUunit : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 3 → ZMod 2) ℂ :=
    physicalLift_mem_unitaryGroup (canonicalIsometry hinfo) (logicalHadamard_mem_unitaryGroup j₀)
  have hpres : PreservesCode (classicalStabilizerCode (blockClassicalCode (Fin 2) L)) U :=
    preservesCode_physicalLift (canonicalIsometry hinfo) U_L
  have himpl : logicalOp (canonicalIsometry hinfo) U = U_L :=
    logicalOp_physicalLift (canonicalIsometry hinfo) U_L
  have hng := noGo_logicalHadamard hinfo j₀ hpres himpl
  refine ⟨hdist, hcard, hUunit, hpres, himpl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hng.1 1 1 (by rw [hdist]; norm_num)
  · exact hng.1 1 2 (by rw [hdist]; norm_num)
  · exact hng.1 2 1 (by rw [hdist]; norm_num)
  · exact hng.2 1 1 (by rw [hdist]; norm_num)
  · exact hng.2 2 1 (by rw [hdist]; norm_num)

end RepetitionCodeWitnesses

/-! ### 3. Biased-noise `[[6, 1]]` CSS code witness for `noGo_biasedCSSCode` -/

section BiasedCSSWitness

/-- Asymmetric `[[6, 1]]` Shor-type CSS code on `Fin 2 × Fin 3` with one all-ones `X`-check
and four intra-row weight-2 `Z`-checks (`d_Z = distX = 2`, `d_X = distZ = 3`, `k = 1`). -/
def shor61CSS : CSSCode (Fin 1) (Fin 2 × Fin 2) (Fin 2 × Fin 3) where
  hX := Matrix.of fun _ _ ↦ (1 : ZMod 2)
  hZ := Matrix.of fun rc p ↦
    if rc.1 = p.1 ∧ (p.2 = rc.2.castSucc ∨ p.2 = rc.2.succ) then 1 else 0
  orth := by decide

theorem shor61CSS_numLogicalQubits : shor61CSS.toStabilizerCode.numLogicalQubits = 1 := by
  rw [CSSCode.numLogicalQubits_toStabilizerCode]
  have hcard : Fintype.card (Fin 2 × Fin 3) = 6 := by decide
  have hrankX : shor61CSS.hX.rank = 1 := by
    have hle : shor61CSS.hX.rank ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range shor61CSS.hX.mulVecLin)
      simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using this
    have hge : 1 ≤ shor61CSS.hX.rank := by
      rw [Matrix.rank]
      have hne : LinearMap.range shor61CSS.hX.mulVecLin ≠ ⊥ := by
        intro hbot
        have hmem : shor61CSS.hX *ᵥ (Pi.single (0, 0) 1) ∈
            LinearMap.range shor61CSS.hX.mulVecLin := ⟨Pi.single (0, 0) 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have hval := congrFun hmem 0
        have h1 : (shor61CSS.hX *ᵥ Pi.single (0, 0) (1 : ZMod 2)) 0 = 1 := by decide
        rw [h1] at hval
        exact one_ne_zero hval
      exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
    omega
  have hrankZ : shor61CSS.hZ.rank = 4 := by
    rw [Matrix.rank]
    have hsurj : LinearMap.range shor61CSS.hZ.mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let x : Fin 2 × Fin 3 → ZMod 2 := fun p ↦
        if p.2 = 0 then y (p.1, 0) else if p.2 = 2 then y (p.1, 1) else 0
      refine ⟨x, ?_⟩
      ext ⟨r, c⟩
      fin_cases r <;> fin_cases c <;>
        simp [shor61CSS, x, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
    decide
  rw [hcard, hrankX, hrankZ]

private lemma shor61_ker_hX_iff (z : Fin 2 × Fin 3 → ZMod 2) :
    shor61CSS.hX *ᵥ z = 0 ↔ ∑ p : Fin 2 × Fin 3, z p = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa [shor61CSS, Matrix.mulVec, dotProduct] using h0
  · intro h
    ext i
    fin_cases i
    simpa [shor61CSS, Matrix.mulVec, dotProduct] using h

private lemma shor61_hZ_rowSum_zero (rc : Fin 2 × Fin 2) (r : Fin 2) :
    ∑ c : Fin 3, shor61CSS.hZ rc (r, c) = 0 := by
  revert rc r; decide

private lemma shor61_rowSpan_hZ_rowSum_zero {z : Fin 2 × Fin 3 → ZMod 2}
    (hz : z ∈ shor61CSS.hZ.generatedBy) (r : Fin 2) :
    ∑ c : Fin 3, z (r, c) = 0 := by
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hz
  have hrow : ∀ c : Fin 3, z (r, c) = ∑ rc : Fin 2 × Fin 2, a rc * shor61CSS.hZ rc (r, c) :=
    fun c ↦ by simpa [Matrix.vecMul, dotProduct] using (congrFun ha (r, c)).symm
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun rc _ ↦ ?_
  rw [← Finset.mul_sum, shor61_hZ_rowSum_zero rc r, mul_zero]

private lemma shor61_ker_hZ_const_rows {x : Fin 2 × Fin 3 → ZMod 2}
    (hx : shor61CSS.hZ *ᵥ x = 0) (r : Fin 2) (c : Fin 3) :
    x (r, c) = x (r, 0) := by
  have h01 : x (r, 0) + x (r, 1) = 0 := by
    have h := congrFun hx (r, 0)
    fin_cases r <;>
      simpa [shor61CSS, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
        using h
  have h12 : x (r, 1) + x (r, 2) = 0 := by
    have h := congrFun hx (r, 1)
    fin_cases r <;>
      simpa [shor61CSS, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
        using h
  have heq : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  have e1 : x (r, 1) = x (r, 0) := heq _ _ h01
  have e2 : x (r, 2) = x (r, 1) := heq _ _ h12
  fin_cases c
  · rfl
  · exact e1
  · exact e2.trans e1

/-- `Z`-error distance `d_Z = shor61CSS.distX = 2`. -/
theorem shor61CSS_distX : shor61CSS.distX = 2 := by
  let z_wit : Fin 2 × Fin 3 → ZMod 2 := fun p ↦ if p.2 = 0 then 1 else 0
  have hz_ker : shor61CSS.hX *ᵥ z_wit = 0 := by
    rw [shor61_ker_hX_iff]; decide
  have hz_not : z_wit ∉ shor61CSS.hZ.generatedBy := by
    intro hmem
    have hsum := shor61_rowSpan_hZ_rowSum_zero hmem 0
    have h1 : (∑ c : Fin 3, z_wit (0, c)) = 1 := by decide
    rw [h1] at hsum
    exact one_ne_zero hsum
  have hz_wt : hammingNorm z_wit = 2 := by decide
  have hle : shor61CSS.distX ≤ 2 := by
    rw [CSSCode.distX_def]
    exact Nat.sInf_le ⟨z_wit, hz_ker, hz_not, hz_wt⟩
  have hge : 2 ≤ shor61CSS.distX := by
    rw [CSSCode.distX_def]
    refine le_csInf ⟨2, z_wit, hz_ker, hz_not, hz_wt⟩ ?_
    rintro w ⟨z, hzk, hzn, rfl⟩
    have htot : (∑ c : Fin 3, z (0, c)) + (∑ c : Fin 3, z (1, c)) = 0 := by
      have h := (shor61_ker_hX_iff z).mp hzk
      simpa [Fintype.sum_prod_type, Fin.sum_univ_two] using h
    have hrow0 : ∑ c : Fin 3, z (0, c) ≠ 0 := by
      intro h0
      have h1 : ∑ c : Fin 3, z (1, c) = 0 := by simpa [h0] using htot
      apply hzn
      rw [Matrix.mem_generatedBy_iff]
      let a : Fin 2 × Fin 2 → ZMod 2 := fun rc ↦
        if rc.2 = 0 then z (rc.1, 0) else z (rc.1, 2)
      refine ⟨a, ?_⟩
      have hmid0 : z (0, 0) + z (0, 2) = z (0, 1) := by
        have hs : z (0, 0) + z (0, 1) + z (0, 2) = 0 := by
          simpa [Fin.sum_univ_three] using h0
        have : ∀ x y w : ZMod 2, x + y + w = 0 → x + w = y := by decide
        exact this _ _ _ hs
      have hmid1 : z (1, 0) + z (1, 2) = z (1, 1) := by
        have hs : z (1, 0) + z (1, 1) + z (1, 2) = 0 := by
          simpa [Fin.sum_univ_three] using h1
        have : ∀ x y w : ZMod 2, x + y + w = 0 → x + w = y := by decide
        exact this _ _ _ hs
      ext ⟨r, c⟩
      fin_cases r <;> fin_cases c <;>
        simp [shor61CSS, a, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          hmid0, hmid1]
    have hrow1 : ∑ c : Fin 3, z (1, c) ≠ 0 := by
      intro h1; apply hrow0; simpa [h1] using htot
    have hex0 : ∃ c : Fin 3, z (0, c) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrow0 (Finset.sum_eq_zero fun c _ ↦ hall c)
    have hex1 : ∃ c : Fin 3, z (1, c) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrow1 (Finset.sum_eq_zero fun c _ ↦ hall c)
    obtain ⟨c0, hc0⟩ := hex0
    obtain ⟨c1, hc1⟩ := hex1
    have hsub : ({((0 : Fin 2), c0), ((1 : Fin 2), c1)} : Finset (Fin 2 × Fin 3)) ⊆
        Finset.univ.filter fun p ↦ z p ≠ 0 := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hc0
      · exact hc1
    have hne : ((0 : Fin 2), c0) ≠ ((1 : Fin 2), c1) := by simp
    calc 2 = ({((0 : Fin 2), c0), ((1 : Fin 2), c1)} : Finset (Fin 2 × Fin 3)).card :=
          (Finset.card_pair hne).symm
      _ ≤ (Finset.univ.filter fun p ↦ z p ≠ 0).card := Finset.card_le_card hsub
      _ = hammingNorm z := rfl
  omega

/-- `X`-error distance `d_X = shor61CSS.distZ = 3`. -/
theorem shor61CSS_distZ : shor61CSS.distZ = 3 := by
  let x_wit : Fin 2 × Fin 3 → ZMod 2 := fun p ↦ if p.1 = 0 then 1 else 0
  have hx_ker : shor61CSS.hZ *ᵥ x_wit = 0 := by decide
  have hx_not : x_wit ∉ shor61CSS.hX.generatedBy := by
    intro hmem
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have h0 : x_wit (0, 0) = a 0 := by
      simpa [shor61CSS, Matrix.vecMul, dotProduct] using (congrFun ha (0, 0)).symm
    have h1 : x_wit (1, 0) = a 0 := by
      simpa [shor61CSS, Matrix.vecMul, dotProduct] using (congrFun ha (1, 0)).symm
    have h01 : x_wit (0, 0) = x_wit (1, 0) := h0.trans h1.symm
    simp [x_wit] at h01
  have hx_wt : hammingNorm x_wit = 3 := by decide
  have hle : shor61CSS.distZ ≤ 3 := by
    rw [CSSCode.distZ_def]
    exact Nat.sInf_le ⟨x_wit, hx_ker, hx_not, hx_wt⟩
  have hge : 3 ≤ shor61CSS.distZ := by
    rw [CSSCode.distZ_def]
    refine le_csInf ⟨3, x_wit, hx_ker, hx_not, hx_wt⟩ ?_
    rintro w ⟨x, hxk, hxn, rfl⟩
    have hconst := shor61_ker_hZ_const_rows hxk
    have hdiff : x (0, 0) ≠ x (1, 0) := by
      intro heq
      apply hxn
      rw [Matrix.mem_generatedBy_iff]
      refine ⟨fun _ ↦ x (0, 0), ?_⟩
      ext ⟨r, c⟩
      fin_cases r
      · simpa [shor61CSS, Matrix.vecMul, dotProduct] using (hconst 0 c).symm
      · simpa [shor61CSS, Matrix.vecMul, dotProduct, heq] using (hconst 1 c).symm
    have hex_row : ∃ r : Fin 2, x (r, 0) = 1 := by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x (0, 0)) with h0 | h0
      · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x (1, 0)) with h1 | h1
        · exact (hdiff (h0.trans h1.symm)).elim
        · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩
    obtain ⟨r, hr⟩ := hex_row
    have hsub : (Finset.univ.image fun c : Fin 3 ↦ (r, c)) ⊆
        Finset.univ.filter fun p ↦ x p ≠ 0 := by
      intro p hp
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
      rw [mem_filter]
      exact ⟨mem_univ _, by rw [hconst r c, hr]; exact one_ne_zero⟩
    have hinj : Function.Injective (fun c : Fin 3 ↦ (r, c)) := fun _ _ h ↦ (Prod.mk.inj h).2
    calc 3 = (Finset.univ : Finset (Fin 3)).card := by decide
      _ = (Finset.univ.image fun c : Fin 3 ↦ (r, c)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter fun p ↦ x p ≠ 0).card := Finset.card_le_card hsub
      _ = hammingNorm x := rfl
  omega

/-- Physical qubit index type for one block of `shor61CSS`. -/
abbrev ShorQubit := Fin 1 × (Fin 2 × Fin 3)

private def shorCw00 : ShorQubit → ZMod 2 := fun _ ↦ 0
private def shorCw11 : ShorQubit → ZMod 2 := fun _ ↦ 1
private def shorCw10 : ShorQubit → ZMod 2 := fun p ↦ if p.2.1 = 0 then 1 else 0
private def shorCw01 : ShorQubit → ZMod 2 := fun p ↦ if p.2.1 = 1 then 1 else 0

private def shor61IsometryMat :
    Matrix (ShorQubit → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.of fun u b ↦
    if b 0 = 0 then
      if u = shorCw00 ∨ u = shorCw11 then (Real.sqrt 2 : ℂ)⁻¹ else 0
    else
      if u = shorCw10 ∨ u = shorCw01 then (Real.sqrt 2 : ℂ)⁻¹ else 0

private lemma shor61IsometryMat_isometry :
    shor61IsometryMatᴴ * shor61IsometryMat = 1 := by
  have h00_11 : shorCw00 ≠ shorCw11 := by
    intro h; have := congrFun h (0, (0, 0)); simp [shorCw00, shorCw11] at this
  have h10_01 : shorCw10 ≠ shorCw01 := by
    intro h; have := congrFun h (0, (0, 0)); simp [shorCw10, shorCw01] at this
  have h00_10 : shorCw00 ≠ shorCw10 := by
    intro h; have := congrFun h (0, (0, 0)); simp [shorCw00, shorCw10] at this
  have h00_01 : shorCw00 ≠ shorCw01 := by
    intro h; have := congrFun h (0, (1, 0)); simp [shorCw00, shorCw01] at this
  have h11_10 : shorCw11 ≠ shorCw10 := by
    intro h; have := congrFun h (0, (1, 0)); simp [shorCw11, shorCw10] at this
  have h11_01 : shorCw11 ≠ shorCw01 := by
    intro h; have := congrFun h (0, (0, 0)); simp [shorCw11, shorCw01] at this
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, shor61IsometryMat,
    Matrix.of_apply]
  have hb_eq : b₁ = b₂ ↔ b₁ 0 = b₂ 0 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by ext i; rw [Subsingleton.elim i 0, h]⟩
  by_cases hb1 : b₁ 0 = 0
  · by_cases hb2 : b₂ 0 = 0
    · have h12 : b₁ = b₂ := hb_eq.mpr (hb1.trans hb2.symm)
      simp only [hb2, ↓reduceIte, h12]
      rw [← Finset.sum_subset (Finset.subset_univ ({shorCw00, shorCw11} : Finset _))]
      · rw [Finset.sum_pair h00_11]; simp [hsq]; norm_num
      · intro u _ hu; simp only [mem_insert, mem_singleton, not_or] at hu; simp [hu.1, hu.2]
    · have h12 : b₁ ≠ b₂ := fun h ↦ hb2 (hb_eq.mp h ▸ hb1)
      simp only [hb1, hb2, ↓reduceIte, h12]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u = shorCw00 ∨ u = shorCw11
      · rcases hu with rfl | rfl <;> simp [h00_10, h00_01, h11_10, h11_01]
      · simp [hu]
  · by_cases hb2 : b₂ 0 = 0
    · have h12 : b₁ ≠ b₂ := fun h ↦ hb1 (hb_eq.mp h ▸ hb2)
      simp only [hb1, hb2, ↓reduceIte, h12]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u = shorCw10 ∨ u = shorCw01
      · rcases hu with rfl | rfl <;>
          simp [h00_10.symm, h00_01.symm, h11_10.symm, h11_01.symm]
      · simp [hu]
    · have hb1_1 : b₁ 0 = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left hb1
      have hb2_1 : b₂ 0 = 1 := ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_left hb2
      have h12 : b₁ = b₂ := hb_eq.mpr (hb1_1.trans hb2_1.symm)
      simp only [hb2, ↓reduceIte, h12]
      rw [← Finset.sum_subset (Finset.subset_univ ({shorCw10, shorCw01} : Finset _))]
      · rw [Finset.sum_pair h10_01]; simp [hsq]; norm_num
      · intro u _ hu; simp only [mem_insert, mem_singleton, not_or] at hu; simp [hu.1, hu.2]

/-- Explicit encoding isometry for `shor61CSS.replicate (Fin 1)` mapping `|0_L⟩` to
`(|000,000⟩ + |111,111⟩)/√2` and `|1_L⟩` to `(|111,000⟩ + |000,111⟩)/√2`. -/
def shor61Isometry :
    EncodingIsometry (κ := Fin 1) (shor61CSS.replicate (Fin 1)).toStabilizerCode where
  mat := shor61IsometryMat
  isometry := shor61IsometryMat_isometry
  proj := by
    refine encodingIsometry_proj_of_stabilized shor61IsometryMat shor61IsometryMat_isometry ?_ ?_
    · intro P hP
      rw [CSSCode.mem_stabilizer_toStabilizerCode_iff] at hP
      obtain ⟨hph, hx, hz⟩ := hP
      have hx_cases : P.xVec = 0 ∨ P.xVec = shorCw11 := by
        obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hx
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (a (0, 0)) with h0 | h1
        · left; ext ⟨m, r, c⟩
          have hm : m = 0 := Subsingleton.elim m 0; subst hm
          have hv := (congrFun ha (0, (r, c))).symm
          simpa [Matrix.vecMul, dotProduct, CSSCode.hX_replicate, shor61CSS, h0,
            Fintype.sum_prod_type] using hv
        · right; ext ⟨m, r, c⟩
          have hm : m = 0 := Subsingleton.elim m 0; subst hm
          have hv := (congrFun ha (0, (r, c))).symm
          simpa [Matrix.vecMul, dotProduct, CSSCode.hX_replicate, shor61CSS, shorCw11, h1,
            Fintype.sum_prod_type] using hv
      have hdot_zero : ∀ u : ShorQubit → ZMod 2,
          (u = shorCw00 ∨ u = shorCw11 ∨ u = shorCw10 ∨ u = shorCw01) →
          ∑ p : ShorQubit, P.zVec p * u p = 0 := by
        intro u hu
        obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hz
        have hku : ∀ r : Fin 2, ∀ c : Fin 3, u (0, (r, c)) = u (0, (r, 0)) := by
          rcases hu with rfl | rfl | rfl | rfl <;> intro r c <;>
            simp [shorCw00, shorCw11, shorCw10, shorCw01]
        have hrow : ∀ p : ShorQubit,
            P.zVec p = ∑ mr : Fin 1 × (Fin 2 × Fin 2),
              a mr * (shor61CSS.replicate (Fin 1)).hZ mr p := fun p ↦ by
          simpa [Matrix.vecMul, dotProduct] using (congrFun ha p).symm
        simp_rw [hrow, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun mr _ ↦ ?_
        have hterm : (∑ p : ShorQubit,
            a mr * (shor61CSS.replicate (Fin 1)).hZ mr p * u p) =
            a mr * ∑ p : ShorQubit, (shor61CSS.replicate (Fin 1)).hZ mr p * u p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hterm]
        have hinner : (∑ p : ShorQubit, (shor61CSS.replicate (Fin 1)).hZ mr p * u p) = 0 := by
          rcases mr with ⟨m, r, c⟩
          have hm : m = 0 := Subsingleton.elim m 0; subst hm
          rw [Fintype.sum_prod_type]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            CSSCode.hZ_replicate, Matrix.of_apply, ↓reduceIte]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r]
          · simp_rw [hku r]
            rw [← Finset.sum_mul, shor61_hZ_rowSum_zero (r, c) r, zero_mul]
          · intro r' _ hr'
            refine Finset.sum_eq_zero fun c' _ ↦ ?_
            simp [shor61CSS, Ne.symm hr']
          · intro hmem; exact (hmem (mem_univ r)).elim
        rw [hinner, mul_zero]
      have hflip : ∀ u : ShorQubit → ZMod 2,
          ((u + shorCw11 = shorCw00 ∨ u + shorCw11 = shorCw11) ↔
            (u = shorCw00 ∨ u = shorCw11)) ∧
          ((u + shorCw11 = shorCw10 ∨ u + shorCw11 = shorCw01) ↔
            (u = shorCw10 ∨ u = shorCw01)) := by
        intro u
        have hadd_cancel : ∀ v w : ShorQubit → ZMod 2, v + shorCw11 = w ↔ v = w + shorCw11 := by
          intro v w
          have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
          constructor
          · rintro rfl; ext p; simp only [Pi.add_apply, add_assoc, h2, add_zero]
          · rintro rfl; ext p; simp only [Pi.add_apply, add_assoc, h2, add_zero]
        have h01 : shorCw00 + shorCw11 = shorCw11 := by ext p; simp [shorCw00, shorCw11]
        have h10 : shorCw11 + shorCw11 = shorCw00 := by
          ext p; simp only [Pi.add_apply, shorCw00, shorCw11]; decide
        have h23 : shorCw10 + shorCw11 = shorCw01 := by
          ext ⟨_, r, _⟩
          exact (by decide : ∀ t : Fin 2,
            (if t = 0 then (1 : ZMod 2) else 0) + 1 = if t = 1 then 1 else 0) r
        have h32 : shorCw01 + shorCw11 = shorCw10 := by
          ext ⟨_, r, _⟩
          exact (by decide : ∀ t : Fin 2,
            (if t = 1 then (1 : ZMod 2) else 0) + 1 = if t = 0 then 1 else 0) r
        constructor
        · rw [hadd_cancel, hadd_cancel, h01, h10, or_comm]
        · rw [hadd_cancel, hadd_cancel, h23, h32, or_comm]
      ext u b
      simp only [Matrix.mul_apply, PauliOp.toMatrix_apply, hph, ZMod.val_zero, pow_zero, one_mul]
      rw [Finset.sum_eq_single (u + P.xVec)]
      · have hself : u + P.xVec + P.xVec = u := by
          ext p; simp only [Pi.add_apply, add_assoc]
          have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
          rw [h2, add_zero]
        rw [hself]
        simp only [↓reduceIte]
        by_cases hmem : u + P.xVec = shorCw00 ∨ u + P.xVec = shorCw11 ∨
            u + P.xVec = shorCw10 ∨ u + P.xVec = shorCw01
        · have hz0 : ∑ p : ShorQubit, P.zVec p * (u + P.xVec) p = 0 := hdot_zero _ hmem
          have hmul_pow : ∀ x y : ZMod 2,
              (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val = (-1 : ℂ) ^ (x + y).val := by
            have hv1 : (1 : ZMod 2).val = 1 := rfl
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            intro x y
            rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) x with rfl | rfl
            · rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) y with rfl | rfl
              · simp
              · simp [hv1]
            · rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) y with rfl | rfl
              · simp [hv1]
              · simp [hv1, h11]
          have hprod_eq : ∀ s : Finset ShorQubit,
              (∏ p ∈ s, (-1 : ℂ) ^ (P.zVec p * (u + P.xVec) p).val) =
                (-1 : ℂ) ^ (∑ p ∈ s, P.zVec p * (u + P.xVec) p).val := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
              exact hmul_pow _ _
          have hprod1 : (∏ p : ShorQubit, (-1 : ℂ) ^ (P.zVec p * (u + P.xVec) p).val) = 1 := by
            rw [hprod_eq Finset.univ, hz0, ZMod.val_zero, pow_zero]
          rw [hprod1, one_mul]
          rcases hx_cases with hx0 | hx1
          · rw [hx0, add_zero]
          · rw [hx1]
            simp only [shor61IsometryMat, Matrix.of_apply, (hflip u).1, (hflip u).2]
        · push Not at hmem
          have hS0 : shor61IsometryMat (u + P.xVec) b = 0 := by
            have hn1 : ¬ (u + P.xVec = shorCw00 ∨ u + P.xVec = shorCw11) :=
              not_or.mpr ⟨hmem.1, hmem.2.1⟩
            have hn2 : ¬ (u + P.xVec = shorCw10 ∨ u + P.xVec = shorCw01) :=
              not_or.mpr ⟨hmem.2.2.1, hmem.2.2.2⟩
            simp only [shor61IsometryMat, Matrix.of_apply, hn1, hn2, ↓reduceIte, ite_self]
          have hSu0 : shor61IsometryMat u b = 0 := by
            rcases hx_cases with hx0 | hx1
            · rw [hx0, add_zero] at hS0; exact hS0
            · rw [hx1] at hmem
              have hnot1 : ¬ (u = shorCw00 ∨ u = shorCw11) := by
                rw [← (hflip u).1]; exact not_or.mpr ⟨hmem.1, hmem.2.1⟩
              have hnot2 : ¬ (u = shorCw10 ∨ u = shorCw01) := by
                rw [← (hflip u).2]; exact not_or.mpr ⟨hmem.2.2.1, hmem.2.2.2⟩
              simp only [shor61IsometryMat, Matrix.of_apply, hnot1, hnot2, ↓reduceIte, ite_self]
          rw [hS0, hSu0, mul_zero]
      · intro v _ hv
        have hne : u ≠ v + P.xVec := by
          intro h; apply hv
          ext p
          have hp := congrFun h p
          simp only [Pi.add_apply] at hp ⊢
          rw [hp, add_assoc]
          have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
          rw [h2, add_zero]
        simp [hne]
      · intro hmem; exact (hmem (mem_univ _)).elim
    · rw [CSSCode.numLogicalQubits_replicate, shor61CSS_numLogicalQubits]
      decide

/-- Joint non-vacuity witness for the biased-noise CSS extension (`noGo_biasedCSSCode`,
`main.tex` lines 218–219): on `c = 1` block of the asymmetric `[[6, 1]]` Shor CSS code
(`d_Z = distX = 2`, `d_X = distZ = 3`), the weight-2 logical `Z` string
`z₀ = Z_{(0,0)} Z_{(1,0)}` and the logical Hadamard gate `U_L = logicalHadamard 0` with explicit
physical unitary `U = physicalLift shor61Isometry U_L` jointly satisfy every hypothesis of
`noGo_biasedCSSCode`, ruling out `1`-layer `1`-transversal circuits (`2 * 1^0 * 1^1 = 2 < 3`) and
`1`-gate `1`-support consecutive circuits (`(2 - 1) + 1 * 1 = 2 < 3`). -/
theorem witness_biasedCSS_shor61 :
    let z₀ : ShorQubit → ZMod 2 := fun p ↦ if p.2.2 = 0 then 1 else 0
    let U_L := logicalHadamard (0 : Fin 1)
    let U := physicalLift shor61Isometry U_L
    shor61CSS.distX = 2 ∧
    shor61CSS.distZ = 3 ∧
    shor61CSS.toStabilizerCode.numLogicalQubits = 1 ∧
    z₀ ∈ (shor61CSS.replicate (Fin 1)).hX.checkedBy ∧
    (PauliOp.pauliZ z₀).support ⊆ blockFinset Prod.fst (0 : Fin 1) ∧
    (PauliOp.pauliZ z₀).weight = 2 ∧
    U ∈ Matrix.unitaryGroup (ShorQubit → ZMod 2) ℂ ∧
    PreservesCode (shor61CSS.replicate (Fin 1)).toStabilizerCode U ∧
    logicalOp shor61Isometry U = U_L ∧
    ¬ IsTransversalCircuit Prod.fst 1 1 U ∧
    ¬ IsConsecutiveCircuit Prod.fst 1 1 U := by
  intro z₀ U_L U
  have hdZ : shor61CSS.distX = 2 := shor61CSS_distX
  have hdX : shor61CSS.distZ = 3 := shor61CSS_distZ
  have hk : shor61CSS.toStabilizerCode.numLogicalQubits = 1 := shor61CSS_numLogicalQubits
  have hz₀_chk : z₀ ∈ (shor61CSS.replicate (Fin 1)).hX.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨m, i⟩
    fin_cases m; fin_cases i
    simp only [CSSCode.hX_replicate, Fin.zero_eta, Fin.isValue, Pi.zero_apply]
    decide
  have hz₀_blk : (PauliOp.pauliZ z₀).support ⊆ blockFinset Prod.fst (0 : Fin 1) := by
    intro p _
    rw [mem_blockFinset_iff]
    exact Subsingleton.elim p.1 0
  have hz₀_wt : (PauliOp.pauliZ z₀).weight = 2 := by
    rw [PauliOp.weight_def]
    have hsupp : (PauliOp.pauliZ z₀).support =
        {((0 : Fin 1), ((0 : Fin 2), (0 : Fin 3))),
         ((0 : Fin 1), ((1 : Fin 2), (0 : Fin 3)))} := by
      ext ⟨m, r, c⟩
      fin_cases m; fin_cases r <;> fin_cases c <;>
        simp [PauliOp.mem_support_iff, z₀]
    rw [hsupp]
    decide
  have hlogZ_diag : ∀ z : ShorQubit → ZMod 2,
      logicalPauliZ shor61Isometry z ∈ vzSubalgebra (Fin 1) := by
    intro z
    rw [mem_vzSubalgebra_iff_isDiag]
    intro b₁ b₂ hne
    rw [logicalPauliZ_eq_logicalOp, logicalOp_eq]
    have hb_ne : b₁ 0 ≠ b₂ 0 := by
      intro h; apply hne; ext i; rw [Subsingleton.elim i 0, h]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PauliOp.toMatrix_apply,
      PauliOp.xVec_pauliZ, add_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte]
      have h00_10 : shorCw00 ≠ shorCw10 := by
        intro h; have := congrFun h (0, (0, 0)); simp [shorCw00, shorCw10] at this
      have h00_01 : shorCw00 ≠ shorCw01 := by
        intro h; have := congrFun h (0, (1, 0)); simp [shorCw00, shorCw01] at this
      have h11_10 : shorCw11 ≠ shorCw10 := by
        intro h; have := congrFun h (0, (1, 0)); simp [shorCw11, shorCw10] at this
      have h11_01 : shorCw11 ≠ shorCw01 := by
        intro h; have := congrFun h (0, (0, 0)); simp [shorCw11, shorCw01] at this
      have hzero : star (shor61Isometry.mat v b₁) * shor61Isometry.mat v b₂ = 0 := by
        change star (shor61IsometryMat v b₁) * shor61IsometryMat v b₂ = 0
        simp only [shor61IsometryMat, Matrix.of_apply]
        by_cases hb1 : b₁ 0 = 0
        · have hb2 : b₂ 0 ≠ 0 := by rwa [← hb1, ne_comm]
          simp only [hb1, hb2, ↓reduceIte]
          by_cases hv : v = shorCw00 ∨ v = shorCw11
          · rcases hv with rfl | rfl <;> simp [h00_10, h00_01, h11_10, h11_01]
          · simp [hv]
        · have hb1_1 : b₁ 0 = 1 := ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _).resolve_left hb1
          have hb2 : b₂ 0 = 0 := by
            rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b₂ 0) with h0 | h1
            · exact h0
            · exact (hb_ne (hb1_1.trans h1.symm)).elim
          simp only [hb1, hb2, ↓reduceIte]
          by_cases hv : v = shorCw10 ∨ v = shorCw01
          · rcases hv with rfl | rfl <;>
              simp [h00_10.symm, h00_01.symm, h11_10.symm, h11_01.symm]
          · simp [hv]
      calc star (shor61Isometry.mat v b₁) *
            (Complex.I ^ (PauliOp.pauliZ z).phase.val *
              ∏ q : ShorQubit, (-1 : ℂ) ^ ((PauliOp.pauliZ z).zVec q * v q).val) *
            shor61Isometry.mat v b₂
          = (star (shor61Isometry.mat v b₁) * shor61Isometry.mat v b₂) *
            (Complex.I ^ (PauliOp.pauliZ z).phase.val *
              ∏ q : ShorQubit, (-1 : ℂ) ^ ((PauliOp.pauliZ z).zVec q * v q).val) := by ring
        _ = 0 := by rw [hzero, zero_mul]
    · intro u _ hu; simp [hu]
    · intro hmem; exact (hmem (mem_univ v)).elim
  have hlogZ₀ : logicalPauliZ shor61Isometry z₀ = (singlePauliZ (0 : Fin 1)).toMatrix := by
    have h00_11 : shorCw00 ≠ shorCw11 := by
      intro h; have := congrFun h (0, (0, 0)); simp [shorCw00, shorCw11] at this
    have h10_01 : shorCw10 ≠ shorCw01 := by
      intro h; have := congrFun h (0, (0, 0)); simp [shorCw10, shorCw01] at this
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hprod_z₀ : ∀ v : ShorQubit → ZMod 2,
        (∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * v p).val) =
          (-1 : ℂ) ^ (v (0, (0, 0))).val * (-1 : ℂ) ^ (v (0, (1, 0))).val := by
      intro v
      rw [Fintype.prod_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three, z₀]
      simp
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hp00 : (∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * shorCw00 p).val) = 1 := by
      rw [hprod_z₀]; simp [shorCw00]
    have hp11 : (∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * shorCw11 p).val) = 1 := by
      rw [hprod_z₀]; simp [shorCw11, hv1]
    have hp10 : (∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * shorCw10 p).val) = -1 := by
      rw [hprod_z₀]; simp [shorCw10, hv1]
    have hp01 : (∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * shorCw01 p).val) = -1 := by
      rw [hprod_z₀]; simp [shorCw01, hv1]
    ext b₁ b₂
    by_cases h12 : b₁ = b₂
    · subst h12
      rw [logicalPauliZ_eq_logicalOp, logicalOp_eq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PauliOp.toMatrix_apply,
        PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero,
        one_mul, add_zero, singlePauliZ_xVec, singlePauliZ_zVec, singlePauliZ_phase, ↓reduceIte]
      have hinner : ∀ v : ShorQubit → ZMod 2,
          (∑ u : ShorQubit → ZMod 2, star (shor61Isometry.mat u b₁) *
            if u = v then ∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * v p).val else 0) =
          star (shor61Isometry.mat v b₁) * ∏ p : ShorQubit, (-1 : ℂ) ^ (z₀ p * v p).val := by
        intro v
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ hu; simp [hu]
        · intro hmem; exact (hmem (mem_univ v)).elim
      simp_rw [hinner]
      by_cases hb : b₁ 0 = 0
      · have hrhs : (∏ i : Fin 1,
            (-1 : ℂ) ^ (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1 i * b₁ i).val) = 1 := by
          simp [hb]
        rw [hrhs]
        rw [← Finset.sum_subset (Finset.subset_univ ({shorCw00, shorCw11} : Finset _))]
        · rw [Finset.sum_pair h00_11, hp00, hp11]
          change star (shor61IsometryMat shorCw00 b₁) * 1 * shor61IsometryMat shorCw00 b₁ +
              star (shor61IsometryMat shorCw11 b₁) * 1 * shor61IsometryMat shorCw11 b₁ = 1
          simp only [shor61IsometryMat, Matrix.of_apply, hb, ↓reduceIte, mul_one, true_or, or_true]
          have hst : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
          rw [hst, hsq]; norm_num
        · intro v _ hv
          simp only [mem_insert, mem_singleton, not_or] at hv
          have h0 : shor61Isometry.mat v b₁ = 0 := by
            change shor61IsometryMat v b₁ = 0
            simp [shor61IsometryMat, hb, hv.1, hv.2]
          simp [h0]
      · have hb1 : b₁ 0 = 1 := ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _).resolve_left hb
        have hrhs : (∏ i : Fin 1,
            (-1 : ℂ) ^ (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1 i * b₁ i).val) = -1 := by
          simp [hb1, hv1]
        rw [hrhs]
        rw [← Finset.sum_subset (Finset.subset_univ ({shorCw10, shorCw01} : Finset _))]
        · rw [Finset.sum_pair h10_01, hp10, hp01]
          change star (shor61IsometryMat shorCw10 b₁) * (-1) * shor61IsometryMat shorCw10 b₁ +
              star (shor61IsometryMat shorCw01 b₁) * (-1) * shor61IsometryMat shorCw01 b₁ = -1
          simp only [shor61IsometryMat, Matrix.of_apply, hb, ↓reduceIte, mul_neg, mul_one,
            neg_mul, true_or, or_true]
          have hst : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
          rw [hst, hsq]; norm_num
        · intro v _ hv
          simp only [mem_insert, mem_singleton, not_or] at hv
          have h0 : shor61Isometry.mat v b₁ = 0 := by
            change shor61IsometryMat v b₁ = 0
            simp [shor61IsometryMat, hb, hv.1, hv.2]
          simp [h0]
    · have hl := (mem_vzSubalgebra_iff_isDiag.mp (hlogZ_diag z₀)) b₁ b₂ h12
      have hr : (singlePauliZ (0 : Fin 1)).toMatrix b₁ b₂ = 0 := by
        simp [PauliOp.toMatrix_apply, h12]
      rw [hl, hr]
  have hnot : ¬ ∃ b : (ShorQubit → ZMod 2) → ℝ,
      (∀ z, b z ≠ 0 → z ∈ (shor61CSS.replicate (Fin 1)).hX.checkedBy) ∧
      U_L * logicalPauliZ shor61Isometry z₀ * U_Lᴴ =
        ∑ z, (b z : ℂ) • logicalPauliZ shor61Isometry z := by
    rintro ⟨b, -, hb⟩
    rw [hlogZ₀, logicalHadamard_conj_singlePauliZ] at hb
    have hmem : (singlePauliX (0 : Fin 1)).toMatrix ∈ vzSubalgebra (Fin 1) := by
      rw [hb]
      exact Subalgebra.sum_mem _ fun z _ ↦
        (vzSubalgebra (Fin 1)).smul_mem (hlogZ_diag z) (b z : ℂ)
    exact singlePauliX_notMem_vzSubalgebra (0 : Fin 1) hmem
  have hUunit : U ∈ Matrix.unitaryGroup (ShorQubit → ZMod 2) ℂ :=
    physicalLift_mem_unitaryGroup shor61Isometry (logicalHadamard_mem_unitaryGroup 0)
  have hpres : PreservesCode (shor61CSS.replicate (Fin 1)).toStabilizerCode U :=
    preservesCode_physicalLift shor61Isometry U_L
  have himpl : logicalOp shor61Isometry U = U_L :=
    logicalOp_physicalLift shor61Isometry U_L
  have hng := noGo_biasedCSSCode shor61CSS shor61Isometry (by omega) hz₀_chk hz₀_blk
    (by omega) hnot hpres himpl
  refine ⟨hdZ, hdX, hk, hz₀_chk, hz₀_blk, hz₀_wt, hUunit, hpres, himpl, ?_, ?_⟩
  · exact hng.1 1 1 (by rw [hdZ, hdX]; norm_num)
  · exact hng.2 1 1 (by rw [hdZ, hdX]; norm_num)

end BiasedCSSWitness

end Papers.arxiv_2507_05408
