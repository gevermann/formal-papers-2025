module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09933.Defs
public import Papers.arxiv_2508_09933.Method
public import Papers.arxiv_2508_09933.Appendix

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Spin-3/2 Quantum Kicked Top: Floquet Operator, Characteristic Polynomial, and Field Degrees

Formalization of Subsection 3.1 (Case of spin 3/2) and the `main.tex:423` Wigner-`d` rationality
counterexample from *Quantum recurrences and the arithmetic of Floquet dynamics*
(`arXiv:2508.09933v3`).

## Main declarations

* `qktA`, `qktB`, `qktAlpha`, `qktKappa`, `qktUnitary`: the spin-`3/2` QKT operators (`Eq. (19)`)
  with `α = π / 2` and twist parameter `μ = exp (-i * κ / 12)`.
* `det_qktAlpha_eq`, `det_qktAlpha`, `qktAlpha_mem_specialUnitaryGroup`,
  `qktAlpha_eq_wignerSmallD`, `qktKappa_mem_unitaryGroup`, `qktUnitary_mem_unitaryGroup`,
  `det_qktUnitary`: unitarity, `SU(4)` membership, determinant identities, and exact identification
  of `qktAlpha` with all 16 entries of `wignerSmallDMatrix 3 (Real.pi / 2)`.
* `wignerSmallDMatrix_three_zero_zero_not_sqrt_eta_mul_rat`: disproof of the `main.tex:423` claim
  that `d^{3/2}_{3/2, 3/2}(π / 2)` is a rational multiple of `√(η(3/2, 3/2, 3/2))`.
* `charpoly_qktUnitary_eq_288`, `charpoly_qktUnitary_eq_292`: explicit degree-`4` characteristic
  polynomial formulas (`Eqs. (20), (21)`).
* `qktField`, `qktField_eq_adjoin_qktA_qktB_mu`, `qktUnitary_hasEntriesIn`,
  `isPrimitiveRoot_qktMu_of_rat`, `finrank_qktField_of_isPrimitiveRoot`,
  `qktUnitary_rat_period_dvd`: parameter field `K = ℚ(a, b, μ) = ℚ(√2, √3, μ)` and period
  divisibility for rational angles `κ = (p / q) * π`.
* `qktMu16`, `qktMu32`, `sqrt_two_mem_adjoin_qktMu16`, `sqrt_two_mem_adjoin_qktMu32`,
  `sqrt_three_not_mem_adjoin_qktMu16`, `sqrt_three_not_mem_adjoin_qktMu32`,
  `finrank_qktField_qktMu16`, `finrank_qktField_qktMu32`: exact extension degrees `[K : ℚ] = 16`
  for `κ = 3π / 2` (`m = 16`) and `[K : ℚ] = 32` for `κ = 3π / 4` (`m = 32`).

## Source correspondence

* `main.tex` lines 278–303 (Subsection 3.1) and lines 420–424 (Appendix A.4). See
  `README.md#formalization-notes` for details of recorded manuscript discrepancies.
-/

public section

noncomputable section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2508_09933

/-! ### Spin-3/2 QKT Operators, Determinants, and Unitarity -/

section SpinThreeHalfOperators

/-- Real matrix-entry magnitude `1 / (2 * √2)` in the spin-`3/2` QKT `y`-rotation matrix. -/
def qktA : ℂ := ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)

theorem qktA_def : qktA = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by rfl

/-- Real matrix-entry magnitude `√3 / (2 * √2)` in the spin-`3/2` QKT `y`-rotation matrix. -/
def qktB : ℂ := ((Real.sqrt 3 / (2 * Real.sqrt 2) : ℝ) : ℂ)

theorem qktB_def : qktB = ((Real.sqrt 3 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by rfl

/-- Identity `a ^ 2 + b ^ 2 = 1 / 2` for the spin-`3/2` Wigner rotation magnitudes. -/
theorem qktA_sq_add_qktB_sq : qktA ^ 2 + qktB ^ 2 = 1 / 2 := by
  have hreal : (1 / (2 * Real.sqrt 2) : ℝ) ^ 2 + (Real.sqrt 3 / (2 * Real.sqrt 2) : ℝ) ^ 2 =
      1 / 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp
    nlinarith [hsq2, hsq3]
  rw [qktA_def, qktB_def, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hreal]
  norm_num

/-- The `4 × 4` spin-`3/2` `y`-rotation matrix `U_α` at angle `α = π / 2`. -/
def qktAlpha : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![qktA, -qktB, qktB, -qktA],
      ![qktB, -qktA, -qktA, qktB],
      ![qktB, qktA, -qktA, -qktB],
      ![qktA, qktB, qktB, qktA]]

theorem qktAlpha_def :
    qktAlpha = Matrix.of
      ![![qktA, -qktB, qktB, -qktA],
        ![qktB, -qktA, -qktA, qktB],
        ![qktB, qktA, -qktA, -qktB],
        ![qktA, qktB, qktB, qktA]] := by rfl

/-- The diagonal `z`-twist operator `U_κ = diag(μ^9, μ, μ, μ^9)` for spin `3/2`. -/
def qktKappa (μ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![μ ^ 9, μ, μ, μ ^ 9]

theorem qktKappa_def (μ : ℂ) :
    qktKappa μ = Matrix.diagonal ![μ ^ 9, μ, μ, μ ^ 9] := by rfl

/-- The spin-`3/2` QKT Floquet unitary `U = U_κ * U_α` at `α = π / 2`. -/
def qktUnitary (μ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  qktKappa μ * qktAlpha

theorem qktUnitary_def (μ : ℂ) :
    qktUnitary μ = qktKappa μ * qktAlpha := by rfl

/-- Algebraic determinant identity `det(U_α) = 4 * (a ^ 2 + b ^ 2) ^ 2`. -/
theorem det_qktAlpha_eq : qktAlpha.det = 4 * (qktA ^ 2 + qktB ^ 2) ^ 2 := by
  rw [qktAlpha_def, Matrix.det_fin_four]
  simp [Matrix.of_apply]
  ring

/-- `det(U_α) = 1`. -/
theorem det_qktAlpha : qktAlpha.det = 1 := by
  rw [det_qktAlpha_eq, qktA_sq_add_qktB_sq]
  norm_num

/-- `U_α` belongs to the special unitary group `SU(4)`. -/
theorem qktAlpha_mem_specialUnitaryGroup :
    qktAlpha ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, det_qktAlpha⟩
  have hstarA : starRingEnd ℂ qktA = qktA := by rw [qktA_def]; exact Complex.conj_ofReal _
  have hstarB : starRingEnd ℂ qktB = qktB := by rw [qktB_def]; exact Complex.conj_ofReal _
  have hsum : qktA ^ 2 + qktB ^ 2 = 1 / 2 := qktA_sq_add_qktB_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qktAlpha_def, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply, hstarA, hstarB] <;>
    ring_nf <;>
    linear_combination 2 * hsum

private def wignerCoeff3 (i' i : Fin 4) : ℚ :=
  ∑ s ∈ Finset.Icc (i'.val - i.val) (min (3 - i.val) i'.val),
    ((-1 : ℚ) ^ (i.val + s - i'.val)) /
      ((Nat.factorial (3 - i.val - s) * Nat.factorial s *
        Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℚ)

private def signMat3 : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, 1, 1, 1]]

private def radMat3 : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![![1, 3, 3, 1], ![3, 1, 1, 3], ![3, 1, 1, 3], ![1, 3, 3, 1]]

private lemma wignerSmallD3_rad_and_sign (i' i : Fin 4) :
    (wignerEta 3 i' i : ℚ) * (wignerCoeff3 i' i) ^ 2 = radMat3 i' i ∧
      0 < signMat3 i' i * wignerCoeff3 i' i := by
  have hsum : ∀ a b : ℕ, b ≤ 3 → ∀ g : ℕ → ℚ,
      ∑ s ∈ Finset.Icc a b, g s =
        ∑ s ∈ Finset.range 4, if a ≤ s ∧ s ≤ b then g s else 0 := by
    intro a b _ g
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [wignerEta_def, wignerCoeff3, hsum _ _ ((min_le_right _ _).trans (Nat.lt_succ_iff.mp i'.isLt))]
  fin_cases i' <;> fin_cases i <;>
    simp [signMat3, radMat3, Finset.sum_range_succ] <;>
    norm_num [Nat.factorial]

private lemma wignerSmallDMatrix_three_pi_div_two_eq (i' i : Fin 4) :
    wignerSmallDMatrix 3 (Real.pi / 2) i' i =
      Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ) * (1 / (2 * Real.sqrt 2)) := by
  have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hcs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff two_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcube : (1 / Real.sqrt 2) ^ 3 = 1 / (2 * Real.sqrt 2) := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    field_simp; nlinarith [hsq2]
  rw [wignerSmallDMatrix_apply, wignerSmallDEntry_def, harg, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hcs]
  simp only [wignerCoeff3, Rat.cast_sum]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hle3 : i.val ≤ 3 := Nat.lt_succ_iff.mp i.isLt
  have hpow : (1 / Real.sqrt 2) ^ (3 - i.val + i'.val - 2 * s) *
      (1 / Real.sqrt 2) ^ (i.val + 2 * s - i'.val) = 1 / (2 * Real.sqrt 2) := by
    rw [← pow_add, show (3 - i.val + i'.val - 2 * s) + (i.val + 2 * s - i'.val) = 3 by omega,
      hcube]
  have hq : ((((-1 : ℚ) ^ (i.val + s - i'.val)) /
      ((Nat.factorial (3 - i.val - s) * Nat.factorial s *
        Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℚ) : ℚ) : ℝ) =
      (-1 : ℝ) ^ (i.val + s - i'.val) /
        ((Nat.factorial (3 - i.val - s) * Nat.factorial s *
          Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hq]
  calc Real.sqrt (wignerEta 3 i' i) *
        (((-1 : ℝ) ^ (i.val + s - i'.val) * (1 / Real.sqrt 2) ^ (3 - i.val + i'.val - 2 * s) *
            (1 / Real.sqrt 2) ^ (i.val + 2 * s - i'.val)) /
          ((Nat.factorial (3 - i.val - s) * Nat.factorial s *
            Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ))
      = Real.sqrt (wignerEta 3 i' i) * (((-1 : ℝ) ^ (i.val + s - i'.val) /
          ((Nat.factorial (3 - i.val - s) * Nat.factorial s *
            Nat.factorial (i.val + s - i'.val) * Nat.factorial (i'.val - s) : ℕ) : ℝ)) *
          ((1 / Real.sqrt 2) ^ (3 - i.val + i'.val - 2 * s) *
            (1 / Real.sqrt 2) ^ (i.val + 2 * s - i'.val))) := by ring
    _ = _ := by rw [hpow]

/-- `U_α` equals the complexified Wigner small-`d` matrix `d^{3/2}(π / 2)` entrywise. -/
theorem qktAlpha_eq_wignerSmallD :
    qktAlpha = (wignerSmallDMatrix 3 (Real.pi / 2)).map Complex.ofReal := by
  have hsign_sq : ∀ i' i : Fin 4, signMat3 i' i ^ 2 = 1 := fun i' i ↦ by
    fin_cases i' <;> fin_cases i <;> simp [signMat3]
  ext i' i
  simp only [Matrix.map_apply]
  obtain ⟨hrad, hpos⟩ := wignerSmallD3_rad_and_sign i' i
  have hposR : 0 < (signMat3 i' i : ℝ) * (wignerCoeff3 i' i : ℝ) := by exact_mod_cast hpos
  have hprod_nonneg :
      0 ≤ (signMat3 i' i : ℝ) * (Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ)) := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (wignerEta 3 i' i)) hposR.le]
  have hs2 : (signMat3 i' i : ℝ) ^ 2 = 1 := by exact_mod_cast hsign_sq i' i
  have hr2 : (Real.sqrt (wignerEta 3 i' i)) ^ 2 = (wignerEta 3 i' i : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hradR : (wignerEta 3 i' i : ℝ) * (wignerCoeff3 i' i : ℝ) ^ 2 = (radMat3 i' i : ℝ) := by
    exact_mod_cast hrad
  have hsqrt_eq :
      (signMat3 i' i : ℝ) * (Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ)) =
        Real.sqrt (radMat3 i' i : ℝ) := by
    rw [← Real.sqrt_sq hprod_nonneg]
    congr 1
    calc ((signMat3 i' i : ℝ) *
          (Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ))) ^ 2
        = (signMat3 i' i : ℝ) ^ 2 *
            ((Real.sqrt (wignerEta 3 i' i)) ^ 2 * (wignerCoeff3 i' i : ℝ) ^ 2) := by ring
      _ = (radMat3 i' i : ℝ) := by rw [hs2, hr2, one_mul, hradR]
  have hcoeff_eq : Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ) =
      (signMat3 i' i : ℝ) * Real.sqrt (radMat3 i' i : ℝ) := by
    calc Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ)
        = (signMat3 i' i : ℝ) * ((signMat3 i' i : ℝ) *
            (Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ))) := by
          linear_combination -(Real.sqrt (wignerEta 3 i' i) * (wignerCoeff3 i' i : ℝ)) * hs2
      _ = (signMat3 i' i : ℝ) * Real.sqrt (radMat3 i' i : ℝ) := by rw [hsqrt_eq]
  rw [wignerSmallDMatrix_three_pi_div_two_eq, hcoeff_eq]
  fin_cases i' <;> fin_cases i <;>
    simp [qktAlpha_def, qktA_def, qktB_def, signMat3, radMat3, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_div] <;>
    ring

/-- Counterexample for `main.tex:423`: for half-integer spin `j = 3/2`, the Wigner small-`d`
entry `d^{3/2}_{3/2, 3/2}(π / 2) = 1 / (2 * √2)` is not of the form `√η * q` with `q : ℚ`. -/
theorem wignerSmallDMatrix_three_zero_zero_not_sqrt_eta_mul_rat :
    ¬ ∃ q : ℚ,
      wignerSmallDMatrix 3 (Real.pi / 2) 0 0 = Real.sqrt (wignerEta 3 0 0) * (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hd : wignerSmallDMatrix 3 (Real.pi / 2) 0 0 = 1 / (2 * Real.sqrt 2) :=
    wignerSmallDErratumEntry_three_zero_zero_pi_div_two.2.1
  have heta : wignerEta 3 0 0 = 36 := by rw [wignerEta_def]; decide
  have hsqrt36 : Real.sqrt (wignerEta 3 0 0) = 6 := by
    rw [heta, show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hd, hsqrt36] at hq
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
  have hsqrt2 : Real.sqrt 2 = (((1 / (12 * q) : ℚ) : ℝ)) := by
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    push_cast; field_simp at hq ⊢; linarith
  exact irrational_sqrt_two ⟨1 / (12 * q), hsqrt2.symm⟩

private lemma diagonal_mem_unitaryGroup {d : ℕ} {v : Fin d → ℂ} (hv : ∀ i, v i ∈ unitary ℂ) :
    Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (Matrix.diagonal v) = Matrix.diagonal (star ∘ v) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [Matrix.star_apply]
    · simp [Matrix.star_apply, hab, eq_comm]
  rw [hstar, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.one_apply_eq]
    exact (Unitary.mem_iff.mp (hv i)).2
  · simp [hij]

/-- `U_κ(μ)` is unitary whenever `μ ∈ unitary ℂ`. -/
theorem qktKappa_mem_unitaryGroup {μ : ℂ} (hμ : μ ∈ unitary ℂ) :
    qktKappa μ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [qktKappa_def]
  refine diagonal_mem_unitaryGroup fun i ↦ ?_
  fin_cases i <;> first | exact hμ | exact Submonoid.pow_mem _ hμ 9

/-- The spin-`3/2` QKT Floquet operator `U(μ)` is unitary whenever `μ ∈ unitary ℂ`. -/
theorem qktUnitary_mem_unitaryGroup {μ : ℂ} (hμ : μ ∈ unitary ℂ) :
    qktUnitary μ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [qktUnitary_def]
  exact Submonoid.mul_mem _ (qktKappa_mem_unitaryGroup hμ)
    (Matrix.specialUnitaryGroup_le_unitaryGroup qktAlpha_mem_specialUnitaryGroup)

/-- `det(U(μ)) = μ ^ 20`. -/
theorem det_qktUnitary {μ : ℂ} : (qktUnitary μ).det = μ ^ 20 := by
  rw [qktUnitary_def, Matrix.det_mul, qktKappa_def, Matrix.det_diagonal, det_qktAlpha, mul_one]
  simp [Fin.prod_univ_four]; ring

end SpinThreeHalfOperators

/-! ### Characteristic Polynomial of the Spin-3/2 QKT Unitary -/

section CharacteristicPolynomial

private lemma qktUnitary_eq_matrix (μ : ℂ) :
    qktUnitary μ = Matrix.of
      ![![qktA * μ ^ 9, -qktB * μ ^ 9, qktB * μ ^ 9, -qktA * μ ^ 9],
        ![qktB * μ, -qktA * μ, -qktA * μ, qktB * μ],
        ![qktB * μ, qktA * μ, -qktA * μ, -qktB * μ],
        ![qktA * μ ^ 9, qktB * μ ^ 9, qktB * μ ^ 9, qktA * μ ^ 9]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qktUnitary_def, qktKappa_def, qktAlpha_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- Explicit characteristic polynomial of `U(μ)` before substituting `a^2 + b^2 = 1/2`. -/
theorem charpoly_qktUnitary_eq_288 (μ : ℂ) :
    (qktUnitary μ).charpoly =
      Polynomial.C (4 * μ ^ 20 * (qktA ^ 2 + qktB ^ 2) ^ 2) +
        Polynomial.C (4 * qktA * (μ ^ 8 - 1) * μ ^ 11 * (qktA ^ 2 + qktB ^ 2)) * Polynomial.X +
        Polynomial.C (2 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (2 * qktA * (μ ^ 8 - 1) * μ) * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
  rw [qktUnitary_eq_matrix μ, Matrix.charpoly, Matrix.det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue]
  norm_num; simp only [map_ofNat]; ring

/-- Simplified characteristic polynomial of `U(μ)` after substituting `a^2 + b^2 = 1/2`. -/
theorem charpoly_qktUnitary_eq_292 (μ : ℂ) :
    (qktUnitary μ).charpoly =
      Polynomial.C (μ ^ 20) +
        Polynomial.C (2 * qktA * (μ ^ 8 - 1) * μ ^ 11) * Polynomial.X +
        Polynomial.C (2 * qktA ^ 2 * (μ ^ 8 - 1) ^ 2 * μ ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (2 * qktA * (μ ^ 8 - 1) * μ) * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
  rw [charpoly_qktUnitary_eq_288 μ, qktA_sq_add_qktB_sq]
  rw [show (4 : ℂ) * μ ^ 20 * (1 / 2) ^ 2 = μ ^ 20 by ring,
    show 4 * qktA * (μ ^ 8 - 1) * μ ^ 11 * (1 / 2) = 2 * qktA * (μ ^ 8 - 1) * μ ^ 11 by ring]

end CharacteristicPolynomial

/-! ### Parameter Field `K = ℚ(√2, √3, μ)` and Rational Angles `κ = (p/q)π` -/

section ParameterField

/-- The field `K = ℚ(√2, √3, μ)` generated by the entries of `qktUnitary μ`. -/
def qktField (μ : ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({(Real.sqrt 2 : ℂ), (Real.sqrt 3 : ℂ), μ})

theorem qktField_def (μ : ℂ) :
    qktField μ = IntermediateField.adjoin ℚ ({(Real.sqrt 2 : ℂ), (Real.sqrt 3 : ℂ), μ}) := by
  rfl

private lemma qktA_mem_qktField (μ : ℂ) : qktA ∈ qktField μ := by
  rw [qktA_def, qktField_def]
  have h2 : (Real.sqrt 2 : ℂ) ∈ IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ), ↑√3, μ} :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  push_cast; exact div_mem (one_mem _) (mul_mem (ofNat_mem _ 2) h2)

private lemma qktB_mem_qktField (μ : ℂ) : qktB ∈ qktField μ := by
  rw [qktB_def, qktField_def]
  have h2 : (Real.sqrt 2 : ℂ) ∈ IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ), ↑√3, μ} :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  have h3 : (Real.sqrt 3 : ℂ) ∈ IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ), ↑√3, μ} :=
    IntermediateField.subset_adjoin ℚ _ (by simp)
  push_cast; exact div_mem h3 (mul_mem (ofNat_mem _ 2) h2)

/-- `K = ℚ(a, b, μ)` coincides with `ℚ(√2, √3, μ)` (`main.tex:294`). -/
theorem qktField_eq_adjoin_qktA_qktB_mu (μ : ℂ) :
    qktField μ = IntermediateField.adjoin ℚ ({qktA, qktB, μ} : Set ℂ) := by
  refine le_antisymm ?_ ?_
  · rw [qktField_def, IntermediateField.adjoin_le_iff]
    intro x hx
    have hA : qktA ∈ IntermediateField.adjoin ℚ ({qktA, qktB, μ} : Set ℂ) :=
      IntermediateField.subset_adjoin ℚ _ (by simp)
    have hB : qktB ∈ IntermediateField.adjoin ℚ ({qktA, qktB, μ} : Set ℂ) :=
      IntermediateField.subset_adjoin ℚ _ (by simp)
    have hμ : μ ∈ IntermediateField.adjoin ℚ ({qktA, qktB, μ} : Set ℂ) :=
      IntermediateField.subset_adjoin ℚ _ (by simp)
    have h2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2_eq : (Real.sqrt 2 : ℂ) = (2 * qktA)⁻¹ := by
      rw [qktA_def]; push_cast; field_simp [h2_ne]
    have h3_eq : (Real.sqrt 3 : ℂ) = qktB / qktA := by
      rw [qktA_def, qktB_def]; push_cast; field_simp [h2_ne]
    rcases hx with rfl | rfl | h
    · rw [h2_eq]; exact inv_mem (mul_mem (ofNat_mem _ 2) hA)
    · rw [h3_eq]; exact div_mem hB hA
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact hμ
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl | h
    · exact qktA_mem_qktField μ
    · exact qktB_mem_qktField μ
    · rw [Set.mem_singleton_iff] at h; rw [h, qktField_def]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)

/-- Every entry of `qktUnitary μ` lies in `qktField μ`. -/
theorem qktUnitary_hasEntriesIn (μ : ℂ) : HasEntriesIn (qktField μ) (qktUnitary μ) := by
  rw [hasEntriesIn_iff]
  have hμ : μ ∈ qktField μ := by
    rw [qktField_def]
    exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have hA := qktA_mem_qktField μ
  have hB := qktB_mem_qktField μ
  have hAlpha : ∀ i j, qktAlpha i j ∈ qktField μ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [qktAlpha_def, hA, hB]
  have hKappa : ∀ i j, qktKappa μ i j ∈ qktField μ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [qktKappa_def, zero_mem, pow_mem, hμ]
  intro i j
  rw [qktUnitary_def, Matrix.mul_apply]
  exact sum_mem fun k _ ↦ mul_mem (hKappa i k) (hAlpha k j)

/-- For `κ = (p / q) * π` with `0 < q` and `gcd(|p|, q) = 1`, `μ = exp(-i * κ / 12)` is a
primitive `m`-th root of unity for `m = 24 * q / gcd(24, |p|)`. -/
theorem isPrimitiveRoot_qktMu_of_rat (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) :
    IsPrimitiveRoot (Complex.exp (-(((p : ℝ) / q) * Real.pi / 12) * Complex.I))
      (24 * q / Nat.gcd 24 p.natAbs) := by
  let g : ℕ := Nat.gcd 24 p.natAbs
  let m : ℕ := 24 * q / g
  have hg_dvd_24 : g ∣ 24 := Nat.gcd_dvd_left 24 p.natAbs
  have hg_dvd_p : g ∣ p.natAbs := Nat.gcd_dvd_right 24 p.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
  have hm_eq : m = (24 / g) * q :=
    Nat.div_eq_of_eq_mul_right hg_pos (by rw [← mul_assoc, Nat.mul_div_cancel' hg_dvd_24])
  have hm_pos : 0 < m :=
    hm_eq ▸ Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by decide) hg_dvd_24) hg_pos) hq
  have hg_mul_m : g * m = 24 * q := Nat.mul_div_cancel' (hg_dvd_24.mul_right q)
  let p' : ℤ := -(p / (g : ℤ))
  have hg_mul_p' : (g : ℤ) * p' = -p := by
    dsimp [p']; rw [mul_neg, Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hg_dvd_p)]
  have hp'_natAbs : p'.natAbs = p.natAbs / g := by
    have hmul : g * p'.natAbs = p.natAbs := by
      rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, hg_mul_p', Int.natAbs_neg]
    exact (Nat.div_eq_of_eq_mul_right hg_pos hmul.symm).symm
  have hcop1 : Nat.Coprime p'.natAbs (24 / g) :=
    hp'_natAbs ▸ (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hcop2 : Nat.Coprime p'.natAbs q :=
    hp'_natAbs ▸ hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_p)
  have hcop_int : IsCoprime p' (m : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hm_eq]
    exact hcop1.mul_right hcop2
  have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime p' m hm_pos.ne' hcop_int
  have harg : 2 * Real.pi * Complex.I * ((p' : ℂ) / (m : ℂ)) =
      -(((p : ℝ) / q) * Real.pi / 12) * Complex.I := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hgmC : (g : ℂ) * (m : ℂ) = 24 * (q : ℂ) := by exact_mod_cast hg_mul_m
    have hgpC : (g : ℂ) * (p' : ℂ) = -(p : ℂ) := by exact_mod_cast hg_mul_p'
    have hzero : 2 * (p' : ℂ) * 12 * (q : ℂ) + (p : ℂ) * (m : ℂ) = 0 := by
      apply mul_left_cancel₀ hg0; linear_combination (24 * (q : ℂ)) * hgpC + (p : ℂ) * hgmC
    have hfrac : 2 * ((p' : ℂ) / (m : ℂ)) = -((p : ℂ) / (q : ℂ)) / 12 := by
      field_simp; linear_combination hzero
    push_cast
    calc 2 * (Real.pi : ℂ) * Complex.I * ((p' : ℂ) / (m : ℂ))
        = (Real.pi : ℂ) * Complex.I * (2 * ((p' : ℂ) / (m : ℂ))) := by ring
      _ = -(((p : ℂ) / (q : ℂ)) * (Real.pi : ℂ) / 12) * Complex.I := by rw [hfrac]; ring
  rwa [harg] at hprim

private lemma finrank_restrictScalars_eq {K : IntermediateField ℚ ℂ}
    (L : IntermediateField K ℂ) :
    Module.finrank ℚ (L.restrictScalars ℚ) = Module.finrank ℚ L := by
  let e : (L.restrictScalars ℚ) ≃ₗ[ℚ] L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

private lemma finrank_adjoin_sq_nat (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {x : ℂ} {n : ℕ} (hx2 : x ^ 2 = (n : ℂ)) :
    let F' : IntermediateField ℚ ℂ := (F⟮x⟯).restrictScalars ℚ
    (Module.finrank F F⟮x⟯ = 1 ∨ Module.finrank F F⟮x⟯ = 2) ∧
      Module.finrank ℚ F' = Module.finrank F F⟮x⟯ * Module.finrank ℚ F := by
  intro F'
  let poly : F[X] := Polynomial.X ^ 2 - Polynomial.C (n : F)
  have hx_root : Polynomial.aeval x poly = 0 := by simp [poly, hx2]
  have hint : IsIntegral F x := ⟨poly, Polynomial.monic_X_pow_sub_C _ (by decide), hx_root⟩
  have hfin : Module.finrank F F⟮x⟯ = (minpoly F x).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hpos : 0 < (minpoly F x).natDegree := (minpoly.irreducible hint).natDegree_pos
  have hle : (minpoly F x).natDegree ≤ poly.natDegree := Polynomial.natDegree_le_of_dvd
    (minpoly.dvd F x hx_root) (Polynomial.monic_X_pow_sub_C _ (by decide)).ne_zero
  have hdeg : poly.natDegree = 2 := by
    simpa [poly] using Polynomial.natDegree_X_pow_sub_C (R := F) (n := 2) (a := (n : F))
  have hcases : (minpoly F x).natDegree = 1 ∨ (minpoly F x).natDegree = 2 := by omega
  refine ⟨hfin ▸ hcases, ?_⟩
  rw [show Module.finrank ℚ F' = Module.finrank ℚ F⟮x⟯ from finrank_restrictScalars_eq F⟮x⟯,
    ← Module.finrank_mul_finrank ℚ F F⟮x⟯, mul_comm]

private lemma qktField_eq_tower (μ : ℂ) :
    let F₀ : IntermediateField ℚ ℂ := ℚ⟮μ⟯
    let F₁ : IntermediateField ℚ ℂ := (F₀⟮(Real.sqrt 2 : ℂ)⟯).restrictScalars ℚ
    let F₂ : IntermediateField ℚ ℂ := (F₁⟮(Real.sqrt 3 : ℂ)⟯).restrictScalars ℚ
    qktField μ = F₂ := by
  intro F₀ F₁ F₂
  have h01 : F₀ ≤ F₁ := fun y hy ↦ F₀⟮(Real.sqrt 2 : ℂ)⟯.algebraMap_mem ⟨y, hy⟩
  have h12 : F₁ ≤ F₂ := fun y hy ↦ F₁⟮(Real.sqrt 3 : ℂ)⟯.algebraMap_mem ⟨y, hy⟩
  refine le_antisymm ?_ ?_
  · rw [qktField_def, IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl | h
    · exact h12 (IntermediateField.mem_adjoin_simple_self F₀ (Real.sqrt 2 : ℂ))
    · exact IntermediateField.mem_adjoin_simple_self F₁ (Real.sqrt 3 : ℂ)
    · rw [Set.mem_singleton_iff] at h; rw [h]
      exact h12 (h01 (IntermediateField.mem_adjoin_simple_self ℚ μ))
  · have h0K : F₀ ≤ qktField μ := by
      rw [IntermediateField.adjoin_simple_le_iff, qktField_def]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
    have h1K : F₁ ≤ qktField μ := by
      refine (IntermediateField.le_extendScalars_iff h0K F₀⟮(Real.sqrt 2 : ℂ)⟯).mp ?_
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, qktField_def]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
    refine (IntermediateField.le_extendScalars_iff h1K F₁⟮(Real.sqrt 3 : ℂ)⟯).mp ?_
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, qktField_def]
    exact IntermediateField.subset_adjoin ℚ _ (by simp)

/-- For any primitive `m`-th root of unity `μ` (`0 < m`), `[K : ℚ] = l * φ(m)` with
`l ∈ {1, 2, 4}`. -/
theorem finrank_qktField_of_isPrimitiveRoot {μ : ℂ} {m : ℕ} (hm : 0 < m)
    (hμ : IsPrimitiveRoot μ m) :
    ∃ l : ℕ, (l = 1 ∨ l = 2 ∨ l = 4) ∧ Module.finrank ℚ (qktField μ) = l * m.totient := by
  let F₀ : IntermediateField ℚ ℂ := ℚ⟮μ⟯
  let F₁ : IntermediateField ℚ ℂ := (F₀⟮(Real.sqrt 2 : ℂ)⟯).restrictScalars ℚ
  have hintμ : IsIntegral ℚ μ :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [hμ.pow_eq_one]⟩
  have hfin0 : FiniteDimensional ℚ F₀ := IntermediateField.adjoin.finiteDimensional hintμ
  have hdim0 : Module.finrank ℚ F₀ = m.totient := cyclotomic_field_finrank_eq_totient hm hμ
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℕ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = (3 : ℕ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨hd1, hmul1⟩ := finrank_adjoin_sq_nat F₀ hsq2
  have hfin1 : FiniteDimensional ℚ F₁ := by
    have hpos1 : 0 < Module.finrank ℚ F₁ := by
      change 0 < Module.finrank ℚ ↥((F₀⟮(Real.sqrt 2 : ℂ)⟯).restrictScalars ℚ)
      rw [hmul1, hdim0]; rcases hd1 with h | h <;> rw [h] <;> positivity [Nat.totient_pos.mpr hm]
    exact Module.finite_of_finrank_pos hpos1
  obtain ⟨hd2, hmul2⟩ := finrank_adjoin_sq_nat F₁ hsq3
  let d₁ : ℕ := Module.finrank F₀ F₀⟮(Real.sqrt 2 : ℂ)⟯
  let d₂ : ℕ := Module.finrank F₁ F₁⟮(Real.sqrt 3 : ℂ)⟯
  refine ⟨d₂ * d₁, ?_, ?_⟩
  · dsimp only [d₁, d₂]
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rw [h1, h2] <;> decide
  · rw [qktField_eq_tower μ]
    change Module.finrank ℚ ↥((F₁⟮(Real.sqrt 3 : ℂ)⟯).restrictScalars ℚ) = d₂ * d₁ * m.totient
    rw [hmul2]
    change d₂ * Module.finrank ℚ ↥((F₀⟮(Real.sqrt 2 : ℂ)⟯).restrictScalars ℚ) = d₂ * d₁ * m.totient
    rw [hmul1, hdim0, mul_assoc]

/-- For rational `κ = (p / q) * π` with `0 < q` and `gcd(|p|, q) = 1`, any minimal quasi-period `n`
of the spin-`3/2` QKT unitary satisfies `φ(n) ∣ 24 * l * φ(24 * q / gcd(24, |p|))` for some
`l ∈ {1, 2, 4}`. -/
theorem qktUnitary_rat_period_dvd (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) {n : ℕ}
    (hn : HasQuasiPeriod
      (qktUnitary (Complex.exp (-(((p : ℝ) / q) * Real.pi / 12) * Complex.I))) n) :
    ∃ l : ℕ, (l = 1 ∨ l = 2 ∨ l = 4) ∧
      n.totient ∣ 24 * l * (24 * q / Nat.gcd 24 p.natAbs).totient := by
  let μ : ℂ := Complex.exp (-(((p : ℝ) / q) * Real.pi / 12) * Complex.I)
  let m : ℕ := 24 * q / Nat.gcd 24 p.natAbs
  have hm_pos : 0 < m := Nat.div_pos
    ((Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 24 p.natAbs)).trans
      (Nat.le_mul_of_pos_right 24 hq))
    (Nat.gcd_pos_of_pos_left _ (by decide))
  have hprim : IsPrimitiveRoot μ m := isPrimitiveRoot_qktMu_of_rat p hq hcop
  have hU_u : qktUnitary μ ∈ Matrix.unitaryGroup (Fin 4) ℂ := qktUnitary_mem_unitaryGroup
    (mem_unitary_complex_iff_exists_exp.mpr ⟨-(((p : ℝ) / q) * Real.pi / 12), by push_cast; rfl⟩)
  have hU_ent : HasEntriesIn (qktField μ) (qktUnitary μ) := qktUnitary_hasEntriesIn μ
  obtain ⟨l, hl, hdim⟩ := finrank_qktField_of_isPrimitiveRoot hm_pos hprim
  have hfin : FiniteDimensional ℚ (qktField μ) := by
    have hpos : 0 < Module.finrank ℚ (qktField μ) := by
      rw [hdim]; rcases hl with rfl | rfl | rfl <;> positivity [Nat.totient_pos.mpr hm_pos]
    exact Module.finite_of_finrank_pos hpos
  have hdvd := totient_period_dvd_factorial_mul_finrank (qktField μ) hU_u hU_ent hn
  rw [hdim, show (4 : ℕ).factorial = 24 by decide, ← mul_assoc] at hdvd
  exact ⟨l, hl, hdvd⟩

end ParameterField

/-! ### Exact Field Degrees for `κ = 3π / 2` (`m = 16`) and `κ = 3π / 4` (`m = 32`) -/

section ExactFieldDegrees

/-- Twist parameter `μ = exp(-i * π / 8)` corresponding to `κ = 3π / 2` (`m = 16`). -/
def qktMu16 : ℂ := Complex.exp (-(Real.pi / 8) * Complex.I)

theorem qktMu16_def : qktMu16 = Complex.exp (-(Real.pi / 8) * Complex.I) := by rfl

/-- Twist parameter `μ = exp(-i * π / 16)` corresponding to `κ = 3π / 4` (`m = 32`). -/
def qktMu32 : ℂ := Complex.exp (-(Real.pi / 16) * Complex.I)

theorem qktMu32_def : qktMu32 = Complex.exp (-(Real.pi / 16) * Complex.I) := by rfl

/-- `qktMu16` is a primitive `16`-th root of unity. -/
theorem isPrimitiveRoot_qktMu16 : IsPrimitiveRoot qktMu16 16 := by
  have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime (-1) 16 (by decide) (by decide)
  have harg : 2 * Real.pi * Complex.I * (((-1 : ℤ) : ℂ) / ((16 : ℕ) : ℂ)) =
      -(Real.pi / 8) * Complex.I := by push_cast; ring
  rwa [harg, ← qktMu16_def] at hprim

/-- `qktMu32` is a primitive `32`-th root of unity. -/
theorem isPrimitiveRoot_qktMu32 : IsPrimitiveRoot qktMu32 32 := by
  have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime (-1) 32 (by decide) (by decide)
  have harg : 2 * Real.pi * Complex.I * (((-1 : ℤ) : ℂ) / ((32 : ℕ) : ℂ)) =
      -(Real.pi / 16) * Complex.I := by push_cast; ring
  rwa [harg, ← qktMu32_def] at hprim

/-- `√2` lies in `ℚ(qktMu16)` via `qktMu16 ^ 2 + (qktMu16 ^ 2)⁻¹ = √2`. -/
theorem sqrt_two_mem_adjoin_qktMu16 : (Real.sqrt 2 : ℂ) ∈ IntermediateField.adjoin ℚ {qktMu16} := by
  have hsq : qktMu16 ^ 2 = Complex.exp (-(Real.pi / 4) * Complex.I) := by
    rw [qktMu16_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hinv : (qktMu16 ^ 2)⁻¹ = Complex.exp ((Real.pi / 4) * Complex.I) := by
    rw [hsq, ← Complex.exp_neg]; congr 1; ring
  have hsum : qktMu16 ^ 2 + (qktMu16 ^ 2)⁻¹ = (Real.sqrt 2 : ℂ) := by
    have hneg : -(Real.pi / 4 : ℂ) * Complex.I = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hpos : (Real.pi / 4 : ℂ) * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hinv, hsq, hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four]
    push_cast; ring
  rw [← hsum]
  have hmem := IntermediateField.mem_adjoin_simple_self ℚ qktMu16
  exact add_mem (pow_mem hmem 2) (inv_mem (pow_mem hmem 2))

/-- `√2` lies in `ℚ(qktMu32)` since `qktMu16 = qktMu32 ^ 2`. -/
theorem sqrt_two_mem_adjoin_qktMu32 : (Real.sqrt 2 : ℂ) ∈ IntermediateField.adjoin ℚ {qktMu32} := by
  have hrel : qktMu16 = qktMu32 ^ 2 := by
    rw [qktMu16_def, qktMu32_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsub : IntermediateField.adjoin ℚ ({qktMu16} : Set ℂ) ≤
      IntermediateField.adjoin ℚ ({qktMu32} : Set ℂ) := by
    rw [IntermediateField.adjoin_simple_le_iff, hrel]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ qktMu32) 2
  exact hsub sqrt_two_mem_adjoin_qktMu16

private lemma zmod_sq_ne_three {p : ℕ} (hp_prime : p.Prime) (hp : 2 ∣ p - 1)
    (h3 : (3 : ZMod p) ≠ 0) (hpow : (3 : ZMod p) ^ ((p - 1) / 2) ≠ 1) (x : ZMod p) :
    x ^ 2 ≠ 3 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  intro hx
  have hx0 : x ≠ 0 := fun h0 ↦ h3 (by simpa [h0] using hx.symm)
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  rw [(Nat.mul_div_cancel' hp).symm, pow_mul, hx] at hflt
  exact hpow hflt

private lemma sqrt_three_not_mem_adjoin_of_zmod {ζ : ℂ} {k p : ℕ} (hk : 0 < k)
    (hprim : IsPrimitiveRoot ζ (2 * k)) (htot : (2 * k).totient = k) (hroot : ζ ^ k + 1 = 0)
    (r : ZMod p) (hr : r ^ k + 1 = 0) (hnsq : ∀ x : ZMod p, x ^ 2 ≠ 3) :
    (Real.sqrt 3 : ℂ) ∉ IntermediateField.adjoin ℚ {ζ} := by
  intro hmem
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let s : K := ⟨(Real.sqrt 3 : ℂ), hmem⟩
  let ζK : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have h2k_pos : 0 < 2 * k := mul_pos two_pos hk
  have : NeZero (2 * k) := ⟨h2k_pos.ne'⟩
  have hζK : IsPrimitiveRoot ζK (2 * k) :=
    (IsPrimitiveRoot.coe_submonoidClass_iff (ζ := ζK)).mp hprim
  have hcyc : IsCyclotomicExtension {2 * k} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2 * k) ℚ ℂ K hprim).mpr rfl
  have hs_sq : s ^ 2 = (3 : K) := by
    apply Subtype.ext; change (Real.sqrt 3 : ℂ) ^ 2 = 3
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs_int : IsIntegral ℤ s :=
    ⟨Polynomial.X ^ 2 - 3, Polynomial.monic_X_pow_sub_C 3 (by decide), by simp [hs_sq]⟩
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζK
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ ({ζK} : Set K))).mp
    hs_int
  have hs_adj : s ∈ Algebra.adjoin ℤ ({ζK} : Set K) := hy ▸ y.2
  rw [← SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hs_adj
  obtain ⟨f, hf⟩ := hs_adj
  change Polynomial.aeval ζK f = s at hf
  have haev_int : Polynomial.aeval ζK (f ^ 2 - 3 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, map_ofNat]; rw [hf, hs_sq, sub_self]
  have haev_rat : Polynomial.aeval ζK ((f ^ 2 - 3 : ℤ[X]).map (algebraMap ℤ ℚ)) = 0 := by
    have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := RingHom.ext_int _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, haev_int]
  have hmin_eq : minpoly ℚ ζK = (Polynomial.X ^ k + 1 : ℚ[X]) := by
    have hX_monic : (Polynomial.X ^ k + 1 : ℚ[X]).Monic := Polynomial.monic_X_pow_add_C 1 hk.ne'
    have hX_aev : Polynomial.aeval ζK (Polynomial.X ^ k + 1 : ℚ[X]) = 0 := by
      apply Subtype.ext; simpa [ζK] using hroot
    have hint_ζK : IsIntegral ℚ ζK :=
      ⟨Polynomial.X ^ (2 * k) - 1, Polynomial.monic_X_pow_sub_C 1 h2k_pos.ne',
        by simp [hζK.pow_eq_one]⟩
    have hmin_deg : (minpoly ℚ ζK).natDegree = k := by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat hζK h2k_pos, Polynomial.natDegree_cyclotomic, htot]
    have hX_deg : (Polynomial.X ^ k + 1 : ℚ[X]).natDegree = k := by simp
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_ζK) hX_monic
      (minpoly.dvd ℚ ζK hX_aev) (hmin_deg ▸ hX_deg.le)).symm
  have hdvd_rat : (Polynomial.X ^ k + 1 : ℚ[X]) ∣ (f ^ 2 - 3 : ℤ[X]).map (algebraMap ℤ ℚ) := by
    rw [← hmin_eq]; exact minpoly.dvd ℚ ζK haev_rat
  let P : ℤ[X] := Polynomial.X ^ k + 1
  let Q : ℤ[X] := f ^ 2 - 3
  have hdiv_eq : Q %ₘ P + P * (Q /ₘ P) = Q := Polynomial.modByMonic_add_div Q P
  have hdvd_mod : P.map (algebraMap ℤ ℚ) ∣ (Q %ₘ P).map (algebraMap ℤ ℚ) := by
    have hmap := congrArg (Polynomial.map (algebraMap ℤ ℚ)) hdiv_eq
    simp only [Polynomial.map_add, Polynomial.map_mul] at hmap
    have hrem : (Q %ₘ P).map (algebraMap ℤ ℚ) =
        Q.map (algebraMap ℤ ℚ) - P.map (algebraMap ℤ ℚ) * (Q /ₘ P).map (algebraMap ℤ ℚ) := by
      rw [← hmap]; ring
    rw [hrem, show P.map (algebraMap ℤ ℚ) = (Polynomial.X ^ k + 1 : ℚ[X]) by simp [P]]
    exact dvd_sub hdvd_rat (dvd_mul_right _ _)
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hdeg_mod : ((Q %ₘ P).map (algebraMap ℤ ℚ)).degree < (P.map (algebraMap ℤ ℚ)).degree := by
    rw [Polynomial.degree_map_eq_of_injective hinj, Polynomial.degree_map_eq_of_injective hinj]
    exact Polynomial.degree_modByMonic_lt Q (Polynomial.monic_X_pow_add_C 1 hk.ne')
  have hmod0 : Q %ₘ P = 0 := Polynomial.map_injective (algebraMap ℤ ℚ) hinj
    (by simpa using Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_mod hdeg_mod)
  have hPQ : Q = P * (Q /ₘ P) := by
    calc Q = Q %ₘ P + P * (Q /ₘ P) := hdiv_eq.symm
      _ = P * (Q /ₘ P) := by rw [hmod0, zero_add]
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod p)) r) hPQ
  simp only [Q, P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat,
    Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one] at heval
  rw [hr, zero_mul, sub_eq_zero] at heval
  exact hnsq (Polynomial.eval₂ (Int.castRingHom (ZMod p)) r f) heval

/-- `√3 ∉ ℚ(qktMu16)`, proved via reduction modulo `17` where `3` is a primitive `16`-th root
of unity and a quadratic nonresidue. -/
theorem sqrt_three_not_mem_adjoin_qktMu16 :
    (Real.sqrt 3 : ℂ) ∉ IntermediateField.adjoin ℚ {qktMu16} := by
  have hroot : qktMu16 ^ 8 + 1 = 0 := by
    rw [qktMu16_def, ← Complex.exp_nat_mul]
    rw [show (8 : ℕ) * (-(Real.pi / 8) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  exact sqrt_three_not_mem_adjoin_of_zmod (k := 8) (p := 17) (by decide) isPrimitiveRoot_qktMu16
    (by decide) hroot (3 : ZMod 17) (by decide)
    (zmod_sq_ne_three (by norm_num) (by decide) (by decide) (by decide))

/-- `√3 ∉ ℚ(qktMu32)`, proved via reduction modulo `257` where `242` is a primitive `32`-th root
of unity and `3` is a quadratic nonresidue. -/
theorem sqrt_three_not_mem_adjoin_qktMu32 :
    (Real.sqrt 3 : ℂ) ∉ IntermediateField.adjoin ℚ {qktMu32} := by
  have hroot : qktMu32 ^ 16 + 1 = 0 := by
    rw [qktMu32_def, ← Complex.exp_nat_mul]
    rw [show (16 : ℕ) * (-(Real.pi / 16) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  exact sqrt_three_not_mem_adjoin_of_zmod (k := 16) (p := 257) (by decide) isPrimitiveRoot_qktMu32
    (by decide) hroot (242 : ZMod 257) (by decide)
    (zmod_sq_ne_three (by norm_num) (by decide) (by decide) (by decide))

private lemma finrank_qktField_eq_two_mul_totient {μ : ℂ} {m : ℕ} (hm : 0 < m)
    (hprim : IsPrimitiveRoot μ m) (h2 : (Real.sqrt 2 : ℂ) ∈ IntermediateField.adjoin ℚ {μ})
    (h3 : (Real.sqrt 3 : ℂ) ∉ IntermediateField.adjoin ℚ {μ}) :
    Module.finrank ℚ (qktField μ) = 2 * m.totient := by
  let F₀ : IntermediateField ℚ ℂ := ℚ⟮μ⟯
  let F₁ : IntermediateField ℚ ℂ := (F₀⟮(Real.sqrt 3 : ℂ)⟯).restrictScalars ℚ
  have hK_eq : qktField μ = F₁ := by
    refine le_antisymm ?_ ?_
    · rw [qktField_def, IntermediateField.adjoin_le_iff]
      intro x hx; rcases hx with rfl | rfl | h
      · exact F₀⟮(Real.sqrt 3 : ℂ)⟯.algebraMap_mem ⟨(Real.sqrt 2 : ℂ), h2⟩
      · exact IntermediateField.mem_adjoin_simple_self F₀ (Real.sqrt 3 : ℂ)
      · rw [Set.mem_singleton_iff] at h; rw [h]
        exact F₀⟮(Real.sqrt 3 : ℂ)⟯.algebraMap_mem
          ⟨μ, IntermediateField.mem_adjoin_simple_self ℚ μ⟩
    · have h0K : F₀ ≤ qktField μ := by
        rw [IntermediateField.adjoin_simple_le_iff, qktField_def]
        exact IntermediateField.subset_adjoin ℚ _ (by simp)
      refine (IntermediateField.le_extendScalars_iff h0K F₀⟮(Real.sqrt 3 : ℂ)⟯).mp ?_
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, qktField_def]
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have hintμ : IsIntegral ℚ μ :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [hprim.pow_eq_one]⟩
  have hfin0 : FiniteDimensional ℚ F₀ := IntermediateField.adjoin.finiteDimensional hintμ
  have hdim0 : Module.finrank ℚ F₀ = m.totient := cyclotomic_field_finrank_eq_totient hm hprim
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = (3 : ℕ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨hd, hmul⟩ := finrank_adjoin_sq_nat F₀ hsq3
  have hd2 : Module.finrank F₀ F₀⟮(Real.sqrt 3 : ℂ)⟯ = 2 := by
    rcases hd with h1 | h2'
    · exfalso
      have hmem : (Real.sqrt 3 : ℂ) ∈ (⊥ : IntermediateField F₀ ℂ) :=
        IntermediateField.finrank_eq_one_iff.mp h1 ▸
          IntermediateField.mem_adjoin_simple_self F₀ (Real.sqrt 3 : ℂ)
      rw [IntermediateField.mem_bot] at hmem; obtain ⟨y, hy⟩ := hmem; exact h3 (hy ▸ y.2)
    · exact h2'
  rw [hK_eq]
  change Module.finrank ℚ ↥((F₀⟮(Real.sqrt 3 : ℂ)⟯).restrictScalars ℚ) = 2 * m.totient
  rw [hmul, hd2, hdim0]

/-- For `κ = 3π / 2` (`m = 16`), `[ℚ(√2, √3, μ) : ℚ] = 2 * φ(16) = 16`. -/
theorem finrank_qktField_qktMu16 : Module.finrank ℚ (qktField qktMu16) = 16 := by
  rw [finrank_qktField_eq_two_mul_totient (by decide) isPrimitiveRoot_qktMu16
    sqrt_two_mem_adjoin_qktMu16 sqrt_three_not_mem_adjoin_qktMu16]
  decide

/-- For `κ = 3π / 4` (`m = 32`), `[ℚ(√2, √3, μ) : ℚ] = 2 * φ(32) = 32`. -/
theorem finrank_qktField_qktMu32 : Module.finrank ℚ (qktField qktMu32) = 32 := by
  rw [finrank_qktField_eq_two_mul_totient (by decide) isPrimitiveRoot_qktMu32
    sqrt_two_mem_adjoin_qktMu32 sqrt_three_not_mem_adjoin_qktMu32]
  decide

end ExactFieldDegrees

end Papers.arxiv_2508_09933

end
