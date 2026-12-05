module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11355.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bloch Sphere Representation, Lemma 1 (`lem:perpy`), and Corollary 1 (`cor:perpy`)

Single-qubit Bloch-sphere geometry built directly on `TauCeti.pauli`, single-qubit state
tomography from `{|0⟩, |+⟩, |i⟩}`, and proofs of Lemma 1 (`lem:perpy`) and Corollary 1
(`cor:perpy`) from Section 2.1 of `arXiv:2506.11355`.

## Main definitions

* `blochVec`, `densityOfBloch`, `ketOfBloch`: Bloch-sphere representation of 1-qubit states.
* `orthoUnit3`: explicit unit vector in `ℝ³` orthogonal to two given vectors `r₀, r₁`.
* `balancedBasisFromBloch`: explicit balanced 1-qubit basis for two Bloch vectors.
* `reducedFirstQubit`, `projectFirstQubit`: 1-qubit partial trace and post-measurement slice.

## Main results

* `blochVec_eq_tomography`: reconstructing the Bloch vector from `{|0⟩, |+⟩, |i⟩}` probabilities.
* `exists_balanced_singleQubitBasis` (`lem:perpy`): balanced 1-qubit basis for two mixed states.
* `exists_dtBasis_both_phaseState` (`cor:perpy`): simultaneous phase-state DT basis for two
  `m`-qubit pure states.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Equivalence between `Bool`-indexed and `Fin 2`-indexed 1-qubit matrices -/

/-- Canonical equivalence `Bool ≃ Fin 2` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Reindex a `Bool × Bool` matrix to a `Fin 2 × Fin 2` matrix. -/
def matToFin2 (M : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix boolEquivFinTwo.symm boolEquivFinTwo.symm

/-- Reindex a `Fin 2 × Fin 2` matrix to a `Bool × Bool` matrix. -/
def matOfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  M.submatrix boolEquivFinTwo boolEquivFinTwo

@[simp]
theorem matOfFin2_matToFin2 (M : Matrix Bool Bool ℂ) : matOfFin2 (matToFin2 M) = M := by
  ext a b; cases a <;> cases b <;> rfl

@[simp]
theorem matToFin2_matOfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ) : matToFin2 (matOfFin2 M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matOfFin2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matOfFin2 (A * B) = matOfFin2 A * matOfFin2 B := by
  ext a b
  simp only [matOfFin2, submatrix_apply, Matrix.mul_apply, Fintype.sum_bool, Fin.sum_univ_two]
  cases a <;> cases b <;> simp [boolEquivFinTwo, add_comm]

theorem trace_matToFin2 (M : Matrix Bool Bool ℂ) : (matToFin2 M).trace = M.trace := by
  simp only [trace, diag_apply, matToFin2, submatrix_apply, Fintype.sum_bool, Fin.sum_univ_two]
  simp [boolEquivFinTwo, add_comm]

theorem trace_matOfFin2 (M : Matrix (Fin 2) (Fin 2) ℂ) : (matOfFin2 M).trace = M.trace := by
  rw [← trace_matToFin2, matToFin2_matOfFin2]

theorem isHermitian_matToFin2 {M : Matrix Bool Bool ℂ} (hM : M.IsHermitian) :
    (matToFin2 M).IsHermitian := by
  ext i j
  change star (M (boolEquivFinTwo.symm j) (boolEquivFinTwo.symm i)) =
    M (boolEquivFinTwo.symm i) (boolEquivFinTwo.symm j)
  exact congr_fun (congr_fun hM.eq (boolEquivFinTwo.symm i)) (boolEquivFinTwo.symm j)

/-! ### Bloch vector representation via `TauCeti.pauli` -/

/-- Bloch vector `r ∈ ℝ³` of a 1-qubit matrix `ρ`, defined via `TauCeti.pauliCoord (2ρ - I)`. -/
noncomputable def blochVec (ρ : Matrix Bool Bool ℂ) : Fin 3 → ℝ :=
  TauCeti.pauliCoord ((2 : ℂ) • matToFin2 ρ - 1)

/-- Single-qubit matrix `(I + r · σ) / 2` corresponding to Bloch vector `r ∈ ℝ³`. -/
noncomputable def densityOfBloch (r : Fin 3 → ℝ) : Matrix Bool Bool ℂ :=
  matOfFin2 ((2⁻¹ : ℂ) • (1 + TauCeti.pauli r))

/-- Recovering a trace-1 Hermitian 1-qubit matrix from its Bloch vector. -/
theorem densityOfBloch_blochVec {ρ : Matrix Bool Bool ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) : densityOfBloch (blochVec ρ) = ρ := by
  have hM_herm : ((2 : ℂ) • matToFin2 ρ - 1).IsHermitian := by
    have h1 := isHermitian_matToFin2 hH
    ext i j
    rw [conjTranspose_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_sub, star_mul',
      Matrix.one_apply, Matrix.one_apply]
    have hij : star (matToFin2 ρ j i) = matToFin2 ρ i j :=
      congr_fun (congr_fun h1.eq i) j
    rw [hij]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  have hM_tr : ((2 : ℂ) • matToFin2 ρ - 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_matToFin2, htr, trace_one]
    simp [Fintype.card_fin]
  have hp := TauCeti.pauli_pauliCoord hM_herm hM_tr
  unfold densityOfBloch blochVec
  rw [hp]
  have hlin : (2⁻¹ : ℂ) • (1 + ((2 : ℂ) • matToFin2 ρ - 1)) = matToFin2 ρ := by
    ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin, matOfFin2_matToFin2]

/-- The Bloch vector of `densityOfBloch r` is `r`. -/
theorem blochVec_densityOfBloch (r : Fin 3 → ℝ) : blochVec (densityOfBloch r) = r := by
  unfold blochVec densityOfBloch
  rw [matToFin2_matOfFin2]
  have hlin : (2 : ℂ) • ((2⁻¹ : ℂ) • (1 + TauCeti.pauli r)) - 1 = TauCeti.pauli r := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin, TauCeti.pauliCoord_pauli]

/-- Trace inner product of two Bloch-represented matrices: `Tr(ρ(r) ρ(s)) = (1 + r · s) / 2`. -/
theorem trace_densityOfBloch_mul (r s : Fin 3 → ℝ) :
    (densityOfBloch r * densityOfBloch s).trace = (((1 + r ⬝ᵥ s) / 2 : ℝ) : ℂ) := by
  unfold densityOfBloch
  rw [← matOfFin2_mul, trace_matOfFin2]
  have hmul : ((2⁻¹ : ℂ) • (1 + TauCeti.pauli r)) * ((2⁻¹ : ℂ) • (1 + TauCeti.pauli s)) =
      (4⁻¹ : ℂ) • (1 + TauCeti.pauli r + TauCeti.pauli s + TauCeti.pauli r * TauCeti.pauli s) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    norm_num
    abel_nf
  rw [hmul, trace_smul, trace_add, trace_add, trace_add, trace_one, TauCeti.trace_pauli,
    TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]
  simp only [Fintype.card_fin, Nat.cast_ofNat, add_zero, smul_eq_mul]
  push_cast
  ring

/-- Pure-state fidelity of a 1-qubit unit vector `u` with a trace-1 Hermitian matrix `ρ` in
terms of their Bloch vectors: `⟨u|ρ|u⟩ = (1 + r_u · r_ρ) / 2`. -/
theorem pureStateFidelity_eq_bloch {u : Qubit} (hu : ‖u‖ = 1) {ρ : Matrix Bool Bool ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    pureStateFidelity u ρ = (1 + blochVec (pureState u) ⬝ᵥ blochVec ρ) / 2 := by
  have huH : (pureState u).IsHermitian := (posSemidef_pureState u).isHermitian
  have huTr : (pureState u).trace = 1 := by rw [trace_pureState, hu]; norm_num
  rw [pureStateFidelity_eq_trace_mul]
  conv_lhs => rw [← densityOfBloch_blochVec huH huTr, ← densityOfBloch_blochVec hH htr]
  rw [trace_densityOfBloch_mul, Complex.ofReal_re]

/-- Any pure 1-qubit state has unit-norm Bloch vector. -/
theorem blochVec_pureState_dot_self {u : Qubit} (hu : ‖u‖ = 1) :
    blochVec (pureState u) ⬝ᵥ blochVec (pureState u) = 1 := by
  have h1 := pureStateFidelity_eq_bloch hu (posSemidef_pureState u).isHermitian
    (by rw [trace_pureState, hu]; norm_num)
  rw [pureStateFidelity_pureState, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu] at h1
  norm_num at h1
  linarith

/-- Antipodal Bloch vector for the orthogonal complement `orthoQubit u`. -/
theorem blochVec_orthoQubit {u : Qubit} (hu : ‖u‖ = 1) :
    blochVec (pureState (orthoQubit u)) = -blochVec (pureState u) := by
  have hsum : pureState u + pureState (orthoQubit u) = 1 := by
    have h := (SingleQubitBasis.ofUnitVec u hu).toPOVM.sum_effect
    rw [Fintype.sum_bool, add_comm, SingleQubitBasis.toPOVM_effect,
      SingleQubitBasis.toPOVM_effect, SingleQubitBasis.ofUnitVec_false,
      SingleQubitBasis.ofUnitVec_true] at h
    exact h
  have h2 : (2 : ℂ) • matToFin2 (pureState (orthoQubit u)) - 1 =
      -((2 : ℂ) • matToFin2 (pureState u) - 1) := by
    ext i j
    have hij := congr_fun (congr_fun hsum (boolEquivFinTwo.symm i)) (boolEquivFinTwo.symm j)
    simp only [matToFin2, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
    have heq : (boolEquivFinTwo.symm i = boolEquivFinTwo.symm j) ↔ (i = j) :=
      boolEquivFinTwo.symm.injective.eq_iff
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte] at hij ⊢
      linear_combination 2 * hij
    · have h' : boolEquivFinTwo.symm i ≠ boolEquivFinTwo.symm j := fun hc ↦ h (heq.mp hc)
      simp only [h, h', ↓reduceIte] at hij ⊢
      linear_combination 2 * hij
  unfold blochVec
  rw [h2, map_neg]

/-- Explicit unit 1-qubit pure state `|ketOfBloch u⟩` realizing a unit Bloch vector `u ∈ S²`. -/
noncomputable def ketOfBloch (u : Fin 3 → ℝ) : Qubit :=
  if 0 ≤ u 2 then
    WithLp.toLp 2 (fun b : Bool ↦
      if b then (((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) /
        ((Real.sqrt (2 * (1 + u 2)) : ℝ) : ℂ))
      else ((Real.sqrt ((1 + u 2) / 2) : ℝ) : ℂ))
  else
    WithLp.toLp 2 (fun b : Bool ↦
      if b then ((Real.sqrt ((1 - u 2) / 2) : ℝ) : ℂ)
      else (((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) /
        ((Real.sqrt (2 * (1 - u 2)) : ℝ) : ℂ)))

/-- `ketOfBloch u` has norm `1` whenever `u ⬝ᵥ u = 1`. -/
theorem norm_ketOfBloch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) : ‖ketOfBloch u‖ = 1 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, sq] using hu
  have hsq : ‖ketOfBloch u‖ ^ 2 = 1 := by
    unfold ketOfBloch
    split_ifs with hz
    · have hpos : 0 < 1 + u 2 := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (1 + u 2) / 2),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + u 2))]
      have hnorm : ‖(u 0 : ℂ) + (u 1 : ℂ) * Complex.I‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hnorm]
      field_simp [hpos.ne']
      nlinarith
    · have hpos : 0 < 1 - u 2 := by linarith
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (by positivity : 0 ≤ (1 - u 2) / 2),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 - u 2))]
      have hnorm : ‖(u 0 : ℂ) - (u 1 : ℂ) * Complex.I‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [hnorm]
      field_simp [hpos.ne']
      nlinarith
  nlinarith [norm_nonneg (ketOfBloch u)]

/-- `pureState (ketOfBloch u) = densityOfBloch u` for every unit vector `u ∈ S²`. -/
theorem pureState_ketOfBloch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    pureState (ketOfBloch u) = densityOfBloch u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, sq] using hu
  ext a b
  unfold ketOfBloch densityOfBloch matOfFin2
  rw [pureState_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    TauCeti.pauli_apply, smul_eq_mul]
  by_cases hz : 0 ≤ u 2
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < 1 + u 2 := by linarith
    have hratio : Real.sqrt ((1 + u 2) / 2) / Real.sqrt (2 * (1 + u 2)) = 2⁻¹ := by
      have h1 : Real.sqrt (2 * (1 + u 2)) = 2 * Real.sqrt ((1 + u 2) / 2) := by
        have hsq1 : Real.sqrt (2 * (1 + u 2)) ^ 2 = (2 * Real.sqrt ((1 + u 2) / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          ring
        nlinarith [Real.sqrt_nonneg (2 * (1 + u 2)), Real.sqrt_nonneg ((1 + u 2) / 2)]
      rw [h1]
      have hs0 : Real.sqrt ((1 + u 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs0]
    have hratioC : ((Real.sqrt ((1 + u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) =
        (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_div, hratio]
      norm_num
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        star_div₀, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        zero_ne_one, one_ne_zero]
    · rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    · calc (Real.sqrt ((1 + u 2) / 2) : ℂ) * (((u 0 : ℂ) + (u 1 : ℂ) * -Complex.I) /
              (Real.sqrt (2 * (1 + u 2)) : ℂ))
          = ((Real.sqrt ((1 + u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) *
              ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · calc (((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) *
              (Real.sqrt ((1 + u 2) / 2) : ℂ)
          = ((Real.sqrt ((1 + u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 + u 2)) : ℂ)) *
              ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · have hden : ((Real.sqrt (2 * (1 + u 2)) : ℂ) * (Real.sqrt (2 * (1 + u 2)) : ℂ)) =
          ((2 * (1 + u 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      have hnum : ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) * ((u 0 : ℂ) + (u 1 : ℂ) * -Complex.I) =
          (((1 + u 2) * (1 - u 2) : ℝ) : ℂ) := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = (1 + u 2) * (1 - u 2) := by nlinarith
        push_cast [← h1]
        linear_combination -(u 1 : ℂ) ^ 2 * Complex.I_sq
      rw [div_mul_div_comm, hden, hnum]
      have hposC : (1 + (u 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hposC]
      ring
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < 1 - u 2 := by linarith
    have hratio : Real.sqrt ((1 - u 2) / 2) / Real.sqrt (2 * (1 - u 2)) = 2⁻¹ := by
      have h1 : Real.sqrt (2 * (1 - u 2)) = 2 * Real.sqrt ((1 - u 2) / 2) := by
        have hsq1 : Real.sqrt (2 * (1 - u 2)) ^ 2 = (2 * Real.sqrt ((1 - u 2) / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          ring
        nlinarith [Real.sqrt_nonneg (2 * (1 - u 2)), Real.sqrt_nonneg ((1 - u 2) / 2)]
      rw [h1]
      have hs0 : Real.sqrt ((1 - u 2) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs0]
    have hratioC : ((Real.sqrt ((1 - u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) =
        (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_div, hratio]
      norm_num
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        star_div₀, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
        zero_ne_one, one_ne_zero]
    · have hden : ((Real.sqrt (2 * (1 - u 2)) : ℂ) * (Real.sqrt (2 * (1 - u 2)) : ℂ)) =
          ((2 * (1 - u 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      have hnum : ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) * ((u 0 : ℂ) - (u 1 : ℂ) * -Complex.I) =
          (((1 - u 2) * (1 + u 2) : ℝ) : ℂ) := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (1 + u 2) := by nlinarith
        push_cast [← h1]
        linear_combination -(u 1 : ℂ) ^ 2 * Complex.I_sq
      rw [div_mul_div_comm, hden, hnum]
      have hposC : (1 - (u 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hposC]
    · calc (((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) *
              (Real.sqrt ((1 - u 2) / 2) : ℂ)
          = ((Real.sqrt ((1 - u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) *
              ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) - (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · calc (Real.sqrt ((1 - u 2) / 2) : ℂ) * (((u 0 : ℂ) - (u 1 : ℂ) * -Complex.I) /
              (Real.sqrt (2 * (1 - u 2)) : ℂ))
          = ((Real.sqrt ((1 - u 2) / 2) : ℂ) / (Real.sqrt (2 * (1 - u 2)) : ℂ)) *
              ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) := by ring
        _ = (2⁻¹ : ℂ) * (0 + ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)) := by rw [hratioC]; ring
    · rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
      push_cast
      ring

/-- The Bloch vector of `ketOfBloch u` is `u` for every unit vector `u ∈ S²`. -/
theorem blochVec_ketOfBloch {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    blochVec (pureState (ketOfBloch u)) = u := by
  rw [pureState_ketOfBloch hu, blochVec_densityOfBloch]

/-! ### Single-qubit state tomography from `{|0⟩, |+⟩, |i⟩}` (Section 2.4) -/

private theorem dot3 (a b c : ℝ) (r : Fin 3 → ℝ) :
    ![a, b, c] ⬝ᵥ r = a * r 0 + b * r 1 + c * r 2 := by
  simp only [dotProduct, Fin.sum_univ_three]
  rfl

/-- Bloch vector of `|0⟩` is `(0, 0, 1)`. -/
theorem blochVec_ketZero : blochVec (pureState ketZero) = ![0, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [blochVec, TauCeti.pauliCoord_apply, matToFin2, boolEquivFinTwo, pureState_apply]
  norm_num

/-- Bloch vector of `|+⟩` is `(1, 0, 0)`. -/
theorem blochVec_ketPlus : blochVec (pureState ketPlus) = ![1, 0, 0] := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hEq : pureState ketPlus = densityOfBloch ![1, 0, 0] := by
    ext a b
    unfold densityOfBloch matOfFin2
    rw [pureState_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      TauCeti.pauli_apply, smul_eq_mul]
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        ketPlus_ofLp, Complex.star_def, Complex.conj_ofReal, hsq,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        zero_ne_one, one_ne_zero] <;> norm_num
  rw [hEq, blochVec_densityOfBloch]

/-- Bloch vector of `|i⟩` is `(0, 1, 0)`. -/
theorem blochVec_ketI : blochVec (pureState ketI) = ![0, 1, 0] := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hEq : pureState ketI = densityOfBloch ![0, 1, 0] := by
    ext a b
    unfold densityOfBloch matOfFin2
    rw [pureState_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      TauCeti.pauli_apply, smul_eq_mul]
    cases a <;> cases b <;>
      simp only [boolEquivFinTwo, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
        ketI_ofLp, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
        of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        zero_ne_one, one_ne_zero]
    · rw [hsq]; norm_num
    · calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = (2⁻¹ : ℂ) * (0 + (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)) := by
            rw [hsq]; push_cast; ring
    · rw [mul_assoc, hsq]; push_cast; ring
    · calc (Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -(Complex.I * Complex.I) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = (2⁻¹ : ℂ) * (1 + -((0 : ℝ) : ℂ)) := by rw [Complex.I_mul_I, hsq]; push_cast; ring
  rw [hEq, blochVec_densityOfBloch]

/-- Single-qubit tomography: the Bloch vector of any 1-qubit density matrix `ρ` is recovered
from the three measurement probabilities `⟨+|ρ|+⟩`, `⟨i|ρ|i⟩`, `⟨0|ρ|0⟩`. -/
theorem blochVec_eq_tomography {ρ : Matrix Bool Bool ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    blochVec ρ =
      ![2 * pureStateFidelity ketPlus ρ - 1,
        2 * pureStateFidelity ketI ρ - 1,
        2 * pureStateFidelity ketZero ρ - 1] := by
  have hp := pureStateFidelity_eq_bloch norm_ketPlus hH htr
  have hi := pureStateFidelity_eq_bloch norm_ketI hH htr
  have hz := pureStateFidelity_eq_bloch norm_ketZero hH htr
  rw [blochVec_ketPlus, dot3] at hp
  rw [blochVec_ketI, dot3] at hi
  rw [blochVec_ketZero, dot3] at hz
  ext k
  fin_cases k
  · change blochVec ρ 0 = 2 * pureStateFidelity ketPlus ρ - 1; linarith
  · change blochVec ρ 1 = 2 * pureStateFidelity ketI ρ - 1; linarith
  · change blochVec ρ 2 = 2 * pureStateFidelity ketZero ρ - 1; linarith

/-! ### Explicit orthogonal unit vector in `ℝ³` and Lemma 1 (`lem:perpy`) -/

private theorem dot3_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith

private theorem eq_zero_of_dot3_eq_zero {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 0) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at hv
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Explicit unit vector in `ℝ³` orthogonal to both `r₀` and `r₁`. -/
noncomputable def orthoUnit3 (r₀ r₁ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let c := r₀ ⨯₃ r₁
  if c ⬝ᵥ c ≠ 0 then
    (Real.sqrt (c ⬝ᵥ c))⁻¹ • c
  else
    let w := if r₀ ⬝ᵥ r₀ ≠ 0 then r₀ else r₁
    if w 0 ^ 2 + w 1 ^ 2 ≠ 0 then
      (Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ![-w 1, w 0, 0]
    else
      ![1, 0, 0]

private theorem norm_sq_perp_xy (w : Fin 3 → ℝ) (hw : w 0 ^ 2 + w 1 ^ 2 ≠ 0) :
    ((Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ![-w 1, w 0, 0]) ⬝ᵥ
      ((Real.sqrt (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ![-w 1, w 0, 0]) = 1 := by
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hw)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, dot3]
  have hdot : -w 1 * -w 1 + w 0 * w 0 + 0 * 0 = w 0 ^ 2 + w 1 ^ 2 := by ring
  change (w 0 ^ 2 + w 1 ^ 2)⁻¹ * (-w 1 * -w 1 + w 0 * w 0 + 0 * 0) = 1
  rw [hdot, inv_mul_cancel₀ hpos.ne']

/-- `orthoUnit3 r₀ r₁` always has unit Euclidean norm. -/
theorem orthoUnit3_dot_self (r₀ r₁ : Fin 3 → ℝ) :
    orthoUnit3 r₀ r₁ ⬝ᵥ orthoUnit3 r₀ r₁ = 1 := by
  unfold orthoUnit3
  dsimp only
  split_ifs with hc hr₀ hw₀ hw₁
  · have hpos : 0 < (r₀ ⨯₃ r₁) ⬝ᵥ (r₀ ⨯₃ r₁) :=
      lt_of_le_of_ne (dot3_nonneg _) (Ne.symm hc)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · exact norm_sq_perp_xy r₀ hw₀
  · rw [dot3]; norm_num
  · exact norm_sq_perp_xy r₁ hw₁
  · rw [dot3]; norm_num

/-- `orthoUnit3 r₀ r₁` is orthogonal to `r₀`. -/
theorem orthoUnit3_dot_left (r₀ r₁ : Fin 3 → ℝ) :
    orthoUnit3 r₀ r₁ ⬝ᵥ r₀ = 0 := by
  unfold orthoUnit3
  dsimp only
  split_ifs with hc hr₀ hw₀ hw₁
  · rw [smul_dotProduct, smul_eq_mul]
    have h0 : (r₀ ⨯₃ r₁) ⬝ᵥ r₀ = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, cross_apply]
      change (r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1) * r₀ 0 + (r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2) * r₀ 1 +
        (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) * r₀ 2 = 0
      ring
    rw [h0, mul_zero]
  · rw [smul_dotProduct, smul_eq_mul, dot3]
    ring
  · push Not at hw₀
    rw [dot3]
    nlinarith
  · push Not at hr₀
    obtain ⟨h0, h1, h2⟩ := eq_zero_of_dot3_eq_zero hr₀
    simp [dotProduct, Fin.sum_univ_three, h0, h1, h2]
  · push Not at hr₀
    obtain ⟨h0, h1, h2⟩ := eq_zero_of_dot3_eq_zero hr₀
    simp [dotProduct, Fin.sum_univ_three, h0, h1, h2]

/-- `orthoUnit3 r₀ r₁` is orthogonal to `r₁`. -/
theorem orthoUnit3_dot_right (r₀ r₁ : Fin 3 → ℝ) :
    orthoUnit3 r₀ r₁ ⬝ᵥ r₁ = 0 := by
  unfold orthoUnit3
  dsimp only
  split_ifs with hc hr₀ hw₀ hw₁
  · rw [smul_dotProduct, smul_eq_mul]
    have h0 : (r₀ ⨯₃ r₁) ⬝ᵥ r₁ = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, cross_apply]
      change (r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1) * r₁ 0 + (r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2) * r₁ 1 +
        (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) * r₁ 2 = 0
      ring
    rw [h0, mul_zero]
  · push Not at hc
    obtain ⟨_, _, hc2⟩ := eq_zero_of_dot3_eq_zero hc
    change r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0 = 0 at hc2
    rw [smul_dotProduct, smul_eq_mul, dot3,
      show -r₀ 1 * r₁ 0 + r₀ 0 * r₁ 1 + 0 * r₁ 2 = 0 by linarith, mul_zero]
  · push Not at hc hw₀
    obtain ⟨_, hc1, _⟩ := eq_zero_of_dot3_eq_zero hc
    change r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2 = 0 at hc1
    have hr00 : r₀ 0 = 0 := by nlinarith
    have hr01 : r₀ 1 = 0 := by nlinarith
    have hr02 : r₀ 2 ≠ 0 := by
      intro h2
      apply hr₀
      simp [dotProduct, Fin.sum_univ_three, hr00, hr01, h2]
    have hmul : r₀ 2 * r₁ 0 = 0 := by linarith [show r₀ 0 * r₁ 2 = 0 by rw [hr00, zero_mul]]
    have hr10 : r₁ 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hr02
    rw [dot3]
    linarith
  · rw [smul_dotProduct, smul_eq_mul, dot3]
    ring
  · push Not at hw₁
    rw [dot3]
    nlinarith

/-- Explicit 1-qubit basis orthogonal to Bloch vectors `r₀, r₁`. -/
noncomputable def balancedBasisFromBloch (r₀ r₁ : Fin 3 → ℝ) : SingleQubitBasis :=
  SingleQubitBasis.ofUnitVec (ketOfBloch (orthoUnit3 r₀ r₁))
    (norm_ketOfBloch (orthoUnit3_dot_self r₀ r₁))

/-- `balancedBasisFromBloch` yields probability `1/2` on each outcome for `ρ₀`. -/
theorem balancedBasisFromBloch_densityProb_left {ρ₀ ρ₁ : Matrix Bool Bool ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (b : Bool) :
    (balancedBasisFromBloch (blochVec ρ₀) (blochVec ρ₁)).toPOVM.densityProb ρ₀ b = 2⁻¹ := by
  have hH := hρ₀.posSemidef.isHermitian
  have htr := hρ₀.trace_eq_one
  have hu := orthoUnit3_dot_self (blochVec ρ₀) (blochVec ρ₁)
  have hket := norm_ketOfBloch hu
  rw [POVM.densityProb, SingleQubitBasis.toPOVM_effect, ← pureStateFidelity_eq_trace_mul]
  cases b
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_false,
      pureStateFidelity_eq_bloch hket hH htr, blochVec_ketOfBloch hu, orthoUnit3_dot_left]
    norm_num
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_true,
      pureStateFidelity_eq_bloch (by rw [norm_orthoQubit, hket]) hH htr,
      blochVec_orthoQubit hket, blochVec_ketOfBloch hu, neg_dotProduct, orthoUnit3_dot_left]
    norm_num

/-- `balancedBasisFromBloch` yields probability `1/2` on each outcome for `ρ₁`. -/
theorem balancedBasisFromBloch_densityProb_right {ρ₀ ρ₁ : Matrix Bool Bool ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (b : Bool) :
    (balancedBasisFromBloch (blochVec ρ₀) (blochVec ρ₁)).toPOVM.densityProb ρ₁ b = 2⁻¹ := by
  have hH := hρ₁.posSemidef.isHermitian
  have htr := hρ₁.trace_eq_one
  have hu := orthoUnit3_dot_self (blochVec ρ₀) (blochVec ρ₁)
  have hket := norm_ketOfBloch hu
  rw [POVM.densityProb, SingleQubitBasis.toPOVM_effect, ← pureStateFidelity_eq_trace_mul]
  cases b
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_false,
      pureStateFidelity_eq_bloch hket hH htr, blochVec_ketOfBloch hu, orthoUnit3_dot_right]
    norm_num
  · rw [balancedBasisFromBloch, SingleQubitBasis.ofUnitVec_true,
      pureStateFidelity_eq_bloch (by rw [norm_orthoQubit, hket]) hH htr,
      blochVec_orthoQubit hket, blochVec_ketOfBloch hu, neg_dotProduct, orthoUnit3_dot_right]
    norm_num

/-- **Lemma 1 (`lem:perpy`, Section 2.1)**: For any two single-qubit mixed states `ρ⁰` and `ρ¹`,
there exists a 1-qubit orthonormal basis `B = {|b⟩, |b⊥⟩}` such that measuring `ρ⁰` or `ρ¹`
in `B` yields each outcome with probability `1/2`. -/
theorem exists_balanced_singleQubitBasis {ρ₀ ρ₁ : Matrix Bool Bool ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁) :
    ∃ B : SingleQubitBasis,
      (∀ b : Bool, B.toPOVM.densityProb ρ₀ b = 2⁻¹) ∧
      (∀ b : Bool, B.toPOVM.densityProb ρ₁ b = 2⁻¹) :=
  ⟨balancedBasisFromBloch (blochVec ρ₀) (blochVec ρ₁),
    fun b ↦ balancedBasisFromBloch_densityProb_left hρ₀ b,
    fun b ↦ balancedBasisFromBloch_densityProb_right hρ₁ b⟩

/-! ### Reduced first-qubit density matrix and Corollary 1 (`cor:perpy`) -/

/-- Reduced 1-qubit density matrix `Tr_{2..m+1}(|φ⟩⟨φ|)` on the first qubit of `φ`. -/
noncomputable def reducedFirstQubit {m : ℕ} (φ : Qubits (m + 1)) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ ∑ y : Fin m → Bool, φ.ofLp (Fin.cons a y) * star (φ.ofLp (Fin.cons b y))

@[simp]
theorem reducedFirstQubit_apply {m : ℕ} (φ : Qubits (m + 1)) (a b : Bool) :
    reducedFirstQubit φ a b =
      ∑ y : Fin m → Bool, φ.ofLp (Fin.cons a y) * star (φ.ofLp (Fin.cons b y)) := by
  rfl

/-- `reducedFirstQubit φ` is a density matrix whenever `‖φ‖ = 1`. -/
theorem isDensityMatrix_reducedFirstQubit {m : ℕ} {φ : Qubits (m + 1)} (hφ : ‖φ‖ = 1) :
    IsDensityMatrix (reducedFirstQubit φ) := by
  constructor
  · have hsum : reducedFirstQubit φ =
        ∑ y : Fin m → Bool, pureState (WithLp.toLp 2 (fun a : Bool ↦ φ.ofLp (Fin.cons a y))) := by
      ext a b
      rw [reducedFirstQubit_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pureState_apply]
    rw [hsum]
    refine Finset.sum_induction _ (fun (M : Matrix Bool Bool ℂ) ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero (fun y _ ↦ posSemidef_pureState _)
  · rw [trace, Fintype.sum_bool]
    simp only [diag_apply, reducedFirstQubit_apply]
    have hsq := norm_sq_eq_sum_sliceFirstQubit φ
    rw [hφ, one_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hterm : ∀ b : Bool,
        ∑ y : Fin m → Bool, φ.ofLp (Fin.cons b y) * star (φ.ofLp (Fin.cons b y)) =
          ((∑ y : Fin m → Bool, ‖(sliceFirstQubit φ b).ofLp y‖ ^ 2 : ℝ) : ℂ) := by
      intro b
      push_cast
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sliceFirstQubit_ofLp, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hterm true, hterm false, ← Complex.ofReal_add, add_comm, ← hsq, Complex.ofReal_one]

/-- Unnormalized `m`-qubit post-measurement vector `(⟨B_b| ⊗ I) |φ⟩`. -/
noncomputable def projectFirstQubit {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (φ : Qubits (m + 1)) : Qubits m :=
  WithLp.toLp 2 (fun y : Fin m → Bool ↦
    star ((B.vec b).ofLp false) * φ.ofLp (Fin.cons false y) +
    star ((B.vec b).ofLp true) * φ.ofLp (Fin.cons true y))

@[simp]
theorem projectFirstQubit_ofLp {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (φ : Qubits (m + 1)) (y : Fin m → Bool) :
    (projectFirstQubit B b φ).ofLp y =
      star ((B.vec b).ofLp false) * φ.ofLp (Fin.cons false y) +
      star ((B.vec b).ofLp true) * φ.ofLp (Fin.cons true y) := by
  rfl

/-- Inner product with `|B_b⟩ ⊗ |ψ⟩` reduces to inner product with `projectFirstQubit B b φ`. -/
theorem inner_tensorHead_eq_projectFirstQubit {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (ψ : Qubits m) (φ : Qubits (m + 1)) :
    inner ℂ (tensorHead (B.vec b) ψ) φ = inner ℂ ψ (projectFirstQubit B b φ) := by
  let heq : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨c, t⟩ ↦ Prod.ext (by simp) (by simp) }
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp heq.symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [heq, Equiv.coe_fn_symm_mk, tensorHead_ofLp, Fin.cons_zero, Fin.tail_cons,
    RCLike.inner_apply, starRingEnd_apply, star_mul', projectFirstQubit_ofLp]
  ring

/-- The squared norm of `projectFirstQubit B b φ` equals the Born probability on the first qubit. -/
theorem norm_sq_projectFirstQubit {m : ℕ} (B : SingleQubitBasis) (b : Bool)
    (φ : Qubits (m + 1)) :
    ‖projectFirstQubit B b φ‖ ^ 2 = B.toPOVM.densityProb (reducedFirstQubit φ) b := by
  rw [POVM.densityProb, SingleQubitBasis.toPOVM_effect, EuclideanSpace.norm_sq_eq]
  have hC : ((∑ y : Fin m → Bool, ‖(projectFirstQubit B b φ).ofLp y‖ ^ 2 : ℝ) : ℂ) =
      (pureState (B.vec b) * reducedFirstQubit φ).trace := by
    push_cast
    have hterm : ∀ y : Fin m → Bool,
        ((‖(projectFirstQubit B b φ).ofLp y‖ ^ 2 : ℝ) : ℂ) =
          (projectFirstQubit B b φ).ofLp y * star ((projectFirstQubit B b φ).ofLp y) := by
      intro y
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [← Complex.ofReal_pow, hterm]
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_bool, pureState_apply,
      reducedFirstQubit_apply, projectFirstQubit_ofLp, star_add, star_mul', star_star,
      Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [← hC, Complex.ofReal_re]

/-- **Corollary 1 (`cor:perpy`, Section 2.1)**: For any two `m`-qubit pure states `|φ⁰⟩` and `|φ¹⟩`,
there exists a depth-`m` decision tree basis `T` in which both `|φ⁰⟩` and `|φ¹⟩` are phase
states. -/
theorem exists_dtBasis_both_phaseState (m : ℕ) {φ₀ φ₁ : Qubits m}
    (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    ∃ T : DTBasis m,
      IsPhaseState T.toOrthonormalBasis φ₀ ∧ IsPhaseState T.toOrthonormalBasis φ₁ := by
  induction m with
  | zero =>
    refine ⟨DTBasis.leaf, ?_, ?_⟩
    · rw [isPhaseState_iff]
      intro ℓ
      simp only [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₀
    · rw [isPhaseState_iff]
      intro ℓ
      simp only [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₁
  | succ m ih =>
    obtain ⟨B, hB₀, hB₁⟩ := exists_balanced_singleQubitBasis
      (isDensityMatrix_reducedFirstQubit hφ₀) (isDensityMatrix_reducedFirstQubit hφ₁)
    have hnorm : ∀ (b : Bool) (φ : Qubits (m + 1)),
        B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ = 1 := by
      intro b φ hprob
      have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_projectFirstQubit, hprob]
        norm_num
      nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ)]
    obtain ⟨left, hL₀, hL₁⟩ := ih (hnorm false φ₀ (hB₀ false)) (hnorm false φ₁ (hB₁ false))
    obtain ⟨right, hR₀, hR₁⟩ := ih (hnorm true φ₀ (hB₀ true)) (hnorm true φ₁ (hB₁ true))
    refine ⟨DTBasis.node B left right, ?_, ?_⟩
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₀)‖ ^ 2 =
          ((2 ^ m : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff left.toOrthonormalBasis _).mp hL₀ (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff right.toOrthonormalBasis _).mp hR₀ (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ m : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ m : ℕ) : ℝ) * 2)⁻¹ by ring]
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ ((if ℓ 0 then right else left).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₁)‖ ^ 2 =
          ((2 ^ m : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff left.toOrthonormalBasis _).mp hL₁ (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff right.toOrthonormalBasis _).mp hR₁ (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ m : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ m : ℕ) : ℝ) * 2)⁻¹ by ring]

end Papers.arxiv_2506_11355
