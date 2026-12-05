module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oumarou Oumarou, Pauline J. Ollitrault,
   Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin, "Molecular
   Properties from Quantum Krylov Subspace Diagonalization", arXiv:2501.05286,
   https://arxiv.org/abs/2501.05286, DOI: https://doi.org/10.1021/acs.jctc.5c00194. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05286.Defs
public import Papers.arxiv_2501_05286.Qubitization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Signal Processing Theorem

Formalization of the Quantum Signal Processing (QSP) theorem from Section 3.2 (`main.tex:381-438`)
of *Molecular Properties from Quantum Krylov Subspace Diagonalization* (`arXiv:2501.05286`),
proved unconditionally from scratch under standard Lean axioms.

## Main results

* `pauliZRot_conj_qspSignalY` and `qspUnitaryY_eq_qspChain_signalX`: equivalence between the
  Figure 1 `R_Y`-convention QSP unitary with boundary `±π/4` phase shifts (`main.tex:408`,
  Figure 1 `main.tex:429-431`) and the `W_X`-convention phase-rotation chain.
* `qsp_theorem_all` and `qsp_theorem`: the full Quantum Signal Processing theorem (Low–Chuang /
  Gilyén et al. Theorem 3, Eq. `eq:qsp` with `d` signal factors matching Figure 1,
  `main.tex:385-437`).
* `counterexample_qsp_literal_eq_401`: Formalization Note 3a witness showing that the literal
  product in Eq. `eq:qsp` (`main.tex:401`) with `d - 1` signal factors is independent of `x` at
  `d = 1` and cannot realize `(P, Q) = (X, 1)`.
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix Polynomial
open scoped ComplexOrder

/-! ### Conjugation Between `W_Y` and `W_X` Conventions (`main.tex:408`, Figure 1) -/

section QspBridge

/-- Commutativity of single-qubit `Z`-rotations. -/
theorem pauliZRot_comm (φ₁ φ₂ : ℝ) :
    pauliZRot φ₁ * pauliZRot φ₂ = pauliZRot φ₂ * pauliZRot φ₁ := by
  rw [pauliZRot_mul, pauliZRot_mul, add_comm]

/-- `qspSignalY x` is unitary for every `x ∈ [-1, 1]`. -/
theorem qspSignalY_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspSignalY x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 :=
    Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])
  have hsqC : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
      1 - (x : ℂ) * (x : ℂ) := by
    have : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x * x := by linarith
    exact_mod_cast this
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply, qspSignalY_apply,
    Matrix.one_apply, RCLike.star_def]
  fin_cases i <;> fin_cases j
  · simp; linear_combination hsqC
  · simp; ring
  · simp; ring
  · simp; linear_combination hsqC

/-- Conjugation by `e^{±i(π/4) σ_Z}` transforms `qspSignalY x` into `qspSignalX x`
(`main.tex:408`). -/
theorem pauliZRot_conj_qspSignalY (x : ℝ) :
    pauliZRot (-(Real.pi / 4)) * qspSignalY x * pauliZRot (Real.pi / 4) = qspSignalX x := by
  have he1 : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have he2 : Complex.exp (-(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have he_neg_I : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) +
        -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = -((Real.pi / 2 : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  have he_pos_I : Complex.exp (-(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : -(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) +
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZRot_apply, qspSignalY_apply,
    qspSignalX_apply]
  fin_cases i <;> fin_cases j <;> simp only [mul_zero, zero_mul, add_zero, zero_add]
  · linear_combination (x : ℂ) * he1
  · linear_combination -(Real.sqrt (1 - x ^ 2) : ℂ) * he_neg_I
  · linear_combination (Real.sqrt (1 - x ^ 2) : ℂ) * he_pos_I
  · linear_combination (x : ℂ) * he2

/-- The Figure 1 `R_Y`-convention QSP unitary `qspUnitaryY d Φ x` equals the `W_X`-convention
phase-rotation chain `qspChain (qspSignalX x) d Φ` (`main.tex:408`, Figure 1). -/
theorem qspUnitaryY_eq_qspChain_signalX (d : ℕ) (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspUnitaryY d Φ x = qspChain (qspSignalX x) d Φ := by
  rw [qspUnitaryY_eq]
  induction d with
  | zero =>
    simp only [qspChain_zero]
    rw [pauliZRot_comm (-(Real.pi / 4)) (Φ 0), Matrix.mul_assoc, pauliZRot_mul,
      neg_add_cancel, pauliZRot_zero, Matrix.mul_one]
  | succ d ih =>
    simp only [qspChain_succ]
    have hmid : pauliZRot (Real.pi / 4) * pauliZRot (-(Real.pi / 4)) = 1 := by
      rw [pauliZRot_mul, add_neg_cancel, pauliZRot_zero]
    calc
      pauliZRot (-(Real.pi / 4)) *
          (qspChain (qspSignalY x) d (fun k ↦ Φ k.castSucc) * qspSignalY x *
            pauliZRot (Φ (Fin.last (d + 1)))) *
          pauliZRot (Real.pi / 4)
        = pauliZRot (-(Real.pi / 4)) *
            (qspChain (qspSignalY x) d (fun k ↦ Φ k.castSucc) *
              (pauliZRot (Real.pi / 4) * pauliZRot (-(Real.pi / 4))) * qspSignalY x *
              pauliZRot (Real.pi / 4)) *
            pauliZRot (Φ (Fin.last (d + 1))) := by
          rw [hmid, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
          rw [pauliZRot_comm (Φ (Fin.last (d + 1))) (Real.pi / 4)]
      _ = (pauliZRot (-(Real.pi / 4)) * qspChain (qspSignalY x) d (fun k ↦ Φ k.castSucc) *
            pauliZRot (Real.pi / 4)) *
          (pauliZRot (-(Real.pi / 4)) * qspSignalY x * pauliZRot (Real.pi / 4)) *
          pauliZRot (Φ (Fin.last (d + 1))) := by
          simp only [Matrix.mul_assoc]
      _ = qspChain (qspSignalX x) d (fun k ↦ Φ k.castSucc) * qspSignalX x *
          pauliZRot (Φ (Fin.last (d + 1))) := by
          rw [ih, pauliZRot_conj_qspSignalY]

/-- `qspChain W d Φ` is unitary whenever `W` is unitary. -/
theorem qspChain_mem_unitaryGroup {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (d : ℕ) (Φ : Fin (d + 1) → ℝ) :
    qspChain W d Φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction d with
  | zero =>
    rw [qspChain_zero]
    exact pauliZRot_mem_unitaryGroup (Φ 0)
  | succ d ih =>
    rw [qspChain_succ]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ih (fun k ↦ Φ k.castSucc)) hW)
      (pauliZRot_mem_unitaryGroup (Φ (Fin.last (d + 1))))

/-- `qspUnitaryY d Φ x` is unitary for every `x ∈ [-1, 1]`. -/
theorem qspUnitaryY_mem_unitaryGroup (d : ℕ) (Φ : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspUnitaryY d Φ x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [qspUnitaryY_eq]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (pauliZRot_mem_unitaryGroup _)
      (qspChain_mem_unitaryGroup (qspSignalY_mem_unitaryGroup hx) d Φ))
    (pauliZRot_mem_unitaryGroup _)

end QspBridge

/-! ### Polynomial Parity Algebra (`main.tex:388`) -/

section ParityAlgebra

/-- The zero polynomial has every parity. -/
theorem hasParity_zero {R : Type*} [Semiring R] (k : ℕ) :
    HasParity (0 : Polynomial R) k := by
  rw [hasParity_iff]
  intro n _
  simp

/-- Constant polynomials are even. -/
theorem hasParity_C {R : Type*} [Semiring R] (a : R) :
    HasParity (Polynomial.C a) 0 := by
  rw [hasParity_iff]
  intro n hn
  cases n with
  | zero => exact absurd rfl hn
  | succ m => simp

/-- The indeterminate `X` is odd. -/
theorem hasParity_X {R : Type*} [Semiring R] :
    HasParity (Polynomial.X : Polynomial R) 1 := by
  rw [hasParity_iff]
  intro n hn
  rw [Polynomial.coeff_X]
  have hne : 1 ≠ n := by omega
  simp [hne]

/-- Sum of polynomials of the same parity preserves parity. -/
theorem hasParity_add {R : Type*} [Semiring R] {p q : Polynomial R} {k : ℕ}
    (hp : HasParity p k) (hq : HasParity q k) :
    HasParity (p + q) k := by
  rw [hasParity_iff] at hp hq ⊢
  intro n hn
  rw [Polynomial.coeff_add, hp n hn, hq n hn, add_zero]

/-- Difference of polynomials of the same parity preserves parity. -/
theorem hasParity_sub {R : Type*} [Ring R] {p q : Polynomial R} {k : ℕ}
    (hp : HasParity p k) (hq : HasParity q k) :
    HasParity (p - q) k := by
  rw [hasParity_iff] at hp hq ⊢
  intro n hn
  rw [Polynomial.coeff_sub, hp n hn, hq n hn, sub_zero]

/-- Scalar multiplication by `C a` preserves parity. -/
theorem hasParity_C_mul {R : Type*} [Semiring R] (a : R) {p : Polynomial R} {k : ℕ}
    (hp : HasParity p k) :
    HasParity (Polynomial.C a * p) k := by
  rw [hasParity_iff] at hp ⊢
  intro n hn
  rw [Polynomial.coeff_C_mul, hp n hn, mul_zero]

/-- Product of polynomials of parities `k₁` and `k₂` has parity `k₁ + k₂`. -/
theorem hasParity_mul {R : Type*} [Semiring R] {p q : Polynomial R} {k₁ k₂ : ℕ}
    (hp : HasParity p k₁) (hq : HasParity q k₂) :
    HasParity (p * q) (k₁ + k₂) := by
  rw [hasParity_iff] at hp hq ⊢
  intro n hn
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  by_cases h1 : x.1 % 2 = k₁ % 2
  · have h2 : x.2 % 2 ≠ k₂ % 2 := by omega
    rw [hq x.2 h2, mul_zero]
  · rw [hp x.1 h1, zero_mul]

/-- Parity depends only on `k mod 2`. -/
theorem hasParity_mod_eq {R : Type*} [Semiring R] {p : Polynomial R} {k₁ k₂ : ℕ}
    (hp : HasParity p k₁) (hmod : k₁ % 2 = k₂ % 2) :
    HasParity p k₂ := by
  rw [hasParity_iff] at hp ⊢
  intro n hn
  exact hp n (hmod ▸ hn)

/-- Ring homomorphisms preserve polynomial parity. -/
theorem hasParity_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {p : Polynomial R} {k : ℕ} (hp : HasParity p k) :
    HasParity (p.map f) k := by
  rw [hasParity_iff] at hp ⊢
  intro n hn
  rw [Polynomial.coeff_map, hp n hn, map_zero]

end ParityAlgebra

/-! ### The Quantum Signal Processing Theorem (`main.tex:385-437`) -/

section QspTheorem

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj']

private lemma eval_map_conj_real (P : Polynomial ℂ) (x : ℝ) :
    (P.map (starRingEnd ℂ)).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    RCLike.star_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal]

private lemma poly_norm_identity {P Q : Polynomial ℂ}
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 := by
  set R : Polynomial ℂ :=
    P * P.map (starRingEnd ℂ) + (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) - 1
  suffices hR : R = 0 from sub_eq_zero.mp hR
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hsub : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1) ⊆ { z : ℂ | R.IsRoot z } := by
    rintro z ⟨x, hx, rfl⟩
    change R.eval (x : ℂ) = 0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, eval_map_conj_real,
      mul_star_eq_norm_sq]
    have hC : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hunit x hx
    push_cast at hC
    linear_combination hC
  have hinf_real : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have hinf_img : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1).Infinite :=
    hinf_real.image (fun _ _ _ _ h ↦ Complex.ofReal_injective h)
  exact hinf_img.mono hsub

private lemma coeff_mul_conj_top {P : Polynomial ℂ} {d : ℕ}
    (hP : ∀ n, d + 1 ≤ n → P.coeff n = 0) :
    (P * P.map (starRingEnd ℂ)).coeff (2 * d) = P.coeff d * star (P.coeff d) := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
  · rw [Polynomial.coeff_map]; rfl
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = 2 * d := Finset.mem_antidiagonal.mp hab
    have hcase : d + 1 ≤ a ∨ d + 1 ≤ b := by
      by_contra h
      push Not at h
      have ha : a = d := by omega
      have hb : b = d := by omega
      exact hne (Prod.ext ha hb)
    rcases hcase with ha | hb
    · rw [hP a ha, zero_mul]
    · rw [Polynomial.coeff_map, hP b hb, map_zero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

private lemma coeff_mul_conj_above {P : Polynomial ℂ} {d N : ℕ}
    (hP : ∀ n, d + 1 ≤ n → P.coeff n = 0) (hN : 2 * d < N) :
    (P * P.map (starRingEnd ℂ)).coeff N = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
  have hsum : a + b = N := Finset.mem_antidiagonal.mp hab
  by_cases ha : d + 1 ≤ a
  · rw [hP a ha, zero_mul]
  · have hb : d + 1 ≤ b := by omega
    rw [Polynomial.coeff_map, hP b hb, map_zero, mul_zero]

private lemma exists_angle_Ico_exp_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ φ ∈ Set.Ico (-Real.pi) Real.pi, Complex.exp (Complex.I * (φ : ℂ)) = z := by
  by_cases hpi : Complex.arg z = Real.pi
  · refine ⟨-Real.pi, ⟨le_refl _, by linarith [Real.pi_pos]⟩, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, hpi] at h1
    have h2 : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      have ha : Complex.I * ((-Real.pi : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [ha, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [h2, h1]
  · refine ⟨Complex.arg z, ⟨le_of_lt (Complex.neg_pi_lt_arg z),
      lt_of_le_of_ne (Complex.arg_le_pi z) hpi⟩, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    rw [mul_comm Complex.I (Complex.arg z : ℂ), h1]

private lemma exists_half_angle_Ico {p q : ℂ} (hnorm : ‖p‖ = ‖q‖) :
    ∃ φ ∈ Set.Ico (-Real.pi) Real.pi,
      Complex.exp (-(Complex.I * (φ : ℂ))) * p = Complex.exp (Complex.I * (φ : ℂ)) * q := by
  by_cases hq : q = 0
  · subst hq
    rw [norm_zero, norm_eq_zero] at hnorm
    subst hnorm
    exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, by simp⟩
  · set u : ℂ := p / q
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hq)]
    set φ : ℝ := Complex.arg u / 2
    have hφ_mem : φ ∈ Set.Ico (-Real.pi) Real.pi := by
      have h1 := Complex.neg_pi_lt_arg u
      have h2 := Complex.arg_le_pi u
      have hpi := Real.pi_pos
      exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
    refine ⟨φ, hφ_mem, ?_⟩
    have hexp2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = u := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = (Complex.arg u : ℂ) * Complex.I := by
        dsimp [φ]; push_cast; ring
      rw [harg]
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at h
      exact h
    have hmul : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) * q = p := by
      rw [hexp2]
      exact div_mul_cancel₀ p hq
    have hinv : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc
      Complex.exp (-(Complex.I * (φ : ℂ))) * p
        = Complex.exp (-(Complex.I * (φ : ℂ))) *
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) * q) := by
          rw [hmul]
      _ = (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) *
            (Complex.exp (Complex.I * (φ : ℂ)) * q) := by ring
      _ = Complex.exp (Complex.I * (φ : ℂ)) * q := by rw [hinv, one_mul]

/-- Inductive core of the QSP theorem working for all `d : ℕ` (including `d = 0`). -/
theorem qsp_theorem_all :
    ∀ (d : ℕ) (P Q : Polynomial ℂ),
      (∀ n, d + 1 ≤ n → P.coeff n = 0) →
      (∀ n, d ≤ n → Q.coeff n = 0) →
      HasParity P d →
      HasParity Q (d + 1) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) →
      ∃ Φ : Fin (d + 1) → ℝ,
        (∀ k, Φ k ∈ Set.Ico (-Real.pi) Real.pi) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          qspUnitaryY d Φ x = Matrix.of fun (i j : Fin 2) ↦ match i, j with
            | 0, 0 => P.eval (x : ℂ)
            | 0, 1 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ)
            | 1, 0 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q.eval (x : ℂ))
            | 1, 1 => star (P.eval (x : ℂ))
  | 0, P, Q, hPdeg, hQdeg, _, _, hunit => by
    have hQ0 : Q = 0 := by
      ext n; exact hQdeg n (Nat.zero_le n)
    have hPconst : P = Polynomial.C (P.coeff 0) := by
      ext n
      cases n with
      | zero => simp
      | succ m => rw [Polynomial.coeff_C_succ, hPdeg (m + 1) (by omega)]
    have hnorm0 : ‖P.coeff 0‖ = 1 := by
      have h0 := hunit 0 ⟨by norm_num, by norm_num⟩
      rw [hPconst, hQ0] at h0
      simp only [Polynomial.eval_C, Polynomial.eval_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero] at h0
      nlinarith [norm_nonneg (P.coeff 0)]
    obtain ⟨φ, hφ_mem, hφ_exp⟩ := exists_angle_Ico_exp_eq hnorm0
    refine ⟨fun _ ↦ φ, fun _ ↦ hφ_mem, fun x _ ↦ ?_⟩
    rw [qspUnitaryY_eq_qspChain_signalX, qspChain_zero, hPconst, hQ0]
    have hstar : Complex.exp (-(Complex.I * (φ : ℂ))) = star (P.coeff 0) := by
      rw [← hφ_exp, RCLike.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I]
    ext i j
    rw [pauliZRot_apply]
    fin_cases i <;> fin_cases j <;> simp [hφ_exp, hstar]
  | d + 1, P, Q, hPdeg, hQdeg, hPpar, hQpar, hunit => by
    have hid : P * P.map (starRingEnd ℂ) +
        (1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 :=
      poly_norm_identity hunit
    set p : ℂ := P.coeff (d + 1)
    set q : ℂ := Q.coeff d
    have hnorm_eq : ‖p‖ = ‖q‖ := by
      have hcoeff := congrArg (fun R : Polynomial ℂ ↦ R.coeff (2 * d + 2)) hid
      rw [Polynomial.coeff_add, Polynomial.coeff_one] at hcoeff
      have hne0 : (2 * d + 2 : ℕ) ≠ 0 := by omega
      simp only [hne0, ite_false] at hcoeff
      have hPtop : (P * P.map (starRingEnd ℂ)).coeff (2 * d + 2) = p * star p := by
        simpa [p, mul_add] using coeff_mul_conj_top (P := P) (d := d + 1) hPdeg
      have hQterm : ((1 - Polynomial.X ^ 2) * (Q * Q.map (starRingEnd ℂ))).coeff (2 * d + 2) =
          -(q * star q) := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub,
          coeff_mul_conj_above (P := Q) (d := d) hQdeg (by omega), zero_sub,
          Polynomial.coeff_X_pow_mul, coeff_mul_conj_top (P := Q) (d := d) hQdeg]
      rw [hPtop, hQterm, mul_star_eq_norm_sq, mul_star_eq_norm_sq] at hcoeff
      have hre := congrArg Complex.re hcoeff
      simp only [← Complex.ofReal_pow, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.zero_re] at hre
      nlinarith [norm_nonneg p, norm_nonneg q]
    obtain ⟨φ, hφ_mem, hcancel⟩ := exists_half_angle_Ico hnorm_eq
    set c : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    set cstar : ℂ := Complex.exp (-(Complex.I * (φ : ℂ)))
    have hcc : c * cstar = 1 := by
      dsimp [c, cstar]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hc_star : star c = cstar := by
      dsimp [c, cstar]; rw [← Complex.exp_conj]; simp
    set P' : Polynomial ℂ :=
      Polynomial.C cstar * (Polynomial.X * P) + Polynomial.C c * ((1 - Polynomial.X ^ 2) * Q)
    set Q' : Polynomial ℂ :=
      Polynomial.C c * (Polynomial.X * Q) - Polynomial.C cstar * P
    have hP'par : HasParity P' d := by
      refine hasParity_add ?_ ?_
      · refine hasParity_C_mul cstar ?_
        exact hasParity_mod_eq (hasParity_mul hasParity_X hPpar) (by omega)
      · refine hasParity_C_mul c ?_
        have h1x2 : HasParity (1 - Polynomial.X ^ 2 : Polynomial ℂ) 0 := by
          refine hasParity_sub (hasParity_C 1) ?_
          rw [sq]
          exact hasParity_mod_eq (hasParity_mul hasParity_X hasParity_X) (by omega)
        exact hasParity_mod_eq (hasParity_mul h1x2 hQpar) (by omega)
    have hQ'par : HasParity Q' (d + 1) := by
      refine hasParity_sub ?_ (hasParity_C_mul cstar hPpar)
      refine hasParity_C_mul c ?_
      exact hasParity_mod_eq (hasParity_mul hasParity_X hQpar) (by omega)
    have hP'deg : ∀ n, d + 1 ≤ n → P'.coeff n = 0 := by
      intro n hn
      by_cases h1 : n = d + 1
      · subst h1
        exact (hasParity_iff _ _).mp hP'par (d + 1) (by omega)
      · by_cases h2 : n = d + 2
        · subst h2
          simp only [P', Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
            sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul]
          rw [hQdeg (d + 2) (by omega), zero_sub, mul_neg]
          linear_combination hcancel
        · have hge : d + 3 ≤ n := by omega
          rcases Nat.exists_eq_add_of_le' hge with ⟨m, rfl⟩
          simp only [P', Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, one_mul,
            Polynomial.coeff_sub]
          have h1' : (Polynomial.X * P).coeff (m + (d + 3)) = P.coeff (m + d + 2) := by
            have heq : m + (d + 3) = (m + d + 2) + 1 := by omega
            rw [heq, Polynomial.coeff_X_mul]
          have h2' : (Polynomial.X ^ 2 * Q).coeff (m + (d + 3)) = Q.coeff (m + d + 1) := by
            have heq : m + (d + 3) = (m + d + 1) + 2 := by omega
            rw [heq, Polynomial.coeff_X_pow_mul]
          rw [h1', h2', hPdeg (m + d + 2) (by omega), hQdeg (m + (d + 3)) (by omega),
            hQdeg (m + d + 1) (by omega)]
          simp
    have hQ'deg : ∀ n, d ≤ n → Q'.coeff n = 0 := by
      intro n hn
      by_cases h1 : n = d
      · subst h1
        exact (hasParity_iff _ _).mp hQ'par n (by omega)
      · by_cases h2 : n = d + 1
        · subst h2
          simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          linear_combination -hcancel
        · have hge : d + 2 ≤ n := by omega
          rcases Nat.exists_eq_add_of_le' hge with ⟨m, rfl⟩
          simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have h1' : (Polynomial.X * Q).coeff (m + (d + 2)) = Q.coeff (m + d + 1) := by
            have heq : m + (d + 2) = (m + d + 1) + 1 := by omega
            rw [heq, Polynomial.coeff_X_mul]
          rw [h1', hQdeg (m + d + 1) (by omega), hPdeg (m + (d + 2)) (by omega)]
          simp
    have hunit' : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 = 1 := by
      intro x hx
      have hC : ((‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have hP'val : P'.eval (x : ℂ) =
            cstar * (x : ℂ) * P.eval (x : ℂ) + c * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
          simp [P', mul_assoc]
        have hQ'val : Q'.eval (x : ℂ) =
            c * (x : ℂ) * Q.eval (x : ℂ) - cstar * P.eval (x : ℂ) := by
          simp [Q', mul_assoc]
        have hcs_star : star cstar = c := by rw [← hc_star, star_star]
        have hx_star : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
        have huC : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
          exact_mod_cast hunit x hx
        push_cast at huC ⊢
        rw [← mul_star_eq_norm_sq, ← mul_star_eq_norm_sq, hP'val, hQ'val]
        rw [← mul_star_eq_norm_sq, ← mul_star_eq_norm_sq] at huC
        simp only [star_add, star_sub, star_mul', star_one, star_pow, hc_star, hcs_star, hx_star]
        linear_combination
          (P.eval (x : ℂ) * star (P.eval (x : ℂ)) +
            (1 - (x : ℂ) ^ 2) * (Q.eval (x : ℂ) * star (Q.eval (x : ℂ)))) * hcc + huC
      exact_mod_cast hC
    obtain ⟨Φ', hΦ'_mem, hΦ'_eq⟩ := qsp_theorem_all d P' Q' hP'deg hQ'deg hP'par hQ'par hunit'
    let Φ : Fin (d + 2) → ℝ := Fin.snoc Φ' φ
    have hΦ_mem : ∀ k, Φ k ∈ Set.Ico (-Real.pi) Real.pi := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa [Φ] using hφ_mem
      · intro j; simpa [Φ] using hΦ'_mem j
    refine ⟨Φ, hΦ_mem, fun x hx ↦ ?_⟩
    rw [qspUnitaryY_eq_qspChain_signalX, qspChain_succ]
    have hcast : (fun k : Fin (d + 1) ↦ Φ k.castSucc) = Φ' := by
      ext k; simp [Φ]
    have hlast : Φ (Fin.last (d + 1)) = φ := by simp [Φ]
    rw [hcast, hlast, ← qspUnitaryY_eq_qspChain_signalX, hΦ'_eq x hx]
    have hP'val : P'.eval (x : ℂ) =
        cstar * (x : ℂ) * P.eval (x : ℂ) + c * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
      simp [P', mul_assoc]
    have hQ'val : Q'.eval (x : ℂ) =
        c * (x : ℂ) * Q.eval (x : ℂ) - cstar * P.eval (x : ℂ) := by
      simp [Q', mul_assoc]
    have hcs_star : star cstar = c := by rw [← hc_star, star_star]
    have hx_star : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    have hss : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
      have hr : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
        Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      exact_mod_cast hr
    have hIs2 : (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ 2 = -(1 - (x : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq, hss]; ring
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, qspSignalX_apply,
      pauliZRot_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [mul_zero, add_zero, zero_add]
    · change (P'.eval (x : ℂ) * (x : ℂ) +
          Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q'.eval (x : ℂ) *
            (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))) * c = P.eval (x : ℂ)
      rw [hP'val, hQ'val]
      linear_combination
        P.eval (x : ℂ) * hcc +
        (c * (x : ℂ) * Q.eval (x : ℂ) - cstar * P.eval (x : ℂ)) * c * hIs2
    · change (P'.eval (x : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) +
          Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q'.eval (x : ℂ) * (x : ℂ)) * cstar =
        Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ)
      rw [hP'val, hQ'val]
      linear_combination
        Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ) * hcc
    · change (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q'.eval (x : ℂ)) * (x : ℂ) +
          star (P'.eval (x : ℂ)) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))) * c =
        Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q.eval (x : ℂ))
      rw [hP'val, hQ'val]
      simp only [star_add, star_sub, star_mul', star_one, star_pow, hc_star, hcs_star, hx_star]
      linear_combination
        Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q.eval (x : ℂ)) * hcc
    · change (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q'.eval (x : ℂ)) *
            (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) +
          star (P'.eval (x : ℂ)) * (x : ℂ)) * cstar = star (P.eval (x : ℂ))
      rw [hP'val, hQ'val]
      simp only [star_add, star_sub, star_mul', star_one, star_pow, hc_star, hcs_star, hx_star]
      linear_combination
        star (P.eval (x : ℂ)) * hcc +
        (cstar * (x : ℂ) * star (Q.eval (x : ℂ)) - c * star (P.eval (x : ℂ))) * cstar * hIs2

/-- **Quantum Signal Processing Theorem** (Low–Chuang / Gilyén et al. Theorem 3, Eq. `eq:qsp`
with `d` signal factors matching Figure 1, `main.tex:385-437`): for any `d > 0` and complex
polynomials `P, Q` with `deg P ≤ d`, `deg Q ≤ d - 1`, `HasParity P d`, `HasParity Q (d - 1)`,
and `|P(x)|² + (1 - x²) |Q(x)|² = 1` on `[-1, 1]`, there exist phase factors
`Φ : Fin (d + 1) → [-π, π)` such that `qspUnitaryY d Φ x` realizes the QSP matrix with top-left
entry `P(x)` and top-right entry `i √(1 - x²) Q(x)` for all `x ∈ [-1, 1]`. -/
theorem qsp_theorem {d : ℕ} (hd : 0 < d) {P Q : Polynomial ℂ}
    (hPdeg : P.natDegree ≤ d) (hQdeg : Q.natDegree ≤ d - 1)
    (hPpar : HasParity P d) (hQpar : HasParity Q (d - 1))
    (hunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    ∃ Φ : Fin (d + 1) → ℝ,
      (∀ k, Φ k ∈ Set.Ico (-Real.pi) Real.pi) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        qspUnitaryY d Φ x = Matrix.of fun (i j : Fin 2) ↦ match i, j with
          | 0, 0 => P.eval (x : ℂ)
          | 0, 1 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * Q.eval (x : ℂ)
          | 1, 0 => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * star (Q.eval (x : ℂ))
          | 1, 1 => star (P.eval (x : ℂ)) := by
  refine qsp_theorem_all d P Q ?_ ?_ hPpar (hasParity_mod_eq hQpar (by omega)) hunit
  · intro n hn
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro n hn
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Formalization Note 3a Witness** (Eq. `eq:qsp`, `main.tex:401`): the literal product written
in Eq. `eq:qsp` has only `d - 1` factors of `W(x)`, so at `d = 1` it is constant in `x` and
cannot realize the valid degree-1 QSP pair `(P, Q) = (X, 1)`. -/
theorem counterexample_qsp_literal_eq_401 :
    let P : Polynomial ℂ := Polynomial.X
    let Q : Polynomial ℂ := 1
    P.natDegree ≤ 1 ∧ Q.natDegree ≤ 0 ∧ HasParity P 1 ∧ HasParity Q 0 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) ∧
    ¬ ∃ Φ : Fin 2 → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspLiteralEq401 1 Φ x 0 0 = P.eval (x : ℂ) := by
  refine ⟨by simp, by simp, hasParity_X, hasParity_C 1, ?_, ?_⟩
  · intro x _
    simp [Complex.norm_real]
  · rintro ⟨Φ, hΦ⟩
    have h0 := hΦ 0 ⟨by norm_num, by norm_num⟩
    have h1 := hΦ 1 ⟨by norm_num, by norm_num⟩
    rw [qspLiteralEq401_one] at h0 h1
    simp only [Polynomial.eval_X, Complex.ofReal_zero, Complex.ofReal_one] at h0 h1
    rw [h0] at h1
    norm_num at h1

end QspTheorem

end Papers.arxiv_2501_05286

end
