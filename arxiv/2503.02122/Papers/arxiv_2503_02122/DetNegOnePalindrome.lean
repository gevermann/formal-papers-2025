module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.NegativeCFShape

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Palindromicity and Positivity of $q$-Traces in Determinant $-1$

Formalizes Theorem `\ref{thm:palindrome}` and the worked example $M = N R^2 S R^2 S R^3 S$ of
Section 2.3 of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`) under standard Lean axioms,
establishing universal palindromicity and cyclotomic divisibility by $t = q^2 - q + 1$, the sharp
characterization $|\mathrm{Tr}(M)| \ge 2$ of pure-sign $q$-traces before dividing by $t$,
pure-sign positivity of $\mathrm{Tr}(M_q)/t$ whenever $\mathrm{Tr}(M) \ne 0$ (covering the
$|\mathrm{Tr}(M)| = 1$ boundary case where $\mathrm{Tr}(N_q R_q S_q) = -q^{-1} t$), and the
zero-trace reflection case $\mathrm{Tr}(M) = 0$.

## Main declarations

* `hjWMat`, `hjWMat_mul_transpose_hjQStep`, `hjWMat_mul_transpose_hjQMatrix`,
  `hjQ_reverse_relations`, `qTrace_hjQNqMat_reverse`.
* `tauLaurent`, `tauLambda`, `invert_qTrace_hjQNqMat`, `tLaurent_dvd_qTrace_hjQNqMat`,
  `qTrace_det_neg_one_palindromic`.
* `LaurentNonnegCoeffs`, `LaurentNonposCoeffs`, `LaurentPureSign`, `qTrace_move_head`,
  `qTrace_zero_cons_cons`, `qTrace_append_c_one_one`, `qTrace_append_c_one`,
  `qTrace_det_neg_one_pureSign_iff`, `qTrace_div_t_pureSign_iff_trace_ne_zero`.
* `qTrace_reflNeg_eq_zero`, `qTrace_abs_one_mixed_signs`.
* `matExNonUnimodal`, `hjQ_example_non_unimodal`.

## Source correspondence

* Section 2.3 (lines 808–1019), Theorem `\ref{thm:palindrome}` (lines 813–816, proof lines
  834–999), and Example $M = N R^2 S R^2 S R^3 S$ (lines 1002–1019) of `arXiv:2503.02122v2`
  (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial
open scoped Matrix MatrixGroups

private lemma ringHom_map_trace {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) : f M.trace = (M.map f).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl

private lemma scalar_mul_trace {R : Type*} [CommRing R] (u : Rˣ)
    (A : Matrix (Fin 2) (Fin 2) R) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) R) * A).trace =
      (u : R) * A.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar]; ring

private lemma mul_scalar_trace {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (u : Rˣ) :
    (A * (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) R)).trace =
      (u : R) * A.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar]; ring

private lemma one_sub_T_one_mul_qIntLaurent (c : ℤ) :
    (1 - T 1 : ℤ[T;T⁻¹]) * qIntLaurent c = 1 - T c := by
  have h := sub_one_mul_qIntZ qLaurentUnit c
  rw [val_qLaurentUnit, val_qLaurentUnit_zpow, ← qIntLaurent_def] at h
  linear_combination -h

private lemma T_mul_T (a b : ℤ) : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (T_add a b).symm

/-! ### 1. Matrix Reversal Symmetry and LM-G Equations -/

/-- Symmetric intertwining matrix `W = [[1, 1 - q], [1 - q, -q]]` over `ℤ[q, q⁻¹]` with
`det(W) = -t`, intertwining `(M_q(cs))ᵀ` with `M_q(cs.reverse)`. -/
noncomputable def hjWMat : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![1, 1 - T 1; 1 - T 1, -T 1]

theorem hjWMat_def : hjWMat = !![(1 : ℤ[T;T⁻¹]), 1 - T 1; 1 - T 1, -T 1] := by rfl

@[simp, grind =]
theorem hjWMat_apply (i j : Fin 2) :
    hjWMat i j =
      match i, j with | 0, 0 => 1 | 0, 1 => 1 - T 1 | 1, 0 => 1 - T 1 | 1, 1 => -T 1 := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem det_hjWMat : hjWMat.det = -tLaurent := by
  have hT2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := T_mul_T 1 1
  rw [Matrix.det_fin_two, tLaurent_def]
  simp only [Fin.isValue, hjWMat_apply]
  linear_combination -hT2

theorem hjWMat_mul_transpose_hjQStep (c : ℤ) :
    hjWMat * (hjQStep c)ᵀ = hjQStep c * hjWMat := by
  have hq := one_sub_T_one_mul_qIntLaurent c
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (c - 1) = T c := by rw [T_mul_T]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, hjWMat_apply, hjQStep_apply, mul_one, one_mul, mul_zero,
      zero_mul, add_zero]
  · ring
  · rw [mul_comm (qIntLaurent c), hq, neg_mul_neg, mul_comm (T (c - 1)), hT]; ring
  · linear_combination hq + hT

theorem hjWMat_mul_hjQNqMat_transpose : hjWMat * hjQNqMatᵀ = hjQNqMat * hjWMat := by
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, hjWMat_apply, hjQNqMat_apply, mul_one, one_mul]
  · ring
  · linear_combination -h1m1
  · linear_combination h1m1
  · ring

theorem hjWMat_mul_transpose_hjQMatrix (cs : List ℤ) :
    hjWMat * (hjQMatrix cs)ᵀ = hjQMatrix cs.reverse * hjWMat := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    rw [hjQMatrix_cons, Matrix.transpose_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      hjWMat_mul_transpose_hjQStep, ← Matrix.mul_assoc, List.reverse_cons, hjQMatrix_append,
      hjQMatrix_singleton]

/-- The three Leclere–Morier-Genoud reversal relations (equations (1)–(3) in the proof of
Theorem `\ref{thm:palindrome}`, lines 877–883 of `quantized_symmetriesv4.tex`) relating
`M_q(cs)` and `M_q(cs.reverse)`. -/
theorem hjQ_reverse_relations (cs : List ℤ) :
    let M := hjQMatrix cs
    let Mt := hjQMatrix cs.reverse
    M 0 0 + M 1 1 = Mt 0 0 + Mt 1 1 ∧
      M 1 0 - T 1 * M 0 1 = Mt 1 0 - T 1 * Mt 0 1 ∧
      M 0 0 + M 0 1 - M 1 0 = Mt 0 0 + Mt 0 1 - Mt 1 0 := by
  intro M Mt
  let adjW : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![-T 1, T 1 - 1; T 1 - 1, 1]
  have ht : tLaurent = (T 1 : ℤ[T;T⁻¹]) ^ 2 - T 1 + 1 := by
    rw [tLaurent_def, sq, T_mul_T]; norm_num
  have hWadj : hjWMat * adjW = (-tLaurent : ℤ[T;T⁻¹]) • 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        hjWMat_apply, adjW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ht] <;> ring
  have hconj : (-tLaurent : ℤ[T;T⁻¹]) • Mt = hjWMat * Mᵀ * adjW := by
    calc (-tLaurent : ℤ[T;T⁻¹]) • Mt = Mt * (hjWMat * adjW) := by
          rw [hWadj, Matrix.mul_smul, Matrix.mul_one]
      _ = (Mt * hjWMat) * adjW := (Matrix.mul_assoc _ _ _).symm
      _ = hjWMat * Mᵀ * adjW := by rw [← hjWMat_mul_transpose_hjQMatrix]
  have h00 := congrFun₂ hconj 0 0; have h01 := congrFun₂ hconj 0 1
  have h10 := congrFun₂ hconj 1 0; have h11 := congrFun₂ hconj 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, hjWMat_apply, adjW, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hneg : (-tLaurent : ℤ[T;T⁻¹]) ≠ 0 := neg_ne_zero.mpr tLaurent_ne_zero
  refine ⟨mul_left_cancel₀ hneg ?_, mul_left_cancel₀ hneg ?_, mul_left_cancel₀ hneg ?_⟩
  · linear_combination -(h00 + h11) - (M 0 0 + M 1 1) * ht
  · linear_combination -(h10 - T 1 * h01) - (M 1 0 - T 1 * M 0 1) * ht
  · linear_combination -(h00 + h01 - h10) - (M 0 0 + M 0 1 - M 1 0) * ht

/-- Reversal invariance of the determinant-`-1` $q$-trace:
`Tr(N_q M_q(cs)) = Tr(N_q M_q(cs.reverse))`. -/
theorem qTrace_hjQNqMat_reverse (cs : List ℤ) :
    (hjQNqMat * hjQMatrix cs).trace = (hjQNqMat * hjQMatrix cs.reverse).trace := by
  have hW := hjWMat_mul_transpose_hjQMatrix cs
  have h00 := congrFun₂ hW 0 0; have h11 := congrFun₂ hW 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hjWMat_apply] at h00 h11
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply]
  linear_combination -h00 - T (-1) * h11 -
    (hjQMatrix cs 1 0 - hjQMatrix cs.reverse 1 0 +
      (hjQMatrix cs 1 1 - hjQMatrix cs.reverse 1 1)) * h1m1

/-! ### 2. `tauLaurent`, `tauLambda`, Universal Palindromicity, and `t`-Divisibility -/

/-- Ring involution `τ : ℤ[q, q⁻¹] →+* ℤ[q, q⁻¹]` sending `q^n ↦ q^{-n}`. -/
noncomputable def tauLaurent : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  LaurentPolynomial.invert.toRingHom

theorem tauLaurent_def : tauLaurent = LaurentPolynomial.invert.toRingHom := by rfl

@[simp, grind =]
theorem tauLaurent_T (n : ℤ) : tauLaurent (T n) = T (-n) := LaurentPolynomial.invert_T n

@[grind =]
theorem tauLaurent_C (c : ℤ) : tauLaurent (LaurentPolynomial.C c) = LaurentPolynomial.C c :=
  LaurentPolynomial.invert_C c

@[simp, grind =]
theorem tauLaurent_involutive (f : ℤ[T;T⁻¹]) : tauLaurent (tauLaurent f) = f :=
  LaurentPolynomial.involutive_invert f

theorem tauLaurent_tLaurent : tauLaurent tLaurent = T (-2) * tLaurent := by
  have ht1 : (T (-2) : ℤ[T;T⁻¹]) * T 2 = 1 := by rw [T_mul_T]; simp
  have ht2 : (T (-2) : ℤ[T;T⁻¹]) * T 1 = T (-1) := by rw [T_mul_T]; norm_num
  rw [tLaurent_def, map_add, map_sub, map_one, tauLaurent_T, tauLaurent_T, mul_add, mul_sub,
    mul_one, ht1, ht2]; ring

theorem tauLaurent_qIntLaurent (c : ℤ) :
    tauLaurent (qIntLaurent c) = T (1 - c) * qIntLaurent c := by
  have hu : Units.map tauLaurent.toMonoidHom qLaurentUnit = qLaurentUnit⁻¹ := by
    ext; simp [val_qLaurentUnit, val_qLaurentUnit_inv]
  rw [qIntLaurent_def, map_qIntZ, hu, qIntZ_inv, val_qLaurentUnit_zpow, ← qIntLaurent_def]

private lemma reflNeg_laurent_sq :
    hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹]) *
      hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹]) = 1 := by
  rw [← Matrix.map_mul, hjReflNegMat_sq]
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

theorem transpose_map_tauLaurent_hjQStep (c : ℤ) :
    (hjQStep c)ᵀ.map tauLaurent =
      (T (1 - c) : ℤ[T;T⁻¹]) •
        (hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹]) * hjQStep c *
          hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹])) := by
  have hT : (T (1 - c) : ℤ[T;T⁻¹]) * T (c - 1) = 1 := by
    rw [T_mul_T, show 1 - c + (c - 1) = 0 by omega, T_zero]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hjReflNegMat_apply,
      hjQStep_apply, map_neg, map_one, map_zero, tauLaurent_T, tauLaurent_qIntLaurent, neg_sub,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_neg, mul_neg, neg_mul,
      neg_zero]
  exact hT.symm

theorem transpose_map_tauLaurent_hjQMatrix (cs : List ℤ) :
    (hjQMatrix cs)ᵀ.map tauLaurent =
      (T (-hjQExpSum cs) : ℤ[T;T⁻¹]) •
        (hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹]) * hjQMatrix cs.reverse *
          hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹])) := by
  set Ncl := hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹])
  induction cs with
  | nil =>
    simp only [hjQMatrix_nil, Matrix.transpose_one, List.reverse_nil, hjQExpSum_nil, neg_zero,
      T_zero, one_smul, Matrix.mul_one]
    rw [reflNeg_laurent_sq]
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  | cons c rest ih =>
    rw [hjQMatrix_cons, Matrix.transpose_mul, Matrix.map_mul, ih,
      transpose_map_tauLaurent_hjQStep, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← T_add,
      hjQExpSum_cons, show -hjQExpSum rest + (1 - c) = -(c - 1 + hjQExpSum rest) by omega,
      List.reverse_cons, hjQMatrix_append, hjQMatrix_singleton]
    congr 1
    calc (Ncl * hjQMatrix rest.reverse * Ncl) * (Ncl * hjQStep c * Ncl)
        = Ncl * hjQMatrix rest.reverse * (Ncl * Ncl) * hjQStep c * Ncl := by
            simp only [Matrix.mul_assoc]
      _ = Ncl * (hjQMatrix rest.reverse * hjQStep c) * Ncl := by
            rw [reflNeg_laurent_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem transpose_map_tauLaurent_hjQNqMat :
    hjQNqMatᵀ.map tauLaurent =
      hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹]) * hjQNqMat *
        hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹]) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hjReflNegMat_apply, hjQNqMat_apply]

/-- Functional palindromicity equation for `(hjQNqMat * hjQMatrix cs).trace`:
`invert (Tr(N_q M_q(cs))) = q^{-∑(cᵢ - 1)} Tr(N_q M_q(cs))`. -/
theorem invert_qTrace_hjQNqMat (cs : List ℤ) :
    LaurentPolynomial.invert (hjQNqMat * hjQMatrix cs).trace =
      T (-hjQExpSum cs) * (hjQNqMat * hjQMatrix cs).trace := by
  set Ncl := hjReflNegMat.map (Int.castRingHom ℤ[T;T⁻¹])
  change tauLaurent (hjQNqMat * hjQMatrix cs).trace = _
  nth_rw 1 [← Matrix.trace_transpose (hjQNqMat * hjQMatrix cs)]
  rw [Matrix.transpose_mul, ringHom_map_trace, Matrix.map_mul, transpose_map_tauLaurent_hjQMatrix,
    transpose_map_tauLaurent_hjQNqMat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have heq : Ncl * hjQMatrix cs.reverse * Ncl * (Ncl * hjQNqMat * Ncl) =
      Ncl * (hjQMatrix cs.reverse * hjQNqMat * Ncl) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ncl Ncl, reflNeg_laurent_sq, Matrix.one_mul]
  rw [heq, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, reflNeg_laurent_sq,
    Matrix.mul_one, Matrix.trace_mul_comm, ← qTrace_hjQNqMat_reverse cs]

private lemma tLaurent_mul_qIntLaurent (c : ℤ) :
    tLaurent * qIntLaurent c = qIntLaurent c + T (c + 1) - T 1 := by
  have hq : (T 1 - 1 : ℤ[T;T⁻¹]) * qIntLaurent c = T c - 1 := by
    rw [qIntLaurent_def]
    simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit c
  have h1 : (T 1 : ℤ[T;T⁻¹]) * T c = T (c + 1) := by rw [T_mul_T, add_comm]
  have ht : tLaurent = (T 1 : ℤ[T;T⁻¹]) * (T 1 - 1) + 1 := by
    rw [tLaurent_def, mul_sub, mul_one, T_mul_T, show (1 : ℤ) + 1 = 2 by norm_num]
  rw [ht]; linear_combination T 1 * hq + h1

private lemma tLaurent_mul_T_one_add_one :
    (T 1 + 1 : ℤ[T;T⁻¹]) * tLaurent = T 3 + 1 := by
  have h1 : (T 1 : ℤ[T;T⁻¹]) * T 2 = T 3 := T_mul_T 1 2
  have h2 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := T_mul_T 1 1
  rw [tLaurent_def]; linear_combination h1 - h2

private lemma hjQMatrix_mod_tLaurent_eigenvec (cs : List ℤ) :
    let M := hjQMatrix cs
    ∃ k₀ k₁ : ℤ[T;T⁻¹],
      -M 0 0 + T 2 * M 0 1 = -T (cs.length : ℤ) + tLaurent * k₀ ∧
        -M 1 0 + T 2 * M 1 1 = T ((cs.length : ℤ) + 2) + tLaurent * k₁ := by
  induction cs with
  | nil => exact ⟨0, 0, by simp [T_zero], by simp⟩
  | cons c rest ih =>
    obtain ⟨k₀, k₁, hk₀, hk₁⟩ := ih
    set L : ℤ := (rest.length : ℤ)
    have hq := (tLaurent_mul_qIntLaurent c).symm
    have hT3 := tLaurent_mul_T_one_add_one.symm
    have hM0 (j : Fin 2) : hjQMatrix (c :: rest) 0 j =
        qIntLaurent c * hjQMatrix rest 0 j - T (c - 1) * hjQMatrix rest 1 j := by
      rw [hjQMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp [hjQStep_apply]; ring
    have hM1 (j : Fin 2) : hjQMatrix (c :: rest) 1 j = hjQMatrix rest 0 j := by
      rw [hjQMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp [hjQStep_apply]
    have hTc : (T (c - 1) : ℤ[T;T⁻¹]) * T (L + 2) = T L * T (c + 1) := by
      rw [T_mul_T, T_mul_T]; congr 1; omega
    have hTL1 : (T L : ℤ[T;T⁻¹]) * T 1 = T ((c :: rest).length : ℤ) := by
      rw [T_mul_T, List.length_cons, Nat.cast_succ]
    have hTL3 : (T L : ℤ[T;T⁻¹]) * T 3 = T (((c :: rest).length : ℤ) + 2) := by
      rw [T_mul_T, List.length_cons, Nat.cast_succ]; congr 1
    refine ⟨qIntLaurent c * k₀ - T (c - 1) * k₁ - T L * qIntLaurent c,
      k₀ - T L * (T 1 + 1), ?_, ?_⟩
    · rw [hM0 0, hM0 1]
      linear_combination qIntLaurent c * hk₀ - T (c - 1) * hk₁ - hTc - T L * hq - hTL1
    · rw [hM1 0, hM1 1]; linear_combination hk₀ + hTL3 - T L * hT3

/-- Cyclotomic divisibility: `t = q^2 - q + 1` divides `Tr(N_q M_q(cs))` for every `cs`. -/
theorem tLaurent_dvd_qTrace_hjQNqMat (cs : List ℤ) :
    tLaurent ∣ (hjQNqMat * hjQMatrix cs).trace := by
  obtain ⟨a₀, a₁, ha₀, ha₁⟩ := hjQMatrix_mod_tLaurent_eigenvec cs
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  have h2m1 : (T 2 : ℤ[T;T⁻¹]) * T (-1) = T 1 := by rw [T_mul_T]; norm_num
  have hT21 : (T 1 : ℤ[T;T⁻¹]) * T 2 = T 3 := T_mul_T 1 2
  have hT12 : (T 1 : ℤ[T;T⁻¹]) * T ((cs.length : ℤ) + 2) =
      T (cs.length : ℤ) * T 3 := by rw [T_mul_T, T_mul_T]; congr 1; omega
  have hT3 := tLaurent_mul_T_one_add_one.symm
  have hdecomp : hjQNqMat = !![-1, T 1; T 2, -T 3] +
      tLaurent • !![0, -T (-1); -1, T 1 + 1] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hjQNqMat_apply]
    · ring
    · rw [tLaurent_def]; linear_combination h2m1 - h1m1
    · rw [tLaurent_def]; ring
    · linear_combination hT3
  rw [hdecomp, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine dvd_add ⟨a₀ - T 1 * a₁ - T (cs.length : ℤ) * (T 1 + 1), ?_⟩ (dvd_mul_right _ _)
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination ha₀ - T 1 * ha₁ + hjQMatrix cs 1 1 * hT21 - hT12 - T (cs.length : ℤ) * hT3

/-- Invertibility of `τ(t)` in `Λ`, enabling the localization lift `tauLambda`. -/
theorem isUnit_laurentToLambda_tauLaurent_tLaurent :
    IsUnit (laurentToLambda (tauLaurent tLaurent)) := by
  rw [tauLaurent_tLaurent, map_mul, laurentToLambda_T, ← tElem_def, ← val_tUnit, ← Units.val_mul]
  exact Units.isUnit _

/-- Ring involution `τ : Λ →+* Λ` extending `τ : ℤ[q, q⁻¹] →+* ℤ[q, q⁻¹]` (`q ↦ q⁻¹`). -/
noncomputable def tauLambda : LambdaRing →+* LambdaRing :=
  IsLocalization.Away.lift tLaurent (g := laurentToLambda.comp tauLaurent)
    isUnit_laurentToLambda_tauLaurent_tLaurent

theorem tauLambda_def :
    tauLambda =
      IsLocalization.Away.lift tLaurent (g := laurentToLambda.comp tauLaurent)
        isUnit_laurentToLambda_tauLaurent_tLaurent := by rfl

@[simp, grind =]
theorem tauLambda_laurentToLambda (f : ℤ[T;T⁻¹]) :
    tauLambda (laurentToLambda f) = laurentToLambda (tauLaurent f) := by
  dsimp only [tauLambda]
  have h := IsLocalization.Away.lift_eq (S := LambdaRing) (x := tLaurent)
    (g := laurentToLambda.comp tauLaurent) isUnit_laurentToLambda_tauLaurent_tLaurent f
  simpa only [← laurentToLambda_def, RingHom.comp_apply] using h

@[simp, grind =]
theorem tauLambda_qElem :
    tauLambda qElem = ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) := by
  rw [qElem_def, tauLambda_laurentToLambda, tauLaurent_T, val_qUnit_inv]

@[grind =]
theorem tauLambda_qUnit_zpow (n : ℤ) :
    tauLambda ((qUnit ^ n : LambdaRingˣ) : LambdaRing) =
      ((qUnit ^ (-n) : LambdaRingˣ) : LambdaRing) := by
  rw [← laurentToLambda_T, tauLambda_laurentToLambda, tauLaurent_T, laurentToLambda_T]

@[simp, grind =]
theorem tauLambda_involutive (x : LambdaRing) : tauLambda (tauLambda x) = x := by
  have hcomp : tauLambda.comp tauLambda = RingHom.id LambdaRing := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tLaurent)
    refine RingHom.ext fun y ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, ← laurentToLambda_def,
      tauLambda_laurentToLambda, tauLaurent_involutive]
  exact RingHom.congr_fun hcomp x

private lemma coeff_toLaurent_natCast (P : ℤ[X]) (n : ℕ) :
    (Polynomial.toLaurent P).coeff (n : ℤ) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add]
    change (Polynomial.toLaurent p).coeff (n : ℤ) + (Polynomial.toLaurent q).coeff (n : ℤ) = _
    rw [hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X, T_pow, mul_one, LaurentPolynomial.coeff_C_mul,
      ← mul_one (T (m : ℤ)), coeff_T_mul, LaurentPolynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, show (n : ℤ) - m ≠ 0 by omega]

private lemma coeff_toLaurent_of_neg (P : ℤ[X]) {d : ℤ} (hd : d < 0) :
    (Polynomial.toLaurent P).coeff d = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (Polynomial.toLaurent p).coeff d + (Polynomial.toLaurent q).coeff d = 0
    rw [hp, hq, add_zero]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X, T_pow, mul_one, LaurentPolynomial.coeff_C_mul,
      ← mul_one (T (m : ℤ)), coeff_T_mul, LaurentPolynomial.coeff_one]
    simp [show d - (m : ℤ) ≠ 0 by omega]

private lemma exists_toLaurent_reverse_of_invert_eq {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) {k : ℤ}
    (hk : LaurentPolynomial.invert f = T k * f) :
    ∃ (a : ℤ) (P : ℤ[X]), P.reverse = P ∧ f = T a * Polynomial.toLaurent P := by
  have hsupp : f.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hs; apply hf; ext d; by_contra hd
    exact absurd (hs ▸ Finsupp.mem_support_iff.mpr hd) (Finset.notMem_empty d)
  let a : ℤ := f.coeff.support.min' hsupp
  have ha_ne : f.coeff a ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)
  have ha_min : ∀ d : ℤ, d < a → f.coeff d = 0 := fun d hd ↦ by
    by_contra hd0
    have hle : a ≤ d := Finset.min'_le f.coeff.support d (Finsupp.mem_support_iff.mpr hd0)
    omega
  let g : ℤ[T;T⁻¹] := T (-a) * f
  let P : ℤ[X] := g.trunc
  have hP_laur : Polynomial.toLaurent P = g := by
    ext d; rcases le_or_gt 0 d with hd | hd
    · lift d to ℕ using hd; rw [coeff_toLaurent_natCast]; rfl
    · rw [coeff_toLaurent_of_neg P hd, coeff_T_mul, sub_neg_eq_add]
      exact (ha_min (d + a) (by omega)).symm
  have hf_eq : f = T a * Polynomial.toLaurent P := by
    rw [hP_laur, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  have hP0 : P.coeff 0 ≠ 0 := by
    change g.coeff (0 : ℕ) ≠ 0
    rw [Nat.cast_zero, coeff_T_mul, sub_neg_eq_add, zero_add]; exact ha_ne
  have hP_ne0 : P ≠ 0 := fun h ↦ hP0 (by simp [h])
  have hinv_P : LaurentPolynomial.invert (Polynomial.toLaurent P) =
      T (2 * a + k) * Polynomial.toLaurent P := by
    nth_rw 1 [hP_laur]
    rw [map_mul, LaurentPolynomial.invert_T, neg_neg, hk, hf_eq, ← mul_assoc, ← mul_assoc,
      ← T_add, ← T_add]
    congr 2; omega
  have hdeg_le : ¬ (2 * a + k < -(P.natDegree : ℤ)) := fun hlt ↦ by
    have hlhs : (LaurentPolynomial.invert (Polynomial.toLaurent P)).coeff (2 * a + k) = 0 := by
      rw [LaurentPolynomial.invert_apply]
      lift -(2 * a + k) to ℕ using (by omega) with n hn
      rw [coeff_toLaurent_natCast]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hrhs : (T (2 * a + k) * Polynomial.toLaurent P).coeff (2 * a + k) = P.coeff 0 := by
      rw [coeff_T_mul, sub_self, ← Nat.cast_zero, coeff_toLaurent_natCast]
    rw [hinv_P, hrhs] at hlhs; exact hP0 hlhs
  have hdeg_ge : ¬ (-(P.natDegree : ℤ) < 2 * a + k) := fun hlt ↦ by
    have hlhs : (LaurentPolynomial.invert (Polynomial.toLaurent P)).coeff (-(P.natDegree : ℤ)) =
        P.leadingCoeff := by
      rw [LaurentPolynomial.invert_apply, neg_neg, coeff_toLaurent_natCast, Polynomial.leadingCoeff]
    have hrhs : (T (2 * a + k) * Polynomial.toLaurent P).coeff (-(P.natDegree : ℤ)) = 0 := by
      rw [coeff_T_mul]; exact coeff_toLaurent_of_neg P (by omega)
    rw [hinv_P, hrhs] at hlhs; exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne0 hlhs.symm
  have hk_eq : 2 * a + k = -(P.natDegree : ℤ) := by omega
  have hrev : Polynomial.toLaurent P.reverse = Polynomial.toLaurent P := by
    rw [LaurentPolynomial.toLaurent_reverse, hinv_P, hk_eq, mul_right_comm, ← T_add,
      neg_add_cancel, T_zero, one_mul]
  exact ⟨a, P, Polynomial.toLaurent_injective hrev, hf_eq⟩

private lemma gl2_eq_cs_trace {cs : List ℤ} {M : PGL(2, ℤ)}
    (hcs : M = ModularGroup.pglN * hjPGL cs)
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {m : ℤ} {s : LambdaRingˣ} (hs : s = 1 ∨ s = -1) (hd : G.det = s * qUnit ^ m * tUnit) :
    ∃ (r s₀ : ℤ), (s₀ = 1 ∨ s₀ = -1) ∧
      (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace =
        laurentToLambda (LaurentPolynomial.C s₀ * T r * (hjQNqMat * hjQMatrix cs).trace) ∧
      m = 2 * r + hjQExpSum cs - 1 := by
  obtain ⟨r, hr | hr⟩ := eq_qUnit_scalar_of_mk_eq_pgl2qHom hcs hG hs hd
  all_goals
    have hm_eq : m = 2 * r + hjQExpSum cs - 1 := by
      have hdet_r : G.det = (-1) * qUnit ^ (2 * r + hjQExpSum cs - 1) * tUnit := by
        rw [hr, map_mul, map_mul, det_matNq, det_hjQMatrixGL,
          Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
        ext
        have hz : ((qUnit ^ r : LambdaRingˣ) : LambdaRing) ^ 2 *
            ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) *
            ((qUnit ^ hjQExpSum cs : LambdaRingˣ) : LambdaRing) =
            ((qUnit ^ (2 * r + hjQExpSum cs - 1) : LambdaRingˣ) : LambdaRing) := by
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one,
            ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
          congr 2; omega
        simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val]
        try rw [neg_sq]
        linear_combination -(tUnit : LambdaRing) * hz
      have hcanc : s * qUnit ^ m = (-1) * qUnit ^ (2 * r + hjQExpSum cs - 1) :=
        mul_right_cancel (by simpa only [mul_assoc] using hd.symm.trans hdet_r)
      have hs_eq : s = -1 := by
        have hev := congrArg (fun u : LambdaRingˣ ↦ evalOneLambda (u : LambdaRing)) hcanc
        have hqp : ∀ z : ℤ, evalOneLambda ((qUnit ^ z : LambdaRingˣ) : LambdaRing) = 1 :=
          fun z ↦ by rw [← laurentToLambda_T, evalOneLambda_laurentToLambda, evalOneLaurent_T]
        simp only [Units.val_mul, Units.val_neg, Units.val_one, map_mul, map_neg, map_one, hqp,
          mul_one] at hev
        rcases hs with rfl | rfl
        · simp at hev
        · rfl
      have hq_eq : T m = (T (2 * r + hjQExpSum cs - 1) : ℤ[T;T⁻¹]) := by
        apply laurentToLambda_injective
        have hcanc' := hcanc; rw [hs_eq] at hcanc'
        have hq' := congrArg (fun u : LambdaRingˣ ↦ (u : LambdaRing)) hcanc'
        simp only [Units.val_neg, neg_one_mul, neg_inj] at hq'
        simpa only [laurentToLambda_T] using hq'
      have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff m) hq_eq
      rw [← mul_one (T m), ← mul_one (T (2 * r + hjQExpSum cs - 1)), coeff_T_mul, coeff_T_mul,
        LaurentPolynomial.coeff_one, LaurentPolynomial.coeff_one] at hc
      by_contra hne; split_ifs at hc <;> omega
  · refine ⟨r, 1, Or.inl rfl, ?_, hm_eq⟩
    rw [hr, Units.val_mul, scalar_mul_trace, ← map_laurentToLambda_hjQNqMat_mul_hjQMatrix,
      ← ringHom_map_trace, ← laurentToLambda_T, ← map_mul]
    simp
  · refine ⟨r, -1, Or.inr rfl, ?_, hm_eq⟩
    rw [hr, Units.val_mul, scalar_mul_trace, Units.val_neg,
      ← map_laurentToLambda_hjQNqMat_mul_hjQMatrix, ← ringHom_map_trace, ← laurentToLambda_T,
      ← map_neg, ← map_mul]
    simp

/-- Universal palindromicity and cyclotomic divisibility (Theorem `\ref{thm:palindrome}`,
lines 813–816, palindromicity proof lines 834–889 of `quantized_symmetriesv4.tex`): for every
`M ∈ PGL(2, ℤ)` with `pglDet M = -1` and every `GL(2, Λ)` lift `G` of `pgl2qHom M` with
determinant `s * q^m * t` (`s = ±1`), `Tr(G)` lies in `ℤ[q, q⁻¹]`, is divisible by
`t = q^2 - q + 1`, satisfies `τ(Tr(G)) = q^{-(m + 1)} Tr(G)`, and when nonzero equals
`q^a P(q)` for a self-reciprocal polynomial `P : ℤ[X]` (`P.reverse = P`). -/
theorem qTrace_det_neg_one_palindromic {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {m : ℤ} {s : LambdaRingˣ} (hs : s = 1 ∨ s = -1) (hd : G.det = s * qUnit ^ m * tUnit) :
    ∃ f : ℤ[T;T⁻¹],
      (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace = laurentToLambda f ∧
        tLaurent ∣ f ∧
        (∃ k : ℤ, LaurentPolynomial.invert f = T k * f) ∧
        (f ≠ 0 → ∃ (a : ℤ) (P : ℤ[X]), P.reverse = P ∧ f = T a * Polynomial.toLaurent P) ∧
        tauLambda (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace =
          ((qUnit ^ (-(m + 1)) : LambdaRingˣ) : LambdaRing) *
            (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace := by
  obtain ⟨cs, hcs⟩ := exists_eq_pglN_mul_hjPGL hM
  obtain ⟨r, s₀, hs₀, htr, hm_eq⟩ := gl2_eq_cs_trace hcs hG hs hd
  let f : ℤ[T;T⁻¹] := LaurentPolynomial.C s₀ * T r * (hjQNqMat * hjQMatrix cs).trace
  have hinv : LaurentPolynomial.invert f = T (-(m + 1)) * f := by
    have hT : (T (-r) : ℤ[T;T⁻¹]) * T (-hjQExpSum cs) = T (-(m + 1)) * T r := by
      rw [T_mul_T, T_mul_T]; congr 1; omega
    calc LaurentPolynomial.invert (LaurentPolynomial.C s₀ * T r * (hjQNqMat * hjQMatrix cs).trace)
        = LaurentPolynomial.C s₀ * T (-r) *
            (T (-hjQExpSum cs) * (hjQNqMat * hjQMatrix cs).trace) := by
            simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
              invert_qTrace_hjQNqMat]
      _ = LaurentPolynomial.C s₀ * (T (-r) * T (-hjQExpSum cs)) *
            (hjQNqMat * hjQMatrix cs).trace := by ring
      _ = T (-(m + 1)) * (LaurentPolynomial.C s₀ * T r * (hjQNqMat * hjQMatrix cs).trace) := by
          rw [hT]; ring
  have htau : tauLambda (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace =
      ((qUnit ^ (-(m + 1)) : LambdaRingˣ) : LambdaRing) *
        (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace := by
    rw [htr, tauLambda_laurentToLambda]
    change laurentToLambda (LaurentPolynomial.invert f) = _
    rw [hinv, map_mul, laurentToLambda_T]
  refine ⟨f, htr, dvd_mul_of_dvd_right (tLaurent_dvd_qTrace_hjQNqMat cs) _,
    ⟨-(m + 1), hinv⟩, fun hf0 ↦ exists_toLaurent_reverse_of_invert_eq hf0 hinv, htau⟩

/-! ### 3. Trace Reductions, Sharp Sign-Definiteness, and Boundary Cases -/

/-- A Laurent polynomial `f : ℤ[T;T⁻¹]` has all coefficients nonnegative. -/
def LaurentNonnegCoeffs (f : ℤ[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, 0 ≤ f.coeff k

/-- A Laurent polynomial `f : ℤ[T;T⁻¹]` has all coefficients nonpositive. -/
def LaurentNonposCoeffs (f : ℤ[T;T⁻¹]) : Prop :=
  ∀ k : ℤ, f.coeff k ≤ 0

/-- A Laurent polynomial `f : ℤ[T;T⁻¹]` is nonzero with pure-sign coefficients (all `≥ 0` or all
`≤ 0`). -/
def LaurentPureSign (f : ℤ[T;T⁻¹]) : Prop :=
  f ≠ 0 ∧ (LaurentNonnegCoeffs f ∨ LaurentNonposCoeffs f)

theorem laurentNonnegCoeffs_def (f : ℤ[T;T⁻¹]) :
    LaurentNonnegCoeffs f ↔ ∀ k : ℤ, 0 ≤ f.coeff k := Iff.rfl

theorem laurentNonposCoeffs_def (f : ℤ[T;T⁻¹]) :
    LaurentNonposCoeffs f ↔ ∀ k : ℤ, f.coeff k ≤ 0 := Iff.rfl

theorem laurentPureSign_def (f : ℤ[T;T⁻¹]) :
    LaurentPureSign f ↔ f ≠ 0 ∧ (LaurentNonnegCoeffs f ∨ LaurentNonposCoeffs f) := Iff.rfl

private lemma laurentPureSign_toLaurent {P : ℤ[X]} (hnn : PolyNonneg P) (hne : P ≠ 0) :
    LaurentPureSign (Polynomial.toLaurent P) := by
  refine ⟨Polynomial.toLaurent_ne_zero.mpr hne, Or.inl fun k ↦ ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk; rw [coeff_toLaurent_natCast]; exact (polyNonneg_def P).mp hnn k
  · rw [coeff_toLaurent_of_neg P hk]

private lemma laurentPureSign_neg_iff (f : ℤ[T;T⁻¹]) :
    LaurentPureSign (-f) ↔ LaurentPureSign f := by
  have hneg : ∀ k : ℤ, (-f).coeff k = -f.coeff k := fun k ↦ by
    rw [← neg_one_mul, ← map_one (LaurentPolynomial.C (R := ℤ)), ← map_neg,
      LaurentPolynomial.coeff_C_mul]; ring
  simp only [laurentPureSign_def, neg_ne_zero, laurentNonnegCoeffs_def, laurentNonposCoeffs_def,
    hneg, neg_nonneg, neg_nonpos]; tauto

private lemma laurentPureSign_T_mul_iff (n : ℤ) (f : ℤ[T;T⁻¹]) :
    LaurentPureSign (T n * f) ↔ LaurentPureSign f := by
  have hne : T n * f ≠ 0 ↔ f ≠ 0 := by
    rw [ne_eq, ne_eq, (LaurentPolynomial.isUnit_T (R := ℤ) n).mul_right_eq_zero]
  simp only [laurentPureSign_def, hne, laurentNonnegCoeffs_def, laurentNonposCoeffs_def,
    coeff_T_mul]
  refine ⟨?_, ?_⟩ <;> rintro ⟨hf, hnn | hnp⟩
  · exact ⟨hf, Or.inl fun k ↦ by simpa using hnn (k + n)⟩
  · exact ⟨hf, Or.inr fun k ↦ by simpa using hnp (k + n)⟩
  · exact ⟨hf, Or.inl fun k ↦ hnn (k - n)⟩
  · exact ⟨hf, Or.inr fun k ↦ hnp (k - n)⟩

private lemma laurentPureSign_C_sign_mul_T_iff {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℤ)
    (f : ℤ[T;T⁻¹]) :
    LaurentPureSign (LaurentPolynomial.C s * T n * f) ↔ LaurentPureSign f := by
  rcases hs with rfl | rfl
  · simpa using laurentPureSign_T_mul_iff n f
  · rw [map_neg, map_one, neg_mul, one_mul, neg_mul, laurentPureSign_neg_iff,
      laurentPureSign_T_mul_iff]

private lemma not_laurentPureSign_tLaurent : ¬ LaurentPureSign tLaurent := by
  rintro ⟨_, hnn | hnp⟩
  · have h1 := hnn 1; simp [tLaurent_def] at h1
  · have h0 := hnp 0; simp [tLaurent_def] at h0

theorem hjQNqMat_mul_hjQStep (c : ℤ) :
    hjQNqMat * hjQStep c = (-T c : ℤ[T;T⁻¹]) • (hjQStep (-c) * hjQNqMat) := by
  have hq : (T 1 - 1 : ℤ[T;T⁻¹]) * qIntLaurent c = T c - 1 := by
    rw [qIntLaurent_def]
    simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit c
  have hqneg : qIntLaurent (-c) = -T (-c) * qIntLaurent c := by
    rw [qIntLaurent_def, qIntLaurent_def, qIntZ_neg, val_qLaurentUnit_zpow]; ring
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  have hcm1 : (T c : ℤ[T;T⁻¹]) * T (-c - 1) = T (-1) := by rw [T_mul_T]; congr 1; omega
  have hc_mc : (T c : ℤ[T;T⁻¹]) * T (-c) = 1 := by rw [T_mul_T]; simp
  have h1c : (T 1 : ℤ[T;T⁻¹]) * T (c - 1) = T c := by rw [T_mul_T]; congr 1; omega
  have h1mc : (T (-1) : ℤ[T;T⁻¹]) * T c = T (c - 1) := by rw [T_mul_T]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, hjQNqMat_apply, hjQStep_apply, mul_zero, zero_mul,
      add_zero, mul_one, one_mul, hqneg]
  · linear_combination qIntLaurent c * hc_mc - (T 1 - 1) * hcm1 - h1m1
  · linear_combination
      -qIntLaurent c * (1 - T (-1)) * hc_mc - hcm1 - T (-1) * hq - h1mc + qIntLaurent c * h1m1
  · linear_combination hq
  · linear_combination -h1c - h1mc

theorem qTrace_move_head (c₁ : ℤ) (rest : List ℤ) :
    (hjQNqMat * hjQMatrix (c₁ :: rest)).trace =
      -T c₁ * (hjQNqMat * hjQMatrix (rest ++ [-c₁])).trace := by
  calc (hjQNqMat * hjQMatrix (c₁ :: rest)).trace
      = ((hjQNqMat * hjQStep c₁) * hjQMatrix rest).trace := by
          rw [hjQMatrix_cons, Matrix.mul_assoc]
    _ = ((-T c₁ : ℤ[T;T⁻¹]) • (hjQStep (-c₁) * (hjQNqMat * hjQMatrix rest))).trace := by
          rw [hjQNqMat_mul_hjQStep, Matrix.smul_mul, Matrix.mul_assoc]
    _ = -T c₁ * ((hjQNqMat * hjQMatrix rest) * hjQStep (-c₁)).trace := by
          rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
    _ = -T c₁ * (hjQNqMat * hjQMatrix (rest ++ [-c₁])).trace := by
          rw [Matrix.mul_assoc, hjQMatrix_append, hjQMatrix_singleton]

theorem hjQNqMat_mul_hjQStep_zero :
    hjQNqMat * hjQStep 0 = -(hjQStep 0 * hjQNqMat) := by
  simpa [T_zero, neg_smul, one_smul] using hjQNqMat_mul_hjQStep 0

theorem hjQStep_zero_sq : hjQStep 0 * hjQStep 0 = (-T (-1) : ℤ[T;T⁻¹]) • 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hjQStep_apply, qIntLaurent_def]

theorem hjQStep_mul_zero_mul (a b : ℤ) :
    hjQStep a * hjQStep 0 * hjQStep b = (-T (-1) : ℤ[T;T⁻¹]) • hjQStep (a + b) := by
  have hadd : qIntLaurent (a + b) = qIntLaurent a + T a * qIntLaurent b := by
    simpa [qIntLaurent_def, val_qLaurentUnit_zpow] using qIntZ_add qLaurentUnit a b
  have hq0 : qIntLaurent 0 = 0 := by rw [qIntLaurent_def, qIntZ_zero]
  have h1a : (T (-1) : ℤ[T;T⁻¹]) * T a = T (a - 1) := by rw [T_mul_T]; congr 1; omega
  have hab : (T (-1) : ℤ[T;T⁻¹]) * T (a + b - 1) = T (a - 1) * T (b - 1) := by
    rw [T_mul_T, T_mul_T]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, hjQStep_apply, hq0, zero_sub, mul_zero, zero_mul,
      add_zero, mul_one, hadd]
  · linear_combination qIntLaurent b * h1a
  · linear_combination -hab
  · ring

theorem qTrace_zero_pair (c₂ : ℤ) : (hjQNqMat * hjQMatrix [0, c₂]).trace = 0 := by
  have hq : (T 1 - 1 : ℤ[T;T⁻¹]) * qIntLaurent c₂ = T c₂ - 1 := by
    rw [qIntLaurent_def]
    simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit c₂
  have hq0 : qIntLaurent 0 = 0 := by rw [qIntLaurent_def, qIntZ_zero]
  have hm1c : (T (-1) : ℤ[T;T⁻¹]) * T c₂ = T (c₂ - 1) := by rw [T_mul_T]; congr 1; omega
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  rw [hjQMatrix_cons, hjQMatrix_singleton, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply, hq0, zero_sub,
    mul_zero, add_zero, mul_one, one_mul]
  linear_combination T (-1) * hq + hm1c - qIntLaurent c₂ * h1m1

/-- Exact `c₁ = 0` trace-reduction identity:
`Tr(N_q M_q(0 :: c₂ :: (init ++ [ck]))) = -T (c₂ - 1) * Tr(N_q M_q(init ++ [ck - c₂]))`. -/
theorem qTrace_zero_cons_cons (c₂ : ℤ) (init : List ℤ) (ck : ℤ) :
    (hjQNqMat * hjQMatrix (0 :: c₂ :: (init ++ [ck]))).trace =
      -T (c₂ - 1) * (hjQNqMat * hjQMatrix (init ++ [ck - c₂])).trace := by
  have hT : (T c₂ : ℤ[T;T⁻¹]) * T (-1) = T (c₂ - 1) := T_mul_T c₂ (-1)
  calc (hjQNqMat * hjQMatrix (0 :: c₂ :: (init ++ [ck]))).trace
      = ((hjQNqMat * hjQStep 0) * hjQStep c₂ * hjQMatrix (init ++ [ck])).trace := by
          rw [hjQMatrix_cons, hjQMatrix_cons, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = -((hjQStep 0 * (hjQNqMat * hjQStep c₂)) * hjQMatrix (init ++ [ck])).trace := by
          rw [hjQNqMat_mul_hjQStep_zero, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
            Matrix.mul_assoc (hjQStep 0)]
    _ = T c₂ * ((hjQStep 0 * hjQStep (-c₂)) * (hjQNqMat * hjQMatrix init * hjQStep ck)).trace := by
          rw [hjQNqMat_mul_hjQStep, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
            smul_eq_mul, neg_mul, neg_neg, hjQMatrix_append, hjQMatrix_singleton]
          simp only [Matrix.mul_assoc]
    _ = T c₂ * ((hjQNqMat * hjQMatrix init) * (hjQStep ck * hjQStep 0 * hjQStep (-c₂))).trace := by
          congr 1; rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = T c₂ * ((-T (-1)) * (hjQNqMat * hjQMatrix (init ++ [ck - c₂])).trace) := by
          rw [hjQStep_mul_zero_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            show ck + -c₂ = ck - c₂ by omega, hjQMatrix_append, hjQMatrix_singleton,
            ← Matrix.mul_assoc hjQNqMat]
    _ = -T (c₂ - 1) * (hjQNqMat * hjQMatrix (init ++ [ck - c₂])).trace := by
          linear_combination -(hjQNqMat * hjQMatrix (init ++ [ck - c₂])).trace * hT

private noncomputable def hjQRPow (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T m, qIntLaurent m; 0, 1]

private lemma hjQRPow_apply (m : ℤ) (i j : Fin 2) :
    hjQRPow m i j =
      match i, j with | 0, 0 => T m | 0, 1 => qIntLaurent m | 1, 0 => 0 | 1, 1 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem hjQStep_mul_one_mul (a b : ℤ) :
    hjQStep a * hjQStep 1 * hjQStep b = (T 1 : ℤ[T;T⁻¹]) • (hjQStep (a - 1) * hjQStep (b - 1)) := by
  have ha : qIntLaurent (a - 1) = qIntLaurent a - T (a - 1) := by
    simpa [qIntLaurent_def, val_qLaurentUnit_zpow] using qIntZ_sub_one qLaurentUnit a
  have hb : qIntLaurent b = 1 + T 1 * qIntLaurent (b - 1) := by
    have h := qIntZ_succ' qLaurentUnit (b - 1)
    rwa [sub_add_cancel, val_qLaurentUnit, ← qIntLaurent_def, ← qIntLaurent_def] at h
  have hq1 : qIntLaurent 1 = 1 := by rw [qIntLaurent_def, qIntZ_one]
  have h1a : (T 1 : ℤ[T;T⁻¹]) * T (a - 1 - 1) = T (a - 1) := by rw [T_mul_T]; congr 1; omega
  have h1b : (T 1 : ℤ[T;T⁻¹]) * T (b - 1 - 1) = T (b - 1) := by rw [T_mul_T]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, hjQStep_apply, hq1, sub_self, T_zero, mul_zero, zero_mul,
      add_zero, mul_one, one_mul]
  · rw [ha, hb]; linear_combination h1a
  · rw [ha]; linear_combination (qIntLaurent a - T (a - 1)) * h1b
  · rw [hb]; ring
  · linear_combination h1b

theorem hjQStep_mul_one_mul_one (c : ℤ) :
    hjQStep c * hjQStep 1 * hjQStep 1 = -!![T (c - 1), qIntLaurent (c - 1); 0, 1] := by
  have hc : qIntLaurent (c - 1) = qIntLaurent c - T (c - 1) := by
    simpa [qIntLaurent_def, val_qLaurentUnit_zpow] using qIntZ_sub_one qLaurentUnit c
  have hq1 : qIntLaurent 1 = 1 := by rw [qIntLaurent_def, qIntZ_one]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hjQStep_apply, hq1, hc]; ring

private lemma hjQStep_mul_one_eq (c : ℤ) :
    hjQStep c * hjQStep 1 = (T 1 : ℤ[T;T⁻¹]) • (hjQStep (c - 1) * hjQRPow (-1)) := by
  have hc : qIntLaurent (c - 1) = qIntLaurent c - T (c - 1) := by
    simpa [qIntLaurent_def, val_qLaurentUnit_zpow] using qIntZ_sub_one qLaurentUnit c
  have hq1 : qIntLaurent 1 = 1 := by rw [qIntLaurent_def, qIntZ_one]
  have hqm1 : qIntLaurent (-1) = -T (-1) := by
    rw [qIntLaurent_def, qIntZ_neg, qIntZ_one, val_qLaurentUnit_zpow, mul_one]
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  have h1c : (T 1 : ℤ[T;T⁻¹]) * T (c - 1 - 1) = T (c - 1) := by rw [T_mul_T]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, hjQStep_apply, hjQRPow_apply, hq1, hqm1, sub_self, T_zero,
      mul_zero, add_zero, mul_one, one_mul]
  · rw [hc]; linear_combination -(qIntLaurent c - T (c - 1)) * h1m1
  · rw [hc]; linear_combination (qIntLaurent c - T (c - 1)) * h1m1 + h1c
  · exact h1m1.symm
  · linear_combination h1m1

private lemma hjQNqMat_mul_hjQRPow (m : ℤ) :
    hjQNqMat * hjQRPow m = (T m : ℤ[T;T⁻¹]) • (hjQRPow (-m) * hjQNqMat) := by
  have hq : (T 1 - 1 : ℤ[T;T⁻¹]) * qIntLaurent m = T m - 1 := by
    rw [qIntLaurent_def]
    simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit m
  have hqm : qIntLaurent (-m) = -T (-m) * qIntLaurent m := by
    rw [qIntLaurent_def, qIntLaurent_def, qIntZ_neg, val_qLaurentUnit_zpow]; ring
  have hmm : (T m : ℤ[T;T⁻¹]) * T (-m) = 1 := by rw [T_mul_T]; simp
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, hjQNqMat_apply, hjQRPow_apply, hqm, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, one_mul]
  · linear_combination (1 + (T 1 - 1) * qIntLaurent m) * hmm + hq
  · linear_combination -(1 - T (-1) - qIntLaurent m) * hmm
  · ring
  · linear_combination hq

private lemma hjQRPow_mul_hjQNqMat (m : ℤ) :
    hjQRPow m * hjQNqMat = (T m : ℤ[T;T⁻¹]) • (hjQNqMat * hjQRPow (-m)) := by
  have h := congrArg ((T m : ℤ[T;T⁻¹]) • ·) (hjQNqMat_mul_hjQRPow (-m))
  rw [neg_neg, smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul] at h
  exact h.symm

private lemma hjQRPow_mul_hjQStep (m c : ℤ) :
    hjQRPow m * hjQStep c = hjQStep (m + c) := by
  have hadd : qIntLaurent (m + c) = qIntLaurent m + T m * qIntLaurent c := by
    simpa [qIntLaurent_def, val_qLaurentUnit_zpow] using qIntZ_add qLaurentUnit m c
  have hT : (T m : ℤ[T;T⁻¹]) * T (c - 1) = T (m + c - 1) := by rw [T_mul_T]; congr 1; omega
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      hjQRPow_apply, hjQStep_apply, mul_zero, zero_mul, add_zero, zero_add, mul_one, hadd]
  · ring
  · linear_combination -hT

theorem qTrace_append_c_one_one (c₁ : ℤ) (mid : List ℤ) (c : ℤ) :
    (hjQNqMat * hjQMatrix (c₁ :: (mid ++ [c, 1, 1]))).trace =
      -T (c - 1) * (hjQNqMat * hjQMatrix ((c₁ - c + 1) :: mid)).trace := by
  calc (hjQNqMat * hjQMatrix (c₁ :: (mid ++ [c, 1, 1]))).trace
      = ((hjQNqMat * hjQStep c₁ * hjQMatrix mid) * (hjQStep c * hjQStep 1 * hjQStep 1)).trace := by
          rw [hjQMatrix_cons, hjQMatrix_append, hjQMatrix_cons, hjQMatrix_cons,
            hjQMatrix_singleton]; simp only [Matrix.mul_assoc]
    _ = -((hjQRPow (c - 1) * hjQNqMat) * (hjQStep c₁ * hjQMatrix mid)).trace := by
          rw [hjQStep_mul_one_mul_one]
          change ((hjQNqMat * hjQStep c₁ * hjQMatrix mid) * (-hjQRPow (c - 1))).trace = _
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = -T (c - 1) * (hjQNqMat * (hjQRPow (-(c - 1)) * hjQStep c₁) * hjQMatrix mid).trace := by
          rw [hjQRPow_mul_hjQNqMat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          simp only [Matrix.mul_assoc, neg_mul]
    _ = -T (c - 1) * (hjQNqMat * hjQMatrix ((c₁ - c + 1) :: mid)).trace := by
          rw [hjQRPow_mul_hjQStep, show -(c - 1) + c₁ = c₁ - c + 1 by omega,
            hjQMatrix_cons, Matrix.mul_assoc]

theorem qTrace_append_c_one (c₁ : ℤ) (mid : List ℤ) (c : ℤ) :
    (hjQNqMat * hjQMatrix (c₁ :: (mid ++ [c, 1]))).trace =
      (hjQNqMat * hjQMatrix ((c₁ + 1) :: (mid ++ [c - 1]))).trace := by
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  calc (hjQNqMat * hjQMatrix (c₁ :: (mid ++ [c, 1]))).trace
      = ((hjQNqMat * hjQStep c₁ * hjQMatrix mid) * (hjQStep c * hjQStep 1)).trace := by
          rw [hjQMatrix_cons, hjQMatrix_append, hjQMatrix_cons, hjQMatrix_singleton]
          simp only [Matrix.mul_assoc]
    _ = T 1 * ((hjQRPow (-1) * hjQNqMat) *
          (hjQStep c₁ * hjQMatrix mid * hjQStep (c - 1))).trace := by
          rw [hjQStep_mul_one_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            ← Matrix.mul_assoc (hjQNqMat * hjQStep c₁ * hjQMatrix mid), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (T 1 * T (-1)) * (hjQNqMat * (hjQRPow 1 * hjQStep c₁) *
          (hjQMatrix mid * hjQStep (c - 1))).trace := by
          rw [hjQRPow_mul_hjQNqMat, neg_neg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            ← mul_assoc]; simp only [Matrix.mul_assoc]
    _ = (hjQNqMat * hjQMatrix ((c₁ + 1) :: (mid ++ [c - 1]))).trace := by
          rw [h1m1, one_mul, hjQRPow_mul_hjQStep, show 1 + c₁ = c₁ + 1 by omega, hjQMatrix_cons,
            hjQMatrix_append, hjQMatrix_singleton]; simp only [Matrix.mul_assoc]

theorem qTrace_pair_one (c₁ : ℤ) :
    (hjQNqMat * hjQMatrix [c₁, 1]).trace = (hjQNqMat * hjQMatrix [c₁]).trace := by
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  calc (hjQNqMat * hjQMatrix [c₁, 1]).trace
      = (hjQNqMat * (hjQStep c₁ * hjQStep 1)).trace := by rw [hjQMatrix_cons, hjQMatrix_singleton]
    _ = T 1 * (hjQRPow (-1) * hjQNqMat * hjQStep (c₁ - 1)).trace := by
          rw [hjQStep_mul_one_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            ← Matrix.mul_assoc hjQNqMat, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (T 1 * T (-1)) * (hjQNqMat * (hjQRPow 1 * hjQStep (c₁ - 1))).trace := by
          rw [hjQRPow_mul_hjQNqMat, neg_neg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            ← mul_assoc, Matrix.mul_assoc]
    _ = (hjQNqMat * hjQMatrix [c₁]).trace := by
          rw [h1m1, one_mul, hjQRPow_mul_hjQStep, add_sub_cancel, hjQMatrix_singleton]

theorem qTrace_rqPow_eq_zero (r : ℤ) :
    (hjQNqMat * hjQMatrix [r + 1, 1, 1]).trace = 0 := by
  have htr : (hjQNqMat * hjQRPow r).trace = 0 := by
    have hq : (T 1 - 1 : ℤ[T;T⁻¹]) * qIntLaurent r = T r - 1 := by
      rw [qIntLaurent_def]
      simpa [val_qLaurentUnit, val_qLaurentUnit_zpow] using sub_one_mul_qIntZ qLaurentUnit r
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQRPow_apply, mul_zero,
      add_zero, mul_one]
    linear_combination hq
  rw [hjQMatrix_cons, hjQMatrix_cons, hjQMatrix_singleton, ← Matrix.mul_assoc (hjQStep (r + 1)),
    hjQStep_mul_one_mul_one, show r + 1 - 1 = r by omega]
  change (hjQNqMat * (-hjQRPow r)).trace = 0
  rw [Matrix.mul_neg, Matrix.trace_neg, htr, neg_zero]

private lemma polyNonneg_eval_one_nonneg {P : ℤ[X]} (hP : PolyNonneg P) : 0 ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using (polyNonneg_def P).mp hP i

private lemma hjQ_shape_trace_branch {c₁ : ℤ} (hc₁ : 1 ≤ c₁) {rest : List ℤ}
    (hrest_ne : rest ≠ []) (hrest2 : ∀ c ∈ rest, 2 ≤ c) :
    let tr := (hjQNqMat * hjQMatrix (c₁ :: rest)).trace
    ∃ P W : ℤ[X], PolyNonneg P ∧ P ≠ 0 ∧ PolyNonneg W ∧ W ≠ 0 ∧
      tr = -T (-1) * Polynomial.toLaurent P ∧
      Polynomial.toLaurent P = tLaurent * Polynomial.toLaurent W ∧
      2 ≤ (evalOneLaurent tr).natAbs := by
  let P : ℤ[X] :=
    -hjQFlatPoly (c₁ :: rest) 0 0 +
      X ^ ((rest.getLast hrest_ne).toNat - 1) * hjQFlatPoly (c₁ :: rest).dropLast 1 0
  obtain ⟨htrP, hmin, hPnn, _, _, hPev2, hPne⟩ :=
    hjQ_shape_matrix_trace_nonpos hc₁ hrest_ne hrest2
  obtain ⟨W, hWnn, hWne, _, htrW⟩ := hjQ_shape_trace_div_t_pos hc₁ hrest2
  rw [hmin] at htrP
  have hPW : Polynomial.toLaurent P = tLaurent * Polynomial.toLaurent W := by
    have heq : -T (-1) * Polynomial.toLaurent P = -T (-1) * (tLaurent * Polynomial.toLaurent W) :=
      by rw [← htrP, htrW, mul_assoc]
    exact mul_left_cancel₀ (neg_ne_zero.mpr (LaurentPolynomial.isUnit_T _).ne_zero) heq
  have hev_nat : 2 ≤ (evalOneLaurent (hjQNqMat * hjQMatrix (c₁ :: rest)).trace).natAbs := by
    rw [htrP, map_mul, map_neg, evalOneLaurent_T, eval_one_toLaurent]; omega
  exact ⟨P, W, hPnn, hPne, hWnn, hWne, htrP, hPW, hev_nat⟩

private def TraceNormalForm (tr : ℤ[T;T⁻¹]) : Prop :=
  (tr = 0 ∧ evalOneLaurent tr = 0) ∨
  (∃ (k s : ℤ), (s = 1 ∨ s = -1) ∧ tr = LaurentPolynomial.C s * T k * tLaurent ∧
    (evalOneLaurent tr).natAbs = 1) ∨
  (∃ (k s : ℤ) (P W : ℤ[X]), (s = 1 ∨ s = -1) ∧
    PolyNonneg P ∧ P ≠ 0 ∧ PolyNonneg W ∧ W ≠ 0 ∧
    tr = LaurentPolynomial.C s * T k * Polynomial.toLaurent P ∧
    Polynomial.toLaurent P = tLaurent * Polynomial.toLaurent W ∧
    2 ≤ (evalOneLaurent tr).natAbs)

private lemma hjQ_negCF_singleton_pos {c : ℤ} (hc : 2 ≤ c) :
    TraceNormalForm (hjQNqMat * hjQMatrix [c]).trace := by
  have htr1 : (hjQNqMat * hjQMatrix [c]).trace =
      -qIntLaurent c + 1 - T (-1) - T c + T (c - 1) := by
    rw [hjQMatrix_singleton, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply,
      mul_zero, add_zero, mul_one]
    have h1 : (T 1 : ℤ[T;T⁻¹]) * T (c - 1) = T c := by rw [T_mul_T]; congr 1; omega
    linear_combination -h1
  obtain ⟨W, hWnn, hWne, _, htrW⟩ := hjQ_shape_trace_div_t_pos (by omega : 1 ≤ c)
    (rest := []) (by simp)
  let P : ℤ[X] := 1 + X ^ 2 * QAnalogue.polyQInt ℤ (c.toNat - 2) + X ^ (c.toNat + 1)
  have hcn2 : ((c.toNat - 2 : ℕ) : ℤ) = c - 2 := by omega
  have hcn1 : ((c.toNat + 1 : ℕ) : ℤ) = c + 1 := by omega
  have hP_tr : (hjQNqMat * hjQMatrix [c]).trace = -T (-1) * Polynomial.toLaurent P := by
    have hq1 : qIntLaurent c = 1 + T 1 * (qIntLaurent (c - 2) + T (c - 2)) := by
      have h1 := qIntZ_succ' qLaurentUnit (c - 1)
      have h2 := qIntZ_sub_one qLaurentUnit (c - 1)
      rw [sub_add_cancel] at h1
      rw [show c - 1 - 1 = c - 2 by omega, val_qLaurentUnit_zpow] at h2
      simp only [← qIntLaurent_def] at h2
      rw [qIntLaurent_def, h1, val_qLaurentUnit, ← qIntLaurent_def]
      linear_combination -T 1 * h2
    have htm1_2 : (T (-1) : ℤ[T;T⁻¹]) * T 2 = T 1 := by rw [T_mul_T]; norm_num
    have htm1_c : (T (-1) : ℤ[T;T⁻¹]) * T (c + 1) = T c := by rw [T_mul_T]; congr 1; omega
    have h1_c2 : (T 1 : ℤ[T;T⁻¹]) * T (c - 2) = T (c - 1) := by rw [T_mul_T]; congr 1; omega
    rw [htr1, hq1]
    simp only [P, map_add, map_mul, map_one, map_pow, Polynomial.toLaurent_X,
      toLaurent_polyQInt_int, T_pow, mul_one, hcn2, hcn1]
    linear_combination qIntLaurent (c - 2) * htm1_2 + htm1_c - h1_c2
  have hPW : Polynomial.toLaurent P = tLaurent * Polynomial.toLaurent W := by
    have heq : -T (-1) * Polynomial.toLaurent P = -T (-1) * (tLaurent * Polynomial.toLaurent W) :=
      by rw [← hP_tr, htrW, mul_assoc]
    exact mul_left_cancel₀ (neg_ne_zero.mpr (LaurentPolynomial.isUnit_T _).ne_zero) heq
  have hPnn : PolyNonneg P :=
    polyNonneg_add (polyNonneg_add polyNonneg_one
      (polyNonneg_mul (polyNonneg_X_pow 2) (polyNonneg_polyQInt _))) (polyNonneg_X_pow _)
  have hPne : P ≠ 0 := fun h0 ↦ by
    have he := congrArg (Polynomial.eval (1 : ℤ)) h0
    have hqn := polyNonneg_eval_one_nonneg (polyNonneg_polyQInt (c.toNat - 2))
    simp only [P, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_zero] at he
    linarith
  have hev_eq : evalOneLaurent (hjQNqMat * hjQMatrix [c]).trace = -c := by rw [htr1]; simp
  refine Or.inr (Or.inr ⟨-1, -1, P, W, Or.inr rfl, hPnn, hPne, hWnn, hWne, ?_, hPW, ?_⟩)
  · rw [hP_tr, map_neg, map_one, neg_one_mul]
  · rw [hev_eq, Int.natAbs_neg]; omega

private lemma mul_C_T_trace_cases {tr f : ℤ[T;T⁻¹]} (m : ℤ) (h_eq : tr = -T m * f)
    (h_sub : TraceNormalForm f) : TraceNormalForm tr := by
  have hev_eq : (evalOneLaurent tr).natAbs = (evalOneLaurent f).natAbs := by
    rw [h_eq, map_mul, map_neg, evalOneLaurent_T]; simp
  rcases h_sub with ⟨hf0, _⟩ | ⟨k, s, hs, hf, _⟩ |
      ⟨k, s, P, W, hs, hPnn, hPne, hWnn, hWne, hf, hPW, _⟩
  · left; exact ⟨by rw [h_eq, hf0, mul_zero], by rw [h_eq, hf0, mul_zero, map_zero]⟩
  · right; left; refine ⟨m + k, -s, by rcases hs with rfl | rfl <;> simp, ?_, by rwa [hev_eq]⟩
    rw [h_eq, hf, map_neg, T_add m k]; ring
  · right; right; refine ⟨m + k, -s, P, W, by rcases hs with rfl | rfl <;> simp,
      hPnn, hPne, hWnn, hWne, ?_, hPW, by rwa [hev_eq]⟩
    rw [h_eq, hf, map_neg, T_add m k]; ring

private lemma hjQ_negCF_trace_cases :
    ∀ (n : ℕ) (c₁ : ℤ) (rest : List ℤ),
      (c₁ :: rest).length ≤ n → (∀ c ∈ rest, 2 ≤ c) →
      TraceNormalForm (hjQNqMat * hjQMatrix (c₁ :: rest)).trace := by
  intro n; induction n with
  | zero => intro c₁ rest hlen _; simp at hlen
  | succ n ih =>
    intro c₁ rest hlen hrest
    set tr := (hjQNqMat * hjQMatrix (c₁ :: rest)).trace
    rcases eq_or_ne rest [] with rfl | hrest_ne
    · have htr1 : tr = -qIntLaurent c₁ + 1 - T (-1) - T c₁ + T (c₁ - 1) := by
        dsimp [tr]; rw [hjQMatrix_singleton, Matrix.trace_fin_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply,
          mul_zero, add_zero, mul_one]
        have h1 : (T 1 : ℤ[T;T⁻¹]) * T (c₁ - 1) = T c₁ := by rw [T_mul_T]; congr 1; omega
        linear_combination -h1
      rcases lt_trichotomy c₁ 0 with hlt | rfl | hgt
      · by_cases hc1m1 : c₁ = -1
        · subst hc1m1; right; left
          have htr_m1 : tr = LaurentPolynomial.C 1 * T (-2) * tLaurent := by
            have hq : qIntLaurent (-1) = -T (-1) := by
              rw [qIntLaurent_def, qIntZ_neg, qIntZ_one, val_qLaurentUnit_zpow, mul_one]
            have hm2 : (T (-2) : ℤ[T;T⁻¹]) * T 2 = 1 := by rw [T_mul_T]; simp
            have hm1 : (T (-2) : ℤ[T;T⁻¹]) * T 1 = T (-1) := by rw [T_mul_T]; norm_num
            rw [htr1, hq, show (-1 - 1 : ℤ) = -2 by norm_num, map_one, one_mul, tLaurent_def,
              mul_add, mul_sub, mul_one, hm2, hm1]
            ring
          exact ⟨-2, 1, Or.inl rfl, htr_m1, by rw [htr_m1]; simp⟩
        · exact mul_C_T_trace_cases c₁ (qTrace_move_head c₁ []) (hjQ_negCF_singleton_pos (by omega))
      · left; have h0 : tr = 0 := by rw [htr1]; simp [qIntLaurent_def]
        exact ⟨h0, by rw [h0, map_zero]⟩
      · by_cases hc1_1 : c₁ = 1
        · subst hc1_1; right; left
          have htr_1 : tr = LaurentPolynomial.C (-1) * T (-1) * tLaurent := by
            have hm12 : (T (-1) : ℤ[T;T⁻¹]) * T 2 = T 1 := by rw [T_mul_T]; norm_num
            have hm11 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [T_mul_T]; simp
            rw [htr1, qIntLaurent_def, qIntZ_one, sub_self, T_zero, map_neg, map_one, neg_one_mul,
              tLaurent_def, neg_mul, mul_add, mul_sub, mul_one, hm12, hm11]; ring
          exact ⟨-1, -1, Or.inr rfl, htr_1, by rw [htr_1]; simp⟩
        · exact hjQ_negCF_singleton_pos (by omega)
    · rcases lt_trichotomy c₁ 0 with hlt | rfl | hgt
      · have hmv := qTrace_move_head c₁ rest
        by_cases hc1m1 : c₁ = -1
        · subst hc1m1
          have hrev := qTrace_hjQNqMat_reverse (rest ++ [-(-1 : ℤ)])
          have htr_rev : tr = -T (-1) * (hjQNqMat * hjQMatrix (1 :: rest.reverse)).trace := by
            dsimp [tr]; rw [hmv, hrev]; simp
          have hrest_rev2 : ∀ c ∈ rest.reverse, 2 ≤ c := fun c hc ↦
            hrest c (List.mem_reverse.mp hc)
          obtain ⟨P, W, hPnn, hPne, hWnn, hWne, htrP, hPW, hev2⟩ :=
            hjQ_shape_trace_branch (c₁ := 1) le_rfl (by simp [hrest_ne]) hrest_rev2
          have hev_nat : 2 ≤ (evalOneLaurent tr).natAbs := by
            rw [htr_rev, map_mul, map_neg, evalOneLaurent_T]; simpa using hev2
          have hT2 : (T (-2) : ℤ[T;T⁻¹]) = T (-1) * T (-1) := by rw [T_mul_T]; norm_num
          right; right
          refine ⟨-2, 1, P, W, Or.inl rfl, hPnn, hPne, hWnn, hWne, ?_, hPW, hev_nat⟩
          rw [htr_rev, htrP, map_one, one_mul, hT2]; ring
        · obtain ⟨b, s, rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
          have hb2 : 2 ≤ b := hrest b List.mem_cons_self
          have hs2 : ∀ x ∈ s ++ [-c₁], 2 ≤ x := fun x hx ↦ by
            rcases List.mem_append.mp hx with hxs | hx1
            · exact hrest x (List.mem_cons_of_mem b hxs)
            · rw [List.mem_singleton.mp hx1]; omega
          obtain ⟨P, W, hPnn, hPne, hWnn, hWne, htrP, hPW, hev2⟩ :=
            hjQ_shape_trace_branch (c₁ := b) (by omega) (by simp) hs2
          have htr_eq : tr = -T c₁ * (-T (-1) * Polynomial.toLaurent P) := by
            dsimp [tr]; rw [hmv, List.cons_append, htrP]
          have hev_nat : 2 ≤ (evalOneLaurent tr).natAbs := by
            rw [htr_eq, map_mul, map_mul, map_neg, map_neg, evalOneLaurent_T,
              evalOneLaurent_T, eval_one_toLaurent]
            have he := congrArg evalOneLaurent htrP
            rw [map_mul, map_neg, evalOneLaurent_T, eval_one_toLaurent] at he; omega
          have hTc : (T (c₁ - 1) : ℤ[T;T⁻¹]) = T c₁ * T (-1) := (T_mul_T c₁ (-1)).symm
          right; right
          refine ⟨c₁ - 1, 1, P, W, Or.inl rfl, hPnn, hPne, hWnn, hWne, ?_, hPW, hev_nat⟩
          rw [htr_eq, map_one, one_mul, hTc]; ring
      · obtain ⟨c₂, s, rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
        rcases eq_or_ne s [] with rfl | hs_ne
        · left; have h0 : tr = 0 := qTrace_zero_pair c₂
          exact ⟨h0, by rw [h0, map_zero]⟩
        · obtain ⟨init, ck, hs_eq⟩ : ∃ init ck, s = init ++ [ck] :=
            ⟨s.dropLast, s.getLast hs_ne, (List.dropLast_append_getLast hs_ne).symm⟩
          have htr_red : tr = -T (c₂ - 1) *
              (hjQNqMat * hjQMatrix ((ck - c₂) :: init.reverse)).trace := by
            dsimp [tr]; rw [hs_eq, qTrace_zero_cons_cons c₂ init ck, qTrace_hjQNqMat_reverse,
              List.reverse_append, List.reverse_singleton, List.singleton_append]
          have hlen_sub : ((ck - c₂) :: init.reverse).length ≤ n := by
            have hs_len : s.length = init.length + 1 := by rw [hs_eq]; simp
            simp only [List.length_cons, List.length_reverse] at hlen ⊢; omega
          have hinit_rev2 : ∀ c ∈ init.reverse, 2 ≤ c := fun c hc ↦
            hrest c (List.mem_cons_of_mem c₂
              (hs_eq ▸ List.mem_append_left _ (List.mem_reverse.mp hc)))
          exact mul_C_T_trace_cases (c₂ - 1) htr_red (ih (ck - c₂) init.reverse hlen_sub hinit_rev2)
      · obtain ⟨P, W, hPnn, hPne, hWnn, hWne, htrP, hPW, hev2⟩ :=
          hjQ_shape_trace_branch (c₁ := c₁) (by omega) hrest_ne hrest
        right; right
        refine ⟨-1, -1, P, W, Or.inr rfl, hPnn, hPne, hWnn, hWne, ?_, hPW, hev2⟩
        dsimp [tr]; rw [htrP, map_neg, map_one, neg_one_mul]

private lemma gl2_det_neg_one_trace_cases {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {m : ℤ} {s : LambdaRingˣ} (hs : s = 1 ∨ s = -1) (hd : G.det = s * qUnit ^ m * tUnit)
    {f : ℤ[T;T⁻¹]} (hf : laurentToLambda f = (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace) :
    TraceNormalForm f := by
  have hM' : ModularGroup.pglN * M ∈ ModularGroup.pglDet.ker := by
    rw [MonoidHom.mem_ker, map_mul, ModularGroup.pglDet_pglN, hM]; simp
  rw [← ModularGroup.toPGL_range_eq_ker_pglDet] at hM'
  obtain ⟨γ, hγ⟩ := hM'
  have hM_eq : M = ModularGroup.pglN * Matrix.ProjectiveSpecialLinearGroup.toPGL γ := by
    rw [hγ, ← mul_assoc, ← sq, ModularGroup.pglN_sq, one_mul]
  have hts_eq : ∀ r : ℤ,
      Matrix.ProjectiveSpecialLinearGroup.toPGL ((ModularGroup.T : PSL(2, ℤ)) ^ r) =
        hjPGL [r + 1, 1, 1] := fun r ↦ by
    have hmat : hjMatrixSL [r + 1, 1, 1] = -ModularGroup.T ^ r := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hjMatrixSL_def, TauCeti.hjMatrix_cons, TauCeti.hjMatrix_nil, Matrix.mul_apply,
          Fin.sum_univ_two, ModularGroup.coe_T_zpow]
    rw [hjPGL_eq_toPGL, ← QuotientGroup.mk_zpow, hmat]; congr 1
    rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    exact Or.inr (by simp)
  have h_cs_cases : ∃ cs : List ℤ, M = ModularGroup.pglN * hjPGL cs ∧
      ((∃ r : ℤ, cs = [r + 1, 1, 1]) ∨
        ∃ (a : ℤ) (s₀ : List ℤ) (r : ℤ),
          (∀ c ∈ s₀, 2 ≤ c) ∧ cs = (a :: s₀) ++ [r + 1, 1, 1]) := by
    cases hinf : ModularGroup.psl2zToPSL2 ℚ γ • (OnePoint.infty : OnePoint ℚ) using OnePoint.rec
    with
    | infty =>
      obtain ⟨r, rfl⟩ := (ModularGroup.mem_stabilizer_psl2z_infty_iff γ).mp hinf
      exact ⟨[r + 1, 1, 1], by rw [hM_eq, hts_eq r], Or.inl ⟨r, rfl⟩⟩
    | coe x =>
      have hsmul : ModularGroup.pgl2zToPGL2 ℚ (hjPGL (negCFExpand x)) •
          (OnePoint.infty : OnePoint ℚ) = (x : OnePoint ℚ) := by
        simpa using hjPGL_smul_infty (negCFExpand x) (negCFExpand_isNegCF x)
      rw [hjPGL_eq_toPGL, ModularGroup.pgl2zToPGL2_toPGL_smul] at hsmul
      have hstab : ModularGroup.psl2zToPSL2 ℚ ((hjMatrixSL (negCFExpand x) : PSL(2, ℤ))⁻¹ * γ) •
          (OnePoint.infty : OnePoint ℚ) = OnePoint.infty := by
        rw [map_mul, map_inv, mul_smul, hinf, ← hsmul, inv_smul_smul]
      obtain ⟨r, hr⟩ := (ModularGroup.mem_stabilizer_psl2z_infty_iff _).mp hstab
      have hγ_eq : γ =
          (hjMatrixSL (negCFExpand x) : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ r := by
        rw [← hr, ← mul_assoc, mul_inv_cancel, one_mul]
      have hcf := negCFExpand_isNegCF x
      obtain ⟨a, s₀, has⟩ := List.exists_cons_of_ne_nil ((isNegCF_def _).mp hcf).1
      have hs₀ : ∀ c ∈ s₀, 2 ≤ c := isNegCF_cons_iff.mp (has ▸ hcf)
      refine ⟨negCFExpand x ++ [r + 1, 1, 1], ?_, Or.inr ⟨a, s₀, r, hs₀, by rw [has]⟩⟩
      rw [hM_eq, hγ_eq, map_mul, hts_eq r, ← hjPGL_eq_toPGL, hjPGL_append]
  obtain ⟨cs, hcs, hcs_form⟩ := h_cs_cases
  obtain ⟨u, su, hsu, htr_u, _⟩ := gl2_eq_cs_trace hcs hG hs hd
  have hf_eq : f = LaurentPolynomial.C su * T u * (hjQNqMat * hjQMatrix cs).trace :=
    laurentToLambda_injective (hf.trans htr_u)
  rcases hcs_form with ⟨r, rfl⟩ | ⟨a, s₀, r, hs₀, rfl⟩
  · left; have h0 : f = 0 := by rw [hf_eq, qTrace_rqPow_eq_zero, mul_zero]
    exact ⟨h0, by rw [h0, map_zero]⟩
  · have htr_sub := qTrace_append_c_one_one a s₀ (r + 1)
    simp only [show r + 1 - 1 = r by omega, show a - (r + 1) + 1 = a - r by omega] at htr_sub
    have hf_sub : f = -T (u + r) * (LaurentPolynomial.C su *
        (hjQNqMat * hjQMatrix ((a - r) :: s₀)).trace) := by
      rw [hf_eq, List.cons_append, htr_sub, T_add u r]; ring
    have hsu_mul : TraceNormalForm (LaurentPolynomial.C su *
        (hjQNqMat * hjQMatrix ((a - r) :: s₀)).trace) := by
      have hsub := hjQ_negCF_trace_cases ((a - r) :: s₀).length (a - r) s₀ le_rfl hs₀
      rcases hsu with rfl | rfl
      · simpa using hsub
      · rw [map_neg, map_one, neg_one_mul]
        simpa [T_zero] using mul_C_T_trace_cases 0 (by simp [T_zero]) hsub
    exact mul_C_T_trace_cases (u + r) hf_sub hsu_mul

private lemma evalOneLaurent_natAbs_eq_classical_trace {M : PGL(2, ℤ)}
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {f : ℤ[T;T⁻¹]} (hf : laurentToLambda f = (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace)
    {H : GL (Fin 2) ℤ} (hH : Matrix.ProjGenLinGroup.mk H = M) :
    (evalOneLaurent f).natAbs = (H : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs := by
  let Hq : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.map evalOneLambda G
  have hmk : Matrix.ProjGenLinGroup.mk Hq = Matrix.ProjGenLinGroup.mk H := by
    change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map evalOneLambda G) = _
    rw [← Matrix.ProjGenLinGroup.map_mk, hG, map_evalOneLambda_pgl2qHom, hH]
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk.symm
  have hev : evalOneLaurent f = (u : ℤ) * (H : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    calc evalOneLaurent f
        = evalOneLambda (laurentToLambda f) := (evalOneLambda_laurentToLambda f).symm
      _ = evalOneLambda ((G : Matrix (Fin 2) (Fin 2) LambdaRing).trace) := by rw [hf]
      _ = (Hq : Matrix (Fin 2) (Fin 2) ℤ).trace := by rw [ringHom_map_trace]; rfl
      _ = (u : ℤ) * (H : Matrix (Fin 2) (Fin 2) ℤ).trace := by
          rw [← hu, Units.val_mul, mul_scalar_trace]
  have hu_abs : (u : ℤ).natAbs = 1 := by
    rcases Int.isUnit_iff.mp u.isUnit with h1 | h1 <;> simp [h1]
  rw [hev, Int.natAbs_mul, hu_abs, one_mul]

/-- Sharp pure-sign characterization for determinant-`-1` $q$-traces before dividing by
`t = q^2 - q + 1` (Theorem `\ref{thm:palindrome}`, `quantized_symmetriesv4.tex:813-816`): for
any `M ∈ PGL(2, ℤ)` with `pglDet M = -1`, any lift `G : GL (Fin 2) LambdaRing` of `pgl2qHom M`
with determinant `± q^m t`, and any classical lift `H : GL (Fin 2) ℤ` of `M`, the Laurent
polynomial `f` with `laurentToLambda f = Tr(G)` has nonzero pure-sign coefficients
**if and only if** `2 ≤ |Tr(H)|` (whereas after dividing out `t`, `Tr(M_q)/t` has nonzero
pure-sign coefficients iff `Tr(H) ≠ 0`; see `qTrace_div_t_pureSign_iff_trace_ne_zero`). -/
theorem qTrace_det_neg_one_pureSign_iff {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {m : ℤ} {s : LambdaRingˣ} (hs : s = 1 ∨ s = -1) (hd : G.det = s * qUnit ^ m * tUnit)
    {f : ℤ[T;T⁻¹]} (hf : laurentToLambda f = (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace)
    {H : GL (Fin 2) ℤ} (hH : Matrix.ProjGenLinGroup.mk H = M) :
    LaurentPureSign f ↔ 2 ≤ (H : Matrix (Fin 2) (Fin 2) ℤ).trace.natAbs := by
  have hnat := evalOneLaurent_natAbs_eq_classical_trace hG hf hH
  rcases gl2_det_neg_one_trace_cases hM hG hs hd hf with
      ⟨rfl, _⟩ | ⟨k, s₀, hs₀, rfl, hev1⟩ |
      ⟨k, s₀, P, W, hs₀, hPnn, hPne, _, _, rfl, _, hev2⟩
  · exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ by simp at hnat; omega⟩
  · have hnot : ¬ LaurentPureSign (LaurentPolynomial.C s₀ * T k * tLaurent) := by
      rw [laurentPureSign_C_sign_mul_T_iff hs₀]; exact not_laurentPureSign_tLaurent
    exact ⟨fun h ↦ absurd h hnot, fun h ↦ by omega⟩
  · have hps : LaurentPureSign (LaurentPolynomial.C s₀ * T k * Polynomial.toLaurent P) := by
      rw [laurentPureSign_C_sign_mul_T_iff hs₀]; exact laurentPureSign_toLaurent hPnn hPne
    exact ⟨fun _ ↦ by omega, fun _ ↦ hps⟩

/-- Pure-sign positivity after dividing out `t = q^2 - q + 1` (Theorem `\ref{thm:palindrome}`,
`quantized_symmetriesv4.tex:813-816`): for `M ∈ PGL(2, ℤ)` with `pglDet M = -1`, `Tr(G) / t`
has nonzero pure-sign coefficients **if and only if** `Tr(H) ≠ 0`. -/
theorem qTrace_div_t_pureSign_iff_trace_ne_zero {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    {G : GL (Fin 2) LambdaRing} (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {m : ℤ} {s : LambdaRingˣ} (hs : s = 1 ∨ s = -1) (hd : G.det = s * qUnit ^ m * tUnit)
    {w : ℤ[T;T⁻¹]}
    (hw : laurentToLambda (tLaurent * w) = (G : Matrix (Fin 2) (Fin 2) LambdaRing).trace)
    {H : GL (Fin 2) ℤ} (hH : Matrix.ProjGenLinGroup.mk H = M) :
    LaurentPureSign w ↔ (H : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 0 := by
  have hnat := evalOneLaurent_natAbs_eq_classical_trace hG hw hH
  have hne_iff : (evalOneLaurent (tLaurent * w)).natAbs ≠ 0 ↔
      (H : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 0 := by rw [hnat]; exact Int.natAbs_ne_zero
  rcases gl2_det_neg_one_trace_cases hM hG hs hd hw with
      ⟨htw0, hev0⟩ | ⟨k, s₀, hs₀, htw, hev1⟩ |
      ⟨k, s₀, P, W, hs₀, _, _, hWnn, hWne, htw, hPW, hev2⟩
  · have hw0 : w = 0 := (mul_eq_zero.mp htw0).resolve_left tLaurent_ne_zero
    subst hw0
    exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ by rw [← hne_iff, hev0] at h; exact absurd rfl h⟩
  · have hw_eq : w = LaurentPolynomial.C s₀ * T k :=
      mul_left_cancel₀ tLaurent_ne_zero (by rw [htw]; ring)
    have hps : LaurentPureSign w := by
      rw [hw_eq, ← mul_one (LaurentPolynomial.C s₀ * T k), laurentPureSign_C_sign_mul_T_iff hs₀]
      exact ⟨one_ne_zero, Or.inl fun d ↦ by
        rw [LaurentPolynomial.coeff_one]; split_ifs <;> norm_num⟩
    exact ⟨fun _ ↦ hne_iff.mp (by rw [hev1]; norm_num), fun _ ↦ hps⟩
  · have hw_eq : w = LaurentPolynomial.C s₀ * T k * Polynomial.toLaurent W :=
      mul_left_cancel₀ tLaurent_ne_zero (by rw [htw, hPW]; ring)
    have hps : LaurentPureSign w := by
      rw [hw_eq, laurentPureSign_C_sign_mul_T_iff hs₀]; exact laurentPureSign_toLaurent hWnn hWne
    exact ⟨fun _ ↦ hne_iff.mp (by omega), fun _ ↦ hps⟩

/-- Zero-trace reflection case (`Tr(M) = 0`, e.g., `N`, `N S`, `N R^r`, `J`): for all these
determinant-`-1` reflections, `Tr(M_q) = 0`. -/
theorem qTrace_reflNeg_eq_zero (r : ℤ) :
    hjQNqMat.trace = 0 ∧
      (hjQNqMat * hjQMatrix [0]).trace = 0 ∧
      (hjQNqMat * hjQMatrix [r + 1, 1, 1]).trace = 0 ∧
      (matNq : Matrix (Fin 2) (Fin 2) LambdaRing).trace = 0 ∧
      (matJq : Matrix (Fin 2) (Fin 2) LambdaRing).trace = 0 := by
  have h1m1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
  refine ⟨by simp [Matrix.trace_fin_two, hjQNqMat_apply], ?_, qTrace_rqPow_eq_zero r,
    by simp [Matrix.trace_fin_two, matNq_apply], by simp [Matrix.trace_fin_two, matJq_apply]⟩
  have hq0 : qIntLaurent 0 = 0 := by rw [qIntLaurent_def, qIntZ_zero]
  rw [hjQMatrix_singleton, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply, hq0, zero_sub,
    mul_zero, add_zero, mul_one]
  linear_combination -h1m1

/-- Boundary case `|Tr(M)| = 1` (`M = N R S`, `cs = [1]`, `Tr(M) = -1`):
`Tr(N_q R_q S_q) = -q + 1 - q^{-1} = -q^{-1} t`, so dividing out `t = q^2 - q + 1` (as permitted
in Theorem `\ref{thm:palindrome}`, `quantized_symmetriesv4.tex:813-816`) yields pure sign `1`,
whereas `Tr(N_q R_q S_q)` itself has mixed signs (`+1` at degree `0` and `-1` at degrees `±1`).
Thus `qTrace_det_neg_one_pureSign_iff` requires `2 ≤ |Tr(M)|` before dividing by `t`, while
`qTrace_div_t_pureSign_iff_trace_ne_zero` requires only `Tr(M) ≠ 0`. -/
theorem qTrace_abs_one_mixed_signs :
    (hjReflNegMat * TauCeti.hjMatrix [1]).trace = -1 ∧
      (hjQNqMat * hjQMatrix [1]).trace = -T 1 + 1 - T (-1) ∧
      (hjQNqMat * hjQMatrix [1]).trace = -T (-1) * tLaurent ∧
      ((hjQNqMat * hjQMatrix [1]).trace).coeff 0 = 1 ∧
      ((hjQNqMat * hjQMatrix [1]).trace).coeff 1 = -1 ∧
      ((hjQNqMat * hjQMatrix [1]).trace).coeff (-1) = -1 ∧
      ¬ LaurentPureSign (hjQNqMat * hjQMatrix [1]).trace ∧
      ¬ LaurentNonnegCoeffs (hjQNqMat * hjQMatrix [1]).trace ∧
      ¬ LaurentNonposCoeffs (hjQNqMat * hjQMatrix [1]).trace := by
  have hcl : (hjReflNegMat * TauCeti.hjMatrix [1]).trace = -1 := by
    rw [Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.hjMatrix_singleton]
  have hq : (hjQNqMat * hjQMatrix [1]).trace = -T 1 + 1 - T (-1) := by
    have hq1 : qIntLaurent 1 = 1 := by rw [qIntLaurent_def, qIntZ_one]
    rw [hjQMatrix_singleton, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hjQNqMat_apply, hjQStep_apply, hq1,
      sub_self, T_zero, mul_zero, add_zero, mul_one]; ring
  have ht : (hjQNqMat * hjQMatrix [1]).trace = -T (-1) * tLaurent := by
    have hm12 : (T (-1) : ℤ[T;T⁻¹]) * T 2 = T 1 := T_mul_T (-1) 2
    have hm11 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [T_mul_T]; simp
    rw [hq, tLaurent_def, neg_mul, mul_add, mul_sub, mul_one, hm12, hm11]; ring
  have hc0 : ((hjQNqMat * hjQMatrix [1]).trace).coeff 0 = 1 := by rw [hq]; simp
  have hc1 : ((hjQNqMat * hjQMatrix [1]).trace).coeff 1 = -1 := by rw [hq]; simp
  have hcm1 : ((hjQNqMat * hjQMatrix [1]).trace).coeff (-1) = -1 := by rw [hq]; simp
  have hnn : ¬ LaurentNonnegCoeffs (hjQNqMat * hjQMatrix [1]).trace := fun h ↦ by have := h 1; omega
  have hnp : ¬ LaurentNonposCoeffs (hjQNqMat * hjQMatrix [1]).trace := fun h ↦ by have := h 0; omega
  exact ⟨hcl, hq, ht, hc0, hc1, hcm1, fun h ↦ h.2.elim hnn hnp, hnn, hnp⟩

/-! ### 4. Worked Example $M = N R^2 S R^2 S R^3 S$ (Section 2.3, lines 1002–1019) -/

/-- Quantized matrix `N_q M_q(2, 2, 3)` for the non-unimodal worked example
`M = N R^2 S R^2 S R^3 S = [[-7, 3], [5, -2]]`. -/
noncomputable def matExNonUnimodal : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  hjQNqMat * hjQMatrix [2, 2, 3]

theorem matExNonUnimodal_def : matExNonUnimodal = hjQNqMat * hjQMatrix [2, 2, 3] := by rfl

/-- Worked example `M = N R^2 S R^2 S R^3 S` (`quantized_symmetriesv4.tex:1002-1019`): verifies
the classical matrix `[[-7, 3], [5, -2]]`, the projective decomposition `M = N R^2 S R^2 S R^3 S`,
the exact entries of `q N_q M_q(2, 2, 3)` (matching lines 1013–1016), the trace
`-(1 + q + 2q^2 + q^3 + 2q^4 + q^5 + q^6)` (palindromic, pure-sign, divisible by `t`, and
non-unimodal at degree `3`), and the `GL(2, Λ)` lift identity. -/
theorem hjQ_example_non_unimodal :
    hjReflNegMat * TauCeti.hjMatrix [2, 2, 3] = !![-7, 3; 5, -2] ∧
      ModularGroup.pglN * hjPGL [2, 2, 3] =
        ModularGroup.pglN * ModularGroup.pglT ^ 2 * ModularGroup.pglS *
          ModularGroup.pglT ^ 2 * ModularGroup.pglS * ModularGroup.pglT ^ 3 * ModularGroup.pglS ∧
      (T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal =
        !![-T 5 - T 4 - T 3 - 2 * T 2 - T 1 - 1, T 5 + T 3 + T 2;
          T 6 + T 5 + T 4 + T 3 + T 2, -T 6 - T 4] ∧
      ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace =
        -(1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6) ∧
      ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace =
        -tLaurent * (1 + 2 * T 1 + 3 * T 2 + 2 * T 3 + T 4) ∧
      matExNonUnimodal.trace =
        -T (-1) * (1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6) ∧
      LaurentPureSign ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace ∧
      ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff 2 = -2 ∧
      ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff 3 = -1 ∧
      ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff 4 = -2 ∧
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) qUnit *
          (matNq * hjQMatrixGL [2, 2, 3]) : GL (Fin 2) LambdaRing) :
          Matrix (Fin 2) (Fin 2) LambdaRing).trace =
        laurentToLambda (-(1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6)) := by
  have hcl : hjReflNegMat * TauCeti.hjMatrix [2, 2, 3] = !![-7, 3; 5, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.hjMatrix_cons, TauCeti.hjMatrix_nil, Matrix.mul_apply, Fin.sum_univ_two]
  have hpgl : ModularGroup.pglN * hjPGL [2, 2, 3] =
      ModularGroup.pglN * ModularGroup.pglT ^ 2 * ModularGroup.pglS *
        ModularGroup.pglT ^ 2 * ModularGroup.pglS * ModularGroup.pglT ^ 3 * ModularGroup.pglS := by
    rw [hjPGL_cons, hjPGL_cons, hjPGL_singleton]; simp only [mul_assoc]; rfl
  have hq2 : qIntLaurent 2 = 1 + T 1 := by
    have h := qIntZ_succ qLaurentUnit 1
    rw [qIntZ_one, val_qLaurentUnit_zpow, ← qIntLaurent_def] at h
    simpa [one_add_one_eq_two] using h
  have hq3 : qIntLaurent 3 = 1 + T 1 + T 2 := by
    have h := qIntZ_succ qLaurentUnit 2
    rw [val_qLaurentUnit_zpow, ← qIntLaurent_def, ← qIntLaurent_def, hq2] at h
    simpa [show (2 + 1 : ℤ) = 3 by norm_num, add_assoc] using h
  have hTp : ∀ n : ℕ, (T (n : ℤ) : ℤ[T;T⁻¹]) = T 1 ^ n := fun n ↦ by rw [T_pow, mul_one]
  have hT2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := hTp 2
  have hT3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := hTp 3
  have hT4 : (T 4 : ℤ[T;T⁻¹]) = T 1 ^ 4 := hTp 4
  have hT5 : (T 5 : ℤ[T;T⁻¹]) = T 1 ^ 5 := hTp 5
  have hT6 : (T 6 : ℤ[T;T⁻¹]) = T 1 ^ 6 := hTp 6
  have hmat : (T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal =
      !![-T 5 - T 4 - T 3 - 2 * T 2 - T 1 - 1, T 5 + T 3 + T 2;
        T 6 + T 5 + T 4 + T 3 + T 2, -T 6 - T 4] := by
    have hm11 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [T_mul_T]; simp
    have hNq_T1 : (T 1 : ℤ[T;T⁻¹]) • hjQNqMat = !![-T 1, T 1 - 1; T 1 ^ 2 - T 1, T 1] := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hjQNqMat_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      · ring
      · linear_combination -hm11
      · ring
      · ring
    have hstep2 : hjQStep 2 = !![1 + T 1, -T 1; 1, 0] := by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [hjQStep_apply, hq2]
    have hstep3 : hjQStep 3 = !![1 + T 1 + T 2, -T 2; 1, 0] := by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [hjQStep_apply, hq3]
    rw [matExNonUnimodal_def, hjQMatrix_cons, hjQMatrix_cons, hjQMatrix_singleton,
      ← Matrix.smul_mul, hNq_T1, hstep2, hstep3]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hT2, hT3, hT4, hT5, hT6] <;> ring
  have htr : ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace =
      -(1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6) := by
    rw [hmat, Matrix.trace_fin_two]; simp; ring
  have htdiv : ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace =
      -tLaurent * (1 + 2 * T 1 + 3 * T 2 + 2 * T 3 + T 4) := by
    rw [htr, tLaurent_def, hT2, hT3, hT4, hT5, hT6]; ring
  have htr0 : matExNonUnimodal.trace =
      -T (-1) * (1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6) := by
    have htr1 := congrArg (T (-1) * ·) htr
    rw [← smul_eq_mul, ← Matrix.trace_smul, smul_smul, ← T_add, neg_add_cancel, T_zero,
      one_smul] at htr1
    rw [htr1]; ring
  have hPex : -(1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6 : ℤ[T;T⁻¹]) =
      -Polynomial.toLaurent (1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) := by
    simp [map_add, map_mul, map_pow, map_ofNat, Polynomial.toLaurent_X, T_pow]
  have hps : LaurentPureSign ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace := by
    rw [htr, hPex, laurentPureSign_neg_iff]
    refine laurentPureSign_toLaurent ?_ ?_
    · rw [show (2 : ℤ[X]) * X ^ 2 = X ^ 2 + X ^ 2 by ring,
        show (2 : ℤ[X]) * X ^ 4 = X ^ 4 + X ^ 4 by ring]
      exact polyNonneg_add (polyNonneg_add (polyNonneg_add (polyNonneg_add (polyNonneg_add
        (polyNonneg_add polyNonneg_one polyNonneg_X)
        (polyNonneg_add (polyNonneg_X_pow 2) (polyNonneg_X_pow 2))) (polyNonneg_X_pow 3))
        (polyNonneg_add (polyNonneg_X_pow 4) (polyNonneg_X_pow 4))) (polyNonneg_X_pow 5))
        (polyNonneg_X_pow 6)
    · intro h0; have hev := congrArg (Polynomial.eval (1 : ℤ)) h0; norm_num at hev
  have hneg : ∀ (f : ℤ[T;T⁻¹]) (d : ℤ), (-f).coeff d = -f.coeff d := fun f d ↦ by
    rw [← neg_one_mul, ← map_one (LaurentPolynomial.C (R := ℤ)), ← map_neg,
      LaurentPolynomial.coeff_C_mul]; ring
  have hPcoef (n : ℕ) :
      ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff (n : ℤ) =
        -(1 + X + Polynomial.C 2 * X ^ 2 + X ^ 3 +
            Polynomial.C 2 * X ^ 4 + X ^ 5 + X ^ 6 : ℤ[X]).coeff n := by
    rw [htr, hPex, hneg, coeff_toLaurent_natCast, ← map_ofNat Polynomial.C 2]
  have hc2 : ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff 2 = -2 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, hPcoef 2]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hc3 : ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff 3 = -1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, hPcoef 3]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hc4 : ((T 1 : ℤ[T;T⁻¹]) • matExNonUnimodal).trace.coeff 4 = -2 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, hPcoef 4]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hgl : ((Matrix.GeneralLinearGroup.scalar (Fin 2) qUnit *
        (matNq * hjQMatrixGL [2, 2, 3]) : GL (Fin 2) LambdaRing) :
        Matrix (Fin 2) (Fin 2) LambdaRing).trace =
      laurentToLambda (-(1 + T 1 + 2 * T 2 + T 3 + 2 * T 4 + T 5 + T 6)) := by
    rw [Units.val_mul, scalar_mul_trace, ← map_laurentToLambda_hjQNqMat_mul_hjQMatrix,
      val_qUnit, qElem_def, ← ringHom_map_trace, ← map_mul, ← smul_eq_mul, ← Matrix.trace_smul]
    exact congrArg laurentToLambda htr
  exact ⟨hcl, hpgl, hmat, htr, htdiv, htr0, hps, hc2, hc3, hc4, hgl⟩

end Papers.arxiv_2503_02122
