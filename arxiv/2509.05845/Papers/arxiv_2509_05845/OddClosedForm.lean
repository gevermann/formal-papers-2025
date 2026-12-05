module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rogelio N. Lopez-Bonilla, Julian Allagan,
   Shawn M. Langley, Angel J. Clinton, "Golden Ratio Growth and Phase Transitions in Chromatic
   Counts of Circular Chord Graphs", arXiv:2509.05845, https://arxiv.org/abs/2509.05845.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2509_05845.Defs

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Spectral Factorization, Closed Form, and Golden-Ratio Asymptotics

Spectral factorization of the `12 × 12` single-window transfer matrix `singleWindowMatrix 3 3`,
Newton–Girard root-power-sum evaluation of its power traces via `Nat.lucas`, period-`3` cosines,
and the cubic recurrence `cubicSeq`, quantitative golden-ratio vs. supergolden-ratio
asymptotics, and the `n = 10` inclusion–exclusion
identity.

## Main declarations

- **Cubic sequence and roots**: `cubicSeq`, `cubicPoly`,
  `cubicRealRoot`, `cubicComplexRoot`, `cubicPoly_map_complex_eq_mul_linear`,
  `cubicRoots_pairwise_ne`, `cubicSeq_eq_root_pow_sum`, `abs_cubicSeq_le`.
- **Spectrum and trace of `singleWindowMatrix 3 3`**:
  `charpoly_singleWindowMatrix_three_three`, `lucas_eq_goldenRatio_pow_add_goldenConj_pow`,
  `trace_singleWindowMatrix_three_three_pow_real`, `trace_singleWindowMatrix_three_three_pow`.
- **Golden-ratio asymptotics**:
  `supergoldenRatio_lt_goldenRatio`, `closedFormSeq`, `abs_closedFormSeq_sub_goldenRatio_pow_le`,
  `closedFormSeq_pos_of_nine_le`, `abs_log_closedFormSeq_sub_le`,
  `exists_abs_log_closedFormSeq_sub_le`.
- **Inclusion–exclusion at `n = 10`**: `oppositeTieSet`, `card_oppositeTieSet`,
  `disjoint_oppositeTieSet`, `threeColorCount_ten_eq_local_sub`,
  `localChromaticCount_ten_three_three`, `threeColorCount_ten`.

## Source correspondence

Corresponds to `arXiv:2509.05845`:
- Section 3 (`\label{thm:closed-form-k3-odd}`, lines 149–206): `cubicSeq`, `cubicPoly`,
  `charpoly_singleWindowMatrix_three_three`, `trace_singleWindowMatrix_three_three_pow_real`,
  `trace_singleWindowMatrix_three_three_pow`, `closedFormSeq`,
  `abs_closedFormSeq_sub_goldenRatio_pow_le`.
- Section 3 inline `n = 10` example (lines 235–242): `oppositeTieSet`, `card_oppositeTieSet`,
  `disjoint_oppositeTieSet`, `threeColorCount_ten_eq_local_sub`,
  `localChromaticCount_ten_three_three`, `threeColorCount_ten`.
- Section 5 (`\label{fig:asymptotic}`, lines 441–463): `closedFormSeq_pos_of_nine_le`,
  `abs_log_closedFormSeq_sub_le`, `exists_abs_log_closedFormSeq_sub_le`.

## Formalization Notes

In Section 3 (line 151 of `arXiv:2509.05845`), the displayed degree-`10` polynomial
`$(\lambda^2 - \lambda - 1)(\lambda^2 + \lambda + 1)(\lambda^3 + \lambda^2 + 1)^2$` omits the
factor `$(\lambda - 1)^2$` of the full `12 × 12` transfer matrix `singleWindowMatrix 3 3`; the two
unit eigenvalues `1, 1` contribute `1^n + 1^n = 2`, matching the additive `+ 2` term determined in
lines 194–198 so the closed-form formula holds directly for `((singleWindowMatrix 3 3) ^ n).trace`.
-/

public section

namespace Papers.arxiv_2509_05845

open SimpleGraph Polynomial

/-! ### Auxiliary Cubic Sequence and Roots of `X ^ 3 + X ^ 2 + 1` -/

section CubicSequence

/-- The integer linear recurrence sequence `(s_n)_{n ≥ 0}` with initial values `s_0 = 3`,
`s_1 = -1`, `s_2 = 1` and recurrence `s_{n + 3} = -s_{n + 2} - s_n`. -/
def cubicSeq (n : ℕ) : ℤ :=
  ((fun t : ℤ × ℤ × ℤ ↦ (t.2.1, t.2.2, -t.2.2 - t.1))^[n] (3, -1, 1)).1

/-- Defining iterated-state formula for `cubicSeq`. -/
theorem cubicSeq_def (n : ℕ) :
    cubicSeq n = ((fun t : ℤ × ℤ × ℤ ↦ (t.2.1, t.2.2, -t.2.2 - t.1))^[n] (3, -1, 1)).1 := by rfl

@[simp, grind =] theorem cubicSeq_zero : cubicSeq 0 = 3 := by rfl
@[simp, grind =] theorem cubicSeq_one : cubicSeq 1 = -1 := by rfl
@[simp, grind =] theorem cubicSeq_two : cubicSeq 2 = 1 := by rfl

/-- Third-order homogeneous recurrence `cubicSeq (n + 3) = -cubicSeq (n + 2) - cubicSeq n`. -/
@[simp, grind =]
theorem cubicSeq_add_three (n : ℕ) :
    cubicSeq (n + 3) = -cubicSeq (n + 2) - cubicSeq n := by
  simp [cubicSeq_def, Function.iterate_succ_apply']

/-- The characteristic cubic polynomial `X ^ 3 + X ^ 2 + 1` over `ℤ`. -/
noncomputable def cubicPoly : ℤ[X] := X ^ 3 + X ^ 2 + 1

/-- Unfolding lemma for `cubicPoly`. -/
theorem cubicPoly_def : cubicPoly = X ^ 3 + X ^ 2 + 1 := by rfl

/-- The unique real root `r = -Real.supergoldenRatio` of `X ^ 3 + X ^ 2 + 1`. -/
noncomputable def cubicRealRoot : ℝ := -Real.supergoldenRatio

/-- Unfolding lemma for `cubicRealRoot`. -/
theorem cubicRealRoot_def : cubicRealRoot = -Real.supergoldenRatio := by rfl

/-- The lower-half-plane non-real root `u = -Complex.supergoldenConj` of `X ^ 3 + X ^ 2 + 1`. -/
noncomputable def cubicComplexRoot : ℂ := -Complex.supergoldenConj

/-- Unfolding lemma for `cubicComplexRoot`. -/
theorem cubicComplexRoot_def : cubicComplexRoot = -Complex.supergoldenConj := by rfl

/-- Complete linear factorization of `cubicPoly` over `ℂ` into `cubicRealRoot`, `cubicComplexRoot`,
and `starRingEnd ℂ cubicComplexRoot`. -/
theorem cubicPoly_map_complex_eq_mul_linear :
    cubicPoly.map (Int.castRingHom ℂ) =
      (X - C (cubicRealRoot : ℂ)) * (X - C cubicComplexRoot) *
        (X - C (starRingEnd ℂ cubicComplexRoot)) := by
  have hfac := congrArg (fun p : ℂ[X] ↦ -(p.comp (-X)))
    Polynomial.supergoldenPoly_map_complex_eq_mul_linear
  have hlhs : -((Polynomial.supergoldenPoly.map (Int.castRingHom ℂ)).comp (-X)) =
      cubicPoly.map (Int.castRingHom ℂ) := by
    rw [Polynomial.supergoldenPoly_def, cubicPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, sub_comp, pow_comp, X_comp, one_comp]
    ring
  rw [hlhs] at hfac
  rw [hfac, cubicRealRoot_def, cubicComplexRoot_def]
  simp only [mul_comp, sub_comp, X_comp, C_comp, Complex.ofReal_neg, map_neg]
  ring

/-- The three complex roots of `cubicPoly` are pairwise distinct. -/
theorem cubicRoots_pairwise_ne :
    (cubicRealRoot : ℂ) ≠ cubicComplexRoot ∧
      (cubicRealRoot : ℂ) ≠ starRingEnd ℂ cubicComplexRoot ∧
      cubicComplexRoot ≠ starRingEnd ℂ cubicComplexRoot := by
  rw [cubicRealRoot_def, cubicComplexRoot_def]
  refine ⟨fun h ↦ Complex.supergoldenConj_ne_ofReal Real.supergoldenRatio
      (neg_injective (by simpa using h.symm)), fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (starRingEnd ℂ) h
    simp only [Complex.ofReal_neg, map_neg, Complex.conj_conj, Complex.conj_ofReal] at hc
    exact Complex.supergoldenConj_ne_ofReal Real.supergoldenRatio (neg_injective hc.symm)
  · simp only [map_neg] at h
    exact Complex.supergoldenConj_ne_conj (neg_injective h)

private lemma cubicRoot_pow_add_three {z : ℂ}
    (hz : z = (cubicRealRoot : ℂ) ∨ z = cubicComplexRoot ∨ z = starRingEnd ℂ cubicComplexRoot)
    (n : ℕ) : z ^ (n + 3) = -z ^ (n + 2) - z ^ n := by
  have heval : (cubicPoly.map (Int.castRingHom ℂ)).eval z = 0 := by
    rw [cubicPoly_map_complex_eq_mul_linear]; rcases hz with rfl | rfl | rfl <;> simp
  rw [cubicPoly_def] at heval
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    eval_add, eval_pow, eval_X, eval_one] at heval
  have h3 : z ^ 3 = -z ^ 2 - 1 := by linear_combination heval
  rw [pow_add, pow_add, h3]; ring

/-- Newton–Girard power-sum identity: `cubicSeq n` equals the `n`-th power sum of the three
complex roots of `X ^ 3 + X ^ 2 + 1`. -/
theorem cubicSeq_eq_root_pow_sum (n : ℕ) :
    (cubicSeq n : ℂ) =
      (cubicRealRoot : ℂ) ^ n + cubicComplexRoot ^ n + (starRingEnd ℂ cubicComplexRoot) ^ n := by
  set r₁ : ℂ := (cubicRealRoot : ℂ); set r₂ : ℂ := cubicComplexRoot
  set r₃ : ℂ := starRingEnd ℂ cubicComplexRoot
  have hpoly : (X ^ 3 + X ^ 2 + 1 : ℂ[X]) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X -
        C (r₁ * r₂ * r₃) := by
    calc (X ^ 3 + X ^ 2 + 1 : ℂ[X]) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
          simpa [cubicPoly_def, r₁, r₂, r₃] using cubicPoly_map_complex_eq_mul_linear
      _ = _ := by simp only [map_add, map_mul]; ring
  have hc2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hpoly
  have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_C_mul, coeff_C, coeff_X,
    ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff, mul_one, mul_zero,
    add_zero, zero_add, sub_zero] at hc2 hc1
  have hsum1 : r₁ + r₂ + r₃ = -1 := by linear_combination hc2
  have hsum2 : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 1 := by
    linear_combination (r₁ + r₂ + r₃ - 1) * hsum1 + 2 * hc1
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp; norm_num
    | 1 => simpa using hsum1.symm
    | 2 => simpa using hsum2.symm
    | m + 3 =>
      rw [cubicSeq_add_three, Int.cast_sub, Int.cast_neg, ih (m + 2) (by omega), ih m (by omega),
        cubicRoot_pow_add_three (Or.inl rfl) m, cubicRoot_pow_add_three (Or.inr (Or.inl rfl)) m,
        cubicRoot_pow_add_three (Or.inr (Or.inr rfl)) m]
      ring

/-- Sharp modulus bound `|cubicSeq n| ≤ Real.supergoldenRatio ^ n + 2` from the Pisot property
`‖Complex.supergoldenConj‖ < 1`. -/
theorem abs_cubicSeq_le_supergoldenRatio_pow_add_two (n : ℕ) :
    |(cubicSeq n : ℝ)| ≤ Real.supergoldenRatio ^ n + 2 := by
  have hnorm_eq : |(cubicSeq n : ℝ)| = ‖(cubicSeq n : ℂ)‖ := by
    rw [show (cubicSeq n : ℂ) = ((cubicSeq n : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, cubicSeq_eq_root_pow_sum]
  have htri : ‖(cubicRealRoot : ℂ) ^ n + cubicComplexRoot ^ n +
      (starRingEnd ℂ cubicComplexRoot) ^ n‖ ≤
      ‖(cubicRealRoot : ℂ)‖ ^ n + ‖cubicComplexRoot‖ ^ n +
        ‖starRingEnd ℂ cubicComplexRoot‖ ^ n := by
    refine (norm_add_le _ _).trans ?_
    simpa [norm_pow] using add_le_add_right
      (norm_add_le ((cubicRealRoot : ℂ) ^ n) (cubicComplexRoot ^ n))
      ‖(starRingEnd ℂ cubicComplexRoot) ^ n‖
  have hr : ‖(cubicRealRoot : ℂ)‖ = Real.supergoldenRatio := by
    rw [cubicRealRoot_def, Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.supergoldenRatio_pos]
  have hu_pow : ‖cubicComplexRoot‖ ^ n ≤ 1 := by
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [cubicComplexRoot_def, norm_neg]; exact Complex.norm_supergoldenConj_lt_one.le
  have hub_pow : ‖starRingEnd ℂ cubicComplexRoot‖ ^ n ≤ 1 := by rwa [Complex.norm_conj]
  rw [hr] at htri; linarith

/-- Exponential growth bound `|cubicSeq n| ≤ 3 * Real.supergoldenRatio ^ n` for all `n : ℕ`. -/
theorem abs_cubicSeq_le (n : ℕ) :
    |(cubicSeq n : ℝ)| ≤ 3 * Real.supergoldenRatio ^ n := by
  have h1 : (1 : ℝ) ≤ Real.supergoldenRatio ^ n := one_le_pow₀ Real.one_lt_supergoldenRatio.le
  linarith [abs_cubicSeq_le_supergoldenRatio_pow_add_two n]

end CubicSequence

/-! ### Characteristic Polynomial and Trace of `singleWindowMatrix 3 3` -/

section SingleWindowSpectrum

private def tripleVec : Fin 12 → Fin 3 → Fin 3 := ![
  ![0, 1, 0], ![1, 2, 1], ![2, 0, 2], ![0, 2, 0], ![1, 0, 1], ![2, 1, 2],
  ![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![0, 2, 1], ![1, 0, 2], ![2, 1, 0] ]

private lemma tripleVec_adj (m : Fin 12) (i : Fin 3) (h : i.val + 1 < 3) :
    tripleVec m ⟨i.val + 1, h⟩ ≠ tripleVec m i := by
  fin_cases m <;> fin_cases i <;> revert h <;> decide

private def tripleIdx : Fin 3 → Fin 3 → Fin 3 → Fin 12
  | 0, 1, 0 => 0 | 1, 2, 1 => 1 | 2, 0, 2 => 2
  | 0, 2, 0 => 3 | 1, 0, 1 => 4 | 2, 1, 2 => 5
  | 0, 1, 2 => 6 | 1, 2, 0 => 7 | 2, 0, 1 => 8
  | 0, 2, 1 => 9 | 1, 0, 2 => 10 | 2, 1, 0 => 11
  | _, _, _ => 0

private lemma tripleVec_tripleIdx :
    ∀ a b c : Fin 3, b ≠ a → c ≠ b → ∀ i : Fin 3, tripleVec (tripleIdx a b c) i = ![a, b, c] i :=
  by decide

private def fin12EquivLegalWindow : Fin 12 ≃ LegalWindow 3 3 where
  toFun m := ⟨tripleVec m, tripleVec_adj m⟩
  invFun w := tripleIdx (w 0) (w 1) (w 2)
  left_inv m := by fin_cases m <;> rfl
  right_inv w := by
    ext i
    rw [LegalWindow.coe_mk, tripleVec_tripleIdx (w 0) (w 1) (w 2) (w.adj_ne 0 (by decide))
      (w.adj_ne 1 (by decide)) i]
    fin_cases i <;> rfl

private def rawM12 : Fin 12 → Fin 12 → ℤ := ![
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ]

private def rawP12 : Fin 12 → Fin 12 → ℤ := ![
  ![1, 1, 0, 1, 0, -1, 0, 1, -1, 1, 0, 0], ![-1, 0, 0, 1, 0, -1, -1, 0, 0, -1, 1, -1],
  ![0, -1, 0, 1, 0, -1, 1, -1, 1, 0, -1, 1], ![1, 0, 0, 1, 0, 1, -1, 1, -1, -1, 0, 0],
  ![0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, -1], ![-1, -1, 0, 1, 0, 1, 0, -1, 1, 1, -1, 1],
  ![-1, 0, 1, 0, 1, 0, 0, -1, 0, 0, -1, 1], ![0, -1, 1, 0, 1, 0, 0, 1, -1, 0, 0, -1],
  ![1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0], ![-1, -1, 1, 0, -1, 0, 0, 0, -1, 0, 1, -1],
  ![1, 0, 1, 0, -1, 0, 0, -1, 1, 0, -1, 0], ![0, 1, 1, 0, -1, 0, 0, 1, 0, 0, 0, 1] ]

private def rawQ12 : Fin 12 → Fin 12 → ℤ := ![
  ![2, -4, 2, 4, -2, -2, -2, -2, 4, 2, 2, -4], ![2, 2, -4, -2, 4, -2, 4, -2, -2, -4, 2, 2],
  ![0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3], ![3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 3, 3, 3, -3, -3, -3], ![-3, -3, -3, 3, 3, 3, 0, 0, 0, 0, 0, 0],
  ![-2, -4, 6, -2, 6, -4, 0, 2, -2, 0, -2, 2], ![-2, 2, 0, -2, 0, 2, -6, 8, -2, -6, -2, 8],
  ![-4, 4, 0, -4, 0, 4, -6, 4, 2, -6, 2, 4], ![6, -2, -4, -4, -2, 6, -2, 0, 2, 2, 0, -2],
  ![0, -2, 2, 2, -2, 0, -2, -6, 8, 8, -6, -2], ![0, -4, 4, 4, -4, 0, 2, -6, 4, 4, -6, 2] ]

private def rawD12 : Fin 12 → Fin 12 → ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1] ]

private lemma reindex_singleWindowMatrix_eq_rawM12 :
    Matrix.reindex fin12EquivLegalWindow.symm fin12EquivLegalWindow.symm
      (singleWindowMatrix 3 3) = Matrix.of rawM12 := by
  have hstep : ∀ i j : Fin 12,
      (if tripleVec j 0 = tripleVec i 1 ∧ tripleVec j 1 = tripleVec i 2 ∧
        tripleVec j 2 ≠ tripleVec i 0 then (1 : ℤ) else 0) = rawM12 i j := by decide
  ext i j
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    singleWindowMatrix_apply, singleWindowStep_iff (by decide : 2 ≤ 3), Matrix.of_apply,
    ← hstep i j]
  congr 1
  simp [Fin.forall_fin_two, fin12EquivLegalWindow, and_assoc]

private def fastMul12 (A B : Fin 12 → Fin 12 → ℤ) (i j : Fin 12) : ℤ :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
    A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j +
    A i 8 * B 8 j + A i 9 * B 9 j + A i 10 * B 10 j + A i 11 * B 11 j

private lemma mul_of_eq_fastMul12 (A B : Fin 12 → Fin 12 → ℤ) :
    Matrix.of A * Matrix.of B = Matrix.of (fastMul12 A B) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, fastMul12]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply, add_zero]
  change A i 0 * B 0 j + (A i 1 * B 1 j + (A i 2 * B 2 j + (A i 3 * B 3 j +
    (A i 4 * B 4 j + (A i 5 * B 5 j + (A i 6 * B 6 j + (A i 7 * B 7 j +
    (A i 8 * B 8 j + (A i 9 * B 9 j + (A i 10 * B 10 j + A i 11 * B 11 j)))))))))) = _
  ring

private lemma rawP12_mul_rawQ12 :
    Matrix.of rawP12 * Matrix.of rawQ12 = (18 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  have h : ∀ i j : Fin 12, fastMul12 rawP12 rawQ12 i j = if i = j then 18 else 0 := by decide
  rw [mul_of_eq_fastMul12]
  ext i j; rw [Matrix.of_apply, h i j]; by_cases hij : i = j <;> simp [hij]

private lemma rawQ12_mul_rawP12 :
    Matrix.of rawQ12 * Matrix.of rawP12 = (18 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  have h : ∀ i j : Fin 12, fastMul12 rawQ12 rawP12 i j = if i = j then 18 else 0 := by decide
  rw [mul_of_eq_fastMul12]
  ext i j; rw [Matrix.of_apply, h i j]; by_cases hij : i = j <;> simp [hij]

private lemma rawM12_mul_rawP12 :
    Matrix.of rawM12 * Matrix.of rawP12 = Matrix.of rawP12 * Matrix.of rawD12 := by
  have h : ∀ i j : Fin 12, fastMul12 rawM12 rawP12 i j = fastMul12 rawP12 rawD12 i j := by decide
  rw [mul_of_eq_fastMul12, mul_of_eq_fastMul12]
  ext i j; exact h i j

private def blockSizes : Fin 6 → ℕ := ![1, 1, 2, 2, 3, 3]

private def diagBlocks : ∀ b : Fin 6, Matrix (Fin (blockSizes b)) (Fin (blockSizes b)) ℤ
  | 0 => Matrix.of ![![1]]
  | 1 => Matrix.of ![![1]]
  | 2 => Matrix.of ![![0, 1], ![1, 1]]
  | 3 => Matrix.of ![![0, -1], ![1, -1]]
  | 4 => Matrix.of ![![0, 0, -1], ![1, 0, 0], ![0, 1, -1]]
  | 5 => Matrix.of ![![0, 0, -1], ![1, 0, 0], ![0, 1, -1]]

private def sigmaBlockEquiv : (Σ b : Fin 6, Fin (blockSizes b)) ≃ Fin 12 where
  toFun x := match x.1.val, x.2.val with
    | 0, 0 => 0 | 1, 0 => 1 | 2, 0 => 2 | 2, 1 => 3 | 3, 0 => 4 | 3, 1 => 5
    | 4, 0 => 6 | 4, 1 => 7 | 4, 2 => 8 | 5, 0 => 9 | 5, 1 => 10 | 5, 2 => 11
    | _, _ => 0
  invFun m := match m.val with
    | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨1, ⟨0, by decide⟩⟩
    | 2 => ⟨2, ⟨0, by decide⟩⟩ | 3 => ⟨2, ⟨1, by decide⟩⟩
    | 4 => ⟨3, ⟨0, by decide⟩⟩ | 5 => ⟨3, ⟨1, by decide⟩⟩
    | 6 => ⟨4, ⟨0, by decide⟩⟩ | 7 => ⟨4, ⟨1, by decide⟩⟩ | 8 => ⟨4, ⟨2, by decide⟩⟩
    | 9 => ⟨5, ⟨0, by decide⟩⟩ | 10 => ⟨5, ⟨1, by decide⟩⟩ | 11 => ⟨5, ⟨2, by decide⟩⟩
    | _ => ⟨0, ⟨0, by decide⟩⟩
  left_inv := fun ⟨b, j⟩ ↦ by fin_cases b <;> fin_cases j <;> rfl
  right_inv m := by fin_cases m <;> rfl

private lemma rawD12_eq_reindex_blockDiagonal :
    Matrix.of rawD12 =
      Matrix.reindex sigmaBlockEquiv sigmaBlockEquiv (Matrix.blockDiagonal' diagBlocks) := by
  have h : ∀ i j : Fin 12, rawD12 i j =
      if h : (sigmaBlockEquiv.symm i).1 = (sigmaBlockEquiv.symm j).1 then
        diagBlocks (sigmaBlockEquiv.symm i).1 (sigmaBlockEquiv.symm i).2
          (cast (congrArg (fun b ↦ Fin (blockSizes b)) h.symm) (sigmaBlockEquiv.symm j).2)
      else 0 := by decide
  ext i j
  rw [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  exact h i j

private lemma charpoly_rawM12_eq_rawD12 :
    (Matrix.of rawM12).charpoly = (Matrix.of rawD12).charpoly := by
  let f := Int.castRingHom ℚ
  let P := (Matrix.of rawP12).map f
  let Q := (1 / 18 : ℚ) • (Matrix.of rawQ12).map f
  let M := (Matrix.of rawM12).map f
  let D := (Matrix.of rawD12).map f
  have h18_one : (((18 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)).map f) =
      (18 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [f]
  have hPQ : P * Q = 1 := by
    change (Matrix.of rawP12).map f * ((1 / 18 : ℚ) • (Matrix.of rawQ12).map f) = 1
    rw [Matrix.mul_smul, ← Matrix.map_mul, rawP12_mul_rawQ12, h18_one, smul_smul]; norm_num
  have hQP : Q * P = 1 := by
    change ((1 / 18 : ℚ) • (Matrix.of rawQ12).map f) * (Matrix.of rawP12).map f = 1
    rw [Matrix.smul_mul, ← Matrix.map_mul, rawQ12_mul_rawP12, h18_one, smul_smul]; norm_num
  have hMP : M * P = P * D := by
    simpa only [M, P, D, ← Matrix.map_mul] using congrArg (Matrix.map · f) rawM12_mul_rawP12
  have hsim : M.charpoly = D.charpoly := by
    calc M.charpoly = (P * (Q * M)).charpoly := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      _ = ((Q * M) * P).charpoly := Matrix.charpoly_mul_comm P (Q * M)
      _ = D.charpoly := by rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at hsim
  exact Polynomial.map_injective f Int.cast_injective hsim

/-- Exact characteristic polynomial factorization of `singleWindowMatrix 3 3` over `ℤ`:
`(X - 1) ^ 2 * (X ^ 2 - X - 1) * (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1) ^ 2`. -/
theorem charpoly_singleWindowMatrix_three_three :
    (singleWindowMatrix 3 3).charpoly =
      (X - 1) ^ 2 * (X ^ 2 - X - 1) * (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1) ^ 2 := by
  have hb1 : (Matrix.of ![![(1 : ℤ)]] : Matrix (Fin 1) (Fin 1) ℤ).charpoly = X - 1 := by
    simp [Matrix.charpoly, Matrix.charmatrix]
  have hb2 : (Matrix.of ![![(0 : ℤ), 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℤ).charpoly =
      X ^ 2 - X - 1 := by simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]; ring
  have hb3 : (Matrix.of ![![(0 : ℤ), -1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ).charpoly =
      X ^ 2 + X + 1 := by simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]; ring
  have hb4 : (Matrix.of ![![(0 : ℤ), 0, -1], ![1, 0, 0], ![0, 1, -1]] :
      Matrix (Fin 3) (Fin 3) ℤ).charpoly = X ^ 3 + X ^ 2 + 1 := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]; ring
  rw [← Matrix.charpoly_reindex fin12EquivLegalWindow.symm, reindex_singleWindowMatrix_eq_rawM12,
    charpoly_rawM12_eq_rawD12, rawD12_eq_reindex_blockDiagonal, Matrix.charpoly_reindex,
    Matrix.charpoly_blockDiagonal', Fin.prod_univ_six]
  change (Matrix.of ![![(1 : ℤ)]]).charpoly * (Matrix.of ![![(1 : ℤ)]]).charpoly *
    (Matrix.of ![![(0 : ℤ), 1], ![1, 1]]).charpoly *
    (Matrix.of ![![(0 : ℤ), -1], ![1, -1]]).charpoly *
    (Matrix.of ![![(0 : ℤ), 0, -1], ![1, 0, 0], ![0, 1, -1]]).charpoly *
    (Matrix.of ![![(0 : ℤ), 0, -1], ![1, 0, 0], ![0, 1, -1]]).charpoly = _
  rw [hb1, hb2, hb3, hb4]; ring

/-- Binet power-sum identity for the companion Lucas sequence:
`Nat.lucas n = Real.goldenRatio ^ n + Real.goldenConj ^ n`. -/
theorem lucas_eq_goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp [Real.goldenRatio_add_goldenConj]
  | more k ih0 ih1 =>
    calc (Nat.lucas (k + 2) : ℝ)
        = (Nat.lucas k : ℝ) + (Nat.lucas (k + 1) : ℝ) := by rw [Nat.lucas_add_two, Nat.cast_add]
      _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) +
            Real.goldenConj ^ k * (Real.goldenConj + 1) := by rw [ih0, ih1]; ring
      _ = Real.goldenRatio ^ (k + 2) + Real.goldenConj ^ (k + 2) := by
            rw [← Real.goldenRatio_sq, ← Real.goldenConj_sq]; ring

private noncomputable def primCubeRoot : ℂ :=
  Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

private lemma primCubeRoot_cubed : primCubeRoot ^ 3 = 1 := by
  rw [primCubeRoot, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma primCubeRoot_sq_add_self_add_one : primCubeRoot ^ 2 + primCubeRoot + 1 = 0 := by
  have hne : primCubeRoot ≠ 1 := by
    rw [primCubeRoot, Ne, Complex.exp_eq_one_iff]
    rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hk_eq : (1 : ℝ) = 3 * (k : ℝ) := by
      have : (2 * Real.pi) / 3 = (k : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using him
      field_simp [hpi] at this; linarith
    have hk_int : (1 : ℤ) = 3 * k := by exact_mod_cast hk_eq
    omega
  have hfac : (primCubeRoot - 1) * (primCubeRoot ^ 2 + primCubeRoot + 1) = 0 := by
    linear_combination primCubeRoot_cubed
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

private lemma primCubeRoot_pow_add_sq_pow_eq_two_cos (n : ℕ) :
    primCubeRoot ^ n + (primCubeRoot ^ 2) ^ n =
      ((2 * Real.cos (2 * Real.pi * (n : ℝ) / 3) : ℝ) : ℂ) := by
  have hinv : primCubeRoot ^ 2 = Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
    have hmul : primCubeRoot * Complex.exp (-(((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [primCubeRoot, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcube : primCubeRoot * primCubeRoot ^ 2 = 1 := by
      simpa [pow_succ'] using primCubeRoot_cubed
    exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul)
      (hcube.trans hmul.symm)
  set θ : ℝ := 2 * Real.pi * (n : ℝ) / 3
  have h1 : primCubeRoot ^ n = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [primCubeRoot, ← Complex.exp_nat_mul]; congr 1; simp [θ]; ring
  have h2 : (primCubeRoot ^ 2) ^ n = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [hinv, ← Complex.exp_nat_mul]; congr 1; simp [θ]; ring
  rw [h1, h2, show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

private lemma two_cos_two_pi_mul_div_three (n : ℕ) :
    2 * Real.cos (2 * Real.pi * (n : ℝ) / 3) = ((if 3 ∣ n then (2 : ℤ) else -1) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← primCubeRoot_pow_add_sq_pow_eq_two_cos]
  have hpow1 : primCubeRoot ^ n = primCubeRoot ^ (n % 3) := by
    nth_rw 1 [(Nat.div_add_mod n 3).symm]
    rw [pow_add, pow_mul, primCubeRoot_cubed, one_pow, one_mul]
  have hpow2 : (primCubeRoot ^ 2) ^ n = (primCubeRoot ^ (n % 3)) ^ 2 := by
    rw [← pow_mul, mul_comm 2 n, pow_mul, hpow1]
  rw [hpow1, hpow2]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hr | hr | hr
  · simp [hr, Nat.dvd_of_mod_eq_zero hr]; norm_num
  · have hndvd : ¬ 3 ∣ n := fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega
    simp only [hr, hndvd, ↓reduceIte, pow_one]; push_cast
    linear_combination primCubeRoot_sq_add_self_add_one
  · have hndvd : ¬ 3 ∣ n := fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega
    simp only [hr, hndvd, ↓reduceIte]; push_cast
    linear_combination primCubeRoot * primCubeRoot_cubed + primCubeRoot_sq_add_self_add_one

/-- Exact real-valued power-trace formula for `singleWindowMatrix 3 3`:
`((singleWindowMatrix 3 3) ^ n).trace = L_n + 2 cos(2πn/3) + 2 s_n + 2` for every `n : ℕ`. -/
theorem trace_singleWindowMatrix_three_three_pow_real (n : ℕ) :
    (((singleWindowMatrix 3 3) ^ n).trace : ℝ) =
      (Nat.lucas n : ℝ) + 2 * Real.cos (2 * Real.pi * (n : ℝ) / 3) +
        2 * (cubicSeq n : ℝ) + 2 := by
  apply Complex.ofReal_injective
  let A_C : Matrix (LegalWindow 3 3) (LegalWindow 3 3) ℂ :=
    (singleWindowMatrix 3 3).map (Int.castRingHom ℂ)
  have htr_cast : ((((singleWindowMatrix 3 3) ^ n).trace : ℝ) : ℂ) =
      (aeval A_C (X ^ n : ℂ[X])).trace := by
    rw [map_pow, aeval_X, ← Matrix.map_pow]; simp [Matrix.trace, Matrix.diag]
  have hgold : (X ^ 2 - X - 1 : ℂ[X]) =
      (X - C (Real.goldenRatio : ℂ)) * (X - C (Real.goldenConj : ℂ)) := by
    have hs : C ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) = 1 := by
      rw [show (Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ) = 1 by
        exact_mod_cast Real.goldenRatio_add_goldenConj, map_one]
    have hp : C ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) = -1 := by
      rw [show (Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ) = -1 by
        exact_mod_cast Real.goldenRatio_mul_goldenConj, map_neg, map_one]
    calc (X ^ 2 - X - 1 : ℂ[X])
        = X ^ 2 - C ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) * X +
            C ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) := by rw [hs, hp]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  have hcyc : (X ^ 2 + X + 1 : ℂ[X]) = (X - C primCubeRoot) * (X - C (primCubeRoot ^ 2)) := by
    have hs : C (primCubeRoot + primCubeRoot ^ 2) = -1 := by
      rw [show primCubeRoot + primCubeRoot ^ 2 = -1 by
        linear_combination primCubeRoot_sq_add_self_add_one, map_neg, map_one]
    have hp : C (primCubeRoot * primCubeRoot ^ 2) = 1 := by
      rw [show primCubeRoot * primCubeRoot ^ 2 = primCubeRoot ^ 3 by ring,
        primCubeRoot_cubed, map_one]
    calc (X ^ 2 + X + 1 : ℂ[X])
        = X ^ 2 - C (primCubeRoot + primCubeRoot ^ 2) * X +
            C (primCubeRoot * primCubeRoot ^ 2) := by rw [hs, hp]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  let eigMultiset : Multiset ℂ :=
    {1, 1, (Real.goldenRatio : ℂ), (Real.goldenConj : ℂ), primCubeRoot, primCubeRoot ^ 2,
      (cubicRealRoot : ℂ), cubicComplexRoot, starRingEnd ℂ cubicComplexRoot,
      (cubicRealRoot : ℂ), cubicComplexRoot, starRingEnd ℂ cubicComplexRoot}
  have hchar : A_C.charpoly = (eigMultiset.map fun μ ↦ X - C μ).prod := by
    rw [Matrix.charpoly_map, charpoly_singleWindowMatrix_three_three]
    have hcub : ((X ^ 3 + X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
        (X - C (cubicRealRoot : ℂ)) * (X - C cubicComplexRoot) *
          (X - C (starRingEnd ℂ cubicComplexRoot)) := by
      simpa [cubicPoly_def] using cubicPoly_map_complex_eq_mul_linear
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, hcub, hgold, hcyc, eigMultiset, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
      map_one]
    ring
  have hsplits : A_C.charpoly.Splits := by
    simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) A_C.charpoly
  have hroots : A_C.charpoly.roots = eigMultiset := by
    rw [hchar, Polynomial.roots_multiset_prod_X_sub_C]
  rw [htr_cast, Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplits (X ^ n), hroots]
  simp only [eigMultiset, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, eval_pow, eval_X]
  have hluc : (Real.goldenRatio : ℂ) ^ n + (Real.goldenConj : ℂ) ^ n = (Nat.lucas n : ℂ) := by
    exact_mod_cast (lucas_eq_goldenRatio_pow_add_goldenConj_pow n).symm
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, show ((2 * (cubicSeq n : ℝ) : ℝ) : ℂ) = 2 * (cubicSeq n : ℂ) by simp]
  linear_combination hluc + primCubeRoot_pow_add_sq_pow_eq_two_cos n +
    2 * (cubicSeq_eq_root_pow_sum n).symm

/-- Exact integer power-trace formula for `singleWindowMatrix 3 3`:
`((singleWindowMatrix 3 3) ^ n).trace = L_n + (if 3 ∣ n then 2 else -1) + 2 * cubicSeq n + 2`. -/
theorem trace_singleWindowMatrix_three_three_pow (n : ℕ) :
    ((singleWindowMatrix 3 3) ^ n).trace =
      (Nat.lucas n : ℤ) + (if 3 ∣ n then 2 else -1) + 2 * cubicSeq n + 2 := by
  have h := trace_singleWindowMatrix_three_three_pow_real n
  rw [two_cos_two_pi_mul_div_three] at h
  exact_mod_cast h

end SingleWindowSpectrum

/-! ### Golden-Ratio Asymptotics and Logarithmic Slope -/

section GoldenAsymptotics

/-- The supergolden ratio is strictly smaller than the golden ratio (`ρ < 3 / 2 < φ`). -/
theorem supergoldenRatio_lt_goldenRatio : Real.supergoldenRatio < Real.goldenRatio := by
  have h5 : (2 : ℝ) < √5 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact Real.supergoldenRatio_lt_three_halves.trans (by rw [Real.goldenRatio]; linarith)

/-- The closed-form integer sequence
`L_n + (if 3 ∣ n then 2 else -1) + 2 * cubicSeq n + 2` evaluating the single-window trace at
`k = 3, q = 3`. -/
def closedFormSeq (n : ℕ) : ℤ :=
  (Nat.lucas n : ℤ) + (if 3 ∣ n then 2 else -1) + 2 * cubicSeq n + 2

/-- Unfolding lemma for `closedFormSeq`. -/
theorem closedFormSeq_def (n : ℕ) :
    closedFormSeq n =
      (Nat.lucas n : ℤ) + (if 3 ∣ n then 2 else -1) + 2 * cubicSeq n + 2 := by rfl

/-- `((singleWindowMatrix 3 3) ^ n).trace` equals `closedFormSeq n` for every `n : ℕ`. -/
theorem trace_singleWindowMatrix_three_three_pow_eq_closedFormSeq (n : ℕ) :
    ((singleWindowMatrix 3 3) ^ n).trace = closedFormSeq n :=
  trace_singleWindowMatrix_three_three_pow n

/-- Quantitative Binet remainder bound:
`|closedFormSeq n - Real.goldenRatio ^ n| ≤ 11 * Real.supergoldenRatio ^ n` for all `n : ℕ`. -/
theorem abs_closedFormSeq_sub_goldenRatio_pow_le (n : ℕ) :
    |(closedFormSeq n : ℝ) - Real.goldenRatio ^ n| ≤ 11 * Real.supergoldenRatio ^ n := by
  have hdiff : (closedFormSeq n : ℝ) - Real.goldenRatio ^ n =
      Real.goldenConj ^ n + ((if 3 ∣ n then (2 : ℤ) else -1) : ℝ) +
        2 * (cubicSeq n : ℝ) + 2 := by
    rw [closedFormSeq_def]; push_cast; linarith [lucas_eq_goldenRatio_pow_add_goldenConj_pow n]
  have hψ_pow : |Real.goldenConj ^ n| ≤ 1 := by
    rw [abs_pow]; refine pow_le_one₀ (abs_nonneg _) ?_
    rw [abs_of_neg Real.goldenConj_neg]; linarith [Real.neg_one_lt_goldenConj]
  have hite : |((if 3 ∣ n then (2 : ℤ) else -1) : ℝ)| ≤ 2 := by split_ifs <;> norm_num
  have hcub := abs_cubicSeq_le n
  have h1 : (1 : ℝ) ≤ Real.supergoldenRatio ^ n := one_le_pow₀ Real.one_lt_supergoldenRatio.le
  rw [hdiff]
  have htri : |Real.goldenConj ^ n + ((if 3 ∣ n then (2 : ℤ) else -1) : ℝ) +
      2 * (cubicSeq n : ℝ) + 2| ≤
      |Real.goldenConj ^ n| + |((if 3 ∣ n then (2 : ℤ) else -1) : ℝ)| +
        2 * |(cubicSeq n : ℝ)| + 2 := by
    calc |Real.goldenConj ^ n + ((if 3 ∣ n then (2 : ℤ) else -1) : ℝ) +
            2 * (cubicSeq n : ℝ) + 2|
        ≤ |Real.goldenConj ^ n + ((if 3 ∣ n then (2 : ℤ) else -1) : ℝ) +
            2 * (cubicSeq n : ℝ)| + |(2 : ℝ)| := abs_add_le _ _
      _ ≤ |Real.goldenConj ^ n + ((if 3 ∣ n then (2 : ℤ) else -1) : ℝ)| +
            |2 * (cubicSeq n : ℝ)| + 2 := by
          rw [show |(2 : ℝ)| = 2 by norm_num]; gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; gcongr; exact abs_add_le _ _
  linarith

private lemma lucas_small :
    Nat.lucas 9 = 76 ∧ Nat.lucas 10 = 123 ∧ Nat.lucas 11 = 199 ∧
      Nat.lucas 12 = 322 ∧ Nat.lucas 13 = 521 := by
  simp [Nat.lucas_add_two]

/-- Explicit evaluation `closedFormSeq 9 = 18` at the threshold `n = 9`. -/
@[simp] theorem closedFormSeq_nine : closedFormSeq 9 = 18 := by
  rw [closedFormSeq_def, lucas_small.1]; decide

/-- Explicit evaluation `closedFormSeq 10 = 216` at `n = 10`. -/
@[simp] theorem closedFormSeq_ten : closedFormSeq 10 = 216 := by
  rw [closedFormSeq_def, lucas_small.2.1]; decide

private lemma closedFormSeq_lower_bound_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    (1 / 12 : ℝ) * Real.goldenRatio ^ n ≤ (closedFormSeq n : ℝ) := by
  by_cases hn14 : n < 14
  · have hlt : Real.goldenRatio < 13 / 8 := by
      have h : √5 < (9 : ℝ) / 4 := by
        rw [show (9 : ℝ) / 4 = √((9 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [Real.goldenRatio]; linarith
    have hpow : Real.goldenRatio ^ n ≤ (13 / 8 : ℝ) ^ n :=
      pow_le_pow_left₀ Real.goldenRatio_pos.le hlt.le n
    have hchk : (13 : ℝ) ^ n ≤ 12 * (8 : ℝ) ^ n * (closedFormSeq n : ℝ) := by
      obtain ⟨_, _, l11, l12, l13⟩ := lucas_small
      have hi : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · rw [closedFormSeq_nine]; norm_num
      · rw [closedFormSeq_ten]; norm_num
      · have h : closedFormSeq 11 = 66 := by rw [closedFormSeq_def, l11]; decide
        rw [h]; norm_num
      · have h : closedFormSeq 12 = 522 := by rw [closedFormSeq_def, l12]; decide
        rw [h]; norm_num
      · have h : closedFormSeq 13 = 234 := by rw [closedFormSeq_def, l13]; decide
        rw [h]; norm_num
    have hdiv : (1 / 12 : ℝ) * (13 / 8 : ℝ) ^ n ≤ (closedFormSeq n : ℝ) := by
      rw [div_pow, show (1 / 12 : ℝ) * ((13 : ℝ) ^ n / (8 : ℝ) ^ n) =
        (13 : ℝ) ^ n / (12 * (8 : ℝ) ^ n) by ring]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · push Not at hn14
    have h85 : (8 : ℝ) / 5 < Real.goldenRatio := by
      have h : (11 : ℝ) / 5 < √5 := by
        rw [show (11 : ℝ) / 5 = √((11 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [Real.goldenRatio]; linarith
    have hψ_ge : (-1 : ℝ) ≤ Real.goldenConj ^ n := by
      have h1 : |Real.goldenConj ^ n| ≤ 1 := by
        rw [abs_pow]; refine pow_le_one₀ (abs_nonneg _) ?_
        rw [abs_of_neg Real.goldenConj_neg]; linarith [Real.neg_one_lt_goldenConj]
      exact (abs_le.mp h1).1
    have hite_ge : (-1 : ℝ) ≤ (if 3 ∣ n then (2 : ℝ) else -1) := by split_ifs <;> norm_num
    have hcub_ge : -(Real.supergoldenRatio ^ n + 2) ≤ (cubicSeq n : ℝ) :=
      (abs_le.mp (abs_cubicSeq_le_supergoldenRatio_pow_add_two n)).1
    have hbase : Real.goldenRatio ^ n - 2 * Real.supergoldenRatio ^ n - 4 ≤
        (closedFormSeq n : ℝ) := by
      rw [closedFormSeq_def]; push_cast
      linarith [lucas_eq_goldenRatio_pow_add_goldenConj_pow n]
    have hratio : Real.supergoldenRatio ≤ (15 / 16 : ℝ) * Real.goldenRatio := by
      linarith [Real.supergoldenRatio_lt_three_halves, h85]
    have hpow_le : Real.supergoldenRatio ^ n ≤ (15 / 16 : ℝ) ^ 14 * Real.goldenRatio ^ n := by
      calc Real.supergoldenRatio ^ n
          ≤ ((15 / 16 : ℝ) * Real.goldenRatio) ^ n :=
            pow_le_pow_left₀ Real.supergoldenRatio_pos.le hratio n
        _ = (15 / 16 : ℝ) ^ n * Real.goldenRatio ^ n := mul_pow _ _ _
        _ ≤ (15 / 16 : ℝ) ^ 14 * Real.goldenRatio ^ n :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (a := (15 / 16 : ℝ)) (by norm_num) (by norm_num) hn14)
              (by positivity)
    have hphi14 : (8 / 5 : ℝ) ^ 14 ≤ Real.goldenRatio ^ n := by
      calc (8 / 5 : ℝ) ^ 14 ≤ Real.goldenRatio ^ 14 := pow_le_pow_left₀ (by norm_num) h85.le 14
        _ ≤ Real.goldenRatio ^ n := pow_le_pow_right₀ Real.one_lt_goldenRatio.le hn14
    have hnum1 : (2 : ℝ) * (15 / 16 : ℝ) ^ 14 ≤ 17 / 20 := by norm_num
    have hnum2 : (4 : ℝ) ≤ (1 / 20 : ℝ) * (8 / 5 : ℝ) ^ 14 := by norm_num
    have hphi_nn : (0 : ℝ) ≤ Real.goldenRatio ^ n := by positivity
    nlinarith

private lemma closedFormSeq_upper_bound (n : ℕ) :
    (closedFormSeq n : ℝ) ≤ 12 * Real.goldenRatio ^ n := by
  have hpow : Real.supergoldenRatio ^ n ≤ Real.goldenRatio ^ n :=
    pow_le_pow_left₀ Real.supergoldenRatio_pos.le supergoldenRatio_lt_goldenRatio.le n
  linarith [(abs_le.mp (abs_closedFormSeq_sub_goldenRatio_pow_le n)).2]

/-- For every `n ≥ 9`, `closedFormSeq n` is strictly positive. -/
theorem closedFormSeq_pos_of_nine_le {n : ℕ} (hn : 9 ≤ n) : 0 < closedFormSeq n := by
  have hpos : (0 : ℝ) < (closedFormSeq n : ℝ) := by
    have hphi : (0 : ℝ) < (1 / 12 : ℝ) * Real.goldenRatio ^ n := by
      have := Real.goldenRatio_pos; positivity
    exact hphi.trans_le (closedFormSeq_lower_bound_of_nine_le hn)
  exact_mod_cast hpos

/-- Explicit logarithmic slope bound `|log (closedFormSeq n) - n * log φ| ≤ log 12` for all
`n ≥ 9`. -/
theorem abs_log_closedFormSeq_sub_le {n : ℕ} (hn : 9 ≤ n) :
    |Real.log (closedFormSeq n : ℝ) - (n : ℝ) * Real.log Real.goldenRatio| ≤ Real.log 12 := by
  have hphi_pos : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos n
  have hcf_pos : (0 : ℝ) < (closedFormSeq n : ℝ) := by
    exact_mod_cast closedFormSeq_pos_of_nine_le hn
  have hlow := Real.log_le_log (mul_pos (by norm_num) hphi_pos)
    (closedFormSeq_lower_bound_of_nine_le hn)
  have hhigh := Real.log_le_log hcf_pos (closedFormSeq_upper_bound n)
  rw [Real.log_mul (by norm_num) hphi_pos.ne', Real.log_pow, one_div, Real.log_inv] at hlow
  rw [Real.log_mul (by norm_num) hphi_pos.ne', Real.log_pow] at hhigh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `O(1)` logarithmic deviation of `closedFormSeq n` from the theoretical golden-ratio
slope `n * Real.log Real.goldenRatio` for `n ≥ 9`. -/
theorem exists_abs_log_closedFormSeq_sub_le :
    ∃ C > 0, ∀ n ≥ 9,
      |Real.log (closedFormSeq n : ℝ) - (n : ℝ) * Real.log Real.goldenRatio| ≤ C :=
  ⟨Real.log 12, Real.log_pos (by norm_num), fun _ hn ↦ abs_log_closedFormSeq_sub_le hn⟩

end GoldenAsymptotics

/-! ### Inclusion–Exclusion Verification at `n = 10` -/

section TenInclusionExclusion

/-- Computable decidable equality on proper `Fin q`-colorings of `localCircularChordGraph n k`. -/
instance instDecidableEqLocalCircularChordColoring (n k q : ℕ) [NeZero n] :
    DecidableEq ((localCircularChordGraph n k).Coloring (Fin q)) :=
  fun c₁ c₂ ↦ decidable_of_iff ((c₁ : ZMod n → Fin q) = c₂)
    ⟨fun h ↦ RelHom.ext (congrFun h), fun h ↦ congrArg DFunLike.coe h⟩

/-- Finite enumeration instance on proper `Fin q`-colorings of `localCircularChordGraph n k`. -/
instance instFintypeLocalCircularChordColoring (n k q : ℕ) [NeZero n] :
    Fintype ((localCircularChordGraph n k).Coloring (Fin q)) :=
  Fintype.ofEquiv
    {f : ZMod n → Fin q // ∀ u v : ZMod n, (localCircularChordGraph n k).Adj u v → f u ≠ f v}
    { toFun := fun f ↦ Coloring.mk f.1 (fun {u v} hadj ↦ f.2 u v hadj)
      invFun := fun c ↦ ⟨c, fun _ _ hadj ↦ c.valid hadj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ RelHom.ext fun _ ↦ rfl }

/-- The event `A_j` (`j : Fin 5`) of proper local `3`-colorings of `localCircularChordGraph 10 3`
that assign the same color to opposite vertices `j` and `j + 5`. -/
def oppositeTieSet (j : Fin 5) : Finset ((localCircularChordGraph 10 3).Coloring (Fin 3)) :=
  Finset.univ.filter fun c ↦ c (j.val : ZMod 10) = c ((j.val + 5 : ℕ) : ZMod 10)

/-- Unfolding lemma for `oppositeTieSet`. -/
theorem oppositeTieSet_def (j : Fin 5) :
    oppositeTieSet j =
      Finset.univ.filter fun c ↦ c (j.val : ZMod 10) = c ((j.val + 5 : ℕ) : ZMod 10) := by rfl

@[simp]
theorem mem_oppositeTieSet (j : Fin 5)
    (c : (localCircularChordGraph 10 3).Coloring (Fin 3)) :
    c ∈ oppositeTieSet j ↔ c (j.val : ZMod 10) = c ((j.val + 5 : ℕ) : ZMod 10) := by
  simp [oppositeTieSet_def]

private def thirdColor (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

private lemma thirdColor_spec :
    ∀ x y : Fin 3, x ≠ y →
      thirdColor x y ≠ x ∧ thirdColor x y ≠ y ∧
        ∀ w : Fin 3, w ≠ x → w ≠ y → w = thirdColor x y := by decide

private def tiedPattern (x y : Fin 3) : ZMod 10 → Fin 3 :=
  let z := thirdColor x y
  fun v ↦ match v.val with
    | 0 => x | 1 => y | 2 => z | 3 => y | 4 => z
    | 5 => x | 6 => z | 7 => y | 8 => z | 9 => y
    | _ => x

private lemma tiedPattern_step_chord :
    ∀ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, ∀ u : ZMod 10,
      tiedPattern p.1.1 p.1.2 u ≠ tiedPattern p.1.1 p.1.2 (u + 1) ∧
        tiedPattern p.1.1 p.1.2 u ≠ tiedPattern p.1.1 p.1.2 (u + 3) := by decide

private lemma tiedPattern_valid (p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) (u v : ZMod 10)
    (hadj : (localCircularChordGraph 10 3).Adj u v) :
    tiedPattern p.1.1 p.1.2 u ≠ tiedPattern p.1.1 p.1.2 v := by
  rcases (localCircularChordGraph_adj 10 3 u v).mp hadj with ⟨_, rfl | rfl | rfl | rfl⟩
  · exact (tiedPattern_step_chord p u).1
  · exact (tiedPattern_step_chord p v).1.symm
  · exact (tiedPattern_step_chord p u).2
  · exact (tiedPattern_step_chord p v).2.symm

private lemma localAdj_ten_step (u : ZMod 10) : (localCircularChordGraph 10 3).Adj u (u + 1) :=
  (localCircularChordGraph_adj 10 3 u (u + 1)).mpr
    ⟨fun h ↦ by have : (1 : ZMod 10) = 0 := add_left_cancel (a := u) (by simpa using h.symm)
                revert this; decide, Or.inl rfl⟩

private lemma localAdj_ten_chord (u : ZMod 10) : (localCircularChordGraph 10 3).Adj u (u + 3) :=
  (localCircularChordGraph_adj 10 3 u (u + 3)).mpr
    ⟨fun h ↦ by have : (3 : ZMod 10) = 0 := add_left_cancel (a := u) (by simpa using h.symm)
                revert this; decide, Or.inr (Or.inr (Or.inl rfl))⟩

private lemma eq_tiedPattern_of_shifted_tie
    (c : (localCircularChordGraph 10 3).Coloring (Fin 3)) (s : ZMod 10)
    (htie : c s = c (s + 5)) :
    ∀ k : ZMod 10, c (s + k) = tiedPattern (c s) (c (s + 1)) k := by
  let g : ZMod 10 → Fin 3 := fun k ↦ c (s + k)
  have hg_step : ∀ k : ZMod 10, g k ≠ g (k + 1) := fun k ↦ by
    dsimp [g]; rw [← add_assoc]; exact c.valid (localAdj_ten_step (s + k))
  have hg_chord : ∀ k : ZMod 10, g k ≠ g (k + 3) := fun k ↦ by
    dsimp [g]; rw [← add_assoc]; exact c.valid (localAdj_ten_chord (s + k))
  have hg0_eq : g 0 = c s := by dsimp [g]; rw [add_zero]
  have hg5 : g 5 = g 0 := hg0_eq.symm ▸ htie.symm
  obtain ⟨_, _, hz_uniq⟩ := thirdColor_spec (g 0) (g 1) (hg_step 0)
  set z := thirdColor (g 0) (g 1)
  have hy_only : ∀ w : Fin 3, w ≠ g 0 → w ≠ z → w = g 1 := fun w hwx hwz ↦ by
    by_contra hwy; exact hwz (hz_uniq w hwx hwy)
  have hg2 : g 2 = z := hz_uniq (g 2) (hg5 ▸ hg_chord 2) (hg_step 1).symm
  have hg3 : g 3 = g 1 := hy_only (g 3) (hg_chord 0).symm (hg2 ▸ (hg_step 2).symm)
  have hg4 : g 4 = z := hz_uniq (g 4) (hg5 ▸ hg_step 4) (hg3 ▸ (hg_step 3).symm)
  have hg6 : g 6 = z := hz_uniq (g 6) (hg5 ▸ (hg_step 5).symm) (hg3 ▸ (hg_chord 3).symm)
  have hg7 : g 7 = g 1 := hy_only (g 7) (hg_chord 7) (hg6 ▸ (hg_step 6).symm)
  have hg8 : g 8 = z := hz_uniq (g 8) (hg5 ▸ (hg_chord 5).symm) (hg7 ▸ (hg_step 7).symm)
  have hg9 : g 9 = g 1 := hy_only (g 9) (hg_step 9) (hg8 ▸ (hg_step 8).symm)
  intro k; rw [← hg0_eq]; change g k = tiedPattern (g 0) (g 1) k
  fin_cases k
  · rfl
  · rfl
  · exact hg2
  · exact hg3
  · exact hg4
  · exact hg5
  · exact hg6
  · exact hg7
  · exact hg8
  · exact hg9

/-- Each opposite-tie event `oppositeTieSet j` (`j : Fin 5`) contains exactly `6` local
`3`-colorings. -/
theorem card_oppositeTieSet (j : Fin 5) : (oppositeTieSet j).card = 6 := by
  set s : ZMod 10 := (j.val : ZMod 10)
  have hs5 : ((j.val + 5 : ℕ) : ZMod 10) = s + 5 := by simp [s, Nat.cast_add]
  let mkCol (p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) :
      (localCircularChordGraph 10 3).Coloring (Fin 3) :=
    Coloring.mk (fun v ↦ tiedPattern p.1.1 p.1.2 (v - s)) (fun {u v} hadj ↦ by
      refine tiedPattern_valid p (u - s) (v - s) ?_
      rw [localCircularChordGraph_adj] at hadj ⊢
      refine ⟨fun h ↦ hadj.1 (sub_left_inj.mp h), ?_⟩
      rcases hadj.2 with h | h | h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination h))))
  have hmem : ∀ p, mkCol p ∈ oppositeTieSet j := fun p ↦ by
    rw [mem_oppositeTieSet, hs5]
    change tiedPattern p.1.1 p.1.2 (s - s) = tiedPattern p.1.1 p.1.2 (s + 5 - s)
    rw [sub_self, add_sub_cancel_left]; rfl
  let e : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} ≃ oppositeTieSet j :=
    { toFun := fun p ↦ ⟨mkCol p, hmem p⟩
      invFun := fun ⟨c, _⟩ ↦ ⟨(c s, c (s + 1)), c.valid (localAdj_ten_step s)⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext
        (by change tiedPattern p.1.1 p.1.2 (s - s) = p.1.1; rw [sub_self]; rfl)
        (by change tiedPattern p.1.1 p.1.2 (s + 1 - s) = p.1.2; rw [add_sub_cancel_left]; rfl)
      right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| RelHom.ext fun v ↦ by
        have htie : c s = c (s + 5) := by rw [← hs5]; exact (mem_oppositeTieSet j c).mp hc
        change tiedPattern (c s) (c (s + 1)) (v - s) = c v
        simpa [add_sub_cancel] using (eq_tiedPattern_of_shifted_tie c s htie (v - s)).symm }
  have hcard_pairs : Fintype.card {p : Fin 3 × Fin 3 // p.1 ≠ p.2} = 6 := by decide
  rw [← Fintype.card_coe, ← Fintype.card_congr e, hcard_pairs]

/-- Distinct opposite-tie events `oppositeTieSet i` and `oppositeTieSet j` (`i ≠ j`) are
disjoint. -/
theorem disjoint_oppositeTieSet {i j : Fin 5} (hij : i ≠ j) :
    Disjoint (oppositeTieSet i) (oppositeTieSet j) := by
  have hne_pat : ∀ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, ∀ k : ZMod 10, k ≠ 0 → k ≠ 5 →
      tiedPattern p.1.1 p.1.2 k ≠ tiedPattern p.1.1 p.1.2 (k + 5) := by decide
  rw [Finset.disjoint_left]
  intro c hci hcj
  set s : ZMod 10 := (i.val : ZMod 10)
  have htie_i : c s = c (s + 5) := by simpa [s, Nat.cast_add] using (mem_oppositeTieSet i c).mp hci
  have htie_j : c (j.val : ZMod 10) = c ((j.val : ZMod 10) + 5) := by
    simpa [Nat.cast_add] using (mem_oppositeTieSet j c).mp hcj
  set d : ZMod 10 := (j.val : ZMod 10) - s
  have hd0 : d ≠ 0 := fun h0 ↦ hij <| Fin.ext <| by
    have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show j.val < 10 by omega),
      Nat.mod_eq_of_lt (show i.val < 10 by omega)] at hval
    exact hval.symm
  have hd5 : d ≠ 5 := fun h5 ↦ by
    have heq : (j.val : ZMod 10) = ((i.val + 5 : ℕ) : ZMod 10) := by
      rw [Nat.cast_add, Nat.cast_ofNat]; linear_combination h5
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show j.val < 10 by omega),
      Nat.mod_eq_of_lt (show i.val + 5 < 10 by omega)] at hval
    omega
  have h1 := eq_tiedPattern_of_shifted_tie c s htie_i d
  have h2 := eq_tiedPattern_of_shifted_tie c s htie_i (d + 5)
  rw [add_sub_cancel] at h1; rw [show s + (d + 5) = (j.val : ZMod 10) + 5 by ring] at h2
  exact hne_pat ⟨(c s, c (s + 1)), c.valid (localAdj_ten_step s)⟩ d hd0 hd5
    (by rw [← h1, ← h2, htie_j])

/-- Inclusion–exclusion identity at `n = 10`:
`threeColorCount 10 = localChromaticCount 10 3 3 - 5 * 6`. -/
theorem threeColorCount_ten_eq_local_sub :
    threeColorCount 10 = localChromaticCount 10 3 3 - 5 * 6 := by
  let bad : Finset ((localCircularChordGraph 10 3).Coloring (Fin 3)) :=
    Finset.univ.biUnion oppositeTieSet
  have hbad_card : bad.card = 5 * 6 := by
    rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ disjoint_oppositeTieSet hij)]
    simp [card_oppositeTieSet]
  let good : Finset ((localCircularChordGraph 10 3).Coloring (Fin 3)) := Finset.univ \ bad
  have hle : 5 * 6 ≤ Fintype.card ((localCircularChordGraph 10 3).Coloring (Fin 3)) := by
    rw [← hbad_card, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ bad)
  let equivGood : (circularChordGraph 10 3).Coloring (Fin 3) ≃ good :=
    { toFun := fun c ↦
        ⟨c.comp (Hom.ofLE (localCircularChordGraph_le_circularChordGraph 10 3)), by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmem
          have hj' : c (j.val : ZMod 10) = c ((j.val + 5 : ℕ) : ZMod 10) :=
            (mem_oppositeTieSet j _).mp hj
          have hadj : (circularChordGraph 10 3).Adj
              (j.val : ZMod 10) ((j.val + 5 : ℕ) : ZMod 10) := by
            rw [circularChordGraph_adj]
            refine ⟨fun hEq ↦ ?_,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨5, rfl⟩, Or.inl (by push_cast; rfl)⟩)))⟩
            have hval := congrArg ZMod.val hEq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show j.val < 10 by omega),
              Nat.mod_eq_of_lt (show j.val + 5 < 10 by omega)] at hval; omega
          exact c.valid hadj hj'⟩
      invFun := fun ⟨c, hc⟩ ↦
        Coloring.mk c (fun {u v} hadj ↦ by
          rcases (circularChordGraph_adj 10 3 u v).mp hadj with ⟨hne, h | h | h | h | ⟨_, h⟩⟩
          · exact c.valid ((localCircularChordGraph_adj 10 3 u v).mpr ⟨hne, Or.inl h⟩)
          · exact c.valid ((localCircularChordGraph_adj 10 3 u v).mpr ⟨hne, Or.inr (Or.inl h)⟩)
          · exact c.valid ((localCircularChordGraph_adj 10 3 u v).mpr
              ⟨hne, Or.inr (Or.inr (Or.inl h))⟩)
          · exact c.valid ((localCircularChordGraph_adj 10 3 u v).mpr
              ⟨hne, Or.inr (Or.inr (Or.inr h))⟩)
          · have hv : v = u + 5 := by
              rcases h with h | h
              · simpa using h
              · calc v = (v + 5) + 5 := by
                      rw [add_assoc, show (5 : ZMod 10) + 5 = 0 by decide, add_zero]
                  _ = u + 5 := by simpa using congrArg (· + (5 : ZMod 10)) h.symm
            rw [hv]; intro hEq; apply (Finset.mem_sdiff.mp hc).2; rw [Finset.mem_biUnion]
            by_cases hu5 : u.val < 5
            · exact ⟨⟨u.val, hu5⟩, Finset.mem_univ _,
                (mem_oppositeTieSet _ _).mpr
                  (by simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hEq)⟩
            · have hu_lt : u.val < 10 := ZMod.val_lt u
              refine ⟨⟨u.val - 5, by omega⟩, Finset.mem_univ _, (mem_oppositeTieSet _ _).mpr ?_⟩
              have h1 : ((u.val - 5 + 5 : ℕ) : ZMod 10) = u := by
                rw [show u.val - 5 + 5 = u.val by omega, ZMod.natCast_zmod_val]
              have hstep : ((u.val - 5 : ℕ) : ZMod 10) + 5 = u := by
                rw [← Nat.cast_ofNat (R := ZMod 10), ← Nat.cast_add, h1]
              have h2 : ((u.val - 5 : ℕ) : ZMod 10) = u + 5 := by
                calc ((u.val - 5 : ℕ) : ZMod 10)
                    = (((u.val - 5 : ℕ) : ZMod 10) + 5) + 5 := by
                      rw [add_assoc, show (5 : ZMod 10) + 5 = 0 by decide, add_zero]
                  _ = u + 5 := by rw [hstep]
              rw [h2, h1]; exact hEq.symm)
      left_inv := fun _ ↦ RelHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (RelHom.ext fun _ ↦ rfl) }
  rw [threeColorCount_eq_chromaticCount, chromaticCount_eq_natCard, localChromaticCount_eq_natCard,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr equivGood,
    Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ,
    hbad_card, Nat.cast_sub hle]
  push_cast; rfl

private abbrev WalkFromTo (m : ℕ) (w w' : LegalWindow 3 3) : Type :=
  {f : Fin (m + 1) → LegalWindow 3 3 //
    f 0 = w ∧ f (Fin.last m) = w' ∧ ∀ i : Fin m, singleWindowStep (f i.castSucc) (f i.succ)}

private lemma sigma_walk_eq {m : ℕ} {w w' u₁ u₂ : LegalWindow 3 3}
    {x₁ : WalkFromTo m w u₁ × PLift (singleWindowStep u₁ w')}
    {x₂ : WalkFromTo m w u₂ × PLift (singleWindowStep u₂ w')}
    (hu : u₁ = u₂) (hg : x₁.1.1 = x₂.1.1) :
    (⟨u₁, x₁⟩ : Σ u, WalkFromTo m w u × PLift (singleWindowStep u w')) = ⟨u₂, x₂⟩ := by
  subst hu; congr 1; exact Prod.ext (Subtype.ext hg) (Subsingleton.elim _ _)

private lemma card_walkFromTo : ∀ (m : ℕ) (w w' : LegalWindow 3 3),
    (Fintype.card (WalkFromTo m w w') : ℤ) = ((singleWindowMatrix 3 3) ^ m) w w'
  | 0, w, w' => by
    rw [pow_zero, Matrix.one_apply]
    by_cases h : w = w'
    · subst h
      have hcard : Fintype.card (WalkFromTo 0 w w) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ w, rfl, rfl, fun i ↦ Fin.elim0 i⟩,
          fun ⟨f, hf0, _, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
            dsimp only; rw [Fin.eq_zero i, hf0]⟩
      rw [hcard, ite_eq_left rfl]; rfl
    · have : IsEmpty (WalkFromTo 0 w w') :=
        ⟨fun ⟨f, hf0, hfl, _⟩ ↦ h (hf0.symm.trans hfl)⟩
      rw [Fintype.card_eq_zero, ite_eq_right h]; rfl
  | m + 1, w, w' => by
    let splitEquiv : WalkFromTo (m + 1) w w' ≃
        Σ u : LegalWindow 3 3, WalkFromTo m w u × PLift (singleWindowStep u w') :=
      { toFun := fun ⟨f, hf0, hfl, hstep⟩ ↦
          ⟨f (Fin.castSucc (Fin.last m)),
            ⟨fun i ↦ f i.castSucc, hf0, rfl, fun i ↦ by
              dsimp only
              have heq : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
              have h := hstep i.castSucc; rwa [heq] at h⟩,
            ⟨by
              have heq : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
              have h := hstep (Fin.last m); rwa [heq, hfl] at h⟩⟩
        invFun := fun ⟨u, ⟨g, hg0, hgl, hgstep⟩, ⟨hstep_last⟩⟩ ↦
          ⟨Fin.lastCases w' g,
            by dsimp only
               rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from Fin.ext rfl,
                 Fin.lastCases_castSucc, hg0],
            by dsimp only; exact Fin.lastCases_last,
            fun i ↦ by
              dsimp only
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · rw [Fin.lastCases_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from
                  Fin.ext rfl, Fin.lastCases_last, hgl]
                exact hstep_last
              · rw [Fin.lastCases_castSucc,
                  show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, Fin.lastCases_castSucc]
                exact hgstep j⟩
        left_inv := fun ⟨f, _, hfl, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          dsimp only; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hfl]
        right_inv := fun ⟨u, ⟨g, _, hgl, _⟩, _⟩ ↦
          sigma_walk_eq (by dsimp only; rw [Fin.lastCases_castSucc, hgl])
            (funext fun i ↦ by dsimp only; exact Fin.lastCases_castSucc i) }
    have hplift : ∀ u : LegalWindow 3 3,
        (Fintype.card (PLift (singleWindowStep u w')) : ℤ) = singleWindowMatrix 3 3 u w' := by
      intro u; rw [singleWindowMatrix_apply]
      by_cases hs : singleWindowStep u w'
      · have hcard : Fintype.card (PLift (singleWindowStep u w')) = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨hs⟩, fun _ ↦ Subsingleton.elim _ _⟩
        rw [hcard, ite_eq_left hs]; rfl
      · have : IsEmpty (PLift (singleWindowStep u w')) := ⟨fun x ↦ hs x.1⟩
        rw [Fintype.card_eq_zero, ite_eq_right hs]; rfl
    rw [Fintype.card_congr splitEquiv, Fintype.card_sigma, Nat.cast_sum, pow_succ,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.card_prod, Nat.cast_mul, card_walkFromTo m w u, hplift u]

private abbrev PeriodicWin10 : Type :=
  {g : ZMod 10 → LegalWindow 3 3 // ∀ v : ZMod 10, singleWindowStep (g v) (g (v + 1))}

private def coloringTenEquivPeriodicWin10 :
    (localCircularChordGraph 10 3).Coloring (Fin 3) ≃ PeriodicWin10 where
  toFun c :=
    ⟨fun v ↦ ⟨fun j ↦ c (v + (j.val : ZMod 10)), fun i hi ↦ by
      have heq : v + ((i.val + 1 : ℕ) : ZMod 10) = (v + (i.val : ZMod 10)) + 1 := by
        push_cast; ring
      change c (v + ((i.val + 1 : ℕ) : ZMod 10)) ≠ c (v + (i.val : ZMod 10))
      rw [heq]; exact (c.valid (localAdj_ten_step _)).symm⟩,
     fun v ↦ by
      rw [singleWindowStep_iff (by decide : 2 ≤ 3)]
      refine ⟨fun i ↦ ?_, ?_⟩
      · change c ((v + 1) + (i.val : ZMod 10)) = c (v + ((i.val + 1 : ℕ) : ZMod 10))
        congr 1; push_cast; ring
      · change c ((v + 1) + ((2 : ℕ) : ZMod 10)) ≠ c (v + ((0 : ℕ) : ZMod 10))
        rw [show (v + 1) + ((2 : ℕ) : ZMod 10) = v + 3 by push_cast; ring,
          show v + ((0 : ℕ) : ZMod 10) = v by simp]
        exact (c.valid (localAdj_ten_chord v)).symm⟩
  invFun := fun ⟨g, hg⟩ ↦
    have hg1 : ∀ v : ZMod 10, g v 1 = g (v + 1) 0 := fun v ↦
      (((singleWindowStep_iff (by decide : 2 ≤ 3) (g v) (g (v + 1))).mp (hg v)).1 0).symm
    have hg2 : ∀ v : ZMod 10, g v 2 = g (v + 2) 0 := fun v ↦ by
      have h := (((singleWindowStep_iff (by decide : 2 ≤ 3) (g v) (g (v + 1))).mp (hg v)).1 1).symm
      change g v 2 = g (v + 1) 1 at h
      rw [h, hg1 (v + 1), add_assoc]; norm_num
    have hstep_ne : ∀ v : ZMod 10, g v 0 ≠ g (v + 1) 0 := fun v ↦ by
      rw [← hg1 v]; exact ((g v).adj_ne 0 (by decide)).symm
    have hchord_ne : ∀ v : ZMod 10, g v 0 ≠ g (v + 3) 0 := fun v ↦ by
      have hne := ((singleWindowStep_iff (by decide : 2 ≤ 3) (g v) (g (v + 1))).mp (hg v)).2
      change g (v + 1) 2 ≠ g v 0 at hne
      rw [hg2 (v + 1), show v + 1 + 2 = v + 3 by ring] at hne
      exact hne.symm
    Coloring.mk (fun v ↦ g v 0) (fun {u w} hadj ↦ by
      rcases (localCircularChordGraph_adj 10 3 u w).mp hadj with ⟨_, rfl | rfl | rfl | rfl⟩
      · exact hstep_ne u
      · exact (hstep_ne w).symm
      · exact hchord_ne u
      · exact (hchord_ne w).symm)
  left_inv c := RelHom.ext fun v ↦ by change c (v + ((0 : ℕ) : ZMod 10)) = c v; simp
  right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| funext fun v ↦ LegalWindow.ext <| funext fun j ↦ by
    have hg1 : ∀ x : ZMod 10, g x 1 = g (x + 1) 0 := fun x ↦
      (((singleWindowStep_iff (by decide : 2 ≤ 3) (g x) (g (x + 1))).mp (hg x)).1 0).symm
    have hg2 : ∀ x : ZMod 10, g x 2 = g (x + 2) 0 := fun x ↦ by
      have h := (((singleWindowStep_iff (by decide : 2 ≤ 3) (g x) (g (x + 1))).mp (hg x)).1 1).symm
      change g x 2 = g (x + 1) 1 at h
      rw [h, hg1 (x + 1), add_assoc]; norm_num
    change g (v + (j.val : ZMod 10)) 0 = g v j
    fin_cases j
    · simp
    · simpa using (hg1 v).symm
    · simpa using (hg2 v).symm

private lemma sigma_walk10_eq {w₁ w₂ : LegalWindow 3 3}
    {x₁ : WalkFromTo 10 w₁ w₁} {x₂ : WalkFromTo 10 w₂ w₂}
    (hw : w₁ = w₂) (hf : x₁.1 = x₂.1) :
    (⟨w₁, x₁⟩ : Σ w, WalkFromTo 10 w w) = ⟨w₂, x₂⟩ := by
  subst hw; congr 1; exact Subtype.ext hf

private def periodicWin10EquivClosedWalk :
    PeriodicWin10 ≃ Σ w : LegalWindow 3 3, WalkFromTo 10 w w where
  toFun := fun ⟨g, hg⟩ ↦
    ⟨g 0, ⟨fun i ↦ g (i.val : ZMod 10), by simp, rfl,
      fun i ↦ by simpa [Nat.cast_add] using hg (i.val : ZMod 10)⟩⟩
  invFun := fun ⟨w, ⟨f, hf0, hfl, hstep⟩⟩ ↦
    ⟨fun v ↦ f ⟨v.val, by have := ZMod.val_lt v; omega⟩, fun v ↦ by
      dsimp only
      have hv_lt : v.val < 10 := ZMod.val_lt v
      by_cases hv9 : v.val < 9
      · have hv1 : (v + 1).val = v.val + 1 := by
          calc (v + 1).val = (((v.val + 1 : ℕ) : ZMod 10)).val := by
                rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            _ = v.val + 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hidx : (⟨(v + 1).val, by omega⟩ : Fin 11) = (⟨v.val, hv_lt⟩ : Fin 10).succ :=
          Fin.ext hv1
        rw [hidx]; exact hstep ⟨v.val, hv_lt⟩
      · have hv_eq9 : v.val = 9 := by omega
        have hv1 : (v + 1).val = 0 := by
          have hv9_cast : v = 9 := by
            rw [← ZMod.natCast_zmod_val v, hv_eq9]; rfl
          rw [hv9_cast]; decide
        have h0_eq : (⟨(v + 1).val, by omega⟩ : Fin 11) = 0 := Fin.ext hv1
        have h9_eq : (⟨v.val, by omega⟩ : Fin 11) = (⟨9, by omega⟩ : Fin 10).castSucc :=
          Fin.ext hv_eq9
        rw [h9_eq, h0_eq, hf0, ← hfl]
        exact hstep ⟨9, by omega⟩⟩
  left_inv := fun ⟨g, _⟩ ↦ Subtype.ext <| funext fun v ↦ by
    change g ((v.val : ℕ) : ZMod 10) = g v
    rw [ZMod.natCast_zmod_val]
  right_inv := fun ⟨w, ⟨f, hf0, hfl, _⟩⟩ ↦
    sigma_walk10_eq (by simpa using hf0) <| funext fun i ↦ by
      dsimp only
      by_cases hi10 : i.val < 10
      · congr 1; ext; change ((i.val : ZMod 10)).val = i.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi10]
      · have hi_lt : i.val < 11 := i.isLt
        have hi_eq : i = Fin.last 10 := Fin.ext (by simp; omega)
        rw [hi_eq, show (⟨((Fin.last 10).val : ZMod 10).val,
          by have := ZMod.val_lt ((Fin.last 10).val : ZMod 10); omega⟩ : Fin 11) = 0 from
          Fin.ext rfl, hf0, hfl]

/-- Exact local `3`-coloring count `localChromaticCount 10 3 3 = 216` at `n = 10`. -/
theorem localChromaticCount_ten_three_three : localChromaticCount 10 3 3 = 216 := by
  have htr : (Fintype.card (Σ w : LegalWindow 3 3, WalkFromTo 10 w w) : ℤ) =
      ((singleWindowMatrix 3 3) ^ 10).trace := by
    rw [Fintype.card_sigma, Nat.cast_sum, Matrix.trace]
    exact Finset.sum_congr rfl fun w _ ↦ card_walkFromTo 10 w w
  rw [localChromaticCount_eq_natCard, Nat.card_eq_fintype_card,
    Fintype.card_congr (coloringTenEquivPeriodicWin10.trans periodicWin10EquivClosedWalk), htr,
    trace_singleWindowMatrix_three_three_pow_eq_closedFormSeq, closedFormSeq_ten]

/-- Exact `3`-coloring count `threeColorCount 10 = 186` via inclusion–exclusion. -/
theorem threeColorCount_ten : threeColorCount 10 = 186 := by
  rw [threeColorCount_ten_eq_local_sub, localChromaticCount_ten_three_three]; norm_num

end TenInclusionExclusion

end Papers.arxiv_2509_05845

end
