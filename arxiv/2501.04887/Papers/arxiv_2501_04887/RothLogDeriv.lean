module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.RothJacobian

import Mathlib.Algebra.CharZero.Infinite

/-!
# Characteristic-Zero Logarithmic-Derivative Independence and Step 3 Nonvanishing

This module proves Step 3 of Theorem 4.2 over arbitrary fields `L` of characteristic zero:
when `P, Q, 1` are linearly independent over `ℚ`, the base-changed derivatives `P_L', Q_L'` and
the logarithmic derivative `S_L = R_L' / R_L` of `R_L = P_L' / Q_L'` are `L`-linearly independent
in `RatFunc L`, and both the 2×2 Jacobian minor `-P'(y₀) Q'(y₁) + Q'(y₀) P'(y₁)` and the 3×3
determinant `D(y₀, y₁, y₂)` are nonzero at non-pole tuples in `L`.

## Main declarations

- `linearIndependent_deriv_logDeriv_of_linearIndependent`: `L`-linear independence of
  `P_L', Q_L', R_L' / R_L` over `[Field L] [CharZero L]`.
- `eval_jxClearedPoly_eq_mul_det2`, `eval_jxClearedPoly_eq_zero_iff`,
  `eval_d3ClearedPoly_eq_mul_det3`, `eval_d3ClearedPoly_eq_zero_iff`: correspondence between
  cleared polynomial vanishing and rational determinant vanishing.
- `exists_nonPole_det2_ne_zero`, `exists_nonPole_d3_ne_zero`: Step 3 nonvanishing of the 2×2 and
  3×3 determinants over `[Field L] [CharZero L]`.

## Source correspondence

Corresponds to Step 3 of Theorem 4.2 (`\label{thm: dim}`) in Section 4 of Zi Li Lim
(`arXiv:2501.04887v1`).
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset Matrix
open scoped BigOperators Polynomial

section Step3CharZero

private lemma algebraMap_field_eq_C {L : Type*} [Field L] (c : L) :
    algebraMap L (RatFunc L) c = RatFunc.C c := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L), Polynomial.algebraMap_eq,
    RatFunc.algebraMap_C]

/-- If `P_L, Q_L, 1` are `L`-linearly independent in `RatFunc L`, then `P_L` is non-constant. -/
theorem not_exists_C_of_linearIndependent_field {L : Type*} [Field L] {P_L Q_L : RatFunc L}
    (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) : ¬ ∃ c : L, P_L = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h0 : (![1, 0, -c] : Fin 3 → L) 0 = 0 := by
    refine Fintype.linearIndependent_iff.mp hPQ ![1, 0, -c] ?_ 0
    rw [Fin.sum_univ_three]
    simp [Algebra.smul_def, hc]
  simp at h0

/-- If `P_L, Q_L, 1` are `L`-linearly independent in `RatFunc L`, then `Q_L` is non-constant. -/
theorem not_exists_C_snd_of_linearIndependent_field {L : Type*} [Field L] {P_L Q_L : RatFunc L}
    (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) : ¬ ∃ c : L, Q_L = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : (![0, 1, -c] : Fin 3 → L) 1 = 0 := by
    refine Fintype.linearIndependent_iff.mp hPQ ![0, 1, -c] ?_ 1
    rw [Fin.sum_univ_three]
    simp [Algebra.smul_def, hc]
  simp at h1

/-- Over `[Field L] [CharZero L]`, linear independence of `P_L, Q_L, 1` implies `P_L' ≠ 0`. -/
theorem deriv_ne_zero_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {P_L Q_L : RatFunc L} (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) :
    RatFunc.deriv P_L ≠ 0 := by
  intro h0
  exact not_exists_C_of_linearIndependent_field hPQ (RatFunc.eq_C_of_deriv_eq_zero h0)

/-- Over `[Field L] [CharZero L]`, linear independence of `P_L, Q_L, 1` implies `Q_L' ≠ 0`. -/
theorem deriv_snd_ne_zero_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {P_L Q_L : RatFunc L} (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) :
    RatFunc.deriv Q_L ≠ 0 := by
  intro h0
  exact not_exists_C_snd_of_linearIndependent_field hPQ (RatFunc.eq_C_of_deriv_eq_zero h0)

/-- Over `[Field L] [CharZero L]`, linear independence of `P_L, Q_L, 1` implies
`P_L' / Q_L' ≠ 0`. -/
theorem deriv_div_deriv_ne_zero_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {P_L Q_L : RatFunc L} (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) :
    RatFunc.deriv P_L / RatFunc.deriv Q_L ≠ 0 :=
  div_ne_zero (deriv_ne_zero_of_linearIndependent hPQ)
    (deriv_snd_ne_zero_of_linearIndependent hPQ)

/-- Over `[Field L] [CharZero L]`, linear independence of `P_L, Q_L, 1` implies `P_L' / Q_L'` is
non-constant. -/
theorem not_exists_C_deriv_div_deriv_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {P_L Q_L : RatFunc L} (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) :
    ¬ ∃ c : L, RatFunc.deriv P_L / RatFunc.deriv Q_L = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have hQ' : RatFunc.deriv Q_L ≠ 0 := deriv_snd_ne_zero_of_linearIndependent hPQ
  have hderiv : RatFunc.deriv (P_L - c • Q_L) = 0 := by
    rw [RatFunc.deriv_sub, RatFunc.deriv_smul, sub_eq_zero]
    rw [RatFunc.smul_eq_C_mul, ← hc, div_mul_cancel₀ _ hQ']
  obtain ⟨d, hd⟩ := RatFunc.eq_C_of_deriv_eq_zero hderiv
  have h0 : (![1, -c, -d] : Fin 3 → L) 0 = 0 := by
    refine Fintype.linearIndependent_iff.mp hPQ ![1, -c, -d] ?_ 0
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul]
    have hd1 : -(d • (1 : RatFunc L)) = -RatFunc.C d := by
      rw [Algebra.smul_def, mul_one, algebraMap_field_eq_C]
    rw [hd1, ← hd]
    ring
  simp at h0

/-- Logarithmic-derivative linear independence: over `[Field L] [CharZero L]`, if
`P_L, Q_L, 1` are `L`-linearly independent, then `P_L', Q_L', R_L' / R_L` are `L`-linearly
independent in `RatFunc L`, where `R_L = P_L' / Q_L'`. -/
theorem linearIndependent_deriv_logDeriv_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {P_L Q_L : RatFunc L} (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) :
    let R_L := RatFunc.deriv P_L / RatFunc.deriv Q_L
    LinearIndependent L ![RatFunc.deriv P_L, RatFunc.deriv Q_L, RatFunc.deriv R_L / R_L] := by
  intro R_L
  have hR_ne : R_L ≠ 0 := deriv_div_deriv_ne_zero_of_linearIndependent hPQ
  have hR_notC : ¬ ∃ c : L, R_L = RatFunc.C c :=
    not_exists_C_deriv_div_deriv_of_linearIndependent hPQ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  by_cases hg2 : g 2 = 0
  · rw [hg2, zero_smul, add_zero] at hg
    have hderiv : RatFunc.deriv (g 0 • P_L + g 1 • Q_L) = 0 := by
      rw [RatFunc.deriv_add, RatFunc.deriv_smul, RatFunc.deriv_smul, hg]
    obtain ⟨d, hd⟩ := RatFunc.eq_C_of_deriv_eq_zero hderiv
    have hsum : ∑ i : Fin 3, (![g 0, g 1, -d] : Fin 3 → L) i • ![P_L, Q_L, 1] i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hd, neg_smul, Algebra.smul_def, mul_one, algebraMap_field_eq_C, add_neg_cancel]
    have hg01 := Fintype.linearIndependent_iff.mp hPQ ![g 0, g 1, -d] hsum
    intro i
    fin_cases i
    · exact hg01 0
    · exact hg01 1
    · exact hg2
  · exfalso
    let a : L := -(g 2)⁻¹ * g 0
    let b : L := -(g 2)⁻¹ * g 1
    have hlog : RatFunc.deriv R_L / R_L = RatFunc.deriv (a • P_L + b • Q_L) := by
      rw [RatFunc.deriv_add, RatFunc.deriv_smul, RatFunc.deriv_smul]
      have hsmul := congrArg ((g 2)⁻¹ • ·) hg
      rw [smul_zero, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ hg2, one_smul] at hsmul
      have heq := eq_neg_of_add_eq_zero_right hsmul
      dsimp only [a, b]
      rw [heq, neg_add, neg_mul, neg_mul, neg_smul, neg_smul]
    obtain ⟨d, hd⟩ := RatFunc.exists_C_of_deriv_div_eq_deriv hR_ne hlog
    have hsum : ∑ i : Fin 3, (![a, b, -d] : Fin 3 → L) i • ![P_L, Q_L, 1] i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hd, neg_smul, Algebra.smul_def, mul_one, algebraMap_field_eq_C, add_neg_cancel]
    have hab := Fintype.linearIndependent_iff.mp hPQ ![a, b, -d] hsum
    have ha0 : a = 0 := hab 0
    have hb0 : b = 0 := hab 1
    rw [ha0, hb0, zero_smul, zero_smul, add_zero, RatFunc.deriv_zero] at hlog
    have hRd0 : RatFunc.deriv R_L = 0 := (div_eq_zero_iff.mp hlog).resolve_right hR_ne
    exact hR_notC (RatFunc.eq_C_of_deriv_eq_zero hRd0)

/-- Explicit nonzero-scalar form of linear independence for `P_L', Q_L', R_L'/R_L`. -/
theorem not_exists_nonzero_coeffs_deriv_logDeriv {L : Type*} [Field L] [CharZero L]
    {P_L Q_L : RatFunc L} (hPQ : LinearIndependent L ![P_L, Q_L, (1 : RatFunc L)]) :
    let R_L := RatFunc.deriv P_L / RatFunc.deriv Q_L
    ¬ ∃ c₁ c₂ c₃ : L, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
      c₁ • RatFunc.deriv P_L + c₂ • RatFunc.deriv Q_L + c₃ • (RatFunc.deriv R_L / R_L) = 0 := by
  intro R_L
  rintro ⟨c₁, c₂, c₃, hcne, hlin⟩
  have h := Fintype.linearIndependent_iff.mp
    (linearIndependent_deriv_logDeriv_of_linearIndependent hPQ) ![c₁, c₂, c₃] (by
      rw [Fin.sum_univ_three]
      simpa [R_L] using hlin)
  rcases hcne with h1 | h2 | h3
  · exact h1 (h 0)
  · exact h2 (h 1)
  · exact h3 (h 2)

/-- Nonvanishing of `(ratDerivNum P).map (Int.castRingHom L)` in `L[X]`. -/
theorem ratDerivNum_map_ne_zero_of_charZero {L : Type*} [Field L] [CharZero L]
    {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    (ratDerivNum P).map (Int.castRingHom L) ≠ 0 := by
  intro h0
  apply deriv_ne_zero_of_linearIndependent
    (P_L := ratFuncBaseChange L P) (Q_L := ratFuncBaseChange L Q)
    (ratFuncBaseChange_linearIndependent hPQ)
  rw [deriv_ratFuncBaseChange, h0, map_zero, zero_div]

/-- Nonvanishing of `(ratDerivNum Q).map (Int.castRingHom L)` in `L[X]`. -/
theorem ratDerivNum_snd_map_ne_zero_of_charZero {L : Type*} [Field L] [CharZero L]
    {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    (ratDerivNum Q).map (Int.castRingHom L) ≠ 0 := by
  intro h0
  apply deriv_snd_ne_zero_of_linearIndependent
    (P_L := ratFuncBaseChange L P) (Q_L := ratFuncBaseChange L Q)
    (ratFuncBaseChange_linearIndependent hPQ)
  rw [deriv_ratFuncBaseChange, h0, map_zero, zero_div]

/-- Nonvanishing of `(rNum P Q).map (Int.castRingHom L)` in `L[X]`. -/
theorem rNum_map_ne_zero_of_charZero {L : Type*} [Field L] [CharZero L]
    {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    (rNum P Q).map (Int.castRingHom L) ≠ 0 := by
  rw [rNum_def, Polynomial.map_mul, ratDerivDen_def, Polynomial.map_pow]
  exact mul_ne_zero (ratDerivNum_map_ne_zero_of_charZero hPQ)
    (pow_ne_zero 2 (ratDen_map_ne_zero L Q))

/-- Nonvanishing of `(rDen P Q).map (Int.castRingHom L)` in `L[X]`. -/
theorem rDen_map_ne_zero_of_charZero {L : Type*} [Field L] [CharZero L]
    {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    (rDen P Q).map (Int.castRingHom L) ≠ 0 := by
  rw [rDen_def, Polynomial.map_mul, ratDerivDen_def, Polynomial.map_pow]
  exact mul_ne_zero (pow_ne_zero 2 (ratDen_map_ne_zero L P))
    (ratDerivNum_snd_map_ne_zero_of_charZero hPQ)

/-- Nonvanishing of `(sDen P Q).map (Int.castRingHom L)` in `L[X]`. -/
theorem sDen_map_ne_zero_of_charZero {L : Type*} [Field L] [CharZero L]
    {P Q : RatFunc ℚ} (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    (sDen P Q).map (Int.castRingHom L) ≠ 0 := by
  rw [sDen_def, Polynomial.map_mul]
  exact mul_ne_zero (rNum_map_ne_zero_of_charZero hPQ) (rDen_map_ne_zero_of_charZero hPQ)

/-- Formula for `P_L' / Q_L'` in terms of `rNum P Q` and `rDen P Q` over `[Field L]`. -/
theorem deriv_ratFuncBaseChange_div (L : Type*) [Field L] (P Q : RatFunc ℚ) :
    RatFunc.deriv (ratFuncBaseChange L P) / RatFunc.deriv (ratFuncBaseChange L Q) =
      algebraMap L[X] (RatFunc L) ((rNum P Q).map (Int.castRingHom L)) /
        algebraMap L[X] (RatFunc L) ((rDen P Q).map (Int.castRingHom L)) := by
  rw [deriv_ratFuncBaseChange, deriv_ratFuncBaseChange, div_div_div_eq,
    ← map_mul, ← map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul, rNum_def, rDen_def]

/-- Formula for the logarithmic derivative `R_L' / R_L` in terms of `sNum P Q` and `sDen P Q`
over `[Field L] [CharZero L]`. -/
theorem logDeriv_R_ratFuncBaseChange {L : Type*} [Field L] [CharZero L] {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    let R_L := RatFunc.deriv (ratFuncBaseChange L P) / RatFunc.deriv (ratFuncBaseChange L Q)
    RatFunc.deriv R_L / R_L =
      algebraMap L[X] (RatFunc L) ((sNum P Q).map (Int.castRingHom L)) /
        algebraMap L[X] (RatFunc L) ((sDen P Q).map (Int.castRingHom L)) := by
  intro R_L
  have hR_eq : R_L =
      algebraMap L[X] (RatFunc L) ((rNum P Q).map (Int.castRingHom L)) /
        algebraMap L[X] (RatFunc L) ((rDen P Q).map (Int.castRingHom L)) :=
    deriv_ratFuncBaseChange_div L P Q
  have hrN : algebraMap L[X] (RatFunc L) ((rNum P Q).map (Int.castRingHom L)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (rNum_map_ne_zero_of_charZero hPQ)
  have hrD : algebraMap L[X] (RatFunc L) ((rDen P Q).map (Int.castRingHom L)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (rDen_map_ne_zero_of_charZero hPQ)
  rw [hR_eq, RatFunc.deriv_div, div_div_div_eq, sNum_def, sDen_def]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map, map_pow, map_mul]
  field_simp [hrN, hrD]

/-- Over `[Field L] [CharZero L]`, the three cleared column polynomials in `d3ClearedMatrix` are
`L`-linearly independent in `L[X]`. -/
theorem linearIndependent_d3Cols_charZero {L : Type*} [Field L] [CharZero L] {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    let φ := Int.castRingHom L
    LinearIndependent L
      ![(ratDerivNum P * ratDerivDen Q * sDen P Q).map φ,
        (ratDerivNum Q * ratDerivDen P * sDen P Q).map φ,
        (sNum P Q * ratDerivDen P * ratDerivDen Q).map φ] := by
  intro φ
  have hlin_rf := linearIndependent_deriv_logDeriv_of_linearIndependent
    (ratFuncBaseChange_linearIndependent (L := L) hPQ)
  have hdPD : algebraMap L[X] (RatFunc L) ((ratDerivDen P).map φ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      (by rw [ratDerivDen_def, Polynomial.map_pow]; exact pow_ne_zero 2 (ratDen_map_ne_zero L P))
  have hdQD : algebraMap L[X] (RatFunc L) ((ratDerivDen Q).map φ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      (by rw [ratDerivDen_def, Polynomial.map_pow]; exact pow_ne_zero 2 (ratDen_map_ne_zero L Q))
  have hsD : algebraMap L[X] (RatFunc L) ((sDen P Q).map φ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (sDen_map_ne_zero_of_charZero hPQ)
  have hlogR :
      RatFunc.deriv (RatFunc.deriv (ratFuncBaseChange L P) /
          RatFunc.deriv (ratFuncBaseChange L Q)) /
        (RatFunc.deriv (ratFuncBaseChange L P) / RatFunc.deriv (ratFuncBaseChange L Q)) =
      algebraMap L[X] (RatFunc L) ((sNum P Q).map φ) /
        algebraMap L[X] (RatFunc L) ((sDen P Q).map φ) :=
    logDeriv_R_ratFuncBaseChange hPQ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.mp hlin_rf g ?_
  rw [Fin.sum_univ_three] at hg ⊢
  have hmap := congrArg (algebraMap L[X] (RatFunc L)) hg
  rw [map_zero] at hmap
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.smul_eq_C_mul, Polynomial.map_mul, map_add, map_mul, RatFunc.algebraMap_C] at hmap
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def,
    algebraMap_field_eq_C]
  rw [hlogR, deriv_ratFuncBaseChange, deriv_ratFuncBaseChange]
  have hdiv :
      (RatFunc.C (g 0) *
          (algebraMap L[X] (RatFunc L) ((ratDerivNum P).map φ) *
            algebraMap L[X] (RatFunc L) ((ratDerivDen Q).map φ) *
            algebraMap L[X] (RatFunc L) ((sDen P Q).map φ)) +
        RatFunc.C (g 1) *
          (algebraMap L[X] (RatFunc L) ((ratDerivNum Q).map φ) *
            algebraMap L[X] (RatFunc L) ((ratDerivDen P).map φ) *
            algebraMap L[X] (RatFunc L) ((sDen P Q).map φ)) +
        RatFunc.C (g 2) *
          (algebraMap L[X] (RatFunc L) ((sNum P Q).map φ) *
            algebraMap L[X] (RatFunc L) ((ratDerivDen P).map φ) *
            algebraMap L[X] (RatFunc L) ((ratDerivDen Q).map φ))) /
        (algebraMap L[X] (RatFunc L) ((ratDerivDen P).map φ) *
          algebraMap L[X] (RatFunc L) ((ratDerivDen Q).map φ) *
          algebraMap L[X] (RatFunc L) ((sDen P Q).map φ)) = 0 := by
    rw [hmap, zero_div]
  change _ = 0
  rw [← hdiv]
  dsimp only [φ] at hdPD hdQD hsD ⊢
  field_simp [hdPD, hdQD, hsD]

/-- Over `[Field L] [CharZero L]`, `(rNum P Q).map φ` and `(rDen P Q).map φ` are `L`-linearly
independent in `L[X]`. -/
theorem linearIndependent_rNum_rDen_charZero {L : Type*} [Field L] [CharZero L] {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    let φ := Int.castRingHom L
    LinearIndependent L ![(rNum P Q).map φ, (rDen P Q).map φ] := by
  intro φ
  have hlin3 := linearIndependent_d3Cols_charZero (L := L) hPQ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.smul_eq_C_mul] at hg
  have hmul : g 0 • (ratDerivNum P * ratDerivDen Q * sDen P Q).map φ +
      g 1 • (ratDerivNum Q * ratDerivDen P * sDen P Q).map φ +
      (0 : L) • (sNum P Q * ratDerivDen P * ratDerivDen Q).map φ = 0 := by
    rw [zero_smul, add_zero]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.map_mul]
    have hfac :
        Polynomial.C (g 0) * ((ratDerivNum P).map φ * (ratDerivDen Q).map φ *
            (sDen P Q).map φ) +
          Polynomial.C (g 1) * ((ratDerivNum Q).map φ * (ratDerivDen P).map φ *
            (sDen P Q).map φ) =
          (Polynomial.C (g 0) * (rNum P Q).map φ + Polynomial.C (g 1) * (rDen P Q).map φ) *
            (sDen P Q).map φ := by
      rw [rNum_def, rDen_def]
      simp only [Polynomial.map_mul]
      ring
    rw [hfac, hg, zero_mul]
  have h01 := Fintype.linearIndependent_iff.mp hlin3 ![g 0, g 1, 0] (by
    rw [Fin.sum_univ_three]
    simpa using hmul)
  intro i
  fin_cases i
  · exact h01 0
  · exact h01 1

/-- Every nonzero polynomial over a field `L` of characteristic zero has a non-root in `L`. -/
theorem exists_eval_ne_zero_of_charZero {L : Type*} [Field L] [CharZero L] {f : L[X]}
    (hf : f ≠ 0) : ∃ y : L, f.eval y ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset f.roots.toFinset
  refine ⟨y, fun h0 ↦ hy ?_⟩
  rwa [Multiset.mem_toFinset, Polynomial.mem_roots hf]

private lemma exists_eval_det2_ne_zero_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {v₀ v₁ bad : L[X]} (hlin : LinearIndependent L ![v₀, v₁]) (hbad : bad ≠ 0) :
    ∃ y₀ y₁ : L, bad.eval y₀ ≠ 0 ∧ bad.eval y₁ ≠ 0 ∧
      -v₀.eval y₀ * v₁.eval y₁ + v₁.eval y₀ * v₀.eval y₁ ≠ 0 := by
  have hv₁ : v₁ ≠ 0 := hlin.ne_zero 1
  obtain ⟨y₀, hy₀⟩ := exists_eval_ne_zero_of_charZero (mul_ne_zero hv₁ hbad)
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hy₀
  let f : L[X] := Polynomial.C (v₁.eval y₀) * v₀ - Polynomial.C (v₀.eval y₀) * v₁
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hsum : ∑ i : Fin 2, (![v₁.eval y₀, -v₀.eval y₀] : Fin 2 → L) i • ![v₀, v₁] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.smul_eq_C_mul, Polynomial.C_neg, neg_mul]
      dsimp only [f] at hf0
      rw [← sub_eq_add_neg]
      exact hf0
    have h0 := Fintype.linearIndependent_iff.mp hlin ![v₁.eval y₀, -v₀.eval y₀] hsum 0
    exact hy₀.1 h0
  obtain ⟨y₁, hy₁⟩ := exists_eval_ne_zero_of_charZero (mul_ne_zero hf_ne hbad)
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hy₁
  refine ⟨y₀, y₁, hy₀.2, hy₁.2, ?_⟩
  have hfev : f.eval y₁ = -v₀.eval y₀ * v₁.eval y₁ + v₁.eval y₀ * v₀.eval y₁ := by
    simp only [f, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [← hfev]
  exact hy₁.1

private lemma exists_eval_det3_ne_zero_of_linearIndependent {L : Type*} [Field L] [CharZero L]
    {u₀ u₁ u₂ bad : L[X]} (hlin : LinearIndependent L ![u₀, u₁, u₂]) (hbad : bad ≠ 0)
    {y₀ y₁ : L} (hminor : u₀.eval y₀ * u₁.eval y₁ - u₁.eval y₀ * u₀.eval y₁ ≠ 0) :
    ∃ y₂ : L, bad.eval y₂ ≠ 0 ∧
      (rothD3Matrix (fun t ↦ u₀.eval t) (fun t ↦ u₁.eval t) (fun t ↦ u₂.eval t)
        ![y₀, y₁, y₂]).det ≠ 0 := by
  let c₀ : L := u₁.eval y₀ * u₂.eval y₁ - u₂.eval y₀ * u₁.eval y₁
  let c₁ : L := -(u₀.eval y₀ * u₂.eval y₁ - u₂.eval y₀ * u₀.eval y₁)
  let c₂ : L := u₀.eval y₀ * u₁.eval y₁ - u₁.eval y₀ * u₀.eval y₁
  let g : L[X] := Polynomial.C c₀ * u₀ + Polynomial.C c₁ * u₁ + Polynomial.C c₂ * u₂
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hsum : ∑ i : Fin 3, (![c₀, c₁, c₂] : Fin 3 → L) i • ![u₀, u₁, u₂] i = 0 := by
      rw [Fin.sum_univ_three]
      simpa [Polynomial.smul_eq_C_mul] using hg0
    have h2 := Fintype.linearIndependent_iff.mp hlin ![c₀, c₁, c₂] hsum 2
    exact hminor h2
  obtain ⟨y₂, hy₂⟩ := exists_eval_ne_zero_of_charZero (mul_ne_zero hg_ne hbad)
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hy₂
  refine ⟨y₂, hy₂.2, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) L :=
    rothD3Matrix (fun t ↦ u₀.eval t) (fun t ↦ u₁.eval t) (fun t ↦ u₂.eval t) ![y₀, y₁, y₂]
  change M.det ≠ 0
  rw [Matrix.det_fin_three]
  have hdet :
      M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 = g.eval y₂ := by
    simp only [M, rothD3Matrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, g, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, c₀, c₁, c₂]
    ring
  rw [hdet]
  exact hy₂.1

/-- Evaluation of `jxClearedPoly P Q` over any field `K` (along `φ : ℤ →+* K`) relates to the
2×2 derivative determinant `-dP(y₀) dQ(y₁) + dQ(y₀) dP(y₁)` at non-poles. -/
theorem eval_jxClearedPoly_eq_mul_det2 {K : Type*} [Field K] (φ : ℤ →+* K) (P Q : RatFunc ℚ)
    (y : Fin 2 → K)
    (hP0 : ((ratDen P).map φ).eval (y 0) ≠ 0) (hQ0 : ((ratDen Q).map φ).eval (y 0) ≠ 0)
    (hP1 : ((ratDen P).map φ).eval (y 1) ≠ 0) (hQ1 : ((ratDen Q).map φ).eval (y 1) ≠ 0) :
    MvPolynomial.eval y ((jxClearedPoly P Q).map φ) =
      (((ratDerivDen P).map φ).eval (y 0) * ((ratDerivDen Q).map φ).eval (y 0) *
        ((ratDerivDen P).map φ).eval (y 1) * ((ratDerivDen Q).map φ).eval (y 1)) *
        (-ratDerivEvalIn φ P (y 0) * ratDerivEvalIn φ Q (y 1) +
          ratDerivEvalIn φ Q (y 0) * ratDerivEvalIn φ P (y 1)) := by
  have hdP0 : ((ratDerivDen P).map φ).eval (y 0) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 hP0
  have hdQ0 : ((ratDerivDen Q).map φ).eval (y 0) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 hQ0
  have hdP1 : ((ratDerivDen P).map φ).eval (y 1) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 hP1
  have hdQ1 : ((ratDerivDen Q).map φ).eval (y 1) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 hQ1
  rw [eval_jxClearedPoly, rNum_def, rDen_def]
  simp only [Polynomial.map_mul, Polynomial.eval_mul, ratDerivEvalIn_def]
  field_simp [hdP0, hdQ0, hdP1, hdQ1]

/-- Vanishing equivalence between `-dP(y₀) dQ(y₁) + dQ(y₀) dP(y₁) = 0` and
`MvPolynomial.eval y ((jxClearedPoly P Q).map φ) = 0` at non-poles. -/
theorem eval_jxClearedPoly_eq_zero_iff {K : Type*} [Field K] (φ : ℤ →+* K) (P Q : RatFunc ℚ)
    (y : Fin 2 → K)
    (hP0 : ((ratDen P).map φ).eval (y 0) ≠ 0) (hQ0 : ((ratDen Q).map φ).eval (y 0) ≠ 0)
    (hP1 : ((ratDen P).map φ).eval (y 1) ≠ 0) (hQ1 : ((ratDen Q).map φ).eval (y 1) ≠ 0) :
    -ratDerivEvalIn φ P (y 0) * ratDerivEvalIn φ Q (y 1) +
        ratDerivEvalIn φ Q (y 0) * ratDerivEvalIn φ P (y 1) = 0 ↔
      MvPolynomial.eval y ((jxClearedPoly P Q).map φ) = 0 := by
  rw [eval_jxClearedPoly_eq_mul_det2 φ P Q y hP0 hQ0 hP1 hQ1, mul_eq_zero]
  have hden :
      ((ratDerivDen P).map φ).eval (y 0) * ((ratDerivDen Q).map φ).eval (y 0) *
        ((ratDerivDen P).map φ).eval (y 1) * ((ratDerivDen Q).map φ).eval (y 1) ≠ 0 := by
    simp only [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hP0) (pow_ne_zero 2 hQ0))
      (pow_ne_zero 2 hP1)) (pow_ne_zero 2 hQ1)
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hden⟩

/-- Evaluation of `d3ClearedPoly P Q` over any field `K` (along `φ : ℤ →+* K`) relates to
`(rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q) (ratLogDerivREvalIn φ P Q) y).det`
at non-poles. -/
theorem eval_d3ClearedPoly_eq_mul_det3 {K : Type*} [Field K] (φ : ℤ →+* K) (P Q : RatFunc ℚ)
    (y : Fin 3 → K)
    (hP : ∀ k : Fin 3, ((ratDen P).map φ).eval (y k) ≠ 0)
    (hQ : ∀ k : Fin 3, ((ratDen Q).map φ).eval (y k) ≠ 0)
    (hS : ∀ k : Fin 3, ((sDen P Q).map φ).eval (y k) ≠ 0) :
    MvPolynomial.eval y ((d3ClearedPoly P Q).map φ) =
      (∏ k : Fin 3, ((ratDerivDen P).map φ).eval (y k) *
        ((ratDerivDen Q).map φ).eval (y k) * ((sDen P Q).map φ).eval (y k)) *
        (rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q)
          (ratLogDerivREvalIn φ P Q) y).det := by
  rw [eval_d3ClearedPoly, ← Matrix.det_mul_row
    (fun k ↦ ((ratDerivDen P).map φ).eval (y k) *
      ((ratDerivDen Q).map φ).eval (y k) * ((sDen P Q).map φ).eval (y k))
    (rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q) (ratLogDerivREvalIn φ P Q) y)]
  congr 1
  ext row col
  have hdP : ((ratDerivDen P).map φ).eval (y col) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 (hP col)
  have hdQ : ((ratDerivDen Q).map φ).eval (y col) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 (hQ col)
  have hs : ((sDen P Q).map φ).eval (y col) ≠ 0 := hS col
  fin_cases row <;>
    simp only [Matrix.of_apply, rothD3Matrix_apply, Polynomial.map_mul, Polynomial.eval_mul,
      ratDerivEvalIn_def, ratLogDerivREvalIn_def]
  · field_simp [hdP, hdQ, hs]
  · field_simp [hdP, hdQ, hs]
  · field_simp [hdP, hdQ, hs]

/-- Vanishing equivalence between `(rothD3Matrix ... y).det = 0` and
`MvPolynomial.eval y ((d3ClearedPoly P Q).map φ) = 0` at non-poles. -/
theorem eval_d3ClearedPoly_eq_zero_iff {K : Type*} [Field K] (φ : ℤ →+* K) (P Q : RatFunc ℚ)
    (y : Fin 3 → K)
    (hP : ∀ k : Fin 3, ((ratDen P).map φ).eval (y k) ≠ 0)
    (hQ : ∀ k : Fin 3, ((ratDen Q).map φ).eval (y k) ≠ 0)
    (hS : ∀ k : Fin 3, ((sDen P Q).map φ).eval (y k) ≠ 0) :
    (rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q)
        (ratLogDerivREvalIn φ P Q) y).det = 0 ↔
      MvPolynomial.eval y ((d3ClearedPoly P Q).map φ) = 0 := by
  rw [eval_d3ClearedPoly_eq_mul_det3 φ P Q y hP hQ hS, mul_eq_zero]
  have hprod :
      ∏ k : Fin 3, ((ratDerivDen P).map φ).eval (y k) *
        ((ratDerivDen Q).map φ).eval (y k) * ((sDen P Q).map φ).eval (y k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    have hdP : ((ratDerivDen P).map φ).eval (y k) ≠ 0 := by
      rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 (hP k)
    have hdQ : ((ratDerivDen Q).map φ).eval (y k) ≠ 0 := by
      rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 (hQ k)
    exact mul_ne_zero (mul_ne_zero hdP hdQ) (hS k)
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hprod⟩

/-- Compatibility between evaluation of reduced numerator/denominator of a rational function and an
unreduced polynomial fraction `n / d` at any non-root of `d`. -/
theorem eval_num_div_denom_eq_of_eq_div {K : Type*} [Field K] {f : RatFunc K} {n d : K[X]}
    (hd : d ≠ 0) (heq : f = algebraMap K[X] (RatFunc K) n / algebraMap K[X] (RatFunc K) d)
    {y : K} (hy : d.eval y ≠ 0) :
    f.denom.eval y ≠ 0 ∧ f.num.eval y / f.denom.eval y = n.eval y / d.eval y := by
  have hdvd : f.denom ∣ d := (RatFunc.denom_dvd hd).2 ⟨n, heq⟩
  have hfden : f.denom.eval y ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := hdvd
    apply hy
    rw [hq, Polynomial.eval_mul, h0, zero_mul]
  refine ⟨hfden, ?_⟩
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hd).2 heq
  have hev := congrArg (Polynomial.eval y) hcross
  simp only [Polynomial.eval_mul] at hev
  rw [div_eq_div_iff hfden hy]
  exact hev

/-- At any non-pole of `P` in `L`, evaluating the reduced fraction of
`RatFunc.deriv (ratFuncBaseChange L P)` agrees with `ratDerivEvalIn (Int.castRingHom L) P y`. -/
theorem eval_deriv_ratFuncBaseChange_eq {L : Type*} [Field L] [CharZero L] (P : RatFunc ℚ)
    {y : L} (hy : ((ratDen P).map (Int.castRingHom L)).eval y ≠ 0) :
    (RatFunc.deriv (ratFuncBaseChange L P)).denom.eval y ≠ 0 ∧
      (RatFunc.deriv (ratFuncBaseChange L P)).num.eval y /
          (RatFunc.deriv (ratFuncBaseChange L P)).denom.eval y =
        ratDerivEvalIn (Int.castRingHom L) P y := by
  have hd_ne : (ratDerivDen P).map (Int.castRingHom L) ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow]
    exact pow_ne_zero 2 (ratDen_map_ne_zero L P)
  have hdy : ((ratDerivDen P).map (Int.castRingHom L)).eval y ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
    exact pow_ne_zero 2 hy
  exact eval_num_div_denom_eq_of_eq_div hd_ne (deriv_ratFuncBaseChange L P) hdy

/-- At any non-pole of `sDen P Q` in `L`, evaluating the reduced fraction of `R_L' / R_L` agrees
with `ratLogDerivREvalIn (Int.castRingHom L) P Q y`. -/
theorem eval_logDeriv_R_ratFuncBaseChange_eq {L : Type*} [Field L] [CharZero L] {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) {y : L}
    (hy : ((sDen P Q).map (Int.castRingHom L)).eval y ≠ 0) :
    let R_L := RatFunc.deriv (ratFuncBaseChange L P) / RatFunc.deriv (ratFuncBaseChange L Q)
    (RatFunc.deriv R_L / R_L).denom.eval y ≠ 0 ∧
      (RatFunc.deriv R_L / R_L).num.eval y / (RatFunc.deriv R_L / R_L).denom.eval y =
        ratLogDerivREvalIn (Int.castRingHom L) P Q y :=
  eval_num_div_denom_eq_of_eq_div (sDen_map_ne_zero_of_charZero hPQ)
    (logDeriv_R_ratFuncBaseChange hPQ) hy

/-- Over any field `L` of characteristic zero, when `P, Q, 1` are linearly independent, there exist
non-poles `y₀, y₁ ∈ L` at which the 2×2 determinant `-P'(y₀) Q'(y₁) + Q'(y₀) P'(y₁) ≠ 0`. -/
theorem exists_nonPole_det2_ne_zero {L : Type*} [Field L] [CharZero L] {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    let φ := Int.castRingHom L
    ∃ y₀ y₁ : L,
      ((ratDen P).map φ).eval y₀ ≠ 0 ∧ ((ratDen Q).map φ).eval y₀ ≠ 0 ∧
      ((ratDen P).map φ).eval y₁ ≠ 0 ∧ ((ratDen Q).map φ).eval y₁ ≠ 0 ∧
      -ratDerivEvalIn φ P y₀ * ratDerivEvalIn φ Q y₁ +
        ratDerivEvalIn φ Q y₀ * ratDerivEvalIn φ P y₁ ≠ 0 ∧
      MvPolynomial.eval ![y₀, y₁] ((jxClearedPoly P Q).map φ) ≠ 0 := by
  intro φ
  have hbad : (ratDen P * ratDen Q).map φ ≠ 0 := by
    rw [Polynomial.map_mul]
    exact mul_ne_zero (ratDen_map_ne_zero L P) (ratDen_map_ne_zero L Q)
  obtain ⟨y₀, y₁, hbad0, hbad1, hdet⟩ := exists_eval_det2_ne_zero_of_linearIndependent
    (linearIndependent_rNum_rDen_charZero (L := L) hPQ) hbad
  simp only [Polynomial.map_mul, Polynomial.eval_mul, mul_ne_zero_iff] at hbad0 hbad1
  refine ⟨y₀, y₁, hbad0.1, hbad0.2, hbad1.1, hbad1.2, ?_, ?_⟩
  · intro h0
    have h0' : MvPolynomial.eval ![y₀, y₁] ((jxClearedPoly P Q).map φ) = 0 :=
      (eval_jxClearedPoly_eq_zero_iff φ P Q ![y₀, y₁] hbad0.1 hbad0.2 hbad1.1 hbad1.2).mp h0
    rw [eval_jxClearedPoly] at h0'
    exact hdet h0'
  · rw [eval_jxClearedPoly]
    exact hdet

/-- Nonvanishing of the 3×3 determinant `D(y₀, y₁, y₂)` over any field `L` of characteristic
zero: when `P, Q, 1` are linearly independent, there exist non-poles `y₀, y₁, y₂ ∈ L` at which
`D(y₀, y₁, y₂) ≠ 0` and `d3ClearedPoly P Q` evaluates to a nonzero element of `L`. -/
theorem exists_nonPole_d3_ne_zero {L : Type*} [Field L] [CharZero L] {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    let φ := Int.castRingHom L
    ∃ y₀ y₁ y₂ : L,
      (∀ k : Fin 3, ((ratDen P).map φ).eval (![y₀, y₁, y₂] k) ≠ 0 ∧
        ((ratDen Q).map φ).eval (![y₀, y₁, y₂] k) ≠ 0 ∧
        ((sDen P Q).map φ).eval (![y₀, y₁, y₂] k) ≠ 0) ∧
      (rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q)
        (ratLogDerivREvalIn φ P Q) ![y₀, y₁, y₂]).det ≠ 0 ∧
      MvPolynomial.eval ![y₀, y₁, y₂] ((d3ClearedPoly P Q).map φ) ≠ 0 := by
  intro φ
  have hbad : (ratDen P * ratDen Q * sDen P Q).map φ ≠ 0 := by
    simp only [Polynomial.map_mul]
    exact mul_ne_zero (mul_ne_zero (ratDen_map_ne_zero L P) (ratDen_map_ne_zero L Q))
      (sDen_map_ne_zero_of_charZero hPQ)
  obtain ⟨y₀, y₁, hbad0, hbad1, hdet2⟩ := exists_eval_det2_ne_zero_of_linearIndependent
    (linearIndependent_rNum_rDen_charZero (L := L) hPQ) hbad
  have hbad0' := hbad0
  have hbad1' := hbad1
  simp only [Polynomial.map_mul, Polynomial.eval_mul, mul_ne_zero_iff] at hbad0' hbad1'
  have hminor :
      ((ratDerivNum P * ratDerivDen Q * sDen P Q).map φ).eval y₀ *
          ((ratDerivNum Q * ratDerivDen P * sDen P Q).map φ).eval y₁ -
        ((ratDerivNum Q * ratDerivDen P * sDen P Q).map φ).eval y₀ *
          ((ratDerivNum P * ratDerivDen Q * sDen P Q).map φ).eval y₁ ≠ 0 := by
    have hfac :
        ((ratDerivNum P * ratDerivDen Q * sDen P Q).map φ).eval y₀ *
            ((ratDerivNum Q * ratDerivDen P * sDen P Q).map φ).eval y₁ -
          ((ratDerivNum Q * ratDerivDen P * sDen P Q).map φ).eval y₀ *
            ((ratDerivNum P * ratDerivDen Q * sDen P Q).map φ).eval y₁ =
          -(((sDen P Q).map φ).eval y₀ * ((sDen P Q).map φ).eval y₁ *
            (-((rNum P Q).map φ).eval y₀ * ((rDen P Q).map φ).eval y₁ +
              ((rDen P Q).map φ).eval y₀ * ((rNum P Q).map φ).eval y₁)) := by
      rw [rNum_def, rDen_def]
      simp only [Polynomial.map_mul, Polynomial.eval_mul]
      ring
    rw [hfac]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hbad0'.2 hbad1'.2) hdet2)
  obtain ⟨y₂, hbad2, hdet3⟩ := exists_eval_det3_ne_zero_of_linearIndependent
    (linearIndependent_d3Cols_charZero (L := L) hPQ) hbad hminor
  have hbad2' := hbad2
  simp only [Polynomial.map_mul, Polynomial.eval_mul, mul_ne_zero_iff] at hbad2'
  have hnp : ∀ k : Fin 3, ((ratDen P).map φ).eval (![y₀, y₁, y₂] k) ≠ 0 ∧
      ((ratDen Q).map φ).eval (![y₀, y₁, y₂] k) ≠ 0 ∧
      ((sDen P Q).map φ).eval (![y₀, y₁, y₂] k) ≠ 0 := by
    intro k
    fin_cases k
    · exact ⟨hbad0'.1.1, hbad0'.1.2, hbad0'.2⟩
    · exact ⟨hbad1'.1.1, hbad1'.1.2, hbad1'.2⟩
    · exact ⟨hbad2'.1.1, hbad2'.1.2, hbad2'.2⟩
  have hcleared : MvPolynomial.eval ![y₀, y₁, y₂] ((d3ClearedPoly P Q).map φ) ≠ 0 := by
    rw [eval_d3ClearedPoly]
    exact hdet3
  refine ⟨y₀, y₁, y₂, hnp, ?_, hcleared⟩
  intro h0
  rw [eval_d3ClearedPoly_eq_zero_iff φ P Q ![y₀, y₁, y₂]
    (fun k ↦ (hnp k).1) (fun k ↦ (hnp k).2.1) (fun k ↦ (hnp k).2.2)] at h0
  exact hcleared h0

end Step3CharZero

end Papers.arxiv_2501_04887
