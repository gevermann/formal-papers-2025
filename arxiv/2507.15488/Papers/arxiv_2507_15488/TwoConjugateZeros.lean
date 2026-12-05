module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15488.ClosedOPA
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two Conjugate Simple Zeros on the Unit Circle and Spurious Zeros

Formalizes Section 4.1 (`\label{sect33}`, `\eqref{system}`, `\eqref{system2}`,
`Proposition 4.1` `\label{PropAstys}`, `Remark 4.2`, `\theta = \pi / 3` benchmark) and
Section 5 (`Conjecture 1`, `\eqref{equilJgralSpur}`) of `arXiv:2507.15488`:
* Two-conjugate-zeros symbol `twoConjPoly`, complex & real linear systems
  `twoConjSystemMatrix` / `twoConjRealSystemMatrix`, and connection to `opaRev`.
* Closed-form solution `twoConjCoeff` over `twoConjDenom`, Proposition 4.1 asymptotics
  `propAstys_coeffs`, `propAstys_ghostRoot_asymptotics`, `propAstys_ghostRoot_tendsto_atTop`,
  periodicity `propAstys_period_ell`, and `\theta = \pi / 3` limits (`1/2`, `2`, `-1`).
* Open conjecture `SpuriousZerosConjecture` (canonical `Prop` predicate) and conditional
  electrostatic pairing `spurious_zero_partner_asymptotic_of_equil`.
-/

public section
noncomputable section

open Asymptotics Filter Finset MeasureTheory Polynomial
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2507_15488

/-! ### Section 4.1: Two Conjugate Simple Zeros and Linear Systems -/

/-- The degree-`2` self-reciprocal polynomial `f_θ(z) = z^2 - 2 cos(θ) z + 1` having simple
zeros at `e^{iθ}` and `e^{-iθ}` (`\eqref{ftheta}`). -/
def twoConjPoly (θ : ℝ) : ℂ[X] :=
  X ^ 2 - C (2 * (Real.cos θ : ℂ)) * X + 1

/-- Definitional unfolding of `twoConjPoly`. -/
theorem twoConjPoly_def (θ : ℝ) :
    twoConjPoly θ = X ^ 2 - C (2 * (Real.cos θ : ℂ)) * X + 1 := (rfl)

@[simp]
theorem twoConjPoly_eval_zero (θ : ℝ) : (twoConjPoly θ).eval 0 = 1 := by
  simp [twoConjPoly_def]

theorem twoConjPoly_monic (θ : ℝ) : (twoConjPoly θ).Monic := by
  have hrew : twoConjPoly θ = X ^ 2 + (1 - C (2 * (Real.cos θ : ℂ)) * X) := by
    rw [twoConjPoly_def]; ring
  rw [hrew]
  refine monic_X_pow_add ((degree_sub_le (1 : ℂ[X]) (C (2 * (Real.cos θ : ℂ)) * X)).trans_lt
    (max_lt (degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))) ?_))
  simpa using (degree_C_mul_X_pow_le 1 (2 * (Real.cos θ : ℂ))).trans_lt (by decide)

theorem twoConjPoly_degree (θ : ℝ) : (twoConjPoly θ).degree = 2 := by
  have hrew : twoConjPoly θ = X ^ 2 + (1 - C (2 * (Real.cos θ : ℂ)) * X) := by
    rw [twoConjPoly_def]; ring
  rw [degree_eq_natDegree (twoConjPoly_monic θ).ne_zero, hrew,
    natDegree_add_eq_left_of_degree_lt]
  · simp
  · rw [degree_X_pow]
    refine (degree_sub_le (1 : ℂ[X]) (C (2 * (Real.cos θ : ℂ)) * X)).trans_lt
      (max_lt (degree_one_le.trans_lt (by decide)) ?_)
    simpa using (degree_C_mul_X_pow_le 1 (2 * (Real.cos θ : ℂ))).trans_lt (by decide)

/-- `twoConjPoly θ` is self-reciprocal: `circleStar 2 (twoConjPoly θ) = twoConjPoly θ`. -/
theorem circleStar_twoConjPoly (θ : ℝ) : circleStar 2 (twoConjPoly θ) = twoConjPoly θ := by
  ext k; rw [twoConjPoly_def, coeff_circleStar]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
  rcases k with _ | _ | _ | k <;>
    simp [-Complex.ofReal_cos, Complex.conj_ofNat, Complex.conj_ofReal]

private lemma exp_I_mul_real (x : ℝ) :
    Complex.exp (Complex.I * x) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma exp_neg_I_mul_real (x : ℝ) :
    Complex.exp (-Complex.I * x) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  have h := exp_I_mul_real (-x)
  have heq : Complex.exp (-Complex.I * x) = Complex.exp (Complex.I * (-x : ℝ)) := by
    congr 1; push_cast; ring
  rw [heq, h]
  simp only [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg]; ring

/-- Linear factorization `f_θ(z) = (z - e^{iθ})(z - e^{-iθ})` (`\eqref{ftheta}`). -/
theorem twoConjPoly_eq_mul_linear (θ : ℝ) :
    twoConjPoly θ =
      (X - C (Complex.exp (Complex.I * θ))) * (X - C (Complex.exp (-Complex.I * θ))) := by
  have hsum : Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) =
      2 * (Real.cos θ : ℂ) := by rw [exp_I_mul_real, exp_neg_I_mul_real]; ring
  have hprod : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [twoConjPoly_def, ← hsum, ← C_1, ← hprod]; simp only [map_add, map_mul]; ring

private lemma exp_I_mul_ne_exp_neg_I_mul {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Complex.exp (Complex.I * θ) ≠ Complex.exp (-Complex.I * θ) := by
  intro h
  have hdiff : Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ) = 0 := sub_eq_zero.mpr h
  rw [exp_I_mul_real, exp_neg_I_mul_real] at hdiff
  have h0 : 2 * Complex.I * (Real.sin θ : ℂ) = 0 := by linear_combination hdiff
  rcases mul_eq_zero.mp h0 with h2i | hs
  · rcases mul_eq_zero.mp h2i with h2 | hi
    · exact two_ne_zero h2
    · exact Complex.I_ne_zero hi
  · exact hsin (Complex.ofReal_eq_zero.mp hs)

/-- Numerator polynomial `t_0 + t_1 X + X^{n+2} + t_2 X^{n+3} + t_3 X^{n+4}` in `\eqref{expr}`. -/
def twoConjNumerator (n : ℕ) (t : Fin 4 → ℂ) : ℂ[X] :=
  C (t 0) + C (t 1) * X + X ^ (n + 2) + C (t 2) * X ^ (n + 3) + C (t 3) * X ^ (n + 4)

/-- Definitional unfolding of `twoConjNumerator`. -/
theorem twoConjNumerator_def (n : ℕ) (t : Fin 4 → ℂ) :
    twoConjNumerator n t =
      C (t 0) + C (t 1) * X + X ^ (n + 2) + C (t 2) * X ^ (n + 3) + C (t 3) * X ^ (n + 4) := (rfl)

/-- `4 × 4` complex Vandermonde-derivative matrix `\eqref{system}` for `f_θ`. -/
def twoConjSystemMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![![1, Complex.exp (Complex.I * θ), Complex.exp (Complex.I * ((n + 3 : ℕ) : ℝ) * θ),
      Complex.exp (Complex.I * ((n + 4 : ℕ) : ℝ) * θ)],
    ![1, Complex.exp (-Complex.I * θ), Complex.exp (-Complex.I * ((n + 3 : ℕ) : ℝ) * θ),
      Complex.exp (-Complex.I * ((n + 4 : ℕ) : ℝ) * θ)],
    ![0, 1, ((n + 3 : ℕ) : ℂ) * Complex.exp (Complex.I * ((n + 2 : ℕ) : ℝ) * θ),
      ((n + 4 : ℕ) : ℂ) * Complex.exp (Complex.I * ((n + 3 : ℕ) : ℝ) * θ)],
    ![0, 1, ((n + 3 : ℕ) : ℂ) * Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℝ) * θ),
      ((n + 4 : ℕ) : ℂ) * Complex.exp (-Complex.I * ((n + 3 : ℕ) : ℝ) * θ)]]

/-- Right-hand side vector of `\eqref{system}`. -/
def twoConjSystemRHS (n : ℕ) (θ : ℝ) : Fin 4 → ℂ :=
  ![-Complex.exp (Complex.I * ((n + 2 : ℕ) : ℝ) * θ),
    -Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℝ) * θ),
    -((n + 2 : ℕ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ),
    -((n + 2 : ℕ) : ℂ) * Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℝ) * θ)]

private lemma eval_twoConjNumerator (n : ℕ) (t : Fin 4 → ℂ) (z : ℂ) :
    (twoConjNumerator n t).eval z =
      t 0 + t 1 * z + z ^ (n + 2) + t 2 * z ^ (n + 3) + t 3 * z ^ (n + 4) := by
  simp [twoConjNumerator_def]

private lemma eval_derivative_twoConjNumerator (n : ℕ) (t : Fin 4 → ℂ) (z : ℂ) :
    (twoConjNumerator n t).derivative.eval z =
      t 1 + ((n + 2 : ℕ) : ℂ) * z ^ (n + 1) + t 2 * ((n + 3 : ℕ) : ℂ) * z ^ (n + 2) +
        t 3 * ((n + 4 : ℕ) : ℂ) * z ^ (n + 3) := by
  rw [twoConjNumerator_def]
  simp only [derivative_add, derivative_C, derivative_mul, derivative_X, derivative_X_pow,
    zero_add, mul_one, zero_mul, eval_add, eval_C, eval_mul, eval_pow, eval_X]
  push_cast; ring

private lemma exp_I_mul_nat_pow (θ : ℝ) (k : ℕ) :
    Complex.exp (Complex.I * θ) ^ k = Complex.exp (Complex.I * (k : ℝ) * θ) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_neg_I_mul_nat_pow (θ : ℝ) (k : ℕ) :
    Complex.exp (-Complex.I * θ) ^ k = Complex.exp (-Complex.I * (k : ℝ) * θ) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma fin4_eq_iff {α : Type*} (u v : Fin 4 → α) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩,
   fun ⟨h0, h1, h2, h3⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

/-- Equivalence between solving `\eqref{system}` and `twoConjNumerator n t` having double roots at
`e^{iθ}` and `e^{-iθ}`. -/
theorem twoConjSystem_iff_double_root (n : ℕ) (θ : ℝ) (t : Fin 4 → ℂ) :
    (twoConjSystemMatrix n θ).mulVec t = twoConjSystemRHS n θ ↔
      (twoConjNumerator n t).eval (Complex.exp (Complex.I * θ)) = 0 ∧
        (twoConjNumerator n t).eval (Complex.exp (-Complex.I * θ)) = 0 ∧
        (twoConjNumerator n t).derivative.eval (Complex.exp (Complex.I * θ)) = 0 ∧
        (twoConjNumerator n t).derivative.eval (Complex.exp (-Complex.I * θ)) = 0 := by
  rw [fin4_eq_iff]
  simp only [twoConjSystemMatrix, twoConjSystemRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    vec4_0, vec4_1, vec4_2, vec4_3, eval_twoConjNumerator, eval_derivative_twoConjNumerator,
    exp_I_mul_nat_pow, exp_neg_I_mul_nat_pow]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;>
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma X_sub_C_sq_dvd_of_eval_zero {P : ℂ[X]} {a : ℂ}
    (h0 : P.eval a = 0) (h1 : P.derivative.eval a = 0) : (X - C a) ^ 2 ∣ P := by
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr h0
  have hQ0 : Q.eval a = 0 := by
    have hd : ((X - C a) * Q).derivative.eval a = 0 := h1
    rw [derivative_mul] at hd; simpa [derivative_X_sub_C] using hd
  obtain ⟨R, rfl⟩ := dvd_iff_isRoot.mpr hQ0
  exact ⟨R, by ring⟩

/-- When `Real.sin θ ≠ 0`, any solution `t` to `\eqref{system}` makes `twoConjNumerator n t`
divisible by `(twoConjPoly θ) ^ 2`. -/
theorem twoConjPoly_sq_dvd_numerator {n : ℕ} {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    {t : Fin 4 → ℂ} (ht : (twoConjSystemMatrix n θ).mulVec t = twoConjSystemRHS n θ) :
    twoConjPoly θ ^ 2 ∣ twoConjNumerator n t := by
  obtain ⟨h0p, h0m, h1p, h1m⟩ := (twoConjSystem_iff_double_root n θ t).mp ht
  have hcop : IsCoprime ((X - C (Complex.exp (Complex.I * θ))) ^ 2)
      ((X - C (Complex.exp (-Complex.I * θ))) ^ 2) :=
    (isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (exp_I_mul_ne_exp_neg_I_mul hsin)))).pow
  rw [twoConjPoly_eq_mul_linear, mul_pow]
  exact hcop.mul_dvd (X_sub_C_sq_dvd_of_eval_zero h0p h1p) (X_sub_C_sq_dvd_of_eval_zero h0m h1m)

/-- Equation `\eqref{expr}` connecting `opaRev μ 1 n * (twoConjPoly θ) ^ 2` (from Theorem 4.2,
`closedOPA_eq`) to the unique real solution `t : Fin 4 → ℝ` of `\eqref{system}` when
`Real.sin θ ≠ 0`. -/
theorem opaRev_mul_twoConjPoly_sq_eq {n : ℕ} {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    {t : Fin 4 → ℝ}
    (ht : (twoConjSystemMatrix n θ).mulVec (fun i ↦ (t i : ℂ)) = twoConjSystemRHS n θ) :
    let μ := TauCeti.circleDensityMeasure fun z ↦ ‖(twoConjPoly θ).eval z‖ ^ 2
    opaRev μ 1 n * twoConjPoly θ ^ 2 = twoConjNumerator n (fun i ↦ (t i : ℂ)) := by
  intro μ
  have hfdeg : (twoConjPoly θ).degree ≤ (2 : WithBot ℕ) := (twoConjPoly_degree θ).le
  have hf0 : (twoConjPoly θ).eval 0 = 1 := twoConjPoly_eval_zero θ
  have hf_star : circleStar 2 (twoConjPoly θ) = twoConjPoly θ := circleStar_twoConjPoly θ
  obtain ⟨q, hq⟩ := twoConjPoly_sq_dvd_numerator hsin ht
  have hq_deg : q.degree ≤ (n : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hnum_deg : (twoConjNumerator n (fun i ↦ (t i : ℂ))).degree ≤
          ((n + 4 : ℕ) : WithBot ℕ) := by
        rw [twoConjNumerator_def]
        refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
          ((degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
            (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
            ((show (C (t 1 : ℂ) * X).degree ≤ (1 : WithBot ℕ) by
              simpa using degree_C_mul_X_pow_le 1 (t 1 : ℂ)).trans
              (WithBot.coe_le_coe.mpr (show 1 ≤ n + 4 by omega)))))
            ((degree_X_pow_le _).trans (WithBot.coe_le_coe.mpr (show n + 2 ≤ n + 4 by omega)))))
          ((degree_C_mul_X_pow_le (n + 3) _).trans
            (WithBot.coe_le_coe.mpr (show n + 3 ≤ n + 4 by omega)))))
          ((degree_C_mul_X_pow_le (n + 4) _).trans
            (WithBot.coe_le_coe.mpr (show n + 4 ≤ n + 4 by omega))))
      have hsq_deg : (twoConjPoly θ ^ 2).degree = (4 : WithBot ℕ) := by
        rw [degree_pow, twoConjPoly_degree]; rfl
      rw [hq, degree_mul, hsq_deg, degree_eq_natDegree hq0] at hnum_deg
      rw [degree_eq_natDegree hq0]
      have hnat : 4 + q.natDegree ≤ n + 4 := WithBot.coe_le_coe.mp hnum_deg
      exact WithBot.coe_le_coe.mpr (show q.natDegree ≤ n by omega)
  let p : ℂ[X] := circleStar n q
  have hp_deg : p.degree ≤ (n : WithBot ℕ) := degree_circleStar_le n q
  have hp_prod : p * twoConjPoly θ * circleStar 2 (twoConjPoly θ) =
      circleStar (n + 4) (twoConjNumerator n (fun i ↦ (t i : ℂ))) := by
    have h4 : (twoConjPoly θ ^ 2).degree ≤ ((2 + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_pow, twoConjPoly_degree]; rfl
    rw [hf_star, mul_assoc, ← sq, mul_comm p, show n + 4 = (2 + 2) + n by omega, hq,
      circleStar_add_mul h4 hq_deg, sq, circleStar_add_mul hfdeg hfdeg, hf_star, ← sq]
  let u_rhs : ℕ → ℂ := fun k ↦
    if k = 0 then t 3 else if k = 1 then t 2 else if k = n + 3 then t 1
    else if k = n + 4 then t 0 else 0
  have hcs_num : circleStar (n + 4) (twoConjNumerator n (fun i ↦ (t i : ℂ))) =
      X ^ 2 + (∑ i ∈ Finset.range 2, C (u_rhs i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + 3) (n + 4), C (u_rhs j) * X ^ j := by
    ext k; rw [twoConjNumerator_def, coeff_circleStar]
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, finsetSum_coeff]
    have hs1 : (∑ i ∈ Finset.range 2, u_rhs i * if k = i then 1 else 0) =
        if k < 2 then u_rhs k else 0 := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    have hs2 : (∑ j ∈ Finset.Icc (n + 3) (n + 4), u_rhs j * if k = j then 1 else 0) =
        if n + 3 ≤ k ∧ k ≤ n + 4 then u_rhs k else 0 := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc]
    rw [hs1, hs2]; dsimp only [u_rhs]
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases eq_or_ne k 1 with rfl | hk1; · simp
    rcases eq_or_ne k 2 with rfl | hk2; · simp
    rcases eq_or_ne k (n + 3) with rfl | hk3
    · have : n + 4 - (n + 3) = 1 := by omega
      simp [this]
    rcases eq_or_ne k (n + 4) with rfl | hk4; · simp
    by_cases hle : k ≤ n + 4
    · have hne : n + 4 - k ≠ 0 ∧ n + 4 - k ≠ 1 ∧ n + 4 - k ≠ n + 2 ∧
          n + 4 - k ≠ n + 3 ∧ n + 4 - k ≠ n + 4 := by omega
      simp [hle, hk0, hk1, hk2, hk3, hk4, hne.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2,
        hne.2.1.symm]
    · simp [hle, hk0, hk1, hk2, hk3, hk4]
  have hopa_eq := closedOPA_eq (n := n) hfdeg hf0
    ((isOPA_polyMul_eq_opaPoly (fun h ↦ by simp [h] at hf0) n (opaPoly μ 1 n)).mpr (by rw [hf0]))
  have huniq := closedOPA_unique hfdeg hf0 (degree_opaPoly_le μ 1 n) hp_deg hopa_eq
    (hp_prod.trans hcs_num)
  have hq_eq : opaRev μ 1 n = q := by rw [opaRev_def, huniq.1]; exact circleStar_circleStar hq_deg
  rw [hq_eq, hq, mul_comm]

/-- Real reduced `4 × 4` matrix `\eqref{system2}` obtained from `\eqref{system}` by row
operations (`L588–596`). -/
def twoConjRealSystemMatrix (n : ℕ) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, Real.cos θ, Real.cos (((n + 3 : ℕ) : ℝ) * θ), Real.cos (((n + 4 : ℕ) : ℝ) * θ)],
    ![0, 1, Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin θ,
      Real.sin (((n + 4 : ℕ) : ℝ) * θ) / Real.sin θ],
    ![0, 1, ((n + 3 : ℕ) : ℝ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ),
      ((n + 4 : ℕ) : ℝ) * Real.cos (((n + 3 : ℕ) : ℝ) * θ)],
    ![0, 0, 1, (((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
      (Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ))]]

/-- Right-hand side vector of the real reduced system `\eqref{system2}`. -/
def twoConjRealSystemRHS (n : ℕ) (θ : ℝ) : Fin 4 → ℝ :=
  ![-Real.cos (((n + 2 : ℕ) : ℝ) * θ), -(Real.sin (((n + 2 : ℕ) : ℝ) * θ) / Real.sin θ),
    -((n + 2 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ),
    -(((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
      (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ))]

private lemma complex_row_pair_iff {a₀ a₁ a₂ a₃ b c₀ c₁ c₂ c₃ d x₀ x₁ x₂ x₃ s : ℝ}
    (hs : (s : ℂ) ≠ 0) :
    ((a₀ : ℂ) * x₀ + (a₁ : ℂ) * x₁ + (a₂ : ℂ) * x₂ + (a₃ : ℂ) * x₃ = (b : ℂ) ∧
      (c₀ : ℂ) * x₀ + (c₁ : ℂ) * x₁ + (c₂ : ℂ) * x₂ + (c₃ : ℂ) * x₃ = (d : ℂ)) ↔
    (((a₀ : ℂ) + Complex.I * (s : ℂ) * c₀) * x₀ + ((a₁ : ℂ) + Complex.I * (s : ℂ) * c₁) * x₁ +
        ((a₂ : ℂ) + Complex.I * (s : ℂ) * c₂) * x₂ + ((a₃ : ℂ) + Complex.I * (s : ℂ) * c₃) * x₃ =
      (b : ℂ) + Complex.I * (s : ℂ) * d ∧
      ((a₀ : ℂ) - Complex.I * (s : ℂ) * c₀) * x₀ + ((a₁ : ℂ) - Complex.I * (s : ℂ) * c₁) * x₁ +
        ((a₂ : ℂ) - Complex.I * (s : ℂ) * c₂) * x₂ + ((a₃ : ℂ) - Complex.I * (s : ℂ) * c₃) * x₃ =
      (b : ℂ) - Complex.I * (s : ℂ) * d) := by
  have his : (2 : ℂ) * Complex.I * (s : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1 + Complex.I * (s : ℂ) * h2,
      by linear_combination h1 - Complex.I * (s : ℂ) * h2⟩,
    fun ⟨hp, hm⟩ ↦ ⟨by apply mul_left_cancel₀ (two_ne_zero (α := ℂ)); linear_combination hp + hm,
      by apply mul_left_cancel₀ his; linear_combination hp - hm⟩⟩

/-- Equivalence between the real reduced system `\eqref{system2}` and `\eqref{system}` when
`Real.sin θ ≠ 0` and `Real.sin ((n + 2) θ) ≠ 0`. -/
theorem twoConjRealSystem_equiv (n : ℕ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hsin2 : Real.sin (((n + 2 : ℕ) : ℝ) * θ) ≠ 0)
    (t : Fin 4 → ℝ) :
    (twoConjRealSystemMatrix n θ).mulVec t = twoConjRealSystemRHS n θ ↔
      (twoConjSystemMatrix n θ).mulVec (fun i ↦ (t i : ℂ)) = twoConjSystemRHS n θ := by
  have hs_c : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hs2_c :
      ((((n + 3 : ℕ) : ℝ) * Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hsin2)
  have hexp_p : ∀ k : ℕ, (Real.cos ((k : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) =
      Complex.exp (Complex.I * (k : ℝ) * θ) := fun k ↦ by
    rw [← exp_I_mul_real ((k : ℝ) * θ)]; congr 1; push_cast; ring
  have hexp_m : ∀ k : ℕ, (Real.cos ((k : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) =
      Complex.exp (-Complex.I * (k : ℝ) * θ) := fun k ↦ by
    rw [← exp_neg_I_mul_real ((k : ℝ) * θ)]; congr 1; push_cast; ring
  rw [fin4_eq_iff, fin4_eq_iff]
  simp only [twoConjRealSystemMatrix, twoConjRealSystemRHS, twoConjSystemMatrix, twoConjSystemRHS,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3]
  have h12 : (1 * t 0 + Real.cos θ * t 1 + Real.cos (((n + 3 : ℕ) : ℝ) * θ) * t 2 +
      Real.cos (((n + 4 : ℕ) : ℝ) * θ) * t 3 = -Real.cos (((n + 2 : ℕ) : ℝ) * θ) ∧
      0 * t 0 + 1 * t 1 + Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin θ * t 2 +
        Real.sin (((n + 4 : ℕ) : ℝ) * θ) / Real.sin θ * t 3 =
      -(Real.sin (((n + 2 : ℕ) : ℝ) * θ) / Real.sin θ)) ↔
      ((1 : ℂ) * t 0 + Complex.exp (Complex.I * θ) * t 1 +
          Complex.exp (Complex.I * ((n + 3 : ℕ) : ℝ) * θ) * t 2 +
          Complex.exp (Complex.I * ((n + 4 : ℕ) : ℝ) * θ) * t 3 =
        -Complex.exp (Complex.I * ((n + 2 : ℕ) : ℝ) * θ) ∧
        (1 : ℂ) * t 0 + Complex.exp (-Complex.I * θ) * t 1 +
          Complex.exp (-Complex.I * ((n + 3 : ℕ) : ℝ) * θ) * t 2 +
          Complex.exp (-Complex.I * ((n + 4 : ℕ) : ℝ) * θ) * t 3 =
        -Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℝ) * θ)) := by
    rw [← Complex.ofReal_inj, ← Complex.ofReal_inj]
    simp only [Complex.ofReal_add]
    rw [Complex.ofReal_mul 1 (t 0), Complex.ofReal_mul (Real.cos θ) (t 1),
      Complex.ofReal_mul (Real.cos (((n + 3 : ℕ) : ℝ) * θ)) (t 2),
      Complex.ofReal_mul (Real.cos (((n + 4 : ℕ) : ℝ) * θ)) (t 3),
      Complex.ofReal_mul 0 (t 0), Complex.ofReal_mul 1 (t 1),
      Complex.ofReal_mul (Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin θ) (t 2),
      Complex.ofReal_mul (Real.sin (((n + 4 : ℕ) : ℝ) * θ) / Real.sin θ) (t 3)]
    rw [complex_row_pair_iff (a₀ := 1) (a₁ := Real.cos θ)
      (a₂ := Real.cos (((n + 3 : ℕ) : ℝ) * θ)) (a₃ := Real.cos (((n + 4 : ℕ) : ℝ) * θ))
      (b := -Real.cos (((n + 2 : ℕ) : ℝ) * θ)) (c₀ := 0) (c₁ := 1)
      (c₂ := Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin θ)
      (c₃ := Real.sin (((n + 4 : ℕ) : ℝ) * θ) / Real.sin θ)
      (d := -(Real.sin (((n + 2 : ℕ) : ℝ) * θ) / Real.sin θ)) hs_c]
    have hdiv : ∀ x : ℝ,
        Complex.I * (Real.sin θ : ℂ) * ((Real.sin x : ℂ) / (Real.sin θ : ℂ)) =
        Complex.I * (Real.sin x : ℂ) := fun x ↦ by
      rw [mul_assoc, mul_div_cancel₀ _ hs_c]
    have hp1 : (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) =
        Complex.exp (Complex.I * θ) := by
      simpa using hexp_p 1
    have hm1 : (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) =
        Complex.exp (-Complex.I * θ) := by
      simpa using hexp_m 1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div,
      mul_zero, add_zero, mul_one, mul_neg, hdiv]
    refine and_congr ?_ ?_
    · refine ⟨fun h ↦ by
        linear_combination h - (t 1 : ℂ) * hp1 - (t 2 : ℂ) * hexp_p (n + 3) -
          (t 3 : ℂ) * hexp_p (n + 4) - hexp_p (n + 2),
      fun h ↦ by
        linear_combination h + (t 1 : ℂ) * hp1 + (t 2 : ℂ) * hexp_p (n + 3) +
          (t 3 : ℂ) * hexp_p (n + 4) + hexp_p (n + 2)⟩
    · refine ⟨fun h ↦ by
        linear_combination h - (t 1 : ℂ) * hm1 - (t 2 : ℂ) * hexp_m (n + 3) -
          (t 3 : ℂ) * hexp_m (n + 4) - hexp_m (n + 2),
      fun h ↦ by
        linear_combination h + (t 1 : ℂ) * hm1 + (t 2 : ℂ) * hexp_m (n + 3) +
          (t 3 : ℂ) * hexp_m (n + 4) + hexp_m (n + 2)⟩
  have h34 : (0 * t 0 + 1 * t 1 + ((n + 3 : ℕ) : ℝ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ) * t 2 +
      ((n + 4 : ℕ) : ℝ) * Real.cos (((n + 3 : ℕ) : ℝ) * θ) * t 3 =
      -((n + 2 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) ∧
      0 * t 0 + 0 * t 1 + 1 * t 2 + (((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
        (Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ)) * t 3 =
      -(((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
        (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ))) ↔
      ((0 : ℂ) * t 0 + 1 * t 1 +
          ((n + 3 : ℕ) : ℂ) * Complex.exp (Complex.I * ((n + 2 : ℕ) : ℝ) * θ) * t 2 +
          ((n + 4 : ℕ) : ℂ) * Complex.exp (Complex.I * ((n + 3 : ℕ) : ℝ) * θ) * t 3 =
        -((n + 2 : ℕ) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) ∧
        (0 : ℂ) * t 0 + 1 * t 1 +
          ((n + 3 : ℕ) : ℂ) * Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℝ) * θ) * t 2 +
          ((n + 4 : ℕ) : ℂ) * Complex.exp (-Complex.I * ((n + 3 : ℕ) : ℝ) * θ) * t 3 =
        -((n + 2 : ℕ) : ℂ) * Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℝ) * θ)) := by
    rw [← Complex.ofReal_inj, ← Complex.ofReal_inj]
    simp only [Complex.ofReal_add]
    rw [Complex.ofReal_mul 0 (t 0), Complex.ofReal_mul 1 (t 1),
      Complex.ofReal_mul (((n + 3 : ℕ) : ℝ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ)) (t 2),
      Complex.ofReal_mul (((n + 4 : ℕ) : ℝ) * Real.cos (((n + 3 : ℕ) : ℝ) * θ)) (t 3),
      Complex.ofReal_mul 0 (t 1), Complex.ofReal_mul 1 (t 2),
      Complex.ofReal_mul ((((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
        (Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ))) (t 3)]
    rw [complex_row_pair_iff (a₀ := 0) (a₁ := 1)
      (a₂ := ((n + 3 : ℕ) : ℝ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ))
      (a₃ := ((n + 4 : ℕ) : ℝ) * Real.cos (((n + 3 : ℕ) : ℝ) * θ))
      (b := -((n + 2 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ))
      (c₀ := 0) (c₁ := 0) (c₂ := 1)
      (c₃ := (((n + 4 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
        (Real.sin (((n + 3 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ)))
      (d := -(((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
        (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin (((n + 2 : ℕ) : ℝ) * θ))) hs2_c]
    have hn3 : ((n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs2 : (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin2
    have hden : ((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ) ≠ 0 :=
      mul_ne_zero hn3 hs2
    have hmul_pos :
        Complex.I * (((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) *
          (((n + 4 : ℕ) : ℂ) / ((n + 3 : ℕ) : ℂ) *
            ((Real.sin (((n + 3 : ℕ) : ℝ) * θ) : ℂ) /
              (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ))) =
        ((n + 4 : ℕ) : ℂ) * (Complex.I * (Real.sin (((n + 3 : ℕ) : ℝ) * θ) : ℂ)) := by
      calc _ = (((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) *
            (((n + 4 : ℕ) : ℂ) * (Complex.I * (Real.sin (((n + 3 : ℕ) : ℝ) * θ) : ℂ))) /
            (((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) := by ring
        _ = _ := mul_div_cancel_left₀ _ hden
    have hmul_neg :
        Complex.I * (((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) *
          (-(((n + 2 : ℕ) : ℂ) / ((n + 3 : ℕ) : ℂ)) *
            ((Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ) /
              (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ))) =
        -((n + 2 : ℕ) : ℂ) * (Complex.I * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ)) := by
      calc _ = (((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) *
            (-((n + 2 : ℕ) : ℂ) * (Complex.I * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ))) /
            (((n + 3 : ℕ) : ℂ) * (Real.sin (((n + 2 : ℕ) : ℝ) * θ) : ℂ)) := by ring
        _ = _ := mul_div_cancel_left₀ _ hden
    have hexp_p' : ∀ k : ℕ,
        (Real.cos ((k : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) =
        Complex.exp (Complex.I * (k : ℂ) * θ) := fun k ↦ by
      simpa using hexp_p k
    have hexp_m' : ∀ k : ℕ,
        (Real.cos ((k : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) =
        Complex.exp (-Complex.I * (k : ℂ) * θ) := fun k ↦ by
      simpa using hexp_m k
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_zero, add_zero, mul_one]
    rw [hmul_pos, hmul_neg]
    refine and_congr ?_ ?_
    · refine ⟨fun h ↦ by
        linear_combination h - ((n + 3 : ℕ) : ℂ) * (t 2 : ℂ) * hexp_p' (n + 2) -
          ((n + 4 : ℕ) : ℂ) * (t 3 : ℂ) * hexp_p' (n + 3) -
          ((n + 2 : ℕ) : ℂ) * hexp_p' (n + 1),
      fun h ↦ by
        linear_combination h + ((n + 3 : ℕ) : ℂ) * (t 2 : ℂ) * hexp_p' (n + 2) +
          ((n + 4 : ℕ) : ℂ) * (t 3 : ℂ) * hexp_p' (n + 3) +
          ((n + 2 : ℕ) : ℂ) * hexp_p' (n + 1)⟩
    · refine ⟨fun h ↦ by
        linear_combination h - ((n + 3 : ℕ) : ℂ) * (t 2 : ℂ) * hexp_m' (n + 2) -
          ((n + 4 : ℕ) : ℂ) * (t 3 : ℂ) * hexp_m' (n + 3) -
          ((n + 2 : ℕ) : ℂ) * hexp_m' (n + 1),
      fun h ↦ by
        linear_combination h + ((n + 3 : ℕ) : ℂ) * (t 2 : ℂ) * hexp_m' (n + 2) +
          ((n + 4 : ℕ) : ℂ) * (t 3 : ℂ) * hexp_m' (n + 3) +
          ((n + 2 : ℕ) : ℂ) * hexp_m' (n + 1)⟩
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨(h12.mp ⟨a, b⟩).1, (h12.mp ⟨a, b⟩).2,
      (h34.mp ⟨c, d⟩).1, (h34.mp ⟨c, d⟩).2⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨(h12.mpr ⟨a, b⟩).1, (h12.mpr ⟨a, b⟩).2,
      (h34.mpr ⟨c, d⟩).1, (h34.mpr ⟨c, d⟩).2⟩⟩

/-! ### Closed-Form Solution, Proposition 4.1 (`\label{PropAstys}`), and Remark 4.2 -/

/-- Exact denominator `D_n(θ) = (n + 3)^2 sin^2 θ - sin^2((n + 3) θ)` of `\eqref{system}`. -/
def twoConjDenom (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + 3) ^ 2 * Real.sin θ ^ 2 - Real.sin (((n : ℝ) + 3) * θ) ^ 2

/-- Definitional unfolding of `twoConjDenom`. -/
theorem twoConjDenom_def (n : ℕ) (θ : ℝ) :
    twoConjDenom n θ =
      ((n : ℝ) + 3) ^ 2 * Real.sin θ ^ 2 - Real.sin (((n : ℝ) + 3) * θ) ^ 2 := (rfl)

/-- Positivity of `twoConjDenom n θ` for all `n : ℕ` and `θ ∈ (0, π / 2]`. -/
theorem twoConjDenom_pos (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) :
    0 < twoConjDenom n θ := by
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_lt : Real.cos θ < 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ; nlinarith [sq_pos_of_pos hsin]
  have hind : ∀ k : ℕ, |Real.sin (((k + 2 : ℕ) : ℝ) * θ)| < ((k + 2 : ℕ) : ℝ) * Real.sin θ := by
    intro k; induction k with
    | zero =>
      have h2 : ((2 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [h2, Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos hsin, abs_of_nonneg hcos_nonneg]
      push_cast; nlinarith
    | succ k ih =>
      have hadd : (((k + 1 + 2 : ℕ) : ℝ) * θ) = ((k + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      rw [hadd, Real.sin_add]
      have htri : |Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ| ≤
          |Real.sin (((k + 2 : ℕ) : ℝ) * θ)| * Real.cos θ +
          |Real.cos (((k + 2 : ℕ) : ℝ) * θ)| * Real.sin θ := by
        calc _ ≤ |Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ| +
              |Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
          _ = _ := by simp only [abs_mul, abs_of_nonneg hcos_nonneg, abs_of_pos hsin]
      have hpos : 0 < ((k : ℝ) + 2) * (Real.sin θ * (1 - Real.cos θ)) :=
        mul_pos (by positivity) (mul_pos hsin (sub_pos.mpr hcos_lt))
      exact htri.trans_lt (calc
        |Real.sin (((k + 2 : ℕ) : ℝ) * θ)| * Real.cos θ +
            |Real.cos (((k + 2 : ℕ) : ℝ) * θ)| * Real.sin θ
          ≤ (((k + 2 : ℕ) : ℝ) * Real.sin θ) * Real.cos θ + 1 * Real.sin θ :=
            add_le_add (mul_le_mul_of_nonneg_right ih.le hcos_nonneg)
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin.le)
        _ < ((k + 1 + 2 : ℕ) : ℝ) * Real.sin θ := by push_cast; linarith)
  have hspec := hind (n + 1)
  have hcast : ((n + 1 + 2 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
  rw [hcast] at hspec; rw [twoConjDenom_def]
  have hsq : Real.sin (((n : ℝ) + 3) * θ) ^ 2 < (((n : ℝ) + 3) * Real.sin θ) ^ 2 := by
    nlinarith [abs_nonneg (Real.sin (((n : ℝ) + 3) * θ)), sq_abs (Real.sin (((n : ℝ) + 3) * θ))]
  linarith [show (((n : ℝ) + 3) * Real.sin θ) ^ 2 = ((n : ℝ) + 3) ^ 2 * Real.sin θ ^ 2 by ring]

/-- Closed-form real solution `(t_0, t_1, t_2, t_3)` of `\eqref{system}` (`L608–610`). -/
def twoConjCoeff (n : ℕ) (θ : ℝ) : Fin 4 → ℝ :=
  let m : ℝ := (n : ℝ) + 3
  let D : ℝ := twoConjDenom n θ
  ![(-2 * m * Real.sin θ ^ 2 * Real.cos (((n : ℝ) + 2) * θ) +
      2 * Real.sin θ * Real.sin (m * θ)) / D,
    (2 * m * Real.sin θ ^ 2 * Real.cos (m * θ) -
      2 * Real.sin θ * Real.cos θ * Real.sin (m * θ)) / D,
    (-2 * m * ((n : ℝ) + 2) * Real.sin θ ^ 2 * Real.cos θ +
      2 * Real.sin (m * θ) * Real.sin (((n : ℝ) + 2) * θ)) / D,
    (m * ((n : ℝ) + 1) * Real.sin θ ^ 2 -
      Real.sin (m * θ) * Real.sin (((n : ℝ) + 1) * θ)) / D]

/-- Definitional unfolding of `twoConjCoeff`. -/
theorem twoConjCoeff_def (n : ℕ) (θ : ℝ) :
    twoConjCoeff n θ =
      let m : ℝ := (n : ℝ) + 3
      let D : ℝ := twoConjDenom n θ
      ![(-2 * m * Real.sin θ ^ 2 * Real.cos (((n : ℝ) + 2) * θ) +
          2 * Real.sin θ * Real.sin (m * θ)) / D,
        (2 * m * Real.sin θ ^ 2 * Real.cos (m * θ) -
          2 * Real.sin θ * Real.cos θ * Real.sin (m * θ)) / D,
        (-2 * m * ((n : ℝ) + 2) * Real.sin θ ^ 2 * Real.cos θ +
          2 * Real.sin (m * θ) * Real.sin (((n : ℝ) + 2) * θ)) / D,
        (m * ((n : ℝ) + 1) * Real.sin θ ^ 2 -
          Real.sin (m * θ) * Real.sin (((n : ℝ) + 1) * θ)) / D] := (rfl)

private lemma cos_sin_from_exp {x : ℝ} {z : ℂ}
    (hp : Complex.exp (Complex.I * x) = z) (hm : Complex.exp (-Complex.I * x) = z⁻¹) :
    (Real.cos x : ℂ) = (z + z⁻¹) / 2 ∧ (Real.sin x : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨by rw [← hm, ← hp, exp_I_mul_real, exp_neg_I_mul_real]; ring, ?_⟩
  apply mul_left_cancel₀ h2i
  rw [mul_div_cancel₀ _ h2i, ← hm, ← hp, exp_I_mul_real, exp_neg_I_mul_real]; ring

/-- Algebraic verification that `twoConjCoeff n θ` solves `\eqref{system}` whenever
`twoConjDenom n θ ≠ 0`. -/
theorem twoConjCoeff_solves_system (n : ℕ) {θ : ℝ} (hD : twoConjDenom n θ ≠ 0) :
    (twoConjSystemMatrix n θ).mulVec (fun i ↦ (twoConjCoeff n θ i : ℂ)) =
      twoConjSystemRHS n θ := by
  set s : ℂ := Complex.exp (Complex.I * θ)
  set w : ℂ := Complex.exp (Complex.I * (((n : ℝ) + 3) * θ))
  have hs : s ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hD_c : (twoConjDenom n θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hsm : Complex.exp (-Complex.I * θ) = s⁻¹ :=
    eq_inv_of_mul_eq_one_left (by dsimp [s]; rw [← Complex.exp_add]; ring_nf; simp)
  have hwm : Complex.exp (-Complex.I * ((n + 3 : ℕ) : ℝ) * θ) = w⁻¹ :=
    eq_inv_of_mul_eq_one_left (by dsimp [w]; rw [← Complex.exp_add]; push_cast; ring_nf; simp)
  have hwm' : Complex.exp (-Complex.I * (((n : ℝ) + 3) * θ)) = w⁻¹ := by
    rw [← hwm]; congr 1; push_cast; ring
  have hwp : Complex.exp (Complex.I * ((n + 3 : ℕ) : ℝ) * θ) = w := by
    dsimp [w]; congr 1; push_cast; ring
  have hw1p : Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) = w * s⁻¹ ^ 2 := by
    rw [← hsm, ← Complex.exp_nat_mul, ← Complex.exp_add]; dsimp [w]; congr 1; push_cast; ring
  have hw1m : Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℝ) * θ) = w⁻¹ * s ^ 2 := by
    rw [← Complex.exp_nat_mul, ← hwm, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw2p : Complex.exp (Complex.I * ((n + 2 : ℕ) : ℝ) * θ) = w * s⁻¹ := by
    rw [← hsm, ← Complex.exp_add]; dsimp [w]; congr 1; push_cast; ring
  have hw2m : Complex.exp (-Complex.I * ((n + 2 : ℕ) : ℝ) * θ) = w⁻¹ * s := by
    rw [← hwm, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw4p : Complex.exp (Complex.I * ((n + 4 : ℕ) : ℝ) * θ) = w * s := by
    rw [← Complex.exp_add]; dsimp [s, w]; congr 1; push_cast; ring
  have hw4m : Complex.exp (-Complex.I * ((n + 4 : ℕ) : ℝ) * θ) = w⁻¹ * s⁻¹ := by
    rw [← hwm, ← hsm, ← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨hcos1, hsin1⟩ := cos_sin_from_exp (x := θ) (z := s) rfl hsm
  obtain ⟨hcos3, hsin3⟩ := cos_sin_from_exp (x := ((n : ℝ) + 3) * θ) (z := w)
    (by rw [← hwp]; congr 1; push_cast; ring)
    (by rw [← hwm']; congr 1; push_cast; ring)
  obtain ⟨hcos2, hsin2⟩ := cos_sin_from_exp (x := ((n : ℝ) + 2) * θ) (z := w * s⁻¹)
    (by rw [← hw2p]; congr 1; push_cast; ring)
    (by rw [mul_inv, inv_inv, ← hw2m]; congr 1; push_cast; ring)
  have hsin0 : (Real.sin (((n : ℝ) + 1) * θ) : ℂ) =
      (w * s⁻¹ ^ 2 - (w * s⁻¹ ^ 2)⁻¹) / (2 * Complex.I) :=
    (cos_sin_from_exp (x := ((n : ℝ) + 1) * θ) (z := w * s⁻¹ ^ 2)
      (by rw [← hw1p]; congr 1; push_cast; ring)
      (by rw [mul_inv, inv_pow, inv_inv, ← hw1m]; congr 1; push_cast; ring)).2
  have hs_eq : Complex.exp (Complex.I * (θ : ℂ)) = s := rfl
  rw [fin4_eq_iff]
  simp only [twoConjSystemMatrix, twoConjSystemRHS, twoConjCoeff_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, vec4_0, vec4_1, vec4_2, vec4_3,
    hs_eq, hsm, hwm, hwp, hw1p, hw1m, hw2p, hw2m, hw4p, hw4m]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    hcos1, hsin1, hcos3, hsin3, hcos2, hsin2, hsin0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (field_simp [hD_c, hs, hw, two_ne_zero, Complex.I_ne_zero]
     simp only [twoConjDenom_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
       Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, hsin1, hsin3]
     field_simp [hs, hw, two_ne_zero, Complex.I_ne_zero]
     ring_nf; simp; ring)

/-- At `θ = π / 2` and `Even n`, `twoConjCoeff n (Real.pi / 2) 1 = 0` (`S_n` drops degree). -/
theorem twoConjCoeff_one_eq_zero_of_pi_div_two {n : ℕ} (hn : Even n) :
    twoConjCoeff n (Real.pi / 2) 1 = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [twoConjCoeff_def]
  simp only [vec4_1, Real.cos_pi_div_two, mul_zero, zero_mul, sub_zero]
  have hcos : Real.cos ((((k + k : ℕ) : ℝ) + 3) * (Real.pi / 2)) = 0 := by
    have heq : (((k + k : ℕ) : ℝ) + 3) * (Real.pi / 2) =
        Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq, Real.cos_add_nat_mul_pi]; simp
  rw [hcos, mul_zero, zero_div]

private lemma periodic_sin_cos_two_ell_add {k l : ℕ} (hl : l ≠ 0) (m r : ℕ) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    let N : ℕ → ℝ := fun r ↦ ((0 + r * (2 * l) : ℕ) : ℝ)
    Real.sin ((N r + m) * θ) = Real.sin ((m : ℝ) * θ) ∧
      Real.cos ((N r + m) * θ) = Real.cos ((m : ℝ) * θ) := by
  intro θ N
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have heq : (N r + m) * θ = (m : ℝ) * θ + ((r * k : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [θ, N]; push_cast; field_simp [hl']; ring
  rw [heq]; exact ⟨Real.sin_add_nat_mul_two_pi _ _, Real.cos_add_nat_mul_two_pi _ _⟩

private lemma periodic_sin_cos_N {k l : ℕ} (hl : l ≠ 0) (n' m r : ℕ) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    let N : ℕ → ℝ := fun r ↦ ((n' + r * (2 * l) : ℕ) : ℝ)
    Real.sin ((N r + (m : ℝ)) * θ) = Real.sin (((n' + m : ℕ) : ℝ) * θ) ∧
      Real.cos ((N r + (m : ℝ)) * θ) = Real.cos (((n' + m : ℕ) : ℝ) * θ) := by
  intro θ N
  have h := periodic_sin_cos_two_ell_add (k := k) hl (n' + m) r
  refine ⟨?_, ?_⟩ <;> [convert h.1 using 2; convert h.2 using 2] <;> (dsimp [N]; push_cast; ring)

private lemma tendsto_nat_add_mul_two_ell (n' : ℕ) {l : ℕ} (hl : l ≠ 0) :
    Tendsto (fun r : ℕ ↦ ((n' + r * (2 * l) : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨R, hR⟩ := exists_nat_ge b
  refine ⟨R, fun r hr ↦ hR.trans ?_⟩
  have h1 : 1 ≤ 2 * l := by omega
  have h2 : R ≤ n' + r * (2 * l) :=
    le_trans hr (le_trans (Nat.le_mul_of_pos_right r h1) (Nat.le_add_left _ _))
  exact Nat.cast_le.mpr h2

private lemma rational_isBigO_zpow_neg_two {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    (fun r ↦ (a * N r + b) / (N r * ((N r + 3) ^ 2 * c - d))) =O[atTop]
      (fun r ↦ (N r) ^ (-2 : ℤ)) := by
  rw [isBigO_iff]; refine ⟨2 * (|a| + |b|) / c, ?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_ge_atTop (2 * |d| / c + 1))] with r hr1 hr2
  have hNr_pos : 0 < N r := by linarith
  have hd_le : |d| ≤ (c / 2) * N r ^ 2 := by
    have := (div_le_iff₀ hc).mp (by linarith : 2 * |d| / c ≤ N r); nlinarith [sq_nonneg (N r - 1)]
  have hden_ge : (c / 2) * N r ^ 2 ≤ (N r + 3) ^ 2 * c - d := by nlinarith [le_abs_self d]
  have hden_pos : 0 < (N r + 3) ^ 2 * c - d := by nlinarith [sq_pos_of_pos hNr_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hNr_pos,
    abs_of_pos hden_pos, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
    abs_inv, abs_pow, abs_of_pos hNr_pos]
  have hnum : |a * N r + b| ≤ (|a| + |b|) * N r :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hNr_pos]; nlinarith [abs_nonneg b])
  have hden_mul : N r * ((c / 2) * N r ^ 2) ≤ N r * ((N r + 3) ^ 2 * c - d) :=
    mul_le_mul_of_nonneg_left hden_ge hNr_pos.le
  calc |a * N r + b| / (N r * ((N r + 3) ^ 2 * c - d))
      ≤ ((|a| + |b|) * N r) / (N r * ((c / 2) * N r ^ 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_mul
    _ = 2 * (|a| + |b|) / c * (N r ^ 2)⁻¹ := by field_simp [hc.ne', hNr_pos.ne']

/-- Proposition 4.1 (`\label{PropAstys}`): coefficient asymptotics along `n = n' + r (2 l)`
for `θ = k π / l ∈ (0, π / 2]`. -/
theorem propAstys_coeffs {k l : ℕ} (hl : l ≠ 0)
    (hθ : ((k : ℝ) * Real.pi / (l : ℝ)) ∈ Set.Ioc 0 (Real.pi / 2)) (n' : ℕ) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    let N : ℕ → ℝ := fun r ↦ ((n' + r * (2 * l) : ℕ) : ℝ)
    ((fun r ↦ twoConjCoeff (n' + r * (2 * l)) θ 3 - (1 - 2 / N r)) =O[atTop]
        (fun r ↦ (N r) ^ (-2 : ℤ))) ∧
      ((fun r ↦ twoConjCoeff (n' + r * (2 * l)) θ 2 -
          (-2 * Real.cos θ + 2 * Real.cos θ / N r)) =O[atTop] (fun r ↦ (N r) ^ (-2 : ℤ))) ∧
      ((fun r ↦ twoConjCoeff (n' + r * (2 * l)) θ 1 -
          2 * Real.cos (((n' + 3 : ℕ) : ℝ) * θ) / N r) =O[atTop] (fun r ↦ (N r) ^ (-2 : ℤ))) ∧
      ((fun r ↦ twoConjCoeff (n' + r * (2 * l)) θ 0 -
          (-2 * Real.cos (((n' + 2 : ℕ) : ℝ) * θ) / N r)) =O[atTop]
        (fun r ↦ (N r) ^ (-2 : ℤ))) := by
  intro θ N
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hc_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
  have hN : Tendsto N atTop atTop := tendsto_nat_add_mul_two_ell n' hl
  set S₁ := Real.sin (((n' + 1 : ℕ) : ℝ) * θ)
  set S₂ := Real.sin (((n' + 2 : ℕ) : ℝ) * θ)
  set C₂ := Real.cos (((n' + 2 : ℕ) : ℝ) * θ)
  set S₃ := Real.sin (((n' + 3 : ℕ) : ℝ) * θ)
  set C₃ := Real.cos (((n' + 3 : ℕ) : ℝ) * θ)
  have hper1 : ∀ r, Real.sin ((N r + 1) * θ) = S₁ ∧
      Real.cos ((N r + 1) * θ) = Real.cos (((n' + 1 : ℕ) : ℝ) * θ) := fun r ↦ by
    simpa [θ, N, S₁] using periodic_sin_cos_N (k := k) hl n' 1 r
  have hper2 : ∀ r, Real.sin ((N r + 2) * θ) = S₂ ∧ Real.cos ((N r + 2) * θ) = C₂ := fun r ↦ by
    simpa [θ, N, S₂, C₂] using periodic_sin_cos_N (k := k) hl n' 2 r
  have hper3 : ∀ r, Real.sin ((N r + 3) * θ) = S₃ ∧ Real.cos ((N r + 3) * θ) = C₃ := fun r ↦ by
    simpa [θ, N, S₃, C₃] using periodic_sin_cos_N (k := k) hl n' 3 r
  have hden : ∀ r, twoConjDenom (n' + r * (2 * l)) θ =
      (N r + 3) ^ 2 * Real.sin θ ^ 2 - S₃ ^ 2 := fun r ↦ by rw [twoConjDenom_def, (hper3 r).1]
  have hden_ne : ∀ r, (N r + 3) ^ 2 * Real.sin θ ^ 2 - S₃ ^ 2 ≠ 0 := fun r ↦ by
    rw [← hden r]; exact (twoConjDenom_pos _ hθ).ne'
  have hNr_ev : ∀ᶠ r in atTop, N r ≠ 0 :=
    (hN.eventually (eventually_ge_atTop 1)).mono fun _ h ↦ by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (rational_isBigO_zpow_neg_two hN hc_pos (S₃ ^ 2)
      (6 * Real.sin θ ^ 2 - S₃ * S₁ + S₃ ^ 2)
      (18 * Real.sin θ ^ 2 - 2 * S₃ ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hNr_ev] with r hr
    rw [twoConjCoeff_def, vec4_3, hden r, (hper3 r).1, (hper1 r).1]
    set D := (N r + 3) ^ 2 * Real.sin θ ^ 2 - S₃ ^ 2
    have hD0 : D ≠ 0 := hden_ne r
    field_simp [hD0, hr]; dsimp [D, N]; push_cast; ring
  · refine (rational_isBigO_zpow_neg_two hN hc_pos (S₃ ^ 2)
      (-6 * Real.sin θ ^ 2 * Real.cos θ + 2 * S₃ * S₂ - 2 * Real.cos θ * S₃ ^ 2)
      (-18 * Real.sin θ ^ 2 * Real.cos θ + 2 * Real.cos θ * S₃ ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hNr_ev] with r hr
    rw [twoConjCoeff_def, vec4_2, hden r, (hper3 r).1, (hper2 r).1]
    set D := (N r + 3) ^ 2 * Real.sin θ ^ 2 - S₃ ^ 2
    have hD0 : D ≠ 0 := hden_ne r
    field_simp [hD0, hr]; dsimp [D, N]; push_cast; ring
  · refine (rational_isBigO_zpow_neg_two hN hc_pos (S₃ ^ 2)
      (-6 * Real.sin θ ^ 2 * C₃ - 2 * Real.sin θ * Real.cos θ * S₃)
      (-2 * C₃ * (9 * Real.sin θ ^ 2 - S₃ ^ 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hNr_ev] with r hr
    rw [twoConjCoeff_def, vec4_1, hden r, (hper3 r).1, (hper3 r).2]
    set D := (N r + 3) ^ 2 * Real.sin θ ^ 2 - S₃ ^ 2
    have hD0 : D ≠ 0 := hden_ne r
    field_simp [hD0, hr]; dsimp [D, N]; push_cast; ring
  · refine (rational_isBigO_zpow_neg_two hN hc_pos (S₃ ^ 2)
      (6 * Real.sin θ ^ 2 * C₂ + 2 * Real.sin θ * S₃)
      (2 * C₂ * (9 * Real.sin θ ^ 2 - S₃ ^ 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hNr_ev] with r hr
    rw [twoConjCoeff_def, vec4_0, hden r, (hper3 r).1, (hper2 r).2]
    set D := (N r + 3) ^ 2 * Real.sin θ ^ 2 - S₃ ^ 2
    have hD0 : D ≠ 0 := hden_ne r
    field_simp [hD0, hr]; dsimp [D, N]; push_cast; ring

/-- Ghost-charge location `s_n` (`L652–653`), the unique root of the degree-`1` electrostatic
partner `S_n(z) = z + (n+4)t_0/((n+3)t_1) + (n+2)t_2/((n+3)t_3) + 2 cos θ`. -/
def twoConjGhostRoot (n : ℕ) (θ : ℝ) : ℝ :=
  -(((n : ℝ) + 4) * twoConjCoeff n θ 0 / (((n : ℝ) + 3) * twoConjCoeff n θ 1) +
    ((n : ℝ) + 2) * twoConjCoeff n θ 2 / (((n : ℝ) + 3) * twoConjCoeff n θ 3) + 2 * Real.cos θ)

/-- Definitional unfolding of `twoConjGhostRoot`. -/
theorem twoConjGhostRoot_def (n : ℕ) (θ : ℝ) :
    twoConjGhostRoot n θ =
      -(((n : ℝ) + 4) * twoConjCoeff n θ 0 / (((n : ℝ) + 3) * twoConjCoeff n θ 1) +
        ((n : ℝ) + 2) * twoConjCoeff n θ 2 / (((n : ℝ) + 3) * twoConjCoeff n θ 3) +
        2 * Real.cos θ) := (rfl)

private lemma zpow_neg_two_isBigO_neg_one {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    (fun r ↦ (N r) ^ (-2 : ℤ)) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ)) := by
  rw [isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with r hr
  have hr_pos : 0 < N r := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zpow_neg, zpow_neg, zpow_one,
    show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, abs_inv, abs_inv, abs_pow,
    abs_of_pos hr_pos, one_mul, inv_le_inv₀ (pow_pos hr_pos 2) hr_pos]
  nlinarith

private lemma affine_quotient_isBigO {N u v : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {A B : ℝ} (hB : B ≠ 0) (α β : ℝ)
    (hu : (fun r ↦ u r - A) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ)))
    (hv : (fun r ↦ v r - B) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ))) :
    (fun r ↦ ((N r + α) * u r) / ((N r + β) * v r) - A / B) =O[atTop]
      (fun r ↦ (N r) ^ (-1 : ℤ)) := by
  have hN_inv : Tendsto (fun r ↦ (N r) ^ (-1 : ℤ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hN).congr fun r ↦ by simp [zpow_neg]
  have hv_lim : Tendsto v atTop (𝓝 B) := by
    simpa using (hv.trans_tendsto hN_inv).add (tendsto_const_nhds (x := B))
  have hv_lb : ∀ᶠ r in atTop, |B| / 2 ≤ |v r| := by
    filter_upwards [hv_lim.eventually (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hB)))] with
      r hr
    rw [Real.dist_eq] at hr; linarith [abs_sub_abs_le_abs_sub B (v r), abs_sub_comm B (v r)]
  obtain ⟨Mu, hMu⟩ := isBigO_iff.mp hu
  obtain ⟨Mv, hMv⟩ := isBigO_iff.mp hv
  rw [isBigO_iff]
  refine ⟨2 * (4 * |Mu| * |B| + 2 * |Mv| * |A| + 2 * |α - β| * |A * B|) / B ^ 2, ?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop (max 1 (max (|α| + 1) (2 * |β| + 1)))),
    hv_lb, hMu, hMv] with r hN_ge hlb h0 h1
  have hr1 : 1 ≤ N r := (le_max_left _ _).trans hN_ge
  have hra : |α| + 1 ≤ N r := (le_max_left _ _).trans ((le_max_right _ _).trans hN_ge)
  have hrb : 2 * |β| + 1 ≤ N r := (le_max_right _ _).trans ((le_max_right _ _).trans hN_ge)
  have hNr_pos : 0 < N r := by linarith
  have hB_pos : 0 < |B| := abs_pos.mpr hB
  have hv_ne : v r ≠ 0 := fun h ↦ by rw [h, abs_zero] at hlb; linarith
  have hNb_pos : 0 < N r + β := by linarith [neg_abs_le β]
  have hid : ((N r + α) * u r) / ((N r + β) * v r) - A / B =
      ((N r + α) * (u r - A) * B - (N r + β) * (v r - B) * A + (α - β) * (A * B)) /
        ((N r + β) * v r * B) := by field_simp [hNb_pos.ne', hv_ne, hB]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hid, abs_div, abs_mul, abs_mul,
    abs_of_pos hNb_pos, zpow_neg, zpow_one, abs_inv, abs_of_pos hNr_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zpow_neg, zpow_one,
    abs_inv, abs_of_pos hNr_pos] at h0 h1
  have hNa_le : |N r + α| ≤ 4 * (N r + β) := by
    have := (abs_add_le (N r) α).trans (by rw [abs_of_pos hNr_pos]); linarith [neg_abs_le β]
  have hNb_le : |N r + β| ≤ 2 * (N r + β) := by rw [abs_of_pos hNb_pos]; linarith
  have hge1 : 1 ≤ 2 * (N r + β) * (N r)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hNr_pos]; linarith [neg_abs_le β]
  have h0' : |u r - A| ≤ |Mu| * (N r)⁻¹ :=
    h0.trans (mul_le_mul_of_nonneg_right (le_abs_self Mu) (inv_nonneg.mpr hNr_pos.le))
  have h1' : |v r - B| ≤ |Mv| * (N r)⁻¹ :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self Mv) (inv_nonneg.mpr hNr_pos.le))
  have ha : |N r + α| * |u r - A| * |B| ≤ 4 * |Mu| * |B| * (N r + β) * (N r)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul hNa_le h0' (abs_nonneg _) (by positivity))
      (abs_nonneg B)
    linarith [show 4 * (N r + β) * (|Mu| * (N r)⁻¹) * |B| =
      4 * |Mu| * |B| * (N r + β) * (N r)⁻¹ by ring]
  have hb : |N r + β| * |v r - B| * |A| ≤ 2 * |Mv| * |A| * (N r + β) * (N r)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul hNb_le h1' (abs_nonneg _) (by positivity))
      (abs_nonneg A)
    linarith [show 2 * (N r + β) * (|Mv| * (N r)⁻¹) * |A| =
      2 * |Mv| * |A| * (N r + β) * (N r)⁻¹ by ring]
  have hc : |α - β| * |A * B| ≤ 2 * |α - β| * |A * B| * (N r + β) * (N r)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ |α - β| * |A * B|)
    linarith [show |α - β| * |A * B| * (2 * (N r + β) * (N r)⁻¹) =
      2 * |α - β| * |A * B| * (N r + β) * (N r)⁻¹ by ring]
  have hnum : |(N r + α) * (u r - A) * B - (N r + β) * (v r - B) * A + (α - β) * (A * B)| ≤
      (4 * |Mu| * |B| + 2 * |Mv| * |A| + 2 * |α - β| * |A * B|) * (N r + β) * (N r)⁻¹ := by
    have htri : |(N r + α) * (u r - A) * B - (N r + β) * (v r - B) * A + (α - β) * (A * B)| ≤
        |N r + α| * |u r - A| * |B| + |N r + β| * |v r - B| * |A| + |α - β| * |A * B| := by
      calc _ ≤ |(N r + α) * (u r - A) * B - (N r + β) * (v r - B) * A| +
            |(α - β) * (A * B)| := abs_add_le _ _
        _ ≤ |(N r + α) * (u r - A) * B| + |(N r + β) * (v r - B) * A| +
            |(α - β) * (A * B)| := add_le_add_left (abs_sub _ _) _
        _ = _ := by simp only [abs_mul]
    linarith
  have hden : (N r + β) * (B ^ 2 / 2) ≤ (N r + β) * |v r| * |B| := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlb hNb_pos.le) hB_pos.le
    linarith [show (N r + β) * (|B| / 2) * |B| = (N r + β) * (B ^ 2 / 2) by rw [← sq_abs B]; ring]
  calc |(N r + α) * (u r - A) * B - (N r + β) * (v r - B) * A + (α - β) * (A * B)| /
        ((N r + β) * |v r| * |B|)
      ≤ ((4 * |Mu| * |B| + 2 * |Mv| * |A| + 2 * |α - β| * |A * B|) * (N r + β) * (N r)⁻¹) /
        ((N r + β) * (B ^ 2 / 2)) := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * (4 * |Mu| * |B| + 2 * |Mv| * |A| + 2 * |α - β| * |A * B|) / B ^ 2 * (N r)⁻¹ := by
        field_simp [hNb_pos.ne', hB]

private lemma twoConj_scaled_01_isBigO {k l : ℕ} (hl : l ≠ 0)
    (hθ : ((k : ℝ) * Real.pi / (l : ℝ)) ∈ Set.Ioc 0 (Real.pi / 2)) (n' : ℕ) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    let N : ℕ → ℝ := fun r ↦ ((n' + r * (2 * l) : ℕ) : ℝ)
    ((fun r ↦ N r * twoConjCoeff (n' + r * (2 * l)) θ 0 -
        (-2 * Real.cos (((n' + 2 : ℕ) : ℝ) * θ))) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ))) ∧
      ((fun r ↦ N r * twoConjCoeff (n' + r * (2 * l)) θ 1 -
        2 * Real.cos (((n' + 3 : ℕ) : ℝ) * θ)) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ))) := by
  intro θ N
  obtain ⟨_, _, ht1, ht0⟩ := propAstys_coeffs hl hθ n'
  dsimp only at ht1 ht0
  have hN_pos : ∀ᶠ r in atTop, 1 ≤ N r :=
    (tendsto_nat_add_mul_two_ell n' hl).eventually (eventually_ge_atTop 1)
  refine ⟨((isBigO_refl N atTop).mul ht0).congr' ?_ ?_,
    ((isBigO_refl N atTop).mul ht1).congr' ?_ ?_⟩ <;>
    (filter_upwards [hN_pos] with r hr
     dsimp only [θ, N] at hr ⊢; have hr0 : ((n' + r * (2 * l) : ℕ) : ℝ) ≠ 0 := by linarith
     try rw [zpow_neg, zpow_one, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
     field_simp [hr0])

private lemma twoConj_23_isBigO {k l : ℕ} (hl : l ≠ 0)
    (hθ : ((k : ℝ) * Real.pi / (l : ℝ)) ∈ Set.Ioc 0 (Real.pi / 2)) (n' : ℕ) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    let N : ℕ → ℝ := fun r ↦ ((n' + r * (2 * l) : ℕ) : ℝ)
    ((fun r ↦ twoConjCoeff (n' + r * (2 * l)) θ 2 - (-2 * Real.cos θ)) =O[atTop]
        (fun r ↦ (N r) ^ (-1 : ℤ))) ∧
      ((fun r ↦ twoConjCoeff (n' + r * (2 * l)) θ 3 - 1) =O[atTop]
        (fun r ↦ (N r) ^ (-1 : ℤ))) := by
  intro θ N
  obtain ⟨ht3, ht2, _, _⟩ := propAstys_coeffs hl hθ n'
  dsimp only at ht3 ht2
  have hN := tendsto_nat_add_mul_two_ell n' hl
  have h2a : (fun r ↦ 2 * Real.cos θ / N r) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ)) := by
    rw [isBigO_iff]; refine ⟨2 * |Real.cos θ|, Eventually.of_forall fun r ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
      zpow_neg, zpow_one, abs_inv, div_eq_mul_inv]
  have h2b : (fun r ↦ -(2 / N r)) =O[atTop] (fun r ↦ (N r) ^ (-1 : ℤ)) := by
    rw [isBigO_iff]; refine ⟨2, Eventually.of_forall fun r ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos two_pos,
      zpow_neg, zpow_one, abs_inv, div_eq_mul_inv]
  refine ⟨((ht2.trans (zpow_neg_two_isBigO_neg_one hN)).add h2a).congr'
      (Eventually.of_forall fun r ↦ by dsimp only [θ, N]; ring) EventuallyEq.rfl,
    ((ht3.trans (zpow_neg_two_isBigO_neg_one hN)).add h2b).congr'
      (Eventually.of_forall fun r ↦ by dsimp only [θ, N]; ring) EventuallyEq.rfl⟩

/-- Proposition 4.1 (`\label{PropAstys}`), ghost-charge asymptotic when
`cos((n' + 3) θ) ≠ 0`: `s_{n' + r(2l)} - cos((n' + 2) θ) / cos((n' + 3) θ) = O(n^{-1})`. -/
theorem propAstys_ghostRoot_asymptotics {k l : ℕ} (hl : l ≠ 0)
    (hθ : ((k : ℝ) * Real.pi / (l : ℝ)) ∈ Set.Ioc 0 (Real.pi / 2)) (n' : ℕ)
    (hcos3 : Real.cos (((n' + 3 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (l : ℝ))) ≠ 0) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    let N : ℕ → ℝ := fun r ↦ ((n' + r * (2 * l) : ℕ) : ℝ)
    (fun r ↦ twoConjGhostRoot (n' + r * (2 * l)) θ -
        Real.cos (((n' + 2 : ℕ) : ℝ) * θ) / Real.cos (((n' + 3 : ℕ) : ℝ) * θ)) =O[atTop]
      (fun r ↦ (N r) ^ (-1 : ℤ)) := by
  intro θ N
  have hN := tendsto_nat_add_mul_two_ell n' hl
  obtain ⟨he0, he1⟩ := twoConj_scaled_01_isBigO hl hθ n'
  obtain ⟨hd2, hd3⟩ := twoConj_23_isBigO hl hθ n'
  have hpiece1 := affine_quotient_isBigO hN (mul_ne_zero two_ne_zero hcos3) 4 3 he0 he1
  have hpiece2 := affine_quotient_isBigO hN one_ne_zero 2 3 hd2 hd3
  have hconst :
      -(-2 * Real.cos (((n' + 2 : ℕ) : ℝ) * θ)) / (2 * Real.cos (((n' + 3 : ℕ) : ℝ) * θ)) =
      Real.cos (((n' + 2 : ℕ) : ℝ) * θ) / Real.cos (((n' + 3 : ℕ) : ℝ) * θ) := by
    field_simp [two_ne_zero, hcos3]
  refine (hpiece1.add hpiece2).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with r hr
  have hr0 : N r ≠ 0 := by linarith
  dsimp only [twoConjGhostRoot, θ, N] at hr0 ⊢
  rw [← hconst]; dsimp only [θ]
  set m := n' + r * (2 * l)
  have hcancel : ((m : ℝ) + 4) * ((m : ℝ) * twoConjCoeff m ((k : ℝ) * Real.pi / (l : ℝ)) 0) /
      (((m : ℝ) + 3) * ((m : ℝ) * twoConjCoeff m ((k : ℝ) * Real.pi / (l : ℝ)) 1)) =
      ((m : ℝ) + 4) * twoConjCoeff m ((k : ℝ) * Real.pi / (l : ℝ)) 0 /
        (((m : ℝ) + 3) * twoConjCoeff m ((k : ℝ) * Real.pi / (l : ℝ)) 1) := by
    calc _ = ((m : ℝ) * (((m : ℝ) + 4) * twoConjCoeff m ((k : ℝ) * Real.pi / (l : ℝ)) 0)) /
          ((m : ℝ) * (((m : ℝ) + 3) * twoConjCoeff m ((k : ℝ) * Real.pi / (l : ℝ)) 1)) := by ring
      _ = _ := mul_div_mul_left _ _ hr0
  rw [hcancel]; ring

/-- Proposition 4.1 (`\label{PropAstys}`), divergence of the ghost charge when
`cos((n' + 3) θ) = 0` and `cos θ ≠ 0`: `|s_{n' + r(2l)}| → ∞`. -/
theorem propAstys_ghostRoot_tendsto_atTop {k l : ℕ} (hl : l ≠ 0)
    (hθ : ((k : ℝ) * Real.pi / (l : ℝ)) ∈ Set.Ioc 0 (Real.pi / 2)) (n' : ℕ)
    (hcos3 : Real.cos (((n' + 3 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (l : ℝ))) = 0)
    (hcos : Real.cos ((k : ℝ) * Real.pi / (l : ℝ)) ≠ 0) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    Tendsto (fun r ↦ |twoConjGhostRoot (n' + r * (2 * l)) θ|) atTop atTop := by
  intro θ
  let N : ℕ → ℝ := fun r ↦ ((n' + r * (2 * l) : ℕ) : ℝ)
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hc_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
  have hN : Tendsto N atTop atTop := tendsto_nat_add_mul_two_ell n' hl
  set S₃ := Real.sin (((n' + 3 : ℕ) : ℝ) * θ)
  have hper3 (r : ℕ) : Real.sin ((N r + 3) * θ) = S₃ ∧
      Real.cos ((N r + 3) * θ) = Real.cos (((n' + 3 : ℕ) : ℝ) * θ) := by
    simpa [θ, N, S₃] using periodic_sin_cos_N (k := k) hl n' 3 r
  have hper2 (r : ℕ) : Real.sin ((N r + 2) * θ) = Real.sin (((n' + 2 : ℕ) : ℝ) * θ) ∧
      Real.cos ((N r + 2) * θ) = Real.cos (((n' + 2 : ℕ) : ℝ) * θ) := by
    simpa [θ, N] using periodic_sin_cos_N (k := k) hl n' 2 r
  have hS3_sq : S₃ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (((n' + 3 : ℕ) : ℝ) * θ); rw [hcos3] at this; linarith
  have hS3_ne : S₃ ≠ 0 := by intro h; rw [h] at hS3_sq; norm_num at hS3_sq
  have hC2 : Real.cos (((n' + 2 : ℕ) : ℝ) * θ) = S₃ * Real.sin θ := by
    have hsub : ((n' + 2 : ℕ) : ℝ) * θ = ((n' + 3 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [hsub, Real.cos_sub, hcos3]; ring
  obtain ⟨hd2, hd3⟩ := twoConj_23_isBigO hl hθ n'
  have hN_inv : Tendsto (fun r ↦ (N r) ^ (-1 : ℤ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hN).congr fun r ↦ by simp [zpow_neg]
  have hratio2_lim : Tendsto (fun r ↦
      ((N r) + 2) * twoConjCoeff (n' + r * (2 * l)) θ 2 /
        (((N r) + 3) * twoConjCoeff (n' + r * (2 * l)) θ 3) + 2 * Real.cos θ)
      atTop (𝓝 0) := by
    simpa [sub_neg_eq_add, div_one] using
      (affine_quotient_isBigO hN one_ne_zero 2 3 hd2 hd3).trans_tendsto hN_inv
  have hratio2_bound : ∀ᶠ r in atTop,
      |((N r) + 2) * twoConjCoeff (n' + r * (2 * l)) θ 2 /
        (((N r) + 3) * twoConjCoeff (n' + r * (2 * l)) θ 3) + 2 * Real.cos θ| ≤ 1 := by
    filter_upwards [hratio2_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with r hr
    rw [Real.dist_eq, sub_zero] at hr; exact hr.le
  rw [tendsto_atTop_atTop]; intro B
  have hcos_pos : 0 < |Real.cos θ| := abs_pos.mpr hcos
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hratio2_bound.and (hN.eventually (eventually_ge_atTop
    (max (2 / Real.sin θ ^ 2) (((max B 0 + 1) * |Real.cos θ| + 1) / Real.sin θ ^ 2)))))
  refine ⟨R, fun r hr ↦ ?_⟩
  obtain ⟨hr2_le, hNr_ge⟩ := hR r hr
  have hNr1 : 2 / Real.sin θ ^ 2 ≤ N r := (le_max_left _ _).trans hNr_ge
  have hNr2 : ((max B 0 + 1) * |Real.cos θ| + 1) / Real.sin θ ^ 2 ≤ N r :=
    (le_max_right _ _).trans hNr_ge
  have hNr_pos : 0 < N r := lt_of_lt_of_le (by positivity) hNr1
  have hden_eq : twoConjDenom (n' + r * (2 * l)) θ = (N r + 3) ^ 2 * Real.sin θ ^ 2 - 1 := by
    rw [twoConjDenom_def, (hper3 r).1, hS3_sq]
  have hden_pos : 0 < (N r + 3) ^ 2 * Real.sin θ ^ 2 - 1 := by
    rw [← hden_eq]; exact twoConjDenom_pos _ hθ
  have hfactor_pos : 0 < (N r + 3) * Real.sin θ ^ 2 - 1 := by
    have := (div_le_iff₀ hc_pos).mp hNr1; nlinarith
  have hratio1 : |((N r) + 4) * twoConjCoeff (n' + r * (2 * l)) θ 0 /
      (((N r) + 3) * twoConjCoeff (n' + r * (2 * l)) θ 1)| =
      (N r + 4) * ((N r + 3) * Real.sin θ ^ 2 - 1) / ((N r + 3) * |Real.cos θ|) := by
    rw [twoConjCoeff_def, vec4_0, vec4_1, hden_eq, (hper3 r).1, (hper3 r).2, (hper2 r).2,
      hcos3, hC2]
    have hn3 : N r + 3 ≠ 0 := by linarith
    have hsimp : ((N r + 4) * ((-2 * (N r + 3) * Real.sin θ ^ 2 * (S₃ * Real.sin θ) +
          2 * Real.sin θ * S₃) / ((N r + 3) ^ 2 * Real.sin θ ^ 2 - 1))) /
        ((N r + 3) * ((2 * (N r + 3) * Real.sin θ ^ 2 * 0 -
          2 * Real.sin θ * Real.cos θ * S₃) / ((N r + 3) ^ 2 * Real.sin θ ^ 2 - 1))) =
      ((N r + 4) * ((N r + 3) * Real.sin θ ^ 2 - 1)) / ((N r + 3) * Real.cos θ) := by
      field_simp [hden_pos.ne', hn3, hsin_pos.ne', hcos, hS3_ne]
      linear_combination (N r * Real.sin θ ^ 2 * (Real.cos θ)⁻¹ +
        3 * Real.sin θ ^ 2 * (Real.cos θ)⁻¹ - (Real.cos θ)⁻¹) * mul_inv_cancel₀ hS3_ne
    rw [hsimp, abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < N r + 4),
      abs_of_pos (by linarith : 0 < N r + 3), abs_of_pos hfactor_pos]
  have hratio1_lb : max B 0 + 1 ≤
      |((N r) + 4) * twoConjCoeff (n' + r * (2 * l)) θ 0 /
        (((N r) + 3) * twoConjCoeff (n' + r * (2 * l)) θ 1)| := by
    rw [hratio1, le_div_iff₀ (mul_pos (by linarith : 0 < N r + 3) hcos_pos)]
    have hmul := (div_le_iff₀ hc_pos).mp hNr2
    have h1 : (max B 0 + 1) * |Real.cos θ| ≤ (N r + 3) * Real.sin θ ^ 2 - 1 := by nlinarith
    nlinarith [le_max_right B 0]
  rw [twoConjGhostRoot_def, abs_neg]
  have htri := abs_sub_abs_le_abs_sub
    (((N r) + 4) * twoConjCoeff (n' + r * (2 * l)) θ 0 /
      (((N r) + 3) * twoConjCoeff (n' + r * (2 * l)) θ 1))
    (-(((N r) + 2) * twoConjCoeff (n' + r * (2 * l)) θ 2 /
      (((N r) + 3) * twoConjCoeff (n' + r * (2 * l)) θ 3) + 2 * Real.cos θ))
  rw [sub_neg_eq_add, abs_neg] at htri
  dsimp [N] at htri hratio1_lb hr2_le
  rw [← add_assoc] at htri; linarith [le_max_left B 0]

/-- Remark 4.2 (`L656`): the ghost-charge limit `cos((n' + 2) θ) / cos((n' + 3) θ)` is periodic
in `n'` with period `l` (half the `2 l` period of `t_0, t_1`). -/
theorem propAstys_period_ell {k l : ℕ} (hl : l ≠ 0) (n' : ℕ) :
    let θ := (k : ℝ) * Real.pi / (l : ℝ)
    Real.cos (((n' + l + 2 : ℕ) : ℝ) * θ) / Real.cos (((n' + l + 3 : ℕ) : ℝ) * θ) =
      Real.cos (((n' + 2 : ℕ) : ℝ) * θ) / Real.cos (((n' + 3 : ℕ) : ℝ) * θ) := by
  intro θ
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have h2 : ((n' + l + 2 : ℕ) : ℝ) * θ = ((n' + 2 : ℕ) : ℝ) * θ + (k : ℝ) * Real.pi := by
    dsimp [θ]; push_cast; field_simp [hl']; ring
  have h3 : ((n' + l + 3 : ℕ) : ℝ) * θ = ((n' + 3 : ℕ) : ℝ) * θ + (k : ℝ) * Real.pi := by
    dsimp [θ]; push_cast; field_simp [hl']; ring
  rw [h2, h3, Real.cos_add_nat_mul_pi, Real.cos_add_nat_mul_pi]
  field_simp [pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]

/-! ### Benchmark `θ = π / 3` (`L659`) -/

/-- Benchmark `θ = π / 3` (`L659`): ghost-charge limit is `1 / 2` for `n ≡ 0 mod 3`, `2` for
`n ≡ 1 mod 3`, and `-1` for `n ≡ 2 mod 3`. -/
theorem pi_div_three_ghostRoot_limits :
    (Real.cos (((0 + 2 : ℕ) : ℝ) * (Real.pi / 3)) /
        Real.cos (((0 + 3 : ℕ) : ℝ) * (Real.pi / 3)) = 1 / 2) ∧
      (Real.cos (((1 + 2 : ℕ) : ℝ) * (Real.pi / 3)) /
        Real.cos (((1 + 3 : ℕ) : ℝ) * (Real.pi / 3)) = 2) ∧
      (Real.cos (((2 + 2 : ℕ) : ℝ) * (Real.pi / 3)) /
        Real.cos (((2 + 3 : ℕ) : ℝ) * (Real.pi / 3)) = -1) := by
  have hc2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hc4 : Real.cos (4 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hc5 : Real.cos (5 * (Real.pi / 3)) = 1 / 2 := by
    rw [show 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have h3 : (((0 + 3 : ℕ) : ℝ) * (Real.pi / 3)) = Real.pi := by push_cast; ring
  have h2 : (((0 + 2 : ℕ) : ℝ) * (Real.pi / 3)) = 2 * (Real.pi / 3) := by push_cast; ring
  have h4 : (((1 + 3 : ℕ) : ℝ) * (Real.pi / 3)) = 4 * (Real.pi / 3) := by push_cast; ring
  have h5 : (((2 + 3 : ℕ) : ℝ) * (Real.pi / 3)) = 5 * (Real.pi / 3) := by push_cast; ring
  rw [h2, h3, h4, h5, hc2, Real.cos_pi, hc4, hc5]; norm_num

/-! ### Section 5: Conjecture 1 (`SpuriousZerosConjecture`) and Conditional Pairing -/

/-- Section 5, Conjecture 1 (`arXiv:2507.15488`, L698–703): bijective pairing `(ξ_{n,k}, s_{n,k})`
between spurious roots `ξ_{n,k}` of the OPUC `φ_n` inside `𝔻` and interior roots `s_{n,k}` of
the electrostatic partner `S_n` not accumulating on `∂𝔻`, with asymptotic separation
`ξ_{n,k} = s_{n,k} - s_{n,k} / n + o(1 / n)`. Formalized strictly as an open-conjecture `Prop`
predicate. -/
def SpuriousZerosConjecture (k_spur m_spur : ℕ → ℕ)
    (ξ : (n : ℕ) → Fin (k_spur n) → ℂ) (s : (n : ℕ) → Fin (m_spur n) → ℂ) : Prop :=
  ∃ N₀ : ℕ, ∃ e : ∀ n ≥ N₀, Fin (k_spur n) ≃ Fin (m_spur n),
    ∀ ε > 0, ∃ N₁ : ℕ, ∃ hN₁ : N₀ ≤ N₁, ∀ (n : ℕ) (hn : N₁ ≤ n) (i : Fin (k_spur n)),
      ‖(n : ℂ) * (ξ n i - (s n (e n (le_trans hN₁ hn) i) -
        s n (e n (le_trans hN₁ hn) i) / (n : ℂ)))‖ < ε

/-- Definitional unfolding of `SpuriousZerosConjecture`. -/
theorem spuriousZerosConjecture_def (k_spur m_spur : ℕ → ℕ)
    (ξ : (n : ℕ) → Fin (k_spur n) → ℂ) (s : (n : ℕ) → Fin (m_spur n) → ℂ) :
    SpuriousZerosConjecture k_spur m_spur ξ s ↔
      ∃ N₀ : ℕ, ∃ e : ∀ n ≥ N₀, Fin (k_spur n) ≃ Fin (m_spur n),
        ∀ ε > 0, ∃ N₁ : ℕ, ∃ hN₁ : N₀ ≤ N₁, ∀ (n : ℕ) (hn : N₁ ≤ n) (i : Fin (k_spur n)),
          ‖(n : ℂ) * (ξ n i - (s n (e n (le_trans hN₁ hn) i) -
            s n (e n (le_trans hN₁ hn) i) / (n : ℂ)))‖ < ε := Iff.rfl

/-- Conditional electrostatic derivation `\eqref{equilJgralSpur}` (`L704–710`): if `{z_{n,j}}`
satisfy `\eqref{equilJgral}` with external charges `(-(n + 1) - α + 1) / 2` at `0`, `α_l + 1 / 2`
at `a_l`, and `-1 / 2` at the partner roots `{s_{n,r}}` (`m ≥ 2`), and `z_{n,0}` remains bounded
away from `0` and `{a_l}` while the remaining Cauchy sums are `o(n)`, then
`-(n + 1) / (2 z_{n,0}) - 1 / (2 (z_{n,0} - s_{n,0})) = o(n)`. -/
theorem spurious_zero_partner_asymptotic_of_equil
    {m : ℕ} (hm : 2 ≤ m) (α : ℝ) (α_zeros : Fin m → ℝ) (a : Fin m → ℂ)
    (z : (n : ℕ) → Fin (n + 1) → ℂ) (s : (n : ℕ) → Fin (m - 1) → ℂ)
    (hequil : ∀ n : ℕ,
      IsElectrostaticEquilibrium (z n) (Fin.cons (0 : ℂ) (Fin.append a (s n)))
        (Fin.cons ((-(n + 1 : ℝ) - α + 1) / 2)
          (Fin.append (fun l ↦ α_zeros l + 1 / 2) (fun _ : Fin (m - 1) ↦ (-1 / 2 : ℝ)))))
    {δ : ℝ} (hδ : 0 < δ)
    (hbdd : ∀ n : ℕ, δ ≤ ‖z n 0‖ ∧ ∀ l : Fin m, δ ≤ ‖z n 0 - a l‖)
    (hcauchy_z : (fun n : ℕ ↦ ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (z n 0 - z n j)⁻¹)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hcauchy_s : (fun n : ℕ ↦ ∑ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (m - 1)),
      (-1 / 2 : ℂ) / (z n 0 - s n r)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) / (2 * z n 0) - 1 / (2 * (z n 0 - s n ⟨0, by omega⟩)))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let r₀ : Fin (m - 1) := ⟨0, by omega⟩
  have hpoint : ∀ n : ℕ,
      -((n + 1 : ℕ) : ℂ) / (2 * z n 0) - 1 / (2 * (z n 0 - s n r₀)) =
        -(∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (z n 0 - z n j)⁻¹) -
          (((-(α : ℂ) + 1) / 2) / z n 0) -
          (∑ l : Fin m, ((α_zeros l + 1 / 2 : ℝ) : ℂ) / (z n 0 - a l)) -
          (∑ r ∈ Finset.univ.erase r₀, (-1 / 2 : ℂ) / (z n 0 - s n r)) := by
    intro n
    have h0 := ((isElectrostaticEquilibrium_def _ _ _).mp (hequil n)).2.2 0
    rw [Fin.sum_univ_succ] at h0
    simp only [Fin.cons_zero, Fin.cons_succ, sub_zero, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] at h0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0
    have hsplit_0 : (((-(n + 1 : ℝ) - α + 1) / 2 : ℝ) : ℂ) / z n 0 =
        -((n + 1 : ℕ) : ℂ) / (2 * z n 0) + ((-(α : ℂ) + 1) / 2) / z n 0 := by push_cast; ring
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat] at hsplit_0 ⊢
    have hsplit_s : (-1 / 2 : ℂ) / (z n 0 - s n r₀) = -(1 / (2 * (z n 0 - s n r₀))) := by
      by_cases hz : z n 0 - s n r₀ = 0 <;> [simp [hz]; field_simp [hz]]
    rw [hsplit_0, hsplit_s] at h0; linear_combination h0
  have hO1_0 : (fun n : ℕ ↦ ((-(α : ℂ) + 1) / 2) / z n 0) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isBigO_iff]; refine ⟨‖(-(α : ℂ) + 1) / 2‖ / δ, Eventually.of_forall fun n ↦ ?_⟩
    rw [norm_div, norm_one, mul_one]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hbdd n).1
  have hO1_a : (fun n : ℕ ↦ ∑ l : Fin m, ((α_zeros l + 1 / 2 : ℝ) : ℂ) / (z n 0 - a l)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨(∑ l : Fin m, |α_zeros l + 1 / 2|) / δ, Eventually.of_forall fun n ↦ ?_⟩
    rw [norm_one, mul_one, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ ((hbdd n).2 l)
  have h1_o : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    isLittleO_const_left.mpr (Or.inr
      (tendsto_natCast_atTop_atTop.congr fun n ↦ (Real.norm_natCast n).symm))
  exact (((hcauchy_z.neg_left.sub (hO1_0.trans_isLittleO h1_o)).sub
    (hO1_a.trans_isLittleO h1_o)).sub hcauchy_s).congr'
    (Eventually.of_forall fun n ↦ (hpoint n).symm) EventuallyEq.rfl

/-- Two-zero specialization (`m = 2`) of `\eqref{equilJgralSpur}` (`\label{sect33}`, L565 &
L705–710), where `S_{n+1}` has a unique root `s_{n,0}`. -/
theorem spurious_zero_partner_asymptotic_two_zeros
    (α : ℝ) (α_zeros : Fin 2 → ℝ) (a : Fin 2 → ℂ)
    (z : (n : ℕ) → Fin (n + 1) → ℂ) (s : (n : ℕ) → Fin 1 → ℂ)
    (hequil : ∀ n : ℕ,
      IsElectrostaticEquilibrium (z n) (Fin.cons (0 : ℂ) (Fin.append a (s n)))
        (Fin.cons ((-(n + 1 : ℝ) - α + 1) / 2)
          (Fin.append (fun l ↦ α_zeros l + 1 / 2) (fun _ : Fin 1 ↦ (-1 / 2 : ℝ)))))
    {δ : ℝ} (hδ : 0 < δ)
    (hbdd : ∀ n : ℕ, δ ≤ ‖z n 0‖ ∧ ∀ l : Fin 2, δ ≤ ‖z n 0 - a l‖)
    (hcauchy_z : (fun n : ℕ ↦ ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (z n 0 - z n j)⁻¹)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) / (2 * z n 0) - 1 / (2 * (z n 0 - s n 0))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine spurious_zero_partner_asymptotic_of_equil (le_refl 2) α α_zeros a z s hequil hδ hbdd
    hcauchy_z ?_
  have herase : Finset.univ.erase (⟨0, by decide⟩ : Fin 1) = ∅ := by ext x; fin_cases x; simp
  simp

end Papers.arxiv_2507_15488
