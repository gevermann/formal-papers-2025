module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Trigonometric Phase-Space Polynomials, Darboux Poisson Bracket, and Homological Operator

This module formalizes the algebra of trigonometric phase-space polynomials in six canonical
complexified coordinates `(q₁, q₂, q₃, p₁, p₂, p₃)` with coefficients in `LaurentPolynomial ℂ`,
together with the formal true-anomaly derivation `∂_f`, the canonical Darboux Poisson bracket, and
the synchronous `1:1` resonant homological derivation `{·, H₀^{(res)}} + ∂_f` from Celletti,
Lhotka, and Pucacco (`arXiv:2510.21937v1`), under standard Lean axioms.

## Main declarations

- `TrigPhasePoly`, `cosF`, `sinF`, `cosF_sq_add_sinF_sq`: trigonometric polynomials over six
  complexified phase-space variables and Fourier generators `cos f`, `sin f`.
- `pderivAngle`, `pderivAnglePoly`, `pderiv_pderivAnglePoly`: formal true-anomaly derivation `∂_f`
  on `LaurentPolynomial ℂ` and its coefficientwise extension to `TrigPhasePoly`.
- `trigPoisson`, `trigPoisson_skew`, `trigPoisson_jacobi`, `trigPoisson_right_leibniz_bracket`,
  `pderivAnglePoly_trigPoisson`, `totalDegree_trigPoisson_le`: canonical Darboux Poisson bracket,
  Jacobi identity, derivation compatibility with `∂_f`, and polynomial degree bound.
- `H0Res`, `homologicalOp`, `homEig`, `homologicalOp_monomial_C_T`, `homologicalOp_C_T_monomial`,
  `totalDegree_homologicalOp_le`: synchronous `1:1` resonant quadratic Hamiltonian `H₀^{(res)}`
  and diagonal Fourier-monomial action of `{·, H₀^{(res)}} + ∂_f`.

## Source correspondence

- Section 2.4 (`\label{H0D}`, `E_HALO_v15_C.tex`, lines 533–540) and Section 2.5
  (`\label{normf}`, Proposition `\label{pro:cm}`, lines 555–601): `TrigPhasePoly`, `trigPoisson`,
  `H0Res`, `homologicalOp`, `homEig`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21937

noncomputable section

open MvPolynomial

/-! ### 1. Trigonometric phase-space polynomials and angle derivation -/

/-- Trigonometric polynomials in six canonical complexified phase-space variables
`(q₁, q₂, q₃, p₁, p₂, p₃)` (`0 ↦ q₁`, `1 ↦ q₂`, `2 ↦ q₃`, `3 ↦ p₁`, `4 ↦ p₂`, `5 ↦ p₃`) with
coefficients in `LaurentPolynomial ℂ` (finite Fourier series in `e^{± i f}`). -/
abbrev TrigPhasePoly := MvPolynomial (Fin 6) (LaurentPolynomial ℂ)

/-- Trigonometric cosine `cos f = (e^{if} + e^{-if}) / 2` in `LaurentPolynomial ℂ`. -/
def cosF : LaurentPolynomial ℂ :=
  (1 / 2 : ℂ) • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

/-- Definitional unfolding of `cosF`. -/
theorem cosF_def :
    cosF = (1 / 2 : ℂ) • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by rfl

/-- Trigonometric sine `sin f = (e^{if} - e^{-if}) / (2i)` in `LaurentPolynomial ℂ`. -/
def sinF : LaurentPolynomial ℂ :=
  (1 / (2 * Complex.I) : ℂ) • (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

/-- Definitional unfolding of `sinF`. -/
theorem sinF_def :
    sinF = (1 / (2 * Complex.I) : ℂ) • (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
  rfl

/-- Pythagorean identity `cosF ^ 2 + sinF ^ 2 = 1` in `LaurentPolynomial ℂ`. -/
theorem cosF_sq_add_sinF_sq : cosF ^ 2 + sinF ^ 2 = 1 := by
  rw [cosF_def, sinF_def]
  simp only [LaurentPolynomial.smul_eq_C_mul]
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hc1 : (LaurentPolynomial.C (1 / 2 : ℂ)) ^ 2 = LaurentPolynomial.C (1 / 4 : ℂ) := by
    rw [← map_pow]; norm_num
  have hc2 : (LaurentPolynomial.C (1 / (2 * Complex.I))) ^ 2 =
      -LaurentPolynomial.C (1 / 4 : ℂ) := by
    rw [← map_pow, ← map_neg]; congr 1
    field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
  have hc4 : (4 : LaurentPolynomial ℂ) * LaurentPolynomial.C (1 / 4 : ℂ) = 1 := by
    rw [← map_ofNat LaurentPolynomial.C 4, ← map_mul]; norm_num
  calc
    (LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) ^ 2 +
        (LaurentPolynomial.C (1 / (2 * Complex.I)) *
          (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) ^ 2
      = (LaurentPolynomial.C (1 / 2 : ℂ)) ^ 2 *
          (LaurentPolynomial.T 1 ^ 2 + 2 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
            LaurentPolynomial.T (-1) ^ 2) +
        (LaurentPolynomial.C (1 / (2 * Complex.I))) ^ 2 *
          (LaurentPolynomial.T 1 ^ 2 - 2 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) +
            LaurentPolynomial.T (-1) ^ 2) := by ring
    _ = 4 * LaurentPolynomial.C (1 / 4 : ℂ) := by rw [hc1, hc2, h1]; ring
    _ = 1 := hc4

/-- The formal angle derivation `∂_f` on `LaurentPolynomial ℂ`, sending `e^{i m f} = T m` to
`i m e^{i m f}`. -/
def pderivAngle : Derivation ℂ (LaurentPolynomial ℂ) (LaurentPolynomial ℂ) :=
  (LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1) • LaurentPolynomial.derivative' ℂ

/-- Definitional unfolding of `pderivAngle`. -/
theorem pderivAngle_def :
    pderivAngle =
      (LaurentPolynomial.C Complex.I * LaurentPolynomial.T 1) •
        LaurentPolynomial.derivative' ℂ := by rfl

/-- Action of `pderivAngle` on a Laurent monomial `C a * T m`. -/
theorem pderivAngle_C_mul_T (a : ℂ) (m : ℤ) :
    pderivAngle (LaurentPolynomial.C a * LaurentPolynomial.T m) =
      LaurentPolynomial.C (a * ((m : ℂ) * Complex.I)) * LaurentPolynomial.T m := by
  rw [pderivAngle_def, smul_apply, smul_eq_mul, LaurentPolynomial.derivative'_apply,
    LaurentPolynomial.derivative_C_mul_T]
  rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T 1), LaurentPolynomial.T_mul, mul_assoc,
    ← LaurentPolynomial.T_add, show (1 + (m - 1) : ℤ) = m by omega, ← mul_assoc,
    ← map_mul, mul_comm Complex.I (a * (m : ℂ)), mul_assoc]

/-- Action of `pderivAngle` on `T m`. -/
@[simp]
theorem pderivAngle_T (m : ℤ) :
    pderivAngle (LaurentPolynomial.T m) =
      LaurentPolynomial.C ((m : ℂ) * Complex.I) * LaurentPolynomial.T m := by
  simpa using pderivAngle_C_mul_T 1 m

/-- `pderivAngle` annihilates constant Laurent polynomials. -/
@[simp]
theorem pderivAngle_C (a : ℂ) : pderivAngle (LaurentPolynomial.C a) = 0 := by
  simpa using pderivAngle_C_mul_T a 0

/-- `pderivAngle cosF = -sinF`. -/
@[simp]
theorem pderivAngle_cosF : pderivAngle cosF = -sinF := by
  rw [cosF_def, sinF_def]
  simp only [LaurentPolynomial.smul_eq_C_mul, mul_add, mul_sub, map_add, pderivAngle_C_mul_T]
  have h1 : (1 / 2 : ℂ) * (((1 : ℤ) : ℂ) * Complex.I) = -(1 / (2 * Complex.I)) := by
    push_cast; field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
  have h2 : (1 / 2 : ℂ) * (((-1 : ℤ) : ℂ) * Complex.I) = 1 / (2 * Complex.I) := by
    push_cast; field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
  rw [h1, h2, map_neg]; ring

/-- `pderivAngle sinF = cosF`. -/
@[simp]
theorem pderivAngle_sinF : pderivAngle sinF = cosF := by
  rw [sinF_def, cosF_def]
  simp only [LaurentPolynomial.smul_eq_C_mul, mul_add, mul_sub, map_sub, pderivAngle_C_mul_T]
  have h1 : (1 / (2 * Complex.I) : ℂ) * (((1 : ℤ) : ℂ) * Complex.I) = 1 / 2 := by
    push_cast; field_simp [Complex.I_ne_zero]
  have h2 : (1 / (2 * Complex.I) : ℂ) * (((-1 : ℤ) : ℂ) * Complex.I) = -(1 / 2) := by
    push_cast; field_simp [Complex.I_ne_zero]
  rw [h1, h2, map_neg]; ring

/-- Coefficient formula `(pderivAngle f).coeff m = (m : ℂ) * Complex.I * f.coeff m`. -/
@[simp]
theorem coeff_pderivAngle (f : LaurentPolynomial ℂ) (m : ℤ) :
    (pderivAngle f).coeff m = (m : ℂ) * Complex.I * f.coeff m := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]; ring
  | C_mul_T n a =>
    rw [pderivAngle_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

/-- A Laurent polynomial is annihilated by `pderivAngle` iff all nonzero modes vanish. -/
theorem pderivAngle_eq_zero_iff (f : LaurentPolynomial ℂ) :
    pderivAngle f = 0 ↔ ∀ m : ℤ, m ≠ 0 → f.coeff m = 0 := by
  rw [LaurentPolynomial.ext_iff]
  refine ⟨fun h m hm ↦ ?_, fun h m ↦ ?_⟩
  · have hm' := h m
    rw [coeff_pderivAngle, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_eq_zero] at hm'
    exact hm'.resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)
  · rw [coeff_pderivAngle, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp [h m hm0]

private def pderivAnglePolyLM : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    (Finsupp.mapRange.linearMap pderivAngle.toLinearMap) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private lemma coeff_pderivAnglePolyLM (F : TrigPhasePoly) (α : Fin 6 →₀ ℕ) :
    (pderivAnglePolyLM F).coeff α = pderivAngle (F.coeff α) := by
  simp [pderivAnglePolyLM, AddMonoidAlgebra.coeffLinearEquiv]; rfl

private lemma pderivAnglePolyLM_monomial (α : Fin 6 →₀ ℕ) (a : LaurentPolynomial ℂ) :
    pderivAnglePolyLM (monomial α a) = monomial α (pderivAngle a) := by
  classical
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  rw [coeff_pderivAnglePolyLM, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- Extension of `pderivAngle` coefficientwise to `TrigPhasePoly` as a `ℂ`-derivation commuting
with all canonical phase-space partial derivatives. -/
def pderivAnglePoly : Derivation ℂ TrigPhasePoly TrigPhasePoly where
  toLinearMap := pderivAnglePolyLM
  map_one_eq_zero' := by
    rw [← C_1, ← monomial_zero', pderivAnglePolyLM_monomial, pderivAngle.map_one_eq_zero,
      monomial_zero]
  leibniz' F G := by
    induction F using MvPolynomial.induction_on' with
    | add F₁ F₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, smul_add, add_smul]; abel
    | monomial α a =>
      induction G using MvPolynomial.induction_on' with
      | add G₁ G₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add, add_smul]; abel
      | monomial β b =>
        simp only [monomial_mul_monomial, pderivAnglePolyLM_monomial, Derivation.leibniz,
          smul_eq_mul, map_add]
        rw [add_comm β α]

/-- Definitional characterization of `pderivAnglePoly` via its coefficients. -/
theorem pderivAnglePoly_def (F : TrigPhasePoly) (α : Fin 6 →₀ ℕ) :
    (pderivAnglePoly F).coeff α = pderivAngle (F.coeff α) :=
  coeff_pderivAnglePolyLM F α

/-- Coefficient formula `(pderivAnglePoly F).coeff α = pderivAngle (F.coeff α)`. -/
@[simp]
theorem coeff_pderivAnglePoly (F : TrigPhasePoly) (α : Fin 6 →₀ ℕ) :
    (pderivAnglePoly F).coeff α = pderivAngle (F.coeff α) :=
  coeff_pderivAnglePolyLM F α

/-- Action of `pderivAnglePoly` on a monomial `monomial α a`. -/
@[simp]
theorem pderivAnglePoly_monomial (α : Fin 6 →₀ ℕ) (a : LaurentPolynomial ℂ) :
    pderivAnglePoly (monomial α a) = monomial α (pderivAngle a) :=
  pderivAnglePolyLM_monomial α a

/-- Action of `pderivAnglePoly` on a constant polynomial `C a`. -/
@[simp]
theorem pderivAnglePoly_C (a : LaurentPolynomial ℂ) :
    pderivAnglePoly (C a) = C (pderivAngle a) :=
  pderivAnglePoly_monomial 0 a

/-- `pderivAnglePoly` annihilates coordinate and momentum variables `X i`. -/
@[simp]
theorem pderivAnglePoly_X (i : Fin 6) : pderivAnglePoly (X i) = 0 := by
  rw [X, pderivAnglePoly_monomial, pderivAngle.map_one_eq_zero, monomial_zero]

/-- Action of `pderivAnglePoly` on the Fourier-monomial basis `C (T m) * monomial α 1`. -/
theorem pderivAnglePoly_C_T_monomial (m : ℤ) (α : Fin 6 →₀ ℕ) :
    pderivAnglePoly (C (LaurentPolynomial.T m) * monomial α 1) =
      C (((m : ℂ) * Complex.I) • LaurentPolynomial.T m) * monomial α 1 := by
  rw [C_mul_monomial, mul_one, pderivAnglePoly_monomial, pderivAngle_T,
    LaurentPolynomial.smul_eq_C_mul, C_mul_monomial, mul_one]

/-- `pderivAnglePoly` commutes with all partial derivatives `pderiv i`. -/
theorem pderiv_pderivAnglePoly (i : Fin 6) (F : TrigPhasePoly) :
    pderiv i (pderivAnglePoly F) = pderivAnglePoly (pderiv i F) := by
  refine MvPolynomial.ext _ _ fun α ↦ ?_
  rw [coeff_pderiv, coeff_pderivAnglePoly, coeff_pderivAnglePoly, coeff_pderiv,
    ← Nat.cast_add_one, Derivation.leibniz, pderivAngle.map_natCast, smul_zero,
    zero_add, smul_eq_mul, mul_comm]

/-- Support inclusion `(pderivAnglePoly F).support ⊆ F.support`. -/
theorem support_pderivAnglePoly_subset (F : TrigPhasePoly) :
    (pderivAnglePoly F).support ⊆ F.support := by
  intro α hα
  rw [mem_support_iff, coeff_pderivAnglePoly] at hα
  rw [mem_support_iff]
  intro h0
  exact hα (by rw [h0, map_zero])

/-- `pderivAnglePoly` does not increase total polynomial degree. -/
theorem totalDegree_pderivAnglePoly_le (F : TrigPhasePoly) :
    (pderivAnglePoly F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_pderivAnglePoly_subset F)

/-- Negating a `TrigPhasePoly` does not increase its total polynomial degree. -/
theorem totalDegree_trigPhasePoly_neg_le (F : TrigPhasePoly) :
    (-F).totalDegree ≤ F.totalDegree := by
  refine totalDegree_le_of_support_subset fun α hα ↦ ?_
  rw [mem_support_iff] at hα ⊢
  rwa [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hα

private lemma totalDegree_sub_le (F G : TrigPhasePoly) :
    (F - G).totalDegree ≤ max F.totalDegree G.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add F (-G)).trans (max_le_max le_rfl (totalDegree_trigPhasePoly_neg_le G))

/-! ### 2. Canonical Darboux Poisson bracket and homological operator -/

/-- The canonical Darboux Poisson bracket on `TrigPhasePoly` in the `(q, p)` variables:
`∑ j : Fin 3, (∂_{q_j} F * ∂_{p_j} G - ∂_{p_j} F * ∂_{q_j} G)`. -/
def trigPoisson : TrigPhasePoly →ₗ[ℂ] TrigPhasePoly →ₗ[ℂ] TrigPhasePoly where
  toFun F :=
    { toFun := fun G ↦
        ∑ j : Fin 3,
          (pderiv ⟨j.val, by omega⟩ F * pderiv ⟨j.val + 3, by omega⟩ G -
            pderiv ⟨j.val + 3, by omega⟩ F * pderiv ⟨j.val, by omega⟩ G)
      map_add' G₁ G₂ := by
        simp only [map_add, mul_add, add_sub_add_comm, Finset.sum_add_distrib]
      map_smul' c G := by
        have hp : ∀ (i : Fin 6) (H : TrigPhasePoly), pderiv i (c • H) = c • pderiv i H :=
          fun i H ↦ (pderiv i).toLinearMap.map_smul_of_tower c H
        simp_rw [hp, mul_smul_comm, ← smul_sub, ← Finset.smul_sum, RingHom.id_apply] }
  map_add' F₁ F₂ := LinearMap.ext fun G ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul, add_sub_add_comm,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c F := LinearMap.ext fun G ↦ by
    have hp : ∀ (i : Fin 6) (H : TrigPhasePoly), pderiv i (c • H) = c • pderiv i H :=
      fun i H ↦ (pderiv i).toLinearMap.map_smul_of_tower c H
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    simp_rw [hp, smul_mul_assoc, ← smul_sub, ← Finset.smul_sum]

/-- Evaluation formula for `trigPoisson`. -/
theorem trigPoisson_def (F G : TrigPhasePoly) :
    trigPoisson F G =
      ∑ j : Fin 3,
        (pderiv ⟨j.val, by omega⟩ F * pderiv ⟨j.val + 3, by omega⟩ G -
          pderiv ⟨j.val + 3, by omega⟩ F * pderiv ⟨j.val, by omega⟩ G) := by rfl

/-- `trigPoisson` vanishes on constants `C a` in the left slot. -/
@[simp]
theorem trigPoisson_C_left (a : LaurentPolynomial ℂ) (G : TrigPhasePoly) :
    trigPoisson (C a) G = 0 := by
  simp [trigPoisson_def]

/-- `trigPoisson` vanishes on constants `C a` in the right slot. -/
@[simp]
theorem trigPoisson_C_right (F : TrigPhasePoly) (a : LaurentPolynomial ℂ) :
    trigPoisson F (C a) = 0 := by
  simp [trigPoisson_def]

/-- `(LaurentPolynomial ℂ)`-linearity of `trigPoisson` in the left slot. -/
theorem trigPoisson_C_mul_left (a : LaurentPolynomial ℂ) (F G : TrigPhasePoly) :
    trigPoisson (C a * F) G = C a * trigPoisson F G := by
  simp only [trigPoisson_def, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `(LaurentPolynomial ℂ)`-linearity of `trigPoisson` in the right slot. -/
theorem trigPoisson_C_mul_right (a : LaurentPolynomial ℂ) (F G : TrigPhasePoly) :
    trigPoisson F (C a * G) = C a * trigPoisson F G := by
  simp only [trigPoisson_def, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Skew-symmetry `trigPoisson F G = -trigPoisson G F`. -/
theorem trigPoisson_skew (F G : TrigPhasePoly) : trigPoisson F G = -trigPoisson G F := by
  simp only [trigPoisson_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Alternating diagonal `trigPoisson F F = 0`. -/
@[simp]
theorem trigPoisson_self (F : TrigPhasePoly) : trigPoisson F F = 0 := by
  simp only [trigPoisson_def]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Right Leibniz rule `trigPoisson F (G * H) = trigPoisson F G * H + G * trigPoisson F H`. -/
theorem trigPoisson_mul_right (F G H : TrigPhasePoly) :
    trigPoisson F (G * H) = trigPoisson F G * H + G * trigPoisson F H := by
  simp only [trigPoisson_def, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left Leibniz rule `trigPoisson (F * G) H = trigPoisson F H * G + F * trigPoisson G H`. -/
theorem trigPoisson_mul_left (F G H : TrigPhasePoly) :
    trigPoisson (F * G) H = trigPoisson F H * G + F * trigPoisson G H := by
  rw [trigPoisson_skew (F * G) H, trigPoisson_mul_right, trigPoisson_skew H F,
    trigPoisson_skew H G]
  ring

/-- Bracket of coordinate variables `X i` and `X j`. -/
theorem trigPoisson_X_X (i j : Fin 6) :
    trigPoisson (X i) (X j) =
      ∑ k : Fin 3,
        (pderiv ⟨k.val, by omega⟩ (X i : TrigPhasePoly) *
            pderiv ⟨k.val + 3, by omega⟩ (X j) -
          pderiv ⟨k.val + 3, by omega⟩ (X i) *
            pderiv ⟨k.val, by omega⟩ (X j)) :=
  trigPoisson_def (X i) (X j)

/-- Left coordinate bracket `{q_k, G} = ∂_{p_k} G` for `k : Fin 3`. -/
@[simp]
theorem trigPoisson_X_q_left (k : Fin 3) (G : TrigPhasePoly) :
    trigPoisson (X ⟨k.val, by omega⟩) G = pderiv ⟨k.val + 3, by omega⟩ G := by
  classical
  rw [trigPoisson_def]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · have h1 : (⟨k.val, by omega⟩ : Fin 6) ≠ ⟨j.val, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; exact hj (Fin.ext h.symm)
    have h2 : (⟨k.val, by omega⟩ : Fin 6) ≠ ⟨j.val + 3, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    simp [pderiv_X_of_ne h1, pderiv_X_of_ne h2]
  · have h2 : (⟨k.val, by omega⟩ : Fin 6) ≠ ⟨k.val + 3, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    simp [pderiv_X_of_ne h2]

/-- Left momentum bracket `{p_k, G} = -∂_{q_k} G` for `k : Fin 3`. -/
@[simp]
theorem trigPoisson_X_p_left (k : Fin 3) (G : TrigPhasePoly) :
    trigPoisson (X ⟨k.val + 3, by omega⟩) G = -pderiv ⟨k.val, by omega⟩ G := by
  classical
  rw [trigPoisson_def]
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · have h1 : (⟨k.val + 3, by omega⟩ : Fin 6) ≠ ⟨j.val, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    have h2 : (⟨k.val + 3, by omega⟩ : Fin 6) ≠ ⟨j.val + 3, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; exact hj (Fin.ext (by omega))
    simp [pderiv_X_of_ne h1, pderiv_X_of_ne h2]
  · have h1 : (⟨k.val + 3, by omega⟩ : Fin 6) ≠ ⟨k.val, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    simp [pderiv_X_of_ne h1]

private noncomputable def jacobiDer (G H : TrigPhasePoly) :
    Derivation (LaurentPolynomial ℂ) TrigPhasePoly TrigPhasePoly :=
  Derivation.mk'
    { toFun := fun F ↦
        trigPoisson F (trigPoisson G H) + trigPoisson G (trigPoisson H F) +
          trigPoisson H (trigPoisson F G)
      map_add' F₁ F₂ := by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' a F := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, trigPoisson_C_mul_left,
          trigPoisson_C_mul_right, RingHom.id_apply]; ring }
    fun F₁ F₂ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, trigPoisson_mul_left,
        trigPoisson_mul_right, map_add]
      rw [trigPoisson_skew H F₁, trigPoisson_skew H F₂, trigPoisson_skew G F₁,
        trigPoisson_skew G F₂]
      ring

private lemma jacobiDer_apply (G H F : TrigPhasePoly) :
    jacobiDer G H F =
      trigPoisson F (trigPoisson G H) + trigPoisson G (trigPoisson H F) +
        trigPoisson H (trigPoisson F G) := rfl

/-- Jacobi identity for `trigPoisson`. -/
theorem trigPoisson_jacobi (F G H : TrigPhasePoly) :
    trigPoisson F (trigPoisson G H) + trigPoisson G (trigPoisson H F) +
      trigPoisson H (trigPoisson F G) = 0 := by
  have hcyc : ∀ u v w : TrigPhasePoly, jacobiDer v w u = jacobiDer w u v := fun u v w ↦ by
    simp only [jacobiDer_apply]; abel
  have h0 : ∀ i j k : Fin 6, jacobiDer (X j) (X k) (X i) = 0 := fun i j k ↦ by
    have hc : ∀ a b : Fin 6, ∃ c : LaurentPolynomial ℂ, trigPoisson (X a) (X b) = C c := by
      intro a b
      by_cases ha : a.val < 3
      · have hk := trigPoisson_X_q_left ⟨a.val, ha⟩ (X b)
        refine ⟨if b = ⟨a.val + 3, by omega⟩ then 1 else 0, ?_⟩
        simpa [pderiv_X, Pi.single_apply, apply_ite C] using hk
      · have hk := trigPoisson_X_p_left ⟨a.val - 3, by omega⟩ (X b)
        have ha' : (⟨a.val - 3 + 3, by omega⟩ : Fin 6) = a := Fin.ext (by dsimp; omega)
        rw [ha'] at hk
        refine ⟨-(if b = ⟨a.val - 3, by omega⟩ then 1 else 0), ?_⟩
        simpa [pderiv_X, Pi.single_apply, apply_ite C] using hk
    rcases hc j k with ⟨c₁, h₁⟩
    rcases hc k i with ⟨c₂, h₂⟩
    rcases hc i j with ⟨c₃, h₃⟩
    rw [jacobiDer_apply, h₁, h₂, h₃, trigPoisson_C_right, trigPoisson_C_right,
      trigPoisson_C_right, add_zero, add_zero]
  have h1 : ∀ (i j : Fin 6) (w : TrigPhasePoly), jacobiDer (X i) (X j) w = 0 := fun i j w ↦
    Derivation.congr_fun (derivation_ext (D₁ := jacobiDer (X i) (X j)) (D₂ := 0) fun k ↦ by
      simpa [hcyc (X k) (X i) (X j)] using h0 k i j) w
  have h2 : ∀ (i : Fin 6) (v w : TrigPhasePoly), jacobiDer w (X i) v = 0 := fun i v w ↦
    Derivation.congr_fun (derivation_ext (D₁ := jacobiDer w (X i)) (D₂ := 0) fun j ↦ by
      simpa [hcyc (X j) w (X i)] using h1 i j w) v
  have h3 : jacobiDer G H F = 0 :=
    Derivation.congr_fun (derivation_ext (D₁ := jacobiDer G H) (D₂ := 0) fun i ↦ by
      simpa [hcyc (X i) G H] using h2 i G H) F
  simpa [jacobiDer_apply] using h3

/-- Adjoint derivation form of the Jacobi identity:
`{F, {G, H}} = {{F, G}, H} + {G, {F, H}}`. -/
theorem trigPoisson_leibniz_bracket (F G H : TrigPhasePoly) :
    trigPoisson F (trigPoisson G H) =
      trigPoisson (trigPoisson F G) H + trigPoisson G (trigPoisson F H) := by
  have hj := trigPoisson_jacobi F G H
  rw [trigPoisson_skew H (trigPoisson F G), trigPoisson_skew H F, map_neg] at hj
  calc
    trigPoisson F (trigPoisson G H)
      = (trigPoisson F (trigPoisson G H) + -trigPoisson G (trigPoisson F H) +
          -trigPoisson (trigPoisson F G) H) +
          (trigPoisson (trigPoisson F G) H + trigPoisson G (trigPoisson F H)) := by abel
    _ = 0 + (trigPoisson (trigPoisson F G) H + trigPoisson G (trigPoisson F H)) := by rw [hj]
    _ = trigPoisson (trigPoisson F G) H + trigPoisson G (trigPoisson F H) := zero_add _

/-- Right-adjoint derivation form of the Jacobi identity:
`{{F, G}, H} = {{F, H}, G} + {F, {G, H}}`. -/
theorem trigPoisson_right_leibniz_bracket (F G H : TrigPhasePoly) :
    trigPoisson (trigPoisson F G) H =
      trigPoisson (trigPoisson F H) G + trigPoisson F (trigPoisson G H) := by
  calc
    trigPoisson (trigPoisson F G) H
      = -trigPoisson H (trigPoisson F G) := trigPoisson_skew _ _
    _ = -(trigPoisson (trigPoisson H F) G + trigPoisson F (trigPoisson H G)) := by
        rw [trigPoisson_leibniz_bracket H F G]
    _ = trigPoisson (-trigPoisson H F) G + trigPoisson F (-trigPoisson H G) := by
        simp only [map_neg, LinearMap.neg_apply]; abel
    _ = trigPoisson (trigPoisson F H) G + trigPoisson F (trigPoisson G H) := by
        rw [← trigPoisson_skew F H, ← trigPoisson_skew G H]

/-- `pderivAnglePoly` is a Poisson derivation of `(TrigPhasePoly, trigPoisson)`. -/
theorem pderivAnglePoly_trigPoisson (F G : TrigPhasePoly) :
    pderivAnglePoly (trigPoisson F G) =
      trigPoisson (pderivAnglePoly F) G + trigPoisson F (pderivAnglePoly G) := by
  simp only [trigPoisson_def, map_sum, map_sub, Derivation.leibniz, smul_eq_mul,
    pderiv_pderivAnglePoly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `trigPoisson` reduces total polynomial degree by `2` when nonzero:
`(trigPoisson F G).totalDegree ≤ F.totalDegree + G.totalDegree - 2`. -/
theorem totalDegree_trigPoisson_le (F G : TrigPhasePoly) :
    (trigPoisson F G).totalDegree ≤ F.totalDegree + G.totalDegree - 2 := by
  by_cases hF : F.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hF]; simp
  by_cases hG : G.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hG]; simp
  rw [trigPoisson_def]
  refine totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pderiv_le (⟨j.val, by omega⟩ : Fin 6) F
    have h2 := totalDegree_pderiv_le (⟨j.val + 3, by omega⟩ : Fin 6) G
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pderiv_le (⟨j.val + 3, by omega⟩ : Fin 6) F
    have h2 := totalDegree_pderiv_le (⟨j.val, by omega⟩ : Fin 6) G
    omega

/-- The resonant quadratic Hamiltonian `H₀^{(res)} = λ_x q₁ p₁ + i ω_z (q₂ p₂ + q₃ p₃)` in
`(q, p)` phase space. -/
def H0Res (lamx omegaz : ℝ) : TrigPhasePoly :=
  (lamx : ℂ) • (X 0 * X 3) + (Complex.I * (omegaz : ℂ)) • (X 1 * X 4 + X 2 * X 5)

/-- Definitional unfolding of `H0Res`. -/
theorem H0Res_def (lamx omegaz : ℝ) :
    H0Res lamx omegaz =
      (lamx : ℂ) • (X 0 * X 3) + (Complex.I * (omegaz : ℂ)) • (X 1 * X 4 + X 2 * X 5) := by rfl

/-- `H0Res` is independent of the true anomaly `f`. -/
@[simp]
theorem pderivAnglePoly_H0Res (lamx omegaz : ℝ) :
    pderivAnglePoly (H0Res lamx omegaz) = 0 := by
  rw [H0Res_def]
  simp only [map_add, Derivation.map_smul, Derivation.leibniz, pderivAnglePoly_X, smul_zero,
    add_zero]

/-- `H0Res` has total degree at most `2`. -/
theorem H0Res_totalDegree_le (lamx omegaz : ℝ) : (H0Res lamx omegaz).totalDegree ≤ 2 := by
  rw [H0Res_def]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans (by simp))
  · refine (totalDegree_smul_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)

/-- The extended homological derivation `F ↦ {F, H₀^{(res)}} + ∂_f F` on `TrigPhasePoly`. -/
def homologicalOp (lamx omegaz : ℝ) : Derivation ℂ TrigPhasePoly TrigPhasePoly where
  toLinearMap := (trigPoisson.flip (H0Res lamx omegaz)) + pderivAnglePoly.toLinearMap
  map_one_eq_zero' := by
    simp only [LinearMap.add_apply, LinearMap.flip_apply, Derivation.coeFn_coe,
      pderivAnglePoly.map_one_eq_zero, add_zero]
    rw [← C_1, trigPoisson_C_left]
  leibniz' F G := by
    simp only [LinearMap.add_apply, LinearMap.flip_apply, Derivation.coeFn_coe,
      trigPoisson_mul_left, pderivAnglePoly.leibniz, smul_eq_mul]
    ring

/-- Evaluation formula for `homologicalOp`: `{F, H₀^{(res)}} + ∂_f F`. -/
theorem homologicalOp_def (lamx omegaz : ℝ) (F : TrigPhasePoly) :
    homologicalOp lamx omegaz F =
      trigPoisson F (H0Res lamx omegaz) + pderivAnglePoly F := by rfl

/-- `homologicalOp lamx omegaz` is a Poisson derivation of `(TrigPhasePoly, trigPoisson)`. -/
theorem homologicalOp_trigPoisson (lamx omegaz : ℝ) (F G : TrigPhasePoly) :
    homologicalOp lamx omegaz (trigPoisson F G) =
      trigPoisson (homologicalOp lamx omegaz F) G +
        trigPoisson F (homologicalOp lamx omegaz G) := by
  simp only [homologicalOp_def, pderivAnglePoly_trigPoisson]
  rw [trigPoisson_right_leibniz_bracket, map_add, map_add, LinearMap.add_apply]
  abel

/-- Eigenvalue of `homologicalOp lamx omegaz` on `C (T m) * monomial α 1`. -/
def homEig (lamx omegaz : ℝ) (α : Fin 6 →₀ ℕ) (m : ℤ) : ℂ :=
  (lamx : ℂ) * ((α 0 : ℂ) - (α 3 : ℂ)) +
    Complex.I * ((omegaz : ℂ) * ((α 1 : ℂ) - (α 4 : ℂ) + (α 2 : ℂ) - (α 5 : ℂ)) + (m : ℂ))

/-- Definitional unfolding of `homEig`. -/
theorem homEig_def (lamx omegaz : ℝ) (α : Fin 6 →₀ ℕ) (m : ℤ) :
    homEig lamx omegaz α m =
      (lamx : ℂ) * ((α 0 : ℂ) - (α 3 : ℂ)) +
        Complex.I *
          ((omegaz : ℂ) * ((α 1 : ℂ) - (α 4 : ℂ) + (α 2 : ℂ) - (α 5 : ℂ)) + (m : ℂ)) := by rfl

/-- Diagonal Poisson bracket of `monomial α a` against the `k`-th conjugate action product
`q_k p_k = X k * X (k + 3)`. -/
theorem trigPoisson_monomial_X_pair (α : Fin 6 →₀ ℕ) (a : LaurentPolynomial ℂ) (k : Fin 3) :
    trigPoisson (monomial α a) (X ⟨k.val, by omega⟩ * X ⟨k.val + 3, by omega⟩) =
      ((α ⟨k.val, by omega⟩ : ℂ) - (α ⟨k.val + 3, by omega⟩ : ℂ)) • monomial α a := by
  rw [trigPoisson_mul_right, trigPoisson_skew (monomial α a) (X ⟨k.val, by omega⟩),
    trigPoisson_skew (monomial α a) (X ⟨k.val + 3, by omega⟩), trigPoisson_X_q_left,
    trigPoisson_X_p_left]
  have hq : X ⟨k.val, by omega⟩ * pderiv ⟨k.val, by omega⟩ (monomial α a) =
      (α ⟨k.val, by omega⟩ : ℂ) • monomial α a := by
    simpa [Nat.cast_smul_eq_nsmul] using
      (X_mul_pderiv_monomial (R := LaurentPolynomial ℂ) (i := ⟨k.val, by omega⟩) (m := α) (r := a))
  have hp : X ⟨k.val + 3, by omega⟩ * pderiv ⟨k.val + 3, by omega⟩ (monomial α a) =
      (α ⟨k.val + 3, by omega⟩ : ℂ) • monomial α a := by
    simpa [Nat.cast_smul_eq_nsmul] using
      (X_mul_pderiv_monomial (R := LaurentPolynomial ℂ) (i := ⟨k.val + 3, by omega⟩) (m := α)
        (r := a))
  calc
    -pderiv ⟨k.val + 3, by omega⟩ (monomial α a) * X ⟨k.val + 3, by omega⟩ +
        X ⟨k.val, by omega⟩ * - -pderiv ⟨k.val, by omega⟩ (monomial α a)
      = X ⟨k.val, by omega⟩ * pderiv ⟨k.val, by omega⟩ (monomial α a) -
          X ⟨k.val + 3, by omega⟩ * pderiv ⟨k.val + 3, by omega⟩ (monomial α a) := by ring
    _ = ((α ⟨k.val, by omega⟩ : ℂ) - (α ⟨k.val + 3, by omega⟩ : ℂ)) • monomial α a := by
        rw [hq, hp, sub_smul]

/-- Action of `homologicalOp` on a monomial `monomial α (C a * T m)`. -/
@[simp]
theorem homologicalOp_monomial_C_T (lamx omegaz : ℝ) (a : ℂ) (m : ℤ) (α : Fin 6 →₀ ℕ) :
    homologicalOp lamx omegaz
        (monomial α (LaurentPolynomial.C a * LaurentPolynomial.T m)) =
      monomial α (LaurentPolynomial.C (a * homEig lamx omegaz α m) * LaurentPolynomial.T m) := by
  rw [homologicalOp_def, H0Res_def, map_add, LinearMap.map_smul, LinearMap.map_smul, map_add]
  have h03 := trigPoisson_monomial_X_pair α (LaurentPolynomial.C a * LaurentPolynomial.T m) 0
  have h14 := trigPoisson_monomial_X_pair α (LaurentPolynomial.C a * LaurentPolynomial.T m) 1
  have h25 := trigPoisson_monomial_X_pair α (LaurentPolynomial.C a * LaurentPolynomial.T m) 2
  change trigPoisson (monomial α _) (X 0 * X 3) = ((α 0 : ℂ) - (α 3 : ℂ)) • _ at h03
  change trigPoisson (monomial α _) (X 1 * X 4) = ((α 1 : ℂ) - (α 4 : ℂ)) • _ at h14
  change trigPoisson (monomial α _) (X 2 * X 5) = ((α 2 : ℂ) - (α 5 : ℂ)) • _ at h25
  rw [h03, h14, h25, pderivAnglePoly_monomial, pderivAngle_C_mul_T]
  rw [← add_smul, smul_smul, smul_smul, ← add_smul, smul_monomial, ← map_add,
    LaurentPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, ← add_mul, ← map_add]
  congr 3
  rw [homEig_def]; ring

/-- Diagonal eigenvalue action of `homologicalOp lamx omegaz` on `C (T m) * monomial α 1`. -/
theorem homologicalOp_C_T_monomial (lamx omegaz : ℝ) (m : ℤ) (α : Fin 6 →₀ ℕ) :
    homologicalOp lamx omegaz (C (LaurentPolynomial.T m) * monomial α 1) =
      C (((lamx : ℂ) * ((α 0 : ℂ) - (α 3 : ℂ)) +
          Complex.I *
            ((omegaz : ℂ) * ((α 1 : ℂ) - (α 4 : ℂ) + (α 2 : ℂ) - (α 5 : ℂ)) + (m : ℂ))) •
          LaurentPolynomial.T m) * monomial α 1 := by
  have h : C (LaurentPolynomial.T m) * (monomial α 1 : TrigPhasePoly) =
      monomial α (LaurentPolynomial.C 1 * LaurentPolynomial.T m) := by simp [C_mul_monomial]
  rw [h, homologicalOp_monomial_C_T, one_mul, homEig_def, C_mul_monomial, mul_one,
    LaurentPolynomial.smul_eq_C_mul]

/-- `homologicalOp lamx omegaz` preserves `totalDegree` bounds. -/
theorem totalDegree_homologicalOp_le (lamx omegaz : ℝ) (F : TrigPhasePoly) :
    (homologicalOp lamx omegaz F).totalDegree ≤ F.totalDegree := by
  rw [homologicalOp_def]
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_pderivAnglePoly_le F))
  exact (totalDegree_trigPoisson_le F (H0Res lamx omegaz)).trans (by
    have := H0Res_totalDegree_le lamx omegaz; omega)

end

end Papers.arxiv_2510_21937
