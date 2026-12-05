module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamal Agbanwa, "A Closed-Form Symbolic
   Generator: $A^n + B^n = C^n + D^n$, for $n = 2,3$", arXiv:2506.19173 (v1),
   https://arxiv.org/abs/2506.19173v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Insert

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Equal Sums of Powers

Formalization of the quadratic (`n = 2`) divisor parametrization for equal sums of two squares
`A ^ 2 + B ^ 2 = C ^ 2 + D ^ 2`, together with its combinatorial square-difference identity,
divisor-parity criterion, positivity threshold below `Real.sqrt Δ`, numerical examples, and an
explicit counterexample and sharp divisor classification for `Δ = 1000`.

## Main declarations

- `IsEqualPowerSum`, `IsEqualPowerSumReal`: equal power sum predicates over `ℤ` and `ℝ`.
- `quadParamC`, `quadParamA`, `quadParamIntC`, `quadParamIntA`: quadratic divisor
  parametrizations over `ℝ` and `ℤ`.
- `quadParamA_sq_sub_quadParamC_sq`, `quadParam_isEqualPowerSumReal`: difference-of-squares
  identity and real equal-sum-of-squares parametrization.
- `quad_division_reduction`, `quad_combinatorial_iff`, `quad_combinatorial_real_iff`: denominator
  clearing and binomial square-shift identities.
- `quadParam_dvd_iff_even_sub`, `quadParamInt_cast_eq`, `quadParamIntA_sq_sub_quadParamIntC_sq`,
  `quadParamIntA_eq_quadParamIntC_add`, `quadParam_dvd_of_odd`, `quadParam_one_dvd_iff_odd`,
  `quadParamInt_isEqualPowerSum`, `quadParamInt_complete`: integrality, parity, completeness,
  and integer solution generator.
- `quadParamC_pos_iff_lt_sqrt`, `quadParamC_nonneg_iff_le_sqrt`, `quadParamC_nonpos_iff_sqrt_le`,
  `quadParamA_pos_of_quadParamC_pos`, `quadParamInt_pos_iff_lt_sqrt`,
  `quadParamInt_pos_imp_lt_sqrt`: positivity and sign thresholds relative to `Real.sqrt Δ`.
- `example_delta_24`, `example_delta_15_odd`, `example_delta_1000_first`,
  `example_delta_1000_second`: worked numerical verifications.
- `delta_24_int_divisors_le_sqrt`, `erratum_delta_1000_r_8_counterexample`,
  `delta_1000_int_divisors_below_sqrt`: exact divisor classifications for `Δ = 24` and `Δ = 1000`
  and counterexample for `Δ = 1000, r = 8`.

## Source correspondence

- `main.tex` (`arXiv:2506.19173v1`), Section on `n = 2` and the
  `n = 2` case of the divisor-bound conjecture.

## Formalization Notes

- For `Δ = 1000`, the source retains all even positive divisors below `Real.sqrt 1000`,
  including `r = 8`. Because `1000 / 8 = 125` is odd, `1000 / 8 - 8 = 117` is odd, so `2 * 8`
  does not divide `1000 - 8 ^ 2` and `quadParamC 1000 8 = 117 / 2` is non-integral.
  `erratum_delta_1000_r_8_counterexample` establishes this counterexample and
  `delta_1000_int_divisors_below_sqrt` characterizes the exact valid set `{2, 4, 10, 20}`.
-/

public section

namespace Papers.arxiv_2506_19173

/-- Equal power sum predicate `A ^ n + B ^ n = C ^ n + D ^ n` over `ℤ`. -/
@[expose] def IsEqualPowerSum (n : ℕ) (A B C D : ℤ) : Prop :=
  A ^ n + B ^ n = C ^ n + D ^ n

/-- Definitional unfolding of `IsEqualPowerSum`. -/
theorem isEqualPowerSum_def (n : ℕ) (A B C D : ℤ) :
    IsEqualPowerSum n A B C D ↔ A ^ n + B ^ n = C ^ n + D ^ n :=
  Iff.rfl

/-- Simplification lemma for `IsEqualPowerSum`. -/
@[simp] theorem isEqualPowerSum_iff (n : ℕ) (A B C D : ℤ) :
    IsEqualPowerSum n A B C D ↔ A ^ n + B ^ n = C ^ n + D ^ n :=
  Iff.rfl

/-- Equal power sum predicate `A ^ n + B ^ n = C ^ n + D ^ n` over `ℝ`. -/
@[expose] def IsEqualPowerSumReal (n : ℕ) (A B C D : ℝ) : Prop :=
  A ^ n + B ^ n = C ^ n + D ^ n

/-- Definitional unfolding of `IsEqualPowerSumReal`. -/
theorem isEqualPowerSumReal_def (n : ℕ) (A B C D : ℝ) :
    IsEqualPowerSumReal n A B C D ↔ A ^ n + B ^ n = C ^ n + D ^ n :=
  Iff.rfl

/-- Simplification lemma for `IsEqualPowerSumReal`. -/
@[simp] theorem isEqualPowerSumReal_iff (n : ℕ) (A B C D : ℝ) :
    IsEqualPowerSumReal n A B C D ↔ A ^ n + B ^ n = C ^ n + D ^ n :=
  Iff.rfl

/-- Real quadratic divisor parameter `C = (Δ - r ^ 2) / (2 * r)`. -/
@[expose] noncomputable def quadParamC (Δ r : ℝ) : ℝ :=
  (Δ - r ^ 2) / (2 * r)

/-- Definitional unfolding of `quadParamC`. -/
theorem quadParamC_def (Δ r : ℝ) :
    quadParamC Δ r = (Δ - r ^ 2) / (2 * r) :=
  rfl

/-- Real quadratic divisor parameter `A = (Δ + r ^ 2) / (2 * r)`. -/
@[expose] noncomputable def quadParamA (Δ r : ℝ) : ℝ :=
  (Δ + r ^ 2) / (2 * r)

/-- Definitional unfolding of `quadParamA`. -/
theorem quadParamA_def (Δ r : ℝ) :
    quadParamA Δ r = (Δ + r ^ 2) / (2 * r) :=
  rfl

/-- Integer quadratic divisor parameter `C = (Δ - r ^ 2) / (2 * r)`. -/
@[expose] def quadParamIntC (Δ r : ℤ) : ℤ :=
  (Δ - r ^ 2) / (2 * r)

/-- Definitional unfolding of `quadParamIntC`. -/
theorem quadParamIntC_def (Δ r : ℤ) :
    quadParamIntC Δ r = (Δ - r ^ 2) / (2 * r) :=
  rfl

/-- Integer quadratic divisor parameter `A = (Δ + r ^ 2) / (2 * r)`. -/
@[expose] def quadParamIntA (Δ r : ℤ) : ℤ :=
  (Δ + r ^ 2) / (2 * r)

/-- Definitional unfolding of `quadParamIntA`. -/
theorem quadParamIntA_def (Δ r : ℤ) :
    quadParamIntA Δ r = (Δ + r ^ 2) / (2 * r) :=
  rfl

/-- Difference of squares identity `(quadParamA Δ r) ^ 2 - (quadParamC Δ r) ^ 2 = Δ` for
`r ≠ 0`. -/
theorem quadParamA_sq_sub_quadParamC_sq (Δ r : ℝ) (hr : r ≠ 0) :
    (quadParamA Δ r) ^ 2 - (quadParamC Δ r) ^ 2 = Δ := by
  rw [quadParamA_def, quadParamC_def]
  field_simp
  ring

/-- Two-parameter real solution to `A ^ 2 + B ^ 2 = C ^ 2 + D ^ 2` generated from a common
difference of squares `Δ` and nonzero parameters `r₁, r₂`. -/
theorem quadParam_isEqualPowerSumReal (Δ r₁ r₂ : ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    IsEqualPowerSumReal 2
      (quadParamA Δ r₁) (quadParamC Δ r₂) (quadParamC Δ r₁) (quadParamA Δ r₂) := by
  rw [isEqualPowerSumReal_iff]
  have h₁ := quadParamA_sq_sub_quadParamC_sq Δ r₁ hr₁
  have h₂ := quadParamA_sq_sub_quadParamC_sq Δ r₂ hr₂
  linarith

/-- Linear relation `quadParamA Δ r = quadParamC Δ r + r` for `r ≠ 0`. -/
theorem quadParamA_eq_quadParamC_add (Δ r : ℝ) (hr : r ≠ 0) :
    quadParamA Δ r = quadParamC Δ r + r := by
  rw [quadParamA_def, quadParamC_def]
  field_simp
  ring

/-- Clearing the denominator in `C = (Δ - r ^ 2) / (2 * r)` yields `2 * r * C + r ^ 2 = Δ`. -/
theorem quad_division_reduction {C r Δ : ℝ} (hr : r ≠ 0) :
    C = (Δ - r ^ 2) / (2 * r) ↔ 2 * r * C + r ^ 2 = Δ := by
  have h2r : (2 : ℝ) * r ≠ 0 := mul_ne_zero two_ne_zero hr
  rw [eq_div_iff h2r]
  constructor <;> intro h <;> linarith

/-- Combinatorial square-shift equivalence `2 * r * C + r ^ 2 = Δ ↔ (C + r) ^ 2 = Δ + C ^ 2`
over `ℤ`. -/
theorem quad_combinatorial_iff (Δ r C : ℤ) :
    2 * r * C + r ^ 2 = Δ ↔ (C + r) ^ 2 = Δ + C ^ 2 := by
  have h : (C + r) ^ 2 = 2 * r * C + r ^ 2 + C ^ 2 := by ring
  omega

/-- Combinatorial square-shift equivalence `2 * r * C + r ^ 2 = Δ ↔ (C + r) ^ 2 = Δ + C ^ 2`
over `ℝ`. -/
theorem quad_combinatorial_real_iff (Δ r C : ℝ) :
    2 * r * C + r ^ 2 = Δ ↔ (C + r) ^ 2 = Δ + C ^ 2 := by
  have h : (C + r) ^ 2 = 2 * r * C + r ^ 2 + C ^ 2 := by ring
  constructor <;> intro hEq <;> linarith

/-- Exact divisibility criterion: for a nonzero divisor `r` of `Δ`, `2 * r` divides both
`Δ - r ^ 2` and `Δ + r ^ 2` if and only if `Δ / r - r` is even. -/
theorem quadParam_dvd_iff_even_sub {Δ r : ℤ} (hr : r ≠ 0) (hdvd : r ∣ Δ) :
    (2 * r ∣ Δ - r ^ 2 ∧ 2 * r ∣ Δ + r ^ 2) ↔ Even (Δ / r - r) := by
  constructor
  · rintro ⟨⟨k, hk⟩, -⟩
    refine ⟨k, ?_⟩
    have hmul : r * (Δ / r) = Δ := Int.mul_ediv_cancel' hdvd
    have hEq : r * (Δ / r - r) = r * (k + k) := by
      calc r * (Δ / r - r)
          = r * (Δ / r) - r ^ 2 := by ring
        _ = Δ - r ^ 2 := by rw [hmul]
        _ = 2 * r * k := hk
        _ = r * (k + k) := by ring
    exact Int.eq_of_mul_eq_mul_left hr hEq
  · rintro ⟨k, hk⟩
    have hmul : r * (Δ / r) = Δ := Int.mul_ediv_cancel' hdvd
    have hsub : Δ - r ^ 2 = 2 * r * k := by
      calc Δ - r ^ 2
          = r * (Δ / r) - r ^ 2 := by rw [hmul]
        _ = r * (Δ / r - r) := by ring
        _ = r * (k + k) := by rw [hk]
        _ = 2 * r * k := by ring
    refine ⟨⟨k, hsub⟩, ⟨k + r, ?_⟩⟩
    calc Δ + r ^ 2
        = (Δ - r ^ 2) + 2 * r ^ 2 := by ring
      _ = 2 * r * k + 2 * r ^ 2 := by rw [hsub]
      _ = 2 * r * (k + r) := by ring

/-- Under the divisibility and parity hypotheses `r ∣ Δ` and `Even (Δ / r - r)`, the integer
parameters `quadParamIntC` and `quadParamIntA` cast to `quadParamC` and `quadParamA` in `ℝ`. -/
theorem quadParamInt_cast_eq {Δ r : ℤ} (hr : r ≠ 0) (hdvd : r ∣ Δ)
    (hpar : Even (Δ / r - r)) :
    (quadParamIntC Δ r : ℝ) = quadParamC Δ r ∧ (quadParamIntA Δ r : ℝ) = quadParamA Δ r := by
  obtain ⟨⟨kC, hkC⟩, ⟨kA, hkA⟩⟩ := (quadParam_dvd_iff_even_sub hr hdvd).mpr hpar
  have h2r : (2 : ℤ) * r ≠ 0 := mul_ne_zero two_ne_zero hr
  have hrR : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
  constructor
  · have hInt : quadParamIntC Δ r = kC := by
      rw [quadParamIntC_def, hkC, Int.mul_ediv_cancel_left kC h2r]
    have hkCR : (Δ : ℝ) - (r : ℝ) ^ 2 = 2 * (r : ℝ) * (kC : ℝ) := by
      exact_mod_cast hkC
    rw [hInt, quadParamC_def, hkCR]
    field_simp
  · have hInt : quadParamIntA Δ r = kA := by
      rw [quadParamIntA_def, hkA, Int.mul_ediv_cancel_left kA h2r]
    have hkAR : (Δ : ℝ) + (r : ℝ) ^ 2 = 2 * (r : ℝ) * (kA : ℝ) := by
      exact_mod_cast hkA
    rw [hInt, quadParamA_def, hkAR]
    field_simp

/-- Integer difference-of-squares identity
`(quadParamIntA Δ r) ^ 2 - (quadParamIntC Δ r) ^ 2 = Δ`. -/
theorem quadParamIntA_sq_sub_quadParamIntC_sq {Δ r : ℤ} (hr : r ≠ 0) (hdvd : r ∣ Δ)
    (hpar : Even (Δ / r - r)) :
    (quadParamIntA Δ r) ^ 2 - (quadParamIntC Δ r) ^ 2 = Δ := by
  obtain ⟨hC, hA⟩ := quadParamInt_cast_eq hr hdvd hpar
  have hReal := quadParamA_sq_sub_quadParamC_sq (Δ : ℝ) (r : ℝ) (Int.cast_ne_zero.mpr hr)
  rw [← hA, ← hC] at hReal
  exact_mod_cast hReal

/-- Integer linear relation `quadParamIntA Δ r = quadParamIntC Δ r + r`. -/
theorem quadParamIntA_eq_quadParamIntC_add {Δ r : ℤ} (hr : r ≠ 0) (hdvd : r ∣ Δ)
    (hpar : Even (Δ / r - r)) :
    quadParamIntA Δ r = quadParamIntC Δ r + r := by
  obtain ⟨hC, hA⟩ := quadParamInt_cast_eq hr hdvd hpar
  have hReal := quadParamA_eq_quadParamC_add (Δ : ℝ) (r : ℝ) (Int.cast_ne_zero.mpr hr)
  rw [← hA, ← hC] at hReal
  exact_mod_cast hReal

/-- When `Δ` is odd, every divisor `r` of `Δ` satisfies `2 * r ∣ Δ - r ^ 2` and
`2 * r ∣ Δ + r ^ 2`. -/
theorem quadParam_dvd_of_odd {Δ r : ℤ} (hodd : ¬ Even Δ) (hdvd : r ∣ Δ) :
    2 * r ∣ Δ - r ^ 2 ∧ 2 * r ∣ Δ + r ^ 2 := by
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdvd
    subst hdvd
    exact hodd ⟨0, rfl⟩
  refine (quadParam_dvd_iff_even_sub hr hdvd).mpr ?_
  have hmul : r * (Δ / r) = Δ := Int.mul_ediv_cancel' hdvd
  have hnot_r : ¬ Even r := by
    intro hrEven
    apply hodd
    rw [← hmul]
    exact hrEven.mul_right (Δ / r)
  have hnot_q : ¬ Even (Δ / r) := by
    intro hqEven
    apply hodd
    rw [← hmul]
    exact hqEven.mul_left r
  obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hnot_q
  obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hnot_r
  exact ⟨a - b, by omega⟩

/-- The unit divisor `r = 1` yields exact divisibility by `2 * 1` if and only if `Δ` is odd. -/
theorem quadParam_one_dvd_iff_odd (Δ : ℤ) :
    (2 * (1 : ℤ) ∣ Δ - 1 ^ 2 ∧ 2 * (1 : ℤ) ∣ Δ + 1 ^ 2) ↔ ¬ Even Δ := by
  rw [quadParam_dvd_iff_even_sub one_ne_zero (one_dvd Δ), Int.ediv_one]
  constructor
  · rintro ⟨k, hk⟩ ⟨m, hm⟩
    omega
  · intro hodd
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hodd
    exact ⟨k, by omega⟩

/-- Positivity threshold over `ℝ`: for `0 < Δ` and `0 < r`, `0 < quadParamC Δ r` if and only if
`r < Real.sqrt Δ`. -/
theorem quadParamC_pos_iff_lt_sqrt {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    0 < quadParamC Δ r ↔ r < Real.sqrt Δ := by
  rw [quadParamC_def, div_pos_iff_of_pos_right (by positivity), sub_pos]
  constructor
  · intro hsq
    exact Real.lt_sqrt_of_sq_lt hsq
  · intro hlt
    calc r ^ 2 < (Real.sqrt Δ) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg Δ]) hlt
      _ = Δ := Real.sq_sqrt hΔ.le

/-- Nonnegativity threshold over `ℝ`: for `0 ≤ Δ` and `0 < r`, `0 ≤ quadParamC Δ r` if and only if
`r ≤ Real.sqrt Δ`. -/
theorem quadParamC_nonneg_iff_le_sqrt {Δ r : ℝ} (hΔ : 0 ≤ Δ) (hr : 0 < r) :
    0 ≤ quadParamC Δ r ↔ r ≤ Real.sqrt Δ := by
  rw [quadParamC_def]
  have h2r : (0 : ℝ) < 2 * r := by positivity
  have hdiv : 0 ≤ (Δ - r ^ 2) / (2 * r) ↔ r ^ 2 ≤ Δ := by
    constructor
    · intro h
      have hmul := mul_nonneg h h2r.le
      rw [div_mul_cancel₀ _ h2r.ne'] at hmul
      linarith
    · intro h
      exact div_nonneg (sub_nonneg.mpr h) h2r.le
  rw [hdiv]
  constructor
  · intro hsq
    exact Real.le_sqrt_of_sq_le hsq
  · intro hle
    calc r ^ 2 ≤ (Real.sqrt Δ) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg Δ]) hle
      _ = Δ := Real.sq_sqrt hΔ

/-- Nonpositivity threshold over `ℝ`: for `0 ≤ Δ` and `0 < r`, `quadParamC Δ r ≤ 0` if and only if
`Real.sqrt Δ ≤ r`. -/
theorem quadParamC_nonpos_iff_sqrt_le {Δ r : ℝ} (hΔ : 0 ≤ Δ) (hr : 0 < r) :
    quadParamC Δ r ≤ 0 ↔ Real.sqrt Δ ≤ r := by
  rw [quadParamC_def]
  have h2r : (0 : ℝ) < 2 * r := by positivity
  have hdiv : (Δ - r ^ 2) / (2 * r) ≤ 0 ↔ Δ ≤ r ^ 2 := by
    constructor
    · intro h
      have hmul := mul_nonpos_of_nonpos_of_nonneg h h2r.le
      rw [div_mul_cancel₀ _ h2r.ne'] at hmul
      linarith
    · intro h
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) h2r.le
  rw [hdiv]
  constructor
  · intro hsq
    calc Real.sqrt Δ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r := Real.sqrt_sq hr.le
  · intro hle
    calc Δ = (Real.sqrt Δ) ^ 2 := (Real.sq_sqrt hΔ).symm
      _ ≤ r ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg Δ]) hle

/-- Positivity of `quadParamA Δ r` follows from `0 < r` and `0 < quadParamC Δ r`. -/
theorem quadParamA_pos_of_quadParamC_pos {Δ r : ℝ} (hr : 0 < r)
    (hC : 0 < quadParamC Δ r) :
    0 < quadParamA Δ r := by
  rw [quadParamA_eq_quadParamC_add Δ r hr.ne']
  linarith

/-- Positivity threshold over `ℤ`: for `0 < Δ` and a positive divisor `r` of `Δ` with
`Even (Δ / r - r)`, both integer parameters `quadParamIntC Δ r` and `quadParamIntA Δ r` are
strictly positive if and only if `(r : ℝ) < Real.sqrt Δ`. -/
theorem quadParamInt_pos_iff_lt_sqrt {Δ r : ℤ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hdvd : r ∣ Δ) (hpar : Even (Δ / r - r)) :
    (0 < quadParamIntC Δ r ∧ 0 < quadParamIntA Δ r) ↔ (r : ℝ) < Real.sqrt Δ := by
  have hrR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Int.cast_pos.mpr hΔ
  obtain ⟨hCeq, hAeq⟩ := quadParamInt_cast_eq hr.ne' hdvd hpar
  constructor
  · rintro ⟨hC, -⟩
    have hCR : 0 < quadParamC Δ r := by
      rw [← hCeq]
      exact Int.cast_pos.mpr hC
    exact (quadParamC_pos_iff_lt_sqrt hΔR hrR).mp hCR
  · intro hlt
    have hCR : 0 < quadParamC Δ r := (quadParamC_pos_iff_lt_sqrt hΔR hrR).mpr hlt
    have hAR : 0 < quadParamA Δ r := quadParamA_pos_of_quadParamC_pos hrR hCR
    rw [← hCeq] at hCR
    rw [← hAeq] at hAR
    exact ⟨Int.cast_pos.mp hCR, Int.cast_pos.mp hAR⟩

/-- If `2 * r ∣ Δ - r ^ 2` and `0 < quadParamIntC Δ r`, then `(r : ℝ) < Real.sqrt Δ`. -/
theorem quadParamInt_pos_imp_lt_sqrt {Δ r : ℤ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hdiv : 2 * r ∣ Δ - r ^ 2) (hpos : 0 < quadParamIntC Δ r) :
    (r : ℝ) < Real.sqrt Δ := by
  obtain ⟨k, hk⟩ := hdiv
  have h2r : (2 : ℤ) * r ≠ 0 := mul_ne_zero two_ne_zero hr.ne'
  have hC : quadParamIntC Δ r = k := by
    rw [quadParamIntC_def, hk, Int.mul_ediv_cancel_left k h2r]
  have hkpos : 0 < k := hC ▸ hpos
  have hsq : r ^ 2 < Δ := by nlinarith
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Int.cast_pos.mpr hΔ
  have hsqR : (r : ℝ) ^ 2 < (Real.sqrt Δ) ^ 2 := by
    rw [Real.sq_sqrt hΔR.le]
    exact_mod_cast hsq
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg Δ) hsqR

/-- Integer equal-sum-of-squares generator from two nonzero divisors `r₁, r₂` of `Δ` satisfying
the parity condition `Even (Δ / rᵢ - rᵢ)`. -/
theorem quadParamInt_isEqualPowerSum {Δ r₁ r₂ : ℤ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hd₁ : r₁ ∣ Δ) (hd₂ : r₂ ∣ Δ)
    (hp₁ : Even (Δ / r₁ - r₁)) (hp₂ : Even (Δ / r₂ - r₂)) :
    IsEqualPowerSum 2
      (quadParamIntA Δ r₁) (quadParamIntC Δ r₂) (quadParamIntC Δ r₁) (quadParamIntA Δ r₂) := by
  rw [isEqualPowerSum_iff]
  obtain ⟨hC₁, hA₁⟩ := quadParamInt_cast_eq hr₁ hd₁ hp₁
  obtain ⟨hC₂, hA₂⟩ := quadParamInt_cast_eq hr₂ hd₂ hp₂
  have hReal := quadParam_isEqualPowerSumReal (Δ : ℝ) (r₁ : ℝ) (r₂ : ℝ)
    (Int.cast_ne_zero.mpr hr₁) (Int.cast_ne_zero.mpr hr₂)
  rw [isEqualPowerSumReal_iff, ← hA₁, ← hC₂, ← hC₁, ← hA₂] at hReal
  exact_mod_cast hReal

/-- Completeness of the quadratic divisor parametrization: every integer solution to
`A ^ 2 + B ^ 2 = C ^ 2 + D ^ 2` with `A - C ≠ 0` and `D - B ≠ 0` is realized by
`Δ = A ^ 2 - C ^ 2`, `r₁ = A - C`, and `r₂ = D - B`. -/
theorem quadParamInt_complete {A B C D : ℤ} (h : IsEqualPowerSum 2 A B C D)
    (hr₁ : A - C ≠ 0) (hr₂ : D - B ≠ 0) :
    let Δ := A ^ 2 - C ^ 2
    let r₁ := A - C
    let r₂ := D - B
    r₁ ∣ Δ ∧ r₂ ∣ Δ ∧ Even (Δ / r₁ - r₁) ∧ Even (Δ / r₂ - r₂) ∧
      quadParamIntA Δ r₁ = A ∧ quadParamIntC Δ r₂ = B ∧
      quadParamIntC Δ r₁ = C ∧ quadParamIntA Δ r₂ = D := by
  intro Δ r₁ r₂
  rw [isEqualPowerSum_iff] at h
  have hΔ₁ : Δ = r₁ * (A + C) := by
    dsimp [Δ, r₁]
    ring
  have hΔ₂ : Δ = r₂ * (D + B) := by
    have hdiff : D ^ 2 - B ^ 2 = r₂ * (D + B) := by
      dsimp [r₂]
      ring
    dsimp [Δ]
    linarith
  have hdvd₁ : r₁ ∣ Δ := ⟨A + C, hΔ₁⟩
  have hdvd₂ : r₂ ∣ Δ := ⟨D + B, hΔ₂⟩
  have hdiv₁ : Δ / r₁ = A + C := by
    rw [hΔ₁, Int.mul_ediv_cancel_left (A + C) hr₁]
  have hdiv₂ : Δ / r₂ = D + B := by
    rw [hΔ₂, Int.mul_ediv_cancel_left (D + B) hr₂]
  have hpar₁ : Even (Δ / r₁ - r₁) := ⟨C, by rw [hdiv₁]; dsimp [r₁]; omega⟩
  have hpar₂ : Even (Δ / r₂ - r₂) := ⟨B, by rw [hdiv₂]; dsimp [r₂]; omega⟩
  have h2r₁ : (2 : ℤ) * r₁ ≠ 0 := mul_ne_zero two_ne_zero hr₁
  have h2r₂ : (2 : ℤ) * r₂ ≠ 0 := mul_ne_zero two_ne_zero hr₂
  have hA : quadParamIntA Δ r₁ = A := by
    have hnum : Δ + r₁ ^ 2 = 2 * r₁ * A := by
      dsimp [Δ, r₁]
      ring
    rw [quadParamIntA_def, hnum, Int.mul_ediv_cancel_left A h2r₁]
  have hB : quadParamIntC Δ r₂ = B := by
    have hnum : Δ - r₂ ^ 2 = 2 * r₂ * B := by
      have hsub : (D ^ 2 - B ^ 2) - r₂ ^ 2 = 2 * r₂ * B := by
        dsimp [r₂]
        ring
      dsimp [Δ]
      linarith
    rw [quadParamIntC_def, hnum, Int.mul_ediv_cancel_left B h2r₂]
  have hC : quadParamIntC Δ r₁ = C := by
    have hnum : Δ - r₁ ^ 2 = 2 * r₁ * C := by
      dsimp [Δ, r₁]
      ring
    rw [quadParamIntC_def, hnum, Int.mul_ediv_cancel_left C h2r₁]
  have hD : quadParamIntA Δ r₂ = D := by
    have hnum : Δ + r₂ ^ 2 = 2 * r₂ * D := by
      have hadd : (D ^ 2 - B ^ 2) + r₂ ^ 2 = 2 * r₂ * D := by
        dsimp [r₂]
        ring
      dsimp [Δ]
      linarith
    rw [quadParamIntA_def, hnum, Int.mul_ediv_cancel_left D h2r₂]
  exact ⟨hdvd₁, hdvd₂, hpar₁, hpar₂, hA, hB, hC, hD⟩

/-- Numerical verification for `Δ = 24` with divisors `r₁ = 2` and `r₂ = 4`, yielding
`7 ^ 2 + 1 ^ 2 = 5 ^ 2 + 5 ^ 2 = 50`. -/
theorem example_delta_24 :
    quadParamIntA 24 2 = 7 ∧
    quadParamIntC 24 4 = 1 ∧
    quadParamIntC 24 2 = 5 ∧
    quadParamIntA 24 4 = 5 ∧
    IsEqualPowerSum 2 (quadParamIntA 24 2) (quadParamIntC 24 4)
      (quadParamIntC 24 2) (quadParamIntA 24 4) ∧
    quadParamIntA 24 2 ^ 2 + quadParamIntC 24 4 ^ 2 = 50 := by
  norm_num [quadParamIntA_def, quadParamIntC_def]

/-- Worked odd-`Δ` verification for `Δ = 15` with odd divisors `r₁ = 1` and `r₂ = 3`, yielding
`8 ^ 2 + 1 ^ 2 = 7 ^ 2 + 4 ^ 2 = 65`. -/
theorem example_delta_15_odd :
    quadParamIntA 15 1 = 8 ∧
    quadParamIntC 15 3 = 1 ∧
    quadParamIntC 15 1 = 7 ∧
    quadParamIntA 15 3 = 4 ∧
    IsEqualPowerSum 2 (quadParamIntA 15 1) (quadParamIntC 15 3)
      (quadParamIntC 15 1) (quadParamIntA 15 3) ∧
    quadParamIntA 15 1 ^ 2 + quadParamIntC 15 3 ^ 2 = 65 := by
  norm_num [quadParamIntA_def, quadParamIntC_def]

/-- First numerical verification for `Δ = 1000` with divisors `r₁ = 2` and `r₂ = 4`, yielding
`251 ^ 2 + 123 ^ 2 = 249 ^ 2 + 127 ^ 2`. -/
theorem example_delta_1000_first :
    quadParamIntA 1000 2 = 251 ∧
    quadParamIntC 1000 4 = 123 ∧
    quadParamIntC 1000 2 = 249 ∧
    quadParamIntA 1000 4 = 127 ∧
    IsEqualPowerSum 2 (quadParamIntA 1000 2) (quadParamIntC 1000 4)
      (quadParamIntC 1000 2) (quadParamIntA 1000 4) := by
  norm_num [quadParamIntA_def, quadParamIntC_def]

/-- Second numerical verification for `Δ = 1000` with divisors `r₁ = 10` and `r₂ = 20`, yielding
`55 ^ 2 + 15 ^ 2 = 45 ^ 2 + 35 ^ 2 = 3250`. -/
theorem example_delta_1000_second :
    quadParamIntA 1000 10 = 55 ∧
    quadParamIntC 1000 20 = 15 ∧
    quadParamIntC 1000 10 = 45 ∧
    quadParamIntA 1000 20 = 35 ∧
    IsEqualPowerSum 2 (quadParamIntA 1000 10) (quadParamIntC 1000 20)
      (quadParamIntC 1000 10) (quadParamIntA 1000 20) ∧
    quadParamIntA 1000 10 ^ 2 + quadParamIntC 1000 20 ^ 2 = 3250 := by
  norm_num [quadParamIntA_def, quadParamIntC_def]

private theorem nat_divisor_24_cases :
    ∀ n : Fin 5, 0 < n.1 → (n.1 : ℤ) ∣ 24 →
      (2 * (n.1 : ℤ) ∣ 24 - (n.1 : ℤ) ^ 2 ∧
       2 * (n.1 : ℤ) ∣ 24 + (n.1 : ℤ) ^ 2) →
      n.1 = 2 ∨ n.1 = 4 := by
  decide

/-- Exact classification of positive integer divisors `r` of `24` with `r ≤ Real.sqrt 24`
that satisfy the integer divisibility conditions `2 * r ∣ 24 - r ^ 2` and
`2 * r ∣ 24 + r ^ 2`: they are precisely `{2, 4}`. -/
theorem delta_24_int_divisors_le_sqrt (r : ℤ) (hr : 0 < r) (hdvd : r ∣ 24)
    (hsqrt : (r : ℝ) ≤ Real.sqrt 24) :
    (2 * r ∣ 24 - r ^ 2 ∧ 2 * r ∣ 24 + r ^ 2) ↔
      r ∈ ({2, 4} : Finset ℤ) := by
  constructor
  · intro hdiv
    have hrR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr
    have hsq : (r : ℝ) ^ 2 ≤ 24 := by
      calc (r : ℝ) ^ 2 ≤ (Real.sqrt 24) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg 24]) hsqrt
        _ = 24 := Real.sq_sqrt (by norm_num)
    have hrR5 : (r : ℝ) < 5 := by nlinarith
    have hr5 : r < 5 := Int.cast_lt.mp hrR5
    lift r to ℕ using hr.le with n
    have hn0 : 0 < n := by omega
    have hn5 : n < 5 := by omega
    have hcases := nat_divisor_24_cases ⟨n, hn5⟩ hn0 hdvd hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with rfl | rfl <;> norm_num
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> norm_num

/-- Counterexample showing that for `Δ = 1000`, the even divisor `r = 8 < Real.sqrt 1000` fails
the integer divisibility condition `2 * 8 ∣ 1000 - 8 ^ 2` and produces the non-integer rational
parameter `quadParamC 1000 8 = 117 / 2`. -/
theorem erratum_delta_1000_r_8_counterexample :
    (0 : ℤ) < 8 ∧ (8 : ℤ) ∣ 1000 ∧ (8 : ℝ) < Real.sqrt 1000 ∧
      ¬ ((2 * 8 : ℤ) ∣ 1000 - 8 ^ 2) ∧ quadParamC 1000 8 = 117 / 2 := by
  refine ⟨by norm_num, ⟨125, by norm_num⟩, Real.lt_sqrt_of_sq_lt (by norm_num), by omega, ?_⟩
  rw [quadParamC_def]
  norm_num

private theorem nat_divisor_1000_cases :
    ∀ n : Fin 32, 0 < n.1 → (n.1 : ℤ) ∣ 1000 →
      (2 * (n.1 : ℤ) ∣ 1000 - (n.1 : ℤ) ^ 2 ∧
       2 * (n.1 : ℤ) ∣ 1000 + (n.1 : ℤ) ^ 2) →
      n.1 = 2 ∨ n.1 = 4 ∨ n.1 = 10 ∨ n.1 = 20 := by
  decide

/-- Exact classification of positive integer divisors `r` of `1000` with `r < Real.sqrt 1000`
that satisfy the integer divisibility conditions `2 * r ∣ 1000 - r ^ 2` and
`2 * r ∣ 1000 + r ^ 2`: they are precisely `{2, 4, 10, 20}`. -/
theorem delta_1000_int_divisors_below_sqrt (r : ℤ) (hr : 0 < r) (hdvd : r ∣ 1000)
    (hsqrt : (r : ℝ) < Real.sqrt 1000) :
    (2 * r ∣ 1000 - r ^ 2 ∧ 2 * r ∣ 1000 + r ^ 2) ↔
      r ∈ ({2, 4, 10, 20} : Finset ℤ) := by
  constructor
  · intro hdiv
    have hrR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr
    have hsq : (r : ℝ) ^ 2 < 1000 := by
      calc (r : ℝ) ^ 2 < (Real.sqrt 1000) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg 1000]) hsqrt
        _ = 1000 := Real.sq_sqrt (by norm_num)
    have hrR32 : (r : ℝ) < 32 := by nlinarith
    have hr32 : r < 32 := Int.cast_lt.mp hrR32
    lift r to ℕ using hr.le with n
    have hn0 : 0 < n := by omega
    have hn32 : n < 32 := by omega
    have hcases := nat_divisor_1000_cases ⟨n, hn32⟩ hn0 hdvd hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> norm_num

end Papers.arxiv_2506_19173

end
