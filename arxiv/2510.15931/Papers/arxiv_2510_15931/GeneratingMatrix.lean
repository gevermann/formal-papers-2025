module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Morales, "On higher order Horadam
   3-parameter generalized quaternions", arXiv:2510.15931 (v1),
   https://arxiv.org/abs/2510.15931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15931.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generating Functions and Matrix Generators for Higher-Order Horadam Quaternions

This module formalizes the ordinary and exponential generating functions and the `2 × 2` matrix
generators for higher-order Horadam and generalized Fibonacci 3-parameter generalized quaternions
over `ℍ₃[ℝ, l₁, l₂, l₃]` (`PaperLib.Algebra.ThreeParamQuaternion.Basic`) introduced by Gamaliel
Morales (`arXiv:2510.15931v1`), proved under standard Lean axioms.

We formalize:
* scalar ordinary generating functions for `higherHoradam`, both unconditionally
  as formal power series in `ℝ⟦X⟧` (cleared-denominator and inverted forms) and analytically via
  `HasSum` and `tsum` inside the joint geometric radius of convergence;
* quaternionic ordinary generating functions for `higherHoradamQuat` and `higherGenFibQuat`, both
  unconditionally in `ℍ₃[ℝ, l₁, l₂, l₃]⟦X⟧` using `horadamQuatDenomSeries` and
  `PowerSeries.invOfUnit`, and analytically via `HasSum` and `tsum`;
* unconditional exponential generating functions (`HasSum` and `tsum`) for `higherHoradamQuat` and
  `higherGenFibQuat`;
* the `2 × 2` generator matrix `horadamGenMatrix`, its determinant and trace, its `n`-th power
  formula in terms of `LinearRecurrence.lucasU` (unconditional) and `higherGenFib` (under
  `α ^ s ≠ β ^ s`), the quaternionic state matrix `horadamQuatMatrix` and its factorization, and
  derived addition and duplication identities (both unconditional via `LinearRecurrence.lucasU` and
  under `α ^ s ≠ β ^ s` via `higherGenFib`);
* a division-free counterexample at `(α, β, s, n) = (1, -1, 2, 1)` showing why `α ^ s ≠ β ^ s` is
  necessary in the `U_n(s)` matrix power theorem, together with a joint intended-domain
  non-vacuity benchmark.

## Main declarations

* `Papers.arxiv_2510_15931.scalarDenom_mul_mk_higherHoradam`,
  `Papers.arxiv_2510_15931.mk_higherHoradam_eq_mul_inv`,
  `Papers.arxiv_2510_15931.hasSum_higherHoradam_mul_pow`,
  `Papers.arxiv_2510_15931.tsum_higherHoradam_mul_pow`: scalar ordinary generating functions.
* `Papers.arxiv_2510_15931.horadamQuatDenomSeries`,
  `Papers.arxiv_2510_15931.horadamQuatDenomSeries_mul_mk_higherHoradamQuat`,
  `Papers.arxiv_2510_15931.mk_higherHoradamQuat_eq_binet_series`,
  `Papers.arxiv_2510_15931.hasSum_higherHoradamQuat_mul_pow`,
  `Papers.arxiv_2510_15931.tsum_higherHoradamQuat_mul_pow`,
  `Papers.arxiv_2510_15931.mk_higherGenFibQuat_eq_binet_series`,
  `Papers.arxiv_2510_15931.hasSum_higherGenFibQuat_mul_pow`,
  `Papers.arxiv_2510_15931.tsum_higherGenFibQuat_mul_pow`: quaternionic ordinary generating
  functions.
* `Papers.arxiv_2510_15931.hasSum_higherHoradamQuat_expGenFun`,
  `Papers.arxiv_2510_15931.tsum_higherHoradamQuat_expGenFun`,
  `Papers.arxiv_2510_15931.hasSum_higherGenFibQuat_expGenFun`,
  `Papers.arxiv_2510_15931.tsum_higherGenFibQuat_expGenFun`: exponential generating functions.
* `Papers.arxiv_2510_15931.horadamGenMatrix`,
  `Papers.arxiv_2510_15931.horadamGenMatrix_pow_lucasU`,
  `Papers.arxiv_2510_15931.horadamGenMatrix_pow`,
  `Papers.arxiv_2510_15931.horadamQuatMatrix`,
  `Papers.arxiv_2510_15931.horadamQuatMatrix_eq_mul_pow`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_add_add_one_lucasU`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_add_add_one`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_two_mul_lucasU`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_two_mul`: matrix generators and derived identities.
* `Papers.arxiv_2510_15931.even_order_horadamGenMatrix_pow_counterexample`,
  `Papers.arxiv_2510_15931.intended_domain_higherHoradamQuat_nonvacuous`: boundary
  counterexample and joint intended-domain witness.

## Source correspondence

* `HIGHER_HORADAM.tex` (`arXiv:2510.15931v1`, Section 1 &
  Section 5):
  * Equation `\label{id2}`: `scalarDenom_mul_mk_higherHoradam`, `mk_higherHoradam_eq_mul_inv`,
    `hasSum_higherHoradam_mul_pow`, `tsum_higherHoradam_mul_pow`.
  * Section 5, Theorem 5.1 (unlabelled): `horadamQuatDenomSeries`,
    `constantCoeff_horadamQuatDenomSeries`, `horadamQuatDenomSeries_mul_mk_higherHoradamQuat`,
    `mk_higherHoradamQuat_eq_binet_series`, `hasSum_higherHoradamQuat_mul_pow`,
    `tsum_higherHoradamQuat_mul_pow`.
  * Section 5, Corollary 5.2 (unlabelled): `mk_higherGenFibQuat_eq_binet_series`,
    `hasSum_higherGenFibQuat_mul_pow`, `tsum_higherGenFibQuat_mul_pow`.
  * Section 5, Theorem 5.3 (unlabelled): `hasSum_higherHoradamQuat_expGenFun`,
    `tsum_higherHoradamQuat_expGenFun`, `hasSum_higherGenFibQuat_expGenFun`,
    `tsum_higherGenFibQuat_expGenFun`.
  * Equation `\label{mat}`: `horadamGenMatrix`, `det_horadamGenMatrix`, `trace_horadamGenMatrix`.
  * Theorem 5.4: `horadamGenMatrix_pow_lucasU`, `horadamGenMatrix_pow`.
  * Theorem 5.5: `horadamQuatMatrix`, `horadamQuatMatrix_eq_mul_pow`.
  * Section 5, Corollaries 5.6 and 5.7 (unlabelled): `higherHoradamQuat_add_add_one_lucasU`,
    `higherHoradamQuat_add_add_one`, `higherHoradamQuat_two_mul_lucasU`,
    `higherHoradamQuat_two_mul`.

## Formalization Notes

* In Section 5, Theorem 5.4 and Corollaries 5.6–5.7 of `HIGHER_HORADAM.tex`
  (`arXiv:2510.15931v1`), the standing hypotheses `α ≠ 0`, `β ≠ 0`, `α ≠ β`, and `s ≥ 1` do not
  prevent `α ^ s = β ^ s` for even `s` when `β = -α`; at `(α, β, s, n) = (1, -1, 2, 1)`, the
  `(1, 0)` entry of `H(2) ^ 1` is `1`, whereas `U_1(2)` vanishes
  (`even_order_horadamGenMatrix_pow_counterexample`). The unconditional identities hold using
  `LinearRecurrence.lucasU` (`horadamGenMatrix_pow_lucasU`,
  `higherHoradamQuat_add_add_one_lucasU`, `higherHoradamQuat_two_mul_lucasU`), and the
  `higherGenFib` forms hold under `α ^ s ≠ β ^ s` (`horadamGenMatrix_pow`,
  `higherHoradamQuat_add_add_one`, `higherHoradamQuat_two_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2510_15931

open PaperLib
open scoped PaperLib.ThreeParamQuaternion PowerSeries

/-! ### Part 1: Scalar ordinary generating functions -/

private lemma scalarDenom_coeff_mul (p q : ℝ) (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 2)
        ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * f) =
      PowerSeries.coeff (n + 2) f - p * PowerSeries.coeff (n + 1) f +
        q * PowerSeries.coeff n f := by
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul]

/-- Unconditional cleared-denominator formal power series identity for the scalar higher-order
Horadam sequence `W_n(s)` in `ℝ⟦X⟧`. -/
theorem scalarDenom_mul_mk_higherHoradam (W₀ W₁ α β : ℝ) (s : ℕ) :
    (1 - PowerSeries.C (α ^ s + β ^ s) * PowerSeries.X +
        PowerSeries.C ((α * β) ^ s) * PowerSeries.X ^ 2) *
      PowerSeries.mk (higherHoradam W₀ W₁ α β s) =
    PowerSeries.C (higherHoradam W₀ W₁ α β s 0) +
      PowerSeries.C (higherHoradam W₀ W₁ α β s 1 -
        (α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 0) * PowerSeries.X := by
  ext n
  cases n with
  | zero =>
    simp [add_mul, sub_mul, mul_assoc]
  | succ n =>
    cases n with
    | zero =>
      simp only [zero_add, add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_mul_X]
      have hX2 : PowerSeries.coeff 1
          (PowerSeries.X ^ 2 * PowerSeries.mk (higherHoradam W₀ W₁ α β s)) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [hX2, mul_zero, add_zero]
    | succ n =>
      rw [scalarDenom_coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero (n + 1)), zero_add,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero n)]
      rw [higherHoradam_add_two]
      ring

/-- Unconditional inverted formal power series identity for `higherHoradam W₀ W₁ α β s` in
`ℝ⟦X⟧`. -/
theorem mk_higherHoradam_eq_mul_inv (W₀ W₁ α β : ℝ) (s : ℕ) :
    PowerSeries.mk (higherHoradam W₀ W₁ α β s) =
      (PowerSeries.C (higherHoradam W₀ W₁ α β s 0) +
        PowerSeries.C (higherHoradam W₀ W₁ α β s 1 -
          (α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 0) * PowerSeries.X) *
      (1 - PowerSeries.C (α ^ s + β ^ s) * PowerSeries.X +
        PowerSeries.C ((α * β) ^ s) * PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr ?_
  · simp
  · rw [mul_comm]
    exact scalarDenom_mul_mk_higherHoradam W₀ W₁ α β s

/-- Analytic ordinary generating function (`HasSum`) for the scalar higher-order Horadam sequence
`W_n(s)` inside the joint geometric convergence disk `|α ^ s * lam| < 1`, `|β ^ s * lam| < 1`. -/
theorem hasSum_higherHoradam_mul_pow (W₀ W₁ : ℝ) {α β : ℝ} {s : ℕ} {lam : ℝ}
    (hα : |α ^ s * lam| < 1) (hβ : |β ^ s * lam| < 1) :
    HasSum (fun n : ℕ ↦ higherHoradam W₀ W₁ α β s n * lam ^ n)
      ((higherHoradam W₀ W₁ α β s 0 +
          (higherHoradam W₀ W₁ α β s 1 -
            (α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 0) * lam) /
        (1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2)) := by
  set denW : ℝ := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set A : ℝ := horadamCoeffA W₀ W₁ β
  set B : ℝ := horadamCoeffB W₀ W₁ α
  have h1α : 1 - α ^ s * lam ≠ 0 := by linarith [(abs_lt.mp hα).2]
  have h1β : 1 - β ^ s * lam ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have hgα : HasSum (fun n : ℕ ↦ (A / denW) * (α ^ s * lam) ^ n)
      ((A / denW) * (1 - α ^ s * lam)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one hα).mul_left (A / denW)
  have hgβ : HasSum (fun n : ℕ ↦ (B / denW) * (β ^ s * lam) ^ n)
      ((B / denW) * (1 - β ^ s * lam)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one hβ).mul_left (B / denW)
  have hsum : HasSum (fun n : ℕ ↦ higherHoradam W₀ W₁ α β s n * lam ^ n)
      ((A / denW) * (1 - α ^ s * lam)⁻¹ - (B / denW) * (1 - β ^ s * lam)⁻¹) := by
    refine (hgα.sub hgβ).congr_fun fun n ↦ ?_
    rw [higherHoradam_def]
    simp only [A, B, denW, mul_pow, ← pow_mul]
    ring
  convert hsum using 1
  by_cases hden : denW = 0
  · have hW0 : higherHoradam W₀ W₁ α β s 0 = 0 := by
      rw [higherHoradam_def]
      change (A * α ^ (s * 0) - B * β ^ (s * 0)) / denW = 0
      rw [hden, div_zero]
    have hW1 : higherHoradam W₀ W₁ α β s 1 = 0 := by
      rw [higherHoradam_def]
      change (A * α ^ (s * 1) - B * β ^ (s * 1)) / denW = 0
      rw [hden, div_zero]
    simp [hW0, hW1, hden]
  · have hfac : 1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2 =
        (1 - α ^ s * lam) * (1 - β ^ s * lam) := by
      rw [mul_pow]; ring
    rw [hfac, higherHoradam_def, higherHoradam_def]
    change ((A * α ^ (s * 0) - B * β ^ (s * 0)) / denW +
        ((A * α ^ (s * 1) - B * β ^ (s * 1)) / denW -
          (α ^ s + β ^ s) * ((A * α ^ (s * 0) - B * β ^ (s * 0)) / denW)) * lam) /
        ((1 - α ^ s * lam) * (1 - β ^ s * lam)) =
      (A / denW) * (1 - α ^ s * lam)⁻¹ - (B / denW) * (1 - β ^ s * lam)⁻¹
    field_simp [hden, h1α, h1β]
    ring

/-- Analytic ordinary generating function (`tsum`) for the scalar higher-order Horadam sequence
`W_n(s)` under `|α ^ s * lam| < 1` and `|β ^ s * lam| < 1`. -/
theorem tsum_higherHoradam_mul_pow (W₀ W₁ : ℝ) {α β : ℝ} {s : ℕ} {lam : ℝ}
    (hα : |α ^ s * lam| < 1) (hβ : |β ^ s * lam| < 1) :
    (∑' n : ℕ, higherHoradam W₀ W₁ α β s n * lam ^ n) =
      (higherHoradam W₀ W₁ α β s 0 +
          (higherHoradam W₀ W₁ α β s 1 -
            (α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 0) * lam) /
        (1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2) :=
  (hasSum_higherHoradam_mul_pow W₀ W₁ hα hβ).tsum_eq

/-! ### Part 2: Quaternionic ordinary generating functions -/

/-- Characteristic denominator formal power series
`1 - (α^s + β^s) • X + (α β)^s • X^2` in `ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧`. -/
noncomputable def horadamQuatDenomSeries (α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧ :=
  1 - (α ^ s + β ^ s) • PowerSeries.X + (α * β) ^ s • PowerSeries.X ^ 2

/-- Definitional formula for `horadamQuatDenomSeries`. -/
theorem horadamQuatDenomSeries_def (α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    horadamQuatDenomSeries α β l₁ l₂ l₃ s =
      1 - (α ^ s + β ^ s) • PowerSeries.X + (α * β) ^ s • PowerSeries.X ^ 2 := rfl

/-- The constant coefficient of `horadamQuatDenomSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_horadamQuatDenomSeries (α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    PowerSeries.constantCoeff (horadamQuatDenomSeries α β l₁ l₂ l₃ s) = 1 := by
  simp [horadamQuatDenomSeries_def]

private lemma smul_powerSeries_eq_C_mul {l₁ l₂ l₃ : ℝ} (r : ℝ)
    (f : ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧) :
    r • f = PowerSeries.C (r : ℍ₃[ℝ, l₁, l₂, l₃]) * f := by
  ext n <;> simp [ThreeParamQuaternion.coe_mul_eq_smul]

private lemma horadamQuatDenomSeries_eq_C (α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    horadamQuatDenomSeries α β l₁ l₂ l₃ s =
      1 - PowerSeries.C ((α ^ s + β ^ s : ℝ) : ℍ₃[ℝ, l₁, l₂, l₃]) * PowerSeries.X +
        PowerSeries.C (((α * β) ^ s : ℝ) : ℍ₃[ℝ, l₁, l₂, l₃]) *
          PowerSeries.X ^ 2 := by
  rw [horadamQuatDenomSeries_def, smul_powerSeries_eq_C_mul, smul_powerSeries_eq_C_mul]

private lemma horadamQuatDenomSeries_comm (α β l₁ l₂ l₃ : ℝ) (s : ℕ)
    (f : ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧) :
    horadamQuatDenomSeries α β l₁ l₂ l₃ s * f = f * horadamQuatDenomSeries α β l₁ l₂ l₃ s := by
  have hC : ∀ (r : ℝ) (g : ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧),
      PowerSeries.C (r : ℍ₃[ℝ, l₁, l₂, l₃]) * g =
        g * PowerSeries.C (r : ℍ₃[ℝ, l₁, l₂, l₃]) := by
    intro r g
    ext n <;> simp [ThreeParamQuaternion.coe_mul_eq_smul, ThreeParamQuaternion.mul_coe_eq_smul]
  have hX : ∀ (g : ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧),
      PowerSeries.X * g = g * PowerSeries.X := by
    intro g
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n => simp
  have hX2 : ∀ (g : ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧),
      PowerSeries.X ^ 2 * g = g * PowerSeries.X ^ 2 := by
    intro g
    rw [sq, mul_assoc, hX, ← mul_assoc, hX, mul_assoc]
  rw [horadamQuatDenomSeries_eq_C]
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, mul_assoc]
  rw [hX f, ← mul_assoc _ f PowerSeries.X, hC _ f, mul_assoc, hX2 f, ← mul_assoc _ f _, hC _ f,
    mul_assoc]

private lemma horadamQuatDenomSeries_coeff_mul (α β l₁ l₂ l₃ : ℝ) (s : ℕ)
    (f : ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 2) (horadamQuatDenomSeries α β l₁ l₂ l₃ s * f) =
      PowerSeries.coeff (n + 2) f - (α ^ s + β ^ s) • PowerSeries.coeff (n + 1) f +
        (α * β) ^ s • PowerSeries.coeff n f := by
  rw [horadamQuatDenomSeries_eq_C]
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul,
    ThreeParamQuaternion.coe_mul_eq_smul]

/-- Unconditional cleared-denominator formal power series identity for `higherHoradamQuat` in
`ℍ₃[ℝ,l₁,l₂,l₃]⟦X⟧`. -/
theorem horadamQuatDenomSeries_mul_mk_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    horadamQuatDenomSeries α β l₁ l₂ l₃ s *
        PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s) =
      PowerSeries.C (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0) +
        PowerSeries.C (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 -
          (α ^ s + β ^ s) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0) * PowerSeries.X := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [horadamQuatDenomSeries_eq_C]
    simp [add_mul, sub_mul, mul_assoc]
  | succ n =>
    cases n with
    | zero =>
      rw [horadamQuatDenomSeries_eq_C]
      simp only [zero_add, add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_mul_X,
        ThreeParamQuaternion.coe_mul_eq_smul]
      have hX2 : PowerSeries.coeff 1
          (PowerSeries.X ^ 2 * PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s)) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [hX2, smul_zero, add_zero]
    | succ n =>
      rw [horadamQuatDenomSeries_coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero (n + 1)), zero_add, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), higherHoradamQuat_add_two]
      abel

/-- Unconditional Binet generating-function identity for `higherHoradamQuat` in
`ℍ₃[ℝ, l₁, l₂, l₃]⟦X⟧` via `PowerSeries.invOfUnit`. -/
theorem mk_higherHoradamQuat_eq_binet_series (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s) =
      ((1 / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        (PowerSeries.C
            (horadamCoeffA W₀ W₁ β • thetaQuat l₁ l₂ l₃ α s -
              horadamCoeffB W₀ W₁ α • thetaQuat l₁ l₂ l₃ β s) -
          PowerSeries.C
            ((horadamCoeffA W₀ W₁ β * β ^ s) • thetaQuat l₁ l₂ l₃ α s -
              (horadamCoeffB W₀ W₁ α * α ^ s) • thetaQuat l₁ l₂ l₃ β s) *
            PowerSeries.X)) *
        PowerSeries.invOfUnit (horadamQuatDenomSeries α β l₁ l₂ l₃ s) 1 := by
  set denW : ℝ := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set A : ℝ := horadamCoeffA W₀ W₁ β
  set B : ℝ := horadamCoeffB W₀ W₁ α
  have hnum0 : higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0 =
      (1 / denW) • (A • thetaQuat l₁ l₂ l₃ α s - B • thetaQuat l₁ l₂ l₃ β s) := by
    rw [higherHoradamQuat_eq_binet]
    simp [A, B, denW]
  have hnum1 : higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 -
        (α ^ s + β ^ s) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0 =
      -((1 / denW) •
        ((A * β ^ s) • thetaQuat l₁ l₂ l₃ α s - (B * α ^ s) • thetaQuat l₁ l₂ l₃ β s)) := by
    rw [higherHoradamQuat_eq_binet, higherHoradamQuat_eq_binet]
    simp only [mul_zero, pow_zero, mul_one]
    ext <;> simp [A, B, denW] <;> ring
  have hnum :
      PowerSeries.C (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0) +
        PowerSeries.C (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 -
          (α ^ s + β ^ s) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0) * PowerSeries.X =
      (1 / denW) •
        (PowerSeries.C (A • thetaQuat l₁ l₂ l₃ α s - B • thetaQuat l₁ l₂ l₃ β s) -
          PowerSeries.C
            ((A * β ^ s) • thetaQuat l₁ l₂ l₃ α s - (B * α ^ s) • thetaQuat l₁ l₂ l₃ β s) *
            PowerSeries.X) := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => simp [hnum0]
    | succ n =>
      cases n with
      | zero =>
        simp only [zero_add, map_add, map_sub, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
          PowerSeries.coeff_succ_mul_X, zero_add, PowerSeries.coeff_smul, hnum1]
        ext <;> simp <;> ring
      | succ n =>
        simp only [map_add, map_sub, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
          PowerSeries.coeff_succ_mul_X, zero_add, PowerSeries.coeff_smul, sub_zero, smul_zero]
  have hmul :
      PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s) *
          horadamQuatDenomSeries α β l₁ l₂ l₃ s =
        (1 / denW) •
          (PowerSeries.C (A • thetaQuat l₁ l₂ l₃ α s - B • thetaQuat l₁ l₂ l₃ β s) -
            PowerSeries.C
              ((A * β ^ s) • thetaQuat l₁ l₂ l₃ α s - (B * α ^ s) • thetaQuat l₁ l₂ l₃ β s) *
              PowerSeries.X) := by
    rw [← horadamQuatDenomSeries_comm, horadamQuatDenomSeries_mul_mk_higherHoradamQuat, hnum]
  calc
    PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s)
      = PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s) *
          (horadamQuatDenomSeries α β l₁ l₂ l₃ s *
            PowerSeries.invOfUnit (horadamQuatDenomSeries α β l₁ l₂ l₃ s) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
    _ = (PowerSeries.mk (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s) *
          horadamQuatDenomSeries α β l₁ l₂ l₃ s) *
          PowerSeries.invOfUnit (horadamQuatDenomSeries α β l₁ l₂ l₃ s) 1 := by
        rw [mul_assoc]
    _ = _ := by rw [hmul]

/-- Analytic ordinary generating function (`HasSum`) for `higherHoradamQuat` over `ℝ` under
`|α ^ s * lam| < 1` and `|β ^ s * lam| < 1`. -/
theorem hasSum_higherHoradamQuat_mul_pow (W₀ W₁ : ℝ) {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    {s : ℕ} {lam : ℝ} (hα : |α ^ s * lam| < 1) (hβ : |β ^ s * lam| < 1) :
    HasSum (fun n : ℕ ↦ (lam ^ n) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n)
      ((1 / ((horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) *
          (1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2))) •
        ((horadamCoeffA W₀ W₁ β • thetaQuat l₁ l₂ l₃ α s -
            horadamCoeffB W₀ W₁ α • thetaQuat l₁ l₂ l₃ β s) -
          lam • ((horadamCoeffA W₀ W₁ β * β ^ s) • thetaQuat l₁ l₂ l₃ α s -
            (horadamCoeffB W₀ W₁ α * α ^ s) • thetaQuat l₁ l₂ l₃ β s))) := by
  set denW : ℝ := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set A : ℝ := horadamCoeffA W₀ W₁ β
  set B : ℝ := horadamCoeffB W₀ W₁ α
  have h1α : 1 - α ^ s * lam ≠ 0 := by linarith [(abs_lt.mp hα).2]
  have h1β : 1 - β ^ s * lam ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have hgα : HasSum (fun n : ℕ ↦ ((A / denW) * (α ^ s * lam) ^ n) • thetaQuat l₁ l₂ l₃ α s)
      (((A / denW) * (1 - α ^ s * lam)⁻¹) • thetaQuat l₁ l₂ l₃ α s) :=
    _root_.HasSum.smul_const
      ((hasSum_geometric_of_abs_lt_one hα).mul_left (A / denW)) (thetaQuat l₁ l₂ l₃ α s)
  have hgβ : HasSum (fun n : ℕ ↦ ((B / denW) * (β ^ s * lam) ^ n) • thetaQuat l₁ l₂ l₃ β s)
      (((B / denW) * (1 - β ^ s * lam)⁻¹) • thetaQuat l₁ l₂ l₃ β s) :=
    _root_.HasSum.smul_const
      ((hasSum_geometric_of_abs_lt_one hβ).mul_left (B / denW)) (thetaQuat l₁ l₂ l₃ β s)
  have hsum : HasSum (fun n : ℕ ↦ (lam ^ n) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n)
      (((A / denW) * (1 - α ^ s * lam)⁻¹) • thetaQuat l₁ l₂ l₃ α s -
        ((B / denW) * (1 - β ^ s * lam)⁻¹) • thetaQuat l₁ l₂ l₃ β s) := by
    refine (hgα.sub hgβ).congr_fun fun n ↦ ?_
    rw [higherHoradamQuat_eq_binet]
    simp only [A, B, denW, mul_pow, ← pow_mul]
    ext <;> simp <;> ring
  convert hsum using 1
  by_cases hden : denW = 0
  · simp [denW, hden]
  · have hfac : 1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2 =
        (1 - α ^ s * lam) * (1 - β ^ s * lam) := by
      rw [mul_pow]; ring
    have hq_id : ∀ x y : ℝ,
        (1 / (denW * ((1 - α ^ s * lam) * (1 - β ^ s * lam)))) *
            ((A * x - B * y) - lam * (A * β ^ s * x - B * α ^ s * y)) =
          (A / denW) * (1 - α ^ s * lam)⁻¹ * x -
            (B / denW) * (1 - β ^ s * lam)⁻¹ * y := by
      intro x y
      have h1 : (A * x - B * y) - lam * (A * β ^ s * x - B * α ^ s * y) =
          A * x * (1 - β ^ s * lam) - B * y * (1 - α ^ s * lam) := by ring
      rw [h1, one_div, mul_inv, mul_inv]
      have hsub1 : (A * x * (1 - β ^ s * lam) - B * y * (1 - α ^ s * lam)) *
          (denW⁻¹ * ((1 - α ^ s * lam)⁻¹ * (1 - β ^ s * lam)⁻¹)) =
          (denW⁻¹ * ((1 - α ^ s * lam)⁻¹ * (1 - β ^ s * lam)⁻¹)) *
            (A * x * (1 - β ^ s * lam) - B * y * (1 - α ^ s * lam)) := by ring
      rw [mul_comm (denW⁻¹ * _), hsub1]
      calc
        denW⁻¹ * ((1 - α ^ s * lam)⁻¹ * (1 - β ^ s * lam)⁻¹) *
            (A * x * (1 - β ^ s * lam) - B * y * (1 - α ^ s * lam))
          = (A / denW) * (1 - α ^ s * lam)⁻¹ * x * ((1 - β ^ s * lam) * (1 - β ^ s * lam)⁻¹) -
            (B / denW) * (1 - β ^ s * lam)⁻¹ * y * ((1 - α ^ s * lam) * (1 - α ^ s * lam)⁻¹) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
        _ = (A / denW) * (1 - α ^ s * lam)⁻¹ * x -
            (B / denW) * (1 - β ^ s * lam)⁻¹ * y := by
            rw [mul_inv_cancel₀ h1β, mul_inv_cancel₀ h1α, mul_one, mul_one]
    rw [hfac]
    ext
    · simpa only [ThreeParamQuaternion.re_smul, ThreeParamQuaternion.re_sub, re_thetaQuat,
        smul_eq_mul] using hq_id 1 1
    · simpa only [ThreeParamQuaternion.im₁_smul, ThreeParamQuaternion.im₁_sub, im₁_thetaQuat,
        smul_eq_mul] using hq_id (α ^ s) (β ^ s)
    · simpa only [ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₂_sub, im₂_thetaQuat,
        smul_eq_mul] using hq_id (α ^ (2 * s)) (β ^ (2 * s))
    · simpa only [ThreeParamQuaternion.im₃_smul, ThreeParamQuaternion.im₃_sub, im₃_thetaQuat,
        smul_eq_mul] using hq_id (α ^ (3 * s)) (β ^ (3 * s))

/-- Analytic ordinary generating function (`tsum`) for `higherHoradamQuat` over `ℝ` under
`|α ^ s * lam| < 1` and `|β ^ s * lam| < 1`. -/
theorem tsum_higherHoradamQuat_mul_pow (W₀ W₁ : ℝ) {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    {s : ℕ} {lam : ℝ} (hα : |α ^ s * lam| < 1) (hβ : |β ^ s * lam| < 1) :
    (∑' n : ℕ, (lam ^ n) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) =
      (1 / ((horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) *
          (1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2))) •
        ((horadamCoeffA W₀ W₁ β • thetaQuat l₁ l₂ l₃ α s -
            horadamCoeffB W₀ W₁ α • thetaQuat l₁ l₂ l₃ β s) -
          lam • ((horadamCoeffA W₀ W₁ β * β ^ s) • thetaQuat l₁ l₂ l₃ α s -
            (horadamCoeffB W₀ W₁ α * α ^ s) • thetaQuat l₁ l₂ l₃ β s)) :=
  (hasSum_higherHoradamQuat_mul_pow W₀ W₁ l₁ l₂ l₃ hα hβ).tsum_eq

/-- Unconditional Binet generating-function identity for `higherGenFibQuat` in
`ℍ₃[ℝ, l₁, l₂, l₃]⟦X⟧`. -/
theorem mk_higherGenFibQuat_eq_binet_series (α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    PowerSeries.mk (higherGenFibQuat α β l₁ l₂ l₃ s) =
      ((1 / (α ^ s - β ^ s)) •
        (PowerSeries.C (thetaQuat l₁ l₂ l₃ α s - thetaQuat l₁ l₂ l₃ β s) -
          PowerSeries.C (β ^ s • thetaQuat l₁ l₂ l₃ α s - α ^ s • thetaQuat l₁ l₂ l₃ β s) *
            PowerSeries.X)) *
        PowerSeries.invOfUnit (horadamQuatDenomSeries α β l₁ l₂ l₃ s) 1 := by
  have h := mk_higherHoradamQuat_eq_binet_series 0 1 α β l₁ l₂ l₃ s
  have hseq : higherHoradamQuat 0 1 α β l₁ l₂ l₃ s = higherGenFibQuat α β l₁ l₂ l₃ s := by
    funext n
    exact higherHoradamQuat_zero_one α β l₁ l₂ l₃ s n
  rw [hseq] at h
  simpa [horadamCoeffA_def, horadamCoeffB_def] using h

/-- Analytic ordinary generating function (`HasSum`) for `higherGenFibQuat` over `ℝ` under
`|α ^ s * lam| < 1` and `|β ^ s * lam| < 1`. -/
theorem hasSum_higherGenFibQuat_mul_pow {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    {s : ℕ} {lam : ℝ} (hα : |α ^ s * lam| < 1) (hβ : |β ^ s * lam| < 1) :
    HasSum (fun n : ℕ ↦ (lam ^ n) • higherGenFibQuat α β l₁ l₂ l₃ s n)
      ((1 / ((α ^ s - β ^ s) * (1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2))) •
        ((thetaQuat l₁ l₂ l₃ α s - thetaQuat l₁ l₂ l₃ β s) -
          lam • (β ^ s • thetaQuat l₁ l₂ l₃ α s - α ^ s • thetaQuat l₁ l₂ l₃ β s))) := by
  have h := hasSum_higherHoradamQuat_mul_pow 0 1 l₁ l₂ l₃ hα hβ
  simpa [higherHoradamQuat_zero_one, horadamCoeffA_def, horadamCoeffB_def] using h

/-- Analytic ordinary generating function (`tsum`) for `higherGenFibQuat` over `ℝ` under
`|α ^ s * lam| < 1` and `|β ^ s * lam| < 1`. -/
theorem tsum_higherGenFibQuat_mul_pow {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    {s : ℕ} {lam : ℝ} (hα : |α ^ s * lam| < 1) (hβ : |β ^ s * lam| < 1) :
    (∑' n : ℕ, (lam ^ n) • higherGenFibQuat α β l₁ l₂ l₃ s n) =
      (1 / ((α ^ s - β ^ s) * (1 - (α ^ s + β ^ s) * lam + (α * β) ^ s * lam ^ 2))) •
        ((thetaQuat l₁ l₂ l₃ α s - thetaQuat l₁ l₂ l₃ β s) -
          lam • (β ^ s • thetaQuat l₁ l₂ l₃ α s - α ^ s • thetaQuat l₁ l₂ l₃ β s)) :=
  (hasSum_higherGenFibQuat_mul_pow l₁ l₂ l₃ hα hβ).tsum_eq

/-! ### Part 3: Exponential generating functions -/

/-- Unconditional exponential generating function (`HasSum`) for `higherHoradamQuat` over `ℝ`. -/
theorem hasSum_higherHoradamQuat_expGenFun (W₀ W₁ α β l₁ l₂ l₃ lam : ℝ) (s : ℕ) :
    HasSum
      (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℝ)) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n)
      ((1 / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        ((horadamCoeffA W₀ W₁ β * Real.exp (α ^ s * lam)) • thetaQuat l₁ l₂ l₃ α s -
          (horadamCoeffB W₀ W₁ α * Real.exp (β ^ s * lam)) • thetaQuat l₁ l₂ l₃ β s)) := by
  set denW : ℝ := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set A : ℝ := horadamCoeffA W₀ W₁ β
  set B : ℝ := horadamCoeffB W₀ W₁ α
  have hexpα : HasSum (fun n : ℕ ↦ (α ^ s * lam) ^ n / (n.factorial : ℝ))
      (Real.exp (α ^ s * lam)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (α ^ s * lam)
  have hexpβ : HasSum (fun n : ℕ ↦ (β ^ s * lam) ^ n / (n.factorial : ℝ))
      (Real.exp (β ^ s * lam)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (β ^ s * lam)
  have hα : HasSum
      (fun n : ℕ ↦ ((A / denW) * ((α ^ s * lam) ^ n / (n.factorial : ℝ))) •
        thetaQuat l₁ l₂ l₃ α s)
      (((A / denW) * Real.exp (α ^ s * lam)) • thetaQuat l₁ l₂ l₃ α s) :=
    _root_.HasSum.smul_const (hexpα.mul_left (A / denW)) (thetaQuat l₁ l₂ l₃ α s)
  have hβ : HasSum
      (fun n : ℕ ↦ ((B / denW) * ((β ^ s * lam) ^ n / (n.factorial : ℝ))) •
        thetaQuat l₁ l₂ l₃ β s)
      (((B / denW) * Real.exp (β ^ s * lam)) • thetaQuat l₁ l₂ l₃ β s) :=
    _root_.HasSum.smul_const (hexpβ.mul_left (B / denW)) (thetaQuat l₁ l₂ l₃ β s)
  have hsum : HasSum
      (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℝ)) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n)
      (((A / denW) * Real.exp (α ^ s * lam)) • thetaQuat l₁ l₂ l₃ α s -
        ((B / denW) * Real.exp (β ^ s * lam)) • thetaQuat l₁ l₂ l₃ β s) := by
    refine (hα.sub hβ).congr_fun fun n ↦ ?_
    rw [higherHoradamQuat_eq_binet]
    simp only [A, B, denW, mul_pow, ← pow_mul]
    ext <;> simp <;> ring
  convert hsum using 1
  ext <;> simp [A, B, denW] <;> ring

/-- Unconditional exponential generating function (`tsum`) for `higherHoradamQuat` over `ℝ`. -/
theorem tsum_higherHoradamQuat_expGenFun (W₀ W₁ α β l₁ l₂ l₃ lam : ℝ) (s : ℕ) :
    (∑' n : ℕ, (lam ^ n / (n.factorial : ℝ)) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) =
      (1 / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        ((horadamCoeffA W₀ W₁ β * Real.exp (α ^ s * lam)) • thetaQuat l₁ l₂ l₃ α s -
          (horadamCoeffB W₀ W₁ α * Real.exp (β ^ s * lam)) • thetaQuat l₁ l₂ l₃ β s) :=
  (hasSum_higherHoradamQuat_expGenFun W₀ W₁ α β l₁ l₂ l₃ lam s).tsum_eq

/-- Unconditional exponential generating function (`HasSum`) for `higherGenFibQuat` over `ℝ`. -/
theorem hasSum_higherGenFibQuat_expGenFun (α β l₁ l₂ l₃ lam : ℝ) (s : ℕ) :
    HasSum
      (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℝ)) • higherGenFibQuat α β l₁ l₂ l₃ s n)
      ((1 / (α ^ s - β ^ s)) •
        (Real.exp (α ^ s * lam) • thetaQuat l₁ l₂ l₃ α s -
          Real.exp (β ^ s * lam) • thetaQuat l₁ l₂ l₃ β s)) := by
  have h := hasSum_higherHoradamQuat_expGenFun 0 1 α β l₁ l₂ l₃ lam s
  simpa [higherHoradamQuat_zero_one, horadamCoeffA_def, horadamCoeffB_def] using h

/-- Unconditional exponential generating function (`tsum`) for `higherGenFibQuat` over `ℝ`. -/
theorem tsum_higherGenFibQuat_expGenFun (α β l₁ l₂ l₃ lam : ℝ) (s : ℕ) :
    (∑' n : ℕ, (lam ^ n / (n.factorial : ℝ)) • higherGenFibQuat α β l₁ l₂ l₃ s n) =
      (1 / (α ^ s - β ^ s)) •
        (Real.exp (α ^ s * lam) • thetaQuat l₁ l₂ l₃ α s -
          Real.exp (β ^ s * lam) • thetaQuat l₁ l₂ l₃ β s) :=
  (hasSum_higherGenFibQuat_expGenFun α β l₁ l₂ l₃ lam s).tsum_eq

/-! ### Part 4: Matrix generators and matrix-power identities -/

/-- The `2 × 2` higher-order Horadam generator matrix
`H(s) = [[α^s + β^s, -(α β)^s], [1, 0]]`. -/
def horadamGenMatrix (α β : ℝ) (s : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α ^ s + β ^ s, -((α * β) ^ s)], ![1, 0]]

/-- Definitional formula for `horadamGenMatrix`. -/
theorem horadamGenMatrix_def (α β : ℝ) (s : ℕ) :
    horadamGenMatrix α β s = Matrix.of ![![α ^ s + β ^ s, -((α * β) ^ s)], ![1, 0]] := rfl

@[simp, grind =]
theorem horadamGenMatrix_zero_zero (α β : ℝ) (s : ℕ) :
    horadamGenMatrix α β s 0 0 = α ^ s + β ^ s := rfl

@[simp, grind =]
theorem horadamGenMatrix_zero_one (α β : ℝ) (s : ℕ) :
    horadamGenMatrix α β s 0 1 = -((α * β) ^ s) := rfl

@[simp, grind =]
theorem horadamGenMatrix_one_zero (α β : ℝ) (s : ℕ) :
    horadamGenMatrix α β s 1 0 = 1 := rfl

@[simp, grind =]
theorem horadamGenMatrix_one_one (α β : ℝ) (s : ℕ) :
    horadamGenMatrix α β s 1 1 = 0 := rfl

/-- Determinant `(α β)^s` of the higher-order Horadam generator matrix `H(s)`. -/
theorem det_horadamGenMatrix (α β : ℝ) (s : ℕ) :
    Matrix.det (horadamGenMatrix α β s) = (α * β) ^ s := by
  rw [Matrix.det_fin_two]
  simp

/-- Trace `α^s + β^s` of the higher-order Horadam generator matrix `H(s)`. -/
theorem trace_horadamGenMatrix (α β : ℝ) (s : ℕ) :
    Matrix.trace (horadamGenMatrix α β s) = α ^ s + β ^ s := by
  rw [Matrix.trace_fin_two]
  simp

/-- Unconditional `n`-th power formula (`1 ≤ n`) for `horadamGenMatrix α β s` expressed in terms of
`LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s)`. -/
theorem horadamGenMatrix_pow_lucasU (α β : ℝ) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    horadamGenMatrix α β s ^ n =
      Matrix.of
        ![![LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 1),
            -((α * β) ^ s * LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n)],
          ![LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n,
            -((α * β) ^ s * LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n - 1))]] := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearRecurrence.lucasU_add_two]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, LinearRecurrence.lucasU_add_two] <;> ring

/-- Distinct-root `n`-th power formula (`1 ≤ n`, `α ^ s ≠ β ^ s`) for the higher-order Horadam
generator matrix `horadamGenMatrix α β s` in terms of `higherGenFib α β s`. -/
theorem horadamGenMatrix_pow {α β : ℝ} {s : ℕ} (hαβs : α ^ s ≠ β ^ s) {n : ℕ} (hn : 1 ≤ n) :
    horadamGenMatrix α β s ^ n =
      Matrix.of
        ![![higherGenFib α β s (n + 1), -((α * β) ^ s * higherGenFib α β s n)],
          ![higherGenFib α β s n, -((α * β) ^ s * higherGenFib α β s (n - 1))]] := by
  rw [horadamGenMatrix_pow_lucasU α β s hn]
  simp only [higherGenFib_eq_lucasU hαβs]

/-- Division-free counterexample at `(α, β, s, n) = (1, -1, 2, 1)` showing that the `U_n(s)` matrix
power formula fails when `α ^ s = β ^ s` even though `α ≠ 0`, `β ≠ 0`, `α ≠ β`, and `1 ≤ s`. -/
theorem even_order_horadamGenMatrix_pow_counterexample :
    (1 : ℝ) ≠ 0 ∧ (-1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ -1 ∧ 1 ≤ (2 : ℕ) ∧ (1 : ℝ) ^ 2 = (-1 : ℝ) ^ 2 ∧
      ∀ invDenU : ℝ,
        let u : ℕ → ℝ := fun k ↦ invDenU * ((1 : ℝ) ^ (2 * k) - (-1 : ℝ) ^ (2 * k))
        (horadamGenMatrix 1 (-1) 2 ^ 1) 1 0 ≠ u 1 := by
  refine ⟨one_ne_zero, by norm_num, by norm_num, by omega, by norm_num, ?_⟩
  intro invDenU
  simp

/-- The `2 × 2` quaternionic Horadam state matrix
`[[QW_{n + 1}(s), -(α β)^s • QW_n(s)], [QW_n(s), -(α β)^s • QW_{n - 1}(s)]]`. -/
noncomputable def horadamQuatMatrix (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℍ₃[ℝ, l₁, l₂, l₃] :=
  Matrix.of
    ![![higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1),
        -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n)],
      ![higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n,
        -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n - 1))]]

/-- Definitional formula for `horadamQuatMatrix`. -/
theorem horadamQuatMatrix_def (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s n =
      Matrix.of
        ![![higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1),
            -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n)],
          ![higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n,
            -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n - 1))]] := rfl

@[simp, grind =]
theorem horadamQuatMatrix_zero_zero (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s n 0 0 =
      higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) := rfl

@[simp, grind =]
theorem horadamQuatMatrix_zero_one (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s n 0 1 =
      -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) := rfl

@[simp, grind =]
theorem horadamQuatMatrix_one_zero (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s n 1 0 =
      higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n := rfl

@[simp, grind =]
theorem horadamQuatMatrix_one_one (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s n 1 1 =
      -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n - 1)) := rfl

/-- Unconditional matrix factorization (`1 ≤ n`) expressing `horadamQuatMatrix ... s n` as the
product of the initial state matrix `horadamQuatMatrix ... s 1` and the scalar-embedded matrix power
`(horadamGenMatrix α β s ^ (n - 1)).map (algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃])`. -/
theorem horadamQuatMatrix_eq_mul_pow (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s n =
      horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s 1 *
        (horadamGenMatrix α β s ^ (n - 1)).map
          (algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃]) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    have hpow :
        (horadamGenMatrix α β s ^ (m + 1 + 1 - 1)).map
            (algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃]) =
          (horadamGenMatrix α β s ^ (m + 1 - 1)).map
              (algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃]) *
            (horadamGenMatrix α β s).map
              (algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃]) := by
      have hid : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hid, pow_succ, Matrix.map_mul]
    have hstep :
        horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1) =
          horadamQuatMatrix W₀ W₁ α β l₁ l₂ l₃ s (m + 1) *
            (horadamGenMatrix α β s).map
              (algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃]) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply]
        change higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1 + 1) =
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] (α ^ s + β ^ s) +
            (-((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1))) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] 1
        rw [ThreeParamQuaternion.algebraMap_eq, ThreeParamQuaternion.mul_coe_eq_smul, map_one,
          mul_one, show m + 1 + 1 + 1 = (m + 1) + 2 by omega, higherHoradamQuat_add_two]
        abel
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply]
        change -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1)) =
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] (-((α * β) ^ s)) +
            (-((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1))) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] 0
        rw [ThreeParamQuaternion.algebraMap_eq, ThreeParamQuaternion.mul_coe_eq_smul, map_zero,
          mul_zero, add_zero, neg_smul]
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply]
        change higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1) =
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] (α ^ s + β ^ s) +
            (-((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 - 1))) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] 1
        rw [ThreeParamQuaternion.algebraMap_eq, ThreeParamQuaternion.mul_coe_eq_smul, map_one,
          mul_one, show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega,
          higherHoradamQuat_add_two]
        abel
      · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply]
        change -((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 + 1 - 1)) =
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] (-((α * β) ^ s)) +
            (-((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1 - 1))) *
              algebraMap ℝ ℍ₃[ℝ, l₁, l₂, l₃] 0
        rw [ThreeParamQuaternion.algebraMap_eq, ThreeParamQuaternion.mul_coe_eq_smul, map_zero,
          mul_zero, add_zero, neg_smul, show m + 1 + 1 - 1 = m + 1 by omega]
    rw [hpow, ← mul_assoc, ← ih, hstep]

/-- Unconditional shifted linear combination formula (`1 ≤ m`) expressing `QW_{n + m + 1}(s)` in
terms of `QW_2(s)` and `QW_1(s)` with `LinearRecurrence.lucasU` coefficients. -/
theorem higherHoradamQuat_add_add_one_lucasU (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + m + 1) =
      LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + m) •
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 2 -
        ((α * β) ^ s * LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + m - 1)) •
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 := by
  by_cases hnm1 : n + m = 1
  · simp [hnm1]
  · have hmat := congrArg (fun M ↦ M 0 0)
      (horadamQuatMatrix_eq_mul_pow W₀ W₁ α β l₁ l₂ l₃ s (by omega : 1 ≤ n + m))
    have hnm : 1 ≤ n + m - 1 := by omega
    rw [horadamQuatMatrix_zero_zero, Matrix.mul_apply, Fin.sum_univ_two,
      horadamGenMatrix_pow_lucasU α β s hnm] at hmat
    simp only [horadamQuatMatrix_zero_zero, horadamQuatMatrix_zero_one, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show n + m - 1 + 1 = n + m by omega, show (1 : ℕ) + 1 = 2 by rfl,
      ThreeParamQuaternion.algebraMap_eq, ThreeParamQuaternion.mul_coe_eq_smul, smul_neg,
      smul_smul] at hmat
    rw [hmat, mul_comm (LinearRecurrence.lucasU _ _ (n + m - 1)) ((α * β) ^ s)]
    abel

/-- Shifted linear combination formula (`1 ≤ m`, `α ^ s ≠ β ^ s`) expressing `QW_{n + m + 1}(s)`
in terms of `QW_2(s)` and `QW_1(s)` with `higherGenFib` coefficients. -/
theorem higherHoradamQuat_add_add_one (W₀ W₁ : ℝ) {α β : ℝ} (l₁ l₂ l₃ : ℝ) {s : ℕ}
    (hαβs : α ^ s ≠ β ^ s) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + m + 1) =
      higherGenFib α β s (n + m) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 2 -
        ((α * β) ^ s * higherGenFib α β s (n + m - 1)) •
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 := by
  rw [higherHoradamQuat_add_add_one_lucasU W₀ W₁ α β l₁ l₂ l₃ s n hm]
  simp only [higherGenFib_eq_lucasU hαβs]

/-- Unconditional even-index duplication formula (`1 ≤ n`) expressing `QW_{2 n}(s)` in terms of
`QW_1(s)` and `QW_0(s)` with `LinearRecurrence.lucasU` coefficients. -/
theorem higherHoradamQuat_two_mul_lucasU (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (2 * n) =
      LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (2 * n) •
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 -
        ((α * β) ^ s * LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (2 * n - 1)) •
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0 := by
  have hmat := congrArg (fun M ↦ M 1 0)
    (horadamQuatMatrix_eq_mul_pow W₀ W₁ α β l₁ l₂ l₃ s (by omega : 1 ≤ 2 * n))
  have h2n : 1 ≤ 2 * n - 1 := by omega
  rw [horadamQuatMatrix_one_zero, Matrix.mul_apply, Fin.sum_univ_two,
    horadamGenMatrix_pow_lucasU α β s h2n] at hmat
  simp only [horadamQuatMatrix_one_zero, horadamQuatMatrix_one_one, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show 2 * n - 1 + 1 = 2 * n by omega, show (1 : ℕ) - 1 = 0 by rfl,
    ThreeParamQuaternion.algebraMap_eq, ThreeParamQuaternion.mul_coe_eq_smul, smul_neg,
    smul_smul] at hmat
  rw [hmat, mul_comm (LinearRecurrence.lucasU _ _ (2 * n - 1)) ((α * β) ^ s)]
  abel

/-- Even-index duplication formula (`1 ≤ n`, `α ^ s ≠ β ^ s`) expressing `QW_{2 n}(s)` in terms
of `QW_1(s)` and `QW_0(s)` with `higherGenFib` coefficients. -/
theorem higherHoradamQuat_two_mul (W₀ W₁ : ℝ) {α β : ℝ} (l₁ l₂ l₃ : ℝ) {s : ℕ}
    (hαβs : α ^ s ≠ β ^ s) {n : ℕ} (hn : 1 ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (2 * n) =
      higherGenFib α β s (2 * n) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 1 -
        ((α * β) ^ s * higherGenFib α β s (2 * n - 1)) •
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s 0 := by
  rw [higherHoradamQuat_two_mul_lucasU W₀ W₁ α β l₁ l₂ l₃ s hn]
  simp only [higherGenFib_eq_lucasU hαβs]

/-! ### Part 5: Joint intended-domain non-vacuity benchmark -/

/-- Joint intended-domain witness on the concrete higher-order (`s = 2`), non-Fibonacci
(`W₀ = 2, W₁ = 5, α = 3, β = -2`), indefinite 3-parameter generalized quaternion algebra
(`l₁ = 2, l₂ = -3, l₃ = 5`, analytic parameter `lam = 1 / 20`), showing simultaneous
satisfiability of all standing, generating-function, matrix-power, and non-commutativity
conditions. -/
theorem intended_domain_higherHoradamQuat_nonvacuous :
    1 ≤ (2 : ℕ) ∧ (3 : ℝ) ≠ 0 ∧ (-2 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ -2 ∧
      horadamCoeffA 2 5 (-2) * (3 : ℝ) ^ 2 - horadamCoeffB 2 5 3 * (-2 : ℝ) ^ 2 ≠ 0 ∧
      (3 : ℝ) ^ 2 ≠ (-2 : ℝ) ^ 2 ∧
      (3 * (-2) : ℝ) ^ 2 - ((3 : ℝ) ^ 2 + (-2 : ℝ) ^ 2) + 1 ≠ 0 ∧
      |(3 : ℝ) ^ 2 * (1 / 20 : ℝ)| < 1 ∧ |(-2 : ℝ) ^ 2 * (1 / 20 : ℝ)| < 1 ∧
      higherHoradamQuat 2 5 3 (-2) 2 (-3) 5 2 1 * higherHoradamQuat 2 5 3 (-2) 2 (-3) 5 2 0 ≠
        higherHoradamQuat 2 5 3 (-2) 2 (-3) 5 2 0 *
          higherHoradamQuat 2 5 3 (-2) 2 (-3) 5 2 1 := by
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  · simp [horadamCoeffA_def, horadamCoeffB_def]
    norm_num
  · intro h
    have him₃ := congrArg ThreeParamQuaternion.im₃ h
    simp only [ThreeParamQuaternion.im₃_mul, re_higherHoradamQuat, im₁_higherHoradamQuat,
      im₂_higherHoradamQuat, im₃_higherHoradamQuat, higherHoradam_def, horadamCoeffA_def,
      horadamCoeffB_def] at him₃
    norm_num at him₃

end Papers.arxiv_2510_15931
