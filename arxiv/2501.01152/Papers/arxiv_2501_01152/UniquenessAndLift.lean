module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2501_01152.GeneratingFunctions

import Mathlib.Algebra.Algebra.Rat

/-!
# Uniqueness of the Master Functional Equation and Lagrange Inversion Bridges

This module formalizes the unweighted-cardinality specialization, step-set congruence, uniqueness
of formal power series solutions to the Master Functional Equation, and Lagrange's Implicit
Function Theorem bridges from Section 2 of Jun Yan's *Lattice paths enumerations
weighted by ascent lengths* (`arXiv:2501.01152`).

## Main declarations

- `Papers.arxiv_2501_01152.weightedPathSum_const_one_eq_card`: when `f ≡ 1`, `weightedPathSum`
  equals the cardinality of `allowedPathFinset`.
- `Papers.arxiv_2501_01152.weightedPathSum_congr_sets`: congruence for `weightedPathSum` under
  equal underlying step sets `stepSetU`, `stepSetV`, and `stepSetW`.
- `Papers.arxiv_2501_01152.master_equation_unique_solution`: uniqueness of formal power series
  solutions to the master functional equation over any commutative ring `R`.
- `Papers.arxiv_2501_01152.lift_existsUnique_ne_zero`,
  `Papers.arxiv_2501_01152.lift_coeff_subst`,
  `Papers.arxiv_2501_01152.lift_constantCoeff_and_coeff`,
  `Papers.arxiv_2501_01152.lift_implicit_function`: bridges from
  `PaperLib.Combinatorics.Analytic.LagrangeInversion` to Lemma `\label{lift}` of the paper.

## Source correspondence

- `main.tex`, Section 1 (line 64):
  `weightedPathSum_const_one_eq_card`.
- `main.tex`, Section 2, `\label{lift}` (lines 131–136):
  `lift_existsUnique_ne_zero`, `lift_coeff_subst`, `lift_constantCoeff_and_coeff`,
  `lift_implicit_function`.
- `main.tex`, Section 2, proof of `\label{thm:main}` (lines
  171–177): `master_equation_unique_solution`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

/-! ### Unweighted path count and uniqueness for the master functional equation -/

section UnweightedAndUniqueness

/-- When the ascent-length weight function is identically `1`, `weightedPathSum` counts the
cardinality of `allowedPathFinset`. -/
theorem weightedPathSum_const_one_eq_card {I J K R : Type*} [CommRing R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (n : ℕ) :
    weightedPathSum rU sU rV sV rW (fun _ ↦ (1 : R)) n =
      ((allowedPathFinset rU sU rV sV rW n).card : R) := by
  rw [weightedPathSum_def]
  trans ∑ _P ∈ allowedPathFinset rU sU rV sV rW n, (1 : R)
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    exact List.prod_eq_one fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  · simp

/-- Congruence for `weightedPathSum` when the underlying step sets `stepSetU`, `stepSetV`, and
`stepSetW` coincide. -/
theorem weightedPathSum_congr_sets {I I' J J' K K' R : Type*} [CommRing R]
    {rU : I → ℕ+} {sU : I → ℕ} {rU' : I' → ℕ+} {sU' : I' → ℕ}
    {rV : J → ℕ+} {sV : J → ℕ} {rV' : J' → ℕ+} {sV' : J' → ℕ}
    {rW : K → ℕ+} {rW' : K' → ℕ+}
    (hU : stepSetU rU sU = stepSetU rU' sU')
    (hV : stepSetV rV sV = stepSetV rV' sV')
    (hW : stepSetW rW = stepSetW rW')
    (f : ℕ+ → R) (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n = weightedPathSum rU' sU' rV' sV' rW' f n := by
  have hall : allowedPathFinset rU sU rV sV rW n = allowedPathFinset rU' sU' rV' sV' rW' n := by
    ext P
    simp only [mem_allowedPathFinset_iff, allowedStepSet_def, hU, hV, hW]
  simp only [weightedPathSum_def, hall, hU]

private lemma coeff_pow_eq_of_forall_coeff_le {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) (ℓ : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (f ^ ℓ) = PowerSeries.coeff m (g ^ ℓ) := by
  induction ℓ with
  | zero => intro m _; simp
  | succ ℓ ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    rw [ih ab.1 (by omega), h ab.2 (by omega)]

private lemma coeff_evalOuter_eq_of_forall_coeff_le {R : Type*} [CommRing R] {y₁ y₂ : R⟦X⟧}
    {n : ℕ} (hy : ∀ m ≤ n, PowerSeries.coeff m y₁ = PowerSeries.coeff m y₂) (G : (R⟦X⟧)⟦X⟧) :
    ∀ m ≤ n, PowerSeries.coeff m (evalOuter y₁ G) = PowerSeries.coeff m (evalOuter y₂ G) := by
  intro m hm
  simp only [coeff_evalOuter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  rw [coeff_pow_eq_of_forall_coeff_le hy k ab.2 (by omega)]

private lemma coeff_subst_eq_sum_range_local {R : Type*} [CommRing R] (F : R⟦X⟧) {y : R⟦X⟧}
    (hy0 : PowerSeries.constantCoeff y = 0) (m : ℕ) :
    PowerSeries.coeff m (F.subst y) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k F * PowerSeries.coeff m (y ^ k) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hy0)]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
  by_contra hge
  have hlt : (m : ℕ∞) < (y ^ k).order :=
    (Nat.cast_lt.mpr (by omega : m < k)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hy0)
  rw [PowerSeries.coeff_of_lt_order m hlt, smul_zero] at hk
  exact hk rfl

private lemma coeff_subst_eq_of_forall_coeff_le {R : Type*} [CommRing R] (F : R⟦X⟧)
    {y₁ y₂ : R⟦X⟧} (hy₁ : PowerSeries.constantCoeff y₁ = 0)
    (hy₂ : PowerSeries.constantCoeff y₂ = 0) {n : ℕ}
    (hy : ∀ m ≤ n, PowerSeries.coeff m y₁ = PowerSeries.coeff m y₂) :
    ∀ m ≤ n, PowerSeries.coeff m (F.subst y₁) = PowerSeries.coeff m (F.subst y₂) := by
  intro m hm
  rw [coeff_subst_eq_sum_range_local F hy₁ m, coeff_subst_eq_sum_range_local F hy₂ m]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_pow_eq_of_forall_coeff_le hy k m hm]

/-- Uniqueness of solutions to the master functional equation over an arbitrary commutative ring
`R`, provided `W` has zero constant coefficient and every `y`-coefficient of `U` and `V` has zero
`x`-constant coefficient. -/
theorem master_equation_unique_solution {R : Type*} [CommRing R]
    {W F : R⟦X⟧} {U V : (R⟦X⟧)⟦X⟧}
    (hW : PowerSeries.constantCoeff W = 0)
    (hU : ∀ k, PowerSeries.constantCoeff (PowerSeries.coeff k U) = 0)
    (hV : ∀ k, PowerSeries.constantCoeff (PowerSeries.coeff k V) = 0)
    {Q₁ Q₂ : R⟦X⟧}
    (hQ₁ : Q₁ = F.subst (evalOuter (W * Q₁) U) * (1 + Q₁ * evalOuter (W * Q₁) V))
    (hQ₂ : Q₂ = F.subst (evalOuter (W * Q₂) U) * (1 + Q₂ * evalOuter (W * Q₂) V)) :
    Q₁ = Q₂ := by
  suffices h : ∀ n : ℕ, PowerSeries.coeff n Q₁ = PowerSeries.coeff n Q₂ from PowerSeries.ext h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hWQ : ∀ m ≤ n, PowerSeries.coeff m (W * Q₁) = PowerSeries.coeff m (W * Q₂) := by
      intro m hm
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rcases ab with ⟨a, b⟩; dsimp only
      have hab' : a + b = m := Finset.mem_antidiagonal.mp hab
      rcases a with _ | a
      · simp_rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hW, zero_mul]
      · rw [ih b (by omega)]
    have hFU := coeff_subst_eq_of_forall_coeff_le F (constantCoeff_evalOuter _ hU)
      (constantCoeff_evalOuter _ hU) (coeff_evalOuter_eq_of_forall_coeff_le hWQ U)
    have hV_eq := coeff_evalOuter_eq_of_forall_coeff_le hWQ V
    have hQV : ∀ m ≤ n,
        PowerSeries.coeff m (1 + Q₁ * evalOuter (W * Q₁) V) =
          PowerSeries.coeff m (1 + Q₂ * evalOuter (W * Q₂) V) := by
      intro m hm; rw [map_add, map_add]; congr 1
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rcases ab with ⟨a, b⟩; dsimp only
      have hab' : a + b = m := Finset.mem_antidiagonal.mp hab
      rcases b with _ | b
      · simp_rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evalOuter _ hV,
          mul_zero]
      · rw [ih a (by omega), hV_eq (b + 1) (by omega)]
    conv_lhs => rw [hQ₁]
    conv_rhs => rw [hQ₂]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rcases ab with ⟨a, b⟩; dsimp only
    have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
    rw [hFU a (by omega), hQV b (by omega)]

end UnweightedAndUniqueness

/-! ### Lagrange's Implicit Function Theorem bridges -/

section LiftBridge

/-- Existence and uniqueness of a nonzero formal power series solution `P` to `P = X * φ(P)`
when `constantCoeff φ` is a unit in a nontrivial commutative ring `R`. -/
theorem lift_existsUnique_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {φ : R⟦X⟧} (hφ : IsUnit (PowerSeries.constantCoeff φ)) :
    ∃! P : R⟦X⟧, P ≠ 0 ∧ P = PowerSeries.X * φ.subst P := by
  refine ⟨PowerSeries.lagrangeSeries φ hφ, ⟨?_, PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ⟩,
    ?_⟩
  · intro h0
    have hc : PowerSeries.coeff 1 (PowerSeries.lagrangeSeries φ hφ) = 0 := by rw [h0]; simp
    rw [PowerSeries.coeff_one_lagrangeSeries] at hc
    exact hφ.ne_zero hc
  · intro P ⟨_, hP⟩
    have hP0 : PowerSeries.constantCoeff P = 0 := by
      simpa [map_mul, PowerSeries.constantCoeff_X, zero_mul] using
        congrArg PowerSeries.constantCoeff hP
    exact (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hP0, hP⟩

/-- Lagrange--Birmann coefficient formula for `ψ(P)` when `P = X * φ(P)` and `constantCoeff φ`
is a unit in a commutative `ℚ`-algebra `R`. -/
theorem lift_coeff_subst {R : Type*} [CommRing R] [Algebra ℚ R]
    {φ P : R⟦X⟧} (hφ : IsUnit (PowerSeries.constantCoeff φ))
    (hP : P = PowerSeries.X * φ.subst P) (ψ : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (ψ.subst P) =
      algebraMap ℚ R (n : ℚ)⁻¹ *
        PowerSeries.coeff (n - 1) (PowerSeries.derivative ψ * φ ^ n) := by
  have hP0 : PowerSeries.constantCoeff P = 0 := by
    simpa [map_mul, PowerSeries.constantCoeff_X, zero_mul] using
      congrArg PowerSeries.constantCoeff hP
  have hTeq : P = PowerSeries.lagrangeSeries φ hφ :=
    (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hP0, hP⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hn)
  rw [hTeq, PowerSeries.coeff_succ_subst_lagrangeSeries φ ψ hφ m, Nat.add_sub_cancel, one_div]
  push_cast; rfl

/-- Constant coefficient and positive-degree Lagrange inversion coefficient formula for any
solution `P = X * φ(P)` when `constantCoeff φ` is a unit in a commutative `ℚ`-algebra `R`. -/
theorem lift_constantCoeff_and_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    {φ P : R⟦X⟧} (hφ : IsUnit (PowerSeries.constantCoeff φ))
    (hP : P = PowerSeries.X * φ.subst P) :
    PowerSeries.constantCoeff P = 0 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        PowerSeries.coeff n P =
          algebraMap ℚ R (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) (φ ^ n) := by
  have hP0 : PowerSeries.constantCoeff P = 0 := by
    simpa [map_mul, PowerSeries.constantCoeff_X, zero_mul] using
      congrArg PowerSeries.constantCoeff hP
  refine ⟨hP0, fun {n} hn ↦ ?_⟩
  have hTeq : P = PowerSeries.lagrangeSeries φ hφ :=
    (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hP0, hP⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hn)
  rw [hTeq, PowerSeries.coeff_succ_lagrangeSeries φ hφ m, Nat.add_sub_cancel, one_div]
  push_cast; rfl

/-- Over any nontrivial commutative `ℚ`-algebra `R`, for `φ : R⟦X⟧` with unit constant
coefficient, there exists a unique nonzero `P : R⟦X⟧` satisfying `P = X * φ(P)`, and every
solution `P = X * φ(P)` satisfies `constantCoeff P = 0` together with the Lagrange--Birmann
coefficient formulas. -/
theorem lift_implicit_function {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {φ : R⟦X⟧} (hφ : IsUnit (PowerSeries.constantCoeff φ)) :
    (∃! P : R⟦X⟧, P ≠ 0 ∧ P = PowerSeries.X * φ.subst P) ∧
      ∀ {P : R⟦X⟧}, P = PowerSeries.X * φ.subst P →
        PowerSeries.constantCoeff P = 0 ∧
        (∀ (ψ : R⟦X⟧) {n : ℕ}, 1 ≤ n →
          PowerSeries.coeff n (ψ.subst P) =
            algebraMap ℚ R (n : ℚ)⁻¹ *
              PowerSeries.coeff (n - 1) (PowerSeries.derivative ψ * φ ^ n)) ∧
        (∀ {n : ℕ}, 1 ≤ n →
          PowerSeries.coeff n P =
            algebraMap ℚ R (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) (φ ^ n)) := by
  refine ⟨lift_existsUnique_ne_zero hφ, fun hP ↦ ?_⟩
  obtain ⟨h0, hc⟩ := lift_constantCoeff_and_coeff hφ hP
  exact ⟨h0, fun ψ _ hn ↦ lift_coeff_subst hφ hP ψ hn, hc⟩

end LiftBridge

end Papers.arxiv_2501_01152
