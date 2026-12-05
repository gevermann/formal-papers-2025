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

public import Papers.arxiv_2501_01152.BivariateEvalZOne
public import Papers.arxiv_2501_01152.MasterFormula
public import Papers.arxiv_2501_01152.UniquenessAndLift

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-!
# Explicit Summation Formulas via Lagrange Inversion

This module proves Theorem `\label{thm:main}` (Parts `\label{main:1}` and `\label{main:2}`) of Jun
Yan's *Lattice paths enumerations weighted by ascent lengths* (`arXiv:2501.01152`), combining the
Master Functional Equation (`master_functional_equation_ring`), uniqueness
(`master_equation_unique_solution`), Lagrange's Implicit Function Theorem
(`lift_constantCoeff_and_coeff`), and the bivariate `z = 1` specialization (`evalZOne`, `shiftF`)
to derive explicit coefficient summation formulas for two general step-set families.

Counterexamples witnessing the sharp Erratum 1 hypotheses of `\label{thm:main}` live in
`Papers.arxiv_2501_01152.LagrangeCounterexamples`.

## Main declarations

- `Papers.arxiv_2501_01152.weightedPathSum_main_A1_ring`,
  `Papers.arxiv_2501_01152.weightedPathSum_main_A1`: explicit summation formula when
  $\mathcal{U} = \{(1, s)\}$, $r_j = 1$ for all $j \in J$, and
  $\mathcal{W} = \{(1, -1)\}$, assuming `Function.Injective fun j ↦ (rV j, sV j)` and
  `Disjoint (stepSetU rU sU) (stepSetV rV sV)`.
- `Papers.arxiv_2501_01152.weightedPathSum_main_A2_ring`,
  `Papers.arxiv_2501_01152.weightedPathSum_main_A2`: explicit summation formula when
  $\mathcal{U} = \{(r_1, s_1)\}$, $\mathcal{V} = \{(r_2, s_2)\}$, and
  $\mathcal{W} = \{(w, -1)\}$, assuming `Disjoint (stepSetU rU sU) (stepSetV rV sV)`.

## Source correspondence

- `main.tex`, Section 2, `\label{thm:main}` (`\label{main:1}`, lines 138–190):
  `weightedPathSum_main_A1_ring`, `weightedPathSum_main_A1`,
  `weightedPathSum_main_A2_ring`, `weightedPathSum_main_A2`.

## Formalization Notes

- **Erratum 1**: `\label{thm:main}` relies on `\label{thm:master}` and inherits its Erratum 1
  requirements in sharp form: `\label{main:1}` (`weightedPathSum_main_A1[_ring]`) requires
  `Function.Injective fun j ↦ (rV j, sV j)` (since `V(1, x)` sums over `J`) and
  `Disjoint (stepSetU rU sU) (stepSetV rV sV)` (while singleton `stepSetU` and `stepSetW` are
  handled by re-indexing to `Unit` via `weightedPathSum_congr_sets`); `\label{main:2}`
  (`weightedPathSum_main_A2[_ring]`) requires only `Disjoint (stepSetU rU sU) (stepSetV rV sV)`.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset
open scoped PowerSeries

section MainTheorem

private lemma main_lagrange_bridge {I J K R : Type*} [CommRing R] [Algebra ℚ R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjU : Function.Injective fun i ↦ (rU i, sU i))
    (hinjV : Function.Injective fun j ↦ (rV j, sV j))
    (hinjW : Function.Injective rW)
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (f : ℕ+ → R) (a s : ℕ) (ha : 1 ≤ a) (V_shift : (R⟦X⟧)⟦X⟧)
    (hV_const : PowerSeries.constantCoeff V_shift = 1)
    (hV_eval : ∀ Pbar : (R⟦X⟧)⟦X⟧, PowerSeries.constantCoeff Pbar = 0 → HasPolyXCoeffs Pbar →
      HasPolyXCoeffs (V_shift.subst Pbar) ∧
        evalZOne (V_shift.subst Pbar) =
          1 + evalZOne Pbar * evalOuter (univarStepSeries rW * evalZOne Pbar)
            (bivariateStepSeries rV sV))
    (hU_eval : ∀ Q : R⟦X⟧,
      evalOuter (univarStepSeries rW * Q) (bivariateStepSeries (R := R) rU sU) =
        PowerSeries.X ^ a * Q ^ s)
    (hbound : ∀ n k : ℕ, n + 1 ≤ k →
      PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
        PowerSeries.coeff k ((shiftF (weightSeries f) a s * V_shift) ^ (k + 1))) = 0)
    (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
          PowerSeries.coeff k ((shiftF (weightSeries f) a s * V_shift) ^ (k + 1))) := by
  let F : R⟦X⟧ := weightSeries f
  let F_shift := shiftF F a s
  let φ : (R⟦X⟧)⟦X⟧ := F_shift * V_shift
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := by
    rw [map_mul, hV_const, mul_one]
    exact isUnit_constantCoeff_shiftF (constantCoeff_weightSeries f) (by omega) s
  let Pbar : (R⟦X⟧)⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
  have hPbar_eq : Pbar = PowerSeries.X * φ.subst Pbar :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ
  obtain ⟨hPbar0, hPbar_coeff⟩ := lift_constantCoeff_and_coeff hφ hPbar_eq
  have hPbar_bound : ∀ m₀ k₀ : ℕ, m₀ + 2 ≤ k₀ →
      PowerSeries.coeff m₀ (PowerSeries.coeff k₀ Pbar) = 0 := by
    intro m₀ k₀ hm₀
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k₀ ≠ 0)
    rw [hPbar_coeff (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, PowerSeries.algebraMap_apply]
    exact hbound m₀ k (by omega)
  have hPbar_poly : HasPolyXCoeffs Pbar :=
    (HasPolyXCoeffs_def Pbar).mpr fun m₀ ↦ ⟨m₀ + 2, hPbar_bound m₀⟩
  let Ptilde : R⟦X⟧ := evalZOne Pbar
  have hF_eval := evalZOne_shiftF_subst F ha s hPbar0 hPbar_poly
  have hV_eval' := hV_eval Pbar hPbar0 hPbar_poly
  have hPtilde_master :
      Ptilde = F.subst (evalOuter (univarStepSeries rW * Ptilde) (bivariateStepSeries rU sU)) *
        (1 + Ptilde * evalOuter (univarStepSeries rW * Ptilde) (bivariateStepSeries rV sV)) := by
    have hsubP : PowerSeries.HasSubst Pbar := PowerSeries.HasSubst.of_constantCoeff_zero' hPbar0
    have hPbar_eq' : Pbar = PowerSeries.X * (F_shift.subst Pbar * V_shift.subst Pbar) := by
      calc Pbar = PowerSeries.X * (F_shift * V_shift).subst Pbar := hPbar_eq
        _ = PowerSeries.X * (F_shift.subst Pbar * V_shift.subst Pbar) := by
          rw [PowerSeries.subst_mul hsubP]
    have hX := hasPolyXCoeffs_and_evalZOne_X (R := R)
    have hm1 := hasPolyXCoeffs_and_evalZOne_mul hF_eval.1 hV_eval'.1
    have hm2 := hasPolyXCoeffs_and_evalZOne_mul hX.1 hm1.1
    dsimp only [Ptilde]
    conv_lhs => rw [hPbar_eq']
    rw [hm2.2, hX.2, one_mul, hm1.2, hF_eval.2, hV_eval'.2, hU_eval]
  have hmaster := master_equation_unique_solution (W := univarStepSeries (R := R) rW) (F := F)
    (U := bivariateStepSeries rU sU) (V := bivariateStepSeries rV sV)
    (constantCoeff_univarStepSeries rW) (constantCoeff_coeff_bivariateStepSeries rU sU)
    (constantCoeff_coeff_bivariateStepSeries rV sV)
    hPtilde_master (master_functional_equation_ring rU sU rV sV rW hinjU hinjV hinjW hdisjUV f)
  rw [← coeff_pathSeries, ← hmaster, coeff_evalZOne_eq_sum (hPbar_bound n), Finset.sum_range_succ']
  have h0 : PowerSeries.coeff n (PowerSeries.coeff 0 Pbar) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hPbar0, map_zero]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hPbar_coeff (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, PowerSeries.algebraMap_apply]

private lemma coeff_C_mul_X_pow_mul_C_mul_X_pow {R : Type*} [CommRing R]
    (x y : R) (p q n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.C x * (PowerSeries.X : R⟦X⟧) ^ p) * (PowerSeries.C y * PowerSeries.X ^ q)) =
      if n = p + q then x * y else 0 := by
  rw [show (PowerSeries.C x * (PowerSeries.X : R⟦X⟧) ^ p) * (PowerSeries.C y * PowerSeries.X ^ q) =
      PowerSeries.C (x * y) * PowerSeries.X ^ (p + q) by
    rw [pow_add, map_mul]; ring, PowerSeries.coeff_C_mul_X_pow]

private lemma coeff_subst_X_pow_mul_C_mul_X_pow {R : Type*} [CommRing R]
    (g : R⟦X⟧) {a : ℕ} (ha : a ≠ 0) (y : R) (p n : ℕ) :
    PowerSeries.coeff n (g.subst (PowerSeries.X ^ a) * (PowerSeries.C y * PowerSeries.X ^ p)) =
      if p ≤ n ∧ a ∣ (n - p) then PowerSeries.coeff ((n - p) / a) g * y else 0 := by
  rw [show g.subst (PowerSeries.X ^ a) * (PowerSeries.C y * PowerSeries.X ^ p) =
      PowerSeries.X ^ p * (PowerSeries.C y * g.subst (PowerSeries.X ^ a)) by ring,
    PowerSeries.coeff_X_pow_mul']
  by_cases hle : p ≤ n
  · rw [ite_eq_left hle, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst_X_pow ha,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hdvd : a ∣ n - p
    · rw [ite_eq_left hdvd, ite_eq_left ⟨hle, hdvd⟩, mul_comm]
    · rw [ite_eq_right hdvd, mul_zero, ite_eq_right fun h ↦ hdvd h.2]
  · rw [ite_eq_right hle, ite_eq_right fun h ↦ hle h.1]

private lemma coeff_V1_shift_pow {R : Type*} [CommRing R] (V₁ : R⟦X⟧) (m b : ℕ) :
    PowerSeries.coeff b (shiftF (1 + PowerSeries.X * V₁) 1 1 ^ m) =
      PowerSeries.C (PowerSeries.coeff b ((1 + PowerSeries.X * V₁) ^ m)) * PowerSeries.X ^ b := by
  rw [shiftF_pow _ le_rfl 1 m, shiftF_of_ne_zero _ 1 one_ne_zero,
    coeff_map_C_subst_C_X_pow_mul_X_pow _ 1 le_rfl b]
  simp

private lemma main_A1_coeff_term {R : Type*} [CommRing R] [Algebra ℚ R]
    (F V₁ : R⟦X⟧) (s n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
      PowerSeries.coeff k ((shiftF F (s + 1) s * shiftF (1 + PowerSeries.X * V₁) 1 1) ^ (k + 1))) =
      if s = 0 then
        if k ≤ n then
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff (n - k) (F ^ (k + 1)) *
            PowerSeries.coeff k ((1 + PowerSeries.X * V₁) ^ (k + 1))
        else 0
      else
        ∑ ab ∈ (Finset.antidiagonal k).filter (fun ab ↦ s ∣ ab.1 ∧ n = k + ab.1 / s),
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff (ab.1 / s) (F ^ (k + 1)) *
            PowerSeries.coeff ab.2 ((1 + PowerSeries.X * V₁) ^ (k + 1)) := by
  rw [PowerSeries.coeff_C_mul, mul_pow, shiftF_pow F (Nat.succ_pos s) s (k + 1),
    PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
  by_cases hs : s = 0
  · subst hs; rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
    rw [Finset.sum_eq_single (0, k)]
    · rw [coeff_V1_shift_pow, shiftF_zero]
      simp only [pow_one, PowerSeries.X_subst, PowerSeries.coeff_C, ↓reduceIte]
      rw [show F ^ (k + 1) * (PowerSeries.C (PowerSeries.coeff k
          ((1 + PowerSeries.X * V₁) ^ (k + 1))) * PowerSeries.X ^ k) =
          PowerSeries.X ^ k * (PowerSeries.C (PowerSeries.coeff k
            ((1 + PowerSeries.X * V₁) ^ (k + 1))) * F ^ (k + 1)) by ring,
        PowerSeries.coeff_X_pow_mul']
      by_cases hle : k ≤ n
      · rw [ite_eq_left hle, ite_eq_left hle, PowerSeries.coeff_C_mul]; ring
      · rw [ite_eq_right hle, ite_eq_right hle, mul_zero]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      rw [shiftF_zero, PowerSeries.coeff_C, ite_eq_right ha, zero_mul, map_zero, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add k)))
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    rw [ite_eq_right hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_V1_shift_pow, shiftF_of_ne_zero _ (s + 1) hs,
      coeff_map_C_subst_C_X_pow_mul_X_pow _ (s + 1) hs1 ab.1]
    by_cases hdvd : s ∣ ab.1
    · have hexp : (s + 1) * (ab.1 / s) + ab.2 = k + ab.1 / s := by
        have hmul : s * (ab.1 / s) = ab.1 := Nat.mul_div_cancel' hdvd
        rw [add_mul, one_mul, hmul]; omega
      rw [ite_eq_left hdvd, coeff_C_mul_X_pow_mul_C_mul_X_pow, hexp]
      by_cases hnk : n = k + ab.1 / s
      · rw [ite_eq_left hnk, ite_eq_left ⟨hdvd, hnk⟩]; ring
      · rw [ite_eq_right hnk, mul_zero, ite_eq_right fun h ↦ hnk h.2]
    · rw [ite_eq_right hdvd, zero_mul, map_zero, mul_zero, ite_eq_right fun h ↦ hdvd h.1]

private lemma main_A1_coeff_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (F V₁ : R⟦X⟧) (s n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
        PowerSeries.coeff k
          ((shiftF F (s + 1) s * shiftF (1 + PowerSeries.X * V₁) 1 1) ^ (k + 1)))) =
      ∑ i ∈ Finset.range (n / (s + 1) + 1),
        algebraMap ℚ R ((n - i + 1 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff i (F ^ (n - i + 1)) *
          PowerSeries.coeff (n - (s + 1) * i) ((1 + PowerSeries.X * V₁) ^ (n - i + 1)) := by
  simp_rw [main_A1_coeff_term]
  by_cases hs : s = 0
  · subst hs; simp only [↓reduceIte]
    have hcongr :
        (∑ k ∈ Finset.range (n + 1),
          if k ≤ n then algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ *
            PowerSeries.coeff (n - k) (F ^ (k + 1)) *
            PowerSeries.coeff k ((1 + PowerSeries.X * V₁) ^ (k + 1)) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff (n - k) (F ^ (k + 1)) *
            PowerSeries.coeff k ((1 + PowerSeries.X * V₁) ^ (k + 1)) :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [hcongr, show n / (0 + 1) + 1 = n + 1 by simp, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hi', show (0 + 1) * i = i by omega]
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    simp only [hs, ↓reduceIte]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ x.2.1 / s) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun i hi ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_antidiagonal] at hx
      have hmul : s * (x.2.1 / s) = x.2.1 := Nat.mul_div_cancel' hx.2.2.1
      have hle : (x.2.1 / s) * (s + 1) ≤ n := by nlinarith
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hle))
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_antidiagonal] at hx₁ hx₂
      have ha : x₁.2.1 = x₂.2.1 := by
        rw [← Nat.mul_div_cancel' hx₁.2.2.1, ← Nat.mul_div_cancel' hx₂.2.2.1, heq]
      exact Sigma.ext (by omega) (heq_of_eq (Prod.ext ha (by omega)))
    · simp only [Finset.mem_range] at hi
      have hle : (s + 1) * i ≤ n := by
        have h := (Nat.le_div_iff_mul_le (by omega : 0 < s + 1)).mp (Nat.lt_succ_iff.mp hi)
        rwa [mul_comm] at h
      have hle' : s * i + i ≤ n := by rw [add_mul, one_mul] at hle; exact hle
      refine ⟨⟨n - i, (s * i, n - (s + 1) * i)⟩, ?_, Nat.mul_div_right i hs1⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨Nat.lt_succ_of_le (Nat.sub_le n i), ?_, dvd_mul_right s i, ?_⟩
      · rw [add_mul, one_mul]; omega
      · rw [Nat.mul_div_right i hs1]; omega
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_antidiagonal] at hx
      have hk : x.1 = n - x.2.1 / s := by omega
      have hmul : s * (x.2.1 / s) = x.2.1 := Nat.mul_div_cancel' hx.2.2.1
      have hb : x.2.2 = n - (s + 1) * (x.2.1 / s) := by rw [add_mul, one_mul, hmul]; omega
      rw [hk, hb]

private lemma stepSetU_unit (r : ℕ+) (s : ℕ) :
    stepSetU (fun _ : Unit ↦ r) (fun _ ↦ s) = {((r : ℤ), (s : ℤ))} := by
  ext p; simp [eq_comm]

private lemma stepSetV_unit (r : ℕ+) (s : ℕ) :
    stepSetV (fun _ : Unit ↦ r) (fun _ ↦ s) = {((r : ℤ), (s : ℤ))} := by
  ext p; simp [eq_comm]

private lemma stepSetW_unit (w : ℕ+) :
    stepSetW (fun _ : Unit ↦ w) = {((w : ℤ), -1)} := by
  ext p; simp [eq_comm]

/-- Explicit summation formula over any commutative `ℚ`-algebra `R` when
`stepSetU rU sU = {(1, s)}`, `rV ≡ 1`, `stepSetW rW = {(1, -1)}`, `(rV, sV)` is injective on `J`,
and `stepSetU rU sU` is disjoint from `stepSetV rV sV`. -/
theorem weightedPathSum_main_A1_ring {I J K R : Type*} [CommRing R] [Algebra ℚ R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjV : Function.Injective fun j ↦ (rV j, sV j))
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (s : ℕ) (hU : stepSetU rU sU = {((1 : ℤ), (s : ℤ))})
    (hrV : ∀ j, rV j = 1) (hW : stepSetW rW = {((1 : ℤ), -1)})
    (f : ℕ+ → R) (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n =
      ∑ i ∈ Finset.range (n / (s + 1) + 1),
        algebraMap ℚ R ((n - i + 1 : ℕ) : ℚ)⁻¹ *
          PowerSeries.coeff i (weightSeries f ^ (n - i + 1)) *
          PowerSeries.coeff (n - (s + 1) * i)
            ((1 + PowerSeries.X * evalFstOne (bivariateStepSeries rV sV)) ^ (n - i + 1)) := by
  let rU' : Unit → ℕ+ := fun _ ↦ 1; let sU' : Unit → ℕ := fun _ ↦ s
  let rW' : Unit → ℕ+ := fun _ ↦ 1
  have hU' := stepSetU_unit 1 s; have hW' := stepSetW_unit 1
  have hdisj' : Disjoint (stepSetU rU' sU') (stepSetV rV sV) := by
    rw [hU']; simpa [← hU] using hdisjUV
  rw [weightedPathSum_congr_sets (hU.trans hU'.symm) rfl (hW.trans hW'.symm) f n]
  let V₁ : R⟦X⟧ := evalFstOne (bivariateStepSeries (R := R) rV sV)
  let V_shift := shiftF (1 + PowerSeries.X * V₁) 1 1
  have hW_eq : univarStepSeries (R := R) rW' = PowerSeries.X := by
    simpa using univarStepSeries_singleton rW' (fun _ _ _ ↦ rfl) 1 hW'
  have hU_eq : bivariateStepSeries (R := R) rU' sU' =
      PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X ^ s := by
    simpa using bivariateStepSeries_singleton rU' sU' (fun _ _ _ ↦ rfl) 1 s hU'
  have hV_const : PowerSeries.constantCoeff V_shift = 1 := by
    dsimp only [V_shift]
    rw [constantCoeff_shiftF_of_ne_zero _ 1 one_ne_zero, map_add, PowerSeries.constantCoeff_one,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero, map_one]
  have hV_eval : ∀ Pbar : (R⟦X⟧)⟦X⟧, PowerSeries.constantCoeff Pbar = 0 → HasPolyXCoeffs Pbar →
      HasPolyXCoeffs (V_shift.subst Pbar) ∧
        evalZOne (V_shift.subst Pbar) =
          1 + evalZOne Pbar * evalOuter (univarStepSeries rW' * evalZOne Pbar)
            (bivariateStepSeries rV sV) := by
    intro Pbar hP0 hPpoly
    have hev := evalZOne_shiftF_subst (1 + PowerSeries.X * V₁) le_rfl 1 hP0 hPpoly
    rw [hev.2, pow_one, pow_one, ← hW_eq]
    exact ⟨hev.1, by rw [hW_eq, one_add_mul_evalOuter_of_fst_eq_one hrV hinjV]⟩
  have hU_eval : ∀ Q : R⟦X⟧,
      evalOuter (univarStepSeries rW' * Q) (bivariateStepSeries (R := R) rU' sU') =
        PowerSeries.X ^ (s + 1) * Q ^ s := by
    intro Q
    have hy0 : PowerSeries.constantCoeff (univarStepSeries (R := R) rW' * Q) = 0 := by
      simp [map_mul, constantCoeff_univarStepSeries]
    rw [hU_eq, ← pow_one (PowerSeries.X : R⟦X⟧), evalOuter_C_X_pow_mul_X_pow hy0 1 s, hW_eq,
      pow_one, mul_pow, ← mul_assoc, ← pow_succ']
  have hbound : ∀ m₀ k : ℕ, m₀ + 1 ≤ k →
      PowerSeries.coeff m₀ (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
        PowerSeries.coeff k ((shiftF (weightSeries f) (s + 1) s * V_shift) ^ (k + 1))) = 0 := by
    intro m₀ k hnk; rw [main_A1_coeff_term]
    split_ifs with hs hle
    · omega
    · rfl
    · refine Finset.sum_eq_zero fun ab hab ↦ ?_
      simp only [Finset.mem_filter] at hab
      have hge : k ≤ m₀ := hab.2.2 ▸ Nat.le_add_right k _
      omega
  rw [main_lagrange_bridge rU' sU' rV sV rW' (fun _ _ _ ↦ rfl) hinjV (fun _ _ _ ↦ rfl) hdisj' f
    (s + 1) s (Nat.succ_pos s) V_shift hV_const hV_eval hU_eval hbound n]
  exact main_A1_coeff_sum (weightSeries f) V₁ s n

/-- Explicit summation formula over `ℂ` when `stepSetU rU sU = {(1, s)}`, `rV ≡ 1`,
`stepSetW rW = {(1, -1)}`, `(rV, sV)` is injective on `J`, and `stepSetU rU sU` is disjoint from
`stepSetV rV sV`. -/
theorem weightedPathSum_main_A1 {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hinjV : Function.Injective fun j ↦ (rV j, sV j))
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (s : ℕ) (hU : stepSetU rU sU = {((1 : ℤ), (s : ℤ))})
    (hrV : ∀ j, rV j = 1) (hW : stepSetW rW = {((1 : ℤ), -1)})
    (f : ℕ+ → ℂ) (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n =
      ∑ i ∈ Finset.range (n / (s + 1) + 1),
        ((n - i + 1 : ℕ) : ℂ)⁻¹ *
          PowerSeries.coeff i (weightSeries f ^ (n - i + 1)) *
          PowerSeries.coeff (n - (s + 1) * i)
            ((1 + PowerSeries.X * evalFstOne (bivariateStepSeries rV sV)) ^ (n - i + 1)) := by
  simpa [eq_ratCast] using
    weightedPathSum_main_A1_ring rU sU rV sV rW hinjV hdisjUV s hU hrV hW f n

private lemma coeff_V2_shift_pow {R : Type*} [CommRing R] (a₂ s₂ m b : ℕ) :
    PowerSeries.coeff b
        ((1 + PowerSeries.C (PowerSeries.X ^ a₂ : R⟦X⟧) * PowerSeries.X ^ (s₂ + 1)) ^ m) =
      if (s₂ + 1) ∣ b then
        PowerSeries.C (((m.choose (b / (s₂ + 1)) : ℕ) : R)) *
          PowerSeries.X ^ (a₂ * (b / (s₂ + 1)))
      else 0 := by
  have hpow :
      (1 + PowerSeries.C (PowerSeries.X ^ a₂ : R⟦X⟧) * PowerSeries.X ^ (s₂ + 1)) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C (PowerSeries.C (((m.choose j : ℕ) : R)) *
            (PowerSeries.X ^ (a₂ * j) : R⟦X⟧)) * PowerSeries.X ^ ((s₂ + 1) * j) := by
    rw [add_comm 1 _, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow PowerSeries.C, ← pow_mul, ← pow_mul,
      map_mul PowerSeries.C, ← map_natCast (PowerSeries.C (R := R⟦X⟧)),
      ← map_natCast (PowerSeries.C (R := R))]
    ring
  rw [hpow, map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  split_ifs with hdvd
  · rw [Finset.sum_eq_single (b / (s₂ + 1))]
    · rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm]
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj (by rw [h, Nat.mul_div_cancel_left j (Nat.succ_pos s₂)])
    · intro hnot
      have hgt : m < b / (s₂ + 1) := by rw [Finset.mem_range, not_lt] at hnot; omega
      rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm, Nat.choose_eq_zero_of_lt hgt,
        Nat.cast_zero, map_zero, zero_mul]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hdvd ⟨j, h⟩

private lemma main_A2_coeff_term {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R⟦X⟧) (a₁ a₂ : ℕ) (ha₁ : 1 ≤ a₁) (s₁ s₂ n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
      PowerSeries.coeff k ((shiftF F a₁ s₁ *
        (1 + PowerSeries.C (PowerSeries.X ^ a₂ : R⟦X⟧) * PowerSeries.X ^ (s₂ + 1))) ^ (k + 1))) =
      if s₁ = 0 then
        if (s₂ + 1) ∣ k ∧ a₂ * (k / (s₂ + 1)) ≤ n ∧ a₁ ∣ (n - a₂ * (k / (s₂ + 1))) then
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ *
            PowerSeries.coeff ((n - a₂ * (k / (s₂ + 1))) / a₁) (F ^ (k + 1)) *
            (((k + 1).choose (k / (s₂ + 1)) : ℕ) : R)
        else 0
      else
        ∑ ab ∈ (Finset.antidiagonal k).filter
            (fun ab ↦ s₁ ∣ ab.1 ∧ (s₂ + 1) ∣ ab.2 ∧
              a₁ * (ab.1 / s₁) + a₂ * (ab.2 / (s₂ + 1)) = n),
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff (ab.1 / s₁) (F ^ (k + 1)) *
            (((k + 1).choose (ab.2 / (s₂ + 1)) : ℕ) : R) := by
  rw [PowerSeries.coeff_C_mul, mul_pow, shiftF_pow F ha₁ s₁ (k + 1), PowerSeries.coeff_mul,
    map_sum, Finset.mul_sum]
  by_cases hs : s₁ = 0
  · subst hs; simp only [↓reduceIte, shiftF_zero]
    rw [Finset.sum_eq_single (0, k)]
    · rw [PowerSeries.coeff_C, ite_eq_left (rfl : (0 : ℕ) = 0), coeff_V2_shift_pow]
      by_cases hdvd : (s₂ + 1) ∣ k
      · rw [ite_eq_left hdvd, coeff_subst_X_pow_mul_C_mul_X_pow _ (by omega : a₁ ≠ 0) _ _ n]
        by_cases hcond : a₂ * (k / (s₂ + 1)) ≤ n ∧ a₁ ∣ n - a₂ * (k / (s₂ + 1))
        · rw [ite_eq_left hcond, ite_eq_left ⟨hdvd, hcond⟩]; ring
        · rw [ite_eq_right hcond, mul_zero, ite_eq_right fun h ↦ hcond h.2]
      · rw [ite_eq_right hdvd, mul_zero, map_zero, mul_zero, ite_eq_right fun h ↦ hdvd h.1]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      rw [PowerSeries.coeff_C, ite_eq_right ha, zero_mul, map_zero, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add k)))
  · have hs1 : 1 ≤ s₁ := Nat.one_le_iff_ne_zero.mpr hs
    rw [ite_eq_right hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [shiftF_of_ne_zero _ a₁ hs, coeff_map_C_subst_C_X_pow_mul_X_pow _ a₁ hs1 ab.1,
      coeff_V2_shift_pow]
    by_cases hd1 : s₁ ∣ ab.1
    · by_cases hd2 : (s₂ + 1) ∣ ab.2
      · rw [ite_eq_left hd1, ite_eq_left hd2, coeff_C_mul_X_pow_mul_C_mul_X_pow]
        by_cases hsum : a₁ * (ab.1 / s₁) + a₂ * (ab.2 / (s₂ + 1)) = n
        · rw [ite_eq_left hsum.symm, ite_eq_left ⟨hd1, hd2, hsum⟩]; ring
        · have hne : a₁ * (ab.1 / s₁) + a₂ * (ab.2 / (s₂ + 1)) ≠ n := hsum
          rw [ite_eq_right (Ne.symm hne), mul_zero, ite_eq_right fun h ↦ hne h.2.2]
      · rw [ite_eq_right hd2, mul_zero, map_zero, mul_zero, ite_eq_right fun h ↦ hd2 h.2.1]
    · rw [ite_eq_right hd1, zero_mul, map_zero, mul_zero, ite_eq_right fun h ↦ hd1 h.1]

private lemma main_A2_coeff_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R⟦X⟧) (a₁ a₂ : ℕ) (ha₁ : 1 ≤ a₁) (s₁ s₂ : ℕ) (hs₁a : s₁ ≤ a₁) (hs₂a : s₂ + 1 ≤ a₂)
    (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
        PowerSeries.coeff k ((shiftF F a₁ s₁ *
          (1 + PowerSeries.C (PowerSeries.X ^ a₂ : R⟦X⟧) * PowerSeries.X ^ (s₂ + 1))) ^
          (k + 1)))) =
      ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun ij ↦ a₁ * ij.1 + a₂ * ij.2 = n),
        algebraMap ℚ R ((s₁ * ij.1 + (s₂ + 1) * ij.2 + 1 : ℕ) : ℚ)⁻¹ *
          PowerSeries.coeff ij.1 (F ^ (s₁ * ij.1 + (s₂ + 1) * ij.2 + 1)) *
          (((s₁ * ij.1 + (s₂ + 1) * ij.2 + 1).choose ij.2 : ℕ) : R) := by
  simp_rw [main_A2_coeff_term F a₁ a₂ ha₁ s₁ s₂ n]
  by_cases hs : s₁ = 0
  · subst hs; simp only [↓reduceIte]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ ((n - a₂ * (k / (s₂ + 1))) / a₁, k / (s₂ + 1)))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun ij hij ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hk ⊢
      have hm1 : a₁ * ((n - a₂ * (k / (s₂ + 1))) / a₁) = n - a₂ * (k / (s₂ + 1)) :=
        Nat.mul_div_cancel' hk.2.2.2
      have h1 : (n - a₂ * (k / (s₂ + 1))) / a₁ ≤ n :=
        (Nat.div_le_self _ a₁).trans (Nat.sub_le n _)
      have h2 : k / (s₂ + 1) ≤ n := (Nat.div_le_self k (s₂ + 1)).trans (Nat.lt_succ_iff.mp hk.1)
      have hle : a₂ * (k / (s₂ + 1)) ≤ n := hk.2.2.1
      exact ⟨⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2⟩, by omega⟩
    · simp only [Finset.mem_filter, Prod.mk.injEq] at hk₁ hk₂ heq
      rw [← Nat.mul_div_cancel' hk₁.2.1, ← Nat.mul_div_cancel' hk₂.2.1, heq.2]
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      have hle : (s₂ + 1) * ij.2 ≤ n := (Nat.mul_le_mul_right ij.2 hs₂a).trans (by omega)
      refine ⟨(s₂ + 1) * ij.2, ⟨Nat.lt_succ_of_le hle, dvd_mul_right _ _, ?_, ?_⟩, ?_⟩
      · rw [Nat.mul_div_right _ (Nat.succ_pos s₂)]; omega
      · rw [Nat.mul_div_right _ (Nat.succ_pos s₂), show n - a₂ * ij.2 = a₁ * ij.1 by omega]
        exact dvd_mul_right _ _
      · rw [Nat.mul_div_right _ (Nat.succ_pos s₂), show n - a₂ * ij.2 = a₁ * ij.1 by omega,
          Nat.mul_div_right _ ha₁]
    · simp only [Finset.mem_filter] at hk
      rw [zero_mul, zero_add, Nat.mul_div_cancel' hk.2.1]
  · have hs1 : 1 ≤ s₁ := Nat.one_le_iff_ne_zero.mpr hs
    simp only [hs, ↓reduceIte]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.2.1 / s₁, x.2.2 / (s₂ + 1)))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun ij hij ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
        Finset.mem_antidiagonal, Finset.mem_product] at hx ⊢
      have h1 : x.2.1 / s₁ ≤ n := (Nat.div_le_self _ s₁).trans
        ((Nat.le_add_right x.2.1 x.2.2).trans (hx.2.1 ▸ Nat.lt_succ_iff.mp hx.1))
      have h2 : x.2.2 / (s₂ + 1) ≤ n := (Nat.div_le_self _ (s₂ + 1)).trans
        ((Nat.le_add_left x.2.2 x.2.1).trans (hx.2.1 ▸ Nat.lt_succ_iff.mp hx.1))
      exact ⟨⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2⟩, hx.2.2.2.2⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        Prod.mk.injEq] at hx₁ hx₂ heq
      have ha : x₁.2.1 = x₂.2.1 := by
        rw [← Nat.mul_div_cancel' hx₁.2.2.1, ← Nat.mul_div_cancel' hx₂.2.2.1, heq.1]
      have hb : x₁.2.2 = x₂.2.2 := by
        rw [← Nat.mul_div_cancel' hx₁.2.2.2.1, ← Nat.mul_div_cancel' hx₂.2.2.2.1, heq.2]
      exact Sigma.ext (by omega) (heq_of_eq (Prod.ext ha hb))
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      have hk : s₁ * ij.1 + (s₂ + 1) * ij.2 ≤ n :=
        (add_le_add (Nat.mul_le_mul_right ij.1 hs₁a) (Nat.mul_le_mul_right ij.2 hs₂a)).trans
          (by omega)
      refine ⟨⟨s₁ * ij.1 + (s₂ + 1) * ij.2, (s₁ * ij.1, (s₂ + 1) * ij.2)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_antidiagonal,
          true_and]
        refine ⟨Nat.lt_succ_of_le hk, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
        rw [Nat.mul_div_right _ hs1, Nat.mul_div_right _ (Nat.succ_pos s₂)]; exact hij.2
      · rw [Nat.mul_div_right _ hs1, Nat.mul_div_right _ (Nat.succ_pos s₂)]
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rw [show x.1 = s₁ * (x.2.1 / s₁) + (s₂ + 1) * (x.2.2 / (s₂ + 1)) by
        rw [Nat.mul_div_cancel' hx.2.2.1, Nat.mul_div_cancel' hx.2.2.2.1, hx.2.1]]

/-- Explicit summation formula over any commutative `ℚ`-algebra `R` when
`stepSetU rU sU = {(r₁, s₁)}`, `stepSetV rV sV = {(r₂, s₂)}`, `stepSetW rW = {(w, -1)}`, and
`stepSetU rU sU` is disjoint from `stepSetV rV sV`. -/
theorem weightedPathSum_main_A2_ring {I J K R : Type*} [CommRing R] [Algebra ℚ R]
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (r₁ r₂ w : ℕ+) (s₁ s₂ : ℕ)
    (hU : stepSetU rU sU = {((r₁ : ℤ), (s₁ : ℤ))})
    (hV : stepSetV rV sV = {((r₂ : ℤ), (s₂ : ℤ))})
    (hW : stepSetW rW = {((w : ℤ), -1)})
    (f : ℕ+ → R) (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n =
      ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun ij ↦ ((w : ℕ) * s₁ + (r₁ : ℕ)) * ij.1 + ((w : ℕ) * s₂ + (r₂ : ℕ)) * ij.2 = n),
        algebraMap ℚ R ((s₁ * ij.1 + (s₂ + 1) * ij.2 + 1 : ℕ) : ℚ)⁻¹ *
          PowerSeries.coeff ij.1 (weightSeries f ^ (s₁ * ij.1 + (s₂ + 1) * ij.2 + 1)) *
          (((s₁ * ij.1 + (s₂ + 1) * ij.2 + 1).choose ij.2 : ℕ) : R) := by
  let rU' : Unit → ℕ+ := fun _ ↦ r₁; let sU' : Unit → ℕ := fun _ ↦ s₁
  let rV' : Unit → ℕ+ := fun _ ↦ r₂; let sV' : Unit → ℕ := fun _ ↦ s₂
  let rW' : Unit → ℕ+ := fun _ ↦ w
  have hU' := stepSetU_unit r₁ s₁; have hV' := stepSetV_unit r₂ s₂; have hW' := stepSetW_unit w
  have hdisj' : Disjoint (stepSetU rU' sU') (stepSetV rV' sV') := by
    rw [hU', hV', ← hU, ← hV]; exact hdisjUV
  rw [weightedPathSum_congr_sets (hU.trans hU'.symm) (hV.trans hV'.symm) (hW.trans hW'.symm) f n]
  let a₁ : ℕ := (w : ℕ) * s₁ + (r₁ : ℕ); let a₂ : ℕ := (w : ℕ) * s₂ + (r₂ : ℕ)
  have ha₁ : 1 ≤ a₁ := le_trans r₁.pos (Nat.le_add_left _ _)
  have hs₁a : s₁ ≤ a₁ := le_trans (Nat.le_mul_of_pos_left s₁ w.pos) (Nat.le_add_right _ _)
  have hs₂a : s₂ + 1 ≤ a₂ := add_le_add (Nat.le_mul_of_pos_left s₂ w.pos) r₂.pos
  let V_shift : (R⟦X⟧)⟦X⟧ :=
    1 + PowerSeries.C (PowerSeries.X ^ a₂ : R⟦X⟧) * PowerSeries.X ^ (s₂ + 1)
  have hW_eq : univarStepSeries (R := R) rW' = PowerSeries.X ^ (w : ℕ) :=
    univarStepSeries_singleton rW' (fun _ _ _ ↦ rfl) w hW'
  have hU_eq : bivariateStepSeries (R := R) rU' sU' =
      PowerSeries.C (PowerSeries.X ^ (r₁ : ℕ) : R⟦X⟧) * PowerSeries.X ^ s₁ :=
    bivariateStepSeries_singleton rU' sU' (fun _ _ _ ↦ rfl) r₁ s₁ hU'
  have hV_eq : bivariateStepSeries (R := R) rV' sV' =
      PowerSeries.C (PowerSeries.X ^ (r₂ : ℕ) : R⟦X⟧) * PowerSeries.X ^ s₂ :=
    bivariateStepSeries_singleton rV' sV' (fun _ _ _ ↦ rfl) r₂ s₂ (by rwa [← stepSetV_eq_stepSetU])
  have hV_const : PowerSeries.constantCoeff V_shift = 1 := by
    dsimp only [V_shift]
    rw [map_add, PowerSeries.constantCoeff_one, map_mul, map_pow PowerSeries.constantCoeff,
      PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero s₂), mul_zero, add_zero]
  have hV_eval : ∀ Pbar : (R⟦X⟧)⟦X⟧, PowerSeries.constantCoeff Pbar = 0 → HasPolyXCoeffs Pbar →
      HasPolyXCoeffs (V_shift.subst Pbar) ∧
        evalZOne (V_shift.subst Pbar) =
          1 + evalZOne Pbar * evalOuter (univarStepSeries rW' * evalZOne Pbar)
            (bivariateStepSeries rV' sV') := by
    intro Pbar hP0 hPpoly
    have hsubP : PowerSeries.HasSubst Pbar := PowerSeries.HasSubst.of_constantCoeff_zero' hP0
    have hsub : V_shift.subst Pbar =
        1 + PowerSeries.C (PowerSeries.X ^ a₂ : R⟦X⟧) * Pbar ^ (s₂ + 1) := by
      dsimp only [V_shift]
      rw [← PowerSeries.coe_substAlgHom hsubP, map_add, map_one,
        map_mul (PowerSeries.substAlgHom hsubP), map_pow (PowerSeries.substAlgHom hsubP),
        PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]; rfl
    have h1 := hasPolyXCoeffs_and_evalZOne_one (R := R)
    have hC := hasPolyXCoeffs_and_evalZOne_C (PowerSeries.X ^ a₂ : R⟦X⟧)
    have hp := hasPolyXCoeffs_and_evalZOne_pow hPpoly (s₂ + 1)
    have hm := hasPolyXCoeffs_and_evalZOne_mul hC.1 hp.1
    have ha := hasPolyXCoeffs_and_evalZOne_add h1.1 hm.1
    have hy0 : PowerSeries.constantCoeff (univarStepSeries (R := R) rW' * evalZOne Pbar) = 0 := by
      simp [map_mul, constantCoeff_univarStepSeries]
    rw [hsub]; refine ⟨ha.1, ?_⟩
    rw [ha.2, h1.2, hm.2, hC.2, hp.2, hV_eq, evalOuter_C_X_pow_mul_X_pow hy0 (r₂ : ℕ) s₂, hW_eq,
      mul_pow, ← pow_mul, pow_succ (evalZOne Pbar) s₂,
      show PowerSeries.X ^ a₂ = PowerSeries.X ^ ((w : ℕ) * s₂) * PowerSeries.X ^ (r₂ : ℕ) by
        rw [← pow_add]]
    ring
  have hU_eval : ∀ Q : R⟦X⟧,
      evalOuter (univarStepSeries rW' * Q) (bivariateStepSeries (R := R) rU' sU') =
        PowerSeries.X ^ a₁ * Q ^ s₁ := by
    intro Q
    have hy0 : PowerSeries.constantCoeff (univarStepSeries (R := R) rW' * Q) = 0 := by
      simp [map_mul, constantCoeff_univarStepSeries]
    rw [hU_eq, evalOuter_C_X_pow_mul_X_pow hy0 (r₁ : ℕ) s₁, hW_eq, mul_pow, ← pow_mul,
      ← mul_assoc, ← pow_add, add_comm (r₁ : ℕ)]
  have hbound : ∀ m₀ k : ℕ, m₀ + 1 ≤ k →
      PowerSeries.coeff m₀ (PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
        PowerSeries.coeff k ((shiftF (weightSeries f) a₁ s₁ * V_shift) ^ (k + 1))) = 0 := by
    intro m₀ k hnk; rw [main_A2_coeff_term (weightSeries f) a₁ a₂ ha₁ s₁ s₂ m₀ k]
    split_ifs with hs hcond
    · have hm : (s₂ + 1) * (k / (s₂ + 1)) = k := Nat.mul_div_cancel' hcond.1
      have hle : k ≤ a₂ * (k / (s₂ + 1)) :=
        le_trans (le_of_eq hm.symm) (Nat.mul_le_mul_right _ hs₂a)
      omega
    · rfl
    · refine Finset.sum_eq_zero fun ab hab ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
      have hm1 := Nat.mul_div_cancel' hab.2.1; have hm2 := Nat.mul_div_cancel' hab.2.2.1
      have h1 := Nat.mul_le_mul_right (ab.1 / s₁) hs₁a
      have h2 := Nat.mul_le_mul_right (ab.2 / (s₂ + 1)) hs₂a; omega
  rw [main_lagrange_bridge rU' sU' rV' sV' rW' (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) hdisj' f a₁ s₁ ha₁ V_shift hV_const hV_eval hU_eval hbound n]
  exact main_A2_coeff_sum (weightSeries f) a₁ a₂ ha₁ s₁ s₂ hs₁a hs₂a n

/-- Explicit summation formula over `ℂ` when `stepSetU rU sU = {(r₁, s₁)}`,
`stepSetV rV sV = {(r₂, s₂)}`, `stepSetW rW = {(w, -1)}`, and `stepSetU rU sU` is disjoint from
`stepSetV rV sV`. -/
theorem weightedPathSum_main_A2 {I J K : Type*}
    (rU : I → ℕ+) (sU : I → ℕ) (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+)
    (hdisjUV : Disjoint (stepSetU rU sU) (stepSetV rV sV))
    (r₁ r₂ w : ℕ+) (s₁ s₂ : ℕ)
    (hU : stepSetU rU sU = {((r₁ : ℤ), (s₁ : ℤ))})
    (hV : stepSetV rV sV = {((r₂ : ℤ), (s₂ : ℤ))})
    (hW : stepSetW rW = {((w : ℤ), -1)})
    (f : ℕ+ → ℂ) (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n =
      ∑ ij ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun ij ↦ ((w : ℕ) * s₁ + (r₁ : ℕ)) * ij.1 + ((w : ℕ) * s₂ + (r₂ : ℕ)) * ij.2 = n),
        ((s₁ * ij.1 + (s₂ + 1) * ij.2 + 1 : ℕ) : ℂ)⁻¹ *
          PowerSeries.coeff ij.1 (weightSeries f ^ (s₁ * ij.1 + (s₂ + 1) * ij.2 + 1)) *
          ((Nat.choose (s₁ * ij.1 + (s₂ + 1) * ij.2 + 1) ij.2 : ℕ) : ℂ) := by
  simpa [eq_ratCast] using
    weightedPathSum_main_A2_ring rU sU rV sV rW hdisjUV r₁ r₂ w s₁ s₂ hU hV hW f n

end MainTheorem

end Papers.arxiv_2501_01152
