module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.ShiftedHopfLax

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Dynamic Programming Principle and Caputo Subsolution Theorem (Section 3)

This module formalizes Section 3 of `arXiv:2501.05804v1` for general nonnegative `2`-homogeneous
continuous Lagrangians `L` satisfying `(9)` (together with radial monotonicity
`‖u‖ ≤ ‖v‖ → L u ≤ L v` for Euclidean sublinear sections in `Remark Eq. (13)/(14)` and
`Theorem 3.2`) and their `quadraticLag` instantiations:

1. **Dynamic programming principle (`Lemma 2.4` & `Remark Eq. (13)/(14)`)**:
   `fiberHopfLax_dpp_le`, `fiberHopfLax_dpp`, `fiberHopfLax_dpp_of_one_le`,
   `fiberHopfLax_time_sub_le`, `process_dpp_of_one_le`, `setIntegral_fiberHopfLax_dpp_event`,
   `process_dpp_shiftedInverseSubordinator`, `stoppingTime_fiberHopfLax_dpp_sublinear`,
   `stoppingTime_process_dpp_sublinear`, plus `quadraticLag` specializations.
2. **Fractional integration step (`main.tex` lines 503–506)**:
   `riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_contDiffOn`,
   `caputoDeriv_add_le_zero_of_deriv_add_riemannLiouvilleDeriv_le`,
   `caputoDeriv_add_le_zero_witness`.
3. **General Caputo subsolution theorem (`Theorem 3.2`, `\label{Teorema3.2}`)**:
   `caputoDeriv_nonpos_of_antitoneOn`, `integrable_fiberHopfLax_comp_of_integrable`,
   `process_caputo_subsolution_of_one_le`, `shiftedInverseSubordinator_caputo_subsolution`, and
   `quadraticLag` specializations (`*_quadraticLag`).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2501.05804v1`, Section 3):
  * Lemma 2.4 (`\label{Lemma2.4}`, lines 413–435): `fiberHopfLax_dpp_of_one_le`,
    `process_dpp_of_one_le`, `process_dpp_shiftedInverseSubordinator`,
    `setIntegral_fiberHopfLax_dpp_event`.
  * Remark Eq. (13) (`\label{equation2.8}`, lines 437–442) and Eq. (14) (`\label{equation3.4}`,
    lines 450–456): `stoppingTime_fiberHopfLax_dpp_sublinear`, `stoppingTime_process_dpp_sublinear`.
  * Fractional integration step (`Eq. (15)` `\label{eq3.6}`, lines 475–506):
    `riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_contDiffOn`,
    `caputoDeriv_add_le_zero_of_deriv_add_riemannLiouvilleDeriv_le`.
  * Theorem 3.2 (`\label{Teorema3.2}`, lines 401–409):
    `caputoDeriv_nonpos_of_antitoneOn`, `process_caputo_subsolution_of_one_le`,
    `shiftedInverseSubordinator_caputo_subsolution`.

## Formalization notes

* In `main.tex` lines 402, 414, and 438, `E_t ≥ 1` fails with positive probability (`Errata.lean`),
  and omitting `E_t ≥ 1` invalidates `Lemma 2.4` and `Theorem 3.2` when `K < 1`.
* Moreover, hypotheses `(9)`–`(10)` alone (without `2`-homogeneity, as implicitly used in
  `main.tex:430`, and radial monotonicity in `Theorem 3.2`) are insufficient even when `1 ≤ E_t`
  and `1 ≤ K`: `huberLag` satisfies `(9)`–`(10)` yet violates `Lemma 2.4` and `Theorem 3.2`
  (`ErrataGeneral.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Dynamic programming principle (`Lemma 2.4` and `Remark Eq. (13)/(14)`) -/

section DynamicProgramming

private lemma inverseStableSubordinator_mono_of_tendsto {s t : ℝ} (hst : s ≤ t) {ω : ℚ → ℝ}
    (hω_top : Tendsto (fun M : ℕ ↦ (subordinatorEval (M : ℝ≥0) ω : ℝ)) atTop atTop) :
    inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω := by
  have hne : {r : ℝ | 0 < r ∧ t < (subordinatorEval (Real.toNNReal r) ω : ℝ)}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω_top.eventually_gt_atTop t)
    refine ⟨max M 1, by positivity, ?_⟩
    have hmono : (subordinatorEval (M : ℝ≥0) ω : ℝ) ≤
        (subordinatorEval (Real.toNNReal (max (M : ℝ) 1)) ω : ℝ) := by
      refine NNReal.coe_le_coe.mpr (subordinatorEval_monotone ω ?_)
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      exact le_max_left _ _
    exact lt_of_lt_of_le (hM M le_rfl) hmono
  exact inverseStableSubordinator_mono_of_nonempty hst hne

/-- Nonnegative homogeneity of `quadraticLag`: `quadraticLag (a • v) = a ^ 2 * quadraticLag v`
for `0 ≤ a`. -/
theorem quadraticLag_homog {κ : ℕ} {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)) (_ha : 0 ≤ a) :
    quadraticLag (a • v) = a ^ 2 * quadraticLag v := by
  rw [quadraticLag_def, quadraticLag_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Radial monotonicity of `quadraticLag`: `‖u‖ ≤ ‖v‖ → quadraticLag u ≤ quadraticLag v`. -/
theorem quadraticLag_radialMono {κ : ℕ} {u v : EuclideanSpace ℝ (Fin κ)} (huv : ‖u‖ ≤ ‖v‖) :
    quadraticLag u ≤ quadraticLag v := by
  rw [quadraticLag_def, quadraticLag_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg u) huv 2) (by positivity)

private lemma lag_zero_of_homog {κ : ℕ} {L : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v) :
    L 0 = 0 := by
  simpa using hL_homog (a := (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin κ)) le_rfl

private lemma mul_inv_smul_of_homog {κ : ℕ} {L : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin κ)) :
    r * L (r⁻¹ • v) = L v / r := by
  rw [hL_homog v (inv_nonneg.mpr hr.le)]
  field_simp [hr.ne']

private lemma sqrt_smul_of_homog {κ : ℕ} {L : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {a : ℝ} (ha : 0 ≤ a) (v : EuclideanSpace ℝ (Fin κ)) :
    Real.sqrt (L (a • v)) = a * Real.sqrt (L v) := by
  rw [hL_homog v ha, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Sharp fiber-level time increment bound for `fiberHopfLax` with any nonnegative
`2`-homogeneous Lagrangian `L`: for `0 < r₁ ≤ r₂`,
`0 ≤ Φ(r₁, x) - Φ(r₂, x) ≤ sectionOsc f * ((r₂ - r₁) / r₁)`. -/
theorem fiberHopfLax_time_sub_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (x : Y) :
    0 ≤ fiberHopfLax hsec hπ L r₁ x - fiberHopfLax hsec hπ L r₂ x ∧
      fiberHopfLax hsec hπ L r₁ x - fiberHopfLax hsec hπ L r₂ x ≤
        sectionOsc f * ((r₂ - r₁) / r₁) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hL_bdd : BddBelow (range L) := ⟨0, forall_mem_range.2 hL_nn⟩
  have : Nonempty Y := ⟨x⟩
  have hanti : fiberHopfLax hsec hπ L r₂ x ≤ fiberHopfLax hsec hπ L r₁ x :=
    le_fiberHopfLax hsec hπ fun z ↦ by
      have hle := fiberHopfLax_le hsec hπ hf hL_bdd hr₂.le x z
      have hrew1 := mul_inv_smul_of_homog hL_homog hr₁ (f x - closestFiberPoint hsec hπ (f x) z)
      have hrew2 := mul_inv_smul_of_homog hL_homog hr₂ (f x - closestFiberPoint hsec hπ (f x) z)
      have hdiv : L (f x - closestFiberPoint hsec hπ (f x) z) / r₂ ≤
          L (f x - closestFiberPoint hsec hπ (f x) z) / r₁ :=
        div_le_div_of_nonneg_left (hL_nn _) hr₁ hr₁₂
      linarith
  refine ⟨sub_nonneg.mpr hanti, ?_⟩
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  let q : ℝ := (r₂ - r₁) / r₁
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hr₁₂) hr₁.le
  let ε : ℝ := ε' / (1 + q)
  have hε : 0 < ε := div_pos hε' (by linarith)
  have hlt : (⨅ z : Y, r₂ * L (r₂⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) +
      sectionMaxCoord f z) < fiberHopfLax hsec hπ L r₂ x + ε := by
    rw [← fiberHopfLax_def]; exact lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty _) hlt
  let lval : ℝ := L (f x - closestFiberPoint hsec hπ (f x) z)
  have hz_rew : lval / r₂ + sectionMaxCoord f z < fiberHopfLax hsec hπ L r₂ x + ε := by
    rwa [← mul_inv_smul_of_homog hL_homog hr₂]
  have hself : fiberHopfLax hsec hπ L r₂ x ≤ sectionMaxCoord f x := by
    simpa [lag_zero_of_homog hL_homog] using fiberHopfLax_le_self hsec hπ hf hL_bdd hr₂.le x
  have hl_bnd : lval / r₂ < sectionOsc f + ε := by
    have hosc := sectionMaxCoord_sub_le_sectionOsc hf x z
    linarith
  have hle_r1 : fiberHopfLax hsec hπ L r₁ x ≤ lval / r₁ + sectionMaxCoord f z := by
    rw [← mul_inv_smul_of_homog hL_homog hr₁]
    exact fiberHopfLax_le hsec hπ hf hL_bdd hr₁.le x z
  have hdiff_id : lval / r₁ - lval / r₂ = (lval / r₂) * q := by
    dsimp only [q]; field_simp [hr₁.ne', hr₂.ne']
  have hprod : (lval / r₂) * q ≤ (sectionOsc f + ε) * q :=
    mul_le_mul_of_nonneg_right hl_bnd.le hq_nn
  have heps : (sectionOsc f + ε) * q + ε = sectionOsc f * q + ε' := by
    dsimp only [ε]; field_simp [(by linarith : 1 + q ≠ 0)]; ring
  linarith

/-- Unconditional pathwise dynamic programming inequality for `fiberHopfLax` with any nonnegative
`2`-homogeneous Lagrangian `L` satisfying `(9)` at any `0 < r₁ ≤ r₂`:
`fiberHopfLax hsec hπ L r₂ x ≤ (C / r₂) * √(L (f x - f y)) + fiberHopfLax hsec hπ L r₁ y`.
This avoids division-by-zero collapse along flat pauses `r₁ = r₂`. -/
theorem fiberHopfLax_dpp_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {C : ℝ}
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (x y : Y) :
    fiberHopfLax hsec hπ L r₂ x ≤
      (C / r₂) * Real.sqrt (L (f x - f y)) + fiberHopfLax hsec hπ L r₁ y := by
  have : Nonempty Y := ⟨x⟩
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hL_bdd : BddBelow (range L) := ⟨0, forall_mem_range.2 hL_nn⟩
  rw [sub_le_iff_le_add'.symm]
  refine le_fiberHopfLax hsec hπ fun z ↦ sub_le_comm.mp ?_
  have h1 := fiberHopfLax_le hsec hπ hf hL_bdd hr₂.le x z
  have h9 := hL_diff hr₂ x y z
  rw [sqrt_smul_of_homog hL_homog (inv_nonneg.mpr hr₂.le)] at h9
  have hmono_r :
      r₂ * L (r₂⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        r₁ * L (r₁⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) := by
    rw [mul_inv_smul_of_homog hL_homog hr₂, mul_inv_smul_of_homog hL_homog hr₁]
    exact div_le_div_of_nonneg_left (hL_nn _) hr₁ hr₁₂
  have hcr : C * (r₂⁻¹ * Real.sqrt (L (f x - f y))) = (C / r₂) * Real.sqrt (L (f x - f y)) := by
    ring
  linarith

/-- Strict-increment dynamic programming inequality (`Lemma 2.4` pathwise form) for `0 < r₁ < r₂`:
`fiberHopfLax hsec hπ L r₂ x ≤
  (C / r₂) * ((r₂ - r₁) * √(L ((r₂ - r₁)⁻¹ • (f x - f y)))) + fiberHopfLax hsec hπ L r₁ y`. -/
theorem fiberHopfLax_dpp {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {C : ℝ}
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (x y : Y) :
    fiberHopfLax hsec hπ L r₂ x ≤
      (C / r₂) * ((r₂ - r₁) * Real.sqrt (L ((r₂ - r₁)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ L r₁ y := by
  have hle := fiberHopfLax_dpp_le hsec hπ hf hL_nn hL_homog hL_diff hr₁ hr₁₂.le x y
  have hdiff : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hrew : (r₂ - r₁) * Real.sqrt (L ((r₂ - r₁)⁻¹ • (f x - f y))) =
      Real.sqrt (L (f x - f y)) := by
    rw [sqrt_smul_of_homog hL_homog (inv_nonneg.mpr hdiff.le), ← mul_assoc,
      mul_inv_cancel₀ hdiff.ne', one_mul]
  rwa [hrew]

/-- **Lemma 2.4** (`\label{Lemma2.4}`, general `E_t ≥ 1` pathwise form) for nonnegative
`2`-homogeneous `L` satisfying `(9)`: when `0 < r₁ < r₂` and `1 ≤ r₂`,
`fiberHopfLax hsec hπ L r₂ x ≤
  C * ((r₂ - r₁) * √(L ((r₂ - r₁)⁻¹ • (f x - f y)))) + fiberHopfLax hsec hπ L r₁ y`. -/
theorem fiberHopfLax_dpp_of_one_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : 1 ≤ r₂) (x y : Y) :
    fiberHopfLax hsec hπ L r₂ x ≤
      C * ((r₂ - r₁) * Real.sqrt (L ((r₂ - r₁)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ L r₁ y := by
  have hle := fiberHopfLax_dpp hsec hπ hf hL_nn hL_homog hL_diff hr₁ hr₁₂ x y
  have hfac : C / r₂ ≤ C := div_le_self hC hr₂
  have hmul_nn : 0 ≤ (r₂ - r₁) * Real.sqrt (L ((r₂ - r₁)⁻¹ • (f x - f y))) :=
    mul_nonneg (sub_nonneg.mpr hr₁₂.le) (Real.sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hfac hmul_nn]

/-- **Lemma 2.4** (`\label{Lemma2.4}`, general `L` expectation form for any `≥ 1` monotone
time-change process). -/
theorem process_dpp_of_one_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E_s E_t : Ω → ℝ} (x y : Y)
    (hEt_mono : ∀ᵐ ω ∂μ, 0 < E_s ω ∧ E_s ω < E_t ω ∧ 1 ≤ E_t ω)
    (hint_t : Integrable (fun ω ↦ fiberHopfLax hsec hπ L (E_t ω) x) μ)
    (hint_rhs : Integrable (fun ω ↦
      C * ((E_t ω - E_s ω) * Real.sqrt (L ((E_t ω - E_s ω)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ L (E_s ω) y) μ) :
    (∫ ω, fiberHopfLax hsec hπ L (E_t ω) x ∂μ) ≤
      ∫ ω, (C * ((E_t ω - E_s ω) * Real.sqrt (L ((E_t ω - E_s ω)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ L (E_s ω) y) ∂μ := by
  refine integral_mono_ae hint_t hint_rhs ?_
  filter_upwards [hEt_mono] with ω ⟨hs0, hst, ht1⟩
  exact fiberHopfLax_dpp_of_one_le hsec hπ hf hL_nn hL_homog hC hL_diff hs0 hst ht1 x y

/-- Event-restricted **Lemma 2.4** DPP for the genuine inverse `β`-stable subordinator on the
event `{ω | 1 ≤ inverseStableSubordinator t ω}` for any nonnegative `2`-homogeneous continuous
Lagrangian `L` satisfying `(9)`, `0 < β < 1`, and `0 < s < t`. -/
theorem setIntegral_fiberHopfLax_dpp_event {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) (hst : s < t) (x y : Y) :
    (∫ ω in {ω | 1 ≤ inverseStableSubordinator t ω},
        fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β))) ≤
      ∫ ω in {ω | 1 ≤ inverseStableSubordinator t ω},
        (C * Real.sqrt (L (f x - f y)) +
          fiberHopfLax hsec hπ L (inverseStableSubordinator s ω) y)
        ∂(stableSubPathLaw (2 * β)) := by
  let S : Set (ℚ → ℝ) := {ω | 1 ≤ inverseStableSubordinator t ω}
  have ht : 0 < t := lt_trans hs hst
  have hL_bdd : BddBelow (range L) := ⟨0, forall_mem_range.2 hL_nn⟩
  have hint_t : IntegrableOn
      (fun ω ↦ fiberHopfLax hsec hπ L (inverseStableSubordinator t ω) x) S
      (stableSubPathLaw (2 * β)) :=
    (integrable_fiberHopfLax_comp_inverseStableSubordinator hsec hπ hf hL_cont hL_bdd
      hβ0 hβ1 ht x).integrableOn
  have hint_s : IntegrableOn
      (fun ω ↦ fiberHopfLax hsec hπ L (inverseStableSubordinator s ω) y) S
      (stableSubPathLaw (2 * β)) :=
    (integrable_fiberHopfLax_comp_inverseStableSubordinator hsec hπ hf hL_cont hL_bdd
      hβ0 hβ1 hs y).integrableOn
  have hint_rhs : IntegrableOn
      (fun ω ↦ C * Real.sqrt (L (f x - f y)) +
        fiberHopfLax hsec hπ L (inverseStableSubordinator s ω) y) S
      (stableSubPathLaw (2 * β)) :=
    (integrableOn_const (hs := measure_ne_top _ _)).add hint_s
  refine setIntegral_mono_ae_restrict hint_t hint_rhs ?_
  have hS_meas : MeasurableSet S := (measurable_inverseStableSubordinator t) measurableSet_Ici
  have hae_pos : ∀ᵐ ω ∂(stableSubPathLaw (2 * β)), 0 < inverseStableSubordinator s ω := by
    have hmap_0 : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator s ω ≤ 0} = 0 := by
      have hmeas := measurable_inverseStableSubordinator s
      have heq : (stableSubPathLaw (2 * β)) {ω | inverseStableSubordinator s ω ≤ 0} =
          ((stableSubPathLaw (2 * β)).map (inverseStableSubordinator s)) (Iic 0) := by
        rw [Measure.map_apply hmeas measurableSet_Iic]; rfl
      rw [heq, map_inverseStableSubordinator hβ0 hβ1 hs, withDensity_apply _ measurableSet_Iic,
        setLIntegral_eq_zero_iff measurableSet_Iic
          (measurable_inverseStableDensity β s).ennreal_ofReal]
      filter_upwards with r hr
      simp [inverseStableDensity_of_nonpos_left β hr s]
    rw [ae_iff]
    convert hmap_0 using 2
    ext ω; simp [not_lt]
  change ∀ᵐ ω ∂((stableSubPathLaw (2 * β)).restrict S), _
  rw [ae_restrict_iff' hS_meas]
  filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1, hae_pos] with ω hω_top hωs hωS
  have hE_le : inverseStableSubordinator s ω ≤ inverseStableSubordinator t ω :=
    inverseStableSubordinator_mono_of_tendsto hst.le hω_top
  have hstep := fiberHopfLax_dpp_le hsec hπ hf hL_nn hL_homog hL_diff hωs hE_le x y
  have hdiv_le : C / inverseStableSubordinator t ω ≤ C := div_le_self hC hωS
  have hmul_le := mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg (L (f x - f y)))
  linarith

/-- Non-vacuous **Lemma 2.4** expectation DPP on `shiftedInverseSubordinator` (`1 ≤ 1 + E_t ω`
everywhere) for any nonnegative `2`-homogeneous `L` satisfying `(9)`. -/
theorem process_dpp_shiftedInverseSubordinator {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hst : s ≤ t) (x y : Y)
    (hint_t : Integrable (fun ω ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x)
      (stableSubPathLaw (2 * β)))
    (hint_s : Integrable (fun ω ↦ fiberHopfLax hsec hπ L (shiftedInverseSubordinator s ω) y)
      (stableSubPathLaw (2 * β))) :
    (∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β))) ≤
      C * Real.sqrt (L (f x - f y)) +
        ∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator s ω) y
          ∂(stableSubPathLaw (2 * β)) := by
  have hint_rhs : Integrable (fun ω ↦
      C * Real.sqrt (L (f x - f y)) +
        fiberHopfLax hsec hπ L (shiftedInverseSubordinator s ω) y)
      (stableSubPathLaw (2 * β)) := (integrable_const _).add hint_s
  have hmono_int : (∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) x
      ∂(stableSubPathLaw (2 * β))) ≤
      ∫ ω, (C * Real.sqrt (L (f x - f y)) +
        fiberHopfLax hsec hπ L (shiftedInverseSubordinator s ω) y)
      ∂(stableSubPathLaw (2 * β)) := by
    refine integral_mono_ae hint_t hint_rhs ?_
    filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1] with ω hω_top
    have hE_le : shiftedInverseSubordinator s ω ≤ shiftedInverseSubordinator t ω := by
      rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]
      linarith [inverseStableSubordinator_mono_of_tendsto hst hω_top]
    have hs1 : 0 < shiftedInverseSubordinator s ω :=
      lt_of_lt_of_le zero_lt_one (one_le_shiftedInverseSubordinator s ω)
    have ht1 : 1 ≤ shiftedInverseSubordinator t ω := one_le_shiftedInverseSubordinator t ω
    have hstep := fiberHopfLax_dpp_le hsec hπ hf hL_nn hL_homog hL_diff hs1 hE_le x y
    have hmul_le :=
      mul_le_mul_of_nonneg_right (div_le_self hC ht1) (Real.sqrt_nonneg (L (f x - f y)))
    linarith
  rw [integral_add (integrable_const _) hint_s, integral_const, smul_eq_mul] at hmono_int
  simpa [measureReal_def] using hmono_int

/-- **Remark Eq. (13) and Eq. (14)** (`\label{equation2.8}`, `\label{equation3.4}`):
for a compact subset `Y ⊆ EuclideanSpace ℝ (Fin κ)`, sublinear section
`f : Y → EuclideanSpace ℝ (Fin κ)`, nonnegative `2`-homogeneous radially monotone `L`
satisfying `(9)`, stopping time `τ : Ω → ℝ`, monotone `≥ 1` time-change `E`, and controlled
path `y : Ω → Y` satisfying `(x : _) - (y ω : _) = (E t ω - E (τ ω) ω) • (q : _)`,
`fiberHopfLax hsec hπ L (E t ω) x - fiberHopfLax hsec hπ L (E (τ ω) ω) (y ω) ≤
  C * ((E t ω - E (τ ω) ω) * √(L (f q)))`. -/
theorem stoppingTime_fiberHopfLax_dpp_sublinear {κ : ℕ} [NeZero κ]
    {Y : Set (EuclideanSpace ℝ (Fin κ))} [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    (hf_sub : IsSublinearSection f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    (hL_rad : ∀ {u v : EuclideanSpace ℝ (Fin κ)}, ‖u‖ ≤ ‖v‖ → L u ≤ L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {t : ℝ} {Ω : Type*} (E : ℝ → Ω → ℝ) (τ : Ω → ℝ) (x q : Y) (y : Ω → Y)
    (hE_pos : ∀ ω, 0 < E (τ ω) ω) (hE_le : ∀ ω, E (τ ω) ω ≤ E t ω)
    (hE_one : ∀ ω, 1 ≤ E t ω)
    (hctrl : ∀ ω, (x : EuclideanSpace ℝ (Fin κ)) - (y ω : EuclideanSpace ℝ (Fin κ)) =
      (E t ω - E (τ ω) ω) • (q : EuclideanSpace ℝ (Fin κ))) (ω : Ω) :
    fiberHopfLax hsec hπ L (E t ω) x - fiberHopfLax hsec hπ L (E (τ ω) ω) (y ω) ≤
      C * ((E t ω - E (τ ω) ω) * Real.sqrt (L (f q))) := by
  have hstep := fiberHopfLax_dpp_le hsec hπ hf hL_nn hL_homog hL_diff
    (hE_pos ω) (hE_le ω) x (y ω)
  have hδ : 0 ≤ E t ω - E (τ ω) ω := sub_nonneg.mpr (hE_le ω)
  have hsublin : ‖f x - f (y ω)‖ ≤ ‖(E t ω - E (τ ω) ω) • f q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact hf_sub.norm_sub_le hδ (hctrl ω)
  have hL_le : Real.sqrt (L (f x - f (y ω))) ≤ (E t ω - E (τ ω) ω) * Real.sqrt (L (f q)) := by
    calc Real.sqrt (L (f x - f (y ω))) ≤ Real.sqrt (L ((E t ω - E (τ ω) ω) • f q)) :=
          Real.sqrt_le_sqrt (hL_rad hsublin)
      _ = (E t ω - E (τ ω) ω) * Real.sqrt (L (f q)) :=
          sqrt_smul_of_homog hL_homog hδ (f q)
  have hdiv : C / E t ω ≤ C := div_le_self hC (hE_one ω)
  have hprod : (C / E t ω) * Real.sqrt (L (f x - f (y ω))) ≤
      C * ((E t ω - E (τ ω) ω) * Real.sqrt (L (f q))) :=
    mul_le_mul hdiv hL_le (Real.sqrt_nonneg _) hC
  linarith

/-- Expectation form of **Remark Eq. (13)/(14)** (`\label{equation2.8}`, `\label{equation3.4}`).
-/
theorem stoppingTime_process_dpp_sublinear {κ : ℕ} [NeZero κ]
    {Y : Set (EuclideanSpace ℝ (Fin κ))} [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    (hf_sub : IsSublinearSection f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    (hL_rad : ∀ {u v : EuclideanSpace ℝ (Fin κ)}, ‖u‖ ≤ ‖v‖ → L u ≤ L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : ℝ} (E : ℝ → Ω → ℝ) (τ : Ω → ℝ)
    (x q : Y) (y : Ω → Y)
    (hE_pos : ∀ᵐ ω ∂μ, 0 < E (τ ω) ω) (hE_le : ∀ᵐ ω ∂μ, E (τ ω) ω ≤ E t ω)
    (hE_one : ∀ᵐ ω ∂μ, 1 ≤ E t ω)
    (hctrl : ∀ᵐ ω ∂μ, (x : EuclideanSpace ℝ (Fin κ)) - (y ω : EuclideanSpace ℝ (Fin κ)) =
      (E t ω - E (τ ω) ω) • (q : EuclideanSpace ℝ (Fin κ)))
    (hint_t : Integrable (fun ω ↦ fiberHopfLax hsec hπ L (E t ω) x) μ)
    (hint_y : Integrable (fun ω ↦ fiberHopfLax hsec hπ L (E (τ ω) ω) (y ω)) μ)
    (hint_diff : Integrable (fun ω ↦ E t ω - E (τ ω) ω) μ) :
    (∫ ω, fiberHopfLax hsec hπ L (E t ω) x ∂μ) -
        (∫ ω, fiberHopfLax hsec hπ L (E (τ ω) ω) (y ω) ∂μ) ≤
      (C * Real.sqrt (L (f q))) * ∫ ω, (E t ω - E (τ ω) ω) ∂μ := by
  let M : ℝ := C * Real.sqrt (L (f q))
  have hint_sub : Integrable (fun ω ↦
      fiberHopfLax hsec hπ L (E t ω) x - fiberHopfLax hsec hπ L (E (τ ω) ω) (y ω)) μ :=
    hint_t.sub hint_y
  have hint_rhs : Integrable (fun ω ↦ M * (E t ω - E (τ ω) ω)) μ := hint_diff.const_mul M
  rw [← integral_sub hint_t hint_y, ← integral_const_mul]
  refine integral_mono_ae hint_sub hint_rhs ?_
  filter_upwards [hE_pos, hE_le, hE_one, hctrl] with ω hpos hle hone hc
  have hstep := fiberHopfLax_dpp_le hsec hπ hf hL_nn hL_homog hL_diff hpos hle x (y ω)
  have hδ : 0 ≤ E t ω - E (τ ω) ω := sub_nonneg.mpr hle
  have hsublin : ‖f x - f (y ω)‖ ≤ ‖(E t ω - E (τ ω) ω) • f q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    exact hf_sub.norm_sub_le hδ hc
  have hL_le : Real.sqrt (L (f x - f (y ω))) ≤ (E t ω - E (τ ω) ω) * Real.sqrt (L (f q)) := by
    calc Real.sqrt (L (f x - f (y ω))) ≤ Real.sqrt (L ((E t ω - E (τ ω) ω) • f q)) :=
          Real.sqrt_le_sqrt (hL_rad hsublin)
      _ = (E t ω - E (τ ω) ω) * Real.sqrt (L (f q)) :=
          sqrt_smul_of_homog hL_homog hδ (f q)
  have hdiv : C / E t ω ≤ C := div_le_self hC hone
  have hprod : (C / E t ω) * Real.sqrt (L (f x - f (y ω))) ≤ M * (E t ω - E (τ ω) ω) := by
    calc (C / E t ω) * Real.sqrt (L (f x - f (y ω))) ≤
          C * ((E t ω - E (τ ω) ω) * Real.sqrt (L (f q))) :=
          mul_le_mul hdiv hL_le (Real.sqrt_nonneg _) hC
      _ = M * (E t ω - E (τ ω) ω) := by dsimp [M]; ring
  linarith

/-- Specialization of `fiberHopfLax_dpp_le` to `quadraticLag`. -/
theorem fiberHopfLax_dpp_quadraticLag_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (x y : Y) :
    fiberHopfLax hsec hπ quadraticLag r₂ x ≤
      (intrinsicSectionBound π f / r₂) * ‖f x - f y‖ +
        fiberHopfLax hsec hπ quadraticLag r₁ y := by
  have hle := fiberHopfLax_dpp_le hsec hπ hf quadraticLag_nonneg quadraticLag_homog
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) hr₁ hr₁₂ x y
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [sqrt_quadraticLag] at hle
  refine hle.trans_eq ?_
  field_simp [hsq2, (lt_of_lt_of_le hr₁ hr₁₂).ne']

/-- Specialization of `fiberHopfLax_dpp` to `quadraticLag`. -/
theorem fiberHopfLax_dpp_quadraticLag {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (x y : Y) :
    fiberHopfLax hsec hπ quadraticLag r₂ x ≤
      (Real.sqrt 2 * intrinsicSectionBound π f / r₂) *
          ((r₂ - r₁) * Real.sqrt (quadraticLag ((r₂ - r₁)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ quadraticLag r₁ y :=
  fiberHopfLax_dpp hsec hπ hf quadraticLag_nonneg quadraticLag_homog
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) hr₁ hr₁₂ x y

/-- Specialization of `fiberHopfLax_dpp_of_one_le` to `quadraticLag`. -/
theorem fiberHopfLax_dpp_quadraticLag_of_one_le {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : 1 ≤ r₂) (x y : Y) :
    fiberHopfLax hsec hπ quadraticLag r₂ x ≤
      (Real.sqrt 2 * intrinsicSectionBound π f) *
          ((r₂ - r₁) * Real.sqrt (quadraticLag ((r₂ - r₁)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ quadraticLag r₁ y :=
  fiberHopfLax_dpp_of_one_le hsec hπ hf quadraticLag_nonneg quadraticLag_homog
    (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) hr₁ hr₁₂ hr₂ x y

/-- Specialization of `process_dpp_of_one_le` to `quadraticLag`. -/
theorem process_dpp_quadraticLag_of_one_le {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E_s E_t : Ω → ℝ}
    (x y : Y) (hEt_mono : ∀ᵐ ω ∂μ, 0 < E_s ω ∧ E_s ω < E_t ω ∧ 1 ≤ E_t ω)
    (hint_t : Integrable (fun ω ↦ fiberHopfLax hsec hπ quadraticLag (E_t ω) x) μ)
    (hint_rhs : Integrable (fun ω ↦
      (Real.sqrt 2 * intrinsicSectionBound π f) *
          ((E_t ω - E_s ω) * Real.sqrt (quadraticLag ((E_t ω - E_s ω)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ quadraticLag (E_s ω) y) μ) :
    (∫ ω, fiberHopfLax hsec hπ quadraticLag (E_t ω) x ∂μ) ≤
      ∫ ω, ((Real.sqrt 2 * intrinsicSectionBound π f) *
          ((E_t ω - E_s ω) * Real.sqrt (quadraticLag ((E_t ω - E_s ω)⁻¹ • (f x - f y)))) +
        fiberHopfLax hsec hπ quadraticLag (E_s ω) y) ∂μ :=
  process_dpp_of_one_le hsec hπ hf quadraticLag_nonneg quadraticLag_homog
    (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) x y hEt_mono hint_t hint_rhs

/-- Specialization of `setIntegral_fiberHopfLax_dpp_event` to `quadraticLag`. -/
theorem setIntegral_fiberHopfLax_dpp_event_quadraticLag {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) (hst : s < t)
    (x y : Y) :
    (∫ ω in {ω | 1 ≤ inverseStableSubordinator t ω},
        fiberHopfLax hsec hπ quadraticLag (inverseStableSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β))) ≤
      ∫ ω in {ω | 1 ≤ inverseStableSubordinator t ω},
        (intrinsicSectionBound π f * ‖f x - f y‖ +
          fiberHopfLax hsec hπ quadraticLag (inverseStableSubordinator s ω) y)
        ∂(stableSubPathLaw (2 * β)) := by
  have hle := setIntegral_fiberHopfLax_dpp_event hsec hπ hf continuous_quadraticLag
    quadraticLag_nonneg quadraticLag_homog
    (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) hβ0 hβ1 hs hst x y
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have heq : (Real.sqrt 2 * intrinsicSectionBound π f) *
      Real.sqrt (quadraticLag (f x - f y)) = intrinsicSectionBound π f * ‖f x - f y‖ := by
    rw [sqrt_quadraticLag]; field_simp [hsq2]
  simpa only [heq] using hle

/-- Specialization of `process_dpp_shiftedInverseSubordinator` to `quadraticLag`. -/
theorem process_dpp_shiftedInverseSubordinator_quadraticLag {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {β s t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hst : s ≤ t) (x y : Y)
    (hint_t : Integrable (fun ω ↦
      fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator t ω) x)
      (stableSubPathLaw (2 * β)))
    (hint_s : Integrable (fun ω ↦
      fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator s ω) y)
      (stableSubPathLaw (2 * β))) :
    (∫ ω, fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator t ω) x
        ∂(stableSubPathLaw (2 * β))) ≤
      intrinsicSectionBound π f * ‖f x - f y‖ +
        ∫ ω, fiberHopfLax hsec hπ quadraticLag (shiftedInverseSubordinator s ω) y
          ∂(stableSubPathLaw (2 * β)) := by
  have hle := process_dpp_shiftedInverseSubordinator hsec hπ hf quadraticLag_nonneg
    quadraticLag_homog (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr) hβ0 hβ1 hst x y hint_t hint_s
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have heq : (Real.sqrt 2 * intrinsicSectionBound π f) *
      Real.sqrt (quadraticLag (f x - f y)) = intrinsicSectionBound π f * ‖f x - f y‖ := by
    rw [sqrt_quadraticLag]; field_simp [hsq2]
  simpa only [heq] using hle

end DynamicProgramming

/-! ### Part 2: Fractional integration step (`main.tex` lines 503–506) -/

section FractionalIntegrationStep

private lemma riemannLiouvilleIntegrable_rpow_sub_one {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) : RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ τ ^ (β - 1)) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [riemannLiouvilleIntegrable_iff]
  have hval :
      (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) =
        Real.Gamma β := by
    have hrl :=
      riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1) ht
    rw [riemannLiouvilleIntegral_def] at hrl
    simpa [show 1 - β + (β - 1) + 1 = 1 by ring, show 1 - β + (β - 1) = 0 by ring] using hrl
  have hne : (∫ τ in Ioo (0 : ℝ) t,
      ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • τ ^ (β - 1)) ≠ 0 := by
    rw [hval]
    exact (Real.Gamma_pos_of_pos hβ0).ne'
  by_contra hnot
  exact hne (integral_undef hnot)

private lemma riemannLiouvilleIntegrable_caputoDeriv_of_contDiffOn {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 t)) :
    RiemannLiouvilleIntegrable (1 - β) 0 (caputoDeriv (1 - β) 0 g) t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hg_cont : ContinuousOn (derivWithin g (Icc 0 t)) (Icc 0 t) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
  have hcap_cont : ContinuousOn (caputoDeriv (1 - β) 0 g) (Icc 0 t) := by
    have heq_Icc : EqOn (caputoDeriv (1 - β) 0 g)
        (riemannLiouvilleIntegral β 0 (derivWithin g (Icc 0 t))) (Icc 0 t) := by
      intro τ hτ
      rw [caputoDeriv_def, show (1 : ℝ) - (1 - β) = β by ring]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hτ.2))).symm
    exact (continuousOn_riemannLiouvilleIntegral hβ0 ht.le hg_cont).congr heq_Icc
  exact ContinuousOn.riemannLiouvilleIntegrable h1β hcap_cont

private lemma riemannLiouvilleIntegrable_bdry_term {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (c : ℝ) :
    RiemannLiouvilleIntegrable (1 - β) 0 (fun τ : ℝ ↦ (τ ^ (β - 1) / Real.Gamma β) * c) t := by
  have heq : (fun τ : ℝ ↦ (τ ^ (β - 1) / Real.Gamma β) * c) =
      (c / Real.Gamma β) • fun τ : ℝ ↦ τ ^ (β - 1) := by
    ext τ; simp [smul_eq_mul]; ring
  rw [heq]
  exact (riemannLiouvilleIntegrable_rpow_sub_one hβ0 hβ1 ht).smul (c / Real.Gamma β)

/-- Left Riemann–Liouville fractional integral cancels the left Riemann–Liouville fractional
derivative of order `1 - β` (`0 < β < 1`) on `C^1([0, t])` functions:
`I_{(0, t]}^{1 - β} (D_{(0, ·]}^{1 - β} g)(t) = g t`, because the boundary term
`(τ^{β-1}/Γ β) g 0` integrates under `I^{1-β}` to `g 0` and cancels `-g 0` from
`riemannLiouvilleIntegral_caputoDeriv`. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_contDiffOn {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 t)) :
    riemannLiouvilleIntegral (1 - β) 0 (riemannLiouvilleDeriv (1 - β) 0 g) t = g t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β_lt : 1 - β < 1 := by linarith
  have hcongr :
      riemannLiouvilleIntegral (1 - β) 0 (riemannLiouvilleDeriv (1 - β) 0 g) t =
        riemannLiouvilleIntegral (1 - β) 0
          (caputoDeriv (1 - β) 0 g + fun τ : ℝ ↦ (τ ^ (β - 1) / Real.Gamma β) * g 0) t := by
    refine riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    dsimp only [Pi.add_apply]
    have heq := riemannLiouvilleDeriv_eq_caputoDeriv_add h1β_lt hg hτ
    simpa only [sub_zero, neg_sub, sub_sub_cancel, smul_eq_mul] using heq
  have hint_cap := riemannLiouvilleIntegrable_caputoDeriv_of_contDiffOn hβ0 hβ1 ht hg
  have hint_bdry := riemannLiouvilleIntegrable_bdry_term hβ0 hβ1 ht (g 0)
  have hrl_bdry :
      riemannLiouvilleIntegral (1 - β) 0
          (fun τ : ℝ ↦ (τ ^ (β - 1) / Real.Gamma β) * g 0) t = g 0 := by
    have heq : (fun τ : ℝ ↦ (τ ^ (β - 1) / Real.Gamma β) * g 0) =
        (g 0 / Real.Gamma β) • fun τ : ℝ ↦ τ ^ (β - 1) := by
      ext τ; simp [smul_eq_mul]; ring
    rw [heq, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) h1β (by linarith : -1 < β - 1) ht
    simp only [sub_zero, show 1 - β + (β - 1) = 0 by ring, Real.rpow_zero, mul_one] at hrl
    rw [show β - 1 + 1 = β by ring, zero_add, Real.Gamma_one, div_one] at hrl
    rw [hrl]
    field_simp [(Real.Gamma_pos_of_pos hβ0).ne']
  rw [hcongr, riemannLiouvilleIntegral_add hint_cap hint_bdry,
    riemannLiouvilleIntegral_caputoDeriv h1β h1β_lt hg ⟨ht.le, le_rfl⟩, hrl_bdry]
  ring

/-- Fractional integration step (`main.tex` lines 503–506): if
`deriv u τ + riemannLiouvilleDeriv (1 - β) 0 g τ ≤ 0` for all `τ ∈ Ioo 0 t` with
`u, g ∈ C^1([0, t])`, applying `I_{(0, t]}^{1 - β}` gives the Caputo fractional differential
inequality `caputoDeriv β 0 u t + g t ≤ 0`. -/
theorem caputoDeriv_add_le_zero_of_deriv_add_riemannLiouvilleDeriv_le {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) {u g : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 t))
    (hg : ContDiffOn ℝ 1 g (Icc 0 t))
    (hineq : ∀ τ ∈ Ioo (0 : ℝ) t, deriv u τ + riemannLiouvilleDeriv (1 - β) 0 g τ ≤ 0) :
    caputoDeriv β 0 u t + g t ≤ 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hle_zero :
      riemannLiouvilleIntegral (1 - β) 0
          (-(fun τ : ℝ ↦ deriv u τ + riemannLiouvilleDeriv (1 - β) 0 g τ)) t ≥ 0 :=
    riemannLiouvilleIntegral_nonneg h1β fun τ hτ ↦ neg_nonneg.mpr (hineq τ hτ)
  rw [riemannLiouvilleIntegral_neg] at hle_zero
  have hu_cont : ContinuousOn (derivWithin u (Icc 0 t)) (Icc 0 t) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
  have hint_du : RiemannLiouvilleIntegrable (1 - β) 0 (deriv u) t := by
    have hint_dw := ContinuousOn.riemannLiouvilleIntegrable h1β hu_cont
    rw [riemannLiouvilleIntegrable_iff] at hint_dw ⊢
    refine hint_dw.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
  have hint_Dg : RiemannLiouvilleIntegrable (1 - β) 0 (riemannLiouvilleDeriv (1 - β) 0 g) t := by
    have heq_on : EqOn (riemannLiouvilleDeriv (1 - β) 0 g)
        (caputoDeriv (1 - β) 0 g + fun τ : ℝ ↦ (τ ^ (β - 1) / Real.Gamma β) * g 0)
        (Ioo 0 t) := by
      intro τ hτ
      dsimp only [Pi.add_apply]
      simpa only [sub_zero, neg_sub, sub_sub_cancel, smul_eq_mul] using
        riemannLiouvilleDeriv_eq_caputoDeriv_add (show 1 - β < 1 by linarith) hg hτ
    have hint_cap := riemannLiouvilleIntegrable_caputoDeriv_of_contDiffOn hβ0 hβ1 ht hg
    have hint_bdry := riemannLiouvilleIntegrable_bdry_term hβ0 hβ1 ht (g 0)
    rw [riemannLiouvilleIntegrable_iff]
    exact ((hint_cap.add hint_bdry).congr_fun
      (fun τ hτ ↦ by simp [heq_on hτ]) measurableSet_Ioo)
  have hadd := riemannLiouvilleIntegral_add hint_du hint_Dg
  change riemannLiouvilleIntegral (1 - β) 0
      (fun τ : ℝ ↦ deriv u τ + riemannLiouvilleDeriv (1 - β) 0 g τ) t =
      riemannLiouvilleIntegral (1 - β) 0 (deriv u) t +
        riemannLiouvilleIntegral (1 - β) 0 (riemannLiouvilleDeriv (1 - β) 0 g) t at hadd
  rw [← caputoDeriv_def,
    riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_contDiffOn hβ0 hβ1 ht hg] at hadd
  have hneg : riemannLiouvilleIntegral (1 - β) 0
      (fun τ : ℝ ↦ deriv u τ + riemannLiouvilleDeriv (1 - β) 0 g τ) t ≤ 0 := by
    linarith
  linarith

/-- Non-vacuity witness for `caputoDeriv_add_le_zero_of_deriv_add_riemannLiouvilleDeriv_le` on
`u(τ) = -2 * τ` and `g(τ) = 0` at `β = 1 / 2`, `t = 1`. -/
theorem caputoDeriv_add_le_zero_witness :
    caputoDeriv (1 / 2 : ℝ) 0 (fun τ : ℝ ↦ -2 * τ) 1 + (0 : ℝ) ≤ 0 := by
  refine caputoDeriv_add_le_zero_of_deriv_add_riemannLiouvilleDeriv_le (by norm_num) (by norm_num)
    one_pos (contDiffOn_const.mul contDiffOn_id) contDiffOn_const fun τ _ ↦ ?_
  have hd_u : deriv (fun s : ℝ ↦ -2 * id s) τ = -2 := by
    have heq : (fun s : ℝ ↦ -2 * id s) = fun s : ℝ ↦ -2 * s := rfl
    rw [heq]
    simp
  have hd_g : riemannLiouvilleDeriv (1 - (1 / 2 : ℝ)) 0 (fun _ : ℝ ↦ (0 : ℝ)) τ = 0 := by
    rw [riemannLiouvilleDeriv_def]
    have heq : riemannLiouvilleIntegral (1 - (1 - (1 / 2 : ℝ))) 0 (fun _ : ℝ ↦ (0 : ℝ)) =
        fun _ : ℝ ↦ (0 : ℝ) := by
      ext s
      change riemannLiouvilleIntegral _ 0 (0 : ℝ → ℝ) s = 0
      exact riemannLiouvilleIntegral_zero (1 - (1 - (1 / 2 : ℝ))) 0 s
    rw [heq]
    simp
  linarith

end FractionalIntegrationStep

/-! ### Part 3: General Caputo subsolution theorem (`Theorem 3.2`, `\label{Teorema3.2}`) -/

section CaputoSubsolutionTheorem

/-- Guarded Caputo monotonicity lemma: every function `F : ℝ → ℝ` that is antitone on `(0, ∞)`
with `RiemannLiouvilleIntegrable (1 - β) 0 (deriv F) t` satisfies `caputoDeriv β 0 F t ≤ 0` for
`β < 1` and `0 < t`. -/
theorem caputoDeriv_nonpos_of_antitoneOn {β t : ℝ} (hβ1 : β < 1) (ht : 0 < t) {F : ℝ → ℝ}
    (hanti : AntitoneOn F (Ioi 0)) (hint : RiemannLiouvilleIntegrable (1 - β) 0 (deriv F) t) :
    caputoDeriv β 0 F t ≤ 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  calc
    caputoDeriv β 0 F t = riemannLiouvilleIntegral (1 - β) 0 (deriv F) t :=
      caputoDeriv_def _ _ _ _
    _ ≤ riemannLiouvilleIntegral (1 - β) 0 (fun _ : ℝ ↦ (0 : ℝ)) t := by
      refine riemannLiouvilleIntegral_mono_on h1β hint
        (ContinuousOn.riemannLiouvilleIntegrable h1β continuousOn_const) fun τ hτ ↦ ?_
      rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hτ.1)]
      exact hanti.derivWithin_nonpos
    _ = 0 := by
      rw [riemannLiouvilleIntegral_const h1β ht.le (0 : ℝ), smul_zero]

/-- Integrability of `ω ↦ fiberHopfLax hsec hπ L (E ω) y` under any finite measure `μ` when
`E : Ω → ℝ` is integrable and `1 ≤ E ω` almost everywhere, for compact `Y`, continuous `f`, and
continuous bounded-below `L`. -/
theorem integrable_fiberHopfLax_comp_of_integrable {κ : ℕ} [NeZero κ] {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] [CompactSpace Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π f) (hπ : Continuous π)
    (hf : Continuous f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_bdd : BddBelow (range L)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Ω → ℝ} (hE_int : Integrable E μ)
    (hE_one : ∀ᵐ ω ∂μ, 1 ≤ E ω) (y : Y) :
    Integrable (fun ω ↦ fiberHopfLax hsec hπ L (E ω) y) μ := by
  have : Nonempty Y := ⟨y⟩
  have ⟨mL, hmL⟩ := hL_bdd
  have ⟨mg, hmg⟩ := (isCompact_range (Continuous.sectionMaxCoord hf)).bddBelow
  have hmL' : ∀ v, mL ≤ L v := fun v ↦ hmL (mem_range_self v)
  have hmg' : ∀ z, mg ≤ sectionMaxCoord f z := fun z ↦ hmg (mem_range_self z)
  have hmeas_ind : Measurable
      ((Ioi (0 : ℝ)).indicator fun r : ℝ ↦ fiberHopfLax hsec hπ L r y) :=
    measurable_indicator_Ioi_fiberHopfLax hsec hπ hf hL_cont hL_bdd y
  have hae_meas : AEStronglyMeasurable (fun ω ↦ fiberHopfLax hsec hπ L (E ω) y) μ := by
    have hcomp : AEStronglyMeasurable (fun ω ↦
        (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ fiberHopfLax hsec hπ L r y) (E ω)) μ :=
      (hmeas_ind.comp_aemeasurable hE_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine hcomp.congr ?_
    filter_upwards [hE_one] with ω hω1
    exact Set.indicator_of_mem (lt_of_lt_of_le zero_lt_one hω1) _
  let C0 : ℝ := max |L 0| |mL| + |sectionMaxCoord f y| + |mg|
  have hdom : Integrable (fun ω ↦ C0 * (E ω + 1)) μ :=
    (hE_int.add (integrable_const (1 : ℝ))).const_mul C0
  refine hdom.mono' hae_meas ?_
  filter_upwards [hE_one] with ω hω1
  have hr : 0 ≤ E ω := zero_le_one.trans hω1
  have hup := fiberHopfLax_le_self hsec hπ hf hL_bdd hr y
  have hlo := le_fiberHopfLax_of_lowerBound hsec hπ hmL' hmg' hr y
  rw [Real.norm_eq_abs, abs_le]
  have hmax_nn : 0 ≤ max |L 0| |mL| := le_max_of_le_left (abs_nonneg _)
  have hmL_C0 : |mL| ≤ C0 := (le_max_right |L 0| |mL|).trans
    (by linarith [abs_nonneg (sectionMaxCoord f y), abs_nonneg mg])
  have hL0_C0 : |L 0| ≤ C0 := (le_max_left |L 0| |mL|).trans
    (by linarith [abs_nonneg (sectionMaxCoord f y), abs_nonneg mg])
  have hgx_C0 : |sectionMaxCoord f y| ≤ C0 := by linarith [abs_nonneg mg, hmax_nn]
  have hmg_C0 : |mg| ≤ C0 := by linarith [abs_nonneg (sectionMaxCoord f y), hmax_nn]
  refine ⟨?_, ?_⟩
  · calc
      -(C0 * (E ω + 1)) = (-C0) * E ω + (-C0) := by ring
      _ ≤ E ω * mL + mg := by
          refine add_le_add ?_ (by linarith [neg_abs_le mg, hmg_C0])
          rw [mul_comm (E ω) mL]
          exact mul_le_mul_of_nonneg_right (by linarith [neg_abs_le mL, hmL_C0]) hr
      _ ≤ fiberHopfLax hsec hπ L (E ω) y := hlo
  · calc
      fiberHopfLax hsec hπ L (E ω) y ≤ E ω * L 0 + sectionMaxCoord f y := hup
      _ ≤ C0 * E ω + C0 := by
          refine add_le_add ?_ (by linarith [le_abs_self (sectionMaxCoord f y), hgx_C0])
          rw [mul_comm (E ω) (L 0)]
          exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (L 0), hL0_C0]) hr
      _ = C0 * (E ω + 1) := by ring

/-- **Theorem 3.2** (`\label{Teorema3.2}`, general `E_t ≥ 1` process form) for any nonnegative
`2`-homogeneous radially monotone continuous Lagrangian `L` satisfying `(9)`: for any compact
subset `Y ⊆ EuclideanSpace ℝ (Fin κ)`, continuous quotient `π`, continuous sublinear section `f`,
monotone integrable `≥ 1` time-change process `E` satisfying the `β`-moment increment bound
`E[E_τ - E_s] ≤ C_E * (τ ^ β - s ^ β)`, and interior spatial differentiability of
`x ↦ E[Φ(E_t, x)]` at `x ∈ interior Y` with gradient `D`, the value function
`u(τ) = E[Φ(E_τ, x)]` is antitone on `(0, ∞)`, differentiable a.e. on every compact
`[a, b] ⊂ (0, ∞)`, has `RiemannLiouvilleIntegrable (1 - β) 0 (deriv u) t`, and satisfies the Caputo
Hamilton–Jacobi subsolution inequality `∂^β_{(0,t]} u(t) + (⟪D, q⟫ - C * √(L (f q))) ≤ 0` for
every `q : Y`. -/
theorem process_caputo_subsolution_of_one_le {κ : ℕ} [NeZero κ]
    {Y : Set (EuclideanSpace ℝ (Fin κ))} [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    (hf_sub : IsSublinearSection f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    (hL_rad : ∀ {u v : EuclideanSpace ℝ (Fin κ)}, ‖u‖ ≤ ‖v‖ → L u ≤ L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℝ → Ω → ℝ} {C_E : ℝ} {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (hE_ge_one : ∀ τ > 0, ∀ᵐ ω ∂μ, 1 ≤ E τ ω)
    (hE_mono : ∀ {s τ : ℝ}, 0 < s → s ≤ τ → ∀ᵐ ω ∂μ, E s ω ≤ E τ ω)
    (hE_int : ∀ τ > 0, Integrable (E τ) μ)
    (hE_moment : ∀ {s τ : ℝ}, 0 < s → s ≤ τ →
      ∫ ω, (E τ ω - E s ω) ∂μ ≤ C_E * (τ ^ β - s ^ β))
    (x : Y) (hx_int : (x : EuclideanSpace ℝ (Fin κ)) ∈ interior Y)
    {U : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hU_eq : ∀ (v : EuclideanSpace ℝ (Fin κ)) (hv : v ∈ Y),
      U v = ∫ ω, fiberHopfLax hsec hπ L (E t ω) ⟨v, hv⟩ ∂μ)
    {D : EuclideanSpace ℝ (Fin κ)}
    (hdiff : HasFDerivWithinAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ) Y
      (x : EuclideanSpace ℝ (Fin κ))) :
    AntitoneOn (fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ L (E τ ω) x ∂μ) (Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b →
        DifferentiableAt ℝ (fun s : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ L (E s ω) x ∂μ) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0
        (deriv fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ L (E τ ω) x ∂μ) t ∧
      ∀ q : Y,
        caputoDeriv β 0 (fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ L (E τ ω) x ∂μ) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ - C * Real.sqrt (L (f q))) ≤ 0 := by
  let u : ℝ → ℝ := fun τ ↦ ∫ ω, fiberHopfLax hsec hπ L (E τ ω) x ∂μ
  have hL_bdd : BddBelow (range L) := ⟨0, forall_mem_range.2 hL_nn⟩
  have hint_u : ∀ τ > 0, ∀ z : Y, Integrable (fun ω ↦ fiberHopfLax hsec hπ L (E τ ω) z) μ :=
    fun τ hτ z ↦ integrable_fiberHopfLax_comp_of_integrable hsec hπ hf hL_cont
      hL_bdd (hE_int τ hτ) (hE_ge_one τ hτ) z
  have hCE_nn : 0 ≤ C_E := by
    have hmono12 := hE_mono zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
    have hmom12 := hE_moment zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
    have hnn : 0 ≤ ∫ ω, (E 2 ω - E 1 ω) ∂μ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hmono12] with ω hω
      exact sub_nonneg.mpr hω
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ β - (1 : ℝ) ^ β := by
      rw [Real.one_rpow, sub_pos]
      exact Real.one_lt_rpow one_lt_two hβ0
    exact nonneg_of_mul_nonneg_left (hnn.trans hmom12) hpow_pos
  have htime_sub : ∀ {s τ : ℝ}, 0 < s → s ≤ τ →
      0 ≤ u s - u τ ∧ u s - u τ ≤ sectionOsc f * C_E * (τ ^ β - s ^ β) := by
    intro s τ hs hst
    have hτ : 0 < τ := lt_of_lt_of_le hs hst
    have hint_s := hint_u s hs x
    have hint_τ := hint_u τ hτ x
    have hE_s := hE_int s hs
    have hE_τ := hE_int τ hτ
    have hanti_st : u τ ≤ u s := by
      refine integral_mono_ae hint_τ hint_s ?_
      filter_upwards [hE_ge_one s hs, hE_mono hs hst] with ω hs1 hle
      have hs_pos : 0 < E s ω := lt_of_lt_of_le zero_lt_one hs1
      exact sub_nonneg.mp (fiberHopfLax_time_sub_le hsec hπ hf hL_nn hL_homog hs_pos hle x).1
    refine ⟨sub_nonneg.mpr hanti_st, ?_⟩
    rw [show u s - u τ = ∫ ω, (fiberHopfLax hsec hπ L (E s ω) x -
        fiberHopfLax hsec hπ L (E τ ω) x) ∂μ from (integral_sub hint_s hint_τ).symm]
    calc
      ∫ ω, (fiberHopfLax hsec hπ L (E s ω) x -
            fiberHopfLax hsec hπ L (E τ ω) x) ∂μ ≤
          ∫ ω, sectionOsc f * (E τ ω - E s ω) ∂μ := by
        refine integral_mono_ae (hint_s.sub hint_τ) ((hE_τ.sub hE_s).const_mul (sectionOsc f)) ?_
        filter_upwards [hE_ge_one s hs, hE_mono hs hst] with ω hs1 hle
        have hs_pos : 0 < E s ω := lt_of_lt_of_le zero_lt_one hs1
        have hfib := (fiberHopfLax_time_sub_le hsec hπ hf hL_nn hL_homog hs_pos hle x).2
        have hdiv : (E τ ω - E s ω) / E s ω ≤ E τ ω - E s ω :=
          div_le_self (sub_nonneg.mpr hle) hs1
        exact hfib.trans (mul_le_mul_of_nonneg_left hdiv (sectionOsc_nonneg hf))
      _ = sectionOsc f * ∫ ω, (E τ ω - E s ω) ∂μ := integral_const_mul _ _
      _ ≤ sectionOsc f * (C_E * (τ ^ β - s ^ β)) :=
        mul_le_mul_of_nonneg_left (hE_moment hs hst) (sectionOsc_nonneg hf)
      _ = sectionOsc f * C_E * (τ ^ β - s ^ β) := by ring
  have hanti : AntitoneOn u (Ioi 0) := by
    intro s hs τ _ hst
    exact sub_nonneg.mp (htime_sub hs hst).1
  have hC_nn : 0 ≤ sectionOsc f * C_E := mul_nonneg (sectionOsc_nonneg hf) hCE_nn
  have hlips_Ici : ∀ {a : ℝ}, 0 < a →
      LipschitzOnWith (Real.toNNReal (sectionOsc f * C_E * β * a ^ (β - 1))) u (Ici a) := by
    intro a ha
    have hK : 0 ≤ sectionOsc f * C_E * β * a ^ (β - 1) :=
      mul_nonneg (mul_nonneg hC_nn hβ0.le) (Real.rpow_nonneg ha.le _)
    refine LipschitzOnWith.of_dist_le_mul fun s hs τ hτ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
    have hord : ∀ {p q : ℝ}, p ∈ Ici a → q ∈ Ici a → p ≤ q →
        |u q - u p| ≤ (sectionOsc f * C_E * β * a ^ (β - 1)) * (q - p) := by
      intro p q hp _ hpq
      have hp_pos : 0 < p := lt_of_lt_of_le ha hp
      obtain ⟨hnn, hle⟩ := htime_sub hp_pos hpq
      rw [abs_sub_comm, abs_of_nonneg hnn]
      have hmvt := rpow_sub_rpow_le_mul_sub hβ0 hβ1.le hp_pos hpq
      have hpow_le : p ^ (β - 1) ≤ a ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hp (sub_nonpos.mpr hβ1.le)
      calc
        u p - u q ≤ sectionOsc f * C_E * (q ^ β - p ^ β) := hle
        _ ≤ sectionOsc f * C_E * (β * p ^ (β - 1) * (q - p)) :=
          mul_le_mul_of_nonneg_left hmvt hC_nn
        _ ≤ sectionOsc f * C_E * (β * a ^ (β - 1) * (q - p)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_nn
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hβ0.le)
            (sub_nonneg.mpr hpq)
        _ = (sectionOsc f * C_E * β * a ^ (β - 1)) * (q - p) := by ring
    rcases le_total s τ with hst | hts
    · have h := hord hs hτ hst
      rwa [abs_sub_comm (u s) (u τ), abs_sub_comm s τ, abs_of_nonneg (sub_nonneg.mpr hst)]
    · have h := hord hτ hs hts
      rwa [abs_of_nonneg (sub_nonneg.mpr hts)]
  have hae_diff : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b → DifferentiableAt ℝ u τ := by
    intro a b ha hab
    have hsub : uIcc a b ⊆ Ici a := by rw [uIcc_of_le hab]; exact Icc_subset_Ici_self
    have hac : AbsolutelyContinuousOnInterval u a b :=
      ((hlips_Ici ha).mono hsub).absolutelyContinuousOnInterval
    simpa [uIcc_of_le hab] using hac.ae_differentiableAt
  have hderiv_le : ∀ {τ : ℝ}, 0 < τ → |deriv u τ| ≤ (sectionOsc f * C_E * β) * τ ^ (β - 1) := by
    intro τ hτ
    have hrhs_nn : 0 ≤ (sectionOsc f * C_E * β) * τ ^ (β - 1) :=
      mul_nonneg (mul_nonneg hC_nn hβ0.le) (Real.rpow_nonneg hτ.le _)
    by_cases hd : DifferentiableAt ℝ u τ
    · have htend_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (u (τ + h) - u τ)) (𝓝[>] (0 : ℝ))
          (𝓝 (deriv u τ)) := by
        simpa [smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
      have hnonpos : ∀ h ∈ Ioi (0 : ℝ), h⁻¹ * (u (τ + h) - u τ) ≤ 0 := by
        intro h hh
        have hh_pos : 0 < h := mem_Ioi.mp hh
        have hnn := (htime_sub hτ (by linarith : τ ≤ τ + h)).1
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh_pos.le) (by linarith)
      have hderiv_nonpos : deriv u τ ≤ 0 :=
        le_of_tendsto htend_slope (eventually_nhdsWithin_of_forall hnonpos)
      have hlo_slope : ∀ h ∈ Ioi (0 : ℝ),
          -((sectionOsc f * C_E * β) * τ ^ (β - 1)) ≤ h⁻¹ * (u (τ + h) - u τ) := by
        intro h hh
        have hh_pos : 0 < h := mem_Ioi.mp hh
        have hstep := (htime_sub hτ (by linarith : τ ≤ τ + h)).2
        have hmvt := rpow_sub_rpow_le_mul_sub hβ0 hβ1.le hτ (by linarith : τ ≤ τ + h)
        have hsub : (τ + h) ^ β - τ ^ β ≤ β * τ ^ (β - 1) * h := by
          simpa [add_sub_cancel_left] using hmvt
        have hdiff_u : u τ - u (τ + h) ≤ ((sectionOsc f * C_E * β) * τ ^ (β - 1)) * h := by
          calc
            u τ - u (τ + h) ≤ sectionOsc f * C_E * ((τ + h) ^ β - τ ^ β) := hstep
            _ ≤ sectionOsc f * C_E * (β * τ ^ (β - 1) * h) :=
              mul_le_mul_of_nonneg_left hsub hC_nn
            _ = ((sectionOsc f * C_E * β) * τ ^ (β - 1)) * h := by ring
        have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hdiff_u) (inv_nonneg.mpr hh_pos.le)
        rw [← div_eq_inv_mul, neg_div, mul_div_cancel_right₀ _ hh_pos.ne'] at hmul
        linarith
      have hderiv_lo : -((sectionOsc f * C_E * β) * τ ^ (β - 1)) ≤ deriv u τ :=
        ge_of_tendsto htend_slope (eventually_nhdsWithin_of_forall hlo_slope)
      exact abs_le.mpr ⟨hderiv_lo, hderiv_nonpos.trans hrhs_nn⟩
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
      exact hrhs_nn
  have hrl : RiemannLiouvilleIntegrable (1 - β) 0 (deriv u) t := by
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have hG1β : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β
    have hm_deriv : AEStronglyMeasurable
        (fun τ : ℝ ↦ ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) • deriv u τ)
        (volume.restrict (Ioo 0 t)) := by
      have hm1 : Measurable (fun τ : ℝ ↦ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) :=
        ((measurable_const.sub measurable_id).pow_const _).div_const _
      exact (hm1.mul (measurable_deriv u)).aestronglyMeasurable
    have hint_rpow := riemannLiouvilleIntegrable_rpow_sub_one hβ0 hβ1 ht
    have hint_dom := hint_rpow.smul (sectionOsc f * C_E * β)
    rw [riemannLiouvilleIntegrable_iff] at hint_dom ⊢
    refine hint_dom.mono' hm_deriv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hle := hderiv_le hτ.1
    have hker_nn : 0 ≤ (t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hG1β.le
    rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
    calc
      ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) * |deriv u τ| ≤
          ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
            ((sectionOsc f * C_E * β) * τ ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left hle hker_nn
      _ = ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) *
            ((sectionOsc f * C_E * β) • τ ^ (β - 1)) := by
        rw [smul_eq_mul]
  have hcap : caputoDeriv β 0 u t ≤ 0 := caputoDeriv_nonpos_of_antitoneOn hβ1 ht hanti hrl
  have hU_at : HasFDerivAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin κ)) :=
    hdiff.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx_int)
  refine ⟨hanti, hae_diff, hrl, fun q ↦ ?_⟩
  have hspatial : ⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ ≤ C * Real.sqrt (L (f q)) := by
    have hU_line : HasDerivAt
        (fun h : ℝ ↦ U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ))))
        (-⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫) 0 := by
      have harg : HasDerivAt
          (fun h : ℝ ↦ (x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)))
          (-(q : EuclideanSpace ℝ (Fin κ))) 0 := by
        simpa using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (q : EuclideanSpace ℝ (Fin κ))).const_sub
            (x : EuclideanSpace ℝ (Fin κ))
      have hU0 : HasFDerivAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ)
          ((x : EuclideanSpace ℝ (Fin κ)) - (0 : ℝ) • (q : EuclideanSpace ℝ (Fin κ))) := by
        simpa using hU_at
      refine (hU0.comp_hasDerivAt (0 : ℝ) harg).congr_deriv ?_
      rw [innerSL_apply_apply, inner_neg_right]
    have hU_neg : HasDerivAt
        (fun h : ℝ ↦ U (x : EuclideanSpace ℝ (Fin κ)) -
          U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ))))
        ⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ 0 := by
      simpa using (hU_line.const_sub (U (x : EuclideanSpace ℝ (Fin κ)))).congr_deriv (neg_neg _)
    have htend_slope : Tendsto
        (fun h : ℝ ↦ h⁻¹ * (U (x : EuclideanSpace ℝ (Fin κ)) -
          U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)))))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫) := by
      simpa [smul_eq_mul] using hU_neg.tendsto_slope_zero_right
    have hev_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)) ∈ Y ∧ 0 < h := by
      have hcont : ContinuousAt
          (fun h : ℝ ↦ (x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ))) 0 :=
        continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
      have htend0 : Tendsto
          (fun h : ℝ ↦ (x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (x : EuclideanSpace ℝ (Fin κ))) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      exact (htend0.eventually (mem_interior_iff_mem_nhds.mp hx_int)).and self_mem_nhdsWithin
    have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        h⁻¹ * (U (x : EuclideanSpace ℝ (Fin κ)) -
          U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)))) ≤
          C * Real.sqrt (L (f q)) := by
      filter_upwards [hev_mem] with h ⟨hy_mem, hh_pos⟩
      let yh : Y := ⟨(x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)), hy_mem⟩
      have hUx : U (x : EuclideanSpace ℝ (Fin κ)) =
          ∫ ω, fiberHopfLax hsec hπ L (E t ω) x ∂μ :=
        hU_eq (x : EuclideanSpace ℝ (Fin κ)) x.2
      have hUy : U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ))) =
          ∫ ω, fiberHopfLax hsec hπ L (E t ω) yh ∂μ :=
        hU_eq ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ))) hy_mem
      have hint_x := hint_u t ht x
      have hint_y := hint_u t ht yh
      have hctrl : (x : EuclideanSpace ℝ (Fin κ)) - (yh : EuclideanSpace ℝ (Fin κ)) =
          h • (q : EuclideanSpace ℝ (Fin κ)) := by
        simp [yh]
      have hsublin : ‖f x - f yh‖ ≤ ‖h • f q‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
        exact hf_sub.norm_sub_le hh_pos.le hctrl
      have hL_le : Real.sqrt (L (f x - f yh)) ≤ h * Real.sqrt (L (f q)) := by
        calc
          Real.sqrt (L (f x - f yh)) ≤ Real.sqrt (L (h • f q)) := Real.sqrt_le_sqrt (hL_rad hsublin)
          _ = h * Real.sqrt (L (f q)) := sqrt_smul_of_homog hL_homog hh_pos.le (f q)
      have hdiff_le : U (x : EuclideanSpace ℝ (Fin κ)) -
          U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ))) ≤
          (C * Real.sqrt (L (f q))) * h := by
        rw [hUx, hUy, ← integral_sub hint_x hint_y]
        calc
          ∫ ω, (fiberHopfLax hsec hπ L (E t ω) x -
                fiberHopfLax hsec hπ L (E t ω) yh) ∂μ ≤
              ∫ _, (C * Real.sqrt (L (f q))) * h ∂μ := by
            refine integral_mono_ae (hint_x.sub hint_y) (integrable_const _) ?_
            filter_upwards [hE_ge_one t ht] with ω hω1
            have hω_pos : 0 < E t ω := lt_of_lt_of_le zero_lt_one hω1
            have hstep :=
              fiberHopfLax_dpp_le hsec hπ hf hL_nn hL_homog hL_diff hω_pos le_rfl x yh
            have hdiv : C / E t ω ≤ C := div_le_self hC hω1
            have hmul := mul_le_mul hdiv hL_le (Real.sqrt_nonneg _) hC
            linarith
          _ = (C * Real.sqrt (L (f q))) * h := by simp [integral_const]
      calc
        h⁻¹ * (U (x : EuclideanSpace ℝ (Fin κ)) -
            U ((x : EuclideanSpace ℝ (Fin κ)) - h • (q : EuclideanSpace ℝ (Fin κ)))) ≤
            h⁻¹ * ((C * Real.sqrt (L (f q))) * h) :=
          mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hh_pos.le)
        _ = C * Real.sqrt (L (f q)) := by field_simp [hh_pos.ne']
    exact le_of_tendsto htend_slope hbound
  linarith

/-- **Theorem 3.2** (`\label{Teorema3.2}`, shifted inverse stable subordinator instantiation) for
any nonnegative `2`-homogeneous radially monotone continuous Lagrangian `L` satisfying `(9)`: for
any compact subset `Y ⊆ EuclideanSpace ℝ (Fin κ)`, continuous quotient `π`, continuous sublinear
section `f`, `0 < β < 1`, `t > 0`, and interior point `x ∈ interior Y` where an extension
`U : EuclideanSpace ℝ (Fin κ) → ℝ` agreeing with `shiftedIntrinsicHopfLax hsec hπ L β t` on `Y`
has Fréchet gradient `D` within `Y` at `x`, `τ ↦ shiftedIntrinsicHopfLax hsec hπ L β τ x` is
antitone on `(0, ∞)`, differentiable a.e. on every `[a, b] ⊂ (0, ∞)`, has
`RiemannLiouvilleIntegrable (1 - β) 0 (deriv ...) t`, and satisfies
`∂^β_{(0,t]} u_β^shift(x, t) + (⟪D, q⟫ - C * √(L (f q))) ≤ 0` for every `q : Y`. -/
theorem shiftedInverseSubordinator_caputo_subsolution {κ : ℕ} [NeZero κ]
    {Y : Set (EuclideanSpace ℝ (Fin κ))} [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    (hf_sub : IsSublinearSection f) {L : EuclideanSpace ℝ (Fin κ) → ℝ} (hL_cont : Continuous L)
    (hL_nn : ∀ v, 0 ≤ L v)
    (hL_homog : ∀ {a : ℝ} (v : EuclideanSpace ℝ (Fin κ)), 0 ≤ a → L (a • v) = a ^ 2 * L v)
    (hL_rad : ∀ {u v : EuclideanSpace ℝ (Fin κ)}, ‖u‖ ≤ ‖v‖ → L u ≤ L v)
    {C : ℝ} (hC : 0 ≤ C)
    (hL_diff : ∀ {r : ℝ}, 0 < r → ∀ x y z : Y,
      r * L (r⁻¹ • (f x - closestFiberPoint hsec hπ (f x) z)) -
          r * L (r⁻¹ • (f y - closestFiberPoint hsec hπ (f y) z)) ≤
        C * Real.sqrt (L (r⁻¹ • (f x - f y))))
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (x : Y) (hx_int : (x : EuclideanSpace ℝ (Fin κ)) ∈ interior Y)
    {U : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hU_eq : ∀ (v : EuclideanSpace ℝ (Fin κ)) (hv : v ∈ Y),
      U v = shiftedIntrinsicHopfLax hsec hπ L β t ⟨v, hv⟩)
    {D : EuclideanSpace ℝ (Fin κ)}
    (hdiff : HasFDerivWithinAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ) Y
      (x : EuclideanSpace ℝ (Fin κ))) :
    AntitoneOn (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β τ x) (Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b →
        DifferentiableAt ℝ (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0
        (deriv fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β τ x) t ∧
      ∀ q : Y,
        caputoDeriv β 0 (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β τ x) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ - C * Real.sqrt (L (f q))) ≤ 0 := by
  have heq_fun :
      (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ L β τ x) =
        fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator τ ω) x
          ∂(stableSubPathLaw (2 * β)) :=
    funext fun τ ↦ shiftedIntrinsicHopfLax_def hsec hπ L β τ x
  have hU_eq' : ∀ (v : EuclideanSpace ℝ (Fin κ)) (hv : v ∈ Y),
      U v = ∫ ω, fiberHopfLax hsec hπ L (shiftedInverseSubordinator t ω) ⟨v, hv⟩
        ∂(stableSubPathLaw (2 * β)) :=
    fun v hv ↦ (hU_eq v hv).trans (shiftedIntrinsicHopfLax_def hsec hπ L β t ⟨v, hv⟩)
  have hE_ge_one : ∀ τ > 0, ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      1 ≤ shiftedInverseSubordinator τ ω :=
    fun τ _ ↦ ae_of_all _ (one_le_shiftedInverseSubordinator τ)
  have hE_mono : ∀ {s τ : ℝ}, 0 < s → s ≤ τ → ∀ᵐ ω ∂(stableSubPathLaw (2 * β)),
      shiftedInverseSubordinator s ω ≤ shiftedInverseSubordinator τ ω := by
    intro s τ _ hst
    filter_upwards [tendsto_subordinatorEval_nat_atTop_ae hβ0 hβ1] with ω hω_top
    rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]
    linarith [inverseStableSubordinator_mono_of_tendsto hst hω_top]
  have hE_int : ∀ τ > 0,
      Integrable (shiftedInverseSubordinator τ) (stableSubPathLaw (2 * β)) := by
    intro τ hτ
    have heq : shiftedInverseSubordinator τ = fun ω ↦ 1 + inverseStableSubordinator τ ω :=
      funext (shiftedInverseSubordinator_def τ)
    rw [heq]
    exact (integrable_const (1 : ℝ)).add (integrable_inverseStableSubordinator hβ0 hβ1 hτ)
  have hE_moment : ∀ {s τ : ℝ}, 0 < s → s ≤ τ →
      ∫ ω, (shiftedInverseSubordinator τ ω - shiftedInverseSubordinator s ω)
        ∂(stableSubPathLaw (2 * β)) ≤ inverseStableMomentConst 1 β * (τ ^ β - s ^ β) := by
    intro s τ hs hst
    have hτ : 0 < τ := lt_of_lt_of_le hs hst
    have heq : (fun ω ↦ shiftedInverseSubordinator τ ω - shiftedInverseSubordinator s ω) =
        fun ω ↦ inverseStableSubordinator τ ω - inverseStableSubordinator s ω := by
      ext ω; rw [shiftedInverseSubordinator_def, shiftedInverseSubordinator_def]; ring
    have hs_exp : ∫ ω, inverseStableSubordinator s ω ∂(stableSubPathLaw (2 * β)) =
        inverseStableMomentConst 1 β * s ^ β := by
      simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 hs one_pos
    have hτ_exp : ∫ ω, inverseStableSubordinator τ ω ∂(stableSubPathLaw (2 * β)) =
        inverseStableMomentConst 1 β * τ ^ β := by
      simpa using expectation_rpow_inverseStableSubordinator hβ0 hβ1 hτ one_pos
    rw [heq, integral_sub (integrable_inverseStableSubordinator hβ0 hβ1 hτ)
      (integrable_inverseStableSubordinator hβ0 hβ1 hs), hτ_exp, hs_exp, mul_sub]
  simpa only [← heq_fun] using
    process_caputo_subsolution_of_one_le (E := shiftedInverseSubordinator)
      (C_E := inverseStableMomentConst 1 β) (μ := stableSubPathLaw (2 * β))
      hsec hπ hf hf_sub hL_cont hL_nn hL_homog hL_rad hC hL_diff
      hβ0 hβ1 ht hE_ge_one hE_mono hE_int hE_moment x hx_int hU_eq' hdiff

/-- Specialization of `process_caputo_subsolution_of_one_le` to `quadraticLag`. -/
theorem process_caputo_subsolution_of_one_le_quadraticLag {κ : ℕ} [NeZero κ]
    {Y : Set (EuclideanSpace ℝ (Fin κ))} [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    (hf_sub : IsSublinearSection f) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℝ → Ω → ℝ} {C_E : ℝ} {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t)
    (hE_ge_one : ∀ τ > 0, ∀ᵐ ω ∂μ, 1 ≤ E τ ω)
    (hE_mono : ∀ {s τ : ℝ}, 0 < s → s ≤ τ → ∀ᵐ ω ∂μ, E s ω ≤ E τ ω)
    (hE_int : ∀ τ > 0, Integrable (E τ) μ)
    (hE_moment : ∀ {s τ : ℝ}, 0 < s → s ≤ τ →
      ∫ ω, (E τ ω - E s ω) ∂μ ≤ C_E * (τ ^ β - s ^ β))
    (x : Y) (hx_int : (x : EuclideanSpace ℝ (Fin κ)) ∈ interior Y)
    {U : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hU_eq : ∀ (v : EuclideanSpace ℝ (Fin κ)) (hv : v ∈ Y),
      U v = ∫ ω, fiberHopfLax hsec hπ quadraticLag (E t ω) ⟨v, hv⟩ ∂μ)
    {D : EuclideanSpace ℝ (Fin κ)}
    (hdiff : HasFDerivWithinAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ) Y
      (x : EuclideanSpace ℝ (Fin κ))) :
    AntitoneOn (fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ quadraticLag (E τ ω) x ∂μ) (Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b →
        DifferentiableAt ℝ
          (fun s : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ quadraticLag (E s ω) x ∂μ) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0
        (deriv fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ quadraticLag (E τ ω) x ∂μ) t ∧
      ∀ q : Y,
        caputoDeriv β 0
            (fun τ : ℝ ↦ ∫ ω, fiberHopfLax hsec hπ quadraticLag (E τ ω) x ∂μ) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ -
            (Real.sqrt 2 * intrinsicSectionBound π f) * Real.sqrt (quadraticLag (f q))) ≤ 0 :=
  process_caputo_subsolution_of_one_le hsec hπ hf hf_sub continuous_quadraticLag
    quadraticLag_nonneg quadraticLag_homog quadraticLag_radialMono
    (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr)
    hβ0 hβ1 ht hE_ge_one hE_mono hE_int hE_moment x hx_int hU_eq hdiff

/-- Specialization of `shiftedInverseSubordinator_caputo_subsolution` to `quadraticLag`. -/
theorem shiftedInverseSubordinator_caputo_subsolution_quadraticLag {κ : ℕ} [NeZero κ]
    {Y : Set (EuclideanSpace ℝ (Fin κ))} [CompactSpace Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} {f : Y → EuclideanSpace ℝ (Fin κ)}
    (hsec : IsSectionOf π f) (hπ : Continuous π) (hf : Continuous f)
    (hf_sub : IsSublinearSection f) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (x : Y) (hx_int : (x : EuclideanSpace ℝ (Fin κ)) ∈ interior Y)
    {U : EuclideanSpace ℝ (Fin κ) → ℝ}
    (hU_eq : ∀ (v : EuclideanSpace ℝ (Fin κ)) (hv : v ∈ Y),
      U v = shiftedIntrinsicHopfLax hsec hπ quadraticLag β t ⟨v, hv⟩)
    {D : EuclideanSpace ℝ (Fin κ)}
    (hdiff : HasFDerivWithinAt U (innerSL ℝ D : EuclideanSpace ℝ (Fin κ) →L[ℝ] ℝ) Y
      (x : EuclideanSpace ℝ (Fin κ))) :
    AntitoneOn (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) (Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ τ : ℝ, τ ∈ Icc a b →
        DifferentiableAt ℝ
          (fun s : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β s x) τ) ∧
      RiemannLiouvilleIntegrable (1 - β) 0
        (deriv fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) t ∧
      ∀ q : Y,
        caputoDeriv β 0 (fun τ : ℝ ↦ shiftedIntrinsicHopfLax hsec hπ quadraticLag β τ x) t +
          (⟪D, (q : EuclideanSpace ℝ (Fin κ))⟫ -
            (Real.sqrt 2 * intrinsicSectionBound π f) * Real.sqrt (quadraticLag (f q))) ≤ 0 :=
  shiftedInverseSubordinator_caputo_subsolution hsec hπ hf hf_sub continuous_quadraticLag
    quadraticLag_nonneg quadraticLag_homog quadraticLag_radialMono
    (mul_nonneg (Real.sqrt_nonneg _) intrinsicSectionBound_nonneg)
    (fun {_} hr ↦ quadraticLag_fiber_sub_le hsec hπ hf hr)
    hβ0 hβ1 ht x hx_int hU_eq hdiff

end CaputoSubsolutionTheorem

end Papers.arxiv_2501_05804
