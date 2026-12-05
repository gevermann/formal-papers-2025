module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Simeon Reich, Rafał
   Zalas, "Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond
   Two", arXiv:2502.06642, https://arxiv.org/abs/2502.06642v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06642.FejerAndRegularOperators
public import Papers.arxiv_2502_06642.ProductCutters

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regularity of the Product of Two Relaxed Cutters (Main Results)

This module formalizes Section 3 of Cegielski, Reich, and Zalas:

1. Relaxation preservation of weak, norm, and linear regularity, together with the preparatory
   ball-mapping estimate `T(B(z, r)) ⊆ B(z, R)` for `R = max r ((λ - 1) * r)` and any
   `λ`-relaxed cutter `T`.
2. **Theorem `thm:main`**: preservation of weak regularity, regularity, and `δ`-linear regularity
   for the product `U ∘ T` when `λ, μ > 0` and `λ μ < 4`, including both the unconditional sharp
   `cutterAlphaStar` modulus `thmMainDeltaStar` (`thm_main_iii_uncond`) and the paper's `|α|`
   modulus `thmMainDelta` (`thm_main_iii` under `λ ≠ μ`, `thm_main_iii_of_two_le_max` when
   `2 ≤ max λ μ`, plus `thm_main_iii_counterexample` for `λ = μ = 1`).
3. **Remark `rem:CRZ18`(b)**: sub-two linear regularity (`λ, μ ∈ (0, 2)`) with modulus
   `((2 - max λ μ) / max λ μ) * (min δ₁ δ₂ / (2 κ)) ^ 2`.
4. **Corollary `cor:main3`**: weak, norm, and linear regularity of `(P_B)_μ ∘ (P_A)_λ` for closed
   convex sets `A, B`, covering all `λ, μ > 0` with `λ μ < 4` (including `min{λ, μ} > 1`).
5. **Remark `rem:GDRO`**: generalized Douglas–Rachford operator `V = (P_B)_μ (P_A)_λ` averaged
   with `Id`, equivalence of regularity, and counterexamples for the sign/coefficient typo at
   `λ = μ = 2` and `barAlpha = 1/2`.

## Main declarations

- `isWeaklyRegularOver_krasnoselskiiAvg_iff`, `isLinearlyRegularOver_krasnoselskiiAvg_iff`,
  `isLinearlyRegular_krasnoselskiiAvg_metricProj`, `mem_closedBall_of_isRelaxedCutter`
- `thmMainDelta`, `thmMainDelta_def`, `thmMainDelta_apply`, `thmMainDeltaStar`,
  `thmMainDeltaStar_def`, `thmMainDeltaStar_apply`
- `thm_main_i`, `thm_main_ii`, `thm_main_iii_counterexample`, `thm_main_iii_uncond`,
  `thm_main_iii`, `thm_main_iii_of_two_le_max`, `thm_main_bounded`, `rem_CRZ18_b`
- `cor_main3_i`, `cor_main3_ii`, `cor_main3_iii_counterexample`, `cor_main3_iii_uncond`,
  `cor_main3_iii`, `cor_main3_iii_of_two_le_max`
- `rem_GDRO_typo_counterexample`, `rem_GDRO_a_iff`, `rem_GDRO_a_cor`, `rem_GDRO_b_counterexample`

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`), Section 3:
- `\label{pr:thm:main:toShow1}`: `mem_closedBall_of_isRelaxedCutter`
- `\label{thm:main}`: `thm_main_i`, `thm_main_ii`, `thm_main_iii_uncond`, `thm_main_iii`,
  `thm_main_iii_of_two_le_max`, `thm_main_iii_counterexample`, `thm_main_bounded`
- `\label{rem:CRZ18}`(b): `rem_CRZ18_b`
- `\label{cor:main3}`: `cor_main3_i`, `cor_main3_ii`, `cor_main3_iii_uncond`, `cor_main3_iii`,
  `cor_main3_iii_of_two_le_max`, `cor_main3_iii_counterexample`
- `\label{rem:GDRO}`: `rem_GDRO_typo_counterexample`, `rem_GDRO_a_iff`, `rem_GDRO_a_cor`,
  `rem_GDRO_b_counterexample`

## Formalization Notes

- In `\label{thm:main}`(iii) and `\label{cor:main3}`(iii), the modulus `δ` vanishes when
  `λ = μ ∈ (0, 2)` because `α = 0`, contradicting `0 < δ` (`thm_main_iii_counterexample`,
  `cor_main3_iii_counterexample` on `ℝ²`). Adding `λ ≠ μ` (which holds automatically whenever
  `2 ≤ max λ μ`) yields the exact formula, while `cutterAlphaStar` gives unconditional positivity.
- In `\label{rem:GDRO}`, the defining equation writes `(1 - ᾱ) I + ᾱ ((P_B)_μ (P_A)_λ - I)`
  instead of `(1 - ᾱ) I + ᾱ (P_B)_μ (P_A)_λ` (`I + ᾱ ((P_B)_μ (P_A)_λ - I)`), which fails
  to fix points of `A ∩ B` at `λ = μ = 2, ᾱ = 1/2` (`rem_GDRO_typo_counterexample` on `ℝ²`).
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_06642

/-! ### Relaxation Regularity Bridges and Ball-Mapping Estimates -/

section Auxiliary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak regularity over `S` is invariant under nonzero Krasnosel'skii relaxation. -/
theorem isWeaklyRegularOver_krasnoselskiiAvg_iff {lam : ℝ} (hlam : lam ≠ 0) {T : H → H}
    {S : Set H} :
    IsWeaklyRegularOver (krasnoselskiiAvg lam T) S ↔ IsWeaklyRegularOver T S := by
  have hfix : Function.fixedPoints (krasnoselskiiAvg lam T) = Function.fixedPoints T :=
    fixedPoints_krasnoselskiiAvg hlam T
  have hnorm (x : H) : ‖krasnoselskiiAvg lam T x - x‖ = |lam| * ‖T x - x‖ := by
    rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_eq_abs]
  have hlim (u : ℕ → H) :
      Tendsto (fun k ↦ ‖krasnoselskiiAvg lam T (u k) - u k‖) atTop (𝓝 0) ↔
        Tendsto (fun k ↦ ‖T (u k) - u k‖) atTop (𝓝 0) := by
    simp_rw [hnorm]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := h.const_mul |lam|⁻¹
      simpa [mul_zero, inv_mul_cancel_left₀ (abs_ne_zero.mpr hlam)] using h1
    · simpa [mul_zero] using h.const_mul |lam|
  simp only [isWeaklyRegularOver_iff, hfix]
  exact and_congr_right fun _ ↦
    forall₃_congr fun u _ y ↦ imp_congr_right fun _ ↦ imp_congr_left (hlim u)

/-- Norm regularity over `S` is invariant under nonzero Krasnosel'skii relaxation. -/
theorem isRegularOver_krasnoselskiiAvg_iff {lam : ℝ} (hlam : lam ≠ 0) {T : H → H} {S : Set H} :
    IsRegularOver (krasnoselskiiAvg lam T) S ↔ IsRegularOver T S := by
  have hfix : Function.fixedPoints (krasnoselskiiAvg lam T) = Function.fixedPoints T :=
    fixedPoints_krasnoselskiiAvg hlam T
  have hnorm (x : H) : ‖krasnoselskiiAvg lam T x - x‖ = |lam| * ‖T x - x‖ := by
    rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_eq_abs]
  have hlim (u : ℕ → H) :
      Tendsto (fun k ↦ ‖krasnoselskiiAvg lam T (u k) - u k‖) atTop (𝓝 0) ↔
        Tendsto (fun k ↦ ‖T (u k) - u k‖) atTop (𝓝 0) := by
    simp_rw [hnorm]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := h.const_mul |lam|⁻¹
      simpa [mul_zero, inv_mul_cancel_left₀ (abs_ne_zero.mpr hlam)] using h1
    · simpa [mul_zero] using h.const_mul |lam|
  simp only [isRegularOver_iff, hfix]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ imp_congr_left (hlim u)

/-- Linear regularity scales multiplicatively under positive Krasnosel'skii relaxation:
`krasnoselskiiAvg lam T` is `(lam * δ)`-linearly regular over `S` iff `T` is `δ`-linearly
regular over `S`. -/
theorem isLinearlyRegularOver_krasnoselskiiAvg_iff {lam δ : ℝ} (hlam : 0 < lam) {T : H → H}
    {S : Set H} :
    IsLinearlyRegularOver (lam * δ) (krasnoselskiiAvg lam T) S ↔ IsLinearlyRegularOver δ T S := by
  have hfix : Function.fixedPoints (krasnoselskiiAvg lam T) = Function.fixedPoints T :=
    fixedPoints_krasnoselskiiAvg hlam.ne' T
  have hnorm (x : H) : ‖krasnoselskiiAvg lam T x - x‖ = lam * ‖T x - x‖ := by
    rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hlam.le]
  rw [isLinearlyRegularOver_iff, isLinearlyRegularOver_iff, hfix]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpos : 0 < lam * δ ↔ 0 < δ := mul_pos_iff_of_pos_left hlam
  refine and_congr hpos ?_
  refine forall₂_congr fun x _ ↦ ?_
  rw [hnorm, mul_assoc]
  exact mul_le_mul_iff_right₀ hlam

/-- Any positive `λ`-relaxation of the metric projection onto a nonempty closed convex set `C` is
weakly regular globally. -/
theorem isWeaklyRegular_krasnoselskiiAvg_metricProj [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam)
    {C : Set H} : IsWeaklyRegular (krasnoselskiiAvg lam (Optimization.metricProj C)) := by
  rw [isWeaklyRegular_def, isWeaklyRegularOver_krasnoselskiiAvg_iff hlam.ne', ← isWeaklyRegular_def]
  exact lipschitzWith_one_isWeaklyRegular (Optimization.lipschitzWith_one_metricProj C)

/-- Any positive `λ`-relaxation of the metric projection onto a nonempty closed convex set `C` is
globally `λ`-linearly regular. -/
theorem isLinearlyRegular_krasnoselskiiAvg_metricProj [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam)
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    IsLinearlyRegular lam (krasnoselskiiAvg lam (Optimization.metricProj C)) := by
  rw [isLinearlyRegular_def]
  nth_rw 1 [show lam = lam * 1 by ring]
  rw [isLinearlyRegularOver_krasnoselskiiAvg_iff hlam, isLinearlyRegularOver_iff]
  refine ⟨?_, Set.univ_nonempty, zero_lt_one, fun x _ ↦ ?_⟩
  · rwa [fixedPoints_metricProj hne hclosed hconv]
  · rw [one_mul, fixedPoints_metricProj hne hclosed hconv, norm_sub_rev,
      norm_sub_metricProj_eq_infDist hne hclosed hconv x]

/-- For any `λ`-relaxed cutter `T` (`λ > 0`), `z ∈ Fix(T)`, and `r ≥ 0`, `T` maps
`closedBall z r` into `closedBall z (max r ((λ - 1) * r))`. -/
theorem mem_closedBall_of_isRelaxedCutter {lam r : ℝ} {T : H → H} (hT : IsRelaxedCutter lam T)
    (hlam : 0 < lam) {z : H} (hz : z ∈ Function.fixedPoints T) (hr : 0 ≤ r)
    {x : H} (hx : x ∈ Metric.closedBall z r) :
    T x ∈ Metric.closedBall z (max r ((lam - 1) * r)) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have hdc := (isDemicontractive_iff.mp (hT.isDemicontractive hlam)).2.2 x z hz
  by_cases hlam2 : lam ≤ 2
  · have hcoef : (lam - 2) / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
    have hsq : ‖T x - z‖ ^ 2 ≤ r ^ 2 := calc
      ‖T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ((lam - 2) / lam) * ‖T x - x‖ ^ 2 := hdc
      _ ≤ ‖x - z‖ ^ 2 := add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _))
      _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hnorm : ‖T x - z‖ ≤ r := by
      nlinarith [norm_nonneg (T x - z)]
    exact hnorm.trans (le_max_left _ _)
  · have hlam_gt : 2 < lam := lt_of_not_ge hlam2
    have hdisp : ‖T x - x‖ ≤ lam * ‖x - z‖ := by
      have hcondA := hT.norm_sub_sq_le_mul_inner hlam x z hz
      have hcs : ⟪z - x, T x - x⟫_ℝ ≤ ‖z - x‖ * ‖T x - x‖ := real_inner_le_norm (z - x) (T x - x)
      rw [norm_sub_rev z x] at hcs
      have hsq : ‖T x - x‖ ^ 2 ≤ (lam * ‖x - z‖) * ‖T x - x‖ :=
        hcondA.trans (by nlinarith [hlam.le])
      by_cases h0 : ‖T x - x‖ = 0
      · rw [h0]; exact mul_nonneg hlam.le (norm_nonneg _)
      · have hpos : 0 < ‖T x - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact le_of_mul_le_mul_right (by nlinarith : ‖T x - x‖ * ‖T x - x‖ ≤ _) hpos
    have hcoef : 0 < (lam - 2) / lam := div_pos (by linarith) hlam
    have hdisp_sq : ‖T x - x‖ ^ 2 ≤ lam ^ 2 * ‖x - z‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hdisp 2
      rwa [mul_pow] at hp
    have hsq : ‖T x - z‖ ^ 2 ≤ ((lam - 1) * r) ^ 2 := calc
      ‖T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 + ((lam - 2) / lam) * ‖T x - x‖ ^ 2 := hdc
      _ ≤ ‖x - z‖ ^ 2 + ((lam - 2) / lam) * (lam ^ 2 * ‖x - z‖ ^ 2) := by
          gcongr
      _ = (lam - 1) ^ 2 * ‖x - z‖ ^ 2 := by
          field_simp [hlam.ne']; ring
      _ ≤ (lam - 1) ^ 2 * r ^ 2 := by
          gcongr
      _ = ((lam - 1) * r) ^ 2 := by ring
    have hR0 : 0 ≤ (lam - 1) * r := mul_nonneg (by linarith) hr
    have hnorm : ‖T x - z‖ ≤ (lam - 1) * r := by
      nlinarith [norm_nonneg (T x - z)]
    exact hnorm.trans (le_max_right _ _)

private lemma comp_disp_sq_le_of_mem_closedBall {lam mu r : ℝ} {T U : H → H}
    (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    {x : H} (hx : x ∈ Metric.closedBall z r) :
    let cStar := cutterAlphaStar lam mu /
      (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu))
    cStar ^ 2 * max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) ≤ r * ‖U (T x) - x‖ := by
  intro cStar
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hbeta_pos : 0 < cutterBeta lam mu := cutterBeta_pos hlam hmu hprod
  have hdenom_pos : 0 < 1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu) := by positivity
  by_cases hxf : x ∈ Function.fixedPoints T ∩ Function.fixedPoints U
  · have hTx : T x = x := Function.mem_fixedPoints_iff.mp hxf.1
    have hUx : U x = x := Function.mem_fixedPoints_iff.mp hxf.2
    rw [hTx, hUx, sub_self, norm_zero, zero_pow two_ne_zero, max_self, mul_zero, mul_zero]
  · have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
    have hinf_pos : 0 < Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) :=
      ((hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints).notMem_iff_infDist_pos hfix).mp hxf
    have hinf_le : Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤ r := by
      refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      exact Metric.mem_closedBall.mp hx
    have hlb := lem_LB2_uncond hT hU hlam hmu hprod hfix hxf
    have hmul := (div_le_iff₀ hinf_pos).mp hlb
    calc cStar ^ 2 * max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2)
        ≤ ‖U (T x) - x‖ * Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) := hmul
      _ ≤ ‖U (T x) - x‖ * r := mul_le_mul_of_nonneg_left hinf_le (norm_nonneg _)
      _ = r * ‖U (T x) - x‖ := mul_comm _ _

private lemma tendsto_comp_disp_zero {lam mu r : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    {x : ℕ → H} (hx : ∀ k, x k ∈ Metric.closedBall z r)
    (hres : Tendsto (fun k ↦ ‖(U ∘ T) (x k) - x k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖U (T (x k)) - T (x k)‖) atTop (𝓝 0) := by
  set cStar := cutterAlphaStar lam mu /
    (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu))
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hbeta_pos : 0 < cutterBeta lam mu := cutterBeta_pos hlam hmu hprod
  have hα_pos : 0 < cutterAlphaStar lam mu := cutterAlphaStar_pos hlam hmu hprod
  have hcStar_pos : 0 < cStar := by dsimp only [cStar]; positivity
  have hc2_pos : 0 < cStar ^ 2 := sq_pos_of_pos hcStar_pos
  have hbound (k : ℕ) : max (‖T (x k) - x k‖ ^ 2) (‖U (T (x k)) - T (x k)‖ ^ 2) ≤
      (r / cStar ^ 2) * ‖(U ∘ T) (x k) - x k‖ := by
    have h1 := (le_div_iff₀' hc2_pos).mpr
      (comp_disp_sq_le_of_mem_closedBall hT hU hlam hmu hprod hz (hx k))
    simpa only [mul_div_right_comm, Function.comp_apply] using h1
  have hrhs_lim : Tendsto (fun k ↦ (r / cStar ^ 2) * ‖(U ∘ T) (x k) - x k‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hres.const_mul (r / cStar ^ 2)
  have hT_sq_lim : Tendsto (fun k ↦ ‖T (x k) - x k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ (le_max_left _ _).trans (hbound k)) hrhs_lim
  have hU_sq_lim : Tendsto (fun k ↦ ‖U (T (x k)) - T (x k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ (le_max_right _ _).trans (hbound k)) hrhs_lim
  refine ⟨?_, ?_⟩
  · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hT_sq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hU_sq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end Auxiliary

/-! ### Main Regularity Preservation Theorem (`thm:main`) and Sub-Two Remark (`rem:CRZ18`(b)) -/

section MainTheorem

/-- Product linear-regularity modulus `δ(λ, μ, δ₁, δ₂, κ)` defined via `|cutterAlpha lam mu|`. -/
@[expose] noncomputable def thmMainDelta (lam mu d1 d2 kap : ℝ) : ℝ :=
  (|cutterAlpha lam mu| * min d1 d2 /
    (2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)))) ^ 2

/-- Definitional equality for `thmMainDelta`. -/
theorem thmMainDelta_def (lam mu d1 d2 kap : ℝ) :
    thmMainDelta lam mu d1 d2 kap =
      (|cutterAlpha lam mu| * min d1 d2 /
        (2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)))) ^ 2 := rfl

/-- Evaluation formula for `thmMainDelta`. -/
@[simp, grind =] theorem thmMainDelta_apply (lam mu d1 d2 kap : ℝ) :
    thmMainDelta lam mu d1 d2 kap =
      (|cutterAlpha lam mu| * min d1 d2 /
        (2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)))) ^ 2 := rfl

/-- Unconditionally positive product linear-regularity modulus `δ*(λ, μ, δ₁, δ₂, κ)` defined via
`cutterAlphaStar`. -/
@[expose] noncomputable def thmMainDeltaStar (lam mu d1 d2 kap : ℝ) : ℝ :=
  (cutterAlphaStar lam mu * min d1 d2 /
    (2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)))) ^ 2

/-- Definitional equality for `thmMainDeltaStar`. -/
theorem thmMainDeltaStar_def (lam mu d1 d2 kap : ℝ) :
    thmMainDeltaStar lam mu d1 d2 kap =
      (cutterAlphaStar lam mu * min d1 d2 /
        (2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)))) ^ 2 := rfl

/-- Evaluation formula for `thmMainDeltaStar`. -/
@[simp, grind =] theorem thmMainDeltaStar_apply (lam mu d1 d2 kap : ℝ) :
    thmMainDeltaStar lam mu d1 d2 kap =
      (cutterAlphaStar lam mu * min d1 d2 /
        (2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)))) ^ 2 := rfl

theorem thmMainDeltaStar_pos {lam mu d1 d2 kap : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hd1 : 0 < d1) (hd2 : 0 < d2) (hkap : 0 < kap) :
    0 < thmMainDeltaStar lam mu d1 d2 kap := by
  rw [thmMainDeltaStar_apply]
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hbeta_pos : 0 < cutterBeta lam mu := cutterBeta_pos hlam hmu hprod
  have hα_pos : 0 < cutterAlphaStar lam mu := cutterAlphaStar_pos hlam hmu hprod
  have hm_pos : 0 < min d1 d2 := lt_min hd1 hd2
  positivity

theorem thmMainDelta_pos {lam mu d1 d2 kap : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hne : lam ≠ mu) (hd1 : 0 < d1) (hd2 : 0 < d2) (hkap : 0 < kap) :
    0 < thmMainDelta lam mu d1 d2 kap := by
  rw [thmMainDelta_apply]
  have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam hmu hprod
  have hbeta_pos : 0 < cutterBeta lam mu := cutterBeta_pos hlam hmu hprod
  have hα_pos : 0 < |cutterAlpha lam mu| := abs_pos.mpr (cutterAlpha_ne_zero hlam hmu hprod hne)
  have hm_pos : 0 < min d1 d2 := lt_min hd1 hd2
  positivity

theorem thmMainDelta_le_thmMainDeltaStar (lam mu d1 d2 kap : ℝ) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hkap : 0 < kap) :
    thmMainDelta lam mu d1 d2 kap ≤ thmMainDeltaStar lam mu d1 d2 kap := by
  rw [thmMainDelta_apply, thmMainDeltaStar_apply]
  have hden : 0 < 2 * kap * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)) := by
    have hbeta : 0 ≤ cutterBeta lam mu := le_max_of_le_left (Real.sqrt_nonneg _)
    positivity
  have hnum : |cutterAlpha lam mu| * min d1 d2 ≤ cutterAlphaStar lam mu * min d1 d2 :=
    mul_le_mul_of_nonneg_right (abs_cutterAlpha_le_cutterAlphaStar lam mu) (le_min hd1 hd2)
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg (abs_nonneg _) (le_min hd1 hd2)) hden.le)
    (div_le_div_of_nonneg_right hnum hden.le) 2

/-- If `T` is weakly regular over `closedBall z r` and `U` is weakly regular over
`closedBall z (max r ((λ - 1) * r))`, then `U ∘ T` is weakly regular over `closedBall z r`. -/
theorem thm_main_i {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu r : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hr : 0 < r)
    (hT_wr : IsWeaklyRegularOver T (Metric.closedBall z r))
    (hU_wr : IsWeaklyRegularOver U (Metric.closedBall z (max r ((lam - 1) * r)))) :
    IsWeaklyRegularOver (U ∘ T) (Metric.closedBall z r) := by
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  refine ⟨⟨z, Metric.mem_closedBall_self hr.le⟩, fun x hx y hweak hres ↦ ?_⟩
  rw [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  obtain ⟨hT_lim, -⟩ := tendsto_comp_disp_zero hT hU hlam hmu hprod hz hx hres
  have hyT : y ∈ Function.fixedPoints T := hT_wr.2 x hx y hweak hT_lim
  have hTx_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (T (x k))) atTop (𝓝 (toWeakSpace ℝ H y)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    have hphi_weak : Tendsto (fun k ↦ φ (x k)) atTop (𝓝 (φ y)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak φ
    have hdiff0 : Tendsto (fun k ↦ φ (T (x k) - x k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hT_lim
      simpa only [Function.comp_def, map_zero] using (φ.continuous.tendsto 0).comp h1
    have hsum := hdiff0.add hphi_weak
    simpa only [zero_add, ← map_add, sub_add_cancel] using hsum
  have hTx_ball : ∀ k, T (x k) ∈ Metric.closedBall z (max r ((lam - 1) * r)) := fun k ↦
    mem_closedBall_of_isRelaxedCutter hT hlam hz.1 hr.le (hx k)
  have hU_lim : Tendsto (fun k ↦ ‖U (T (x k)) - T (x k)‖) atTop (𝓝 0) :=
    (tendsto_comp_disp_zero hT hU hlam hmu hprod hz hx hres).2
  exact ⟨hyT, hU_wr.2 (fun k ↦ T (x k)) hTx_ball y hTx_weak hU_lim⟩

/-- If `T` is regular over `closedBall z r`, `U` is regular over
`closedBall z (max r ((λ - 1) * r))`, and `{Fix(T), Fix(U)}` is regular over `closedBall z r`,
then `U ∘ T` is regular over `closedBall z r`. -/
theorem thm_main_ii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu r : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hr : 0 < r)
    (hT_reg : IsRegularOver T (Metric.closedBall z r))
    (hU_reg : IsRegularOver U (Metric.closedBall z (max r ((lam - 1) * r))))
    (hpair : IsRegularSetPairOver (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z r)) :
    IsRegularOver (U ∘ T) (Metric.closedBall z r) := by
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  refine ⟨⟨z, by rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]⟩,
    ⟨z, Metric.mem_closedBall_self hr.le⟩, fun x hx hres ↦ ?_⟩
  rw [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  obtain ⟨hT_lim, hU_lim⟩ := tendsto_comp_disp_zero hT hU hlam hmu hprod hz hx hres
  have hTx_ball : ∀ k, T (x k) ∈ Metric.closedBall z (max r ((lam - 1) * r)) := fun k ↦
    mem_closedBall_of_isRelaxedCutter hT hlam hz.1 hr.le (hx k)
  have hdT : Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0) :=
    hT_reg.2.2 x hx hT_lim
  have hdUT :
      Tendsto (fun k ↦ Metric.infDist (T (x k)) (Function.fixedPoints U)) atTop (𝓝 0) :=
    hU_reg.2.2 (fun k ↦ T (x k)) hTx_ball hU_lim
  have hdU : Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints U)) atTop (𝓝 0) := by
    have hle (k : ℕ) : Metric.infDist (x k) (Function.fixedPoints U) ≤
        ‖T (x k) - x k‖ + Metric.infDist (T (x k)) (Function.fixedPoints U) := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := x k) (y := T (x k))
        (s := Function.fixedPoints U)
      rw [dist_eq_norm, norm_sub_rev, add_comm] at h1
      exact h1
    have hsum : Tendsto (fun k ↦ ‖T (x k) - x k‖ +
        Metric.infDist (T (x k)) (Function.fixedPoints U)) atTop (𝓝 0) := by
      simpa only [add_zero] using hT_lim.add hdUT
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hle hsum
  have hmax : Tendsto (fun k ↦ max (Metric.infDist (x k) (Function.fixedPoints T))
      (Metric.infDist (x k) (Function.fixedPoints U))) atTop (𝓝 0) := by
    simpa only [max_self] using hdT.max hdU
  exact hpair.2.2.2.2.2.2 x hx hmax

private lemma orthoLines_counterexample_setup :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]} : Set H)
    A ≠ B ∧ IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ A ∩ B = {(0 : H)} ∧
      IsLinearlyRegularSetPairOver 2 A B (Metric.closedBall (0 : H) 1) ∧
      thmMainDelta 1 1 1 1 2 = 0 := by
  intro H A B
  let e1 : H := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e2 : H := WithLp.toLp 2 ![(0 : ℝ), 1]
  let SA : Submodule ℝ H := Submodule.span ℝ {e1}
  let SB : Submodule ℝ H := Submodule.span ℝ {e2}
  have hAne : A.Nonempty := ⟨0, SA.zero_mem⟩
  have hBne : B.Nonempty := ⟨0, SB.zero_mem⟩
  have hAc : IsClosed A := SA.isClosed_of_finiteDimensional
  have hBc : IsClosed B := SB.isClosed_of_finiteDimensional
  have hAv : Convex ℝ A := SA.convex
  have hBv : Convex ℝ B := SB.convex
  have hAB_ne : A ≠ B := by
    intro hAB
    have he1 : e1 ∈ B := hAB ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp he1
    have h0 := congrArg (fun w : H ↦ w.ofLp 0) ht
    simp [H, e1] at h0
  have hinter : A ∩ B = {(0 : H)} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, A, B]
    change v ∈ SA ∧ v ∈ SB ↔ v = 0
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      have h1 : (t • e2).ofLp 0 = (s • e1).ofLp 0 := by rw [ht, hs]
      simp only [H, e1, e2, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero,
        mul_one] at h1
      rw [← hs, ← h1, zero_smul]
    · rintro rfl; exact ⟨⟨0, zero_smul _ _⟩, ⟨0, zero_smul _ _⟩⟩
  have hpair : IsLinearlyRegularSetPairOver 2 A B (Metric.closedBall (0 : H) 1) := by
    refine ⟨hAc, hAv, hBc, hBv, ⟨0, by rw [hinter]; rfl⟩,
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, zero_lt_two, fun x _ ↦ ?_⟩
    have hdAB : Metric.infDist x (A ∩ B) = ‖x‖ := by
      rw [hinter, Metric.infDist_singleton, dist_zero_right]
    have hdA : |x.ofLp 1| ≤ Metric.infDist x A := by
      refine (Metric.le_infDist hAne).mpr fun y hy ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [dist_eq_norm]
      have hsq : |x.ofLp 1| ^ 2 ≤ ‖x - c • e1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [H, e1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, sub_zero, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x.ofLp 0 - c * 1)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    have hdB : |x.ofLp 0| ≤ Metric.infDist x B := by
      refine (Metric.le_infDist hBne).mpr fun y hy ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [dist_eq_norm]
      have hsq : |x.ofLp 0| ^ 2 ≤ ‖x - c • e2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [H, e2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, sub_zero, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x.ofLp 1 - c * 1)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    have hnorm_sq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 + |x.ofLp 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    set M := max (Metric.infDist x A) (Metric.infDist x B)
    have hM0 : 0 ≤ M := le_max_of_le_left Metric.infDist_nonneg
    have h1_le : |x.ofLp 1| ≤ M := hdA.trans (le_max_left _ _)
    have h0_le : |x.ofLp 0| ≤ M := hdB.trans (le_max_right _ _)
    have hsq_le : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
      nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
    rw [hdAB]
    nlinarith [norm_nonneg x]
  have hδ0 : thmMainDelta 1 1 1 1 2 = 0 := by
    rw [thmMainDelta_apply, cutterAlpha_apply, sub_self, abs_zero]
    simp
  exact ⟨hAB_ne, hAc, hAv, hBc, hBv, hinter, hpair, hδ0⟩

/-- Counterexample on `ℝ²` showing that the `|α|` linear-regularity modulus `thmMainDelta` vanishes
when `λ = μ ∈ (0, 2)`: for metric projections `T = P_A`, `U = P_B` onto two orthogonal lines
`A = ℝ(1, 0)` and `B = ℝ(0, 1)` with `λ = μ = 1`, `δ₁ = δ₂ = 1`, and `κ = 2`, all hypotheses hold
while `thmMainDelta 1 1 1 1 2 = 0`. -/
theorem thm_main_iii_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]} : Set H)
    let T : H → H := Optimization.metricProj A
    let U : H → H := Optimization.metricProj B
    A ≠ B ∧ IsRelaxedCutter 1 T ∧ IsRelaxedCutter 1 U ∧ (1 : ℝ) * 1 < 4 ∧
      (0 : H) ∈ Function.fixedPoints T ∩ Function.fixedPoints U ∧
      IsLinearlyRegularOver 1 T (Metric.closedBall (0 : H) 1) ∧
      IsLinearlyRegularOver 1 U (Metric.closedBall (0 : H) (max 1 ((1 - 1) * 1))) ∧
      IsLinearlyRegularSetPairOver 2 (Function.fixedPoints T) (Function.fixedPoints U)
        (Metric.closedBall (0 : H) 1) ∧
      thmMainDelta 1 1 1 1 2 = 0 ∧
      ¬ IsLinearlyRegularOver (thmMainDelta 1 1 1 1 2) (U ∘ T) (Metric.closedBall (0 : H) 1) := by
  intro H A B T U
  obtain ⟨hAB_ne, hAc, hAv, hBc, hBv, hinter, hpair, hδ0⟩ := orthoLines_counterexample_setup
  have h0AB : (0 : H) ∈ A ∩ B := by rw [hinter]; rfl
  have hAne : A.Nonempty := ⟨0, h0AB.1⟩
  have hBne : B.Nonempty := ⟨0, h0AB.2⟩
  have hfixA : Function.fixedPoints T = A := fixedPoints_metricProj hAne hAc hAv
  have hfixB : Function.fixedPoints U = B := fixedPoints_metricProj hBne hBc hBv
  have hT_lr : IsLinearlyRegularOver 1 T (Metric.closedBall (0 : H) 1) := by
    have h1 := isLinearlyRegular_krasnoselskiiAvg_metricProj (lam := 1) zero_lt_one hAne hAc hAv
    rw [krasnoselskiiAvg_one] at h1
    exact IsLinearlyRegularOver.mono ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (Set.subset_univ _) h1
  have hU_lr : IsLinearlyRegularOver 1 U (Metric.closedBall (0 : H) (max 1 ((1 - 1) * 1))) := by
    have h1 := isLinearlyRegular_krasnoselskiiAvg_metricProj (lam := 1) zero_lt_one hBne hBc hBv
    rw [krasnoselskiiAvg_one] at h1
    exact IsLinearlyRegularOver.mono ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      (Set.subset_univ _) h1
  refine ⟨hAB_ne, (isCutter_metricProj hAne hAc hAv).isRelaxedCutter_one,
    (isCutter_metricProj hBne hBc hBv).isRelaxedCutter_one, by norm_num,
    by rwa [hfixA, hfixB], hT_lr, hU_lr, by rwa [hfixA, hfixB], hδ0, fun h ↦ ?_⟩
  rw [hδ0] at h
  exact lt_irrefl (0 : ℝ) h.2.2.1

private lemma max_disp_ge_of_linearlyRegular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {lam r d1 d2 kap : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hlam : 0 < lam) {z : H} (hz : z ∈ Function.fixedPoints T) (hr : 0 < r)
    (hd2_le : d2 ≤ 1)
    (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z r))
    (hU_lr : IsLinearlyRegularOver d2 U (Metric.closedBall z (max r ((lam - 1) * r))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z r))
    {x : H} (hx : x ∈ Metric.closedBall z r) :
    (min d1 d2 / (2 * kap)) *
        Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
      max ‖T x - x‖ ‖U (T x) - T x‖ := by
  have hd1_pos : 0 < d1 := hT_lr.2.2.1
  have hd2_pos : 0 < d2 := hU_lr.2.2.1
  have hkap_pos : 0 < kap := hpair.2.2.2.2.2.2.1
  have hTx_ball : T x ∈ Metric.closedBall z (max r ((lam - 1) * r)) :=
    mem_closedBall_of_isRelaxedCutter hT hlam hz hr.le hx
  have hT_ineq : d1 * Metric.infDist x (Function.fixedPoints T) ≤ ‖T x - x‖ :=
    hT_lr.2.2.2 x hx
  have hU_ineq : d2 * Metric.infDist (T x) (Function.fixedPoints U) ≤ ‖U (T x) - T x‖ :=
    hU_lr.2.2.2 (T x) hTx_ball
  have htri : Metric.infDist x (Function.fixedPoints U) ≤
      ‖T x - x‖ + Metric.infDist (T x) (Function.fixedPoints U) := by
    have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := T x)
      (s := Function.fixedPoints U)
    rw [dist_eq_norm, norm_sub_rev, add_comm] at h1
    exact h1
  have hbd_U : d2 * Metric.infDist x (Function.fixedPoints U) ≤
      ‖T x - x‖ + ‖U (T x) - T x‖ := by
    calc d2 * Metric.infDist x (Function.fixedPoints U)
        ≤ d2 * (‖T x - x‖ + Metric.infDist (T x) (Function.fixedPoints U)) :=
          mul_le_mul_of_nonneg_left htri hd2_pos.le
      _ = d2 * ‖T x - x‖ + d2 * Metric.infDist (T x) (Function.fixedPoints U) := by ring
      _ ≤ 1 * ‖T x - x‖ + ‖U (T x) - T x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hd2_le (norm_nonneg _)) hU_ineq
      _ = ‖T x - x‖ + ‖U (T x) - T x‖ := by ring
  have hbd_T : d1 * Metric.infDist x (Function.fixedPoints T) ≤
      ‖T x - x‖ + ‖U (T x) - T x‖ :=
    hT_ineq.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hm_nonneg : 0 ≤ min d1 d2 := le_min hd1_pos.le hd2_pos.le
  have hmax_le : min d1 d2 * max (Metric.infDist x (Function.fixedPoints T))
      (Metric.infDist x (Function.fixedPoints U)) ≤ 2 * max ‖T x - x‖ ‖U (T x) - T x‖ := by
    have hleft : min d1 d2 * Metric.infDist x (Function.fixedPoints T) ≤
        2 * max ‖T x - x‖ ‖U (T x) - T x‖ := calc
      min d1 d2 * Metric.infDist x (Function.fixedPoints T)
          ≤ d1 * Metric.infDist x (Function.fixedPoints T) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg
      _ ≤ ‖T x - x‖ + ‖U (T x) - T x‖ := hbd_T
      _ ≤ max ‖T x - x‖ ‖U (T x) - T x‖ + max ‖T x - x‖ ‖U (T x) - T x‖ :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖T x - x‖ ‖U (T x) - T x‖ := by ring
    have hright : min d1 d2 * Metric.infDist x (Function.fixedPoints U) ≤
        2 * max ‖T x - x‖ ‖U (T x) - T x‖ := calc
      min d1 d2 * Metric.infDist x (Function.fixedPoints U)
          ≤ d2 * Metric.infDist x (Function.fixedPoints U) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) Metric.infDist_nonneg
      _ ≤ ‖T x - x‖ + ‖U (T x) - T x‖ := hbd_U
      _ ≤ max ‖T x - x‖ ‖U (T x) - T x‖ + max ‖T x - x‖ ‖U (T x) - T x‖ :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖T x - x‖ ‖U (T x) - T x‖ := by ring
    rw [mul_max_of_nonneg _ _ hm_nonneg]
    exact max_le hleft hright
  have hpair_x := hpair.2.2.2.2.2.2.2 x hx
  have h1 : min d1 d2 * Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
      2 * kap * max ‖T x - x‖ ‖U (T x) - T x‖ := calc
    min d1 d2 * Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U)
        ≤ min d1 d2 * (kap * max (Metric.infDist x (Function.fixedPoints T))
            (Metric.infDist x (Function.fixedPoints U))) :=
          mul_le_mul_of_nonneg_left hpair_x hm_nonneg
    _ = kap * (min d1 d2 * max (Metric.infDist x (Function.fixedPoints T))
          (Metric.infDist x (Function.fixedPoints U))) := by ring
    _ ≤ kap * (2 * max ‖T x - x‖ ‖U (T x) - T x‖) :=
        mul_le_mul_of_nonneg_left hmax_le hkap_pos.le
    _ = 2 * kap * max ‖T x - x‖ ‖U (T x) - T x‖ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity : 0 < 2 * kap)]
  exact h1

/-- Unconditional product linear regularity (valid without `λ ≠ μ`): `U ∘ T` is
`thmMainDeltaStar λ μ δ₁ δ₂ κ`-linearly regular over `closedBall z r`. -/
theorem thm_main_iii_uncond {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu r d1 d2 kap : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hr : 0 < r)
    (hd2_le : d2 ≤ 1)
    (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z r))
    (hU_lr : IsLinearlyRegularOver d2 U (Metric.closedBall z (max r ((lam - 1) * r))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDeltaStar lam mu d1 d2 kap) (U ∘ T) (Metric.closedBall z r) := by
  have hd1_pos : 0 < d1 := hT_lr.2.2.1
  have hd2_pos : 0 < d2 := hU_lr.2.2.1
  have hkap_pos : 0 < kap := hpair.2.2.2.2.2.2.1
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  have hδ_pos : 0 < thmMainDeltaStar lam mu d1 d2 kap :=
    thmMainDeltaStar_pos hlam hmu hprod hd1_pos hd2_pos hkap_pos
  refine ⟨⟨z, by rwa [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]⟩,
    ⟨z, Metric.mem_closedBall_self hr.le⟩, hδ_pos, fun x hx ↦ ?_⟩
  rw [fixedPoints_comp_eq_inter hT hU hlam hmu hprod hfix]
  by_cases hxf : x ∈ Function.fixedPoints T ∩ Function.fixedPoints U
  · rw [Metric.infDist_zero_of_mem hxf, mul_zero]; exact norm_nonneg _
  · have hinf_pos : 0 < Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) :=
      ((hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints).notMem_iff_infDist_pos hfix).mp hxf
    have hmax_ge := max_disp_ge_of_linearlyRegular hT hlam hz.1 hr hd2_le
      hT_lr hU_lr hpair hx
    have hmax_sq :
        ((min d1 d2 / (2 * kap)) *
            Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U)) ^ 2 ≤
          max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) := by
      have hpow := pow_le_pow_left₀ (by positivity) hmax_ge 2
      have hmax2 : (max ‖T x - x‖ ‖U (T x) - T x‖) ^ 2 =
          max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) := by
        rcases le_total ‖T x - x‖ ‖U (T x) - T x‖ with hle | hle
        · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)]
        · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)]
      rwa [hmax2] at hpow
    have hlb := lem_LB2_uncond hT hU hlam hmu hprod hfix hxf
    set cStar := cutterAlphaStar lam mu /
      (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu))
    have hcStar_nonneg : 0 ≤ cStar := by
      have hnu_pos := prodRelaxParam_pos hlam hmu hprod
      have hbeta_pos := cutterBeta_pos hlam hmu hprod
      have hα_pos := cutterAlphaStar_pos hlam hmu hprod
      dsimp only [cStar]; positivity
    have hdelta_eq :
        thmMainDeltaStar lam mu d1 d2 kap = cStar ^ 2 * (min d1 d2 / (2 * kap)) ^ 2 := by
      rw [thmMainDeltaStar_apply]; dsimp only [cStar]; field_simp
    have hstep : thmMainDeltaStar lam mu d1 d2 kap *
        Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) ≤
        cStar ^ 2 * max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) /
          Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) := by
      rw [le_div_iff₀ hinf_pos, hdelta_eq]
      calc (cStar ^ 2 * (min d1 d2 / (2 * kap)) ^ 2) *
              Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) *
              Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U)
          = cStar ^ 2 * ((min d1 d2 / (2 * kap)) *
              Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U)) ^ 2 := by ring
        _ ≤ cStar ^ 2 * max (‖T x - x‖ ^ 2) (‖U (T x) - T x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmax_sq (sq_nonneg _)
    exact hstep.trans hlb

/-- Under `λ ≠ μ`, `U ∘ T` is `thmMainDelta λ μ δ₁ δ₂ κ`-linearly regular over
`closedBall z r`. -/
theorem thm_main_iii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu r d1 d2 kap : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hne : lam ≠ mu) {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    (hr : 0 < r) (hd2_le : d2 ≤ 1)
    (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z r))
    (hU_lr : IsLinearlyRegularOver d2 U (Metric.closedBall z (max r ((lam - 1) * r))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDelta lam mu d1 d2 kap) (U ∘ T) (Metric.closedBall z r) := by
  have huc := thm_main_iii_uncond hT hU hlam hmu hprod hz hr hd2_le hT_lr hU_lr hpair
  have hpos := thmMainDelta_pos hlam hmu hprod hne hT_lr.2.2.1 hU_lr.2.2.1 hpair.2.2.2.2.2.2.1
  have hle := thmMainDelta_le_thmMainDeltaStar lam mu d1 d2 kap hT_lr.2.2.1.le hU_lr.2.2.1.le
    hpair.2.2.2.2.2.2.1
  refine ⟨huc.1, huc.2.1, hpos, fun x hx ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hle Metric.infDist_nonneg).trans (huc.2.2.2 x hx)

/-- When `max {λ, μ} ≥ 2` and `λ μ < 4`, `λ ≠ μ` holds automatically, so `U ∘ T` is
`thmMainDelta λ μ δ₁ δ₂ κ`-linearly regular over `closedBall z r`. -/
theorem thm_main_iii_of_two_le_max {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu r d1 d2 kap : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hmax : 2 ≤ max lam mu) {z : H} (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U)
    (hr : 0 < r) (hd2_le : d2 ≤ 1)
    (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z r))
    (hU_lr : IsLinearlyRegularOver d2 U (Metric.closedBall z (max r ((lam - 1) * r))))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDelta lam mu d1 d2 kap) (U ∘ T) (Metric.closedBall z r) := by
  have hne : lam ≠ mu := fun heq ↦ by
    subst heq; rw [max_self] at hmax; nlinarith
  exact thm_main_iii hT hU hlam hmu hprod hne hz hr hd2_le hT_lr hU_lr hpair

/-- Bounded (weak, norm, or linear) regularity of `T`, `U`, and `{Fix(T), Fix(U)}` passes to the
product `U ∘ T` whenever `λ, μ > 0`, `λ μ < 4`, and `Fix(T) ∩ Fix(U)` is nonempty. -/
theorem thm_main_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T) (hU : IsRelaxedCutter mu U)
    (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    (hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty) :
    (IsBoundedlyWeaklyRegular T → IsBoundedlyWeaklyRegular U →
      IsBoundedlyWeaklyRegular (U ∘ T)) ∧
    (IsBoundedlyRegular T → IsBoundedlyRegular U →
      IsBoundedlyRegularSetPair (Function.fixedPoints T) (Function.fixedPoints U) →
      IsBoundedlyRegular (U ∘ T)) ∧
    (IsBoundedlyLinearlyRegular T → IsBoundedlyLinearlyRegular U →
      IsBoundedlyLinearlyRegularSetPair (Function.fixedPoints T) (Function.fixedPoints U) →
      IsBoundedlyLinearlyRegular (U ∘ T)) := by
  obtain ⟨z, hz⟩ := hfix
  refine ⟨fun hT_bwr hU_bwr S hS hbd ↦ ?_, fun hT_br hU_br hpair_br S hS hbd ↦ ?_,
      fun hT_blr hU_blr hpair_blr S hS hbd ↦ ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hbd.subset_closedBall z
    let r : ℝ := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hR : 0 < max r ((lam - 1) * r) := lt_of_lt_of_le hr (le_max_left _ _)
    have hT_wr := hT_bwr _ ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall
    have hU_wr := hU_bwr _ ⟨z, Metric.mem_closedBall_self hR.le⟩ Metric.isBounded_closedBall
    exact (thm_main_i hT hU hlam hmu hprod hz hr hT_wr hU_wr).mono hS
      (hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  · obtain ⟨r₀, hr₀⟩ := hbd.subset_closedBall z
    let r : ℝ := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hR : 0 < max r ((lam - 1) * r) := lt_of_lt_of_le hr (le_max_left _ _)
    have hT_r := hT_br _ ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall
    have hU_r := hU_br _ ⟨z, Metric.mem_closedBall_self hR.le⟩ Metric.isBounded_closedBall
    have hpair_r := hpair_br _ ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall
    exact (thm_main_ii hT hU hlam hmu hprod hz hr hT_r hU_r hpair_r).mono hS
      (hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  · obtain ⟨r₀, hr₀⟩ := hbd.subset_closedBall z
    let r : ℝ := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hR : 0 < max r ((lam - 1) * r) := lt_of_lt_of_le hr (le_max_left _ _)
    obtain ⟨d1, -, hT_lr⟩ := hT_blr _ ⟨z, Metric.mem_closedBall_self hr.le⟩
      Metric.isBounded_closedBall
    obtain ⟨d2', hd2', hU_lr'⟩ := hU_blr _ ⟨z, Metric.mem_closedBall_self hR.le⟩
      Metric.isBounded_closedBall
    obtain ⟨kap, -, hpair_lr⟩ := hpair_blr _ ⟨z, Metric.mem_closedBall_self hr.le⟩
      Metric.isBounded_closedBall
    have hU_lr : IsLinearlyRegularOver (min d2' 1) U
        (Metric.closedBall z (max r ((lam - 1) * r))) :=
      ⟨hU_lr'.1, hU_lr'.2.1, lt_min hd2' zero_lt_one, fun x hx ↦
        (mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg).trans
          (hU_lr'.2.2.2 x hx)⟩
    have hcomp := thm_main_iii_uncond hT hU hlam hmu hprod hz hr (min_le_right _ _)
      hT_lr hU_lr hpair_lr
    exact ⟨_, hcomp.2.2.1, hcomp.mono hS
      (hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))⟩

/-- When `λ, μ ∈ (0, 2)`, `max r ((λ - 1) * r) = r` and `U ∘ T` is linearly regular over
`closedBall z r` with modulus `((2 - max λ μ) / max λ μ) * (min δ₁ δ₂ / (2 κ)) ^ 2`. -/
theorem rem_CRZ18_b {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam mu r d1 d2 kap : ℝ} {T U : H → H} (hT : IsRelaxedCutter lam T)
    (hU : IsRelaxedCutter mu U) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 2) {z : H}
    (hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U) (hr : 0 < r)
    (hd2_le : d2 ≤ 1)
    (hT_lr : IsLinearlyRegularOver d1 T (Metric.closedBall z r))
    (hU_lr : IsLinearlyRegularOver d2 U (Metric.closedBall z r))
    (hpair : IsLinearlyRegularSetPairOver kap (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z r)) :
    IsLinearlyRegularOver (((2 - max lam mu) / max lam mu) * (min d1 d2 / (2 * kap)) ^ 2)
      (U ∘ T) (Metric.closedBall z r) := by
  have hprod : lam * mu < 4 := by nlinarith [hlam.1, hlam.2, hmu.1, hmu.2]
  have hR_eq : max r ((lam - 1) * r) = r := max_eq_left (by nlinarith [hlam.2, hr])
  have hd1_pos : 0 < d1 := hT_lr.2.2.1
  have hd2_pos : 0 < d2 := hU_lr.2.2.1
  have hkap_pos : 0 < kap := hpair.2.2.2.2.2.2.1
  have hM_pos : 0 < max lam mu := lt_of_lt_of_le hlam.1 (le_max_left _ _)
  have hconst_pos : 0 < ((2 - max lam mu) / max lam mu) * (min d1 d2 / (2 * kap)) ^ 2 := by
    have h2M : 0 < 2 - max lam mu := sub_pos.mpr (max_lt hlam.2 hmu.2)
    have hm : 0 < min d1 d2 := lt_min hd1_pos hd2_pos
    positivity
  have hfix : (Function.fixedPoints T ∩ Function.fixedPoints U).Nonempty := ⟨z, hz⟩
  refine ⟨⟨z, by rwa [fixedPoints_comp_eq_inter hT hU hlam.1 hmu.1 hprod hfix]⟩,
    ⟨z, Metric.mem_closedBall_self hr.le⟩, hconst_pos, fun x hx ↦ ?_⟩
  rw [fixedPoints_comp_eq_inter hT hU hlam.1 hmu.1 hprod hfix]
  by_cases hxf : x ∈ Function.fixedPoints T ∩ Function.fixedPoints U
  · rw [Metric.infDist_zero_of_mem hxf, mul_zero]; exact norm_nonneg _
  · have hinf_pos : 0 < Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U) :=
      ((hT.isClosed_fixedPoints.inter hU.isClosed_fixedPoints).notMem_iff_infDist_pos hfix).mp hxf
    set d : ℝ := Metric.infDist x (Function.fixedPoints T ∩ Function.fixedPoints U)
    set m : ℝ := min d1 d2
    have hm_nonneg : 0 ≤ m := le_min hd1_pos.le hd2_pos.le
    have hT_ineq : m * Metric.infDist x (Function.fixedPoints T) ≤ ‖T x - x‖ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg).trans (hT_lr.2.2.2 x hx)
    have hU_ineq : d2 * Metric.infDist (T x) (Function.fixedPoints U) ≤ ‖U (T x) - T x‖ :=
      hU_lr.2.2.2 (T x) (hR_eq ▸ mem_closedBall_of_isRelaxedCutter hT hlam.1 hz.1 hr.le hx)
    have htri : Metric.infDist x (Function.fixedPoints U) ≤
        ‖T x - x‖ + Metric.infDist (T x) (Function.fixedPoints U) := by
      have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := T x)
        (s := Function.fixedPoints U)
      rw [dist_eq_norm, norm_sub_rev, add_comm] at h1
      exact h1
    have hU_sum : m * Metric.infDist x (Function.fixedPoints U) ≤
        ‖T x - x‖ + ‖U (T x) - T x‖ := by
      calc m * Metric.infDist x (Function.fixedPoints U)
          ≤ d2 * Metric.infDist x (Function.fixedPoints U) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) Metric.infDist_nonneg
        _ ≤ d2 * (‖T x - x‖ + Metric.infDist (T x) (Function.fixedPoints U)) :=
            mul_le_mul_of_nonneg_left htri hd2_pos.le
        _ = d2 * ‖T x - x‖ + d2 * Metric.infDist (T x) (Function.fixedPoints U) := by ring
        _ ≤ 1 * ‖T x - x‖ + ‖U (T x) - T x‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hd2_le (norm_nonneg _)) hU_ineq
        _ = ‖T x - x‖ + ‖U (T x) - T x‖ := by ring
    have hsum_sq : (1 / 2 : ℝ) * (m / kap * d) ^ 2 ≤ ‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2 := by
      have hpair_x := hpair.2.2.2.2.2.2.2 x hx
      have hd_le : m / kap * d ≤ max (m * Metric.infDist x (Function.fixedPoints T))
          (m * Metric.infDist x (Function.fixedPoints U)) := by
        rw [← mul_max_of_nonneg _ _ hm_nonneg, div_mul_eq_mul_div,
          div_le_iff₀' hkap_pos]
        calc m * d ≤ m * (kap * max (Metric.infDist x (Function.fixedPoints T))
              (Metric.infDist x (Function.fixedPoints U))) :=
              mul_le_mul_of_nonneg_left hpair_x hm_nonneg
          _ = kap * (m * max (Metric.infDist x (Function.fixedPoints T))
              (Metric.infDist x (Function.fixedPoints U))) := by ring
      have hmax_sq : (m / kap * d) ^ 2 ≤
          2 * (‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2) := by
        rcases le_max_iff.mp hd_le with hL | hR
        · have h1 : (m / kap * d) ^ 2 ≤ ‖T x - x‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hL.trans hT_ineq) 2
          nlinarith [sq_nonneg ‖T x - x‖, sq_nonneg ‖U (T x) - T x‖]
        · have h1 : (m / kap * d) ^ 2 ≤ (‖T x - x‖ + ‖U (T x) - T x‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hR.trans hU_sum) 2
          have h2 : (‖T x - x‖ + ‖U (T x) - T x‖) ^ 2 ≤
              2 * (‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2) := by
            nlinarith [sq_nonneg (‖T x - x‖ - ‖U (T x) - T x‖)]
          exact h1.trans h2
      linarith
    have hlb := rem_CRZ18_a_sum_sq hlam hmu hT hU hfix hxf
    have h2M_nonneg : 0 ≤ (2 - max lam mu) / (2 * max lam mu) :=
      div_nonneg (sub_nonneg.mpr (max_lt hlam.2 hmu.2).le) (by positivity)
    have hstep : (((2 - max lam mu) / max lam mu) * (m / (2 * kap)) ^ 2) * d ≤
        ((2 - max lam mu) / (2 * max lam mu)) *
          (‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2) / d := by
      rw [le_div_iff₀ hinf_pos]
      calc (((2 - max lam mu) / max lam mu) * (m / (2 * kap)) ^ 2) * d * d
          = ((2 - max lam mu) / (2 * max lam mu)) * ((1 / 2 : ℝ) * (m / kap * d) ^ 2) := by
            field_simp [hM_pos.ne', hkap_pos.ne']
        _ ≤ ((2 - max lam mu) / (2 * max lam mu)) *
              (‖T x - x‖ ^ 2 + ‖U (T x) - T x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq h2M_nonneg
    exact hstep.trans hlb

end MainTheorem

/-! ### Regularity for Projections (`cor:main3`) and Generalized Douglas–Rachford (`rem:GDRO`) -/

section ProjectionsAndGDRO

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proj_cutter_pair {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A)
    (hBc : IsClosed B) (hBv : Convex ℝ B) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hAB : (A ∩ B).Nonempty) :
    IsRelaxedCutter lam (krasnoselskiiAvg lam (Optimization.metricProj A)) ∧
      IsRelaxedCutter mu (krasnoselskiiAvg mu (Optimization.metricProj B)) ∧
      Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) = A ∧
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) = B := by
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  refine ⟨isRelaxedCutter_iff.mpr ⟨hlam.le, Optimization.metricProj A,
      isCutter_metricProj hAne hAc hAv, rfl⟩,
    isRelaxedCutter_iff.mpr ⟨hmu.le, Optimization.metricProj B,
      isCutter_metricProj hBne hBc hBv, rfl⟩, ?_, ?_⟩
  · rw [fixedPoints_krasnoselskiiAvg hlam.ne', fixedPoints_metricProj hAne hAc hAv]
  · rw [fixedPoints_krasnoselskiiAvg hmu.ne', fixedPoints_metricProj hBne hBc hBv]

/-- For closed convex `A, B` with `A ∩ B ≠ ∅` and `λ, μ > 0`, `λ μ < 4`, the operator
`(P_B)_μ ∘ (P_A)_λ` is weakly regular over `closedBall z r`. -/
theorem cor_main3_i {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A) (hBc : IsClosed B)
    (hBv : Convex ℝ B) {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hprod : lam * mu < 4)
    {z : H} (hz : z ∈ A ∩ B) (hr : 0 < r) :
    IsWeaklyRegularOver (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A)) (Metric.closedBall z r) := by
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hT_wr := (isWeaklyRegular_krasnoselskiiAvg_metricProj (C := A) hlam).isBoundedlyWeaklyRegular
    (Metric.closedBall z r) ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall
  have hR_pos : 0 < max r ((lam - 1) * r) := lt_of_lt_of_le hr (le_max_left _ _)
  have hU_wr := (isWeaklyRegular_krasnoselskiiAvg_metricProj (C := B) hmu).isBoundedlyWeaklyRegular
    (Metric.closedBall z (max r ((lam - 1) * r)))
    ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ Metric.isBounded_closedBall
  exact thm_main_i hT hU hlam hmu hprod hz' hr hT_wr hU_wr

/-- If `{A, B}` is regular over `closedBall z r`, then `(P_B)_μ ∘ (P_A)_λ` is regular over
`closedBall z r` whenever `λ, μ > 0` and `λ μ < 4`. -/
theorem cor_main3_ii {A B : Set H} {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) {z : H} (hz : z ∈ A ∩ B) (hr : 0 < r)
    (hpair : IsRegularSetPairOver A B (Metric.closedBall z r)) :
    IsRegularOver (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A)) (Metric.closedBall z r) := by
  rcases hpair with ⟨hAc, hAv, hBc, hBv, hAB, hS, hlim⟩
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hT_reg : IsRegularOver (krasnoselskiiAvg lam (Optimization.metricProj A))
      (Metric.closedBall z r) :=
    IsRegularOver.mono ⟨z, Metric.mem_closedBall_self hr.le⟩ (Set.subset_univ _)
      (isLinearlyRegular_krasnoselskiiAvg_metricProj hlam ⟨z, hz.1⟩ hAc hAv).isRegular
  have hR_pos : 0 < max r ((lam - 1) * r) := lt_of_lt_of_le hr (le_max_left _ _)
  have hU_reg : IsRegularOver (krasnoselskiiAvg mu (Optimization.metricProj B))
      (Metric.closedBall z (max r ((lam - 1) * r))) :=
    IsRegularOver.mono ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ (Set.subset_univ _)
      (isLinearlyRegular_krasnoselskiiAvg_metricProj hmu ⟨z, hz.2⟩ hBc hBv).isRegular
  have hpair' : IsRegularSetPairOver
      (Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)))
      (Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)))
      (Metric.closedBall z r) := by
    rw [hfixA, hfixB]
    exact ⟨hAc, hAv, hBc, hBv, hAB, hS, hlim⟩
  exact thm_main_ii hT hU hlam hmu hprod hz' hr hT_reg hU_reg hpair'

/-- Counterexample on `ℝ²` showing that the relaxed-projection linear-regularity modulus
`thmMainDelta` vanishes when `λ = μ ∈ (0, 2)`: for orthogonal lines `A = ℝ(1, 0)` and
`B = ℝ(0, 1)` with `λ = μ = 1` and `κ = 2`, all hypotheses hold while
`thmMainDelta 1 1 1 1 2 = 0`. -/
theorem cor_main3_iii_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} : Set H)
    let B : Set H := (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]} : Set H)
    A ≠ B ∧ IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (0 : H) ∈ A ∩ B ∧
      IsLinearlyRegularSetPairOver 2 A B (Metric.closedBall (0 : H) 1) ∧
      thmMainDelta 1 1 1 1 2 = 0 ∧
      ¬ IsLinearlyRegularOver (thmMainDelta 1 1 1 1 2)
          (krasnoselskiiAvg 1 (Optimization.metricProj B) ∘
            krasnoselskiiAvg 1 (Optimization.metricProj A))
          (Metric.closedBall (0 : H) 1) := by
  intro H A B
  obtain ⟨hAB_ne, hAc, hAv, hBc, hBv, hinter, hpair, hδ0⟩ := orthoLines_counterexample_setup
  refine ⟨hAB_ne, hAc, hAv, hBc, hBv, by rw [hinter]; rfl, hpair, hδ0, fun h ↦ ?_⟩
  rw [hδ0] at h
  exact lt_irrefl (0 : ℝ) h.2.2.1

private lemma cor_main3_iii_of_min_gt_one {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A)
    (hBc : IsClosed B) (hBv : Convex ℝ B) {lam mu r kap : ℝ} (hlam : 1 < lam) (hmu : 1 < mu)
    (hprod : lam * mu < 4) {z : H} (hz : z ∈ A ∩ B) (hr : 0 < r)
    (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDeltaStar lam mu lam mu kap)
      (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A))
      (Metric.closedBall z r) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hmu0 : 0 < mu := zero_lt_one.trans hmu
  have hkap_pos : 0 < kap := hpair.2.2.2.2.2.2.1
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam0 hmu0 ⟨z, hz⟩
  set T := krasnoselskiiAvg lam (Optimization.metricProj A)
  set U := krasnoselskiiAvg mu (Optimization.metricProj B)
  have hfix_comp : Function.fixedPoints (U ∘ T) = A ∩ B := by
    rw [fixedPoints_comp_eq_inter hT hU hlam0 hmu0 hprod (by rw [hfixA, hfixB]; exact ⟨z, hz⟩),
      hfixA, hfixB]
  set δ := thmMainDeltaStar lam mu lam mu kap
  have hδ_pos : 0 < δ := thmMainDeltaStar_pos hlam0 hmu0 hprod hlam0 hmu0 hkap_pos
  refine ⟨⟨z, by rw [hfix_comp]; exact hz⟩, ⟨z, Metric.mem_closedBall_self hr.le⟩, hδ_pos,
    fun x hx ↦ ?_⟩
  rw [hfix_comp]
  by_cases hxAB : x ∈ A ∩ B
  · rw [Metric.infDist_zero_of_mem hxAB, mul_zero]; exact norm_nonneg _
  · set dAB : ℝ := Metric.infDist x (A ∩ B)
    have hdAB_pos : 0 < dAB := ((hAc.inter hBc).notMem_iff_infDist_pos ⟨z, hz⟩).mp hxAB
    have hkap_ge : 1 ≤ kap := by
      have hdA_le : Metric.infDist x A ≤ dAB := Metric.infDist_le_infDist_of_subset
        Set.inter_subset_left ⟨z, hz⟩
      have hdB_le : Metric.infDist x B ≤ dAB := Metric.infDist_le_infDist_of_subset
        Set.inter_subset_right ⟨z, hz⟩
      have hmax_le : max (Metric.infDist x A) (Metric.infDist x B) ≤ dAB :=
        max_le hdA_le hdB_le
      have hpair_x := hpair.2.2.2.2.2.2.2 x hx
      nlinarith [hpair_x, hmax_le]
    set m : ℝ := min lam mu
    have hm_gt : 1 < m := lt_min hlam hmu
    have hm_lt : m < 2 := by
      by_contra h2
      push Not at h2
      have h2lam : 2 ≤ lam := h2.trans (min_le_left _ _)
      have h2mu : 2 ≤ mu := h2.trans (min_le_right _ _)
      nlinarith
    have hnu_pos : 0 < prodRelaxParam lam mu := prodRelaxParam_pos hlam0 hmu0 hprod
    have hbeta_pos : 0 < cutterBeta lam mu := cutterBeta_pos hlam0 hmu0 hprod
    set denom : ℝ := 1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)
    have hdenom_pos : 0 < denom := by positivity
    set cStar : ℝ := cutterAlphaStar lam mu * m / (2 * denom)
    have hδ_eq : δ = (cStar / kap) ^ 2 := by
      dsimp only [δ, cStar, denom, m]; rw [thmMainDeltaStar_apply]; field_simp
    have hcStar_sq_le : cStar ^ 2 ≤ 1 / 2 := by
      by_cases hmax : 2 ≤ max lam mu
      · have hnu_ge : 2 ≤ prodRelaxParam lam mu := by
          have hcases := lem_ni_cases hlam0 hmu0 hprod
          rcases lt_or_eq_of_le hmax with hlt | heq
          · exact (hcases.2.2 hlt).le
          · exact (hcases.2.1 heq.symm).ge
        have hsqrt_nu : Real.sqrt 2 ≤ Real.sqrt (prodRelaxParam lam mu) := Real.sqrt_le_sqrt hnu_ge
        have hα_le_beta : cutterAlphaStar lam mu ≤ cutterBeta lam mu := by
          rw [cutterAlphaStar_apply, ite_eq_left hmax, cutterAlpha_apply, cutterBeta_apply]
          have h1 := Real.sqrt_nonneg (lam⁻¹ - (prodRelaxParam lam mu)⁻¹)
          have h2 := Real.sqrt_nonneg (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · linarith [le_max_right (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹))
              (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹))]
          · linarith [le_max_left (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹))
              (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹))]
        have hc_le : cStar ≤ 1 / Real.sqrt 2 := by
          dsimp only [cStar]
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have h1 : cutterAlphaStar lam mu * m ≤ cutterBeta lam mu * 2 :=
            mul_le_mul hα_le_beta hm_lt.le (by positivity) hbeta_pos.le
          have h2 : cutterBeta lam mu * 2 * Real.sqrt 2 ≤
              2 * (1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu)) * 1 := by
            have : cutterBeta lam mu * Real.sqrt 2 ≤
                1 + cutterBeta lam mu * Real.sqrt (prodRelaxParam lam mu) := by
              have := mul_le_mul_of_nonneg_left hsqrt_nu hbeta_pos.le
              linarith
            nlinarith
          nlinarith [Real.sqrt_nonneg 2]
        have hα_pos := cutterAlphaStar_pos hlam0 hmu0 hprod
        have hpow := pow_le_pow_left₀ (by dsimp only [cStar]; positivity) hc_le 2
        simpa only [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hpow
      · have hmax_lt : max lam mu < 2 := lt_of_not_ge hmax
        have hnu_lt : prodRelaxParam lam mu < 2 := (lem_ni_cases hlam0 hmu0 hprod).1 hmax_lt
        have hc1_sq : (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 =
            lam⁻¹ - (prodRelaxParam lam mu)⁻¹ :=
          Real.sq_sqrt (inv_sub_inv_prodRelaxParam_nonneg_left hlam0 hmu0 hprod)
        have hc2_sq : (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 =
            mu⁻¹ - (prodRelaxParam lam mu)⁻¹ :=
          Real.sq_sqrt (inv_sub_inv_prodRelaxParam_nonneg_right hlam0 hmu0 hprod)
        have hcross_sq : (2 * Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) *
            Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 =
            (2 / prodRelaxParam lam mu - 1) ^ 2 := by
          calc (2 * Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) *
                Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2
              = 4 * (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 *
                  (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 := by ring
            _ = 4 * (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) * (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) := by
                rw [hc1_sq, hc2_sq]
            _ = (1 - 2 / prodRelaxParam lam mu) ^ 2 := lem_ni_eq2 hlam0 hmu0 hprod
            _ = (2 / prodRelaxParam lam mu - 1) ^ 2 := by ring
        have hcross_nonneg : 0 ≤ 2 / prodRelaxParam lam mu - 1 := by
          have : 1 < 2 / prodRelaxParam lam mu := (one_lt_div hnu_pos).mpr hnu_lt
          linarith
        have hcross : 2 * Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) *
            Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) = 2 / prodRelaxParam lam mu - 1 :=
          (sq_eq_sq₀ (by positivity) hcross_nonneg).mp hcross_sq
        have hα_sq : cutterAlphaStar lam mu ^ 2 = lam⁻¹ + mu⁻¹ - 1 := by
          rw [cutterAlphaStar_apply, ite_eq_right hmax]
          calc (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) +
                  Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2
              = (Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 +
                  (Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹)) ^ 2 +
                  2 * Real.sqrt (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) *
                    Real.sqrt (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) := by ring
            _ = (lam⁻¹ - (prodRelaxParam lam mu)⁻¹) + (mu⁻¹ - (prodRelaxParam lam mu)⁻¹) +
                  (2 / prodRelaxParam lam mu - 1) := by rw [hc1_sq, hc2_sq, hcross]
            _ = lam⁻¹ + mu⁻¹ - 1 := by ring
        have hm_pos : 0 < m := zero_lt_one.trans hm_gt
        have hnum_sq : (cutterAlphaStar lam mu * m / 2) ^ 2 ≤ 1 / 4 := by
          have hinv_sum : lam⁻¹ + mu⁻¹ ≤ 2 * m⁻¹ := by
            linarith [inv_anti₀ hm_pos (min_le_left lam mu), inv_anti₀ hm_pos (min_le_right lam mu)]
          calc (cutterAlphaStar lam mu * m / 2) ^ 2
              = cutterAlphaStar lam mu ^ 2 * m ^ 2 / 4 := by ring
            _ = (lam⁻¹ + mu⁻¹ - 1) * m ^ 2 / 4 := by rw [hα_sq]
            _ ≤ (2 * m⁻¹ - 1) * m ^ 2 / 4 := by gcongr
            _ = m * (2 - m) / 4 := by field_simp [hm_pos.ne']
            _ ≤ 1 / 4 := by nlinarith [sq_nonneg (m - 1)]
        have hdenom_ge : 1 ≤ denom := by
          dsimp only [denom]
          linarith [mul_nonneg hbeta_pos.le (Real.sqrt_nonneg (prodRelaxParam lam mu))]
        have hc_le_half : cStar ^ 2 ≤ (cutterAlphaStar lam mu * m / 2) ^ 2 := by
          dsimp only [cStar]
          rw [div_mul_eq_div_div, div_pow]
          exact div_le_self (sq_nonneg _) (by nlinarith)
        linarith
    have hkapδ : kap * δ ≤ 1 / 2 := by
      rw [hδ_eq, div_pow, mul_div_assoc', div_le_iff₀ (by positivity : 0 < kap ^ 2)]
      calc kap * cStar ^ 2 ≤ kap * (1 / 2) := mul_le_mul_of_nonneg_left hcStar_sq_le (by positivity)
        _ ≤ 1 / 2 * kap ^ 2 := by nlinarith
    by_contra hlt
    push Not at hlt
    set a := T x - x
    set b := U (T x) - T x
    set c := U (T x) - x
    change ‖c‖ < δ * dAB at hlt
    have hxf_not : x ∉ Function.fixedPoints T ∩ Function.fixedPoints U := by
      rwa [hfixA, hfixB]
    have hlb := lem_LB2_uncond hT hU hlam0 hmu0 hprod (by rw [hfixA, hfixB]; exact ⟨z, hz⟩) hxf_not
    rw [hfixA, hfixB] at hlb
    have ha_lt : ‖a‖ < (m / (2 * kap)) * dAB := by
      by_contra ha_ge
      push Not at ha_ge
      have ha_sq : ((m / (2 * kap)) * dAB) ^ 2 ≤ max (‖a‖ ^ 2) (‖b‖ ^ 2) :=
        (pow_le_pow_left₀ (by positivity) ha_ge 2).trans (le_max_left _ _)
      have hδ_le : δ * dAB ≤ ‖c‖ := by
        have hδ_mul : δ * dAB =
            (cutterAlphaStar lam mu / denom) ^ 2 * ((m / (2 * kap)) * dAB) ^ 2 / dAB := by
          dsimp only [δ]
          rw [thmMainDeltaStar_apply]
          dsimp only [m, denom]
          field_simp [hdAB_pos.ne', hdenom_pos.ne', hkap_pos.ne']
        rw [hδ_mul]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)) hdAB_pos.le).trans hlb
      linarith
    have hdA_lt : Metric.infDist x A < dAB / kap := by
      have ha_norm : ‖a‖ = lam * Metric.infDist x A := by
        dsimp only [a, T]
        rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hlam0.le, norm_sub_rev,
          norm_sub_metricProj_eq_infDist ⟨z, hz.1⟩ hAc hAv x]
      have hm_le : m ≤ lam := min_le_left lam mu
      have h1 : m * Metric.infDist x A ≤ ‖a‖ := by
        rw [ha_norm]; exact mul_le_mul_of_nonneg_right hm_le Metric.infDist_nonneg
      have h2 : m * Metric.infDist x A < m * (dAB / (2 * kap)) := by
        calc m * Metric.infDist x A ≤ ‖a‖ := h1
          _ < (m / (2 * kap)) * dAB := ha_lt
          _ = m * (dAB / (2 * kap)) := by ring
      have h3 : Metric.infDist x A < dAB / (2 * kap) :=
        lt_of_mul_lt_mul_left h2 (zero_lt_one.trans hm_gt).le
      have h4 : dAB / (2 * kap) < dAB / kap :=
        div_lt_div_of_pos_left hdAB_pos hkap_pos (by linarith)
      exact h3.trans h4
    have hdB_lt : Metric.infDist x B < dAB / kap := by
      have hPB : Optimization.metricProj B (T x) - x =
          (1 - mu⁻¹) • a + mu⁻¹ • c := by
        have hU_sub : U (T x) - T x = mu • (Optimization.metricProj B (T x) - T x) := by
          dsimp only [U]; rw [krasnoselskiiAvg_sub_self]
        have hPB_sub : Optimization.metricProj B (T x) - T x = mu⁻¹ • (U (T x) - T x) := by
          rw [hU_sub, smul_smul, inv_mul_cancel₀ hmu0.ne', one_smul]
        calc Optimization.metricProj B (T x) - x
            = (T x - x) + (Optimization.metricProj B (T x) - T x) := by abel
          _ = a + mu⁻¹ • (c - a) := by
              rw [hPB_sub]; congr 2; dsimp only [a, c]; abel
          _ = (1 - mu⁻¹) • a + mu⁻¹ • c := by module
      have h1mu : 0 < 1 - mu⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hmu)
      have hdB_le : Metric.infDist x B ≤ (1 - mu⁻¹) * ‖a‖ + mu⁻¹ * ‖c‖ := by
        calc Metric.infDist x B ≤ dist x (Optimization.metricProj B (T x)) :=
              Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem ⟨z, hz.2⟩ hBc hBv (T x))
          _ = ‖Optimization.metricProj B (T x) - x‖ := by rw [dist_eq_norm, norm_sub_rev]
          _ = ‖(1 - mu⁻¹) • a + mu⁻¹ • c‖ := by rw [hPB]
          _ ≤ ‖(1 - mu⁻¹) • a‖ + ‖mu⁻¹ • c‖ := norm_add_le _ _
          _ = (1 - mu⁻¹) * ‖a‖ + mu⁻¹ * ‖c‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mu.le,
                Real.norm_of_nonneg (inv_nonneg.mpr hmu0.le)]
      have hbd_strict : (1 - mu⁻¹) * ‖a‖ + mu⁻¹ * ‖c‖ <
          ((1 - mu⁻¹) * (m / (2 * kap)) + mu⁻¹ * δ) * dAB := by
        have h1 := mul_lt_mul_of_pos_left ha_lt h1mu
        have h2 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hmu0)
        linarith
      have hcoef_lt : (1 - mu⁻¹) * (m / (2 * kap)) + mu⁻¹ * δ < kap⁻¹ := by
        rw [← mul_lt_mul_iff_right₀ hkap_pos, mul_add, mul_inv_cancel₀ hkap_pos.ne']
        have h1 : kap * ((1 - mu⁻¹) * (m / (2 * kap))) = (1 - mu⁻¹) * (m / 2) := by
          field_simp [hkap_pos.ne']
        have h2 : kap * (mu⁻¹ * δ) = mu⁻¹ * (kap * δ) := by ring
        rw [h1, h2]
        have h3 : (1 - mu⁻¹) * (m / 2) < (1 - mu⁻¹) * 1 :=
          mul_lt_mul_of_pos_left (by linarith) h1mu
        have h4 : mu⁻¹ * (kap * δ) ≤ mu⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hkapδ (inv_nonneg.mpr hmu0.le)
        linarith [inv_pos.mpr hmu0]
      calc Metric.infDist x B < ((1 - mu⁻¹) * (m / (2 * kap)) + mu⁻¹ * δ) * dAB :=
            hdB_le.trans_lt hbd_strict
        _ < kap⁻¹ * dAB := mul_lt_mul_of_pos_right hcoef_lt hdAB_pos
        _ = dAB / kap := by rw [div_eq_inv_mul]
    have hmax_lt : max (Metric.infDist x A) (Metric.infDist x B) < dAB / kap :=
      max_lt hdA_lt hdB_lt
    have hpair_x := hpair.2.2.2.2.2.2.2 x hx
    have hcontra : dAB < dAB := calc
      dAB ≤ kap * max (Metric.infDist x A) (Metric.infDist x B) := hpair_x
      _ < kap * (dAB / kap) := mul_lt_mul_of_pos_left hmax_lt hkap_pos
      _ = dAB := mul_div_cancel₀ dAB hkap_pos.ne'
    exact lt_irrefl dAB hcontra

/-- Unconditional linear regularity for `(P_B)_μ ∘ (P_A)_λ` (valid without `λ ≠ μ` and for all
`λ, μ > 0` with `λ μ < 4`, including `min{λ, μ} > 1`): `(P_B)_μ ∘ (P_A)_λ` is
`thmMainDeltaStar λ μ λ μ κ`-linearly regular over `closedBall z r`. -/
theorem cor_main3_iii_uncond {A B : Set H} {lam mu r kap : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) {z : H} (hz : z ∈ A ∩ B) (hr : 0 < r)
    (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDeltaStar lam mu lam mu kap)
      (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A))
      (Metric.closedBall z r) := by
  have hAc := hpair.1
  have hAv := hpair.2.1
  have hBc := hpair.2.2.1
  have hBv := hpair.2.2.2.1
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam hmu ⟨z, hz⟩
  have hz' : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)) ∩
      Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)) := by
    rw [hfixA, hfixB]; exact hz
  have hpair' : IsLinearlyRegularSetPairOver kap
      (Function.fixedPoints (krasnoselskiiAvg lam (Optimization.metricProj A)))
      (Function.fixedPoints (krasnoselskiiAvg mu (Optimization.metricProj B)))
      (Metric.closedBall z r) := by
    rwa [hfixA, hfixB]
  have hR_pos : 0 < max r ((lam - 1) * r) := lt_of_lt_of_le hr (le_max_left _ _)
  have hT_lr_full := isLinearlyRegular_krasnoselskiiAvg_metricProj hlam ⟨z, hz.1⟩ hAc hAv
  have hU_lr_full := isLinearlyRegular_krasnoselskiiAvg_metricProj hmu ⟨z, hz.2⟩ hBc hBv
  by_cases hm : min lam mu ≤ 1
  · have hmin_eq : min lam mu = min (min lam 1) (min mu 1) := by
      simp only [min_def] at hm ⊢
      split_ifs at hm <;> split_ifs <;> linarith
    have hdelta_eq : thmMainDeltaStar lam mu lam mu kap =
        thmMainDeltaStar lam mu (min lam 1) (min mu 1) kap := by
      rw [thmMainDeltaStar_apply, thmMainDeltaStar_apply, hmin_eq]
    rw [hdelta_eq]
    have hT_lr : IsLinearlyRegularOver (min lam 1)
        (krasnoselskiiAvg lam (Optimization.metricProj A)) (Metric.closedBall z r) := by
      have h1 := IsLinearlyRegularOver.mono ⟨z, Metric.mem_closedBall_self hr.le⟩
        (Set.subset_univ _) hT_lr_full
      refine ⟨h1.1, h1.2.1, lt_min hlam zero_lt_one, fun x hx ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg).trans
        (h1.2.2.2 x hx)
    have hU_lr : IsLinearlyRegularOver (min mu 1)
        (krasnoselskiiAvg mu (Optimization.metricProj B))
        (Metric.closedBall z (max r ((lam - 1) * r))) := by
      have h1 := IsLinearlyRegularOver.mono ⟨z, Metric.mem_closedBall_self hR_pos.le⟩
        (Set.subset_univ _) hU_lr_full
      refine ⟨h1.1, h1.2.1, lt_min hmu zero_lt_one, fun x hx ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg).trans
        (h1.2.2.2 x hx)
    exact thm_main_iii_uncond hT hU hlam hmu hprod hz' hr (min_le_right _ _)
      hT_lr hU_lr hpair'
  · have hm_gt := lt_of_not_ge hm
    exact cor_main3_iii_of_min_gt_one hAc hAv hBc hBv (hm_gt.trans_le (min_le_left _ _))
      (hm_gt.trans_le (min_le_right _ _)) hprod hz hr hpair

/-- Under `λ ≠ μ`, `(P_B)_μ ∘ (P_A)_λ` is `thmMainDelta λ μ λ μ κ`-linearly regular over
`closedBall z r`. -/
theorem cor_main3_iii {A B : Set H} {lam mu r kap : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hne : lam ≠ mu) {z : H} (hz : z ∈ A ∩ B) (hr : 0 < r)
    (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDelta lam mu lam mu kap)
      (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A))
      (Metric.closedBall z r) := by
  have huc := cor_main3_iii_uncond hlam hmu hprod hz hr hpair
  have hkap_pos : 0 < kap := hpair.2.2.2.2.2.2.1
  have hpos := thmMainDelta_pos hlam hmu hprod hne hlam hmu hkap_pos
  have hle := thmMainDelta_le_thmMainDeltaStar lam mu lam mu kap hlam.le hmu.le hkap_pos
  refine ⟨huc.1, huc.2.1, hpos, fun x hx ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hle Metric.infDist_nonneg).trans (huc.2.2.2 x hx)

/-- When `max {λ, μ} ≥ 2` and `λ μ < 4`, `λ ≠ μ` follows automatically, so `(P_B)_μ ∘ (P_A)_λ` is
`thmMainDelta λ μ λ μ κ`-linearly regular over `closedBall z r`. -/
theorem cor_main3_iii_of_two_le_max {A B : Set H} {lam mu r kap : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hprod : lam * mu < 4) (hmax : 2 ≤ max lam mu) {z : H} (hz : z ∈ A ∩ B)
    (hr : 0 < r) (hpair : IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z r)) :
    IsLinearlyRegularOver (thmMainDelta lam mu lam mu kap)
      (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A))
      (Metric.closedBall z r) := by
  have hne : lam ≠ mu := fun heq ↦ by
    subst heq; rw [max_self] at hmax; nlinarith
  exact cor_main3_iii hlam hmu hprod hne hz hr hpair

/-- Counterexample on `ℝ²` showing that the literal expression
`(1 - ᾱ) I + ᾱ ((P_B)_μ (P_A)_λ - I)` fails to fix `z = (1, 1) ∈ A ∩ B` for the distinct
orthogonal affine lines `A = {x | x₂ = 1}` and `B = {x | x₁ = 1}` at `λ = μ = 2`, `ᾱ = 1/2`,
whereas the intended Douglas–Rachford operator `krasnoselskiiAvg (1/2) ((P_B)_2 ∘ (P_A)_2)` fixes
`z`. -/
theorem rem_GDRO_typo_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : Set H := {x : H | ⟪WithLp.toLp 2 ![(0 : ℝ), 1], x⟫_ℝ = 1}
    let B : Set H := {x : H | ⟪WithLp.toLp 2 ![(1 : ℝ), 0], x⟫_ℝ = 1}
    let z : H := WithLp.toLp 2 ![(1 : ℝ), 1]
    let T : H → H := krasnoselskiiAvg 2 (Optimization.metricProj A)
    let U : H → H := krasnoselskiiAvg 2 (Optimization.metricProj B)
    let Vtypo : H → H := fun x ↦ (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • (U (T x) - x)
    let Vintended : H → H := krasnoselskiiAvg (1 / 2 : ℝ) (U ∘ T)
    A ≠ B ∧ IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ z ∈ A ∩ B ∧
      Vtypo z = (1 / 2 : ℝ) • z ∧ Vtypo z ≠ z ∧ Vintended z = z := by
  intro H A B z T U Vtypo Vintended
  have hAc : IsClosed A := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hBc : IsClosed B := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hAv : Convex ℝ A := by
    intro x hx y hy a b _ _ hab
    change ⟪WithLp.toLp 2 ![(0 : ℝ), 1], a • x + b • y⟫_ℝ = 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]; linarith
  have hBv : Convex ℝ B := by
    intro x hx y hy a b _ _ hab
    change ⟪WithLp.toLp 2 ![(1 : ℝ), 0], a • x + b • y⟫_ℝ = 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]; linarith
  have hzA : z ∈ A := by
    change ⟪WithLp.toLp 2 ![(0 : ℝ), 1], z⟫_ℝ = 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [z]
  have hzB : z ∈ B := by
    change ⟪WithLp.toLp 2 ![(1 : ℝ), 0], z⟫_ℝ = 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [z]
  have hAB_ne : A ≠ B := by
    intro hAB
    have hwA : WithLp.toLp 2 ![(2 : ℝ), 1] ∈ A := by
      change ⟪WithLp.toLp 2 ![(0 : ℝ), 1], WithLp.toLp 2 ![(2 : ℝ), 1]⟫_ℝ = 1
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    have hwB : WithLp.toLp 2 ![(2 : ℝ), 1] ∈ B := hAB ▸ hwA
    change ⟪WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(2 : ℝ), 1]⟫_ℝ = 1 at hwB
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hwB
    norm_num at hwB
  have hPAz : Optimization.metricProj A z = z :=
    (Optimization.metricProj_eq_self_iff ⟨z, hzA⟩ hAc hAv).mpr hzA
  have hPBz : Optimization.metricProj B z = z :=
    (Optimization.metricProj_eq_self_iff ⟨z, hzB⟩ hBc hBv).mpr hzB
  have hTz : T z = z := by
    dsimp only [T]; rw [krasnoselskiiAvg_apply, hPAz]; module
  have hUz : U z = z := by
    dsimp only [U]; rw [krasnoselskiiAvg_apply, hPBz]; module
  have hVz_eq : Vtypo z = (1 / 2 : ℝ) • z := by
    dsimp only [Vtypo]; rw [hTz, hUz, sub_self, smul_zero, add_zero]
    norm_num
  have hVz_ne : Vtypo z ≠ z := by
    rw [hVz_eq]; intro heq
    have h0 := congrArg (fun w : H ↦ w.ofLp 0) heq
    simp [H, z] at h0
  have hVint : Vintended z = z := by
    dsimp only [Vintended]; rw [krasnoselskiiAvg_apply, Function.comp_apply, hTz, hUz]; module
  exact ⟨hAB_ne, hAc, hAv, hBc, hBv, ⟨hzA, hzB⟩, hVz_eq, hVz_ne, hVint⟩

/-- For `V = krasnoselskiiAvg ᾱ ((P_B)_μ ∘ (P_A)_λ)` with `ᾱ > 0`, `λ, μ > 0`, and `λ μ < 4`,
all three regularity notions on `S` for `V` are equivalent to those for `(P_B)_μ ∘ (P_A)_λ`. -/
theorem rem_GDRO_a_iff {A B S : Set H} {lam mu barAlpha δ : ℝ} (hAc : IsClosed A)
    (hAv : Convex ℝ A) (hBc : IsClosed B) (hBv : Convex ℝ B) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hAB : (A ∩ B).Nonempty) (hba : 0 < barAlpha) :
    let P := krasnoselskiiAvg mu (Optimization.metricProj B) ∘
      krasnoselskiiAvg lam (Optimization.metricProj A)
    let V := krasnoselskiiAvg barAlpha P
    Function.fixedPoints V = A ∩ B ∧
      (IsWeaklyRegularOver V S ↔ IsWeaklyRegularOver P S) ∧
      (IsRegularOver V S ↔ IsRegularOver P S) ∧
      (IsLinearlyRegularOver (barAlpha * δ) V S ↔ IsLinearlyRegularOver δ P S) := by
  intro P V
  obtain ⟨hT, hU, hfixA, hfixB⟩ := proj_cutter_pair hAc hAv hBc hBv hlam hmu hAB
  have hfixV : Function.fixedPoints V = A ∩ B := by
    dsimp only [V]
    rw [fixedPoints_krasnoselskiiAvg hba.ne',
      fixedPoints_comp_eq_inter hT hU hlam hmu hprod (by rw [hfixA, hfixB]; exact hAB),
      hfixA, hfixB]
  exact ⟨hfixV, isWeaklyRegularOver_krasnoselskiiAvg_iff hba.ne',
    isRegularOver_krasnoselskiiAvg_iff hba.ne',
    isLinearlyRegularOver_krasnoselskiiAvg_iff hba⟩

/-- Weak, norm, and linear regularity of the generalized Douglas–Rachford operator
`V = krasnoselskiiAvg ᾱ ((P_B)_μ ∘ (P_A)_λ)` over `closedBall z r` for `ᾱ > 0` and `λ μ < 4`. -/
theorem rem_GDRO_a_cor {A B : Set H} {lam mu barAlpha r : ℝ} (hAc : IsClosed A)
    (hAv : Convex ℝ A) (hBc : IsClosed B) (hBv : Convex ℝ B) (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hba : 0 < barAlpha) {z : H} (hz : z ∈ A ∩ B) (hr : 0 < r) :
    let V := krasnoselskiiAvg barAlpha
      (krasnoselskiiAvg mu (Optimization.metricProj B) ∘
        krasnoselskiiAvg lam (Optimization.metricProj A))
    IsWeaklyRegularOver V (Metric.closedBall z r) ∧
      (IsRegularSetPairOver A B (Metric.closedBall z r) →
        IsRegularOver V (Metric.closedBall z r)) ∧
      (∀ kap : ℝ, IsLinearlyRegularSetPairOver kap A B (Metric.closedBall z r) →
        IsLinearlyRegularOver (barAlpha * thmMainDeltaStar lam mu lam mu kap) V
          (Metric.closedBall z r)) := by
  intro V
  have heq := rem_GDRO_a_iff (S := Metric.closedBall z r) hAc hAv hBc hBv hlam hmu hprod ⟨z, hz⟩
    hba (δ := 1)
  refine ⟨heq.2.1.mpr (cor_main3_i hAc hAv hBc hBv hlam hmu hprod hz hr),
    fun hpair ↦ heq.2.2.1.mpr (cor_main3_ii hlam hmu hprod hz hr hpair),
    fun kap hpair ↦ ?_⟩
  have hlin := rem_GDRO_a_iff (S := Metric.closedBall z r) hAc hAv hBc hBv hlam hmu hprod ⟨z, hz⟩
    hba (δ := thmMainDeltaStar lam mu lam mu kap)
  exact hlin.2.2.2.mpr (cor_main3_iii_uncond hlam hmu hprod hz hr hpair)

/-- When `λ = μ = 2`, `(P_B)_2 ∘ (P_A)_2` and the Douglas–Rachford operator `V` need not have
fixed-point set equal to `A ∩ B`: for `A = B = {0} ⊂ ℝ`, `V = id` and `Fix(V) = ℝ ≠ {0}`. -/
theorem rem_GDRO_b_counterexample :
    let A : Set ℝ := {(0 : ℝ)}
    let B : Set ℝ := {(0 : ℝ)}
    let P := krasnoselskiiAvg 2 (Optimization.metricProj B) ∘
      krasnoselskiiAvg 2 (Optimization.metricProj A)
    let V := krasnoselskiiAvg (1 / 2 : ℝ) P
    A ∩ B = {(0 : ℝ)} ∧ Function.fixedPoints P = Set.univ ∧
      Function.fixedPoints V = Set.univ := by
  intro A B P V
  have hproj (x : ℝ) : Optimization.metricProj {(0 : ℝ)} x = 0 :=
    Optimization.metricProj_mem (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0) x
  have hP (x : ℝ) : P x = x := by
    dsimp only [P]; rw [Function.comp_apply, krasnoselskiiAvg_apply, hproj,
      krasnoselskiiAvg_apply, hproj]; ring
  have hV (x : ℝ) : V x = x := by
    dsimp only [V]; rw [krasnoselskiiAvg_apply, hP]; ring
  refine ⟨inter_self _, ?_, ?_⟩
  · ext x; simp [Function.IsFixedPt, hP]
  · ext x; simp [Function.IsFixedPt, hV]

end ProjectionsAndGDRO

end Papers.arxiv_2502_06642
