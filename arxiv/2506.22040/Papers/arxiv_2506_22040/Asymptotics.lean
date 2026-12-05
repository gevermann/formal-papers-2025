/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Jakimiuk, Colin Tang, Tomasz Tkocz,
   "Khinchin inequalities for uniforms on spheres with a deficit", arXiv:2506.22040,
   https://arxiv.org/abs/2506.22040, DOI: https://doi.org/10.1007/s00209-026-04016-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_22040.DeficitDefs
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Chi.Basic

/-!
# High-Dimensional Asymptotics and Low-Dimensional Witnesses

This module establishes the high-dimensional asymptotic scaling $c_{p,d} = \Theta_p(1/d)$ for
fixed $p > 2$, the exact Gamma moment identity and $O_p(1/d)$ scaling for
$\mathbb{E}\|Z\|^p - 1$, and the $\chi^2(d)$ distribution and density of $d \|Z\|^2$ as
$d \to \infty$, together with explicit exact evaluations of $D_4(1, 0)$ and $D_2(1, 0)$ on
$\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2506_22040.sphericalMainDeficitConst_bounds_inv_dim`,
  `Papers.arxiv_2506_22040.sphericalMainDeficitConst_eq_theta_inv_dim`: explicit $1/d$ lower and
  upper bounds and $\Theta_p(1/d)$ scaling of $c_{p,d}$ for fixed $p > 2$.
* `Papers.arxiv_2506_22040.exists_bound_integral_rpow_norm_isotropicSphereGaussian_sub_one`,
  `Papers.arxiv_2506_22040.integral_rpow_norm_isotropicSphereGaussian_sub_one_isBigO`,
  `Papers.arxiv_2506_22040.integral_rpow_norm_isotropicSphereGaussian_sub_one_eq_gamma`:
  $O_p(1/d)$ upper bound, asymptotic scaling, and exact Gamma formula for
  $\mathbb{E}\|Z\|^p - 1$.
* `Papers.arxiv_2506_22040.map_dim_mul_norm_sq_isotropicSphereGaussian`,
  `Papers.arxiv_2506_22040.hasLaw_dim_mul_norm_sq_isotropicSphereGaussian`,
  `Papers.arxiv_2506_22040.chiSquaredMeasure_dim_eq_withDensity_and_pdf`: $\chi^2(d)$ law of
  $d \|Z\|^2$ for $Z \sim \mathcal{N}(0, d^{-1} I_E)$ and its density
  $\frac{1}{2^{d/2}\Gamma(d/2)} x^{d/2-1} e^{-x/2}$ on $(0, +\infty)$.
* `Papers.arxiv_2506_22040.sphericalGaussianDeficit_four_fin_two`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_four_fin_two_pos`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_two_fin_two`: explicit witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Corresponds to `khinchin-spheres-stab.tex` (`arXiv:2506.22040`):
* Remark following `\label{thm:main}` —
  `Papers.arxiv_2506_22040.sphericalMainDeficitConst_bounds_inv_dim`,
  `Papers.arxiv_2506_22040.sphericalMainDeficitConst_eq_theta_inv_dim`,
  `Papers.arxiv_2506_22040.exists_bound_integral_rpow_norm_isotropicSphereGaussian_sub_one`,
  `Papers.arxiv_2506_22040.integral_rpow_norm_isotropicSphereGaussian_sub_one_isBigO`,
  `Papers.arxiv_2506_22040.integral_rpow_norm_isotropicSphereGaussian_sub_one_eq_gamma`,
  `Papers.arxiv_2506_22040.map_dim_mul_norm_sq_isotropicSphereGaussian`,
  `Papers.arxiv_2506_22040.hasLaw_dim_mul_norm_sq_isotropicSphereGaussian`,
  `Papers.arxiv_2506_22040.chiSquaredMeasure_dim_eq_withDensity_and_pdf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_22040

/-! ### 4. High-Dimensional Asymptotics -/

section Asymptotics

/-- Explicit dimension-independent lower and upper $1/d$ bounds for `sphericalMainDeficitConst p d`
valid for all $d \ge 2$ and fixed $p > 2$. -/
theorem sphericalMainDeficitConst_bounds_inv_dim {p : ℝ} (hp : 2 < p) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ d : ℕ, 2 ≤ d →
      c₁ / (d : ℝ) ≤ sphericalMainDeficitConst p d ∧
        sphericalMainDeficitConst p d ≤ c₂ / (d : ℝ) := by
  set α : ℝ := if p ≤ 4 then 3 * p * (p - 2) else 1
  have hα : 0 < α := by
    dsimp [α]
    split_ifs
    · positivity
    · exact one_pos
  set m : ℝ := min ((p - 2) / 2) 1
  have hm : 0 < m := lt_min (by linarith) one_pos
  refine ⟨α * m / 48, by positivity, α * p ^ 2 / 24, by positivity, fun d hd ↦ ?_⟩
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hdef : sphericalMainDeficitConst p d =
      ((p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))) * α :=
    sphericalMainDeficitConst_def p d
  rw [hdef]
  have hmd : m * (d : ℝ) ≤ p + (d : ℝ) - 4 := by
    rcases le_or_gt p 4 with hp4 | hp4
    · have h1 : m ≤ (p - 2) / 2 := min_le_left _ _
      have h2 : ((p - 2) / 2) * (d : ℝ) ≤ p + (d : ℝ) - 4 := by nlinarith
      exact (mul_le_mul_of_nonneg_right h1 hd_pos.le).trans h2
    · have h1 : m ≤ 1 := min_le_right _ _
      have h2 : (1 : ℝ) * (d : ℝ) ≤ p + (d : ℝ) - 4 := by linarith
      exact (mul_le_mul_of_nonneg_right h1 hd_pos.le).trans h2
  have hlow : (m / 48) / (d : ℝ) ≤
      (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (d : ℝ) * (m * (d : ℝ)) ≤ (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) :=
      mul_le_mul (by linarith) hmd (by positivity) (by linarith)
    have hden : 24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2) ≤ 48 * (d : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hup : (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2)) ≤
      (p ^ 2 / 24) / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : p + (d : ℝ) - 2 ≤ p * (d : ℝ) := by nlinarith
    have h2 : p + (d : ℝ) - 4 ≤ p * (d : ℝ) := by nlinarith
    have hprod : (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) ≤ (p * (d : ℝ)) * (p * (d : ℝ)) :=
      mul_le_mul h1 h2 (by linarith) (by positivity)
    have hden : (d : ℝ) ≤ (d : ℝ) + 2 := by linarith
    nlinarith
  constructor
  · calc α * m / 48 / (d : ℝ) = ((m / 48) / (d : ℝ)) * α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow hα.le
  · calc _ ≤ ((p ^ 2 / 24) / (d : ℝ)) * α := mul_le_mul_of_nonneg_right hup hα.le
      _ = α * p ^ 2 / 24 / (d : ℝ) := by ring

/-- High-dimensional scaling of the main deficit constant: for fixed $p > 2$,
$c_{p,d} = \Theta_p(1/d)$ as $d \to \infty$. -/
theorem sphericalMainDeficitConst_eq_theta_inv_dim {p : ℝ} (hp : 2 < p) :
    (fun d : ℕ ↦ sphericalMainDeficitConst p d) =Θ[atTop] (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := sphericalMainDeficitConst_bounds_inv_dim hp
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₂, Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩⟩
    have hnn := sphericalMainDeficitConst_nonneg hd hp.le
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    simpa only [mul_one_div] using (hbd d hd).2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₁⁻¹, Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩⟩
    have hnn := sphericalMainDeficitConst_nonneg hd hp.le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
    have hlow := (hbd d hd).1
    calc (1 : ℝ) / (d : ℝ) = c₁⁻¹ * (c₁ / (d : ℝ)) := by field_simp
      _ ≤ c₁⁻¹ * sphericalMainDeficitConst p d := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- Exact even radial moments of `isotropicSphereGaussian E` in positive dimension:
$\int_E \|z\|^{2m}\,\mathrm{d}\gamma_{S(E)}(z) = \prod_{k < m} (1 + 2k/d)$. -/
private lemma integral_norm_pow_two_mul_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (m : ℕ) :
    ∫ z : E, ‖z‖ ^ (2 * m) ∂isotropicSphereGaussian E =
      ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (finrank ℝ E : ℝ)) := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have hGd : Real.Gamma ((finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos hd_pos)).ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h1 := integral_rpow_norm_isotropicSphereGaussian (E := E) (q := ((2 * (m + 1) : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * (m + 1))])
    have h0 := integral_rpow_norm_isotropicSphereGaussian (E := E) (q := ((2 * m : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)])
    simp_rw [Real.rpow_natCast] at h1 h0
    rw [h1, h0]
    set d : ℝ := (finrank ℝ E : ℝ)
    have hexp1 : ((2 * (m + 1) : ℕ) : ℝ) / 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hexp0 : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    have hG : Real.Gamma ((d + ((2 * (m + 1) : ℕ) : ℝ)) / 2) =
        ((d + ((2 * m : ℕ) : ℝ)) / 2) * Real.Gamma ((d + ((2 * m : ℕ) : ℝ)) / 2) := by
      have harg : (d + ((2 * (m + 1) : ℕ) : ℝ)) / 2 = (d + ((2 * m : ℕ) : ℝ)) / 2 + 1 := by
        push_cast; ring
      rw [harg, Real.Gamma_add_one (by positivity)]
    rw [hexp1, hexp0, Real.rpow_natCast, Real.rpow_natCast, pow_succ, hG]
    field_simp
    push_cast
    ring

/-- Integer radial powers `‖z‖ ^ n` are integrable under `isotropicSphereGaussian E`. -/
private lemma integrable_pow_norm_gaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (n : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ n) (isotropicSphereGaussian E) := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) (n : ℝ)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Elementary bound `(1 + x) ^ n - 1 ≤ n * (1 + M) ^ n * x` for `0 ≤ x ≤ M`. -/
private lemma one_add_pow_sub_one_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ (n : ℝ) * (1 + M) ^ n * x := by
  have hM : 0 ≤ M := hx0.trans hxM
  induction n with
  | zero => simp
  | succ n ih =>
    have h1M : (1 : ℝ) ≤ (1 + M) ^ (n + 1) := one_le_pow₀ (by linarith)
    have hstep1 : (1 + x) * ((1 + x) ^ n - 1) ≤ (1 + M) * ((n : ℝ) * (1 + M) ^ n * x) :=
      mul_le_mul (by linarith) ih (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by linarith)
    have hstep2 : x ≤ (1 + M) * (1 + M) ^ n * x := by
      simpa only [pow_succ'] using le_mul_of_one_le_left hx0 h1M
    have hdecomp : (1 + x) ^ (n + 1) - 1 = (1 + x) * ((1 + x) ^ n - 1) + x := by
      rw [pow_succ']; ring
    rw [hdecomp, Nat.cast_succ, pow_succ']
    nlinarith

/-- Explicit upper bound $\mathbb{E}\|Z\|^p - 1 \le C_p / d$ for $Z \sim \mathcal{N}(0, d^{-1} I_d)$
valid for all $d \ge 1$ and fixed $p \ge 2$. -/
theorem exists_bound_integral_rpow_norm_isotropicSphereGaussian_sub_one {p : ℝ} (hp : 2 ≤ p) :
    ∃ C ≥ 0, ∀ d : ℕ, 1 ≤ d →
      (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
        ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) - 1 ≤ C / (d : ℝ) := by
  set m : ℕ := Nat.ceil (p / 2)
  have hm_ge : p / 2 ≤ (m : ℝ) := Nat.le_ceil (p / 2)
  have hm_pos : (0 : ℝ) < m := by linarith
  set C : ℝ := 2 * (m : ℝ) ^ 2 * (1 + 2 * (m : ℝ)) ^ m
  refine ⟨C, by positivity, fun d hd ↦ ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  set r : ℝ := 2 * (m : ℝ) / p
  have hr : 1 ≤ r := (one_le_div (by linarith)).mpr (by linarith)
  have hint_p : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ p)
      (isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_rpow_norm_isotropicSphereGaussian_iff p).mpr (by rw [hfin]; linarith)
  have hint_2m : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ p) ^ r)
      (isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ p) ^ r) = fun z ↦ ‖z‖ ^ (2 * m) := by
      ext z
      rw [← Real.rpow_mul (norm_nonneg z), show p * r = ((2 * m : ℕ) : ℝ) by
        dsimp [r]; push_cast; field_simp, Real.rpow_natCast]
    rw [heq]
    exact integrable_pow_norm_gaussian (2 * m)
  have hjensen := (convexOn_rpow hr).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) p) hint_p hint_2m
  have hB_eq : ∫ z : EuclideanSpace ℝ (Fin d), (‖z‖ ^ p) ^ r
        ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d)) =
      ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ)) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ p) ^ r) = fun z ↦ ‖z‖ ^ (2 * m) := by
      ext z
      rw [← Real.rpow_mul (norm_nonneg z), show p * r = ((2 * m : ℕ) : ℝ) by
        dsimp [r]; push_cast; field_simp, Real.rpow_natCast]
    rw [heq, integral_norm_pow_two_mul_gaussian m, hfin]
  have hB_ge_one : 1 ≤ ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hk : (1 : ℝ) ≤ 1 + 2 * (k : ℝ) / (d : ℝ) := by
        have : 0 ≤ 2 * (k : ℝ) / (d : ℝ) := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le ih hk
  have hA_le_B : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
        ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ)) := by
    have hA_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
        ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d)) :=
      integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) p
    have hpow_le : (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
          ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) ^ r ≤
        (∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ))) ^ r := by
      calc (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
              ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) ^ r
          ≤ ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ)) := by
            simpa only [hB_eq] using hjensen
        _ = (∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ))) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ (∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ))) ^ r :=
            Real.rpow_le_rpow_of_exponent_le hB_ge_one hr
    exact (Real.rpow_le_rpow_iff hA_nn (zero_le_one.trans hB_ge_one) (by linarith : 0 < r)).mp
      hpow_le
  have hprod_le : ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ)) ≤
      (1 + 2 * (m : ℝ) / (d : ℝ)) ^ m := by
    calc ∏ k ∈ Finset.range m, (1 + 2 * (k : ℝ) / (d : ℝ))
        ≤ ∏ _k ∈ Finset.range m, (1 + 2 * (m : ℝ) / (d : ℝ)) := by
          gcongr with k hk
          exact_mod_cast (Finset.mem_range.mp hk).le
      _ = (1 + 2 * (m : ℝ) / (d : ℝ)) ^ m := by simp
  have hx_le : 2 * (m : ℝ) / (d : ℝ) ≤ 2 * (m : ℝ) :=
    div_le_self (by positivity) (by exact_mod_cast hd)
  have hstep := one_add_pow_sub_one_le (by positivity) hx_le m
  calc (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
          ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) - 1
      ≤ (1 + 2 * (m : ℝ) / (d : ℝ)) ^ m - 1 := by linarith
    _ ≤ (m : ℝ) * (1 + 2 * (m : ℝ)) ^ m * (2 * (m : ℝ) / (d : ℝ)) := hstep
    _ = C / (d : ℝ) := by dsimp [C]; ring

/-- High-dimensional moment asymptotics: for fixed $p \ge 2$,
$\mathbb{E}\|Z\|^p - 1 = O_p(1/d)$ as $d \to \infty$ for $Z \sim \mathcal{N}(0, d^{-1} I_d)$. -/
theorem integral_rpow_norm_isotropicSphereGaussian_sub_one_isBigO {p : ℝ} (hp : 2 ≤ p) :
    (fun d : ℕ ↦ (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
        ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) - 1) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_integral_rpow_norm_isotropicSphereGaussian_sub_one hp
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hfin : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hint_p : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ 2) ^ (p / 2))
      (isotropicSphereGaussian (EuclideanSpace ℝ (Fin d))) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ 2) ^ (p / 2)) = fun z ↦ ‖z‖ ^ p := by
      ext z
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    rw [heq]
    exact (integrable_rpow_norm_isotropicSphereGaussian_iff p).mpr (by rw [hfin]; linarith)
  have hge_one : 1 ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ p
      ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin d)) := by
    have hj := (convexOn_rpow (by linarith : 1 ≤ p / 2)).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
      (ae_of_all _ fun z ↦ sq_nonneg ‖z‖) (integrable_pow_norm_gaussian 2) hint_p
    rw [integral_norm_sq_isotropicSphereGaussian, Real.one_rpow] at hj
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ 2) ^ (p / 2)) = fun z ↦ ‖z‖ ^ p := by
      ext z
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    simpa only [Function.comp_def, heq] using hj
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hge_one), Real.norm_of_nonneg (by positivity),
    mul_one_div]
  exact hbd d hd

/-- Exact Gamma-function formula for the shifted radial Gaussian moment: for $p > -d$,
$\mathbb{E}\|Z\|^p - 1 = \frac{\Gamma((p+d)/2)}{(d/2)^{p/2}\Gamma(d/2)} - 1$. -/
theorem integral_rpow_norm_isotropicSphereGaussian_sub_one_eq_gamma
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {p : ℝ} (hp : -(finrank ℝ E : ℝ) < p) :
    (∫ z : E, ‖z‖ ^ p ∂isotropicSphereGaussian E) - 1 =
      Real.Gamma ((p + (finrank ℝ E : ℝ)) / 2) /
        (((finrank ℝ E : ℝ) / 2) ^ (p / 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2)) - 1 := by
  have hd_nn : (0 : ℝ) ≤ (finrank ℝ E : ℝ) / 2 := by positivity
  rw [integral_rpow_norm_isotropicSphereGaussian hp,
    show (2 : ℝ) / (finrank ℝ E : ℝ) = ((finrank ℝ E : ℝ) / 2)⁻¹ by ring,
    Real.inv_rpow hd_nn, add_comm (finrank ℝ E : ℝ) p, inv_mul_eq_div, div_div]

/-- Pushforward law of the scaled squared norm: for $Z \sim \mathcal{N}(0, d^{-1} I_E)$,
the law of $d \|Z\|^2$ is the chi-squared distribution $\chi^2(d)$ with $d$ degrees of
freedom. -/
theorem map_dim_mul_norm_sq_isotropicSphereGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (isotropicSphereGaussian E).map (fun z : E ↦ (finrank ℝ E : ℝ) * ‖z‖ ^ 2) =
      chiSquaredMeasure (finrank ℝ E) := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have h1 : (isotropicSphereGaussian E).map (fun z : E ↦ (finrank ℝ E : ℝ) * ‖z‖ ^ 2) =
      ((isotropicSphereGaussian E).map (fun z : E ↦ ‖z‖)).map
        (fun x : ℝ ↦ (finrank ℝ E : ℝ) * x ^ 2) :=
    (Measure.map_map (continuous_const.mul (continuous_id.pow 2)).measurable
      continuous_norm.measurable).symm
  have h2 : (chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt).map
        (fun x : ℝ ↦ (finrank ℝ E : ℝ) * x ^ 2) =
      ((chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt).map (fun x : ℝ ↦ x ^ 2)).map
        (fun y : ℝ ↦ (finrank ℝ E : ℝ) * y) :=
    (Measure.map_map (continuous_const.mul continuous_id).measurable
      (continuous_id.pow 2).measurable).symm
  have h3 : ((chiSquaredMeasure (finrank ℝ E)).map
        (fun x : ℝ ↦ (((finrank ℝ E : ℝ)⁻¹).sqrt) ^ 2 * x)).map
        (fun y : ℝ ↦ (finrank ℝ E : ℝ) * y) =
      (chiSquaredMeasure (finrank ℝ E)).map
        ((fun y : ℝ ↦ (finrank ℝ E : ℝ) * y) ∘
          fun x : ℝ ↦ (((finrank ℝ E : ℝ)⁻¹).sqrt) ^ 2 * x) :=
    Measure.map_map (continuous_const.mul continuous_id).measurable
      (continuous_const.mul continuous_id).measurable
  rw [h1, map_norm_isotropicSphereGaussian, h2,
    chiMeasure_map_sq (Real.sqrt_pos.mpr (inv_pos.mpr hd_pos)), h3]
  have hcomp : ((fun y : ℝ ↦ (finrank ℝ E : ℝ) * y) ∘
      fun x : ℝ ↦ (((finrank ℝ E : ℝ)⁻¹).sqrt) ^ 2 * x) = id := by
    ext x
    simp only [Function.comp_apply, id_eq]
    rw [Real.sq_sqrt (inv_nonneg.mpr hd_pos.le), mul_inv_cancel_left₀ hd_pos.ne']
  rw [hcomp, Measure.map_id]

/-- Random-variable formulation of the chi-squared law: if $Z \sim \mathcal{N}(0, d^{-1} I_E)$,
then $d \|Z\|^2 \sim \chi^2(d)$. -/
theorem hasLaw_dim_mul_norm_sq_isotropicSphereGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → E}
    (hZ : HasLaw Z (isotropicSphereGaussian E) P) :
    HasLaw (fun ω ↦ (finrank ℝ E : ℝ) * ‖Z ω‖ ^ 2) (chiSquaredMeasure (finrank ℝ E)) P := by
  have hg : AEMeasurable (fun z : E ↦ (finrank ℝ E : ℝ) * ‖z‖ ^ 2)
      (isotropicSphereGaussian E) :=
    (continuous_const.mul (continuous_norm.pow 2)).aemeasurable
  rw [← map_dim_mul_norm_sq_isotropicSphereGaussian]
  exact (hasLaw_map hg).fun_comp hZ

/-- Explicit Lebesgue density of the chi-squared distribution $\chi^2(d)$ on $(0, +\infty)$:
$\chi^2(d)$ is absolutely continuous with respect to Lebesgue measure restricted to $(0, +\infty)$
with density $x \mapsto \frac{1}{2^{d/2}\Gamma(d/2)} x^{d/2 - 1} e^{-x/2}$. -/
theorem chiSquaredMeasure_dim_eq_withDensity_and_pdf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] :
    chiSquaredMeasure (finrank ℝ E) =
        (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x : ℝ ↦
          ENNReal.ofReal (x ^ ((finrank ℝ E : ℝ) / 2 - 1) * Real.exp (-x / 2) /
            (2 ^ ((finrank ℝ E : ℝ) / 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2)))) ∧
      ∀ x ∈ Ioi (0 : ℝ),
        chiSquaredPDFReal (finrank ℝ E) x =
          x ^ ((finrank ℝ E : ℝ) / 2 - 1) * Real.exp (-x / 2) /
            (2 ^ ((finrank ℝ E : ℝ) / 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2)) := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  refine ⟨?_, fun x hx ↦ chiSquaredPDFReal_of_nonneg (le_of_lt hx)⟩
  rw [chiSquaredMeasure_eq_withDensity hd_pos, ← withDensity_indicator measurableSet_Ioi _]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx_not : x ∉ Ioi (0 : ℝ) := notMem_Ioi.mpr hx.le
    rw [chiSquaredPDF_of_neg hx, Set.indicator_of_notMem hx_not]
  · exact absurd rfl hx0
  · have hx_mem : x ∈ Ioi (0 : ℝ) := hx
    rw [chiSquaredPDF_of_nonneg hx.le, Set.indicator_of_mem hx_mem]

end Asymptotics

/-! ### 5. Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Exact quartic deficit witness in dimension $2$: $D_4(1, 0) = 1$ on $\mathbb{R}^2$. -/
theorem sphericalGaussianDeficit_four_fin_two :
    sphericalGaussianDeficit 4 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  rw [sphericalGaussianDeficit_def]
  have h1 : ∫ z : EuclideanSpace ℝ (Fin 2), ‖(1 : ℝ) • z + 0‖ ^ (4 : ℝ)
      ∂isotropicSphereGaussian (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp only [one_smul, add_zero]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
    simp_rw [Real.rpow_natCast]
    rw [integral_norm_pow_four_isotropicSphereGaussian, finrank_euclideanSpace_fin]
    norm_num
  have h2 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(1 : ℝ) • (u : EuclideanSpace ℝ (Fin 2)) + 0‖ ^ (4 : ℝ)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 1 := by
    simp [norm_eq_of_mem_sphere]
  rw [h1, h2]
  norm_num

/-- Non-vacuity witness: $D_4(1, 0) > 0$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sphericalGaussianDeficit_four_fin_two_pos :
    0 < sphericalGaussianDeficit 4 1 (0 : EuclideanSpace ℝ (Fin 2)) := by
  rw [sphericalGaussianDeficit_four_fin_two]
  exact zero_lt_one

/-- Equality witness at $p = 2$: $D_2(1, 0) = 0$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem sphericalGaussianDeficit_two_fin_two :
    sphericalGaussianDeficit 2 1 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  exact sphericalGaussianDeficit_two 1 0

end Witnesses


end Papers.arxiv_2506_22040

end

end
