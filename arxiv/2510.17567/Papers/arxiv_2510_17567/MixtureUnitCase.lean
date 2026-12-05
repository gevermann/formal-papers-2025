module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17567.Expansions

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed-Form Coefficients and Full $(0, 1)$ Mixture Convergence at $\tau = 1$

This module establishes the closed-form partial-fraction coefficients and global open-interval
$(0, 1)$ convergence of Equations (10), (11), and (12) of Section 3.1 ("Useful expansions",
lines 213–235 of `artigo_MOBXII-G.tex`) of Ferreira and Cordeiro (`arXiv:2510.17567v1`) for shape
parameter $\tau = 1$, together with reusable termwise power-series differentiation under geometric
coefficient bounds:

* `mobxiiFamilyOmegaCoeff_one_zero`, `mobxiiFamilyOmegaCoeff_one_of_pos`: exact closed-form
  formula $\omega_0(1) = 1$ and $\omega_m(1) = \frac{2}{3}((-1)^m - 2^{-m})$ for $m \ge 1$;
* `hasSum_mobxiiFamilyOmegaCoeff_one_mul_pow`, `mobxiiCdf_one_eq_one_sub_tsum_rpow`:
  convergence of $\sum_{m=0}^\infty \omega_m(1) u^m = \frac{2 - u - u^2}{2 + u - u^2}$ on all of
  $(-1, 1)$ and Equation (10) (`\label{MOLLexpcdf}`) for $\tau = 1$, arbitrary $\lambda \in
  \mathbb{R}$, and every interior point $0 < G(x) < 1$;
* `mobxiiCdf_one_one_eq_one_sub_tsum`: Equation (11) (`\label{MOBXIIexpcdf}`) on $0 < G(x) < 1$
  at $\tau = 1, \lambda = 1$;
* `hasDerivAt_tsum_powerSeries_of_geom_bound`: termwise differentiation of real power series under
  geometric coefficient bounds;
* `hasSum_mobxiiPdf_one_one_expG`, `mobxiiPdf_one_one_eq_tsum_expG`: Equation (12)
  (`\label{MOBXIIexppdf}`) on the full open unit interval $0 < G(x) < 1$ at $\tau = 1,
  \lambda = 1$.

## Main declarations

* `mobxiiFamilyOmegaCoeff_one_zero`, `mobxiiFamilyOmegaCoeff_one_of_pos`: closed-form formula for
  $\omega_m(1)$.
* `hasSum_mobxiiFamilyOmegaCoeff_one_mul_pow`, `mobxiiCdf_one_eq_one_sub_tsum_rpow`: Equation (10)
  on $0 < G(x) < 1$ for $\tau = 1$.
* `mobxiiCdf_one_one_eq_one_sub_tsum`: Equation (11) on $0 < G(x) < 1$ at $\tau = 1, \lambda = 1$.
* `hasDerivAt_tsum_powerSeries_of_geom_bound`: termwise differentiation of geometrically bounded
  power series.
* `hasSum_mobxiiPdf_one_one_expG`, `mobxiiPdf_one_one_eq_tsum_expG`: Equation (12) on
  $0 < G(x) < 1$ at $\tau = 1, \lambda = 1$.

## Source correspondence

* `\label{MOLLexpcdf}` (Equation 10, lines 213–220) in
  `artigo_MOBXII-G.tex`:
  `hasSum_mobxiiFamilyOmegaCoeff_one_mul_pow`, `mobxiiCdf_one_eq_one_sub_tsum_rpow`.
* `\label{MOBXIIexpcdf}` (Equation 11, lines 222–229) in
  `artigo_MOBXII-G.tex`: `mobxiiCdf_one_one_eq_one_sub_tsum`.
* `\label{MOBXIIexppdf}` (Equation 12, lines 231–235) in
  `artigo_MOBXII-G.tex`: `hasSum_mobxiiPdf_one_one_expG`,
  `mobxiiPdf_one_one_eq_tsum_expG`.

## Formalization notes

* None in this file ($\tau = 1$ has analytic convergence radius $1$); for $\tau = 2$, complex
  roots of $(1 - u(1 + u)/2)^2 + u^2 = 0$ restrict the convergence radius below $1$ (see
  `MixtureConvergence.lean` and `Errata.lean`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_17567

private lemma mobxiiACoeff_one_zero : mobxiiACoeff 1 0 = 1 :=
  mobxiiACoeff_zero 1

private lemma mobxiiACoeff_one_one : mobxiiACoeff 1 1 = -(1 / 2 : ℝ) := by
  have hset : mobxiiIndexSet 1 = {(1, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_mobxiiIndexSet, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [mobxiiACoeff_def, hset, Finset.sum_singleton, Ring.choose_one_right]
  norm_num

private lemma mobxiiACoeff_one_two : mobxiiACoeff 1 2 = -(1 / 2 : ℝ) := by
  have hset : mobxiiIndexSet 2 = {(1, 1), (2, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_mobxiiIndexSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hne : ((1 : ℕ), (1 : ℕ)) ≠ (2, 0) := by decide
  have hc2 : Ring.choose (1 : ℝ) 2 = 0 := by
    simpa using Ring.choose_natCast (1 : ℕ) 2
  rw [mobxiiACoeff_def, hset, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton, Ring.choose_one_right, hc2]
  norm_num

private lemma mobxiiACoeff_one_of_gt_two {m : ℕ} (hm : 2 < m) : mobxiiACoeff 1 m = 0 := by
  rw [mobxiiACoeff_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hsum, hle⟩ := mem_mobxiiIndexSet.mp hp
  have hc : Ring.choose (1 : ℝ) p.1 = 0 := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
  simp [hc]

private lemma mobxiiFamilyDCoeff_one_zero : mobxiiFamilyDCoeff 1 0 = 1 := by
  simpa using mobxiiFamilyDCoeff_natCast_zero (n := 1) le_rfl

private lemma mobxiiFamilyDCoeff_one_one : mobxiiFamilyDCoeff 1 1 = 1 / 2 := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [mobxiiFamilyDCoeff_apply, mobxiiACoeff_one_one, h1, mobxiiBCoeff_natCast]
  norm_num

private lemma mobxiiFamilyDCoeff_one_two : mobxiiFamilyDCoeff 1 2 = -(1 / 2 : ℝ) := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [mobxiiFamilyDCoeff_apply, mobxiiACoeff_one_two, h1, mobxiiBCoeff_natCast]
  norm_num

private lemma mobxiiFamilyDCoeff_one_of_gt_two {m : ℕ} (hm : 2 < m) :
    mobxiiFamilyDCoeff 1 m = 0 := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [mobxiiFamilyDCoeff_apply, mobxiiACoeff_one_of_gt_two hm, h1, mobxiiBCoeff_natCast]
  simp [show m ≠ 1 by omega]

/-- Constant term $\omega_0(1) = 1$. -/
@[simp]
theorem mobxiiFamilyOmegaCoeff_one_zero : mobxiiFamilyOmegaCoeff 1 0 = 1 := by
  rw [mobxiiFamilyOmegaCoeff_apply, mobxiiOmegaCoeff_zero, mobxiiACoeff_one_zero,
    mobxiiFamilyDCoeff_one_zero, div_one]

/-- Exact partial-fraction formula for $\omega_m(1)$ ($m \ge 1$):
$$\omega_m(1) = \frac{2}{3}\left((-1)^m - 2^{-m}\right).$$ -/
theorem mobxiiFamilyOmegaCoeff_one_of_pos {m : ℕ} (hm : 1 ≤ m) :
    mobxiiFamilyOmegaCoeff 1 m = (2 / 3 : ℝ) * ((-1 : ℝ) ^ m - (2 : ℝ) ^ (-(m : ℤ))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [mobxiiFamilyOmegaCoeff_apply, mobxiiOmegaCoeff_succ, Finset.Icc_self,
        Finset.sum_singleton, Nat.sub_self, mobxiiOmegaCoeff_zero, mobxiiACoeff_one_one,
        mobxiiACoeff_one_zero, mobxiiFamilyDCoeff_one_one, mobxiiFamilyDCoeff_one_zero]
      norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
      · have hω1 : mobxiiFamilyOmegaCoeff 1 1 = -1 := by
          rw [ih 1 (by omega) le_rfl]
          norm_num
        have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
        rw [mobxiiFamilyOmegaCoeff_apply, mobxiiOmegaCoeff_succ, hIcc,
          Finset.sum_insert (by decide), Finset.sum_singleton]
        change (mobxiiACoeff 1 2 -
            (mobxiiFamilyDCoeff 1 1 * mobxiiOmegaCoeff (mobxiiACoeff 1) (mobxiiFamilyDCoeff 1) 1 +
              mobxiiFamilyDCoeff 1 2 *
                mobxiiOmegaCoeff (mobxiiACoeff 1) (mobxiiFamilyDCoeff 1) 0)) /
            mobxiiFamilyDCoeff 1 0 = _
        rw [← mobxiiFamilyOmegaCoeff_apply, ← mobxiiFamilyOmegaCoeff_apply,
          mobxiiACoeff_one_two, mobxiiFamilyDCoeff_one_one, mobxiiFamilyDCoeff_one_two,
          mobxiiFamilyDCoeff_one_zero, hω1, mobxiiFamilyOmegaCoeff_one_zero]
        norm_num
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, by omega⟩
        have hrec := sum_mobxiiDCoeff_mul_mobxiiOmegaCoeff
          (mobxiiACoeff 1) (mobxiiFamilyDCoeff 1)
          (by rw [mobxiiFamilyDCoeff_one_zero]; exact one_ne_zero) (k + 3)
        simp_rw [← mobxiiFamilyOmegaCoeff_apply] at hrec
        rw [mobxiiACoeff_one_of_gt_two (by omega)] at hrec
        have hsplit :
            ∑ n ∈ Finset.range (k + 4),
              mobxiiFamilyDCoeff 1 n * mobxiiFamilyOmegaCoeff 1 (k + 3 - n) =
            mobxiiFamilyDCoeff 1 0 * mobxiiFamilyOmegaCoeff 1 (k + 3) +
              mobxiiFamilyDCoeff 1 1 * mobxiiFamilyOmegaCoeff 1 (k + 2) +
              mobxiiFamilyDCoeff 1 2 * mobxiiFamilyOmegaCoeff 1 (k + 1) := by
          have hvan : ∀ n ∈ Finset.range (k + 4), 3 ≤ n →
              mobxiiFamilyDCoeff 1 n * mobxiiFamilyOmegaCoeff 1 (k + 3 - n) = 0 := by
            intro n _ hn
            rw [mobxiiFamilyDCoeff_one_of_gt_two (by omega), zero_mul]
          rw [← Finset.sum_subset (s₁ := Finset.range 3)
            (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
            (fun x hx hnot ↦
              hvan x hx (by simp only [Finset.mem_range, not_lt] at hnot; exact hnot))]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hs1 : k + 3 - 0 = k + 3 := by omega
          have hs2 : k + 3 - 1 = k + 2 := by omega
          have hs3 : k + 3 - 2 = k + 1 := by omega
          simp only [hs1, hs2, hs3]
        rw [hsplit, mobxiiFamilyDCoeff_one_zero, mobxiiFamilyDCoeff_one_one,
          mobxiiFamilyDCoeff_one_two, ih (k + 2) (by omega) (by omega),
          ih (k + 1) (by omega) (by omega)] at hrec
        have hp1 : (-1 : ℝ) ^ (k + 3) = -((-1 : ℝ) ^ (k + 2)) := by rw [pow_succ]; ring
        have hp2 : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
        have hz1 : (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) =
            (1 / 4 : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          have he : -((k + 3 : ℕ) : ℤ) = (-2 : ℤ) + -((k + 1 : ℕ) : ℤ) := by omega
          rw [he, zpow_add₀ two_ne_zero]
          norm_num
        have hz2 : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          have he : -((k + 2 : ℕ) : ℤ) = (-1 : ℤ) + -((k + 1 : ℕ) : ℤ) := by omega
          rw [he, zpow_add₀ two_ne_zero]
          norm_num
        rw [hp1, hp2, hz1]
        rw [hp2, hz2] at hrec
        linarith

/-- On the entire open interval $u \in (-1, 1)$, the series $\sum_{m=0}^\infty \omega_m(1) u^m$
converges to $\frac{1 - u(1 + u)/2}{1 - u(1 + u)/2 + u} = \frac{2 - u - u^2}{2 + u - u^2}$. -/
theorem hasSum_mobxiiFamilyOmegaCoeff_one_mul_pow {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ ↦ mobxiiFamilyOmegaCoeff 1 m * u ^ m)
      ((1 - u * (1 + u) / 2) / (1 - u * (1 + u) / 2 + u)) := by
  have hu_neg : ‖-u‖ < 1 := by simpa using hu
  have hu_half : ‖u / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_two]
    linarith
  have hg1 : HasSum (fun m : ℕ ↦ (-u) ^ m) (1 - (-u))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hu_neg
  have hg2 : HasSum (fun m : ℕ ↦ (u / 2) ^ m) (1 - u / 2)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hu_half
  have hdiff := (hg1.sub hg2).mul_left (2 / 3 : ℝ)
  have hshift :
      HasSum (fun m : ℕ ↦
          mobxiiFamilyOmegaCoeff 1 m * u ^ m -
            (2 / 3 : ℝ) * ((-u) ^ m - (u / 2) ^ m)) 1 := by
    have hsingle : (fun m : ℕ ↦
        mobxiiFamilyOmegaCoeff 1 m * u ^ m -
          (2 / 3 : ℝ) * ((-u) ^ m - (u / 2) ^ m)) =
        fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0 := by
      ext m
      cases m with
      | zero =>
        simp
      | succ k =>
        rw [mobxiiFamilyOmegaCoeff_one_of_pos (by omega)]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hneg_pow : (-u) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * u ^ (k + 1) := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hhalf_pow : (u / 2) ^ (k + 1) = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * u ^ (k + 1) := by
          rw [div_eq_inv_mul, mul_pow, zpow_neg, zpow_natCast, inv_pow]
        rw [hneg_pow, hhalf_pow]
        ring
    rw [hsingle]
    exact hasSum_ite_eq 0 1
  have htot := hshift.add hdiff
  have hfun : (fun m : ℕ ↦
      (mobxiiFamilyOmegaCoeff 1 m * u ^ m - (2 / 3 : ℝ) * ((-u) ^ m - (u / 2) ^ m)) +
        (2 / 3 : ℝ) * ((-u) ^ m - (u / 2) ^ m)) =
      fun m : ℕ ↦ mobxiiFamilyOmegaCoeff 1 m * u ^ m := by
    ext m
    ring
  rw [hfun] at htot
  have hu1_pos : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have hu2_pos : 0 < 2 - u := by linarith [(abs_lt.mp hu).2]
  have hden_eq : 1 - u * (1 + u) / 2 + u = (1 + u) * (2 - u) / 2 := by ring
  have hval :
      1 + (2 / 3 : ℝ) * ((1 - -u)⁻¹ - (1 - u / 2)⁻¹) =
        (1 - u * (1 + u) / 2) / (1 - u * (1 + u) / 2 + u) := by
    have h1 : (1 - -u)⁻¹ = (1 + u)⁻¹ := by congr 1; ring
    have h2 : (1 - u / 2)⁻¹ = 2 / (2 - u) := by
      have hh : 1 - u / 2 = (2 - u) / 2 := by ring
      rw [hh, inv_div]
    rw [h1, h2, hden_eq]
    field_simp [hu1_pos.ne', hu2_pos.ne']
    ring
  rwa [hval] at htot

/-- Convergent power-series representation of `mobxiiCdf` at $\tau = 1$ for every $\lambda \in
\mathbb{R}$ and every interior point $0 < G(x) < 1$:
$$F(x) = 1 - \left(\sum_{m=0}^\infty \omega_m(1)\,G(x)^m\right)^\lambda.$$ -/
theorem mobxiiCdf_one_eq_one_sub_tsum_rpow {G : ℝ → ℝ} {x : ℝ}
    (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (lam : ℝ) :
    mobxiiCdf G 1 lam x =
      1 - (∑' m : ℕ, mobxiiFamilyOmegaCoeff 1 m * G x ^ m) ^ lam := by
  have habs : |G x| < 1 := abs_lt.mpr ⟨by linarith, hGx₁⟩
  rw [mobxiiCdf_eq_ratio_rpow hGx₀ hGx₁ 1 lam, Real.rpow_one, Real.rpow_one,
    (hasSum_mobxiiFamilyOmegaCoeff_one_mul_pow habs).tsum_eq]

/-- Convergent linear power-series representation of `mobxiiCdf` at $\tau = 1, \lambda = 1$ on
all of $0 < G(x) < 1$:
$$F(x) = 1 - \sum_{m=0}^\infty \vartheta_m(1, 1)\,G(x)^m.$$ -/
theorem mobxiiCdf_one_one_eq_one_sub_tsum {G : ℝ → ℝ} {x : ℝ}
    (hGx₀ : 0 < G x) (hGx₁ : G x < 1) :
    mobxiiCdf G 1 1 x =
      1 - ∑' m : ℕ, mobxiiFamilyThetaCoeff 1 1 m * G x ^ m := by
  have hθ : ∀ m : ℕ, mobxiiFamilyThetaCoeff 1 1 m = mobxiiFamilyOmegaCoeff 1 m := fun m ↦ by
    rw [mobxiiFamilyThetaCoeff_apply]
    exact mobxiiThetaCoeff_one (mobxiiFamilyOmegaCoeff 1)
      (by rw [mobxiiFamilyOmegaCoeff_one_zero]; exact one_ne_zero) m
  simp_rw [hθ]
  rw [mobxiiCdf_one_eq_one_sub_tsum_rpow hGx₀ hGx₁ 1, Real.rpow_one]

/-- Termwise differentiation of a geometrically bounded real power series
$\sum_{m=0}^\infty c_m y^m$ inside any open radius $r > 0$ with $r \rho < 1$: at every $|u| < r$,
the series has derivative $\sum_{m=0}^\infty (m + 1) c_{m + 1} u^m$, with absolute convergence at
radius $r$. -/
theorem hasDerivAt_tsum_powerSeries_of_geom_bound {c : ℕ → ℝ} {K ρ u : ℝ}
    (hρ : 0 ≤ ρ) (hc : ∀ m : ℕ, |c m| ≤ K * ρ ^ m)
    {r : ℝ} (hr_pos : 0 < r) (hrρ : r * ρ < 1) (hu : |u| < r) :
    HasDerivAt (fun y : ℝ ↦ ∑' m : ℕ, c m * y ^ m)
      (∑' m : ℕ, (m + 1 : ℝ) * c (m + 1) * u ^ m) u ∧
    HasSum (fun m : ℕ ↦ (m + 1 : ℝ) * c (m + 1) * u ^ m)
      (∑' m : ℕ, (m + 1 : ℝ) * c (m + 1) * u ^ m) ∧
    Summable (fun m : ℕ ↦ |(m + 1 : ℝ) * c (m + 1)| * r ^ m) := by
  set s : ℝ := (|u| + r) / 2
  have hu_nonneg : 0 ≤ |u| := abs_nonneg u
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hus : |u| < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hrρ_nonneg : 0 ≤ r * ρ := mul_nonneg hr_pos.le hρ
  have hsum_r : Summable (fun m : ℕ ↦ |(m + 1 : ℝ) * c (m + 1)| * r ^ m) := by
    have hdom : Summable (fun m : ℕ ↦ (K * ρ) * ((m + 1 : ℝ) * (r * ρ) ^ m)) := by
      have h1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * (r * ρ) ^ m) := by
        have hmul := summable_pow_mul_geometric_of_norm_lt_one 1
          (by rwa [Real.norm_of_nonneg hrρ_nonneg])
        have hgeom := summable_geometric_of_lt_one hrρ_nonneg hrρ
        simpa [pow_one, add_mul, one_mul] using hmul.add hgeom
      exact h1.mul_left (K * ρ)
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hdom
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    calc
      (m + 1 : ℝ) * |c (m + 1)| * r ^ m
        ≤ (m + 1 : ℝ) * (K * ρ ^ (m + 1)) * r ^ m := by
          gcongr
          exact hc (m + 1)
      _ = (K * ρ) * ((m + 1 : ℝ) * (r * ρ) ^ m) := by
          rw [pow_succ, mul_pow]
          ring
  have hsum_s : Summable (fun m : ℕ ↦ (m : ℝ) * |c m| * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum_r
    simp only [Nat.add_sub_cancel]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hsr.le m) (by positivity)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-s) s := ⟨by linarith, hs_pos⟩
  have hu_mem : u ∈ Set.Ioo (-s) s := abs_lt.mp hus
  have hf0 : Summable (fun m : ℕ ↦ c m * (0 : ℝ) ^ m) := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    rw [Finset.mem_singleton] at hm
    simp [zero_pow hm]
  have hd : HasDerivAt (fun y : ℝ ↦ ∑' m : ℕ, c m * y ^ m)
      (∑' m : ℕ, (m : ℝ) * c m * u ^ (m - 1)) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun m y ↦ c m * y ^ m)
      (g' := fun m y ↦ (m : ℝ) * c m * y ^ (m - 1))
      hsum_s isOpen_Ioo isPreconnected_Ioo
      (fun m y _ ↦ ?_) (fun m y hy ↦ ?_) h0_mem hf0 hu_mem
    · cases m with
      | zero =>
        simpa using hasDerivAt_const y (c 0 * 1)
      | succ k =>
        have hp := (hasDerivAt_pow (k + 1) y).const_mul (c (k + 1))
        simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using hp
    · have hy_abs : |y| ≤ s := le_of_lt (abs_lt.mpr hy)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs _) (by positivity)
  have hshift_eq :
      (∑' m : ℕ, (m : ℝ) * c m * u ^ (m - 1)) =
        ∑' m : ℕ, (m + 1 : ℝ) * c (m + 1) * u ^ m := by
    have hsum_u : Summable (fun m : ℕ ↦ (m : ℝ) * c m * u ^ (m - 1)) := by
      refine Summable.of_norm_bounded hsum_s fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hus.le _) (by positivity)
    rw [hsum_u.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    congr 1
    ext m
    push_cast
    ring
  rw [hshift_eq] at hd
  have hsum_term : Summable (fun m : ℕ ↦ (m + 1 : ℝ) * c (m + 1) * u ^ m) := by
    refine Summable.of_norm_bounded hsum_r fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu.le m) (abs_nonneg _)
  exact ⟨hd, hsum_term.hasSum, hsum_r⟩

/-- Exponentiated-G mixture expansion of `mobxiiPdf` on all of $0 < G(x) < 1$ at $\tau = 1,
\lambda = 1$:
$$f(x) = \sum_{m=0}^\infty \varphi_{m+1}(1, 1)\,\pi_{m+1}(x).$$ -/
theorem hasSum_mobxiiPdf_one_one_expG {G g : ℝ → ℝ} {x : ℝ}
    (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (hg : HasDerivAt G (g x) x) :
    HasSum (fun m : ℕ ↦ mobxiiFamilyPhiCoeff 1 1 (m + 1) * expGPdf G g (m + 1 : ℝ) x)
      (mobxiiPdf G g 1 1 x) := by
  have hω_bound : ∀ m : ℕ, |mobxiiFamilyOmegaCoeff 1 m| ≤ (4 / 3 : ℝ) * (1 : ℝ) ^ m := by
    intro m
    rw [one_pow, mul_one]
    cases m with
    | zero =>
      rw [mobxiiFamilyOmegaCoeff_one_zero]
      norm_num
    | succ k =>
      rw [mobxiiFamilyOmegaCoeff_one_of_pos (by omega), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have hpow1 : |(-1 : ℝ) ^ (k + 1)| = 1 := by simp
      have hpow2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have htri : |(-1 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))| ≤ 2 := by
        calc
          |(-1 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))|
            ≤ |(-1 : ℝ) ^ (k + 1)| + |(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))| := abs_sub _ _
          _ ≤ 1 + 1 := by
              rw [hpow1, abs_of_pos (by positivity)]
              linarith
          _ = 2 := by norm_num
      linarith
  set r : ℝ := (G x + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hu_lt : |G x| < r := by
    rw [abs_of_pos hGx₀]
    dsimp [r]
    linarith
  obtain ⟨hd_series, hsum_deriv, _⟩ :=
    hasDerivAt_tsum_powerSeries_of_geom_bound (c := mobxiiFamilyOmegaCoeff 1)
      zero_le_one hω_bound hr_pos (by simpa using hr_lt) hu_lt
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ 1 - ∑' m : ℕ, mobxiiFamilyOmegaCoeff 1 m * G t ^ m)
      (-(∑' m : ℕ, (m + 1 : ℝ) * mobxiiFamilyOmegaCoeff 1 (m + 1) * G x ^ m) * g x) x := by
    simpa [neg_mul] using (hd_series.comp x hg).const_sub 1
  have hev : (fun t : ℝ ↦ 1 - ∑' m : ℕ, mobxiiFamilyOmegaCoeff 1 m * G t ^ m) =ᶠ[nhds x]
      mobxiiCdf G 1 1 := by
    have hmem : ∀ᶠ t in nhds x, G t ∈ Set.Ioo 0 1 :=
      hg.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hGx₀ hGx₁)
    filter_upwards [hmem] with t ht
    rw [mobxiiCdf_one_eq_one_sub_tsum_rpow ht.1 ht.2 1, Real.rpow_one]
  have hd_cdf : HasDerivAt (mobxiiCdf G 1 1) (mobxiiPdf G g 1 1 x) x :=
    hasDerivAt_mobxiiCdf hGx₀ hGx₁ hg
  have hderiv_eq :
      -(∑' m : ℕ, (m + 1 : ℝ) * mobxiiFamilyOmegaCoeff 1 (m + 1) * G x ^ m) * g x =
        mobxiiPdf G g 1 1 x :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique hd_cdf
  have hmul := (hsum_deriv.neg).mul_right (g x)
  rw [hderiv_eq] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  have hθ : mobxiiFamilyThetaCoeff 1 1 (m + 1) = mobxiiFamilyOmegaCoeff 1 (m + 1) := by
    rw [mobxiiFamilyThetaCoeff_apply]
    exact mobxiiThetaCoeff_one (mobxiiFamilyOmegaCoeff 1)
      (by rw [mobxiiFamilyOmegaCoeff_one_zero]; exact one_ne_zero) (m + 1)
  rw [mobxiiFamilyPhiCoeff_apply, mobxiiPhiCoeff_apply, ← mobxiiFamilyThetaCoeff_apply, hθ,
    expGPdf_apply]
  have hexp : (m + 1 : ℝ) - 1 = (m : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]
  ring

/-- Series evaluation of `mobxiiPdf` at $\tau = 1, \lambda = 1$ on $0 < G(x) < 1$. -/
theorem mobxiiPdf_one_one_eq_tsum_expG {G g : ℝ → ℝ} {x : ℝ}
    (hGx₀ : 0 < G x) (hGx₁ : G x < 1) (hg : HasDerivAt G (g x) x) :
    mobxiiPdf G g 1 1 x =
      ∑' m : ℕ, mobxiiFamilyPhiCoeff 1 1 (m + 1) * expGPdf G g (m + 1 : ℝ) x :=
  (hasSum_mobxiiPdf_one_one_expG hGx₀ hGx₁ hg).tsum_eq.symm

end Papers.arxiv_2510_17567
