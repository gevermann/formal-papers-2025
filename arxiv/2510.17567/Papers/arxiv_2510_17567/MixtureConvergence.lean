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

public import Papers.arxiv_2510_17567.MixtureUnitCase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Disk Convergence of MOBXII-G Power-Series and Mixture Expansions

This module proves the general real-analytic convergence theorems for Equations (10), (11), and
(12) of Section 3.1 ("Useful expansions", lines 213–235 of `artigo_MOBXII-G.tex`) of Ferreira and
Cordeiro (`arXiv:2510.17567v1`), covering arbitrary real exponents $\lambda \in \mathbb{R}$ and
arbitrary positive integer shape parameters $\tau = n \ge 1$:

* `abs_mobxiiOmegaCoeff_le_geom`, `abs_mobxiiThetaCoeff_le_geom`: Cauchy-recurrence geometric
  bounds on $\omega_m$ and $\vartheta_m$;
* `hasSum_mobxiiThetaCoeff_eq_rpow_of_geom_bound`: real-analytic Cauchy-product ODE proof that
  $\sum_{m=0}^\infty \vartheta_m u^m = (\sum_{m=0}^\infty \omega_m u^m)^\lambda$ for every real
  $\lambda \in \mathbb{R}$;
* `exists_pos_radius_mobxiiOne_expansions` and `exists_pos_radius_mobxiiNatCast_expansions`: for
  every integer $n \ge 1$ and every $\lambda \in \mathbb{R}$, there exists an explicit positive
  radius $r_{n, \lambda} \in (0, 1]$ such that Equations (10) (`\label{MOLLexpcdf}`), (11)
  (`\label{MOBXIIexpcdf}`), and (12) (`\label{MOBXIIexppdf}`) converge absolutely and equal
  `mobxiiCdf G n lam x` and `mobxiiPdf G g n lam x` whenever $0 < G(x) < r_{n, \lambda}$, with
  uniform absolute summability $\sum_{m=0}^\infty (m + 1) |\varphi_{m+1}(n, \lambda)| r^m < \infty$
  on every compact subradius $0 \le r < r_{n, \lambda}$.

## Main declarations

* `abs_mobxiiOmegaCoeff_le_geom`, `abs_mobxiiThetaCoeff_le_geom`: geometric bounds on recursive
  quotient and power coefficients.
* `hasSum_mobxiiThetaCoeff_eq_rpow_of_geom_bound`: analytic power-of-power-series theorem for
  `mobxiiThetaCoeff`.
* `exists_pos_radius_mobxiiNatCast_expansions`: convergent Equations (10), (11), and (12) for
  `mobxiiCdf` and `mobxiiPdf` at $\tau = n \ge 1$ and $\lambda \in \mathbb{R}$.

## Source correspondence

* `\label{MOLLexpcdf}` (Equation 10, lines 213–220) in
  `artigo_MOBXII-G.tex`:
  `exists_pos_radius_mobxiiNatCast_expansions`.
* `\label{MOBXIIexpcdf}` (Equation 11, lines 222–229) in
  `artigo_MOBXII-G.tex`:
  `hasSum_mobxiiThetaCoeff_eq_rpow_of_geom_bound`,
  `exists_pos_radius_mobxiiNatCast_expansions`.
* `\label{MOBXIIexppdf}` (Equation 12, lines 231–235) in
  `artigo_MOBXII-G.tex`:
  `exists_pos_radius_mobxiiNatCast_expansions`.

## Formalization notes

* For $\tau = 2$, $(1 - u(1 + u)/2)^2 + u^2 = 0$ has complex roots at $|u_0| \approx 0.9051 < 1$,
  so the series in Equations (10)–(12) converge on $|G(x)| < r_{2, \lambda}$ ($r_{2, \lambda} > 0$)
  but diverge at $G(x) = 19/20 \in (0, 1)$; see `Errata.lean` for the formal counterexample.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_17567

/-- Geometric upper bound on the Cauchy quotient coefficients `mobxiiOmegaCoeff a d` when
$d_0 = 1$, $|a_m| \le M \rho^m$, and $|d_m| \le C \rho^m$ for $m \ge 1$. -/
theorem abs_mobxiiOmegaCoeff_le_geom {a d : ℕ → ℝ} {M C ρ : ℝ}
    (hd0 : d 0 = 1) (hM : 1 ≤ M) (hC : 1 ≤ C) (hρ : 1 ≤ ρ)
    (ha : ∀ m : ℕ, |a m| ≤ M * ρ ^ m) (hd : ∀ m : ℕ, 1 ≤ m → |d m| ≤ C * ρ ^ m) (m : ℕ) :
    |mobxiiOmegaCoeff a d m| ≤ M * ((C + 1) * ρ) ^ m := by
  have hM0 : 0 ≤ M := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [mobxiiOmegaCoeff_zero, hd0, div_one, pow_zero, mul_one]
      simpa using ha 0
    | succ k =>
      rw [mobxiiOmegaCoeff_succ, hd0, div_one]
      have htri :
          |a (k + 1) - ∑ n ∈ Finset.Icc 1 (k + 1), d n * mobxiiOmegaCoeff a d (k + 1 - n)| ≤
            |a (k + 1)| +
              ∑ n ∈ Finset.Icc 1 (k + 1), |d n| * |mobxiiOmegaCoeff a d (k + 1 - n)| := by
        calc
          |a (k + 1) - ∑ n ∈ Finset.Icc 1 (k + 1), d n * mobxiiOmegaCoeff a d (k + 1 - n)|
            ≤ |a (k + 1)| +
                |∑ n ∈ Finset.Icc 1 (k + 1), d n * mobxiiOmegaCoeff a d (k + 1 - n)| :=
              abs_sub _ _
          _ ≤ |a (k + 1)| +
                ∑ n ∈ Finset.Icc 1 (k + 1), |d n * mobxiiOmegaCoeff a d (k + 1 - n)| :=
              add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ = |a (k + 1)| +
                ∑ n ∈ Finset.Icc 1 (k + 1), |d n| * |mobxiiOmegaCoeff a d (k + 1 - n)| := by
              simp_rw [abs_mul]
      have hsum_le :
          ∑ n ∈ Finset.Icc 1 (k + 1), |d n| * |mobxiiOmegaCoeff a d (k + 1 - n)| ≤
            M * C * ρ ^ (k + 1) * ∑ q ∈ Finset.range (k + 1), (C + 1) ^ q := by
        have himg :
            ∑ n ∈ Finset.Icc 1 (k + 1), |d n| * |mobxiiOmegaCoeff a d (k + 1 - n)| =
              ∑ q ∈ Finset.range (k + 1), |d (k + 1 - q)| * |mobxiiOmegaCoeff a d q| := by
          have heq : Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).image (fun q ↦ k + 1 - q) := by
            ext n
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨k + 1 - n, by omega, by omega⟩
            · rintro ⟨q, hq, rfl⟩
              omega
          rw [heq, Finset.sum_image]
          · refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            have hsub : k + 1 - (k + 1 - q) = q := by omega
            rw [hsub]
          · intro x hx y hy hxy
            dsimp at hxy
            have hx' : x < k + 1 := Finset.mem_range.mp hx
            have hy' : y < k + 1 := Finset.mem_range.mp hy
            omega
        rw [himg, Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqk : q < k + 1 := Finset.mem_range.mp hq
        have hd_q := hd (k + 1 - q) (by omega)
        have hω_q := ih q hqk
        calc
          |d (k + 1 - q)| * |mobxiiOmegaCoeff a d q|
            ≤ (C * ρ ^ (k + 1 - q)) * (M * ((C + 1) * ρ) ^ q) :=
              mul_le_mul hd_q hω_q (abs_nonneg _) (by positivity)
          _ = M * C * (ρ ^ (k + 1 - q) * ρ ^ q) * (C + 1) ^ q := by
              rw [mul_pow]
              ring
          _ = M * C * ρ ^ (k + 1) * (C + 1) ^ q := by
              rw [← pow_add, Nat.sub_add_cancel hqk.le]
      have hgeom_eq :
          C * ∑ q ∈ Finset.range (k + 1), (C + 1) ^ q = (C + 1) ^ (k + 1) - 1 := by
        have h := mul_geom_sum (C + 1) (k + 1)
        linarith
      calc
        |a (k + 1) - ∑ n ∈ Finset.Icc 1 (k + 1), d n * mobxiiOmegaCoeff a d (k + 1 - n)|
          ≤ M * ρ ^ (k + 1) + M * C * ρ ^ (k + 1) * ∑ q ∈ Finset.range (k + 1), (C + 1) ^ q :=
            htri.trans (add_le_add (ha (k + 1)) hsum_le)
        _ = M * ρ ^ (k + 1) * (1 + C * ∑ q ∈ Finset.range (k + 1), (C + 1) ^ q) := by ring
        _ = M * ((C + 1) * ρ) ^ (k + 1) := by
            rw [hgeom_eq, add_sub_cancel, mul_pow]
            ring

/-- Geometric upper bound on the power-series coefficients `mobxiiThetaCoeff ω lam` when
$\omega_0 = 1$ and $|\omega_m| \le M \rho^m$ for $m \ge 1$. -/
theorem abs_mobxiiThetaCoeff_le_geom {ω : ℕ → ℝ} {M ρ : ℝ} (hω0 : ω 0 = 1)
    (hM : 1 ≤ M) (hρ : 1 ≤ ρ)
    (hω : ∀ m : ℕ, 1 ≤ m → |ω m| ≤ M * ρ ^ m) (lam : ℝ) (m : ℕ) :
    |mobxiiThetaCoeff ω lam m| ≤ (((|lam| + 1) * M + 1) * ρ) ^ m := by
  have hM0 : 0 ≤ M := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  set B : ℝ := (|lam| + 1) * M + 1
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp [hω0]
    | succ k =>
      rw [mobxiiThetaCoeff_succ, hω0, mul_one, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
      have hnum :
          |∑ q ∈ Finset.range (k + 1),
              (lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
                mobxiiThetaCoeff ω lam q * ω (k + 1 - q)| ≤
            (k + 1 : ℝ) * ((|lam| + 1) * M * ρ ^ (k + 1) *
              ∑ q ∈ Finset.range (k + 1), B ^ q) := by
        calc
          |∑ q ∈ Finset.range (k + 1),
              (lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
                mobxiiThetaCoeff ω lam q * ω (k + 1 - q)|
            ≤ ∑ q ∈ Finset.range (k + 1),
                |(lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
                  mobxiiThetaCoeff ω lam q * ω (k + 1 - q)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Finset.range (k + 1),
                ((|lam| + 1) * (k + 1 : ℝ)) * (B * ρ) ^ q * (M * ρ ^ (k + 1 - q)) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hqk : q < k + 1 := Finset.mem_range.mp hq
              have hq_le : (q : ℝ) ≤ (k : ℝ) + 1 := by
                have h1 : (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hqk.le
                simpa [Nat.cast_add, Nat.cast_one] using h1
              have hsub_nonneg : 0 ≤ (k + 1 : ℝ) - (q : ℝ) := sub_nonneg.mpr hq_le
              have hsub_le : (k + 1 : ℝ) - (q : ℝ) ≤ (k + 1 : ℝ) :=
                sub_le_self _ (Nat.cast_nonneg q)
              have hcoef :
                  |lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ)| ≤
                    (|lam| + 1) * (k + 1 : ℝ) := by
                have hsplit :
                    lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ) =
                      lam * ((k + 1 : ℝ) - (q : ℝ)) - (q : ℝ) := by ring
                rw [hsplit]
                calc
                  |lam * ((k + 1 : ℝ) - (q : ℝ)) - (q : ℝ)|
                    ≤ |lam * ((k + 1 : ℝ) - (q : ℝ))| + |(q : ℝ)| := abs_sub _ _
                  _ = |lam| * ((k + 1 : ℝ) - (q : ℝ)) + (q : ℝ) := by
                      rw [abs_mul, abs_of_nonneg hsub_nonneg,
                        abs_of_nonneg (a := (q : ℝ)) (Nat.cast_nonneg q)]
                  _ ≤ |lam| * (k + 1 : ℝ) + (k + 1 : ℝ) :=
                      add_le_add (mul_le_mul_of_nonneg_left hsub_le (abs_nonneg lam)) hq_le
                  _ = (|lam| + 1) * (k + 1 : ℝ) := by ring
              rw [abs_mul, abs_mul]
              have hθ_q := ih q hqk
              have hω_q := hω (k + 1 - q) (by omega)
              exact mul_le_mul (mul_le_mul hcoef hθ_q (abs_nonneg _) (by positivity))
                hω_q (abs_nonneg _) (by positivity)
          _ = (k + 1 : ℝ) * ((|lam| + 1) * M * ρ ^ (k + 1) *
                ∑ q ∈ Finset.range (k + 1), B ^ q) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hqk : q ≤ k + 1 := (Finset.mem_range.mp hq).le
              have hpow : (B * ρ) ^ q * ρ ^ (k + 1 - q) = B ^ q * ρ ^ (k + 1) := by
                rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hqk]
              calc
                (|lam| + 1) * (k + 1 : ℝ) * (B * ρ) ^ q * (M * ρ ^ (k + 1 - q))
                  = (k + 1 : ℝ) * (|lam| + 1) * M * ((B * ρ) ^ q * ρ ^ (k + 1 - q)) := by ring
                _ = (k + 1 : ℝ) * ((|lam| + 1) * M * ρ ^ (k + 1) * B ^ q) := by
                  rw [hpow]
                  ring
      have hdiv :
          |∑ q ∈ Finset.range (k + 1),
              (lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
                mobxiiThetaCoeff ω lam q * ω (k + 1 - q)| / (k + 1 : ℝ) ≤
            (|lam| + 1) * M * ρ ^ (k + 1) * ∑ q ∈ Finset.range (k + 1), B ^ q := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hgeom : (B - 1) * ∑ q ∈ Finset.range (k + 1), B ^ q = B ^ (k + 1) - 1 := by
        simpa using mul_geom_sum B (k + 1)
      have hB_sub : B - 1 = (|lam| + 1) * M := by dsimp [B]; ring
      rw [hB_sub] at hgeom
      calc
        |∑ q ∈ Finset.range (k + 1),
            (lam * (k + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
              mobxiiThetaCoeff ω lam q * ω (k + 1 - q)| / (k + 1 : ℝ)
          ≤ ρ ^ (k + 1) * ((|lam| + 1) * M * ∑ q ∈ Finset.range (k + 1), B ^ q) := by
            linarith
        _ = ρ ^ (k + 1) * (B ^ (k + 1) - 1) := by rw [hgeom]
        _ ≤ ρ ^ (k + 1) * B ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 _)
        _ = (B * ρ) ^ (k + 1) := by rw [mul_pow]; ring

/-- Analytic power-of-power-series theorem: if $\omega_0 = 1$ and $|\omega_m| \le M \rho^m$ for
$m \ge 1$, then on any open interval $(-r, r)$ where $S_\omega(u) = \sum_{m=0}^\infty \omega_m u^m$
is strictly positive and $r \cdot ((|\lambda| + 1) M + 1) \rho < 1$, the series
$\sum_{m=0}^\infty \vartheta_m u^m$ converges to $(S_\omega(u))^\lambda$. -/
theorem hasSum_mobxiiThetaCoeff_eq_rpow_of_geom_bound {ω : ℕ → ℝ} {M ρ : ℝ}
    (hω0 : ω 0 = 1) (hM : 1 ≤ M) (hρ : 1 ≤ ρ)
    (hω : ∀ m : ℕ, 1 ≤ m → |ω m| ≤ M * ρ ^ m) (lam : ℝ)
    {r : ℝ} (hr_pos : 0 < r) (hrB : r * (((|lam| + 1) * M + 1) * ρ) < 1)
    (hS_pos : ∀ y ∈ Set.Ioo (-r) r, 0 < ∑' m : ℕ, ω m * y ^ m)
    {u : ℝ} (hu : |u| < r) :
    HasSum (fun m : ℕ ↦ mobxiiThetaCoeff ω lam m * u ^ m)
      ((∑' m : ℕ, ω m * u ^ m) ^ lam) := by
  have hM0 : 0 ≤ M := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  set B : ℝ := (|lam| + 1) * M + 1
  have hB_ge : 1 ≤ B := by
    dsimp [B]
    have : 0 ≤ (|lam| + 1) * M := by positivity
    linarith
  have hrρ : r * ρ < 1 := by
    have hle : r * ρ ≤ r * (B * ρ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hr_pos.le
    linarith
  have hω_all : ∀ m : ℕ, |ω m| ≤ M * ρ ^ m := by
    intro m
    cases m with
    | zero =>
      rw [hω0, pow_zero, mul_one, abs_one]
      exact hM
    | succ k =>
      exact hω (k + 1) (by omega)
  have hθ_all : ∀ m : ℕ, |mobxiiThetaCoeff ω lam m| ≤ 1 * (B * ρ) ^ m := by
    intro m
    rw [one_mul]
    exact abs_mobxiiThetaCoeff_le_geom hω0 hM hρ hω lam m
  let Sω : ℝ → ℝ := fun y ↦ ∑' m : ℕ, ω m * y ^ m
  let Sθ : ℝ → ℝ := fun y ↦ ∑' m : ℕ, mobxiiThetaCoeff ω lam m * y ^ m
  let F : ℝ → ℝ := fun y ↦ Sθ y * (Sω y) ^ (-lam)
  have hdiff_F : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt F 0 y := by
    intro y hy
    have hy_abs : |y| < r := abs_lt.mpr hy
    obtain ⟨hdω, _, hsr_ω⟩ := hasDerivAt_tsum_powerSeries_of_geom_bound
      hρ0 hω_all hr_pos hrρ hy_abs
    obtain ⟨hdθ, _, hsr_θ⟩ := hasDerivAt_tsum_powerSeries_of_geom_bound
      (by positivity : (0 : ℝ) ≤ B * ρ) hθ_all hr_pos hrB hy_abs
    have hsum_ω_norm : Summable (fun m : ℕ ↦ ‖ω m * y ^ m‖) := by
      have hyρ_lt : |y| * ρ < 1 :=
        (mul_le_mul_of_nonneg_right hy_abs.le hρ0).trans_lt hrρ
      have hgeom : Summable (fun m : ℕ ↦ M * (|y| * ρ) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) hyρ_lt).mul_left M
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_comm (|y| ^ m), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hω_all m) (pow_nonneg (abs_nonneg y) m)
    have hsum_θ_norm : Summable (fun m : ℕ ↦ ‖mobxiiThetaCoeff ω lam m * y ^ m‖) := by
      have hyB_lt : |y| * (B * ρ) < 1 :=
        (mul_le_mul_of_nonneg_right hy_abs.le (by positivity)).trans_lt hrB
      have hgeom : Summable (fun m : ℕ ↦ (|y| * (B * ρ)) ^ m) :=
        summable_geometric_of_lt_one (by positivity) hyB_lt
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_comm (|y| ^ m)]
      have h1 := hθ_all m
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg y) m)
    have hsum_dω_norm : Summable (fun m : ℕ ↦ ‖(m + 1 : ℝ) * ω (m + 1) * y ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsr_ω
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs.le m) (abs_nonneg _)
    have hsum_dθ_norm :
        Summable (fun m : ℕ ↦ ‖(m + 1 : ℝ) * mobxiiThetaCoeff ω lam (m + 1) * y ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsr_θ
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs.le m) (abs_nonneg _)
    have hode :
        Sω y * (∑' m : ℕ, (m + 1 : ℝ) * mobxiiThetaCoeff ω lam (m + 1) * y ^ m) =
          lam * Sθ y * (∑' m : ℕ, (m + 1 : ℝ) * ω (m + 1) * y ^ m) := by
      dsimp [Sω, Sθ]
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_ω_norm hsum_dθ_norm,
        mul_assoc, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_θ_norm hsum_dω_norm,
        ← tsum_mul_left]
      congr 1
      ext k
      have hlhs :
          ∑ i ∈ Finset.range (k + 1),
            (ω i * y ^ i) *
              ((((k - i : ℕ) : ℝ) + 1) * mobxiiThetaCoeff ω lam (k - i + 1) * y ^ (k - i)) =
          (∑ q ∈ Finset.range (k + 1),
            ω (k - q) * ((q + 1 : ℝ) * mobxiiThetaCoeff ω lam (q + 1))) * y ^ k := by
        rw [Finset.sum_mul]
        conv_lhs => rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have h1 : k + 1 - 1 - q = k - q := by omega
        have h2 : k - (k - q) = q := Nat.sub_sub_self hqk
        rw [h1, h2]
        have hy_pow : y ^ (k - q) * y ^ q = y ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hqk]
        calc
          ω (k - q) * y ^ (k - q) * (((q : ℝ) + 1) * mobxiiThetaCoeff ω lam (q + 1) * y ^ q)
            = ω (k - q) * (((q : ℝ) + 1) * mobxiiThetaCoeff ω lam (q + 1)) *
                (y ^ (k - q) * y ^ q) := by ring
          _ = ω (k - q) * (((q : ℝ) + 1) * mobxiiThetaCoeff ω lam (q + 1)) * y ^ k := by
              rw [hy_pow]
      have hrhs :
          lam * ∑ q ∈ Finset.range (k + 1),
            (mobxiiThetaCoeff ω lam q * y ^ q) *
              ((((k - q : ℕ) : ℝ) + 1) * ω (k - q + 1) * y ^ (k - q)) =
          (lam * ∑ q ∈ Finset.range (k + 1),
            mobxiiThetaCoeff ω lam q * (((k - q + 1 : ℕ) : ℝ) * ω (k + 1 - q))) * y ^ k := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hidx : k - q + 1 = k + 1 - q := by omega
        have hy_pow : y ^ q * y ^ (k - q) = y ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hqk]
        have hcast : ((k - q + 1 : ℕ) : ℝ) = ((k - q : ℕ) : ℝ) + 1 := by push_cast; rfl
        rw [hcast, ← hidx]
        calc
          mobxiiThetaCoeff ω lam q * y ^ q *
              ((((k - q : ℕ) : ℝ) + 1) * ω (k - q + 1) * y ^ (k - q))
            = mobxiiThetaCoeff ω lam q * ((((k - q : ℕ) : ℝ) + 1) * ω (k - q + 1)) *
                (y ^ q * y ^ (k - q)) := by ring
          _ = mobxiiThetaCoeff ω lam q * ((((k - q : ℕ) : ℝ) + 1) * ω (k - q + 1)) * y ^ k := by
              rw [hy_pow]
      rw [hlhs, hrhs,
        sum_omega_mul_deriv_mobxiiThetaCoeff ω (by rw [hω0]; exact one_ne_zero) lam k]
    have hSy_pos : 0 < Sω y := hS_pos y hy
    have hdrpow : HasDerivAt (fun z : ℝ ↦ (Sω z) ^ (-lam))
        ((∑' m : ℕ, (m + 1 : ℝ) * ω (m + 1) * y ^ m) * (-lam) * (Sω y) ^ (-lam - 1)) y :=
      hdω.rpow_const (Or.inl hSy_pos.ne')
    have hprod := hdθ.mul hdrpow
    have hzero :
        (∑' m : ℕ, (m + 1 : ℝ) * mobxiiThetaCoeff ω lam (m + 1) * y ^ m) * (Sω y) ^ (-lam) +
          Sθ y * ((∑' m : ℕ, (m + 1 : ℝ) * ω (m + 1) * y ^ m) * (-lam) *
            (Sω y) ^ (-lam - 1)) = 0 := by
      have hpow_split : (Sω y) ^ (-lam) = Sω y * (Sω y) ^ (-lam - 1) := by
        conv_lhs => rw [show -lam = 1 + (-lam - 1) by ring]
        rw [Real.rpow_add hSy_pos, Real.rpow_one]
      rw [hpow_split]
      calc
        (∑' m : ℕ, (m + 1 : ℝ) * mobxiiThetaCoeff ω lam (m + 1) * y ^ m) *
            (Sω y * (Sω y) ^ (-lam - 1)) +
          Sθ y * ((∑' m : ℕ, (m + 1 : ℝ) * ω (m + 1) * y ^ m) * (-lam) *
            (Sω y) ^ (-lam - 1))
          = (Sω y * (∑' m : ℕ, (m + 1 : ℝ) * mobxiiThetaCoeff ω lam (m + 1) * y ^ m) -
              lam * Sθ y * (∑' m : ℕ, (m + 1 : ℝ) * ω (m + 1) * y ^ m)) *
              (Sω y) ^ (-lam - 1) := by ring
        _ = 0 := by rw [hode, sub_self, zero_mul]
    rwa [hzero] at hprod
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hu_mem : u ∈ Set.Ioo (-r) r := abs_lt.mp hu
  have hconst : F u = F 0 := by
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hdiff_F y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hdiff_F y hy).deriv) hu_mem h0_mem
  have hSω0 : Sω 0 = 1 := by
    dsimp [Sω]
    rw [tsum_eq_single 0]
    · simp [hω0]
    · intro m hm
      simp [zero_pow hm]
  have hSθ0 : Sθ 0 = 1 := by
    dsimp [Sθ]
    rw [tsum_eq_single 0]
    · simp [hω0]
    · intro m hm
      simp [zero_pow hm]
  have hF0 : F 0 = 1 := by
    dsimp [F]
    rw [hSω0, hSθ0, Real.one_rpow, mul_one]
  have hSu_pos : 0 < Sω u := hS_pos u hu_mem
  have hSθ_eq : Sθ u = (Sω u) ^ lam := by
    have hFu : Sθ u * (Sω u) ^ (-lam) = 1 := hconst.trans hF0
    calc
      Sθ u = Sθ u * ((Sω u) ^ (-lam) * (Sω u) ^ lam) := by
        rw [← Real.rpow_add hSu_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = (Sθ u * (Sω u) ^ (-lam)) * (Sω u) ^ lam := by ring
      _ = (Sω u) ^ lam := by rw [hFu, one_mul]
  have huB_lt : |u| * (B * ρ) < 1 :=
    (mul_le_mul_of_nonneg_right hu.le (by positivity)).trans_lt hrB
  have hsum_θ : Summable (fun m : ℕ ↦ mobxiiThetaCoeff ω lam m * u ^ m) := by
    have hgeom : Summable (fun m : ℕ ↦ (|u| * (B * ρ)) ^ m) :=
      summable_geometric_of_lt_one (by positivity) huB_lt
    refine Summable.of_norm_bounded hgeom fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_comm (|u| ^ m)]
    have h1 := hθ_all m
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg u) m)
  rw [← hSθ_eq]
  exact hsum_θ.hasSum

private lemma abs_mobxiiACoeff_natCast_le (n m : ℕ) :
    |mobxiiACoeff (n : ℝ) m| ≤ (3 : ℝ) ^ n := by
  rw [mobxiiACoeff_def]
  calc
    |∑ p ∈ mobxiiIndexSet m,
        (-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose (n : ℝ) p.1 *
          (Nat.choose p.1 p.2 : ℝ)|
      ≤ ∑ p ∈ mobxiiIndexSet m,
          |(-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose (n : ℝ) p.1 *
            (Nat.choose p.1 p.2 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
          (Nat.choose n p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ) := by
        have hsub :
            ∑ p ∈ (mobxiiIndexSet m).filter (fun p ↦ p.1 ≤ n),
              |(-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose (n : ℝ) p.1 *
                (Nat.choose p.1 p.2 : ℝ)| =
            ∑ p ∈ mobxiiIndexSet m,
              |(-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose (n : ℝ) p.1 *
                (Nat.choose p.1 p.2 : ℝ)| := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          rw [Finset.mem_filter, not_and] at hnot
          have hgt : n < p.1 := Nat.lt_of_not_ge (hnot hp)
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt]
          simp
        rw [← hsub]
        have hsub2 : (mobxiiIndexSet m).filter (fun p ↦ p.1 ≤ n) ⊆
            (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hsum, hle⟩ := mem_mobxiiIndexSet.mp hp.1
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨by omega, by omega⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ ↦ by positivity)).trans ?_
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [Ring.choose_natCast, abs_mul, abs_mul, abs_mul]
        have h1 : |(-1 : ℝ) ^ p.1| = 1 := by simp
        have h2 : |(2 : ℝ) ^ (-(p.1 : ℤ))| ≤ 1 := by
          rw [abs_of_pos (by positivity), zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        rw [h1, one_mul,
          abs_of_nonneg (a := (Nat.choose n p.1 : ℝ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := (Nat.choose p.1 p.2 : ℝ)) (Nat.cast_nonneg _)]
        have hprod_nonneg : 0 ≤ (Nat.choose n p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ) := by positivity
        calc
          |(2 : ℝ) ^ (-(p.1 : ℤ))| * (Nat.choose n p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ)
            = |(2 : ℝ) ^ (-(p.1 : ℤ))| *
                ((Nat.choose n p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ)) := by ring
          _ ≤ 1 * ((Nat.choose n p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 hprod_nonneg
          _ = (Nat.choose n p.1 : ℝ) * (Nat.choose p.1 p.2 : ℝ) := one_mul _
    _ = (3 : ℝ) ^ n := by
        rw [Finset.sum_product]
        have hinner : ∀ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * (Nat.choose i j : ℝ) =
              (Nat.choose n i : ℝ) * (2 : ℝ) ^ i := by
          intro i hi
          rw [← Finset.mul_sum]
          congr 1
          have hi_le : i + 1 ≤ n + 1 := by
            have := Finset.mem_range.mp hi
            omega
          rw [← Finset.sum_subset (Finset.range_mono hi_le)]
          · exact_mod_cast Nat.sum_range_choose i
          · intro j _ hj
            rw [Finset.mem_range, not_lt] at hj
            simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]
        rw [Finset.sum_congr rfl hinner]
        have hbin := add_pow (2 : ℝ) (1 : ℝ) n
        have h3 : (2 : ℝ) + 1 = 3 := by norm_num
        rw [h3] at hbin
        rw [hbin]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Convergent MOBXII-G power-series and $\text{exp-G}$ density mixture theorem for general
natural shape parameters $\tau = n \ge 1$ and arbitrary $\lambda \in \mathbb{R}$:
there exists a positive convergence radius $r_{n, \lambda} \in (0, 1]$ such that:
1. $\sum_{m=0}^\infty (m + 1) |\varphi_{m+1}(n, \lambda)| r^m < \infty$ for every $0 \le r < r_{n,
   \lambda}$;
2. On $0 < G(x) < r_{n, \lambda}$, `mobxiiCdf G n lam x` equals
   $1 - (\sum_{m=0}^\infty \omega_m(n) G(x)^m)^\lambda$;
3. On $0 < G(x) < r_{n, \lambda}$, $\sum_{m=0}^\infty \vartheta_m(n, \lambda) G(x)^m$ converges to
   `1 - mobxiiCdf G n lam x`;
4. On $0 < G(x) < r_{n, \lambda}$ where $G$ has derivative $g(x)$ at $x$,
   $\sum_{m=0}^\infty \varphi_{m+1}(n, \lambda) \pi_{m+1}(x)$ converges to
   `mobxiiPdf G g n lam x`. -/
theorem exists_pos_radius_mobxiiNatCast_expansions {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ r : ℝ, 0 ≤ r → r < r₀ →
        Summable (fun m : ℕ ↦ (m + 1 : ℝ) * |mobxiiFamilyPhiCoeff (n : ℝ) lam (m + 1)| * r ^ m)) ∧
      (∀ (G : ℝ → ℝ) (x : ℝ), 0 < G x → G x < r₀ →
        mobxiiCdf G (n : ℝ) lam x =
          1 - (∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) m * G x ^ m) ^ lam ∧
        HasSum (fun m : ℕ ↦ mobxiiFamilyThetaCoeff (n : ℝ) lam m * G x ^ m)
          (1 - mobxiiCdf G (n : ℝ) lam x)) ∧
      (∀ (G g : ℝ → ℝ) (x : ℝ), 0 < G x → G x < r₀ → HasDerivAt G (g x) x →
        HasSum (fun m : ℕ ↦ mobxiiFamilyPhiCoeff (n : ℝ) lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)
          (mobxiiPdf G g (n : ℝ) lam x)) := by
  set M : ℝ := (3 : ℝ) ^ n
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  set C : ℝ := M + 1
  have hC : 1 ≤ C := by linarith
  set ρω : ℝ := C + 1
  have hρω : 1 ≤ ρω := by dsimp [ρω]; linarith
  set B : ℝ := (|lam| + 1) * M + 1
  set ρθ : ℝ := B * ρω
  have hρθ_pos : 0 < ρθ := by dsimp [ρθ, B]; positivity
  set r₀ : ℝ := min (1 / 2) (1 / (2 * (M + 1) * ρθ))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_le_one : r₀ ≤ 1 := hr₀_le_half.trans (by norm_num)
  have hr₀_ρθ : r₀ * ρθ < 1 := by
    have hle : r₀ ≤ 1 / (2 * (M + 1) * ρθ) := min_le_right _ _
    have h1 : r₀ * ρθ ≤ ρθ / (2 * (M + 1) * ρθ) := by
      calc
        r₀ * ρθ ≤ (1 / (2 * (M + 1) * ρθ)) * ρθ := mul_le_mul_of_nonneg_right hle hρθ_pos.le
        _ = ρθ / (2 * (M + 1) * ρθ) := by ring
    have h2 : ρθ / (2 * (M + 1) * ρθ) = 1 / (2 * (M + 1)) := by
      rw [one_div]
      exact div_mul_cancel_right₀ hρθ_pos.ne' (2 * (M + 1))
    rw [h2] at h1
    have h3 : 1 / (2 * (M + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hd0 : mobxiiFamilyDCoeff (n : ℝ) 0 = 1 := mobxiiFamilyDCoeff_natCast_zero hn
  have ha_bd : ∀ m : ℕ, |mobxiiACoeff (n : ℝ) m| ≤ M * (1 : ℝ) ^ m := by
    intro m
    rw [one_pow, mul_one]
    exact abs_mobxiiACoeff_natCast_le n m
  have hd_bd : ∀ m : ℕ, 1 ≤ m → |mobxiiFamilyDCoeff (n : ℝ) m| ≤ C * (1 : ℝ) ^ m := by
    intro m _
    rw [one_pow, mul_one, mobxiiFamilyDCoeff_apply]
    calc
      |mobxiiACoeff (n : ℝ) m + mobxiiBCoeff (n : ℝ) m|
        ≤ |mobxiiACoeff (n : ℝ) m| + |mobxiiBCoeff (n : ℝ) m| := abs_add_le _ _
      _ ≤ M + 1 := by
          have hb : |mobxiiBCoeff (n : ℝ) m| ≤ 1 := by
            rw [mobxiiBCoeff_natCast]
            split_ifs <;> norm_num
          linarith [abs_mobxiiACoeff_natCast_le n m]
  have hω0 : mobxiiFamilyOmegaCoeff (n : ℝ) 0 = 1 := by
    rw [mobxiiFamilyOmegaCoeff_apply, mobxiiOmegaCoeff_zero, mobxiiACoeff_zero, hd0, div_one]
  have hω_bd : ∀ m : ℕ, |mobxiiFamilyOmegaCoeff (n : ℝ) m| ≤ M * ρω ^ m := by
    intro m
    rw [mobxiiFamilyOmegaCoeff_apply]
    simpa [ρω] using abs_mobxiiOmegaCoeff_le_geom hd0 hM hC le_rfl ha_bd hd_bd m
  have hθ_bd : ∀ m : ℕ, |mobxiiFamilyThetaCoeff (n : ℝ) lam m| ≤ 1 * ρθ ^ m := by
    intro m
    rw [one_mul, mobxiiFamilyThetaCoeff_apply]
    exact abs_mobxiiThetaCoeff_le_geom hω0 hM hρω (fun k _ ↦ hω_bd k) lam m
  have hSω_pos : ∀ y ∈ Set.Ioo (-r₀) r₀,
      0 < ∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) m * y ^ m := by
    intro y hy
    have hy_abs : |y| < r₀ := abs_lt.mpr hy
    have hy_ρω : |y| * ρω ≤ 1 / (2 * (M + 1)) := by
      have hle : r₀ ≤ 1 / (2 * (M + 1) * ρθ) := min_le_right _ _
      have hB_ge : 1 ≤ B := by
        dsimp [B]
        have : 0 ≤ (|lam| + 1) * M := by positivity
        linarith
      have hρω_le : ρω ≤ ρθ := by dsimp [ρθ]; nlinarith
      calc
        |y| * ρω ≤ r₀ * ρθ := mul_le_mul hy_abs.le hρω_le (by positivity) hr₀_pos.le
        _ ≤ (1 / (2 * (M + 1) * ρθ)) * ρθ := mul_le_mul_of_nonneg_right hle hρθ_pos.le
        _ = 1 / (2 * (M + 1)) := by field_simp [hρθ_pos.ne']
    have hy_ρω_lt : |y| * ρω < 1 := by
      have : 1 / (2 * (M + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hsum_ω : Summable (fun m : ℕ ↦ mobxiiFamilyOmegaCoeff (n : ℝ) m * y ^ m) := by
      have hg : Summable (fun m : ℕ ↦ M * (|y| * ρω) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) hy_ρω_lt).mul_left M
      refine Summable.of_norm_bounded hg fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_comm (|y| ^ m), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hω_bd m) (pow_nonneg (abs_nonneg y) m)
    rw [hsum_ω.tsum_eq_zero_add, hω0, pow_zero, mul_one]
    have htail : |∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) (m + 1) * y ^ (m + 1)| ≤
        M * (|y| * ρω) / (1 - |y| * ρω) := by
      have hg : HasSum (fun m : ℕ ↦ M * (|y| * ρω) ^ (m + 1))
          (M * (|y| * ρω) * (1 - |y| * ρω)⁻¹) := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
          (hasSum_geometric_of_lt_one (by positivity) hy_ρω_lt).mul_left (M * (|y| * ρω))
      have hnorm_sum : Summable (fun m : ℕ ↦
          ‖mobxiiFamilyOmegaCoeff (n : ℝ) (m + 1) * y ^ (m + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg.summable
        rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_comm (|y| ^ (m + 1)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hω_bd (m + 1)) (pow_nonneg (abs_nonneg y) (m + 1))
      calc
        |∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) (m + 1) * y ^ (m + 1)|
          ≤ ∑' m : ℕ, ‖mobxiiFamilyOmegaCoeff (n : ℝ) (m + 1) * y ^ (m + 1)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' m : ℕ, M * (|y| * ρω) ^ (m + 1) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) hnorm_sum hg.summable
            rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, mul_comm (|y| ^ (m + 1)), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hω_bd (m + 1)) (pow_nonneg (abs_nonneg y) (m + 1))
        _ = M * (|y| * ρω) / (1 - |y| * ρω) := by
            rw [hg.tsum_eq, div_eq_mul_inv]
    have hsmall : M * (|y| * ρω) / (1 - |y| * ρω) < 1 := by
      rw [div_lt_one (by linarith)]
      have : (M + 1) * (|y| * ρω) ≤ 1 / 2 := by
        have hdiv : (M + 1) * (1 / (2 * (M + 1))) = 1 / 2 := by
          field_simp [show M + 1 ≠ 0 by positivity]
        calc
          (M + 1) * (|y| * ρω) ≤ (M + 1) * (1 / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hy_ρω (by positivity)
          _ = 1 / 2 := hdiv
      linarith
    have hlow := neg_abs_le (∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) (m + 1) * y ^ (m + 1))
    linarith
  have hSω_quot : ∀ u : ℝ, 0 ≤ u → u < r₀ →
      ∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) m * u ^ m =
        (1 - u * (1 + u) / 2) ^ n / ((1 - u * (1 + u) / 2) ^ n + u ^ n) := by
    intro u hu₀ hu_lt
    have hu1 : u < 1 := hu_lt.trans_le hr₀_le_one
    have hd_sum := hasSum_mobxiiFamilyDCoeff_natCast_mul_pow n hu₀ hu1
    have ha_sum := hasSum_mobxiiACoeff_mul_pow hu₀ hu1 (n : ℝ)
    rw [Real.rpow_natCast] at ha_sum
    have hu_ρω_lt : u * ρω < 1 := by
      have hB_ge : 1 ≤ B := by
        dsimp [B]
        have : 0 ≤ (|lam| + 1) * M := by positivity
        linarith
      have hρω_le : ρω ≤ ρθ := by dsimp [ρθ]; nlinarith
      calc
        u * ρω ≤ r₀ * ρθ := mul_le_mul hu_lt.le hρω_le (by positivity) hr₀_pos.le
        _ < 1 := hr₀_ρθ
    have hd_norm : Summable (fun m : ℕ ↦ ‖mobxiiFamilyDCoeff (n : ℝ) m * u ^ m‖) := by
      have hg : Summable (fun m : ℕ ↦ C * u ^ m) :=
        (summable_geometric_of_lt_one hu₀ hu1).mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu₀]
      cases m with
      | zero =>
        rw [hd0]
        simp
        linarith
      | succ k =>
        have h := hd_bd (k + 1) (by omega)
        rw [one_pow, mul_one] at h
        exact mul_le_mul_of_nonneg_right h (pow_nonneg hu₀ _)
    have hω_norm : Summable (fun m : ℕ ↦ ‖mobxiiFamilyOmegaCoeff (n : ℝ) m * u ^ m‖) := by
      have hg : Summable (fun m : ℕ ↦ M * (u * ρω) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) hu_ρω_lt).mul_left M
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu₀, mul_pow, mul_comm (u ^ m),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hω_bd m) (pow_nonneg hu₀ m)
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hd_norm hω_norm
    have hcongr :
        (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
          (mobxiiFamilyDCoeff (n : ℝ) k * u ^ k) *
            (mobxiiFamilyOmegaCoeff (n : ℝ) (m - k) * u ^ (m - k))) =
        fun m : ℕ ↦ mobxiiACoeff (n : ℝ) m * u ^ m := by
      ext m
      have hstep :
          ∑ k ∈ Finset.range (m + 1),
            (mobxiiFamilyDCoeff (n : ℝ) k * u ^ k) *
              (mobxiiFamilyOmegaCoeff (n : ℝ) (m - k) * u ^ (m - k)) =
          (∑ k ∈ Finset.range (m + 1),
            mobxiiFamilyDCoeff (n : ℝ) k *
              mobxiiOmegaCoeff (mobxiiACoeff (n : ℝ)) (mobxiiFamilyDCoeff (n : ℝ)) (m - k)) *
            u ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hup : u ^ k * u ^ (m - k) = u ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        rw [mobxiiFamilyOmegaCoeff_apply]
        calc
          mobxiiFamilyDCoeff (n : ℝ) k * u ^ k *
              (mobxiiOmegaCoeff (mobxiiACoeff (n : ℝ)) (mobxiiFamilyDCoeff (n : ℝ)) (m - k) *
                u ^ (m - k))
            = mobxiiFamilyDCoeff (n : ℝ) k *
                mobxiiOmegaCoeff (mobxiiACoeff (n : ℝ)) (mobxiiFamilyDCoeff (n : ℝ)) (m - k) *
                (u ^ k * u ^ (m - k)) := by ring
          _ = mobxiiFamilyDCoeff (n : ℝ) k *
                mobxiiOmegaCoeff (mobxiiACoeff (n : ℝ)) (mobxiiFamilyDCoeff (n : ℝ)) (m - k) *
                u ^ m := by
              rw [hup]
      rw [hstep, sum_mobxiiDCoeff_mul_mobxiiOmegaCoeff _ _ (by rw [hd0]; exact one_ne_zero) m]
    rw [hcongr, ha_sum.tsum_eq, hd_sum.tsum_eq] at hprod
    have hden_pos : 0 < (1 - u * (1 + u) / 2) ^ n + u ^ n := by
      have h1 : 0 < 1 - u * (1 + u) / 2 := by nlinarith
      exact add_pos_of_pos_of_nonneg (pow_pos h1 n) (pow_nonneg hu₀ n)
    rw [eq_div_iff hden_pos.ne', mul_comm]
    exact hprod
  refine ⟨r₀, hr₀_pos, hr₀_le_one, ?_, ?_, ?_⟩
  · intro r hr₀_ge hr_lt
    set s : ℝ := (r + r₀) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hrs : r < s := by dsimp [s]; linarith
    have hs_ρθ : s * ρθ < 1 :=
      (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) hρθ_pos.le).trans_lt hr₀_ρθ
    obtain ⟨_, _, hsum_s⟩ := hasDerivAt_tsum_powerSeries_of_geom_bound
      hρθ_pos.le hθ_bd hs_pos hs_ρθ (u := 0) (by simpa using hs_pos)
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum_s
    rw [mobxiiFamilyPhiCoeff_apply, mobxiiPhiCoeff_apply, abs_neg,
      ← mobxiiFamilyThetaCoeff_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀_ge hrs.le m) (by positivity)
  · intro G x hGx₀ hGx_lt
    have heq10 :
        mobxiiCdf G (n : ℝ) lam x =
          1 - (∑' m : ℕ, mobxiiFamilyOmegaCoeff (n : ℝ) m * G x ^ m) ^ lam := by
      rw [mobxiiCdf_eq_ratio_rpow hGx₀ (hGx_lt.trans_le hr₀_le_one) (n : ℝ) lam,
        Real.rpow_natCast, Real.rpow_natCast, hSω_quot (G x) hGx₀.le hGx_lt]
    have hθ_sum := hasSum_mobxiiThetaCoeff_eq_rpow_of_geom_bound
      hω0 hM hρω (fun k _ ↦ hω_bd k) lam hr₀_pos hr₀_ρθ hSω_pos
      (u := G x) (by rwa [abs_of_pos hGx₀])
    simp_rw [← mobxiiFamilyThetaCoeff_apply] at hθ_sum
    rw [heq10]
    exact ⟨rfl, by simpa [sub_sub_cancel] using hθ_sum⟩
  · intro G g x hGx₀ hGx_lt hg
    set s : ℝ := (G x + r₀) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hxs : |G x| < s := by rw [abs_of_pos hGx₀]; dsimp [s]; linarith
    have hs_ρθ : s * ρθ < 1 :=
      (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) hρθ_pos.le).trans_lt hr₀_ρθ
    obtain ⟨hd_θ, hsum_dθ, _⟩ := hasDerivAt_tsum_powerSeries_of_geom_bound
      hρθ_pos.le hθ_bd hs_pos hs_ρθ hxs
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ 1 - ∑' m : ℕ, mobxiiFamilyThetaCoeff (n : ℝ) lam m * G t ^ m)
        (-(∑' m : ℕ, (m + 1 : ℝ) * mobxiiFamilyThetaCoeff (n : ℝ) lam (m + 1) * G x ^ m) * g x)
        x := by
      simpa [neg_mul] using (hd_θ.comp x hg).const_sub 1
    have hev :
        (fun t : ℝ ↦ 1 - ∑' m : ℕ, mobxiiFamilyThetaCoeff (n : ℝ) lam m * G t ^ m) =ᶠ[nhds x]
          mobxiiCdf G (n : ℝ) lam := by
      filter_upwards [hg.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hGx₀ hGx_lt)] with t ht
      have ht_mem : G t ∈ Set.Ioo 0 r₀ := ht
      have hθ_t := hasSum_mobxiiThetaCoeff_eq_rpow_of_geom_bound
        hω0 hM hρω (fun k _ ↦ hω_bd k) lam hr₀_pos hr₀_ρθ hSω_pos
        (u := G t) (by rw [abs_of_pos ht_mem.1]; exact ht_mem.2)
      simp_rw [← mobxiiFamilyThetaCoeff_apply] at hθ_t
      rw [hθ_t.tsum_eq, hSω_quot (G t) ht_mem.1.le ht_mem.2,
        mobxiiCdf_eq_ratio_rpow ht_mem.1 (ht_mem.2.trans_le hr₀_le_one) (n : ℝ) lam,
        Real.rpow_natCast, Real.rpow_natCast]
    have hderiv_eq :
        -(∑' m : ℕ, (m + 1 : ℝ) * mobxiiFamilyThetaCoeff (n : ℝ) lam (m + 1) * G x ^ m) * g x =
          mobxiiPdf G g (n : ℝ) lam x :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique
        (hasDerivAt_mobxiiCdf hGx₀ (hGx_lt.trans_le hr₀_le_one) hg)
    have hmul := (hsum_dθ.neg).mul_right (g x)
    rw [hderiv_eq] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    rw [mobxiiFamilyPhiCoeff_apply, mobxiiPhiCoeff_apply, ← mobxiiFamilyThetaCoeff_apply,
      expGPdf_apply, show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
    ring

end Papers.arxiv_2510_17567
