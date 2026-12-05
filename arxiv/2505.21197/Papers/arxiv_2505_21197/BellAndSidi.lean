module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Frixione, "Some identities which
   involve Stirling numbers", arXiv:2505.21197 (v1), https://arxiv.org/abs/2505.21197v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.EulerTreeSeries
public import PaperLib.Combinatorics.Enumerative.BellPartialFraction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2505_21197.StirlingSecondBasic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 3 Part 3: Complete Bell Polynomials, Partial Fractions, and Sidi EGFs

This module formalizes the third part of Section 3 (`strid.tex:694-829`) of Stefano Frixione,
*Some identities which involve Stirling numbers* (`arXiv:2505.21197v1`), developing the
convergent generating function $\widehat{C}(t; q, m, \alpha)$, its complete Bell polynomial
representation (`\ref{hcwBj}`), the single-factor Gamma and limit formula (`\ref{Bellj0}`), the
partial-fraction expansion avoiding $n$-dependent summation limits (`\ref{Bjwgt1}`), the $m = 0$
complete Bell evaluation (`\ref{Bellmeq0}` and `\ref{SS2Bell}`), and Sidi polynomial coefficients
with their bivariate Lambert-$W$ exponential generating function (`\ref{WEGF}` and
`\ref{SS2Sidi}`).

## Main declarations

- `logLinearAux`, `logLinearAux_def`, `logLinearAux_zero_left`, `logLinearAux_zero_mid`,
  `logLinearAux_zero_right`, `iteratedDeriv_logLinearAux`, `iteratedDeriv_logLinearAux_sum`,
  `iteratedDeriv_sum_logLinearAux`: auxiliary logarithmic term $f(t; a, b) = -b \log(1 - a t)$
  and its iterated derivatives at $t = 0$.
- `hatC_hasSum`, `hatC_summable`, `hatC_tsum`, `hatC_hasSum_exp`, `hatC_tsum_eq_exp`:
  analytic convergence of $\widehat{C}(t; q, m, \alpha) = \sum_{j=0}^\infty
  \hat{c}(j, q, m, \alpha) t^j$ on $|t| < (\max(\alpha, q) + 1)^{-1}$.
- `hatC_eq_inv_factorial_mul_completeBellPoly`,
  `hatC_eq_inv_factorial_mul_completeBellPoly_field`,
  `hatC_eq_completeBellPoly_iteratedDeriv`: algebraic and analytic complete Bell representations
  of $\hat{c}(j, q, m, \alpha)$ (`\ref{hcwBj}`).
- `completeBellPoly_factorial_mul_const_mul_pow`, `ascPochhammer_eval_eq_gamma_div`,
  `completeBellPoly_factorial_mul_const_mul_pow_eq_gamma_div`, `tendsto_mul_gamma_div_nhds_one`,
  `completeBellPoly_factorial_mul_pow_one`, `mul_gamma_add_nat_div_gamma_one`: single-factor
  evaluation (`\ref{Bellj0}`).
- `stirlingSecond_eq_alternating_range`, `hatC_eq_partialFraction_sum`: partial-fraction
  expansion of $\hat{c}(j, q, m, \alpha)$ (`\ref{Bjwgt1}`).
- `completeBellPoly_sum_logLinearAux_eq_completeBellPoly`,
  `completeBellPoly_factorial_mul_sum_pow_eq_rat`, `completeBellPoly_factorial_mul_sum_pow_eq`,
  `completeBellPoly_sum_logLinearAux_eq`, `stirlingSecond_eq_completeBellPoly_rat`,
  `stirlingSecond_eq_completeBellPoly`: complete Bell identities (`\ref{Bellmeq0}`,
  `\ref{SS2Bell}`).
- `sidiCoeff`, `sidiCoeff_def`, `stirlingSecond_eq_sum_sidiCoeff`, `sidiCoeff_one`,
  `sidiCoeff_two`, `sidiCoeff_three`, `sidiCoeff_four`: Sidi polynomial coefficients and tables.
- `sidiEGF`, `sidiEGF_def`, `sidiEGF_zero_left`, `sidiEGF_zero_right`, `sidiEGFFormula`,
  `sidiEGFFormula_def`, `sidiEGFFormula_eq_sidiEGF`, `hasSum_sidiEGF`,
  `hasSum_sidiEGF_powerSeries_x`, `iteratedDeriv_x_sidiEGF`, `iteratedDeriv_y_sidiEGF`,
  `iteratedDeriv_sidiEGF_eq_sidiCoeff`, `iteratedDeriv_sidiEGF_swap_eq_sidiCoeff`,
  `stirlingSecond_eq_sidiEGF`, `stirlingSecond_eq_sidiEGF_swap`: bivariate Lambert-$W$ exponential
  generating function (`\ref{WEGF}`) and Stirling evaluation (`\ref{SS2Sidi}`).

## Source correspondence

- `strid.tex:708`--`strid.tex:736`: `logLinearAux`, `hatC_hasSum`,
  `hatC_tsum_eq_exp`, `iteratedDeriv_logLinearAux`, `hatC_eq_inv_factorial_mul_completeBellPoly`,
  `hatC_eq_completeBellPoly_iteratedDeriv`.
- `strid.tex:739`--`strid.tex:743`:
  `completeBellPoly_factorial_mul_const_mul_pow`, `ascPochhammer_eval_eq_gamma_div`,
  `completeBellPoly_factorial_mul_const_mul_pow_eq_gamma_div`, `tendsto_mul_gamma_div_nhds_one`,
  `completeBellPoly_factorial_mul_pow_one`.
- `strid.tex:747`--`strid.tex:760`: `hatC_eq_partialFraction_sum`.
- `strid.tex:773`--`strid.tex:814`:
  `completeBellPoly_sum_logLinearAux_eq`, `stirlingSecond_eq_completeBellPoly`, `sidiCoeff`,
  `sidiCoeff_one`, `sidiCoeff_two`, `sidiCoeff_three`, `sidiCoeff_four`.
- `strid.tex:816`--`strid.tex:828`: `sidiEGF`,
  `sidiEGFFormula`, `sidiEGFFormula_eq_sidiEGF`, `hasSum_sidiEGF`,
  `hasSum_sidiEGF_powerSeries_x`, `iteratedDeriv_sidiEGF_eq_sidiCoeff`,
  `iteratedDeriv_sidiEGF_swap_eq_sidiCoeff`, `stirlingSecond_eq_sidiEGF`,
  `stirlingSecond_eq_sidiEGF_swap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21197

open Finset Filter
open scoped Topology

/-! ### Convergent generating function `\widehat{C}`, `logLinearAux`, and `hcwBj` -/

section ConvergentGFAndBell

/-- Auxiliary logarithmic function $f(t; a, b) = -b \log(1 - a t)$. -/
@[expose] noncomputable def logLinearAux (t a b : ℝ) : ℝ :=
  -b * Real.log (1 - a * t)

/-- Definitional unfolding of `logLinearAux`. -/
theorem logLinearAux_def (t a b : ℝ) :
    logLinearAux t a b = -b * Real.log (1 - a * t) :=
  rfl

@[simp, grind =]
theorem logLinearAux_zero_left (a b : ℝ) : logLinearAux 0 a b = 0 := by
  simp [logLinearAux_def]

@[simp, grind =]
theorem logLinearAux_zero_mid (t b : ℝ) : logLinearAux t 0 b = 0 := by
  simp [logLinearAux_def]

@[simp, grind =]
theorem logLinearAux_zero_right (t a : ℝ) : logLinearAux t a 0 = 0 := by
  simp [logLinearAux_def]

private lemma iteratedDeriv_zero_of_hasSum {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℝ) * c n := by
  have hfps : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine hf.mono fun z hz ↦ ?_
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hz
  obtain ⟨r, hr⟩ := hfps
  have hsmul := hr.factorial_smul (1 : ℝ) n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hsmul
  exact hsmul.symm

private lemma hasSum_logLinearAux {t a b : ℝ} (hat : |a * t| < 1) :
    HasSum (fun p : ℕ ↦ (if p = 0 then 0 else b * a ^ p / (p : ℝ)) * t ^ p)
      (logLinearAux t a b) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, zero_mul, sub_zero, Nat.add_one_ne_zero,
    Nat.cast_add, Nat.cast_one]
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hat).mul_left b
  rw [logLinearAux_def, show -b * Real.log (1 - a * t) = b * -Real.log (1 - a * t) by ring]
  refine hlog.congr_fun fun p ↦ ?_
  rw [mul_pow]
  ring

private lemma eventually_hasSum_logLinearAux (a b : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasSum (fun p : ℕ ↦ (if p = 0 then 0 else b * a ^ p / (p : ℝ)) * t ^ p)
        (logLinearAux t a b) := by
  have hopen : IsOpen {t : ℝ | |a * t| < 1} :=
    isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
  exact eventually_of_mem (hopen.mem_nhds (by simp)) fun _ ht ↦ hasSum_logLinearAux ht

/-- Iterated derivative of `logLinearAux t a b` at $t = 0$:
`iteratedDeriv p (fun t ↦ logLinearAux t a b) 0 = (p - 1)! * b * a ^ p` for $p \ge 1$ and $0$ at
$p = 0$. -/
theorem iteratedDeriv_logLinearAux (p : ℕ) (a b : ℝ) :
    iteratedDeriv p (fun t ↦ logLinearAux t a b) 0 =
      if p = 0 then 0 else ((p - 1).factorial : ℝ) * b * a ^ p := by
  rw [iteratedDeriv_zero_of_hasSum (eventually_hasSum_logLinearAux a b) p]
  cases p with
  | zero => simp
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

/-- Iterated derivative at $t = 0$ of
`logLinearAux t (alpha + 1) m + ∑ i, logLinearAux t (i.1 + 1) 1`: equals
`(p - 1)! * (m * (alpha + 1)^p + ∑ i, (i.1 + 1)^p)` for `p ≥ 1` and `0` at `p = 0`. -/
theorem iteratedDeriv_logLinearAux_sum (p q m alpha : ℕ) :
    iteratedDeriv p
        (fun t ↦ logLinearAux t (alpha + 1) m +
          ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) 0 =
      if p = 0 then 0
      else ((p - 1).factorial : ℝ) *
        ((m : ℝ) * (alpha + 1 : ℝ) ^ p + ∑ i : Fin (q + 1), (i.1 + 1 : ℝ) ^ p) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasSum
        (fun p : ℕ ↦
          ((if p = 0 then 0 else (m : ℝ) * (alpha + 1 : ℝ) ^ p / (p : ℝ)) +
            ∑ i : Fin (q + 1),
              if p = 0 then 0 else (1 : ℝ) * (i.1 + 1 : ℝ) ^ p / (p : ℝ)) * t ^ p)
        (logLinearAux t (alpha + 1) m + ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) := by
    have h0 := eventually_hasSum_logLinearAux (alpha + 1 : ℝ) (m : ℝ)
    have hfin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin (q + 1),
        HasSum (fun p : ℕ ↦ (if p = 0 then 0 else (1 : ℝ) * (i.1 + 1 : ℝ) ^ p / (p : ℝ)) * t ^ p)
          (logLinearAux t (i.1 + 1) 1) :=
      eventually_all.mpr fun i ↦ eventually_hasSum_logLinearAux (i.1 + 1 : ℝ) 1
    filter_upwards [h0, hfin] with t ht0 htfin
    refine (ht0.add (hasSum_sum (s := Finset.univ) fun i _ ↦ htfin i)).congr_fun fun p ↦ ?_
    rw [← sum_mul, ← add_mul]
  rw [iteratedDeriv_zero_of_hasSum hev p]
  cases p with
  | zero => simp
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [← sum_div, ← add_div]
    field_simp

/-- Iterated derivative at $t = 0$ of $\sum_{i=0}^q \mathrm{logLinearAux}(t, i + 1, 1)$:
equals `(p - 1)! * ∑ i, (i.1 + 1)^p` for `p ≥ 1` and `0` at `p = 0`. -/
theorem iteratedDeriv_sum_logLinearAux (p q : ℕ) :
    iteratedDeriv p (fun t ↦ ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) 0 =
      if p = 0 then 0 else ((p - 1).factorial : ℝ) * ∑ i : Fin (q + 1), (i.1 + 1 : ℝ) ^ p := by
  simpa using iteratedDeriv_logLinearAux_sum p q 0 0

private lemma abs_mul_lt_one_of_le_max {a : ℕ} {B t : ℝ} (ha : (a : ℝ) ≤ B)
    (ht : |t| < 1 / (B + 1)) : |(a + 1 : ℝ) * t| < 1 := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpos : (0 : ℝ) < B + 1 := by linarith
  have hle : (a + 1 : ℝ) ≤ B + 1 := by linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (a + 1 : ℝ))]
  calc (a + 1 : ℝ) * |t|
      < (a + 1 : ℝ) * (1 / (B + 1)) := mul_lt_mul_of_pos_left ht (by positivity)
    _ ≤ (B + 1) * (1 / (B + 1)) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 := mul_one_div_cancel hpos.ne'

private lemma hasSum_powerSeries_mul_geom {P : PowerSeries ℚ} {a : ℚ} {t S : ℝ}
    (hP_norm : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n P : ℚ) : ℝ) * t ^ n‖)
    (hP_sum : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n P : ℚ) : ℝ) * t ^ n) S)
    (ha : |(a : ℝ) * t| < 1) :
    Summable (fun n : ℕ ↦
      ‖((PowerSeries.coeff n (P * PowerSeries.mk (fun k ↦ a ^ k)) : ℚ) : ℝ) * t ^ n‖) ∧
    HasSum (fun n : ℕ ↦
        ((PowerSeries.coeff n (P * PowerSeries.mk (fun k ↦ a ^ k)) : ℚ) : ℝ) * t ^ n)
      (S * (1 - (a : ℝ) * t)⁻¹) := by
  let f : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℝ) * t ^ n
  let g : ℕ → ℝ := fun n ↦ (a : ℝ) ^ n * t ^ n
  have hg_eq : g = fun n ↦ ((a : ℝ) * t) ^ n := by ext n; simp [g, mul_pow]
  have hg_norm : Summable fun n ↦ ‖g n‖ := by
    rw [hg_eq]
    have hs := summable_geometric_of_lt_one (abs_nonneg ((a : ℝ) * t)) ha
    simpa only [Real.norm_eq_abs, abs_pow] using hs
  have hg_sum : HasSum g (1 - (a : ℝ) * t)⁻¹ := by
    rw [hg_eq]; exact hasSum_geometric_of_abs_lt_one ha
  have hconv : ∀ n : ℕ,
      ((PowerSeries.coeff n (P * PowerSeries.mk (fun k ↦ a ^ k)) : ℚ) : ℝ) * t ^ n =
        ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k P * PowerSeries.coeff l (PowerSeries.mk fun k ↦ a ^ k)),
      Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_mk, Rat.cast_mul, Rat.cast_pow,
      show t ^ n = t ^ k * t ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    dsimp only [f, g]
    ring
  simp_rw [hconv]
  refine ⟨summable_norm_sum_mul_range_of_summable_norm hP_norm hg_norm, ?_⟩
  rw [← hP_sum.tsum_eq, ← hg_sum.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm hP_norm hg_norm

private lemma hasSum_powerSeries_list_geom :
    ∀ (L : List ℚ) {t : ℝ}, (∀ a ∈ L, |(a : ℝ) * t| < 1) →
      Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n
            (L.map fun a ↦ PowerSeries.mk (fun k ↦ a ^ k)).prod : ℚ) : ℝ) * t ^ n‖) ∧
      HasSum (fun n : ℕ ↦
          ((PowerSeries.coeff n
              (L.map fun a ↦ PowerSeries.mk (fun k ↦ a ^ k)).prod : ℚ) : ℝ) * t ^ n)
        (((L.map fun a : ℚ ↦ 1 - (a : ℝ) * t).prod)⁻¹)
  | [], t, _ => by
    have hcoeff : ∀ n : ℕ,
        ((PowerSeries.coeff n (1 : PowerSeries ℚ) : ℚ) : ℝ) * t ^ n =
          if n = 0 then 1 else 0 := fun n ↦ by cases n <;> simp
    simp only [List.map_nil, List.prod_nil, inv_one, hcoeff]
    refine ⟨?_, hasSum_ite_eq 0 1⟩
    have hnorm : (fun n : ℕ ↦ ‖if n = 0 then (1 : ℝ) else 0‖) = fun n ↦ if n = 0 then 1 else 0 := by
      ext n; split_ifs <;> simp
    rw [hnorm]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  | a :: L, t, ha => by
    have ih := hasSum_powerSeries_list_geom L fun b hb ↦ ha b (List.mem_cons_of_mem a hb)
    have hstep := hasSum_powerSeries_mul_geom ih.1 ih.2 (ha a List.mem_cons_self)
    simp only [List.map_cons, List.prod_cons, mul_comm (PowerSeries.mk (fun k ↦ a ^ k)) _]
    refine ⟨hstep.1, ?_⟩
    convert hstep.2 using 1
    rw [mul_inv, mul_comm]

private lemma geom_mul_one_sub_eq_one (a : ℚ) :
    PowerSeries.mk (fun k : ℕ ↦ a ^ k) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp [mul_sub]
  | succ n =>
    rw [mul_sub, map_sub, mul_one, mul_comm _ (PowerSeries.C a * PowerSeries.X), mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), pow_succ', sub_self]

private lemma hatCSeries_eq_pow_mul_prod (q m alpha : ℕ) :
    hatCSeries q m alpha =
      PowerSeries.mk (fun k ↦ (alpha + 1 : ℚ) ^ k) ^ m *
        ∏ i : Fin (q + 1), PowerSeries.mk (fun k ↦ (i.1 + 1 : ℚ) ^ k) := by
  let D : PowerSeries ℚ :=
    (1 - PowerSeries.C (alpha + 1 : ℚ) * PowerSeries.X) ^ m *
      ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X)
  let G : PowerSeries ℚ :=
    PowerSeries.mk (fun k ↦ (alpha + 1 : ℚ) ^ k) ^ m *
      ∏ i : Fin (q + 1), PowerSeries.mk (fun k ↦ (i.1 + 1 : ℚ) ^ k)
  have h1 : PowerSeries.mk (fun k ↦ (alpha + 1 : ℚ) ^ k) ^ m *
      (1 - PowerSeries.C (alpha + 1 : ℚ) * PowerSeries.X) ^ m = 1 := by
    rw [← mul_pow, geom_mul_one_sub_eq_one, one_pow]
  have h2 : (∏ i : Fin (q + 1), PowerSeries.mk (fun k ↦ (i.1 + 1 : ℚ) ^ k)) *
      (∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ geom_mul_one_sub_eq_one (i.1 + 1 : ℚ)
  have hGD : G * D = 1 := by
    dsimp only [G, D]
    rw [mul_mul_mul_comm, h1, h2, one_mul]
  have hCD : hatCSeries q m alpha * D = 1 := hatCSeries_mul_prod_eq_one q m alpha
  calc hatCSeries q m alpha
      = hatCSeries q m alpha * (G * D) := by rw [hGD, mul_one]
    _ = hatCSeries q m alpha * (D * G) := by rw [mul_comm G D]
    _ = (hatCSeries q m alpha * D) * G := (mul_assoc (hatCSeries q m alpha) D G).symm
    _ = G := by rw [hCD, one_mul]

/-- Convergent real generating function for $\hat{c}(j, q, m, \alpha)$:
for $|t| < (\max(\alpha, q) + 1)^{-1}$, the series $\sum_{j=0}^\infty \hat{c}(j, q, m, \alpha) t^j$
converges to $\bigl((1 - (\alpha + 1) t)^m \prod_{i=0}^q (1 - (i + 1) t)\bigr)^{-1}$. -/
theorem hatC_hasSum (q m alpha : ℕ) {t : ℝ} (ht : |t| < 1 / ((max alpha q : ℝ) + 1)) :
    HasSum (fun j : ℕ ↦ (hatC j q m alpha : ℝ) * t ^ j)
      (((1 - (alpha + 1 : ℝ) * t) ^ m * ∏ i : Fin (q + 1), (1 - (i.1 + 1 : ℝ) * t))⁻¹) := by
  let L : List ℚ :=
    List.replicate m (alpha + 1 : ℚ) ++ List.ofFn (fun i : Fin (q + 1) ↦ (i.1 + 1 : ℚ))
  have hL_lt : ∀ a ∈ L, |(a : ℝ) * t| < 1 := by
    intro a ha
    simp only [L, List.mem_append, List.mem_replicate, List.mem_ofFn] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨i, rfl⟩
    · simpa using abs_mul_lt_one_of_le_max (le_max_left (alpha : ℝ) (q : ℝ)) ht
    · have hiq : (i.1 : ℝ) ≤ max (alpha : ℝ) (q : ℝ) :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)).trans (le_max_right _ _)
      simpa using abs_mul_lt_one_of_le_max hiq ht
  have hlist := (hasSum_powerSeries_list_geom L hL_lt).2
  have hL_ps : (L.map fun a ↦ PowerSeries.mk (fun k ↦ a ^ k)).prod = hatCSeries q m alpha := by
    rw [hatCSeries_eq_pow_mul_prod]
    simp only [L, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  have hL_val : (L.map fun a : ℚ ↦ 1 - (a : ℝ) * t).prod =
      (1 - (alpha + 1 : ℝ) * t) ^ m * ∏ i : Fin (q + 1), (1 - (i.1 + 1 : ℝ) * t) := by
    simp only [L, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      List.map_ofFn, List.prod_ofFn, Function.comp_apply, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one]
  rw [hL_ps, hL_val] at hlist
  refine hlist.congr_fun fun j ↦ ?_
  rw [coeff_hatCSeries, Rat.cast_natCast]

/-- Summability of $\hat{c}(j, q, m, \alpha) t^j$ for $|t| < (\max(\alpha, q) + 1)^{-1}$. -/
theorem hatC_summable (q m alpha : ℕ) {t : ℝ} (ht : |t| < 1 / ((max alpha q : ℝ) + 1)) :
    Summable fun j : ℕ ↦ (hatC j q m alpha : ℝ) * t ^ j :=
  (hatC_hasSum q m alpha ht).summable

/-- `tsum` form of `hatC_hasSum`. -/
theorem hatC_tsum (q m alpha : ℕ) {t : ℝ} (ht : |t| < 1 / ((max alpha q : ℝ) + 1)) :
    ∑' j : ℕ, (hatC j q m alpha : ℝ) * t ^ j =
      ((1 - (alpha + 1 : ℝ) * t) ^ m * ∏ i : Fin (q + 1), (1 - (i.1 + 1 : ℝ) * t))⁻¹ :=
  (hatC_hasSum q m alpha ht).tsum_eq

private lemma exp_logLinearAux_nat_eq_inv_pow {t a : ℝ} (m : ℕ) (hat : |a * t| < 1) :
    Real.exp (logLinearAux t a m) = ((1 - a * t) ^ m)⁻¹ := by
  have hpos : 0 < 1 - a * t := sub_pos.mpr (abs_lt.mp hat).2
  rw [logLinearAux_def, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

/-- Exponential `logLinearAux` form of `hatC_hasSum`: for $|t| < (\max(\alpha, q) + 1)^{-1}$,
$\sum_{j=0}^\infty \hat{c}(j, q, m, \alpha) t^j$ has sum
$\exp(\mathrm{logLinearAux}(t, \alpha + 1, m) +
\sum_{i=0}^q \mathrm{logLinearAux}(t, i + 1, 1))$. -/
theorem hatC_hasSum_exp (q m alpha : ℕ) {t : ℝ} (ht : |t| < 1 / ((max alpha q : ℝ) + 1)) :
    HasSum (fun j : ℕ ↦ (hatC j q m alpha : ℝ) * t ^ j)
      (Real.exp (logLinearAux t (alpha + 1) m +
        ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1)) := by
  have hα : |(alpha + 1 : ℝ) * t| < 1 :=
    abs_mul_lt_one_of_le_max (le_max_left (alpha : ℝ) (q : ℝ)) ht
  have hi : ∀ i : Fin (q + 1), |(i.1 + 1 : ℝ) * t| < 1 := fun i ↦
    abs_mul_lt_one_of_le_max
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)).trans (le_max_right (alpha : ℝ) (q : ℝ))) ht
  have hexp :
      Real.exp (logLinearAux t (alpha + 1) m + ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) =
        ((1 - (alpha + 1 : ℝ) * t) ^ m * ∏ i : Fin (q + 1), (1 - (i.1 + 1 : ℝ) * t))⁻¹ := by
    rw [Real.exp_add, Real.exp_sum, exp_logLinearAux_nat_eq_inv_pow m hα]
    have hprod : ∏ i : Fin (q + 1), Real.exp (logLinearAux t (i.1 + 1) 1) =
        (∏ i : Fin (q + 1), (1 - (i.1 + 1 : ℝ) * t))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simpa using exp_logLinearAux_nat_eq_inv_pow (t := t) (a := (i.1 + 1 : ℝ)) 1 (hi i)
    rw [hprod, mul_inv]
  rw [hexp]
  exact hatC_hasSum q m alpha ht

/-- Real `tsum` exponential identity for $\hat{c}(j, q, m, \alpha)$ on
$|t| < (\max(\alpha, q) + 1)^{-1}$. -/
theorem hatC_tsum_eq_exp (q m alpha : ℕ) {t : ℝ} (ht : |t| < 1 / ((max alpha q : ℝ) + 1)) :
    ∑' j : ℕ, (hatC j q m alpha : ℝ) * t ^ j =
      Real.exp (logLinearAux t (alpha + 1) m +
        ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) :=
  (hatC_hasSum_exp q m alpha ht).tsum_eq

private lemma hatCSeries_eq_completeBellSeries (q m alpha : ℕ) :
    hatCSeries q m alpha =
      PowerSeries.completeBellSeries
        (fun p : ℕ ↦
          if p = 0 then 0
          else ((p - 1).factorial : ℚ) *
            ((m : ℚ) * (alpha + 1 : ℚ) ^ p + ∑ i : Fin (q + 1), (i.1 + 1 : ℚ) ^ p)) := by
  let xu : ℚ → ℕ → ℚ := fun u p ↦ if p = 0 then 0 else ((p - 1).factorial : ℚ) * u ^ p
  let x : ℕ → ℚ := fun p ↦ m • xu (alpha + 1 : ℚ) p + ∑ i : Fin (q + 1), xu (i.1 + 1 : ℚ) p
  have hx_eq : x =
      fun p : ℕ ↦
        if p = 0 then 0
        else ((p - 1).factorial : ℚ) *
          ((m : ℚ) * (alpha + 1 : ℚ) ^ p + ∑ i : Fin (q + 1), (i.1 + 1 : ℚ) ^ p) := by
    ext p
    cases p with
    | zero => simp [x, xu]
    | succ k =>
      simp only [x, xu, nsmul_eq_mul, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_add, Finset.mul_sum]
      ring
  have hxu : ∀ u : ℚ, PowerSeries.completeBellSeries (xu u) = PowerSeries.mk fun k ↦ u ^ k := by
    intro u
    exact (congrArg PowerSeries.completeBellSeries (by ext p; cases p <;> simp [xu])).trans
      (Combinatorics.completeBellSeries_factorial_mul_pow u)
  have hbell : PowerSeries.completeBellSeries x =
      PowerSeries.mk (fun k ↦ (alpha + 1 : ℚ) ^ k) ^ m *
        ∏ i : Fin (q + 1), PowerSeries.mk (fun k ↦ (i.1 + 1 : ℚ) ^ k) := by
    change PowerSeries.completeBellSeries (m • xu (alpha + 1 : ℚ) +
      fun p ↦ ∑ i : Fin (q + 1), xu (i.1 + 1 : ℚ) p) = _
    rw [Combinatorics.completeBellSeries_add, Combinatorics.completeBellSeries_nsmul,
      Combinatorics.completeBellSeries_sum, hxu]
    simp_rw [hxu]
  rw [← hx_eq, hbell, ← hatCSeries_eq_pow_mul_prod]

/-- Algebraic complete Bell representation of $\hat{c}(j, q, m, \alpha)$ over any commutative
$\mathbb{Q}$-algebra `R`: $\hat{c}(j, q, m, \alpha) = \frac{1}{j!} B_j(\{(p - 1)!
(m (\alpha + 1)^p + \sum_{i=0}^q (i + 1)^p)\}_{p \ge 1})$. -/
theorem hatC_eq_inv_factorial_mul_completeBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (j q m alpha : ℕ) :
    (hatC j q m alpha : R) =
      algebraMap ℚ R ((j.factorial : ℚ)⁻¹) *
        Combinatorics.completeBellPoly j
          (fun p ↦
            if p = 0 then 0
            else ((p - 1).factorial : R) *
              ((m : R) * (alpha + 1 : R) ^ p + ∑ i : Fin (q + 1), (i.1 + 1 : R) ^ p)) := by
  have hq := congrArg (PowerSeries.coeff j) (hatCSeries_eq_completeBellSeries q m alpha)
  rw [coeff_hatCSeries, PowerSeries.coeff_completeBellSeries, eq_ratCast] at hq
  have hmap := congrArg (algebraMap ℚ R) hq
  simp only [map_natCast, map_mul, Combinatorics.map_completeBellPoly] at hmap
  rw [hmap]
  congr 2
  ext p
  split_ifs <;> simp

/-- Field version of `hatC_eq_inv_factorial_mul_completeBellPoly` over any characteristic-zero
field `K`. -/
theorem hatC_eq_inv_factorial_mul_completeBellPoly_field {K : Type*} [Field K] [CharZero K]
    (j q m alpha : ℕ) :
    (hatC j q m alpha : K) =
      (j.factorial : K)⁻¹ *
        Combinatorics.completeBellPoly j
          (fun p ↦
            if p = 0 then 0
            else ((p - 1).factorial : K) *
              ((m : K) * (alpha + 1 : K) ^ p + ∑ i : Fin (q + 1), (i.1 + 1 : K) ^ p)) := by
  simpa using hatC_eq_inv_factorial_mul_completeBellPoly (R := K) j q m alpha

/-- Analytic derivative complete Bell representation of $\hat{c}(j, q, m, \alpha)$:
$\hat{c}(j, q, m, \alpha) = \frac{1}{j!} B_j\bigl(\{\frac{d^p}{dt^p}
(\mathrm{logLinearAux}(t, \alpha + 1, m) + \sum_{i=0}^q \mathrm{logLinearAux}(t, i + 1, 1))
|_{t=0}\}_{p \ge 1}\bigr)$. -/
theorem hatC_eq_completeBellPoly_iteratedDeriv (j q m alpha : ℕ) :
    (hatC j q m alpha : ℝ) =
      (1 / (j.factorial : ℝ)) *
        Combinatorics.completeBellPoly j
          (fun p ↦
            iteratedDeriv p
              (fun t ↦ logLinearAux t (alpha + 1) m +
                ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) 0) := by
  rw [one_div, hatC_eq_inv_factorial_mul_completeBellPoly_field (K := ℝ) j q m alpha]
  congr 1
  exact Combinatorics.completeBellPoly_congr fun p _ _ ↦
    (iteratedDeriv_logLinearAux_sum p q m alpha).symm

end ConvergentGFAndBell

/-! ### Single-factor complete Bell evaluation (`\ref{Bellj0}`) -/

section BellSingleFactor

/-- Single-factor complete Bell evaluation over any commutative $\mathbb{Q}$-algebra `R`:
$B_j(\{(p - 1)!\, b\, a^p\}_{p \ge 1}) = a^j b^{(j)}$. -/
theorem completeBellPoly_factorial_mul_const_mul_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (j : ℕ) (a b : R) :
    Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0 else ((p - 1).factorial : R) * b * a ^ p) =
      a ^ j * (ascPochhammer R j).eval b := by
  let P : Polynomial ℚ :=
    Combinatorics.completeBellPoly j
      (fun p ↦ if p = 0 then 0 else ((p - 1).factorial : Polynomial ℚ) * Polynomial.X)
  have heval_nat : ∀ m : ℕ, 1 ≤ m → P.eval (m : ℚ) = (ascPochhammer ℚ j).eval (m : ℚ) := by
    intro m hm
    let x1 : ℕ → ℚ := fun p ↦ if p = 0 then 0 else ((p - 1).factorial : ℚ)
    have hP_eval : P.eval (m : ℚ) = Combinatorics.completeBellPoly j (m • x1) := by
      rw [← Polynomial.coe_evalRingHom, Combinatorics.map_completeBellPoly]
      refine Combinatorics.completeBellPoly_congr fun p hp1 _ ↦ ?_
      cases p with
      | zero => omega
      | succ k => simp [x1, mul_comm]
    have hser : PowerSeries.completeBellSeries (m • x1) = (PowerSeries.invOneSubPow ℚ m).val := by
      rw [Combinatorics.completeBellSeries_nsmul]
      have hbell1 : PowerSeries.completeBellSeries x1 = PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ) := by
        calc PowerSeries.completeBellSeries x1
            = PowerSeries.completeBellSeries _ :=
                congrArg PowerSeries.completeBellSeries (by ext p; cases p <;> simp [x1])
          _ = PowerSeries.mk fun n ↦ (1 : ℚ) ^ n :=
                Combinatorics.completeBellSeries_factorial_mul_pow (R := ℚ) 1
          _ = PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ) := by simp
      have h1 : PowerSeries.mk (fun _ : ℕ ↦ (1 : ℚ)) = (PowerSeries.invOneSubPow ℚ 1).val := by
        ext k; simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
      have hpow : ∀ r : ℕ, (PowerSeries.invOneSubPow ℚ 1) ^ r = PowerSeries.invOneSubPow ℚ r := by
        intro r
        induction r with
        | zero => simp [PowerSeries.invOneSubPow_zero]
        | succ k ih => rw [pow_succ, ih, PowerSeries.invOneSubPow_add]
      rw [hbell1, h1, ← Units.val_pow_eq_pow_val, hpow m]
    have hcoeff := congrArg (PowerSeries.coeff j) hser
    rw [PowerSeries.coeff_completeBellSeries,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ m hm,
      PowerSeries.coeff_mk, eq_ratCast, Rat.cast_id] at hcoeff
    have hfac_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hbell : Combinatorics.completeBellPoly j (m • x1) =
        (j.factorial : ℚ) * (((m - 1) + j).choose (m - 1) : ℚ) := by
      rw [← hcoeff, ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul]
    have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hnat : j.factorial * ((m - 1) + j).choose (m - 1) = m.ascFactorial j := by
      rw [Nat.choose_symm_add]
      simpa [hm_eq] using (Nat.ascFactorial_eq_factorial_mul_choose (m - 1) j).symm
    rw [hP_eval, hbell, ← Nat.cast_mul, hnat, ascPochhammer_nat_eq_natCast_ascFactorial]
  have hpoly : P = ascPochhammer ℚ j := by
    refine Polynomial.eq_of_infinite_eval_eq P (ascPochhammer ℚ j) ?_
    have hinj : Function.Injective (fun m : ℕ ↦ ((m + 1 : ℕ) : ℚ)) :=
      Nat.cast_injective.comp Nat.succ_injective
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩
    exact heval_nat (m + 1) (Nat.succ_pos m)
  have heval2 := congrArg (Polynomial.eval₂ (algebraMap ℚ R) b) hpoly
  have hP_eval2 : P.eval₂ (algebraMap ℚ R) b =
      Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0 else ((p - 1).factorial : R) * b) := by
    rw [← Polynomial.coe_eval₂RingHom, Combinatorics.map_completeBellPoly]
    refine Combinatorics.completeBellPoly_congr fun p hp1 _ ↦ ?_
    cases p with | zero => omega | succ k => simp
  rw [hP_eval2, (ascPochhammer_eval₂ (algebraMap ℚ R) j b).symm] at heval2
  have hfun : (fun p ↦ if p = 0 then 0 else ((p - 1).factorial : R) * b * a ^ p) =
      fun p ↦ a ^ p * (if p = 0 then 0 else ((p - 1).factorial : R) * b) := by
    ext p; split_ifs <;> ring
  rw [hfun, Combinatorics.completeBellPoly_pow_mul, heval2]

/-- Rising-factorial polynomial evaluation in terms of the Gamma ratio for `0 < b`. -/
theorem ascPochhammer_eval_eq_gamma_div (j : ℕ) {b : ℝ} (hb : 0 < b) :
    (ascPochhammer ℝ j).eval b = Real.Gamma (b + j) / Real.Gamma b := by
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  induction j with
  | zero => simp [div_self hGb]
  | succ j ih =>
    have hbj : b + (j : ℝ) ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one hbj]
    ring

/-- Gamma-function form of the single-factor complete Bell evaluation for `0 < b`:
$B_j(\{(p - 1)!\, b\, a^p\}_{p \ge 1}) = a^j \frac{\Gamma(b + j)}{\Gamma(b)}$. -/
theorem completeBellPoly_factorial_mul_const_mul_pow_eq_gamma_div (j : ℕ) (a : ℝ) {b : ℝ}
    (hb : 0 < b) :
    Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0 else ((p - 1).factorial : ℝ) * b * a ^ p) =
      a ^ j * (Real.Gamma (b + j) / Real.Gamma b) := by
  rw [completeBellPoly_factorial_mul_const_mul_pow, ascPochhammer_eval_eq_gamma_div j hb]

/-- Limit $b \to 1$ of the Gamma-ratio formula: $a^j \frac{\Gamma(b + j)}{\Gamma(b)} \to
a^j j!$ as $b \to 1$. -/
theorem tendsto_mul_gamma_div_nhds_one (j : ℕ) (a : ℝ) :
    Tendsto (fun b : ℝ ↦ a ^ j * (Real.Gamma (b + j) / Real.Gamma b)) (𝓝 1)
      (𝓝 (a ^ j * (j.factorial : ℝ))) := by
  have hcont_asc : Continuous fun b : ℝ ↦ (ascPochhammer ℝ j).eval b := by
    induction j with
    | zero => simp [continuous_const]
    | succ k ih =>
      simp only [ascPochhammer_succ_eval]
      exact ih.mul (continuous_id.add continuous_const)
  have htend : Tendsto (fun b : ℝ ↦ a ^ j * (ascPochhammer ℝ j).eval b) (𝓝 1)
      (𝓝 (a ^ j * (j.factorial : ℝ))) := by
    have hcont : Continuous fun b : ℝ ↦ a ^ j * (ascPochhammer ℝ j).eval b :=
      continuous_const.mul hcont_asc
    simpa [ascPochhammer_eval_one] using hcont.tendsto 1
  refine htend.congr' ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with b hb
  rw [ascPochhammer_eval_eq_gamma_div j hb]

/-- Specialization at $b = 1$ of the single-factor complete Bell evaluation over any
commutative $\mathbb{Q}$-algebra `R`: $B_j(\{(p - 1)!\, a^p\}_{p \ge 1}) = a^j j!$. -/
theorem completeBellPoly_factorial_mul_pow_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (j : ℕ) (a : R) :
    Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0 else ((p - 1).factorial : R) * 1 * a ^ p) =
      a ^ j * (j.factorial : R) := by
  rw [completeBellPoly_factorial_mul_const_mul_pow, ascPochhammer_eval_one]

/-- Real Gamma-ratio evaluation at $b = 1$. -/
theorem mul_gamma_add_nat_div_gamma_one (j : ℕ) (a : ℝ) :
    a ^ j * (Real.Gamma (1 + j) / Real.Gamma 1) = a ^ j * (j.factorial : ℝ) := by
  rw [← ascPochhammer_eval_eq_gamma_div j zero_lt_one, ascPochhammer_eval_one]

end BellSingleFactor

/-! ### Partial-fraction expansion of $\hat{c}(j, q, m, \alpha)$ (`\ref{Bjwgt1}`) -/

section PartialFractionExpansion

/-- Shifted alternating-sum formula for $\genfrac{\{}{\}}{0pt}{}{j + q + 1}{q + 1}$ over `ℚ`. -/
theorem stirlingSecond_eq_alternating_range (j q : ℕ) :
    (Nat.stirlingSecond (j + q + 1) (q + 1) : ℚ) =
      ∑ i ∈ Finset.range (q + 1),
        (-1 : ℚ) ^ (q - i) * (q.choose i : ℚ) * ((i + 1 : ℚ) ^ (q + j) / (q.factorial : ℚ)) := by
  rw [Nat.stirlingSecond_eq_sum_Icc_div_mul_factorial (K := ℚ) (by omega : 1 ≤ j + q + 1) (q + 1),
    ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel (q + 1) 1]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (q.choose i : ℚ) * (i.factorial : ℚ) * ((q - i).factorial : ℚ) =
      (q.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiq
  have hch_ne : (q.choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hiq).ne'
  have hq_ne : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hqi_ne : ((q - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - i))
  have hi1_ne : (1 + (i : ℚ)) ≠ 0 := by positivity
  rw [show q + 1 - (1 + i) = q - i by omega, Nat.add_comm 1 i, Nat.factorial_succ i,
    pow_add _ (j + q) 1, pow_add _ q j]
  push_cast
  rw [← hch]
  field_simp [hq_ne, hi_ne, hqi_ne, hch_ne, hi1_ne]
  ring

private lemma hatC_eq_sum_choose_stirling (j q m alpha : ℕ) (hm : 1 ≤ m) :
    (hatC j q m alpha : ℚ) =
      ∑ s ∈ Finset.range (j + 1),
        ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ s *
          (Nat.stirlingSecond ((j - s) + q + 1) (q + 1) : ℚ) := by
  rw [hatC_pos_m j q hm alpha, Nat.cast_sum, ← Finset.sum_range_reflect _ (j + 1)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hsub : j + 1 - 1 - s = j - s := by omega
  rw [hsub, Nat.sub_sub_self hsj, ← Nat.choose_symm (by omega : s ≤ s + m - 1),
    show s + m - 1 - s = m - 1 by omega]
  push_cast
  rfl

private lemma polynomial_partialFraction_diff_eq (j m : ℕ) (hm : 1 ≤ m) :
    (1 - Polynomial.X : Polynomial ℚ) *
        Polynomial.derivative
          (∑ s ∈ Finset.range (j + 1),
            Polynomial.C (((s + m - 1).choose (m - 1) : ℚ)) * Polynomial.X ^ s) -
      Polynomial.C (m : ℚ) *
        (∑ s ∈ Finset.range (j + 1),
          Polynomial.C (((s + m - 1).choose (m - 1) : ℚ)) * Polynomial.X ^ s) =
      -Polynomial.C ((m : ℚ) * ((j + m).choose m : ℚ)) * Polynomial.X ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub_eq : ∀ s : ℕ, s + (k + 1) - 1 = s + k := fun s ↦ by omega
  simp_rw [hsub_eq, Nat.add_sub_cancel]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Polynomial.derivative_add, mul_add, mul_add, add_sub_add_comm, ih,
      Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    have h1 : ((j + (k + 1)).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((j + 1 + k).choose k : ℚ) * ((j + 1 : ℕ) : ℚ) := by
      have hnat : (j + (k + 1)).choose (k + 1) * (k + 1) = (j + 1 + k).choose k * (j + 1) := by
        have h := Nat.choose_succ_right_eq (j + 1 + k) k
        rw [show j + 1 + k - k = j + 1 by omega] at h
        rw [← h, show j + 1 + k = j + (k + 1) by omega]
      exact_mod_cast hnat
    have h2 : ((j + 1 + (k + 1)).choose (k + 1) : ℚ) =
        ((j + 1 + k).choose k : ℚ) + ((j + (k + 1)).choose (k + 1) : ℚ) := by
      exact_mod_cast (by
        simpa [show j + 1 + (k + 1) = (j + k + 1) + 1 by omega,
          show j + 1 + k = j + k + 1 by omega, show j + (k + 1) = j + k + 1 by omega] using
          Nat.choose_succ_succ (j + k + 1) k)
    rw [← h1, h2]
    simp only [Polynomial.C_mul, Polynomial.C_add, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private lemma polynomial_partialFraction_eq (j m : ℕ) (hm : 1 ≤ m) :
    (1 - Polynomial.X : Polynomial ℚ) ^ m *
        (∑ s ∈ Finset.range (j + 1),
          Polynomial.C (((s + m - 1).choose (m - 1) : ℚ)) * Polynomial.X ^ s) =
      1 + Polynomial.C ((m : ℚ) * ((j + m).choose m : ℚ)) *
        ∑ k ∈ Finset.Icc 1 m,
          Polynomial.C ((-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) /
            ((j : ℚ) + (k : ℚ))) * Polynomial.X ^ (j + k) := by
  let S : Polynomial ℚ :=
    ∑ s ∈ Finset.range (j + 1),
      Polynomial.C (((s + m - 1).choose (m - 1) : ℚ)) * Polynomial.X ^ s
  let P : Polynomial ℚ := (1 - Polynomial.X : Polynomial ℚ) ^ m * S
  let Q : Polynomial ℚ :=
    1 + Polynomial.C ((m : ℚ) * ((j + m).choose m : ℚ)) *
      ∑ k ∈ Finset.Icc 1 m,
        Polynomial.C ((-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) /
          ((j : ℚ) + (k : ℚ))) * Polynomial.X ^ (j + k)
  have hdiff_deriv : Polynomial.derivative P = Polynomial.derivative Q := by
    have hP : Polynomial.derivative P =
        (1 - Polynomial.X : Polynomial ℚ) ^ (m - 1) *
          ((1 - Polynomial.X : Polynomial ℚ) * Polynomial.derivative S -
            Polynomial.C (m : ℚ) * S) := by
      dsimp only [P]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
      have hm_pow : (1 - Polynomial.X : Polynomial ℚ) ^ m =
          (1 - Polynomial.X : Polynomial ℚ) ^ (m - 1) * (1 - Polynomial.X : Polynomial ℚ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hm_pow]
      simp only [Polynomial.C_eq_natCast]
      ring
    rw [hP, polynomial_partialFraction_diff_eq j m hm]
    have hQ : Polynomial.derivative Q =
        -Polynomial.C ((m : ℚ) * ((j + m).choose m : ℚ)) *
          Polynomial.X ^ j * (1 - Polynomial.X : Polynomial ℚ) ^ (m - 1) := by
      dsimp only [Q]
      rw [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
        Polynomial.derivative_C_mul, Polynomial.derivative_sum,
        ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel m 1]
      have hterm :
          ∑ r ∈ Finset.range m,
              Polynomial.derivative
                (Polynomial.C ((-1 : ℚ) ^ (1 + r) * ((m - 1).choose (1 + r - 1) : ℚ) /
                  ((j : ℚ) + ((1 + r : ℕ) : ℚ))) * Polynomial.X ^ (j + (1 + r))) =
            -Polynomial.X ^ j *
              ∑ r ∈ Finset.range m,
                Polynomial.C (((m - 1).choose r : ℚ)) * (-Polynomial.X) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel_left]
        have hjk_ne : ((j : ℚ) + ((1 + r : ℕ) : ℚ)) ≠ 0 := by positivity
        have hjk_eq : ((j + (1 + r) : ℕ) : ℚ) = (j : ℚ) + ((1 + r : ℕ) : ℚ) := by push_cast; ring
        rw [hjk_eq, div_mul_cancel₀ _ hjk_ne, show j + (1 + r) - 1 = j + r by omega,
          pow_add _ 1 r, pow_one, neg_pow (Polynomial.X : Polynomial ℚ) r,
          pow_add (Polynomial.X : Polynomial ℚ) j r]
        simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
        ring
      have hbin : (∑ r ∈ Finset.range m,
          Polynomial.C (((m - 1).choose r : ℚ)) * (-Polynomial.X) ^ r) =
            (1 - Polynomial.X : Polynomial ℚ) ^ (m - 1) := by
        have h := add_pow (-Polynomial.X : Polynomial ℚ) 1 (m - 1)
        rw [show (-Polynomial.X + 1 : Polynomial ℚ) = 1 - Polynomial.X by ring,
          Nat.sub_add_cancel hm] at h
        rw [h]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [mul_comm]
      rw [hterm, hbin]
      ring
    rw [hQ]
    ring
  have hconst : P - Q = Polynomial.C ((P - Q).coeff 0) :=
    Polynomial.eq_C_of_derivative_eq_zero (by rw [Polynomial.derivative_sub, hdiff_deriv, sub_self])
  have hP0 : P.eval 0 = 1 := by
    have hS0 : S.eval 0 = 1 := by
      dsimp only [S]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
      · simp
      · intro s _ hs0; simp [hs0]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
    simp [P, hS0]
  have hQ0 : Q.eval 0 = 1 := by
    dsimp only [Q]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum0 : ∑ k ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) / ((j : ℚ) + (k : ℚ)) *
          (0 : ℚ) ^ (j + k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [zero_pow (by omega : j + k ≠ 0), mul_zero]
    rw [hsum0, mul_zero, add_zero]
  have hc0 : (P - Q).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, hP0, hQ0, sub_self]
  rw [hc0, map_zero, sub_eq_zero] at hconst
  exact hconst

private lemma sum_choose_pow_mul_pow_eq_of_ne {j m : ℕ} (hm : 1 ≤ m) {alpha i : ℕ}
    (hne : i ≠ alpha) :
    ∑ s ∈ Finset.range (j + 1),
        ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ s * (i + 1 : ℚ) ^ (j - s) =
      ((1 + (i : ℚ)) ^ (m + j) +
        (m : ℚ) * ((j + m).choose m : ℚ) * (1 + (alpha : ℚ)) ^ j *
          ∑ k ∈ Finset.Icc 1 m,
            (-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) *
              ((1 + (alpha : ℚ)) ^ k * (1 + (i : ℚ)) ^ (m - k) / ((j : ℚ) + (k : ℚ)))) /
        ((i : ℚ) - (alpha : ℚ)) ^ m := by
  let x : ℚ := (alpha : ℚ) + 1
  let y : ℚ := (i : ℚ) + 1
  have hy_ne : y ≠ 0 := by dsimp only [y]; positivity
  have hyx_ne : y - x ≠ 0 := fun h ↦
    hne (Nat.cast_injective (by dsimp only [x, y] at h; linarith : (i : ℚ) = (alpha : ℚ)))
  have hpoly := congrArg (Polynomial.eval (x / y)) (polynomial_partialFraction_eq j m hm)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_add] at hpoly
  have hm_poly := congrArg (fun z : ℚ ↦ y ^ (m + j) * z) hpoly
  have h1z : (1 - x / y) ^ m * y ^ m = (y - x) ^ m := by
    rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hy_ne]
  have hLHS :
      y ^ (m + j) *
          ((1 - x / y) ^ m *
            ∑ s ∈ Finset.range (j + 1), ((s + m - 1).choose (m - 1) : ℚ) * (x / y) ^ s) =
        (y - x) ^ m *
          ∑ s ∈ Finset.range (j + 1),
            ((s + m - 1).choose (m - 1) : ℚ) * x ^ s * y ^ (j - s) := by
    calc y ^ (m + j) * ((1 - x / y) ^ m *
          ∑ s ∈ Finset.range (j + 1), ((s + m - 1).choose (m - 1) : ℚ) * (x / y) ^ s)
        = ((1 - x / y) ^ m * y ^ m) *
            (y ^ j * ∑ s ∈ Finset.range (j + 1),
              ((s + m - 1).choose (m - 1) : ℚ) * (x / y) ^ s) := by
            rw [pow_add]; ring
      _ = (y - x) ^ m * ∑ s ∈ Finset.range (j + 1),
            ((s + m - 1).choose (m - 1) : ℚ) * x ^ s * y ^ (j - s) := by
          rw [h1z, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [div_pow, show y ^ j = y ^ s * y ^ (j - s) by rw [← pow_add, Nat.add_sub_of_le hsj]]
          field_simp [hy_ne]
  have hRHS :
      y ^ (m + j) *
          (1 + (m : ℚ) * ((j + m).choose m : ℚ) *
            ∑ k ∈ Finset.Icc 1 m,
              (-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) / ((j : ℚ) + (k : ℚ)) *
                (x / y) ^ (j + k)) =
        y ^ (m + j) +
          (m : ℚ) * ((j + m).choose m : ℚ) * x ^ j *
            ∑ k ∈ Finset.Icc 1 m,
              (-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) *
                (x ^ k * y ^ (m - k) / ((j : ℚ) + (k : ℚ))) := by
    simp only [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [div_pow, pow_add x j k, pow_add y j k,
      show y ^ (m + j) = y ^ j * y ^ (m - k) * y ^ k by
        rw [← pow_add, ← pow_add, show j + (m - k) + k = m + j by omega]]
    field_simp [hy_ne]
  rw [hLHS, hRHS] at hm_poly
  rw [show (i : ℚ) - (alpha : ℚ) = y - x by dsimp only [x, y]; ring,
    show 1 + (alpha : ℚ) = x by dsimp only [x]; ring,
    show 1 + (i : ℚ) = y by dsimp only [y]; ring,
    eq_div_iff (pow_ne_zero m hyx_ne), mul_comm _ ((y - x) ^ m)]
  exact hm_poly

private lemma sum_range_add_choose_eq (j m : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ Finset.range (j + 1), ((s + m - 1).choose (m - 1) : ℚ) = ((j + m).choose m : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub : ∀ s : ℕ, s + (k + 1) - 1 = s + k := fun s ↦ by omega
  simp_rw [hsub, Nat.add_sub_cancel]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.cast_add,
      show j + 1 + k = j + k + 1 by omega, show j + (k + 1) = j + k + 1 by omega,
      show j + 1 + (k + 1) = j + k + 2 by omega, Nat.choose_succ_succ (j + k + 1) k, add_comm]

/-- Partial-fraction representation of $\hat{c}(j, q, m, \alpha)$ in `ℚ` for $\alpha \le q$
and all $j, m \in \mathbb{N}$, eliminating the $j$-dependent upper summation bound. -/
theorem hatC_eq_partialFraction_sum {q alpha : ℕ} (hα : alpha ≤ q) (j m : ℕ) :
    (hatC j q m alpha : ℚ) =
      (-1 : ℚ) ^ (q - alpha) * ((j + m).choose m : ℚ) * (q.choose alpha : ℚ) *
        ((1 + (alpha : ℚ)) ^ (q + j) / (q.factorial : ℚ)) +
        ∑ i ∈ (Finset.range (q + 1)).erase alpha,
          (-1 : ℚ) ^ (q - i) * (q.choose i : ℚ) *
            ((1 + (i : ℚ)) ^ q / ((q.factorial : ℚ) * ((i : ℚ) - (alpha : ℚ)) ^ m)) *
            ((1 + (i : ℚ)) ^ (m + j) +
              (m : ℚ) * ((j + m).choose m : ℚ) * (1 + (alpha : ℚ)) ^ j *
                ∑ k ∈ Finset.Icc 1 m,
                  (-1 : ℚ) ^ k * ((m - 1).choose (k - 1) : ℚ) *
                    ((1 + (alpha : ℚ)) ^ k * (1 + (i : ℚ)) ^ (m - k) /
                      ((j : ℚ) + (k : ℚ)))) := by
  have hmem : alpha ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hα)
  cases m with
  | zero =>
    rw [hatC_zero_m, stirlingSecond_eq_alternating_range, ← Finset.add_sum_erase _ _ hmem]
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, pow_zero,
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add _ q j]; ring
  | succ k =>
    set m : ℕ := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    rw [hatC_eq_sum_choose_stirling j q m alpha hm]
    have hsplit :
        (∑ s ∈ Finset.range (j + 1),
            ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ s *
              (Nat.stirlingSecond ((j - s) + q + 1) (q + 1) : ℚ)) =
          ∑ i ∈ Finset.range (q + 1),
            (-1 : ℚ) ^ (q - i) * (q.choose i : ℚ) * ((i + 1 : ℚ) ^ q / (q.factorial : ℚ)) *
              ∑ s ∈ Finset.range (j + 1),
                ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ s *
                  (i + 1 : ℚ) ^ (j - s) := by
      simp_rw [stirlingSecond_eq_alternating_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_add (i + 1 : ℚ) q (j - s)]; ring
    rw [hsplit, ← Finset.add_sum_erase _ _ hmem]
    congr 1
    · have hdiag :
          ∑ s ∈ Finset.range (j + 1),
              ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ s *
                (alpha + 1 : ℚ) ^ (j - s) =
            ((j + m).choose m : ℚ) * (alpha + 1 : ℚ) ^ j := by
        have hterm : ∀ s ∈ Finset.range (j + 1),
            ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ s *
                (alpha + 1 : ℚ) ^ (j - s) =
              ((s + m - 1).choose (m - 1) : ℚ) * (alpha + 1 : ℚ) ^ j := fun s hs ↦ by
          have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hsj]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_add_choose_eq j m hm]
      rw [hdiag, pow_add (1 + (alpha : ℚ)) q j]; ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ alpha := (Finset.mem_erase.mp hi).1
      rw [sum_choose_pow_mul_pow_eq_of_ne hm hne, add_comm (i : ℚ) 1]
      simp only [div_eq_mul_inv, mul_inv]
      conv_lhs => rw [← mul_assoc, mul_right_comm]
      congr 1
      ring

end PartialFractionExpansion

/-! ### `Bellmeq0`, `SS2Bell`, and Sidi polynomial coefficients -/

section BellAndSidiCoefficients

/-- Equality between the complete Bell polynomial evaluated on iterated derivatives of
$\sum_{i=0}^q \mathrm{logLinearAux}(t, i + 1, 1)$ and on the explicit factorial power sum
$\{(p - 1)! \sum_{i=0}^q (i + 1)^p\}_{p \ge 1}$. -/
theorem completeBellPoly_sum_logLinearAux_eq_completeBellPoly (j q : ℕ) :
    Combinatorics.completeBellPoly j
        (fun p ↦ iteratedDeriv p (fun t ↦ ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) 0) =
      Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0
          else ((p - 1).factorial : ℝ) * ∑ i : Fin (q + 1), (i.1 + 1 : ℝ) ^ p) :=
  Combinatorics.completeBellPoly_congr fun p _ _ ↦ iteratedDeriv_sum_logLinearAux p q

/-- Rational Stirling-Bell identity: $\genfrac{\{}{\}}{0pt}{}{j + q + 1}{q + 1} = \frac{1}{j!}
B_j\bigl(\{(p - 1)! \sum_{i=0}^q (i + 1)^p\}_{p \ge 1}\bigr)$ in `ℚ`. -/
theorem stirlingSecond_eq_completeBellPoly_rat (j q : ℕ) :
    (Nat.stirlingSecond (j + q + 1) (q + 1) : ℚ) =
      (1 / (j.factorial : ℚ)) *
        Combinatorics.completeBellPoly j
          (fun p ↦ if p = 0 then 0
            else ((p - 1).factorial : ℚ) * ∑ i : Fin (q + 1), (i.1 + 1 : ℚ) ^ p) := by
  simpa [one_div] using hatC_eq_inv_factorial_mul_completeBellPoly_field (K := ℚ) j q 0 0

/-- Real Stirling-Bell identity:
$\genfrac{\{}{\}}{0pt}{}{j + q + 1}{q + 1} = \frac{1}{j!}
B_j\bigl(\{(p - 1)! \sum_{i=0}^q (i + 1)^p\}_{p \ge 1}\bigr)$. -/
theorem stirlingSecond_eq_completeBellPoly (j q : ℕ) :
    (Nat.stirlingSecond (j + q + 1) (q + 1) : ℝ) =
      (1 / (j.factorial : ℝ)) *
        Combinatorics.completeBellPoly j
          (fun p ↦ if p = 0 then 0
            else ((p - 1).factorial : ℝ) * ∑ i : Fin (q + 1), (i.1 + 1 : ℝ) ^ p) := by
  simpa [one_div] using hatC_eq_inv_factorial_mul_completeBellPoly_field (K := ℝ) j q 0 0

/-- Explicit evaluation of $B_j\bigl(\{(p - 1)! \sum_{i=0}^q (i + 1)^p\}_{p \ge 1}\bigr)$ in
`ℚ` as $\frac{j!}{q!} \sum_{i=0}^q (-1)^{q - i} \binom{q}{i} (i + 1)^{q + j}$. -/
theorem completeBellPoly_factorial_mul_sum_pow_eq_rat (j q : ℕ) :
    Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0
          else ((p - 1).factorial : ℚ) * ∑ i : Fin (q + 1), (i.1 + 1 : ℚ) ^ p) =
      ((j.factorial : ℚ) / (q.factorial : ℚ)) *
        ∑ i ∈ Finset.range (q + 1),
          (-1 : ℚ) ^ (q - i) * (q.choose i : ℚ) * (i + 1 : ℚ) ^ (q + j) := by
  have h := congrArg (fun z : ℚ ↦ (j.factorial : ℚ) * z)
    (stirlingSecond_eq_completeBellPoly_rat j q)
  have hj_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [one_div, ← mul_assoc, mul_inv_cancel₀ hj_ne, one_mul] at h
  rw [← h, stirlingSecond_eq_alternating_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit evaluation of $B_j\bigl(\{(p - 1)! \sum_{i=0}^q (i + 1)^p\}_{p \ge 1}\bigr)$ in
`ℝ` as $\frac{j!}{q!} \sum_{i=0}^q (-1)^{q - i} \binom{q}{i} (i + 1)^{q + j}$. -/
theorem completeBellPoly_factorial_mul_sum_pow_eq (j q : ℕ) :
    Combinatorics.completeBellPoly j
        (fun p ↦ if p = 0 then 0
          else ((p - 1).factorial : ℝ) * ∑ i : Fin (q + 1), (i.1 + 1 : ℝ) ^ p) =
      ((j.factorial : ℝ) / (q.factorial : ℝ)) *
        ∑ i ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ (q - i) * (q.choose i : ℝ) * (i + 1 : ℝ) ^ (q + j) := by
  have h := congrArg (fun z : ℝ ↦ (j.factorial : ℝ) * z) (stirlingSecond_eq_completeBellPoly j q)
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [one_div, ← mul_assoc, mul_inv_cancel₀ hj_ne, one_mul] at h
  have hrat := congrArg (Rat.cast (K := ℝ)) (stirlingSecond_eq_alternating_range j q)
  simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_div, Rat.cast_add] at hrat
  rw [← h, hrat, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Complete Bell polynomial identity evaluating $B_j$ at the $t = 0$ derivatives of
$\sum_{i=0}^q \mathrm{logLinearAux}(t, i + 1, 1)$ as
$\frac{j!}{q!} \sum_{i=0}^q (-1)^{q - i} \binom{q}{i} (i + 1)^{q + j}$. -/
theorem completeBellPoly_sum_logLinearAux_eq (j q : ℕ) :
    Combinatorics.completeBellPoly j
        (fun p ↦ iteratedDeriv p (fun t ↦ ∑ i : Fin (q + 1), logLinearAux t (i.1 + 1) 1) 0) =
      ((j.factorial : ℝ) / (q.factorial : ℝ)) *
        ∑ i ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ (q - i) * (q.choose i : ℝ) * (i + 1 : ℝ) ^ (q + j) := by
  rw [completeBellPoly_sum_logLinearAux_eq_completeBellPoly,
    completeBellPoly_factorial_mul_sum_pow_eq]

/-- Sidi polynomial coefficient $(-1)^{q - i} \binom{q}{i} (i + 1)^q$. -/
@[expose] def sidiCoeff (q i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * ((i + 1 : ℤ) ^ q)

/-- Definitional unfolding of `sidiCoeff`. -/
theorem sidiCoeff_def (q i : ℕ) :
    sidiCoeff q i = (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * ((i + 1 : ℤ) ^ q) :=
  rfl

/-- Stirling numbers of the second kind expressed via `sidiCoeff`:
$\genfrac{\{}{\}}{0pt}{}{j + q + 1}{q + 1} = \sum_{i=0}^q \mathrm{sidiCoeff}(q, i)
\frac{(i + 1)^j}{q!}$ in `ℚ`. -/
theorem stirlingSecond_eq_sum_sidiCoeff (j q : ℕ) :
    (Nat.stirlingSecond (j + q + 1) (q + 1) : ℚ) =
      ∑ i ∈ Finset.range (q + 1),
        (sidiCoeff q i : ℚ) * ((i + 1 : ℚ) ^ j / (q.factorial : ℚ)) := by
  rw [stirlingSecond_eq_alternating_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sidiCoeff_def, pow_add (i + 1 : ℚ) q j]
  push_cast
  ring

/-- Concrete Sidi coefficient table for $q = 1$: `[-1, 2]`. -/
theorem sidiCoeff_one : (List.range 2).map (sidiCoeff 1) = [-1, 2] := by decide

/-- Concrete Sidi coefficient table for $q = 2$: `[1, -8, 9]`. -/
theorem sidiCoeff_two : (List.range 3).map (sidiCoeff 2) = [1, -8, 9] := by decide

/-- Concrete Sidi coefficient table for $q = 3$: `[-1, 24, -81, 64]`. -/
theorem sidiCoeff_three : (List.range 4).map (sidiCoeff 3) = [-1, 24, -81, 64] := by decide

/-- Concrete Sidi coefficient table for $q = 4$: `[1, -64, 486, -1024, 625]`. -/
theorem sidiCoeff_four :
    (List.range 5).map (sidiCoeff 4) = [1, -64, 486, -1024, 625] := by decide

end BellAndSidiCoefficients

/-! ### Lambert-$W$ generating function (`\ref{WEGF}`) and `SS2Sidi` -/

section SidiEGF

/-- Analytic extension of the bivariate Sidi exponential generating function $G(x, y)$
across $x y = 0$: $G(x, y) = \frac{\exp(-x - W_0(-x y e^{-x}))}{1 + W_0(-x y e^{-x})}$. -/
@[expose] noncomputable def sidiEGF (x y : ℝ) : ℝ :=
  Real.exp (-x - Real.lambertW (-(x * y * Real.exp (-x)))) /
    (1 + Real.lambertW (-(x * y * Real.exp (-x))))

/-- Definitional unfolding of `sidiEGF`. -/
theorem sidiEGF_def (x y : ℝ) :
    sidiEGF x y =
      Real.exp (-x - Real.lambertW (-(x * y * Real.exp (-x)))) /
        (1 + Real.lambertW (-(x * y * Real.exp (-x)))) :=
  rfl

@[simp, grind =]
theorem sidiEGF_zero_left (y : ℝ) : sidiEGF 0 y = 1 := by
  simp [sidiEGF_def]

@[simp, grind =]
theorem sidiEGF_zero_right (x : ℝ) : sidiEGF x 0 = Real.exp (-x) := by
  simp [sidiEGF_def]

/-- Literal Lambert-$W$ formula for the Sidi exponential generating function:
$G(x, y) = -\frac{W_0(-x y e^{-x})}{x y (1 + W_0(-x y e^{-x}))}$. -/
@[expose] noncomputable def sidiEGFFormula (x y : ℝ) : ℝ :=
  -Real.lambertW (-(x * y * Real.exp (-x))) /
    (x * y * (1 + Real.lambertW (-(x * y * Real.exp (-x)))))

/-- Definitional unfolding of `sidiEGFFormula`. -/
theorem sidiEGFFormula_def (x y : ℝ) :
    sidiEGFFormula x y =
      -Real.lambertW (-(x * y * Real.exp (-x))) /
        (x * y * (1 + Real.lambertW (-(x * y * Real.exp (-x))))) :=
  rfl

/-- Equivalence of `sidiEGFFormula` and its analytic extension `sidiEGF` away from
$x y = 0$ on $|x y e^{-x}| < e^{-1}$. -/
theorem sidiEGFFormula_eq_sidiEGF {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hbound : |x * y * Real.exp (-x)| < Real.exp (-1)) :
    sidiEGFFormula x y = sidiEGF x y := by
  let z : ℝ := -(x * y * Real.exp (-x))
  have hz : -Real.exp (-1) ≤ z := by simpa [z] using neg_le_neg (abs_le.mp hbound.le).2
  have hw := Real.lambertW_mul_exp hz
  have hfrac : -Real.lambertW z / (x * y) = Real.exp (-x - Real.lambertW z) := by
    rw [Real.exp_sub, div_eq_div_iff (mul_ne_zero hx hy) (Real.exp_ne_zero _)]
    calc -Real.lambertW z * Real.exp (Real.lambertW z)
        = -(Real.lambertW z * Real.exp (Real.lambertW z)) := by ring
      _ = -z := by rw [hw]
      _ = Real.exp (-x) * (x * y) := by dsimp [z]; ring
  rw [sidiEGFFormula_def, sidiEGF_def, ← div_div, hfrac]

/-- Euler-tree series expansion of `sidiEGF x y` for $|x y e^{-x}| < e^{-1}$:
$G(x, y) = \sum_{i=0}^\infty \frac{(i + 1)^i}{i!} (x y)^i e^{-(i + 1) x}$. -/
theorem hasSum_sidiEGF {x y : ℝ} (hbound : |x * y * Real.exp (-x)| < Real.exp (-1)) :
    HasSum
      (fun i : ℕ ↦
        ((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * (x * y) ^ i * Real.exp (-(i + 1 : ℝ) * x))
      (sidiEGF x y) := by
  have h := (Real.hasSum_pow_add_div_factorial_mul_pow 1 hbound).mul_left (Real.exp (-x))
  have hsum :
      Real.exp (-x) *
          (Real.exp (-1 * Real.lambertW (-(x * y * Real.exp (-x)))) /
            (1 + Real.lambertW (-(x * y * Real.exp (-x))))) =
        sidiEGF x y := by
    rw [sidiEGF_def, mul_div_assoc', ← Real.exp_add]
    congr 2; ring
  rw [hsum] at h
  refine h.congr_fun fun i ↦ ?_
  rw [mul_pow, mul_pow, show -(i + 1 : ℝ) * x = -x + (i : ℝ) * -x by ring, Real.exp_add,
    Real.exp_nat_mul]
  ring

private lemma exp_one_div_eight_lt_exp_neg_one : Real.exp 1 / 8 < Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by positivity) (Real.exp_pos 1)]
  have := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos 1]

private lemma hasSum_sidiEGF_powerSeries_x_of_bound {x y : ℝ}
    (hbound : |x| * |y| * Real.exp |x| < Real.exp (-1)) :
    HasSum
      (fun q : ℕ ↦
        ((∑ i ∈ Finset.range (q + 1), (sidiCoeff q i : ℝ) * y ^ i) / (q.factorial : ℝ)) * x ^ q)
      (sidiEGF x y) := by
  let term : ℕ → ℕ → ℝ := fun i r ↦
    ((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * (x * y) ^ i *
      ((-(i + 1 : ℝ)) ^ r / (r.factorial : ℝ) * x ^ r)
  have hexp_term : ∀ i : ℕ,
      HasSum (fun r : ℕ ↦ term i r)
        (((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * (x * y) ^ i * Real.exp (-(i + 1 : ℝ) * x)) := by
    intro i
    have hexp : HasSum (fun r : ℕ ↦ (-(i + 1 : ℝ) * x) ^ r / (r.factorial : ℝ))
        (Real.exp (-(i + 1 : ℝ) * x)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    refine (hexp.mul_left _).congr_fun fun r ↦ ?_
    dsimp only [term]
    simp only [mul_pow]
    ring
  have hnorm_row : ∀ i : ℕ,
      HasSum (fun r : ℕ ↦ ‖term i r‖)
        (((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * (|x| * |y|) ^ i *
          Real.exp ((i + 1 : ℝ) * |x|)) := by
    intro i
    have hexp : HasSum (fun r : ℕ ↦ ((i + 1 : ℝ) * |x|) ^ r / (r.factorial : ℝ))
        (Real.exp ((i + 1 : ℝ) * |x|)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    refine (hexp.mul_left _).congr_fun fun r ↦ ?_
    dsimp only [term]
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (i + 1 : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < (i.factorial : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < (r.factorial : ℝ)), mul_pow, mul_pow]
    ring
  have houter_norm :
      Summable (fun i : ℕ ↦
        ((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * (|x| * |y|) ^ i *
          Real.exp ((i + 1 : ℝ) * |x|)) := by
    have hnorm_bound : |(|x| * |y| * Real.exp |x|)| < Real.exp (-1) := by
      rwa [abs_of_nonneg (by positivity)]
    have hs := (Real.summable_pow_add_div_factorial_mul_pow 1 hnorm_bound).mul_left (Real.exp |x|)
    refine hs.congr fun i ↦ ?_
    rw [mul_pow, mul_pow, show (i + 1 : ℝ) * |x| = |x| + (i : ℝ) * |x| by ring,
      Real.exp_add, Real.exp_nat_mul]
    ring
  have hsumm_prod_norm : Summable fun p : ℕ × ℕ ↦ ‖term p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun i ↦ (hnorm_row i).summable, houter_norm.congr fun i ↦ (hnorm_row i).tsum_eq.symm⟩
  have hsumm_prod : Summable fun p : ℕ × ℕ ↦ term p.1 p.2 := hsumm_prod_norm.of_norm
  have hxy_bound : |x * y * Real.exp (-x)| < Real.exp (-1) := by
    have hle : |x * y * Real.exp (-x)| ≤ |x| * |y| * Real.exp |x| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-x))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs x)) (by positivity)
    exact hle.trans_lt hbound
  have hprod_sum : HasSum (fun p : ℕ × ℕ ↦ term p.1 p.2) (sidiEGF x y) := by
    have htsum_eq : ∑' p : ℕ × ℕ, term p.1 p.2 = sidiEGF x y := by
      rw [hsumm_prod.tsum_prod' (fun i ↦ (hexp_term i).summable)]
      have hinner :
          (fun i : ℕ ↦ ∑' r : ℕ, term i r) =
            fun i : ℕ ↦ ((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * (x * y) ^ i *
              Real.exp (-(i + 1 : ℝ) * x) :=
        funext fun i ↦ (hexp_term i).tsum_eq
      rw [hinner, (hasSum_sidiEGF hxy_bound).tsum_eq]
    rw [← htsum_eq]
    exact hsumm_prod.hasSum
  let e : (Σ q : ℕ, Fin (q + 1)) ≃ ℕ × ℕ :=
    { toFun := fun z ↦ (z.2.1, z.1 - z.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨q, i⟩ ↦
        Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2))
          ((Fin.heq_ext_iff (congrArg (· + 1) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)))).mpr
            rfl)
      right_inv := fun ⟨i, r⟩ ↦ by ext <;> simp }
  have hsigma_sum :
      HasSum (fun z : Σ q : ℕ, Fin (q + 1) ↦ term z.2.1 (z.1 - z.2.1)) (sidiEGF x y) :=
    e.hasSum_iff.mpr hprod_sum
  have hq_sum : HasSum (fun q : ℕ ↦ ∑ i : Fin (q + 1), term i.1 (q - i.1)) (sidiEGF x y) :=
    hsigma_sum.sigma fun _ ↦ hasSum_fintype _
  refine hq_sum.congr_fun fun q ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ term i (q - i)), div_mul_eq_mul_div, Finset.sum_mul,
    sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (q.choose i : ℝ) * (i.factorial : ℝ) * ((q - i).factorial : ℝ) =
      (q.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiq
  have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hqi_ne : ((q - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - i))
  have hq_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hch_ne : (q.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hiq).ne'
  have hx_pow : x ^ i * x ^ (q - i) = x ^ q := by rw [← pow_add, Nat.add_sub_of_le hiq]
  have hi1_pow : (i + 1 : ℝ) ^ i * (i + 1 : ℝ) ^ (q - i) = (i + 1 : ℝ) ^ q := by
    rw [← pow_add, Nat.add_sub_of_le hiq]
  dsimp only [term]
  rw [sidiCoeff_def, mul_pow, neg_pow (i + 1 : ℝ) (q - i)]
  push_cast
  rw [← hi1_pow, ← hx_pow, ← hch]
  field_simp [hi_ne, hqi_ne, hq_ne, hch_ne]

/-- Convergent power series in $x$ for `sidiEGF x y` on $|x| < 1/4$, $|y| < 1/4$:
$G(x, y) = \sum_{q=0}^\infty \left(\sum_{i=0}^q \mathrm{sidiCoeff}(q, i)\, y^i\right)
\frac{x^q}{q!}$. -/
theorem hasSum_sidiEGF_powerSeries_x {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| < 1 / 4) :
    HasSum
      (fun q : ℕ ↦
        ((∑ i ∈ Finset.range (q + 1), (sidiCoeff q i : ℝ) * y ^ i) / (q.factorial : ℝ)) * x ^ q)
      (sidiEGF x y) := by
  have hexp1 : Real.exp |x| < Real.exp 1 := Real.exp_lt_exp.mpr (by linarith)
  have hxy : |x| * |y| < 1 / 16 := by nlinarith [abs_nonneg x, abs_nonneg y]
  have hbound : |x| * |y| * Real.exp |x| < Real.exp (-1) := by
    calc |x| * |y| * Real.exp |x|
        < (1 / 16) * Real.exp 1 := mul_lt_mul' hxy.le hexp1 (Real.exp_pos _).le (by positivity)
      _ ≤ Real.exp 1 / 8 := by linarith [Real.exp_pos 1]
      _ < Real.exp (-1) := exp_one_div_eight_lt_exp_neg_one
  exact hasSum_sidiEGF_powerSeries_x_of_bound hbound

/-- $q$-th partial derivative of `sidiEGF` with respect to $x$ at $x = 0$, evaluating to the
$q$-th Sidi polynomial in $y$. -/
theorem iteratedDeriv_x_sidiEGF (q : ℕ) (y : ℝ) :
    iteratedDeriv q (fun x ↦ sidiEGF x y) 0 =
      ∑ i ∈ Finset.range (q + 1), (sidiCoeff q i : ℝ) * y ^ i := by
  let r : ℝ := min (1 / 4) (1 / (8 * (|y| + 1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ),
      HasSum
        (fun q : ℕ ↦
          ((∑ i ∈ Finset.range (q + 1), (sidiCoeff q i : ℝ) * y ^ i) / (q.factorial : ℝ)) *
            x ^ q)
        (sidiEGF x y) := by
    refine eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun x hx ↦ ?_
    have hxr : |x| < r := by simpa [Real.norm_eq_abs, dist_zero_right] using hx
    have hx4 : |x| < 1 / 4 := lt_of_lt_of_le hxr (min_le_left _ _)
    have hxy8 : |x| < 1 / (8 * (|y| + 1)) := lt_of_lt_of_le hxr (min_le_right _ _)
    have hxy_lt : |x| * |y| < 1 / 8 := by
      have h1 : |x| * (8 * (|y| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hxy8
      nlinarith [abs_nonneg x]
    have hbound : |x| * |y| * Real.exp |x| < Real.exp (-1) := by
      have hexp1 : Real.exp |x| < Real.exp 1 := Real.exp_lt_exp.mpr (by linarith)
      calc |x| * |y| * Real.exp |x|
          < (1 / 8) * Real.exp 1 := mul_lt_mul' hxy_lt.le hexp1 (Real.exp_pos _).le (by positivity)
        _ = Real.exp 1 / 8 := by ring
        _ < Real.exp (-1) := exp_one_div_eight_lt_exp_neg_one
    exact hasSum_sidiEGF_powerSeries_x_of_bound hbound
  rw [iteratedDeriv_zero_of_hasSum hev q]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))

/-- $i$-th partial derivative of `sidiEGF` with respect to $y$ at $y = 0$. -/
theorem iteratedDeriv_y_sidiEGF (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun y ↦ sidiEGF x y) 0 =
      (i + 1 : ℝ) ^ i * x ^ i * Real.exp (-(i + 1 : ℝ) * x) := by
  let c : ℝ := |x| * Real.exp (-x) + 1
  have hc : 0 < c := by positivity
  let r : ℝ := Real.exp (-1) / c
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ),
      HasSum
        (fun i : ℕ ↦
          (((i + 1 : ℝ) ^ i / (i.factorial : ℝ)) * x ^ i * Real.exp (-(i + 1 : ℝ) * x)) * y ^ i)
        (sidiEGF x y) := by
    refine eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos (Real.exp_pos (-1)) hc))
      fun y hy ↦ ?_
    have hyr : |y| < r := by simpa [Real.norm_eq_abs, dist_zero_right] using hy
    have hbound : |x * y * Real.exp (-x)| < Real.exp (-1) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-x))]
      calc |x| * |y| * Real.exp (-x)
          = |y| * (|x| * Real.exp (-x)) := by ring
        _ ≤ |y| * c := mul_le_mul_of_nonneg_left (by dsimp only [c]; linarith) (abs_nonneg y)
        _ < r * c := mul_lt_mul_of_pos_right hyr hc
        _ = Real.exp (-1) := div_mul_cancel₀ _ hc.ne'
    refine (hasSum_sidiEGF hbound).congr_fun fun k ↦ ?_
    rw [mul_pow]; ring
  rw [iteratedDeriv_zero_of_hasSum hev i]
  have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  field_simp [hi_ne]

/-- Mixed partial derivative $\partial_y^i \partial_x^q \mathrm{sidiEGF}(x, y)|_{(0, 0)}$:
equals `i! * sidiCoeff q i` for `i ≤ q` and `0` for `q < i`. -/
theorem iteratedDeriv_sidiEGF_eq_sidiCoeff (q i : ℕ) :
    iteratedDeriv i (fun y ↦ iteratedDeriv q (fun x ↦ sidiEGF x y) 0) 0 =
      if i ≤ q then (i.factorial : ℝ) * (sidiCoeff q i : ℝ) else 0 := by
  have hfun : (fun y ↦ iteratedDeriv q (fun x ↦ sidiEGF x y) 0) =
      fun y ↦ ∑ j ∈ Finset.range (q + 1), (sidiCoeff q j : ℝ) * y ^ j :=
    funext fun y ↦ iteratedDeriv_x_sidiEGF q y
  rw [hfun]
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ),
      HasSum (fun j : ℕ ↦ (if j ≤ q then (sidiCoeff q j : ℝ) else 0) * y ^ j)
        (∑ j ∈ Finset.range (q + 1), (sidiCoeff q j : ℝ) * y ^ j) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hsupp : ∀ j ∉ Finset.range (q + 1),
        (if j ≤ q then (sidiCoeff q j : ℝ) else 0) * y ^ j = 0 := fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul]
    have hsum_eq :
        ∑ j ∈ Finset.range (q + 1), (if j ≤ q then (sidiCoeff q j : ℝ) else 0) * y ^ j =
          ∑ j ∈ Finset.range (q + 1), (sidiCoeff q j : ℝ) * y ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero hsupp
  rw [iteratedDeriv_zero_of_hasSum hev i]
  split_ifs <;> simp

/-- Swapped mixed partial derivative $\partial_x^q \partial_y^i \mathrm{sidiEGF}(x, y)|_{(0, 0)}$:
equals `i! * sidiCoeff q i` for `i ≤ q` and `0` for `q < i`. -/
theorem iteratedDeriv_sidiEGF_swap_eq_sidiCoeff (q i : ℕ) :
    iteratedDeriv q (fun x ↦ iteratedDeriv i (fun y ↦ sidiEGF x y) 0) 0 =
      if i ≤ q then (i.factorial : ℝ) * (sidiCoeff q i : ℝ) else 0 := by
  have hfun : (fun x ↦ iteratedDeriv i (fun y ↦ sidiEGF x y) 0) =
      fun x ↦ (i + 1 : ℝ) ^ i * x ^ i * Real.exp (-(i + 1 : ℝ) * x) :=
    funext fun x ↦ iteratedDeriv_y_sidiEGF i x
  rw [hfun]
  let c : ℕ → ℝ := fun n ↦
    if i ≤ n then (i + 1 : ℝ) ^ i * (-(i + 1 : ℝ)) ^ (n - i) / ((n - i).factorial : ℝ) else 0
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ),
      HasSum (fun n : ℕ ↦ c n * x ^ n)
        ((i + 1 : ℝ) ^ i * x ^ i * Real.exp (-(i + 1 : ℝ) * x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hexp : HasSum (fun r : ℕ ↦ (-(i + 1 : ℝ) * x) ^ r / (r.factorial : ℝ))
        (Real.exp (-(i + 1 : ℝ) * x)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have hmul : HasSum
        (fun r : ℕ ↦ ((i + 1 : ℝ) ^ i * (-(i + 1 : ℝ)) ^ r / (r.factorial : ℝ)) * x ^ (i + r))
        ((i + 1 : ℝ) ^ i * x ^ i * Real.exp (-(i + 1 : ℝ) * x)) := by
      refine (hexp.mul_left ((i + 1 : ℝ) ^ i * x ^ i)).congr_fun fun r ↦ ?_
      simp only [mul_pow, pow_add]
      ring
    rw [← hasSum_nat_add_iff' i]
    have hzero : ∑ n ∈ Finset.range i, c n * x ^ n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp [c, Nat.not_le_of_gt (Finset.mem_range.mp hn)]
    rw [hzero, sub_zero]
    refine hmul.congr_fun fun r ↦ ?_
    dsimp only [c]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left i r) h, Nat.add_sub_cancel,
      add_comm r i]
  rw [iteratedDeriv_zero_of_hasSum hev q]
  by_cases hiq : i ≤ q
  · dsimp only [c]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hiq h, ite_eq_left_iff.mpr fun h ↦ absurd hiq h,
      sidiCoeff_def, neg_pow (i + 1 : ℝ) (q - i)]
    have hch : (q.choose i : ℝ) * (i.factorial : ℝ) * ((q - i).factorial : ℝ) =
        (q.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiq
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hqi_ne : ((q - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - i))
    have hpow : (i + 1 : ℝ) ^ i * (i + 1 : ℝ) ^ (q - i) = (i + 1 : ℝ) ^ q := by
      rw [← pow_add, Nat.add_sub_of_le hiq]
    push_cast
    rw [← hch, ← hpow]
    field_simp [hi_ne, hqi_ne]
  · dsimp only [c]
    simp [hiq]

/-- Stirling numbers of the second kind via the bivariate Lambert-$W$ Sidi generating function:
for $1 \le k \le n$, $\genfrac{\{}{\}}{0pt}{}{n}{k} = \frac{1}{(k - 1)!} \sum_{i = 0}^{k - 1}
\frac{(i + 1)^{n - k}}{i!} \left.\frac{\partial^i \partial^{k - 1}}{\partial y^i \partial x^{k - 1}}
\mathrm{sidiEGF}(x, y)\right|_{(0, 0)}$. -/
theorem stirlingSecond_eq_sidiEGF {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.stirlingSecond n k : ℝ) =
      (1 / ((k - 1).factorial : ℝ)) *
        ∑ i ∈ Finset.range k,
          ((i + 1 : ℝ) ^ (n - k) / (i.factorial : ℝ)) *
            iteratedDeriv i (fun y ↦ iteratedDeriv (k - 1) (fun x ↦ sidiEGF x y) 0) 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hkn
  have hn_eq : n = j + q + 1 := by omega
  subst hn_eq
  rw [Nat.add_sub_cancel, show j + q + 1 - (q + 1) = j by omega]
  have hrat := congrArg (Rat.cast (K := ℝ)) (stirlingSecond_eq_sum_sidiCoeff j q)
  simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_add, Rat.cast_one] at hrat
  rw [hrat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [iteratedDeriv_sidiEGF_eq_sidiCoeff q i, ite_eq_left_iff.mpr fun h ↦ absurd hiq h]
  field_simp [hi_ne]

/-- Swapped-derivative version of `stirlingSecond_eq_sidiEGF`: for $1 \le k \le n$,
$\genfrac{\{}{\}}{0pt}{}{n}{k} = \frac{1}{(k - 1)!} \sum_{i = 0}^{k - 1}
\frac{(i + 1)^{n - k}}{i!} \left.\frac{\partial^{k - 1} \partial^i}{\partial x^{k - 1} \partial y^i}
\mathrm{sidiEGF}(x, y)\right|_{(0, 0)}$. -/
theorem stirlingSecond_eq_sidiEGF_swap {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.stirlingSecond n k : ℝ) =
      (1 / ((k - 1).factorial : ℝ)) *
        ∑ i ∈ Finset.range k,
          ((i + 1 : ℝ) ^ (n - k) / (i.factorial : ℝ)) *
            iteratedDeriv (k - 1) (fun x ↦ iteratedDeriv i (fun y ↦ sidiEGF x y) 0) 0 := by
  rw [stirlingSecond_eq_sidiEGF hk hkn]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedDeriv_sidiEGF_eq_sidiCoeff, iteratedDeriv_sidiEGF_swap_eq_sidiCoeff]

end SidiEGF

end Papers.arxiv_2505_21197
