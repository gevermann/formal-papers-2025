module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Divisor Generating Series, Uchimura Moment Series, and Convergence Estimates

Foundational $q$-series infrastructure for Agarwal--Bhoria--Eyyunni--Maji--Wakhare (`ABEMW1.tex`):

1. **Divisor generating series $K_m(q)$ and Lambert series identities**:
   `QSeries.divisorGenSeries`, `QSeries.divisorGenSeriesReal`, real-to-complex compatibility,
   absolute convergence for $\lVert q \rVert < 1$, and analytic Lambert series identities for both
   nonnegative and arbitrary integer divisor exponents.
2. **Uchimura moment series $M_m(q)$ and probability generating function**:
   `QSeries.uchimuraMomentSeries`, `QSeries.uchimuraMomentSeriesReal`, uniform exponential bounds
   on $(q^{n+1}; q)_\infty$, absolute convergence of moment and generating-function terms, and
   Uchimura's probability generating function $\sum_{n=0}^\infty x^n q^n (q^{n+1}; q)_\infty =
   (q; q)_\infty / (x q; q)_\infty$ (with total probability $1$ at $x = 1$).
3. **Real positivity and uniform lower bounds**:
   positivity of $(q^{n+1}; q)_\infty$ and $(q; q)_\infty$ for $0 \le q < 1$, the uniform lower
   bound $(\lVert q \rVert; \lVert q \rVert)_\infty \le \lVert (q; q)_n \rVert$ for
   $\lVert q \rVert < 1$, and absolute convergence of the Ramanujan--Uchimura and Dilcher series.

## Main declarations

* `QSeries.divisorGenSeries`, `QSeries.divisorGenSeries_def`, `QSeries.divisorGenSeries_zero`,
  `QSeries.divisorGenSeriesReal`, `QSeries.divisorGenSeriesReal_def`,
  `QSeries.divisorGenSeriesReal_zero`, `QSeries.divisorGenSeries_ofReal`,
  `QSeries.summable_norm_divisorGenSeries`, `QSeries.summable_divisorGenSeries`,
  `QSeries.summable_norm_divisorGenSeriesReal`, `QSeries.summable_divisorGenSeriesReal`,
  `QSeries.summable_norm_lambertTerm`, `QSeries.summable_norm_intLambertTerm`,
  `QSeries.hasSum_intDivisorSum_lambert`, `QSeries.hasSum_divisorGenSeries_lambert`,
  `QSeries.tsum_divisorGenSeries_lambert`.
* `QSeries.uchimuraMomentSeries`, `QSeries.uchimuraMomentSeries_def`,
  `QSeries.uchimuraMomentSeries_zero`, `QSeries.uchimuraMomentSeriesReal`,
  `QSeries.uchimuraMomentSeriesReal_def`, `QSeries.uchimuraMomentSeriesReal_zero`,
  `QSeries.uchimuraMomentSeries_ofReal`, `QSeries.norm_qPochhammerInf_pow_le`,
  `QSeries.summable_norm_uchimuraMomentSeries`, `QSeries.summable_uchimuraMomentSeries`,
  `QSeries.summable_norm_uchimuraPGFTerm`, `QSeries.summable_uchimuraPGFTerm`,
  `QSeries.hasSum_uchimura_pgf`, `QSeries.tsum_uchimura_pgf`,
  `QSeries.hasSum_uchimura_prob_eq_one`, `QSeries.tsum_uchimura_prob_eq_one`.
* `QSeries.qPochhammerInf_pow_succ_pos`, `QSeries.qPochhammerInf_self_pos`,
  `QSeries.qPochhammerInf_norm_pos`, `QSeries.qPochhammerInf_norm_le_norm_qPochhammer`,
  `QSeries.summable_norm_ramanujanUchimura_term`, `QSeries.summable_ramanujanUchimura_term`,
  `QSeries.summable_norm_dilcherAlt_term`, `QSeries.summable_dilcherAlt_term`,
  `QSeries.summable_norm_dilcher_uchimura_term`, `QSeries.summable_dilcher_uchimura_term`.

## Source correspondence

* `ABEMW1.tex`:
  - Introduction divisor generating series and `define M_m and K_m`: `QSeries.divisorGenSeries`,
    `QSeries.divisorGenSeriesReal`, `QSeries.hasSum_divisorGenSeries_lambert`,
    `QSeries.hasSum_intDivisorSum_lambert`, `QSeries.uchimuraMomentSeries`,
    `QSeries.uchimuraMomentSeriesReal`.
  - Probability generating function and total probability normalization:
    `QSeries.hasSum_uchimura_pgf`, `QSeries.tsum_uchimura_pgf`,
    `QSeries.hasSum_uchimura_prob_eq_one`, `QSeries.tsum_uchimura_prob_eq_one`.
  - Analytic convergence foundations for `Ramanujan-type for Uchimura`,
    `\label{a new q-series identity}`, and `\label{dilcher 1}`:
    `QSeries.qPochhammerInf_norm_le_norm_qPochhammer`,
    `QSeries.summable_norm_ramanujanUchimura_term`, `QSeries.summable_norm_dilcherAlt_term`,
    `QSeries.summable_norm_dilcher_uchimura_term`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15869

namespace QSeries

/-! ### Part 1: Divisor generating series and Lambert series identities -/

section DivisorGeneratingSeries

/-- The divisor generating $q$-series $K_m(q) = \sum_{n=1}^\infty \sigma_{m-1}(n) q^n$ on
$\mathbb{C}$, intended for $m \ge 1$. -/
noncomputable def divisorGenSeries (m : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.sigma (m - 1) (n + 1) : ℂ) * q ^ (n + 1)

/-- Explicit series definition of `QSeries.divisorGenSeries`. -/
theorem divisorGenSeries_def (m : ℕ) (q : ℂ) :
    divisorGenSeries m q =
      ∑' n : ℕ, (ArithmeticFunction.sigma (m - 1) (n + 1) : ℂ) * q ^ (n + 1) := rfl

/-- Evaluation of `QSeries.divisorGenSeries` at $q = 0$. -/
@[simp, grind =]
theorem divisorGenSeries_zero (m : ℕ) : divisorGenSeries m 0 = 0 := by
  simp [divisorGenSeries_def]

/-- Real-valued divisor generating $q$-series $K_m(q) = \sum_{n=1}^\infty \sigma_{m-1}(n) q^n$ on
$\mathbb{R}$, intended for $m \ge 1$. -/
noncomputable def divisorGenSeriesReal (m : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.sigma (m - 1) (n + 1) : ℝ) * q ^ (n + 1)

/-- Explicit series definition of `QSeries.divisorGenSeriesReal`. -/
theorem divisorGenSeriesReal_def (m : ℕ) (q : ℝ) :
    divisorGenSeriesReal m q =
      ∑' n : ℕ, (ArithmeticFunction.sigma (m - 1) (n + 1) : ℝ) * q ^ (n + 1) := rfl

/-- Evaluation of `QSeries.divisorGenSeriesReal` at $q = 0$. -/
@[simp, grind =]
theorem divisorGenSeriesReal_zero (m : ℕ) : divisorGenSeriesReal m 0 = 0 := by
  simp [divisorGenSeriesReal_def]

/-- Real-to-complex coercion compatibility for `QSeries.divisorGenSeries`. -/
theorem divisorGenSeries_ofReal (m : ℕ) (q : ℝ) :
    divisorGenSeries m (q : ℂ) = (divisorGenSeriesReal m q : ℂ) := by
  rw [divisorGenSeries_def, divisorGenSeriesReal_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

private lemma norm_natCast_le_real {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  rw [← nsmul_one n]
  exact norm_nsmul_le.trans (by simp)

private lemma summable_norm_succ_pow_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (r := r) k
      (by simpa [Real.norm_of_nonneg hr0] using hr1))

/-- Absolute summability of the divisor generating series `QSeries.divisorGenSeries m q` for
$\lVert q \rVert < 1$. -/
theorem summable_norm_divisorGenSeries (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(ArithmeticFunction.sigma (m - 1) (n + 1) : ℂ) * q ^ (n + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_succ_pow_mul_geometric (norm_nonneg q) hq (m - 1 + 1))
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ (m - 1) (n + 1)

/-- Summability of the divisor generating series `QSeries.divisorGenSeries m q` for
$\lVert q \rVert < 1$. -/
theorem summable_divisorGenSeries (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (ArithmeticFunction.sigma (m - 1) (n + 1) : ℂ) * q ^ (n + 1) :=
  (summable_norm_divisorGenSeries m hq).of_norm

/-- Absolute summability of the real divisor generating series `QSeries.divisorGenSeriesReal m q`
for $\lVert q \rVert < 1$. -/
theorem summable_norm_divisorGenSeriesReal (m : ℕ) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(ArithmeticFunction.sigma (m - 1) (n + 1) : ℝ) * q ^ (n + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_succ_pow_mul_geometric (norm_nonneg q) hq (m - 1 + 1))
  rw [norm_mul, norm_pow, Real.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ (m - 1) (n + 1)

/-- Summability of the real divisor generating series `QSeries.divisorGenSeriesReal m q` for
$\lVert q \rVert < 1$. -/
theorem summable_divisorGenSeriesReal (m : ℕ) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (ArithmeticFunction.sigma (m - 1) (n + 1) : ℝ) * q ^ (n + 1) :=
  (summable_norm_divisorGenSeriesReal m hq).of_norm

private lemma one_sub_norm_le_norm_one_sub_pow_succ {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
  have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
  calc 1 - ‖q‖ ≤ 1 - ‖q ^ (n + 1)‖ := sub_le_sub_left hpow 1
    _ = ‖(1 : 𝕜)‖ - ‖q ^ (n + 1)‖ := by rw [norm_one]
    _ ≤ ‖1 - q ^ (n + 1)‖ := norm_sub_norm_le (1 : 𝕜) (q ^ (n + 1))

/-- Absolute summability of the Lambert series term $n^m q^n / (1 - q^n)$ for $m \in \mathbb{N}$
and $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_lambertTerm (m : ℕ) {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((n + 1 : ℕ) : 𝕜) ^ m * q ^ (n + 1) / (1 - q ^ (n + 1))‖ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_succ_pow_mul_geometric (norm_nonneg q) hq m).mul_left (1 - ‖q‖)⁻¹)
  rw [norm_div, norm_mul, norm_pow, norm_pow, div_eq_mul_inv, mul_comm (1 - ‖q‖)⁻¹]
  have hnum : ‖((n + 1 : ℕ) : 𝕜)‖ ^ m ≤ ((n + 1 : ℕ) : ℝ) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_natCast_le_real _) m
  have hden : ‖1 - q ^ (n + 1)‖⁻¹ ≤ (1 - ‖q‖)⁻¹ :=
    inv_anti₀ h1q (one_sub_norm_le_norm_one_sub_pow_succ hq n)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hnum (pow_nonneg (norm_nonneg q) _))
    hden (inv_nonneg.mpr (norm_nonneg _)) (by positivity)

/-- Absolute summability of the Lambert series term $n^m q^n / (1 - q^n)$ for any integer
exponent $m \in \mathbb{Z}$ and $\lVert q \rVert < 1$ over $\mathbb{C}$. -/
theorem summable_norm_intLambertTerm (m : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) ^ m * q ^ (n + 1) / (1 - q ^ (n + 1))‖ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_succ_pow_mul_geometric (norm_nonneg q) hq m.toNat).mul_left (1 - ‖q‖)⁻¹)
  rw [norm_div, norm_mul, norm_zpow, norm_pow, Complex.norm_natCast, div_eq_mul_inv,
    mul_comm (1 - ‖q‖)⁻¹]
  have hbase : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hm : ((n + 1 : ℕ) : ℝ) ^ m ≤ ((n + 1 : ℕ) : ℝ) ^ m.toNat := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hbase (Int.self_le_toNat m)
  have hden : ‖1 - q ^ (n + 1)‖⁻¹ ≤ (1 - ‖q‖)⁻¹ :=
    inv_anti₀ h1q (one_sub_norm_le_norm_one_sub_pow_succ hq n)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hm (pow_nonneg (norm_nonneg q) _))
    hden (inv_nonneg.mpr (norm_nonneg _)) (by positivity)

/-- Analytic Lambert series identity for arbitrary integer exponent $m \in \mathbb{Z}$ and
$\lVert q \rVert < 1$: $\sum_{n=1}^\infty \left(\sum_{d \mid n} d^m\right) q^n =
\sum_{n=1}^\infty \frac{n^m q^n}{1 - q^n}$. -/
theorem hasSum_intDivisorSum_lambert (m : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ m) * q ^ (n + 1))
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  let F : ℕ+ × ℕ+ → ℂ := fun p ↦ ((p.1 : ℕ) : ℂ) ^ m * q ^ (p.1 * p.2 : ℕ)
  have hr_lt : ∀ d : ℕ+, ‖q ^ (d : ℕ)‖ < 1 := fun d ↦ by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq d.ne_zero
  have hrow_norm : ∀ d : ℕ+, Summable fun k : ℕ+ ↦ ‖F (d, k)‖ := fun d ↦ by
    have hs := (summable_geometric_of_lt_one (norm_nonneg _) (hr_lt d)).mul_left
      (((d : ℕ) : ℝ) ^ m * ‖q ^ (d : ℕ)‖)
    refine Equiv.pnatEquivNat.symm.summable_iff.mp (hs.congr fun j ↦ ?_)
    dsimp only [F, Function.comp_apply]
    simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, norm_mul, norm_zpow,
      Complex.norm_natCast, norm_pow, Nat.mul_succ, pow_add, pow_mul]
    ring
  have hF_norm : Summable fun p : ℕ+ × ℕ+ ↦ ‖F p‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨hrow_norm, ?_⟩
    have hmaj : Summable fun d : ℕ+ ↦
        (1 - ‖q‖)⁻¹ * (((d : ℕ) : ℝ) ^ m.toNat * ‖q‖ ^ (d : ℕ)) :=
      Equiv.pnatEquivNat.symm.summable_iff.mp
        ((summable_norm_succ_pow_mul_geometric (norm_nonneg q) hq m.toNat).mul_left
          (1 - ‖q‖)⁻¹)
    refine Summable.of_nonneg_of_le (fun d ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hmaj
    have hsum_d : (∑' k : ℕ+, ‖F (d, k)‖) =
        ((d : ℕ) : ℝ) ^ m * ‖q ^ (d : ℕ)‖ / (1 - ‖q ^ (d : ℕ)‖) := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      have hrew : (fun j : ℕ ↦ ‖F (d, Equiv.pnatEquivNat.symm j)‖) = fun j : ℕ ↦
          (((d : ℕ) : ℝ) ^ m * ‖q ^ (d : ℕ)‖) * ‖q ^ (d : ℕ)‖ ^ j := funext fun j ↦ by
        dsimp only [F]
        simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, norm_mul, norm_zpow,
          Complex.norm_natCast, norm_pow, Nat.mul_succ, pow_add, pow_mul]
        ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (hr_lt d),
        div_eq_mul_inv]
    rw [hsum_d, div_eq_mul_inv, mul_comm (1 - ‖q‖)⁻¹, norm_pow]
    have hbase : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast d.pos
    have hm : ((d : ℕ) : ℝ) ^ m ≤ ((d : ℕ) : ℝ) ^ m.toNat := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ hbase (Int.self_le_toNat m)
    have hden : (1 - ‖q‖ ^ (d : ℕ))⁻¹ ≤ (1 - ‖q‖)⁻¹ :=
      inv_anti₀ (sub_pos.mpr hq)
        (sub_le_sub_left (pow_le_of_le_one (norm_nonneg q) hq.le d.ne_zero) 1)
    have hpos : 0 ≤ (1 - ‖q‖ ^ (d : ℕ))⁻¹ :=
      inv_nonneg.mpr (sub_pos.mpr (by rw [← norm_pow]; exact hr_lt d)).le
    exact mul_le_mul (mul_le_mul_of_nonneg_right hm (pow_nonneg (norm_nonneg q) _))
      hden hpos (by positivity)
  have hF : Summable F := hF_norm.of_norm
  have hrow : ∀ d : ℕ+, HasSum (fun k : ℕ+ ↦ F (d, k))
      (((d : ℕ) : ℂ) ^ m * q ^ (d : ℕ) / (1 - q ^ (d : ℕ))) := fun d ↦ by
    rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
    change HasSum (fun j : ℕ ↦ F (d, j.succPNat)) _
    have hrew : (fun j : ℕ ↦ F (d, j.succPNat)) = fun j : ℕ ↦
        (((d : ℕ) : ℂ) ^ m * q ^ (d : ℕ)) * (q ^ (d : ℕ)) ^ j := funext fun j ↦ by
      dsimp only [F]
      rw [Nat.succPNat_coe, mul_comm (d : ℕ), pow_mul, pow_succ']
      ring
    rw [hrew, div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one (hr_lt d)).mul_left _
  have hsum_lam : ∑' p : ℕ+ × ℕ+, F p =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    calc ∑' p : ℕ+ × ℕ+, F p
        = ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ m * q ^ (d : ℕ) / (1 - q ^ (d : ℕ)) :=
          (hF.hasSum.prod_fiberwise hrow).tsum_eq.symm
      _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
          rw [← Equiv.pnatEquivNat.symm.tsum_eq]
          simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  have hsig : HasSum (F ∘ sigmaAntidiagonalEquivProd) (∑' p : ℕ+ × ℕ+, F p) :=
    sigmaAntidiagonalEquivProd.hasSum_iff.mpr hF.hasSum
  have hanti := hsig.sigma fun n ↦ hasSum_fintype fun x ↦
    F (sigmaAntidiagonalEquivProd ⟨n, x⟩)
  rw [hsum_lam] at hanti
  have hanti_eq : (fun n : ℕ+ ↦ ∑ x : (n : ℕ).divisorsAntidiagonal,
        F (sigmaAntidiagonalEquivProd ⟨n, x⟩)) =
      fun n : ℕ+ ↦ (∑ d ∈ (n : ℕ).divisors, (d : ℂ) ^ m) * q ^ (n : ℕ) := by
    funext n
    simp only [F, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
      PNat.mk_coe, Finset.univ_eq_attach]
    rw [Finset.sum_attach (n : ℕ).divisorsAntidiagonal fun x ↦ (x.1 : ℂ) ^ m * q ^ (x.1 * x.2),
      Finset.sum_mul, Nat.sum_divisorsAntidiagonal fun d k ↦ (d : ℂ) ^ m * q ^ (d * k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [hanti_eq] at hanti
  exact (Equiv.pnatEquivNat.symm.hasSum_iff.mpr hanti).congr_fun fun n ↦ rfl

/-- Analytic Lambert series identity for the divisor generating series $K_m(q)$: for $m \ge 1$ and
$\lVert q \rVert < 1$, $\sum_{n=1}^\infty \frac{n^{m-1} q^n}{1 - q^n} = K_m(q)$. -/
theorem hasSum_divisorGenSeries_lambert {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (m - 1) * q ^ (n + 1) / (1 - q ^ (n + 1)))
      (divisorGenSeries m q) := by
  have hlam := hasSum_intDivisorSum_lambert ((m - 1 : ℕ) : ℤ) hq
  have hlhs : (fun n : ℕ ↦ (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ ((m - 1 : ℕ) : ℤ)) * q ^ (n + 1)) =
      fun n : ℕ ↦ (ArithmeticFunction.sigma (m - 1) (n + 1) : ℂ) * q ^ (n + 1) := by
    funext n
    simp only [ArithmeticFunction.sigma_apply, zpow_natCast, Nat.cast_sum, Nat.cast_pow]
  have hrhs : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ ((m - 1 : ℕ) : ℤ) * q ^ (n + 1) /
        (1 - q ^ (n + 1))) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (m - 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [zpow_natCast]
  rw [hlhs, hrhs] at hlam
  have hs := ((summable_norm_lambertTerm (m - 1) hq).of_norm).hasSum
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hs' : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (m - 1) * q ^ (n + 1) / (1 - q ^ (n + 1)))
      (divisorGenSeries (m - 1 + 1) q) := by
    rw [divisorGenSeries_def, Nat.add_sub_cancel, hlam.tsum_eq]
    exact hs
  rwa [hm'] at hs'

/-- Analytic Lambert series identity (`tsum` form) for $K_m(q)$: for $m \ge 1$ and
$\lVert q \rVert < 1$, $\sum_{n=1}^\infty \frac{n^{m-1} q^n}{1 - q^n} = K_m(q)$. -/
theorem tsum_divisorGenSeries_lambert {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (m - 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) =
      divisorGenSeries m q :=
  (hasSum_divisorGenSeries_lambert hm hq).tsum_eq

end DivisorGeneratingSeries

/-! ### Part 2: Uchimura moment series and probability generating function -/

section UchimuraMomentAndPGF

private lemma ofReal_tprod (f : ℕ → ℝ) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) := by
  by_cases hf : Multipliable f
  · exact ((hf.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq).symm
  · have hg : ¬ Multipliable fun n : ℕ ↦ (f n : ℂ) := by
      rintro ⟨L, hL⟩
      have hre : Filter.Tendsto (fun s : Finset ℕ ↦ (∏ n ∈ s, (f n : ℂ)).re)
          Filter.atTop (nhds L.re) :=
        (Complex.continuous_re.tendsto L).comp hL
      have heq : (fun s : Finset ℕ ↦ (∏ n ∈ s, (f n : ℂ)).re) =
          fun s : Finset ℕ ↦ ∏ n ∈ s, f n := funext fun s ↦ by
        simp only [← Complex.ofReal_prod, Complex.ofReal_re]
      rw [heq] at hre
      exact hf ⟨L.re, hre⟩
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable hg,
      Complex.ofReal_one]

private lemma qPochhammerInf_ofReal_uncond (a q : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def]
  push_cast
  rw [ofReal_tprod]
  refine congrArg _ (tprod_congr fun n ↦ ?_)
  push_cast
  rfl

/-- Uchimura's $m$-th moment series $M_m(q) = \sum_{n=1}^\infty n^m q^n (q^{n+1}; q)_\infty$ on
$\mathbb{C}$. -/
noncomputable def uchimuraMomentSeries (m : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q

/-- Explicit series definition of `QSeries.uchimuraMomentSeries`. -/
theorem uchimuraMomentSeries_def (m : ℕ) (q : ℂ) :
    uchimuraMomentSeries m q =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := rfl

/-- Evaluation of `QSeries.uchimuraMomentSeries` at $q = 0$. -/
@[simp, grind =]
theorem uchimuraMomentSeries_zero (m : ℕ) : uchimuraMomentSeries m 0 = 0 := by
  simp [uchimuraMomentSeries_def]

/-- Real-valued Uchimura moment series $M_m(q) = \sum_{n=1}^\infty n^m q^n (q^{n+1}; q)_\infty$
on $\mathbb{R}$. -/
noncomputable def uchimuraMomentSeriesReal (m : ℕ) (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ m * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q

/-- Explicit series definition of `QSeries.uchimuraMomentSeriesReal`. -/
theorem uchimuraMomentSeriesReal_def (m : ℕ) (q : ℝ) :
    uchimuraMomentSeriesReal m q =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ m * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := rfl

/-- Evaluation of `QSeries.uchimuraMomentSeriesReal` at $q = 0$. -/
@[simp, grind =]
theorem uchimuraMomentSeriesReal_zero (m : ℕ) : uchimuraMomentSeriesReal m 0 = 0 := by
  simp [uchimuraMomentSeriesReal_def]

/-- Real-to-complex coercion compatibility for `QSeries.uchimuraMomentSeries`. -/
theorem uchimuraMomentSeries_ofReal (m : ℕ) (q : ℝ) :
    uchimuraMomentSeries m (q : ℂ) = (uchimuraMomentSeriesReal m q : ℂ) := by
  rw [uchimuraMomentSeries_def, uchimuraMomentSeriesReal_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rw [qPochhammerInf_ofReal_uncond]
  push_cast
  rfl

/-- Uniform exponential bound $\lVert (q^{n+1}; q)_\infty \rVert \le 2 \exp(\lVert q \rVert /
(1 - \lVert q \rVert))$ for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem norm_qPochhammerInf_pow_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ ≤ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - q ^ (n + 1)‖ ≤ 2 := by
    have hpow : ‖q ^ (n + 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖1 - q ^ (n + 1)‖ ≤ ‖(1 : 𝕜)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h2 : ‖q‖ * ‖q ^ (n + 1)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) := by
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
    rw [norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ (n + 1))).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

/-- Absolute summability of the Uchimura moment series term
$n^m q^n (q^{n+1}; q)_\infty$ for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_uchimuraMomentSeries (m : ℕ) {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖((n + 1 : ℕ) : 𝕜) ^ m * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ := by
  let C : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_succ_pow_mul_geometric (norm_nonneg q) hq m).mul_left C)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖((n + 1 : ℕ) : 𝕜)‖ ^ m ≤ ((n + 1 : ℕ) : ℝ) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_natCast_le_real _) m
  have h2 : ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖ ≤ C := norm_qPochhammerInf_pow_le hq (n + 1)
  calc ‖((n + 1 : ℕ) : 𝕜)‖ ^ m * ‖q‖ ^ (n + 1) * ‖TauCeti.qPochhammerInf (q ^ (n + 2)) q‖
      ≤ ((n + 1 : ℕ) : ℝ) ^ m * ‖q‖ ^ (n + 1) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg q) _))
          h2 (norm_nonneg _) (by positivity)
    _ = C * (((n + 1 : ℕ) : ℝ) ^ m * ‖q‖ ^ (n + 1)) := by ring

/-- Summability of the Uchimura moment series term for $\lVert q \rVert < 1$ over any complete
normed field `𝕜`. -/
theorem summable_uchimuraMomentSeries (m : ℕ) {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : 𝕜) ^ m * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q :=
  (summable_norm_uchimuraMomentSeries m hq).of_norm

/-- Absolute summability of Uchimura's probability generating function term
$x^n q^n (q^{n+1}; q)_\infty$ for $\lVert q \rVert < 1$ and $\lVert x q \rVert < 1$ over any normed
field `𝕜`. -/
theorem summable_norm_uchimuraPGFTerm {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜}
    (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    Summable fun n : ℕ ↦ ‖x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ := by
  let C : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (x * q)) hxq).mul_left C)
  rw [norm_mul, ← mul_pow, norm_pow]
  have hle : ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ ≤ C := norm_qPochhammerInf_pow_le hq n
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) n)

/-- Summability of Uchimura's probability generating function term for $\lVert q \rVert < 1$ and
$\lVert x q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_uchimuraPGFTerm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q x : 𝕜}
    (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    Summable fun n : ℕ ↦ x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q :=
  (summable_norm_uchimuraPGFTerm hq hxq).of_norm

/-- Uchimura's probability generating function (`HasSum` form) over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$ and $\lVert x q \rVert < 1$,
$\sum_{n=0}^\infty x^n q^n (q^{n+1}; q)_\infty = \frac{(q; q)_\infty}{(x q; q)_\infty}$. -/
theorem hasSum_uchimura_pgf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q x : 𝕜}
    (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (x * q) q) := by
  have h := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hxq).mul_left (TauCeti.qPochhammerInf q q)
  rw [mul_one_div] at h
  refine h.congr_fun fun n ↦ ?_
  have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  rw [← pow_succ'] at hfac
  rw [hfac, mul_pow]
  field_simp [hqn]

/-- Uchimura's probability generating function (`tsum` form) over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$ and $\lVert x q \rVert < 1$,
$\sum_{n=0}^\infty x^n q^n (q^{n+1}; q)_\infty = \frac{(q; q)_\infty}{(x q; q)_\infty}$. -/
theorem tsum_uchimura_pgf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q x : 𝕜}
    (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    (∑' n : ℕ, x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (x * q) q :=
  (hasSum_uchimura_pgf hq hxq).tsum_eq

/-- Total probability identity $\sum_{n=0}^\infty q^n (q^{n+1}; q)_\infty = 1$ (`HasSum` form)
for $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem hasSum_uchimura_prob_eq_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) 1 := by
  have h := hasSum_uchimura_pgf (x := (1 : 𝕜)) hq (by simpa only [one_mul] using hq)
  simpa only [one_pow, one_mul, div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)]
    using h

/-- Total probability identity $\sum_{n=0}^\infty q^n (q^{n+1}; q)_\infty = 1$ (`tsum` form) for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem tsum_uchimura_prob_eq_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) = 1 :=
  (hasSum_uchimura_prob_eq_one hq).tsum_eq

end UchimuraMomentAndPGF

/-! ### Part 3: Real positivity, uniform lower bounds, and Ramanujan--Dilcher convergence -/

section PositivityAndBounds

private lemma qPochhammerInf_pos_of_lt_one {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    rcases le_or_gt 0 a with ha0 | ha0
    · linarith [(mul_le_of_le_one_right ha0 (pow_le_one₀ (n := k) hq0 hq1.le)).trans_lt ha]
    · linarith [mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hq0 k)]
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a) ?_
    exact Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq0 hq1.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Strict positivity $0 < (q^{n+1}; q)_\infty$ over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem qPochhammerInf_pow_succ_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 < TauCeti.qPochhammerInf (q ^ (n + 1)) q :=
  qPochhammerInf_pos_of_lt_one (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero n)) hq0 hq1

/-- Strict positivity $0 < (q; q)_\infty$ over $\mathbb{R}$ for $0 \le q < 1$. -/
theorem qPochhammerInf_self_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf q q :=
  qPochhammerInf_pos_of_lt_one hq1 hq0 hq1

/-- Strict positivity $0 < (\lVert q \rVert; \lVert q \rVert)_\infty$ for $\lVert q \rVert < 1$
over any normed field `𝕜`. -/
theorem qPochhammerInf_norm_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
  qPochhammerInf_self_pos (norm_nonneg q) hq

/-- Uniform lower bound $(\lVert q \rVert; \lVert q \rVert)_\infty \le \lVert (q; q)_n \rVert$ for
$\lVert q \rVert < 1$ and all $n \in \mathbb{N}$ over any normed field `𝕜`. -/
theorem qPochhammerInf_norm_le_norm_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) :
    TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q n‖ := by
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hnorm_r : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have htail_le : TauCeti.qPochhammerInf (‖q‖ ^ (n + 1)) ‖q‖ ≤ 1 := by
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hnorm_r (‖q‖ ^ (n + 1))) ?_
    refine Filter.Eventually.of_forall fun m ↦ ?_
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_le_one₀ (fun k _ ↦ ?_) fun k _ ↦ ?_
    · exact sub_nonneg.mpr ((mul_le_of_le_one_right (pow_nonneg hr0 _)
        (pow_le_one₀ hr0 hq.le)).trans (pow_le_one₀ hr0 hq.le))
    · exact sub_le_self 1 (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 k))
  have hinf_le : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ TauCeti.qPochhammer ‖q‖ ‖q‖ n := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hnorm_r ‖q‖ n, ← pow_succ']
    exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hq hr0 hq.le n).le htail_le
  have hfin_le : TauCeti.qPochhammer ‖q‖ ‖q‖ n ≤ ‖TauCeti.qPochhammer q q n‖ := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) fun k _ ↦ ?_
    · exact sub_nonneg.mpr ((mul_le_of_le_one_right hr0 (pow_le_one₀ hr0 hq.le)).trans hq.le)
    · calc 1 - ‖q‖ * ‖q‖ ^ k = ‖(1 : 𝕜)‖ - ‖q * q ^ k‖ := by rw [norm_one, norm_mul, norm_pow]
        _ ≤ ‖1 - q * q ^ k‖ := norm_sub_norm_le (1 : 𝕜) (q * q ^ k)
  exact hinf_le.trans hfin_le

private lemma inv_pow_one_sub_mul_qPochhammer_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (r n : ℕ) :
    ‖(1 - q ^ (n + 1)) ^ r * TauCeti.qPochhammer q q (n + 1)‖⁻¹ ≤
      ((1 - ‖q‖) ^ r * TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hinf : 0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := qPochhammerInf_norm_pos hq
  rw [norm_mul, norm_pow]
  refine inv_anti₀ (mul_pos (pow_pos h1q r) hinf) ?_
  exact mul_le_mul
    (pow_le_pow_left₀ h1q.le (one_sub_norm_le_norm_one_sub_pow_succ hq n) r)
    (qPochhammerInf_norm_le_norm_qPochhammer hq (n + 1))
    hinf.le (pow_nonneg (norm_nonneg _) r)

/-- Absolute summability of the generalized Ramanujan--Uchimura series
$\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+1}{2}} P_{n-1}}{(1 - q^n)^r (q; q)_n}$
for $\lVert q \rVert < 1$ and any uniformly bounded sequence `P : ℕ → ℂ`. -/
theorem summable_norm_ramanujanUchimura_term (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) {P : ℕ → ℂ} {C : ℝ}
    (hP : ∀ n : ℕ, ‖P n‖ ≤ C) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) * P n /
        ((1 - q ^ (n + 1)) ^ r * TauCeti.qPochhammer q q (n + 1))‖ := by
  let K : ℝ := C * ((1 - ‖q‖) ^ r * TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective).mul_left
      K)
  have hC : 0 ≤ C := (norm_nonneg (P 0)).trans (hP 0)
  have hch : n + 1 ≤ (n + 2).choose 2 := by
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
    have hmul : 2 * (n + 1) ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
    exact (Nat.mul_div_cancel_left (n + 1) two_pos).symm.trans_le
      (Nat.div_le_div_right hmul)
  have hqpow : ‖q‖ ^ ((n + 2).choose 2) ≤ ‖q‖ ^ (n + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hch
  have hden := inv_pow_one_sub_mul_qPochhammer_le hq r n
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    div_eq_mul_inv]
  dsimp only [Function.comp_apply, K]
  calc ‖q‖ ^ ((n + 2).choose 2) * ‖P n‖ *
        ‖(1 - q ^ (n + 1)) ^ r * TauCeti.qPochhammer q q (n + 1)‖⁻¹
      ≤ ‖q‖ ^ (n + 1) * C *
          ((1 - ‖q‖) ^ r * TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ :=
        mul_le_mul (mul_le_mul hqpow (hP n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _))
          hden (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (pow_nonneg (norm_nonneg q) _) hC)
    _ = C * ((1 - ‖q‖) ^ r * TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ * ‖q‖ ^ (n + 1) := by ring

/-- Summability of the generalized Ramanujan--Uchimura series for $\lVert q \rVert < 1$ and any
uniformly bounded sequence `P : ℕ → ℂ`. -/
theorem summable_ramanujanUchimura_term (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) {P : ℕ → ℂ} {C : ℝ}
    (hP : ∀ n : ℕ, ‖P n‖ ≤ C) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) * P n /
        ((1 - q ^ (n + 1)) ^ r * TauCeti.qPochhammer q q (n + 1)) :=
  (summable_norm_ramanujanUchimura_term r hq hP).of_norm

/-- Absolute summability of Dilcher's alternating $q$-series
$\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+k}{2}}}{(1 - q^n)^k (q; q)_n}$
for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_dilcherAlt_term (k : ℕ) {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(-1 : 𝕜) ^ n * q ^ ((n + 1 + k).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))‖ := by
  let K : ℝ := ((1 - ‖q‖) ^ k * TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K)
  have hch : n ≤ (n + 1 + k).choose 2 := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      rw [Nat.choose_two_right, show m + 1 + 1 + k - 1 = m + 1 + k by omega]
      have hmul : 2 * (m + 1) ≤ (m + 1 + 1 + k) * (m + 1 + k) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact (Nat.mul_div_cancel_left (m + 1) two_pos).symm.trans_le (Nat.div_le_div_right hmul)
  have hqpow : ‖q‖ ^ ((n + 1 + k).choose 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hch
  have hden := inv_pow_one_sub_mul_qPochhammer_le hq k n
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, div_eq_mul_inv]
  dsimp only [K]
  rw [mul_comm _ (‖q‖ ^ n)]
  exact mul_le_mul hqpow hden (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (norm_nonneg q) n)

/-- Summability of Dilcher's alternating $q$-series for $\lVert q \rVert < 1$ over any complete
normed field `𝕜`. -/
theorem summable_dilcherAlt_term (k : ℕ) {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ ((n + 1 + k).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) :=
  (summable_norm_dilcherAlt_term k hq).of_norm

/-- Absolute summability of Dilcher's binomial Uchimura series
$\sum_{n=k}^\infty \binom{n}{k} q^n (q^{n+1}; q)_\infty$ for $\lVert q \rVert < 1$ over any
normed field `𝕜`. -/
theorem summable_norm_dilcher_uchimura_term (k : ℕ) {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖((n + k).choose k : 𝕜) * q ^ (n + k) * TauCeti.qPochhammerInf (q ^ (n + k + 1)) q‖ := by
  let C : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖))
  have hs : Summable fun n : ℕ ↦ ((n + k : ℕ) : ℝ) ^ k * ‖q‖ ^ (n + k) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ k * ‖q‖ ^ n) k).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (r := ‖q‖) k
        (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs.mul_left C)
  rw [norm_mul, norm_mul, norm_pow]
  have hch : ‖((n + k).choose k : 𝕜)‖ ≤ ((n + k : ℕ) : ℝ) ^ k :=
    (norm_natCast_le_real _).trans (by exact_mod_cast Nat.choose_le_pow (n + k) k)
  have hinf : ‖TauCeti.qPochhammerInf (q ^ (n + k + 1)) q‖ ≤ C :=
    norm_qPochhammerInf_pow_le hq (n + k)
  calc ‖((n + k).choose k : 𝕜)‖ * ‖q‖ ^ (n + k) *
        ‖TauCeti.qPochhammerInf (q ^ (n + k + 1)) q‖
      ≤ ((n + k : ℕ) : ℝ) ^ k * ‖q‖ ^ (n + k) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right hch (pow_nonneg (norm_nonneg q) _))
          hinf (norm_nonneg _) (by positivity)
    _ = C * (((n + k : ℕ) : ℝ) ^ k * ‖q‖ ^ (n + k)) := by ring

/-- Summability of Dilcher's binomial Uchimura series for $\lVert q \rVert < 1$ over any complete
normed field `𝕜`. -/
theorem summable_dilcher_uchimura_term (k : ℕ) {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ((n + k).choose k : 𝕜) * q ^ (n + k) * TauCeti.qPochhammerInf (q ^ (n + k + 1)) q :=
  (summable_norm_dilcher_uchimura_term k hq).of_norm

end PositivityAndBounds

/-! ### Part 4: Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for Uchimura's total probability normalization and positivity at
$q = 1 / 2$. -/
theorem uchimura_prob_one_half_witness :
    0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ∧
      (∑' n : ℕ, (1 / 2 : ℝ) ^ n * TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (n + 1)) (1 / 2)) = 1 :=
  ⟨qPochhammerInf_self_pos (by norm_num) (by norm_num), tsum_uchimura_prob_eq_one (by norm_num)⟩

end Witnesses

end QSeries

end Papers.arxiv_2501_15869
