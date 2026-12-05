module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Preliminaries and Special-Function Identities for Weight-$5$ Apéry-Like Series

This module formalizes Section 1 (*Introduction and Preliminaries*) of Jorge Antonio González
Layja, *Evaluating Six Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean
axioms on canonical shared carriers (`harmonic`, `Harmonic.genHarmonic`, `Nat.centralBinom`,
`riemannZeta`, `MultipleZeta.polylog`, `TauCeti.Polylog.polylog`, `Real.polygamma`,
`Complex.polygamma`, `ProbabilityTheory.beta`, `Complex.betaIntegral`, and `Complex.arctan`).

## Main declarations

- `Papers.arxiv_2510_15008.aperyWeight`, `Papers.arxiv_2510_15008.aperyHarmonicTerm`,
  `Papers.arxiv_2510_15008.aperyHarmonicSeries`,
  `Papers.arxiv_2510_15008.summable_aperyHarmonicTerm`: Apéry-like harmonic series family of
  weight $m_1 + \cdots + m_r + n$ and unconditional summability for $n \ge 2$.
- `Papers.arxiv_2510_15008.analyticGenHarmonic`,
  `Papers.arxiv_2510_15008.summable_analyticGenHarmonic`,
  `Papers.arxiv_2510_15008.analyticGenHarmonic_natCast`: analytic continuation $H_z^{(m)}$ of
  generalized harmonic numbers and agreement with `Harmonic.genHarmonic` on $\mathbb{N}$.
- `Papers.arxiv_2510_15008.polygamma_eq_iteratedDeriv_digamma`,
  `Papers.arxiv_2510_15008.real_polygamma_eq_iteratedDeriv_log_gamma`: polygamma derivative
  representations.
- `Papers.arxiv_2510_15008.real_polygamma_eq_neg_integral_unitInterval`,
  `Papers.arxiv_2510_15008.polygamma_eq_neg_integral_unitInterval`: unit-interval integral
  representation of $\psi^{(m)}(z)$.
- `Papers.arxiv_2510_15008.polygamma_add_one_eq_zeta_sub_analyticGenHarmonic`,
  `Papers.arxiv_2510_15008.real_polygamma_nat_add_one`: polygamma--zeta--harmonic identity.
- `Papers.arxiv_2510_15008.real_beta_eq_two_mul_integral_sin_cos`,
  `Papers.arxiv_2510_15008.betaIntegral_eq_two_mul_integral_sin_cos`: trigonometric Euler beta
  integral.
- `Papers.arxiv_2510_15008.arctan_eq_neg_I_div_two_mul_log_sq`,
  `Papers.arxiv_2510_15008.log_one_add_I_mul_iff`,
  `Papers.arxiv_2510_15008.log_one_add_I_mul_ofReal`,
  `Papers.arxiv_2510_15008.log_one_add_I_mul_counterexample_neg_two_I`: logarithmic complex
  arctangent representation, sharp branch-cut characterization of `\label{1.5}`, real-axis
  specialization, and negative-imaginary-axis counterexample at $z = -2i$.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 1:
  - Apéry-like series & weight (`main.tex:55-57`): `aperyWeight`, `aperyHarmonicTerm`,
    `aperyHarmonicSeries`, `summable_aperyHarmonicTerm`
  - Equation `(1.1)` (`\label{1.1}`, `main.tex:61`): `polygamma_eq_iteratedDeriv_digamma`,
    `real_polygamma_eq_iteratedDeriv_log_gamma`
  - Equation `(1.2)` (`\label{1.2}`, `main.tex:68`):
    `integrableOn_real_polygamma_unitInterval`, `real_polygamma_eq_neg_integral_unitInterval`,
    `integrableOn_polygamma_unitInterval`, `polygamma_eq_neg_integral_unitInterval`
  - Equation `(1.3)` (`\label{1.3}`, `main.tex:73-79`): `analyticGenHarmonic`,
    `summable_analyticGenHarmonic`, `analyticGenHarmonic_natCast`,
    `polygamma_add_one_eq_zeta_sub_analyticGenHarmonic`, `real_polygamma_nat_add_one`
  - Equation `(1.4)` (`\label{1.4}`, `main.tex:84`): `real_beta_eq_two_mul_integral_sin_cos`,
    `betaIntegral_eq_two_mul_integral_sin_cos`
  - Equation `(1.5)` (`\label{1.5}`, `main.tex:94-98`): `arctan_eq_neg_I_div_two_mul_log_sq`,
    `log_one_add_I_mul_iff`, `log_one_add_I_mul_ofReal`,
    `log_one_add_I_mul_counterexample_neg_two_I`

## Formalization Notes

In Equation `(1.5)` (`main.tex:97`), the rearrangement
$\ln(1 + iz) = \frac{1}{2}\ln(1 + z^2) + i\arctan(z)$ is stated for all $z \in \mathbb{C}$ with
$z \neq \pm i$. Under the principal complex logarithm (and under any single-valued branch with
$\ln(3) \in \mathbb{R}$ and $e^{\ln(-3)} = -3$), this fails along the ray $\{bi : b < -1\}$: at
$z = -2i \neq \pm i$, $1 + iz = 3 > 0$ whereas both $1 + z^2 = -3$ and
$(1 + iz)^2 / (1 + z^2) = -3$, yielding $\ln 3 + i\pi \neq \ln 3$
(`log_one_add_I_mul_counterexample_neg_two_I`). The exact domain under `Complex.log` is
$\Re(z) \neq 0 \lor \Im(z) > -1$ (`log_one_add_I_mul_iff`), which contains $\mathbb{R}$
(`log_one_add_I_mul_ofReal`), the sole specialization used in Lemmas 6 and 7. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Apéry-Like Harmonic Series Family and Summability -/

/-- The weight $m_1 + \cdots + m_r + n$ of an Apéry-like harmonic series with generalized harmonic
orders `ms` and denominator power $n$. -/
def aperyWeight (ms : List ℕ) (n : ℕ) : ℕ :=
  ms.sum + n

/-- Defining formula for `aperyWeight`. -/
theorem aperyWeight_def : aperyWeight = fun (ms : List ℕ) (n : ℕ) ↦ ms.sum + n := by
  rfl

@[simp]
theorem aperyWeight_apply (ms : List ℕ) (n : ℕ) : aperyWeight ms n = ms.sum + n := by
  rfl

/-- The $k$-th summand $\frac{4^k \prod_{m \in \mathrm{ms}} H_k^{(m)}}{k^n \binom{2k}{k}}$ of an
Apéry-like harmonic series. -/
noncomputable def aperyHarmonicTerm (ms : List ℕ) (n k : ℕ) : ℝ :=
  (4 : ℝ) ^ k * (ms.map fun m : ℕ ↦ Harmonic.genHarmonic k (m : ℝ)).prod /
    ((k : ℝ) ^ n * (Nat.centralBinom k : ℝ))

/-- Defining formula for `aperyHarmonicTerm`. -/
theorem aperyHarmonicTerm_def :
    aperyHarmonicTerm = fun (ms : List ℕ) (n k : ℕ) ↦
      (4 : ℝ) ^ k * (ms.map fun m : ℕ ↦ Harmonic.genHarmonic k (m : ℝ)).prod /
        ((k : ℝ) ^ n * (Nat.centralBinom k : ℝ)) := by
  rfl

@[simp]
theorem aperyHarmonicTerm_apply (ms : List ℕ) (n k : ℕ) :
    aperyHarmonicTerm ms n k =
      (4 : ℝ) ^ k * (ms.map fun m : ℕ ↦ Harmonic.genHarmonic k (m : ℝ)).prod /
        ((k : ℝ) ^ n * (Nat.centralBinom k : ℝ)) := by
  rfl

/-- The Apéry-like harmonic series
$\sum_{k=1}^\infty \frac{4^k \prod_{m \in \mathrm{ms}} H_k^{(m)}}{k^n \binom{2k}{k}}$, indexed
over $k \in \mathbb{N}$ via $k \mapsto k + 1$. -/
noncomputable def aperyHarmonicSeries (ms : List ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, aperyHarmonicTerm ms n (k + 1)

/-- Defining formula for `aperyHarmonicSeries`. -/
theorem aperyHarmonicSeries_def :
    aperyHarmonicSeries = fun (ms : List ℕ) (n : ℕ) ↦ ∑' k : ℕ, aperyHarmonicTerm ms n (k + 1) := by
  rfl

@[simp]
theorem aperyHarmonicSeries_apply (ms : List ℕ) (n : ℕ) :
    aperyHarmonicSeries ms n = ∑' k : ℕ, aperyHarmonicTerm ms n (k + 1) := by
  rfl

private lemma list_prod_genHarmonic_nonneg (ms : List ℕ) (k : ℕ) :
    0 ≤ (ms.map fun m : ℕ ↦ Harmonic.genHarmonic k (m : ℝ)).prod := by
  induction ms with
  | nil => simp
  | cons m tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (Harmonic.genHarmonic_nonneg k (m : ℝ)) ih

private lemma list_prod_genHarmonic_le_rpow {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (ms.map fun m : ℕ ↦ Harmonic.genHarmonic k (m : ℝ)).prod ≤
      (1 + 1 / ε) ^ ms.length * (k : ℝ) ^ ((ms.length : ℝ) * ε) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsingle : ∀ m : ℕ, 1 ≤ m →
      Harmonic.genHarmonic k (m : ℝ) ≤ (1 + 1 / ε) * (k : ℝ) ^ ε := by
    intro m hm
    have hle1 : Harmonic.genHarmonic k (m : ℝ) ≤ Harmonic.genHarmonic k 1 :=
      Harmonic.genHarmonic_anti_right k (by exact_mod_cast hm)
    have hle2 : Harmonic.genHarmonic k 1 ≤ 1 + Real.log (k : ℝ) :=
      Harmonic.genHarmonic_one_le_one_add_log hk
    have hlog : Real.log (k : ℝ) ≤ (k : ℝ) ^ ε / ε :=
      Real.log_le_rpow_div hk_pos.le hε
    have hrpow1 : (1 : ℝ) ≤ (k : ℝ) ^ ε := Real.one_le_rpow hk_one hε.le
    calc Harmonic.genHarmonic k (m : ℝ)
        ≤ 1 + (k : ℝ) ^ ε / ε := by linarith
      _ ≤ (k : ℝ) ^ ε + (k : ℝ) ^ ε / ε := by linarith
      _ = (1 + 1 / ε) * (k : ℝ) ^ ε := by ring
  induction ms with
  | nil => simp
  | cons m tl ih =>
    have hm : 1 ≤ m := hms m List.mem_cons_self
    have htl : ∀ m' ∈ tl, 1 ≤ m' := fun m' hm' ↦ hms m' (List.mem_cons_of_mem m hm')
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc Harmonic.genHarmonic k (m : ℝ) *
            (tl.map fun m' : ℕ ↦ Harmonic.genHarmonic k (m' : ℝ)).prod
        ≤ ((1 + 1 / ε) * (k : ℝ) ^ ε) *
            ((1 + 1 / ε) ^ tl.length * (k : ℝ) ^ ((tl.length : ℝ) * ε)) :=
          mul_le_mul (hsingle m hm) (ih htl) (list_prod_genHarmonic_nonneg tl k) (by positivity)
      _ = (1 + 1 / ε) ^ (tl.length + 1) *
            ((k : ℝ) ^ ε * (k : ℝ) ^ ((tl.length : ℝ) * ε)) := by
          rw [pow_succ]; ring
      _ = (1 + 1 / ε) ^ (tl.length + 1) * (k : ℝ) ^ (((tl.length : ℝ) + 1) * ε) := by
          rw [← Real.rpow_add hk_pos]; congr 2; ring

/-- Every Apéry-like harmonic series with positive harmonic orders `1 ≤ m` and denominator exponent
`2 ≤ n` is unconditionally summable. -/
theorem summable_aperyHarmonicTerm (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦ aperyHarmonicTerm ms n (k + 1)) := by
  let ε : ℝ := 1 / (4 * ((ms.length : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let C : ℝ := 2 * (1 + 1 / ε) ^ ms.length
  have hdom : Summable (fun k : ℕ ↦ C * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hp1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine (hp1.mul_left C).congr fun k ↦ ?_
    rw [Real.rpow_neg (by positivity)]
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hdom
  · rw [aperyHarmonicTerm_apply]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    exact div_nonneg (mul_nonneg (by positivity) (list_prod_genHarmonic_nonneg ms (k + 1)))
      (by positivity)
  · rw [aperyHarmonicTerm_apply]
    set j : ℕ := k + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le k)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hbinom : (4 : ℝ) ^ j / (Nat.centralBinom j : ℝ) ≤ 2 * (j : ℝ) ^ (1 / 2 : ℝ) := by
      have hcb_pos : (0 : ℝ) < (Nat.centralBinom j : ℝ) :=
        Nat.cast_pos.mpr (Nat.centralBinom_pos j)
      have hhalf := Real.inv_two_mul_sqrt_le_centralBinomHalf hj1
      rw [Real.centralBinomHalf_def] at hhalf
      have hinv : (4 : ℝ) ^ j / (Nat.centralBinom j : ℝ) ≤ 2 * Real.sqrt (j : ℝ) := by
        rw [div_le_iff₀ hcb_pos]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhalf (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ j))
          (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (j : ℝ))
        have hsqrt_ne : 2 * Real.sqrt (j : ℝ) ≠ 0 := by positivity
        have h4_ne : (4 : ℝ) ^ j ≠ 0 := by positivity
        have hlhs : 1 / (2 * Real.sqrt (j : ℝ)) * (4 : ℝ) ^ j * (2 * Real.sqrt (j : ℝ)) =
            (4 : ℝ) ^ j := by field_simp [hsqrt_ne]
        have hrhs :
            (Nat.centralBinom j : ℝ) / (4 : ℝ) ^ j * (4 : ℝ) ^ j * (2 * Real.sqrt (j : ℝ)) =
            2 * Real.sqrt (j : ℝ) * (Nat.centralBinom j : ℝ) := by field_simp [h4_ne]
        linarith
      rwa [Real.sqrt_eq_rpow] at hinv
    have hprod : (ms.map fun m : ℕ ↦ Harmonic.genHarmonic j (m : ℝ)).prod ≤
        (1 + 1 / ε) ^ ms.length * (j : ℝ) ^ (1 / 4 : ℝ) := by
      have hle := list_prod_genHarmonic_le_rpow hms hj1 hε
      have hexp : (ms.length : ℝ) * ε ≤ 1 / 4 := by
        dsimp [ε]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hle.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hj_one hexp) (by positivity))
    have hpow : (j : ℝ) ^ (2 : ℕ) ≤ (j : ℝ) ^ n := pow_le_pow_right₀ hj_one hn
    have hdiv_n : 1 / (j : ℝ) ^ n ≤ (j : ℝ) ^ (-2 : ℝ) := by
      calc 1 / (j : ℝ) ^ n
          ≤ 1 / (j : ℝ) ^ (2 : ℕ) := one_div_le_one_div_of_le (by positivity) hpow
        _ = (j : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hj_pos.le, ← one_div]
          norm_cast
    calc (4 : ℝ) ^ j * (ms.map fun m : ℕ ↦ Harmonic.genHarmonic j (m : ℝ)).prod /
            ((j : ℝ) ^ n * (Nat.centralBinom j : ℝ))
        = ((4 : ℝ) ^ j / (Nat.centralBinom j : ℝ)) *
            (ms.map fun m : ℕ ↦ Harmonic.genHarmonic j (m : ℝ)).prod *
            (1 / (j : ℝ) ^ n) := by ring
      _ ≤ (2 * (j : ℝ) ^ (1 / 2 : ℝ)) *
            ((1 + 1 / ε) ^ ms.length * (j : ℝ) ^ (1 / 4 : ℝ)) * (j : ℝ) ^ (-2 : ℝ) := by
          refine mul_le_mul (mul_le_mul hbinom hprod
            (list_prod_genHarmonic_nonneg ms j) (by positivity)) hdiv_n (by positivity)
            (by positivity)
      _ = C * ((j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (-2 : ℝ)) := by
          dsimp [C]; ring
      _ = C * (j : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_add hj_pos, ← Real.rpow_add hj_pos]
          norm_num

/-! ### Analytic Continuation of Generalized Harmonic Numbers and Section 1 `(1.1)`--`(1.3)` -/

/-- Analytic continuation
$H_z^{(m)} = \sum_{k=1}^\infty \left(\frac{1}{k^m} - \frac{1}{(k+z)^m}\right)$
of the generalized harmonic number of order $m$ to $z \in \mathbb{C} \setminus \mathbb{Z}_{<0}$. -/
noncomputable def analyticGenHarmonic (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (1 / ((k + 1 : ℂ) ^ m) - 1 / (((k + 1 : ℂ) + z) ^ m))

/-- Defining formula for `analyticGenHarmonic`. -/
theorem analyticGenHarmonic_def :
    analyticGenHarmonic = fun (m : ℕ) (z : ℂ) ↦
      ∑' k : ℕ, (1 / ((k + 1 : ℂ) ^ m) - 1 / (((k + 1 : ℂ) + z) ^ m)) := by
  rfl

@[simp]
theorem analyticGenHarmonic_apply (m : ℕ) (z : ℂ) :
    analyticGenHarmonic m z =
      ∑' k : ℕ, (1 / ((k + 1 : ℂ) ^ m) - 1 / (((k + 1 : ℂ) + z) ^ m)) := by
  rfl

/-- The series defining $H_z^{(m)}$ converges unconditionally for every integer $m \ge 1$ and every
$z \in \mathbb{C}$. -/
theorem summable_analyticGenHarmonic {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    Summable (fun k : ℕ ↦ (1 / ((k + 1 : ℂ) ^ m) - 1 / (((k + 1 : ℂ) + z) ^ m))) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖)
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm ?_
    have hdom : Summable (fun k : ℕ ↦ 2 * ‖z‖ / ((k + N + 1 : ℕ) : ℝ) ^ 2) := by
      have hp : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) :=
        Harmonic.summable_one_div_nat_add_one_pow (by norm_num)
      have hpN : Summable (fun k : ℕ ↦ 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2) :=
        (summable_nat_add_iff N).mpr hp
      refine (hpN.mul_left (2 * ‖z‖)).congr fun k ↦ ?_
      push_cast; ring
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
    have hkz_norm : ((k + N + 1 : ℕ) : ℝ) / 2 ≤ ‖((k + N : ℕ) + 1 : ℂ) + z‖ := by
      have htri : ((k + N + 1 : ℕ) : ℝ) ≤ ‖((k + N : ℕ) + 1 : ℂ) + z‖ + ‖z‖ := by
        have h1 := norm_sub_le (((k + N : ℕ) + 1 : ℂ) + z) z
        have h2 : (((k + N : ℕ) + 1 : ℂ) + z) - z = ((k + N + 1 : ℕ) : ℂ) := by push_cast; ring
        rwa [h2, Complex.norm_natCast] at h1
      have hkN : 2 * ‖z‖ < ((k + N + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < k + N + 1)
        linarith
      linarith
    have hk1_ne : (((k + N : ℕ) + 1 : ℂ)) ≠ 0 := by exact_mod_cast (by omega : k + N + 1 ≠ 0)
    have hkz_ne : (((k + N : ℕ) + 1 : ℂ) + z) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hkz_norm
      have : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hdiff : (1 / (((k + N : ℕ) + 1 : ℂ) ^ 1) - 1 / ((((k + N : ℕ) + 1 : ℂ) + z) ^ 1)) =
        z / ((((k + N : ℕ) + 1 : ℂ)) * (((k + N : ℕ) + 1 : ℂ) + z)) := by
      simp only [pow_one]
      field_simp [hk1_ne, hkz_ne]
      ring
    rw [hdiff, norm_div, norm_mul]
    have h1norm : ‖((k + N : ℕ) + 1 : ℂ)‖ = ((k + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Complex.norm_natCast (k + N + 1)
    rw [h1norm]
    have hk1_pos : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
    have hden : ((k + N + 1 : ℕ) : ℝ) ^ 2 / 2 ≤
        ((k + N + 1 : ℕ) : ℝ) * ‖((k + N : ℕ) + 1 : ℂ) + z‖ := by
      nlinarith
    calc ‖z‖ / (((k + N + 1 : ℕ) : ℝ) * ‖((k + N : ℕ) + 1 : ℂ) + z‖)
        ≤ ‖z‖ / (((k + N + 1 : ℕ) : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hden
      _ = 2 * ‖z‖ / ((k + N + 1 : ℕ) : ℝ) ^ 2 := by ring
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
    have hr1 : 1 ≤ r + 1 := by omega
    have hs1 : Summable (fun k : ℕ ↦ (1 / ((k + 1 : ℝ) ^ (r + 2)) : ℝ)) :=
      Harmonic.summable_one_div_nat_add_one_pow (by omega)
    have hc1 : Summable (fun k : ℕ ↦ (1 / ((k + 1 : ℂ) ^ (r + 2)))) := by
      refine Summable.of_norm (hs1.congr fun k ↦ ?_)
      symm
      rw [one_div, norm_inv, norm_pow]
      have hn : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by exact_mod_cast Complex.norm_natCast (k + 1)
      rw [hn, one_div]
    have hpg := Complex.summable_norm_polygamma_series hr1 (z + 1)
    have hfac_ne : (‖((-1 : ℂ) ^ (r + 2) * ((r + 1).factorial : ℂ))‖) ≠ 0 := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
    have hc2 : Summable (fun k : ℕ ↦ (1 / (((k + 1 : ℂ) + z) ^ (r + 2)))) := by
      refine Summable.of_norm ?_
      refine ((hpg.mul_left (‖((-1 : ℂ) ^ (r + 2) * ((r + 1).factorial : ℂ))‖)⁻¹).congr
        fun k ↦ ?_)
      rw [norm_div, norm_div, norm_one, show z + 1 + (k : ℂ) = (k + 1 : ℂ) + z by ring]
      field_simp [hfac_ne]
    exact hc1.sub hc2

/-- At natural-number arguments $z = n \in \mathbb{N}$, the analytic continuation $H_n^{(m)}$
agrees with the finite generalized harmonic sum `Harmonic.genHarmonic n m` for every $m \ge 1$. -/
theorem analyticGenHarmonic_natCast {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    analyticGenHarmonic m (n : ℂ) = (Harmonic.genHarmonic n (m : ℝ) : ℂ) := by
  induction n with
  | zero =>
    simp [analyticGenHarmonic_apply]
  | succ n ih =>
    let g : ℕ → ℂ := fun k ↦ 1 / (((k + 1 : ℂ) + (n : ℂ)) ^ m)
    have htel : ∀ k : ℕ,
        (1 / ((k + 1 : ℂ) ^ m) - 1 / (((k + 1 : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ m)) =
          (1 / ((k + 1 : ℂ) ^ m) - 1 / (((k + 1 : ℂ) + (n : ℂ)) ^ m)) + (g k - g (k + 1)) := by
      intro k
      dsimp [g]
      have hshift : ((k + 1 : ℂ) + ((n + 1 : ℕ) : ℂ)) = (((k + 1 : ℕ) + 1 : ℂ) + (n : ℂ)) := by
        push_cast; ring
      rw [hshift]; ring
    have hs_total := summable_analyticGenHarmonic hm ((n + 1 : ℕ) : ℂ)
    have hs_first := summable_analyticGenHarmonic hm (n : ℂ)
    have hs_diff : Summable (fun k : ℕ ↦ g k - g (k + 1)) := by
      refine (hs_total.sub hs_first).congr fun k ↦ ?_
      linear_combination htel k
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      have hnorm : Tendsto (fun k : ℕ ↦ ‖g k‖) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k + n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (n + 1)))
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hinv
        dsimp [g]
        have hn : ‖((k + 1 : ℂ) + (n : ℂ))‖ = ((k + n + 1 : ℕ) : ℝ) := by
          have : ((k + 1 : ℂ) + (n : ℂ)) = ((k + n + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_natCast]
        rw [one_div, norm_inv, norm_pow, hn, ← inv_pow]
        have hle1 : ((k + n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + n + 1))
        obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ']
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hle1)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have htsum_diff : (∑' k : ℕ, (g k - g (k + 1))) = g 0 := by
      have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g k - g (k + 1))) atTop
          (𝓝 (∑' k : ℕ, (g k - g (k + 1)))) := hs_diff.hasSum.tendsto_sum_nat
      have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g k - g (k + 1))) atTop
          (𝓝 (g 0)) := by
        have hsub : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g k - g (k + 1))) =
            fun N : ℕ ↦ g 0 - g N := by
          ext N; exact Finset.sum_range_sub' g N
        simpa only [hsub, sub_zero] using tendsto_const_nhds.sub hg_tendsto
      exact tendsto_nhds_unique hlim1 hlim2
    rw [analyticGenHarmonic_apply, tsum_congr htel, hs_first.tsum_add hs_diff,
      ← analyticGenHarmonic_apply, ih, htsum_diff, Harmonic.genHarmonic_natCast,
      Harmonic.genHarmonic_natCast, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    dsimp [g]
    push_cast
    ring

/-- The complex polygamma function of order $m \ge 0$ equals the $m$-th derivative of
`Complex.digamma`. -/
theorem polygamma_eq_iteratedDeriv_digamma (m : ℕ) (z : ℂ) :
    Complex.polygamma m z = iteratedDeriv m Complex.digamma z :=
  Complex.polygamma_def m z

/-- On the positive real half-line $x > 0$, `Real.polygamma m x` equals the $(m + 1)$-st derivative
of $t \mapsto \log(\Gamma(t))$. -/
theorem real_polygamma_eq_iteratedDeriv_log_gamma (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.polygamma m x = iteratedDeriv (m + 1) (fun t : ℝ ↦ Real.log (Real.Gamma t)) x := by
  have hev : deriv (Real.log ∘ Real.Gamma) =ᶠ[𝓝 x] Real.digamma := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact (Real.digamma_eq_deriv_log_Gamma fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).symm
  rw [Real.polygamma_def, ← hev.iteratedDeriv_eq m, ← iteratedDeriv_succ']
  rfl

private lemma image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
    rw [neg_neg, Real.exp_log hu0]

private lemma injOn_exp_neg_Ioi : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) :=
  fun _ _ _ _ hab ↦ neg_injective (Real.exp_injective hab)

private lemma hasDerivWithinAt_exp_neg_Ioi :
    ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Ioi (0 : ℝ)) t :=
  fun t _ ↦ ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) |>.congr_deriv (by ring))
    |>.hasDerivWithinAt

/-- Integrability of the unit-interval polygamma kernel $x^{z-1} (\log x)^m / (1 - x)$ on $(0, 1)$
for integer $m \ge 1$ and real $z > 0$. -/
theorem integrableOn_real_polygamma_unitInterval {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun x : ℝ ↦ x ^ (z - 1) * (Real.log x) ^ m / (1 - x)) (Ioo (0 : ℝ) 1) := by
  rw [← image_exp_neg_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  have hbase := (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hm hz).const_mul ((-1 : ℝ) ^ m)
  refine IntegrableOn.congr_fun hbase (fun t (_ht : 0 < t) ↦ ?_) measurableSet_Ioi
  symm
  rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos (-t))), neg_neg, smul_eq_mul,
    ← Real.exp_mul, Real.log_exp]
  have : (-t) ^ m = (-1 : ℝ) ^ m * t ^ m := by rw [← neg_one_mul, mul_pow]
  rw [this, mul_div_assoc', ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  have hexp : -t + -t * (z - 1) = -z * t := by ring
  rw [hexp]
  ring

/-- **Real unit-interval integral representation of the polygamma function**:
for integer $m \ge 1$ and real $z > 0$,
$\psi^{(m)}(z) = -\int_0^1 \frac{x^{z-1} \log^m(x)}{1 - x}\,dx$. -/
theorem real_polygamma_eq_neg_integral_unitInterval {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 0 < z) :
    Real.polygamma m z = -∫ x in (0 : ℝ)..1, x ^ (z - 1) * (Real.log x) ^ m / (1 - x) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  have hcongr : ∫ t in Ioi (0 : ℝ),
      |-Real.exp (-t)| •
        (Real.exp (-t) ^ (z - 1) * (Real.log (Real.exp (-t))) ^ m / (1 - Real.exp (-t))) =
      (-1 : ℝ) ^ m * ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-z * t) / (1 - Real.exp (-t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (_ht : 0 < t) ↦ ?_
    rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos (-t))), neg_neg, smul_eq_mul,
      ← Real.exp_mul, Real.log_exp]
    have : (-t) ^ m = (-1 : ℝ) ^ m * t ^ m := by rw [← neg_one_mul, mul_pow]
    rw [this, mul_div_assoc', ← mul_assoc, ← mul_assoc, ← Real.exp_add]
    have hexp : -t + -t * (z - 1) = -z * t := by ring
    rw [hexp]; ring
  rw [hcongr, ← Real.neg_one_pow_mul_polygamma_eq_integral hm hz]
  have h1 : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m + 1) * Real.polygamma m z) = -Real.polygamma m z := by
    rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      neg_one_mul]
  linarith

/-- Integrability of the complex unit-interval polygamma kernel $x^{z-1} (\log x)^m / (1 - x)$ on
$(0, 1)$ for integer $m \ge 1$ and $\Re(z) > 0$. -/
theorem integrableOn_polygamma_unitInterval {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (Real.log x : ℂ) ^ m / (1 - (x : ℂ)))
      (Ioo (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (Real.log x : ℂ) ^ m / (1 - (x : ℂ)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.div ?_
      (continuousOn_const.sub Complex.continuous_ofReal.continuousOn) fun x hx ↦ ?_
    · have hlog : ContinuousOn Real.log (Ioo (0 : ℝ) 1) :=
        Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne'
      refine ContinuousOn.mul ?_ ((Complex.continuous_ofReal.comp_continuousOn hlog).pow m)
      exact Complex.continuous_ofReal.continuousOn.cpow continuousOn_const fun x hx ↦
        Complex.ofReal_mem_slitPlane.mpr hx.1
    · intro h0
      have : (1 : ℝ) = x := by exact_mod_cast sub_eq_zero.mp h0
      linarith [hx.2]
  refine Integrable.mono' (integrableOn_real_polygamma_unitInterval hm hz).norm hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  rw [norm_div, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0 (z - 1),
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_of_pos (sub_pos.mpr hx1)]
  have hsub : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hx1)]
  rw [hsub, Complex.sub_re, Complex.one_re]

/-- **Complex unit-interval integral representation of the polygamma function**:
for integer $m \ge 1$ and $\Re(z) > 0$,
$\psi^{(m)}(z) = -\int_0^1 \frac{x^{z-1} \log^m(x)}{1 - x}\,dx$. -/
theorem polygamma_eq_neg_integral_unitInterval {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.re) :
    Complex.polygamma m z =
      -∫ x in (0 : ℝ)..1, (x : ℂ) ^ (z - 1) * (Real.log x : ℂ) ^ m / (1 - (x : ℂ)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  let F : ℕ → ℝ → ℂ := fun k t ↦ (t : ℂ) ^ m * Complex.exp (-(z + (k : ℂ)) * (t : ℂ))
  have hcongr : ∫ t in Ioi (0 : ℝ),
      |-Real.exp (-t)| •
        ((Real.exp (-t) : ℂ) ^ (z - 1) * (Real.log (Real.exp (-t)) : ℂ) ^ m /
          (1 - (Real.exp (-t) : ℂ))) =
      (-1 : ℂ) ^ m * ∫ t in Ioi (0 : ℝ), ∑' k : ℕ, F k t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp [F]
    rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos (-t))), neg_neg,
      Complex.ofReal_exp, Complex.ofReal_neg, Real.log_exp]
    have hcpow : (Complex.exp (-(t : ℂ))) ^ (z - 1) = Complex.exp (-(t : ℂ) * (z - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
    have hpow : ((-t : ℝ) : ℂ) ^ m = (-1 : ℂ) ^ m * (t : ℂ) ^ m := by
      rw [Complex.ofReal_neg, ← neg_one_mul, mul_pow]
    have hgeom : (1 - Complex.exp (-(t : ℂ)))⁻¹ = ∑' k : ℕ, (Complex.exp (-(t : ℂ))) ^ k := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
      refine (hasSum_geometric_of_norm_lt_one ?_).tsum_eq.symm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have htsum : ∑' k : ℕ, (t : ℂ) ^ m * Complex.exp (-(z + (k : ℂ)) * (t : ℂ)) =
        (t : ℂ) ^ m * Complex.exp (-z * (t : ℂ)) * (1 - Complex.exp (-(t : ℂ)))⁻¹ := by
      rw [hgeom, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hcpow, hpow, htsum, div_eq_mul_inv]
    have hexp_comb : Complex.exp (-(t : ℂ)) * Complex.exp (-(t : ℂ) * (z - 1)) =
        Complex.exp (-z * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination ((-1 : ℂ) ^ m * (t : ℂ) ^ m * (1 - Complex.exp (-(t : ℂ)))⁻¹) * hexp_comb
  have hm_re : 0 < (((m : ℂ) + 1)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi (0 : ℝ)) := by
    intro k
    have hzk : 0 < (z + (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlap := Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi
      (by norm_num : (0 : ℝ) < 1) hm_re hzk
    refine IntegrableOn.congr_fun hlap (fun t (_ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp only [F, add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_one, Complex.cpow_one]
    congr 2; ring
  have hF_eval : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), F k t =
      (m.factorial : ℂ) / (z + (k : ℂ)) ^ (m + 1) := by
    intro k
    have hzk : 0 < (z + (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlap := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi
      (by norm_num : (0 : ℝ) < 1) hm_re hzk
    have heq : ∫ t in Ioi (0 : ℝ), F k t =
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (((m : ℂ) + 1) - 1) *
          Complex.exp (-((u : ℂ) ^ ((1 : ℝ) : ℂ)) * (z + (k : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (_ht : 0 < t) ↦ ?_
      simp only [F, add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_one,
        Complex.cpow_one]
      congr 2; ring
    rw [heq, hlap]
    simp only [Complex.ofReal_one, inv_one, one_mul, div_one]
    have hgam : Complex.Gamma ((m : ℂ) + 1) = (m.factorial : ℂ) :=
      Complex.Gamma_nat_eq_factorial m
    have hcpow : (z + (k : ℂ)) ^ (-((m : ℂ) + 1)) = 1 / (z + (k : ℂ)) ^ (m + 1) := by
      rw [show -((m : ℂ) + 1) = -(((m + 1 : ℕ) : ℂ)) by push_cast; ring,
        Complex.cpow_neg, Complex.cpow_natCast, one_div]
    rw [hgam, hcpow, mul_one_div]
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F k t‖) := by
    have hnorm_eq : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
        (m.factorial : ℝ) / (z.re + (k : ℝ)) ^ (m + 1) := by
      intro k
      have hzk_re : 0 < z.re + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hcongr_norm : ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
          (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ m * Complex.exp (-((z.re + (k : ℝ) : ℝ) : ℂ) * (t : ℂ))).re := by
        have hreal_int : IntegrableOn
            (fun t : ℝ ↦ (t : ℂ) ^ m * Complex.exp (-((z.re + (k : ℝ) : ℝ) : ℂ) * (t : ℂ)))
            (Ioi (0 : ℝ)) := by
          have h1 := Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi
            (by norm_num : (0 : ℝ) < 1) hm_re
            (by simpa using hzk_re : 0 < (((z.re + (k : ℝ) : ℝ) : ℂ)).re)
          refine IntegrableOn.congr_fun h1 (fun t (_ht : 0 < t) ↦ ?_) measurableSet_Ioi
          simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_one,
            Complex.cpow_one]
          congr 2; ring
        have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hreal_int
        simp only [Complex.reCLM_apply] at hcomm
        rw [← hcomm]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp [F]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
          Complex.norm_exp]
        have hre1 : (-(z + (k : ℂ)) * (t : ℂ)).re = -(z.re + (k : ℝ)) * t := by
          simp [Complex.mul_re]
        have hre2 : ((t : ℂ) ^ m * Complex.exp (-((z.re + (k : ℝ) : ℝ) : ℂ) * (t : ℂ))).re =
            t ^ m * Real.exp (-(z.re + (k : ℝ)) * t) := by
          have : (-((z.re + (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
              ((-(z.re + (k : ℝ)) * t : ℝ) : ℂ) := by push_cast; ring
          rw [this, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [hre1, hre2]
      have hreal_eval : ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ m * Complex.exp (-((z.re + (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
          ((m.factorial : ℝ) / (z.re + (k : ℝ)) ^ (m + 1) : ℝ) := by
        have hlap := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi
          (by norm_num : (0 : ℝ) < 1) hm_re
          (by simpa using hzk_re : 0 < (((z.re + (k : ℝ) : ℝ) : ℂ)).re)
        have heq : ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ m * Complex.exp (-((z.re + (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (((m : ℂ) + 1) - 1) *
              Complex.exp (-((u : ℂ) ^ ((1 : ℝ) : ℂ)) * ((z.re + (k : ℝ) : ℝ) : ℂ)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t (_ht : 0 < t) ↦ ?_
          simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_one,
            Complex.cpow_one]
          congr 2; ring
        rw [heq, hlap]
        simp only [Complex.ofReal_one, inv_one, one_mul, div_one]
        have hgam : Complex.Gamma ((m : ℂ) + 1) = (m.factorial : ℂ) :=
          Complex.Gamma_nat_eq_factorial m
        have hcpow : (((z.re + (k : ℝ) : ℝ) : ℂ)) ^ (-((m : ℂ) + 1)) =
            1 / (((z.re + (k : ℝ) : ℝ) : ℂ)) ^ (m + 1) := by
          rw [show -((m : ℂ) + 1) = -(((m + 1 : ℕ) : ℂ)) by push_cast; ring,
            Complex.cpow_neg, Complex.cpow_natCast, one_div]
        rw [hgam, hcpow, mul_one_div]; push_cast; rfl
      rw [hcongr_norm, hreal_eval, Complex.ofReal_re]
    simp_rw [hnorm_eq]
    have hs := Real.summable_abs_polygamma_series hm z.re
    refine hs.congr fun k ↦ ?_
    have hzk_re : 0 < z.re + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg m.factorial), abs_of_pos (pow_pos hzk_re _)]
  have hswap : ∫ t in Ioi (0 : ℝ), ∑' k : ℕ, F k t = ∑' k : ℕ, ∫ t in Ioi (0 : ℝ), F k t :=
    integral_tsum (fun k ↦ (hF_int k).aestronglyMeasurable) (by
      have hterm : (fun i : ℕ ↦ ∫⁻ a in Ioi (0 : ℝ), ‖F i a‖ₑ) =
          fun i : ℕ ↦ ENNReal.ofReal (∫ t in Ioi (0 : ℝ), ‖F i t‖) := by
        ext i
        exact (ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
      rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_sum]
      exact ENNReal.ofReal_ne_top)
  rw [hcongr, hswap]
  simp_rw [hF_eval]
  have hz_ne : ∀ k : ℕ, z + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have : (z + (k : ℂ)).re = 0 := by rw [hk, Complex.zero_re]
    simp only [Complex.add_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpg := (Complex.hasSum_polygamma hm hz_ne).tsum_eq
  have hmul : -((-1 : ℂ) ^ m * ∑' k : ℕ, (m.factorial : ℂ) / (z + (k : ℂ)) ^ (m + 1)) =
      ∑' k : ℕ, (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / (z + (k : ℂ)) ^ (m + 1) := by
    rw [← neg_mul, show -((-1 : ℂ) ^ m) = (-1 : ℂ) ^ (m + 1) by rw [pow_succ]; ring,
      ← tsum_mul_left]
    exact tsum_congr fun k ↦ (mul_div_assoc _ _ _).symm
  rw [hmul, hpg]

/-- **Polygamma--zeta--harmonic identity**: for integer $m \ge 1$ and
$\Re(z) > -1$,
$\psi^{(m)}(z + 1) = (-1)^{m+1} m!\,\left(\zeta(m + 1) - H_z^{(m+1)}\right)$. -/
theorem polygamma_add_one_eq_zeta_sub_analyticGenHarmonic {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : -1 < z.re) :
    Complex.polygamma m (z + 1) =
      (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) *
        (riemannZeta ((m + 1 : ℕ) : ℂ) - analyticGenHarmonic (m + 1) z) := by
  have hz1_ne : ∀ k : ℕ, z + 1 + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre : (z + 1 + (k : ℂ)).re = 0 := by rw [hk, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs1_real : HasSum (fun k : ℕ ↦ (1 / ((k + 1 : ℝ) ^ (m + 1)) : ℝ))
      (riemannZeta ((m + 1 : ℕ) : ℂ)).re :=
    Harmonic.hasSum_one_div_nat_add_one_pow (by omega)
  have hs1 : HasSum (fun k : ℕ ↦ (1 / ((k + 1 : ℂ) ^ (m + 1))))
      (riemannZeta ((m + 1 : ℕ) : ℂ)) := by
    have hcoe := Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ m + 1)
    rw [← hcoe]
    refine (Complex.hasSum_ofReal.mpr hs1_real).congr_fun fun k ↦ ?_
    push_cast; rfl
  have hpg := Complex.hasSum_polygamma hm hz1_ne
  have hfac_ne : ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
  have hs2 : HasSum (fun k : ℕ ↦ 1 / (((k + 1 : ℂ) + z) ^ (m + 1)))
      (Complex.polygamma m (z + 1) / ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ))) := by
    refine (hpg.div_const ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ))).congr_fun fun k ↦ ?_
    rw [show z + 1 + (k : ℂ) = (k + 1 : ℂ) + z by ring,
      div_div, mul_comm (((k + 1 : ℂ) + z) ^ (m + 1)), ← div_div, div_self hfac_ne]
  have hdiff := (hs1.sub hs2).tsum_eq
  rw [analyticGenHarmonic_apply, hdiff, sub_sub_cancel, mul_div_cancel₀ _ hfac_ne]

/-- Natural-number specialization of `\label{1.3}`: for integer $m \ge 1$ and $k \in \mathbb{N}$,
$\psi^{(m)}(k + 1) = (-1)^{m+1} m!\,\left(\zeta(m + 1) - H_k^{(m+1)}\right)$. -/
theorem real_polygamma_nat_add_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Real.polygamma m ((k : ℝ) + 1) =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) *
        ((riemannZeta ((m + 1 : ℕ) : ℂ)).re - Harmonic.genHarmonic k ((m + 1 : ℕ) : ℝ)) := by
  have hc := polygamma_add_one_eq_zeta_sub_analyticGenHarmonic hm
    (z := (k : ℂ)) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [analyticGenHarmonic_natCast (by omega : 1 ≤ m + 1) k,
    ← Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ m + 1)] at hc
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hofReal := Real.ofReal_polygamma_of_pos m hpos
  rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at hofReal
  rw [← hofReal] at hc
  have hrhs : ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) *
      ((((riemannZeta ((m + 1 : ℕ) : ℂ)).re : ℝ) : ℂ) -
        (Harmonic.genHarmonic k ((m + 1 : ℕ) : ℝ) : ℂ))) =
      (((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) *
        ((riemannZeta ((m + 1 : ℕ) : ℂ)).re - Harmonic.genHarmonic k ((m + 1 : ℕ) : ℝ)) : ℝ) :
        ℂ) := by
    push_cast; rfl
  rw [hrhs] at hc
  exact Complex.ofReal_injective hc

/-! ### Trigonometric Beta Integral (`(1.4)`) -/

private lemma image_sin_sq_Ioo :
    (fun x : ℝ ↦ (Real.sin x) ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hs0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin x < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], hx1.le⟩
        ⟨by linarith [Real.pi_pos], le_refl _⟩ hx1
    exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
  · rintro ⟨ht0, ht1⟩
    have hsqrt_lt : Real.sqrt t < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt ht0.le ht1
    refine ⟨Real.arcsin (Real.sqrt t), ?_, ?_⟩
    · exact ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ht0),
        Real.arcsin_lt_pi_div_two.mpr hsqrt_lt⟩
    · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg t]) hsqrt_lt.le, Real.sq_sqrt ht0.le]

private lemma injOn_sin_sq_Ioo :
    InjOn (fun x : ℝ ↦ (Real.sin x) ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hsx : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hsy : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
  have hsin_eq : Real.sin x = Real.sin y := by
    nlinarith [show (Real.sin x) ^ 2 = (Real.sin y) ^ 2 from hxy]
  exact Real.strictMonoOn_sin.injOn
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
    ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ hsin_eq

private lemma hasDerivWithinAt_sin_sq_Ioo :
    ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun u : ℝ ↦ (Real.sin u) ^ 2) (2 * Real.sin x * Real.cos x)
        (Ioo (0 : ℝ) (Real.pi / 2)) x :=
  fun x _ ↦ (((Real.hasDerivAt_sin x).pow 2).congr_deriv (by ring)).hasDerivWithinAt

/-- **Real trigonometric Euler beta integral**: for real $\alpha, \beta > 0$,
$\mathrm{B}(\alpha, \beta) = 2 \int_0^{\pi/2} \sin^{2\alpha - 1}(x) \cos^{2\beta - 1}(x)\,dx$. -/
theorem real_beta_eq_two_mul_integral_sin_cos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α β =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1) := by
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow hα hβ,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← image_sin_sq_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo injOn_sin_sq_Ioo,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hs : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have h1 : 1 - (Real.sin x) ^ 2 = (Real.cos x) ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [abs_of_pos (by positivity), smul_eq_mul, h1, ← Real.rpow_natCast (Real.sin x) 2,
    ← Real.rpow_natCast (Real.cos x) 2, ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le]
  have hsin_prod : Real.sin x * (Real.sin x) ^ ((2 : ℕ) * (α - 1)) =
      (Real.sin x) ^ (2 * α - 1) := by
    calc Real.sin x * (Real.sin x) ^ ((2 : ℕ) * (α - 1))
        = (Real.sin x) ^ (1 : ℝ) * (Real.sin x) ^ ((2 : ℕ) * (α - 1)) := by rw [Real.rpow_one]
      _ = (Real.sin x) ^ (2 * α - 1) := by rw [← Real.rpow_add hs]; congr 1; push_cast; ring
  have hcos_prod : Real.cos x * (Real.cos x) ^ ((2 : ℕ) * (β - 1)) =
      (Real.cos x) ^ (2 * β - 1) := by
    calc Real.cos x * (Real.cos x) ^ ((2 : ℕ) * (β - 1))
        = (Real.cos x) ^ (1 : ℝ) * (Real.cos x) ^ ((2 : ℕ) * (β - 1)) := by rw [Real.rpow_one]
      _ = (Real.cos x) ^ (2 * β - 1) := by rw [← Real.rpow_add hc]; congr 1; push_cast; ring
  calc 2 * Real.sin x * Real.cos x *
          ((Real.sin x) ^ ((2 : ℕ) * (α - 1)) * (Real.cos x) ^ ((2 : ℕ) * (β - 1)))
      = 2 * (Real.sin x * (Real.sin x) ^ ((2 : ℕ) * (α - 1))) *
          (Real.cos x * (Real.cos x) ^ ((2 : ℕ) * (β - 1))) := by ring
    _ = 2 * ((Real.sin x) ^ (2 * α - 1) * (Real.cos x) ^ (2 * β - 1)) := by
      rw [hsin_prod, hcos_prod]; ring

/-- **Complex trigonometric Euler beta integral**: for $\Re(\alpha) > 0$ and
$\Re(\beta) > 0$,
$\mathrm{B}(\alpha, \beta) = \frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha + \beta)} =
2 \int_0^{\pi/2} \sin^{2\alpha - 1}(x) \cos^{2\beta - 1}(x)\,dx$. -/
theorem betaIntegral_eq_two_mul_integral_sin_cos {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    Complex.betaIntegral α β = Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) ∧
      Complex.betaIntegral α β =
        2 * ∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.sin x : ℂ) ^ (2 * α - 1) * (Real.cos x : ℂ) ^ (2 * β - 1) := by
  refine ⟨Complex.betaIntegral_eq_Gamma_mul_div α β hα hβ, ?_⟩
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← image_sin_sq_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo injOn_sin_sq_Ioo,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hs : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have h1 : (1 : ℂ) - (((Real.sin x) ^ 2 : ℝ) : ℂ) = (((Real.cos x) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1; linarith [Real.sin_sq_add_cos_sq x]
  have hrpow_sq : ∀ {r : ℝ} (hr : 0 < r) (w : ℂ),
      ((r : ℂ) * (((r ^ 2 : ℝ) : ℂ) ^ w)) = (r : ℂ) ^ (2 * w + 1) := by
    intro r hr w
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    have hr2_ne : (((r ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hr2_ne, Complex.cpow_def_of_ne_zero hr_ne,
      ← Complex.ofReal_log hr2_pos.le, ← Complex.ofReal_log hr.le, Real.log_pow]
    have hr1 : (r : ℂ) = Complex.exp (Real.log r) := by
      rw [← Complex.ofReal_exp, Real.exp_log hr]
    conv_lhs => arg 1; rw [hr1]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [abs_of_pos (by positivity), Complex.real_smul, h1, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  calc 2 * (Real.sin x : ℂ) * (Real.cos x : ℂ) *
          ((((Real.sin x) ^ 2 : ℝ) : ℂ) ^ (α - 1) * (((Real.cos x) ^ 2 : ℝ) : ℂ) ^ (β - 1))
      = 2 * (((Real.sin x : ℂ) * ((((Real.sin x) ^ 2 : ℝ) : ℂ) ^ (α - 1))) *
          ((Real.cos x : ℂ) * ((((Real.cos x) ^ 2 : ℝ) : ℂ) ^ (β - 1)))) := by ring
    _ = 2 * ((Real.sin x : ℂ) ^ (2 * α - 1) * (Real.cos x : ℂ) ^ (2 * β - 1)) := by
          rw [hrpow_sq hs (α - 1), hrpow_sq hc (β - 1)]
          have ha : 2 * (α - 1) + 1 = 2 * α - 1 := by ring
          have hb : 2 * (β - 1) + 1 = 2 * β - 1 := by ring
          rw [ha, hb]

/-! ### Logarithmic Complex Arctangent and Equation `(1.5)` -/

private lemma one_add_I_mul_ne_zero {z : ℂ} (hz₁ : z ≠ Complex.I) :
    1 + Complex.I * z ≠ 0 := by
  intro h0
  apply hz₁
  calc z = -1 * (Complex.I ^ 2 * z) := by rw [Complex.I_sq]; ring
    _ = -Complex.I * (1 + Complex.I * z) + Complex.I := by ring
    _ = Complex.I := by rw [h0]; ring

private lemma one_sub_I_mul_ne_zero {z : ℂ} (hz₂ : z ≠ -Complex.I) :
    1 - Complex.I * z ≠ 0 := by
  intro h0
  apply hz₂
  calc z = -1 * (Complex.I ^ 2 * z) := by rw [Complex.I_sq]; ring
    _ = Complex.I * (1 - Complex.I * z) - Complex.I := by ring
    _ = -Complex.I := by rw [h0]; ring

private lemma one_add_sq_eq_mul (z : ℂ) :
    1 + z ^ 2 = (1 + Complex.I * z) * (1 - Complex.I * z) := by
  calc 1 + z ^ 2 = 1 - Complex.I ^ 2 * z ^ 2 := by rw [Complex.I_sq]; ring
    _ = (1 + Complex.I * z) * (1 - Complex.I * z) := by ring

/-- Logarithmic form of the complex inverse tangent for $z \neq \pm i$, together with explicit
nonvanishing of the denominator $1 + z^2$ and logarithm argument $(1 + iz)^2 / (1 + z^2)$:
$\arctan(z) = -\frac{i}{2}\log\left(\frac{(1 + iz)^2}{1 + z^2}\right)$. -/
theorem arctan_eq_neg_I_div_two_mul_log_sq {z : ℂ} (hz₁ : z ≠ Complex.I)
    (hz₂ : z ≠ -Complex.I) :
    1 + z ^ 2 ≠ 0 ∧
      (1 + Complex.I * z) ^ 2 / (1 + z ^ 2) ≠ 0 ∧
      Complex.arctan z =
        -Complex.I / 2 * Complex.log ((1 + Complex.I * z) ^ 2 / (1 + z ^ 2)) := by
  have hu := one_add_I_mul_ne_zero hz₁
  have hv := one_sub_I_mul_ne_zero hz₂
  have hden : 1 + z ^ 2 ≠ 0 := by
    rw [one_add_sq_eq_mul]
    exact mul_ne_zero hu hv
  have hquot : (1 + Complex.I * z) ^ 2 / (1 + z ^ 2) =
      (1 + z * Complex.I) / (1 - z * Complex.I) := by
    rw [one_add_sq_eq_mul z, sq, mul_div_mul_left _ _ hu, mul_comm Complex.I z]
  refine ⟨hden, div_ne_zero (pow_ne_zero 2 hu) hden, ?_⟩
  rw [Complex.arctan, hquot]

private lemma arg_div_and_mul_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ((1 + Complex.I * z) * (1 - Complex.I * z)).arg ≠ Real.pi ∧
      ((1 + Complex.I * z) / (1 - Complex.I * z)).arg ≠ Real.pi ∧
      (1 + Complex.I * z).arg ≠ Real.pi ∧
      ((1 + Complex.I * z) * (1 - Complex.I * z)).arg +
        ((1 + Complex.I * z) / (1 - Complex.I * z)).arg =
        2 * (1 + Complex.I * z).arg := by
  set u : ℂ := 1 + Complex.I * z
  set v : ℂ := 1 - Complex.I * z
  set q : ℂ := starRingEnd ℂ v
  have hu_im : 0 < u.im := by simp [u, hz]
  have hv_im : v.im < 0 := by simp [v, hz]
  have hq_im : 0 < q.im := by simp [q, v, hz]
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hu_im; linarith
  have hv_ne : v ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hv_im; linarith
  have hq_ne : q ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hq_im; linarith
  have hu_abs := Complex.abs_arg_sub_pi_div_two_lt_of_im_pos hu_im
  have hq_abs := Complex.abs_arg_sub_pi_div_two_lt_of_im_pos hq_im
  have hu_arg : 0 < u.arg ∧ u.arg < Real.pi := by
    rw [abs_lt] at hu_abs; exact ⟨by linarith, by linarith⟩
  have hq_arg : 0 < q.arg ∧ q.arg < Real.pi := by
    rw [abs_lt] at hq_abs; exact ⟨by linarith, by linarith⟩
  have hv_arg : -Real.pi < v.arg ∧ v.arg < 0 :=
    ⟨Complex.neg_pi_lt_arg v, Complex.arg_neg_iff.mpr hv_im⟩
  have hq_arg_eq : q.arg = -v.arg := by
    rw [show q = starRingEnd ℂ v from rfl, Complex.arg_conj]
    exact ite_eq_right_iff.mpr fun hpi ↦ (by linarith [hv_arg.2, Real.pi_pos] : False).elim
  have huq_im : (u * q).im = 2 * z.re := by
    simp [u, q, v, Complex.mul_im]; ring
  have hsin_sum_pos : 0 < Real.sin (u.arg + q.arg) := by
    have htrig : (u * q).im = ‖u‖ * ‖q‖ * Real.sin (u.arg + q.arg) := by
      rw [Complex.mul_im, ← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_sin_arg u,
        ← Complex.norm_mul_cos_arg q, ← Complex.norm_mul_sin_arg q, Real.sin_add]
      ring
    have hnorm_pos : 0 < ‖u‖ * ‖q‖ :=
      mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hq_ne)
    have him_pos : 0 < (u * q).im := by linarith
    rw [htrig] at him_pos
    exact pos_of_mul_pos_right him_pos hnorm_pos.le
  have hsum_lt_pi : u.arg + q.arg < Real.pi := by
    by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, Real.sin_pi] at hsin_sum_pos
      linarith
    · have ht_pos : 0 < u.arg + q.arg - Real.pi := by linarith
      have ht_lt : u.arg + q.arg - Real.pi < Real.pi := by linarith [hu_arg.2, hq_arg.2]
      have hsin_t : 0 < Real.sin (u.arg + q.arg - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt
      have hsin_neg : Real.sin (u.arg + q.arg) = -Real.sin (u.arg + q.arg - Real.pi) := by
        calc Real.sin (u.arg + q.arg)
            = Real.sin ((u.arg + q.arg - Real.pi) + Real.pi) := by ring_nf
          _ = -Real.sin (u.arg + q.arg - Real.pi) := Real.sin_add_pi _
      linarith
  have hmul_arg : (u * v).arg = u.arg + v.arg :=
    Complex.arg_mul hu_ne hv_ne ⟨by linarith [hu_arg.1, hv_arg.1], by linarith [hu_arg.2, hv_arg.2]⟩
  have hdiv_arg : (u / v).arg = u.arg - v.arg :=
    (Complex.arg_div_eq_sub_arg_iff hu_ne hv_ne).mpr
      ⟨by linarith [hu_arg.1, hv_arg.2, Real.pi_pos], by linarith [hq_arg_eq, hsum_lt_pi]⟩
  refine ⟨?_, ?_, hu_arg.2.ne, ?_⟩
  · rw [hmul_arg]; linarith [hu_arg.2, hv_arg.2]
  · rw [hdiv_arg]; linarith [hq_arg_eq, hsum_lt_pi]
  · rw [hmul_arg, hdiv_arg]; ring

/-- **Sharp branch-cut characterization of `\label{1.5}`**: for
$z \in \mathbb{C} \setminus \{\pm i\}$, the principal-branch identity
$\log(1 + iz) = \frac{1}{2}\log(1 + z^2) + i\arctan(z)$ holds if and only if
$\Re(z) \neq 0$ or $\Im(z) > -1$. -/
theorem log_one_add_I_mul_iff {z : ℂ} (hz₁ : z ≠ Complex.I) (hz₂ : z ≠ -Complex.I) :
    Complex.log (1 + Complex.I * z) =
      1 / 2 * Complex.log (1 + z ^ 2) + Complex.I * Complex.arctan z ↔
      z.re ≠ 0 ∨ -1 < z.im := by
  have hu := one_add_I_mul_ne_zero hz₁
  have hv := one_sub_I_mul_ne_zero hz₂
  have hfac := one_add_sq_eq_mul z
  have hrhs : 1 / 2 * Complex.log (1 + z ^ 2) + Complex.I * Complex.arctan z =
      1 / 2 * (Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
        Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z))) := by
    rw [Complex.arctan, hfac, mul_comm z Complex.I]
    calc 1 / 2 * Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
            Complex.I * (-Complex.I / 2 *
              Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z)))
        = 1 / 2 * Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) -
            1 / 2 * Complex.I ^ 2 *
              Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z)) := by ring
      _ = 1 / 2 * (Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
            Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z))) := by
          rw [Complex.I_sq]; ring
  rw [hrhs]
  have hre_eq : (Complex.log (1 + Complex.I * z)).re =
      (1 / 2 * (Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
        Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z)))).re := by
    have hhalf : ((1 / 2 : ℂ) * (Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
        Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z)))).re =
        1 / 2 * ((Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z))).re +
          (Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z))).re) := by
      simp [Complex.mul_re]
    rw [hhalf, Complex.log_re, Complex.log_re, Complex.log_re, norm_mul, norm_div,
      Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv),
      Real.log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)]
    ring
  have him_iff : (Complex.log (1 + Complex.I * z) =
      1 / 2 * (Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
        Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z)))) ↔
      2 * (1 + Complex.I * z).arg =
        ((1 + Complex.I * z) * (1 - Complex.I * z)).arg +
          ((1 + Complex.I * z) / (1 - Complex.I * z)).arg := by
    rw [Complex.ext_iff]
    simp only [hre_eq, true_and, Complex.log_im]
    have him_rhs : ((1 / 2 : ℂ) * (Complex.log ((1 + Complex.I * z) * (1 - Complex.I * z)) +
        Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z)))).im =
        1 / 2 * (((1 + Complex.I * z) * (1 - Complex.I * z)).arg +
          ((1 + Complex.I * z) / (1 - Complex.I * z)).arg) := by
      simp [Complex.mul_im, Complex.log_im]
    rw [him_rhs]
    constructor <;> intro h <;> linarith
  rw [him_iff]
  rcases lt_trichotomy z.re 0 with hre_neg | hre_zero | hre_pos
  · refine iff_of_true ?_ (Or.inl hre_neg.ne)
    let w : ℂ := -starRingEnd ℂ z
    have hw_pos : 0 < w.re := by simp [w]; linarith
    have hconj_u : 1 + Complex.I * z = starRingEnd ℂ (1 + Complex.I * w) := by
      apply Complex.ext <;> simp [w]
    have hconj_v : 1 - Complex.I * z = starRingEnd ℂ (1 - Complex.I * w) := by
      apply Complex.ext <;> simp [w]
    obtain ⟨hmulw_ne_pi, hdivw_ne_pi, huw_ne_pi, hw_eq⟩ := arg_div_and_mul_of_re_pos hw_pos
    have h1 : (starRingEnd ℂ (1 + Complex.I * w)).arg = -(1 + Complex.I * w).arg := by
      rw [Complex.arg_conj]
      exact ite_eq_right_iff.mpr fun h ↦ (huw_ne_pi h).elim
    have h2 : (starRingEnd ℂ ((1 + Complex.I * w) * (1 - Complex.I * w))).arg =
        -((1 + Complex.I * w) * (1 - Complex.I * w)).arg := by
      rw [Complex.arg_conj]
      exact ite_eq_right_iff.mpr fun h ↦ (hmulw_ne_pi h).elim
    have h3 : (starRingEnd ℂ ((1 + Complex.I * w) / (1 - Complex.I * w))).arg =
        -((1 + Complex.I * w) / (1 - Complex.I * w)).arg := by
      rw [Complex.arg_conj]
      exact ite_eq_right_iff.mpr fun h ↦ (hdivw_ne_pi h).elim
    rw [hconj_u, hconj_v, ← map_mul, ← map_div₀, h1, h2, h3]
    linarith
  · set b : ℝ := z.im
    have hz_eq : z = (b : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre_zero, b]
    have hb1 : b ≠ 1 := fun hb ↦ hz₁ (by rw [hz_eq, hb]; simp)
    have hbm1 : b ≠ -1 := fun hb ↦ hz₂ (by rw [hz_eq, hb]; simp)
    have hu_real : 1 + Complex.I * z = ((1 - b : ℝ) : ℂ) := by
      rw [hz_eq]
      calc 1 + Complex.I * ((b : ℂ) * Complex.I) = 1 + (b : ℂ) * Complex.I ^ 2 := by ring
        _ = ((1 - b : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hv_real : 1 - Complex.I * z = ((1 + b : ℝ) : ℂ) := by
      rw [hz_eq]
      calc 1 - Complex.I * ((b : ℂ) * Complex.I) = 1 - (b : ℂ) * Complex.I ^ 2 := by ring
        _ = ((1 + b : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hmul_real : (1 + Complex.I * z) * (1 - Complex.I * z) = ((1 - b ^ 2 : ℝ) : ℂ) := by
      rw [hu_real, hv_real, ← Complex.ofReal_mul]; congr 1; ring
    have hdiv_real : (1 + Complex.I * z) / (1 - Complex.I * z) =
        (((1 - b) / (1 + b) : ℝ) : ℂ) := by
      rw [hu_real, hv_real, ← Complex.ofReal_div]
    rw [hmul_real, hdiv_real, hu_real]
    simp only [hre_zero, ne_eq, not_true_eq_false, false_or]
    rcases lt_or_gt_of_ne hbm1 with hb_lt | hb_gt
    · refine iff_of_false ?_ (by linarith)
      rw [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ 1 - b),
        Complex.arg_ofReal_of_neg (by nlinarith : 1 - b ^ 2 < 0),
        Complex.arg_ofReal_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith))]
      linarith [Real.pi_pos]
    · refine iff_of_true ?_ hb_gt
      rcases lt_or_gt_of_ne hb1 with hb_lt1 | hb_gt1
      · rw [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ 1 - b),
          Complex.arg_ofReal_of_nonneg (by nlinarith : 0 ≤ 1 - b ^ 2),
          Complex.arg_ofReal_of_nonneg (div_nonneg (by linarith) (by linarith))]
        ring
      · rw [Complex.arg_ofReal_of_neg (by linarith : 1 - b < 0),
          Complex.arg_ofReal_of_neg (by nlinarith : 1 - b ^ 2 < 0),
          Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith))]
        ring
  · exact iff_of_true (arg_div_and_mul_of_re_pos hre_pos).2.2.2.symm (Or.inl hre_pos.ne')

/-- Real-axis specialization of `\label{1.5}`: for every $x \in \mathbb{R}$,
$\log(1 + ix) = \frac{1}{2}\log(1 + x^2) + i\arctan(x)$. -/
theorem log_one_add_I_mul_ofReal (x : ℝ) :
    Complex.log (1 + Complex.I * (x : ℂ)) =
      ((1 / 2 * Real.log (1 + x ^ 2) : ℝ) : ℂ) + Complex.I * (Real.arctan x : ℂ) := by
  have hx1 : (x : ℂ) ≠ Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hx2 : (x : ℂ) ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hiff := (log_one_add_I_mul_iff hx1 hx2).mpr (Or.inr (by simp))
  rw [hiff, Complex.ofReal_arctan]
  have hlog : Complex.log (1 + (x : ℂ) ^ 2) = (Real.log (1 + x ^ 2) : ℂ) := by
    have : 1 + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_log (by positivity)]
  rw [hlog]; push_cast; ring

/-- Genuine-carrier counterexample to the unrestricted domain $z \in \mathbb{C} \setminus \{\pm i\}$
in Equation `(1.5)` (`main.tex:97`): at $z = -2i$, $z \neq \pm i$ holds, yet
$\log(1 + i(-2i)) = \log 3 \neq \log 3 + i\pi = \frac{1}{2}\log(1 + (-2i)^2) + i\arctan(-2i)$. -/
theorem log_one_add_I_mul_counterexample_neg_two_I :
    (-2 * Complex.I : ℂ) ≠ Complex.I ∧
      (-2 * Complex.I : ℂ) ≠ -Complex.I ∧
      Complex.log (1 + Complex.I * (-2 * Complex.I)) ≠
        1 / 2 * Complex.log (1 + (-2 * Complex.I) ^ 2) +
          Complex.I * Complex.arctan (-2 * Complex.I) := by
  have h1 : (-2 * Complex.I : ℂ) ≠ Complex.I := fun h ↦ by
    have := congrArg Complex.im h; norm_num at this
  have h2 : (-2 * Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; norm_num at this
  refine ⟨h1, h2, ?_⟩
  rw [ne_eq, log_one_add_I_mul_iff h1 h2]
  simp

end Papers.arxiv_2510_15008

