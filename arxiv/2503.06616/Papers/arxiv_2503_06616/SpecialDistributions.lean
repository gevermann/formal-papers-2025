module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengxiang Xue, Yuankui Ma, Taekyun Kim, Dae
   San Kim, Wenpeng Zhang, "Probabilistic degenerate poly-Bell polynomials associated with
   random variables", arXiv:2503.06616, https://arxiv.org/abs/2503.06616. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2503_06616.AnalyticIdentities

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Special Distributions, Triple-Sum Compositions, and Conclusion Identities

Formalization of the Bernoulli, $\Gamma(1, 1)$, and Poisson specializations, the triple-sum
composition identities, the Section 3 alternating binomial identity for degenerate Bell polynomials,
and joint intended-domain non-vacuity witnesses via `Measure.infinitePi` from Sections 2 and 3 of
`arXiv:2503.06616v1`.

## Main declarations

- `Papers.arxiv_2503_06616.integrableExpSet_bernoulli`,
  `Papers.arxiv_2503_06616.degExpMoment_bernoulli`,
  `Papers.arxiv_2503_06616.degExpMomentSeries_bernoulli`,
  `Papers.arxiv_2503_06616.probDegStirlingSecond_bernoulli`,
  `Papers.arxiv_2503_06616.probDegPolyBellPoly_bernoulli_eq_sum`,
  `Papers.arxiv_2503_06616.probDegPolyBellNum_bernoulli_eq_sum` (Theorem 2.6): Bernoulli($p$)
  specializations.
- `Papers.arxiv_2503_06616.subst_degPolyExpSeries_paperDegLog`,
  `Papers.arxiv_2503_06616.probDegPolyBellPoly_eq_triple_sum`,
  `Papers.arxiv_2503_06616.probDegPolyBellPoly_bernoulli_eq_triple_sum` (Theorem 2.7):
  Carlitz-logarithm composition and triple-sum formulas from eqs. (28)--(30).
- `Papers.arxiv_2503_06616.integrable_degenerateExp_gamma_one_one`,
  `Papers.arxiv_2503_06616.degExpMoment_gamma_one_one`,
  `Papers.arxiv_2503_06616.integral_Ioi_degenerateExp_mul_exp_neg`,
  `Papers.arxiv_2503_06616.degExpMoment_gamma_one_one_zero_left`,
  `Papers.arxiv_2503_06616.mgfPowerSeries_gamma_one_one`,
  `Papers.arxiv_2503_06616.inv_factorial_smul_degExpMomentSeries_sub_one_pow_gamma_one_one`,
  `Papers.arxiv_2503_06616.probDegStirlingSecond_gamma_one_one`,
  `Papers.arxiv_2503_06616.probDegPolyBellPoly_gamma_one_one_eq_sum`,
  `Papers.arxiv_2503_06616.probDegPolyBellNum_gamma_one_one_eq_sum` (Theorem 2.8): $\Gamma(1, 1)$
  degenerate MGF and Lah--Stirling explicit formulas from eqs. (31)--(32).
- `Papers.arxiv_2503_06616.poisson_pmf_apply`,
  `Papers.arxiv_2503_06616.poisson_real_pmf_apply`,
  `Papers.arxiv_2503_06616.integrableExpSet_poisson`,
  `Papers.arxiv_2503_06616.integrable_degenerateExp_poisson`,
  `Papers.arxiv_2503_06616.degExpMoment_poisson`,
  `Papers.arxiv_2503_06616.degExpMomentSeries_poisson`,
  `Papers.arxiv_2503_06616.degExpMomentSeries_pow_poisson`,
  `Papers.arxiv_2503_06616.expect_degenerateDescFactorial_sum_poisson`,
  `Papers.arxiv_2503_06616.hasSum_expect_degenerateDescFactorial_sum_poisson`,
  `Papers.arxiv_2503_06616.sum_choose_degenerateBellPoly_eq_zero`,
  `Papers.arxiv_2503_06616.sum_choose_degenerateBellPoly_eq_zero_of_poisson`: Poisson formulas
  (eqs. (34)--(36)) and the Section 3 alternating binomial degenerate Bell identity.
- `Papers.arxiv_2503_06616.exists_probDegPolyBell_infinitePi_witnesses`: joint intended-domain
  non-vacuity witnesses via `Measure.infinitePi`.

## Source correspondence

Formalizes Theorems 2.6, 2.7, and 2.8 and eqs. (27)--(32) of Section 2, and eqs. (34)--(36) and
the concluding alternating binomial identity of Section 3 in
`main.tex` (`arXiv:2503.06616v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_06616

open Finset Filter MeasureTheory ProbabilityTheory
open scoped NNReal PowerSeries Topology unitInterval

/-! ### Bernoulli distribution and triple-sum composition formulas -/

section BernoulliSpecializations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

/-- Exponential integrability domain of a Bernoulli($p$) random variable on $\{0, 1\}$ is
$\mathbb{R}$. -/
theorem integrableExpSet_bernoulli {p : I} (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ) :
    integrableExpSet Y μ = Set.univ := by
  rw [integrableExpSet_eq_of_hasLaw hY]
  ext t
  simp [integrableExpSet, integrable_bernoulliMeasure]

/-- Degenerate exponential expectation of a Bernoulli($p$) random variable on $\{0, 1\}$:
$E[e_\lambda^Y(t)] = 1 + p (e_\lambda(t) - 1)$. -/
theorem degExpMoment_bernoulli {p : I} (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (lam t : ℝ) :
    degExpMoment Y μ lam t = 1 + (p : ℝ) * (Real.degenerateExp lam 1 t - 1) := by
  rw [degExpMoment_eq_of_hasLaw hY, degExpMoment_def, integral_bernoulliMeasure]
  simp only [id_eq, smul_eq_mul, Real.degenerateExp_zero_right, mul_one]
  ring

/-- Formal degenerate exponential moment series of a Bernoulli($p$) random variable:
$E[e_\lambda^Y(X)] = 1 + p (e_\lambda(X) - 1)$. -/
theorem degExpMomentSeries_bernoulli {p : I} (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (lam : ℝ) :
    degExpMomentSeries Y μ lam = 1 + PowerSeries.C (p : ℝ) * (PowerSeries.degExp lam 1 - 1) := by
  rw [degExpMomentSeries_eq_of_hasLaw hY]
  ext n
  rw [coeff_degExpMomentSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    map_sub, PowerSeries.coeff_degExp, PowerSeries.coeff_one, Algebra.smul_def, eq_ratCast]
  change (n.factorial : ℝ)⁻¹ * ∫ y, degenerateDescFactorial lam y n
      ∂bernoulliMeasure (1 : ℝ) 0 p = _
  rw [integral_bernoulliMeasure]
  cases n with
  | zero => simp
  | succ n =>
    simp only [smul_eq_mul, degenerateDescFactorial_zero_arg_succ, mul_zero, add_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero, zero_add]
    push_cast
    ring

/-- Probabilistic degenerate Stirling numbers of the second kind for Bernoulli($p$):
${n \brace m}_{Y, \lambda} = p^m {n \brace m}_\lambda$. -/
theorem probDegStirlingSecond_bernoulli {p : I} (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (lam : ℝ) (n m : ℕ) :
    probDegStirlingSecond Y μ lam n m = (p : ℝ) ^ m * degenerateStirlingSecond lam n m := by
  have hcast : (m.factorial : ℝ)⁻¹ = algebraMap ℚ ℝ (1 / (m.factorial : ℚ)) := by simp
  have hdeg : (n.factorial : ℝ) * PowerSeries.coeff n
      ((m.factorial : ℝ)⁻¹ • (PowerSeries.degExp lam 1 - 1) ^ m) =
      degenerateStirlingSecond lam n m := by
    rw [hcast, ← PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul,
      PowerSeries.coeff_degStirlingSecondPow, eq_ratCast]
    push_cast
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn0]
  rw [PowerSeries.coeff_smul, smul_eq_mul] at hdeg
  rw [probDegStirlingSecond_def, degExpMomentSeries_bernoulli hY lam, add_sub_cancel_left,
    mul_pow, ← map_pow, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul, ← hdeg]
  ring

/-- Explicit Bernoulli($p$) formula for `probDegPolyBellPoly` when $n \ge 1$:
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) =
\sum_{m=1}^n \frac{(1)_{m, \lambda}}{m^{k - 1}} p^m {n \brace m}_\lambda x^m$. -/
theorem probDegPolyBellPoly_bernoulli_eq_sum (k : ℤ) {p : I}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ) (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellPoly k Y μ lam x n =
      ∑ m ∈ Finset.Icc 1 n,
        degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
          (p : ℝ) ^ m * degenerateStirlingSecond lam n m * x ^ m := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rw [probDegPolyBellPoly_eq_sum k Y μ lam x hn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [probDegStirlingSecond_bernoulli hY lam n m]
  ring

/-- Explicit Bernoulli($p$) formula for `probDegPolyBellNum` when $n \ge 1$:
$\mathrm{Bel}_{n, \lambda}^{(k, Y)} =
\sum_{m=1}^n \frac{(1)_{m, \lambda}}{m^{k - 1}} p^m {n \brace m}_\lambda$. -/
theorem probDegPolyBellNum_bernoulli_eq_sum (k : ℤ) {p : I}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ) (lam : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellNum k Y μ lam n =
      ∑ m ∈ Finset.Icc 1 n,
        degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
          (p : ℝ) ^ m * degenerateStirlingSecond lam n m := by
  simpa [probDegPolyBellNum_def] using probDegPolyBellPoly_bernoulli_eq_sum k hY lam 1 hn

/-- Formal composition expansion
$\mathrm{Ei}_{k, \lambda}(\log_\lambda(1 + X)) =
\sum_{n=1}^{\infty} \left(\sum_{m=1}^n \frac{(1)_{m, \lambda}}{m^{k - 1}}
S_{1, \lambda}(n, m)\right) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_degPolyExpSeries_paperDegLog (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℤ) (lam : R) :
    (degPolyExpSeries R k lam).subst (paperDegLog R lam) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ∑ m ∈ Finset.Icc 1 n,
            algebraMap ℚ R (1 / ((m : ℚ) ^ (k - 1))) *
              degenerateDescFactorial lam 1 m * carlitzStirlingFirst lam n m := by
  have hp : PowerSeries.HasSubst (paperDegLog R lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_paperDegLog lam)
  ext n
  rw [PowerSeries.coeff_subst' hp, PowerSeries.coeff_mk]
  have hpow : ∀ m : ℕ, PowerSeries.coeff n ((paperDegLog R lam) ^ m) =
      (m.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        carlitzStirlingFirst lam n m) := fun m ↦ by
    rw [paperDegLog_pow_eq_factorial_smul_carlitzStirlingFirstPow, PowerSeries.coeff_smul,
      coeff_carlitzStirlingFirstPow, smul_eq_mul]
  cases n with
  | zero =>
    rw [ite_eq_left rfl]
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    cases m with
    | zero => simp
    | succ m => simp [hpow (m + 1)]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Finset.mul_sum]
    have hfin : (fun m : ℕ ↦ PowerSeries.coeff m (degPolyExpSeries R k lam) •
          PowerSeries.coeff (n + 1) ((paperDegLog R lam) ^ m)).support ⊆
        (Finset.Icc 1 (n + 1) : Set ℕ) := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      rcases eq_or_ne m 0 with rfl | hm0
      · exact False.elim (hm (by simp))
      · refine ⟨Nat.one_le_iff_ne_zero.mpr hm0, ?_⟩
        by_contra hmn
        exact hm (by simp [hpow m, carlitzStirlingFirst_eq_zero_of_lt lam (by omega : n + 1 < m)])
    rw [finsum_eq_sum_of_support_subset _ hfin]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : m ≠ 0 := by omega
    rw [smul_eq_mul, coeff_degPolyExpSeries, ite_eq_right hm0, hpow m]
    have hfac_nat : m.factorial = m * (m - 1).factorial := by
      cases m with
      | zero => contradiction
      | succ m' => simp [Nat.factorial_succ]
    have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hpred : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacq : (1 / (((m - 1).factorial : ℚ) * (m : ℚ) ^ k)) * (m.factorial : ℚ) =
        1 / ((m : ℚ) ^ (k - 1)) := by
      rw [hfac_nat, Nat.cast_mul, zpow_sub₀ hmq, zpow_one]
      field_simp [hmq, hpred]
    have hfacR :
        algebraMap ℚ R (1 / (((m - 1).factorial : ℚ) * (m : ℚ) ^ k)) * (m.factorial : R) =
          algebraMap ℚ R (1 / ((m : ℚ) ^ (k - 1))) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, hfacq]
    calc (algebraMap ℚ R (1 / (((m - 1).factorial : ℚ) * (m : ℚ) ^ k)) *
            degenerateDescFactorial lam 1 m) *
          ((m.factorial : R) * (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
            carlitzStirlingFirst lam (n + 1) m))
        = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
            ((algebraMap ℚ R (1 / (((m - 1).factorial : ℚ) * (m : ℚ) ^ k)) *
                (m.factorial : R)) *
              degenerateDescFactorial lam 1 m * carlitzStirlingFirst lam (n + 1) m) := by ring
      _ = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
            (algebraMap ℚ R (1 / ((m : ℚ) ^ (k - 1))) *
              degenerateDescFactorial lam 1 m * carlitzStirlingFirst lam (n + 1) m) := by
          rw [hfacR]

/-- Triple-sum generating identity for general random variables under a probability measure $\mu$:
$\mathrm{Ei}_{k, \lambda}\bigl(x (E[e_\lambda^Y(X)] - 1)\bigr) =
\sum_{j=1}^{\infty} \sum_{l=1}^j \sum_{m=1}^l \frac{(1)_{m, \lambda}}{m^{k - 1}}
S_{1, \lambda}(l, m) {j \brace l}_\lambda x^j \frac{1}{j!} (E[e_\lambda^Y(X)] - 1)^j$
and its $n$-th coefficient identity for `probDegPolyBellPoly` ($n \ge 1$). -/
theorem probDegPolyBellPoly_eq_triple_sum (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellPoly k Y μ lam x n =
      ∑ j ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 j, ∑ m ∈ Finset.Icc 1 l,
        degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
          carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
          probDegStirlingSecond Y μ lam n j * x ^ j := by
  rw [probDegPolyBellPoly_eq_sum k Y μ lam x hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hinner :
      ∑ l ∈ Finset.Icc 1 j, ∑ m ∈ Finset.Icc 1 l,
          degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
            carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
            probDegStirlingSecond Y μ lam n j * x ^ j =
        (∑ m ∈ Finset.Icc 1 j,
          (degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1)) *
            ∑ l ∈ Finset.Icc m j,
              degenerateStirlingSecond lam j l * carlitzStirlingFirst lam l m) *
          probDegStirlingSecond Y μ lam n j * x ^ j := by
    have hsplit : ∀ l ∈ Finset.Icc 1 j,
        ∑ m ∈ Finset.Icc 1 l,
          degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
            carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
            probDegStirlingSecond Y μ lam n j * x ^ j =
        ∑ m ∈ Finset.Icc 1 j,
          if m ≤ l then
            degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
              carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
              probDegStirlingSecond Y μ lam n j * x ^ j
          else 0 := by
      intro l hl
      have hlj : l ≤ j := (Finset.mem_Icc.mp hl).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmj : m ≤ j := (Finset.mem_Icc.mp hm).2
    have hinner_m : ∑ l ∈ Finset.Icc 1 j,
        (if m ≤ l then
          degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
            carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
            probDegStirlingSecond Y μ lam n j * x ^ j
        else 0) =
        ∑ l ∈ Finset.Icc m j,
          degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
            carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
            probDegStirlingSecond Y μ lam n j * x ^ j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [hinner_m, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hinner]
  have horth : ∀ m ∈ Finset.Icc 1 j,
      ∑ l ∈ Finset.Icc m j, degenerateStirlingSecond lam j l * carlitzStirlingFirst lam l m =
        if j = m then 1 else 0 := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsum := sum_degenerateStirlingSecond_mul_carlitzStirlingFirst lam j m
    rw [← hsum]
    refine Finset.sum_subset (fun l hl ↦ by
      rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)) fun l hl hnot ↦ ?_
    have hlt : l < m := by
      rw [Finset.mem_range] at hl
      rw [Finset.mem_Icc, not_and] at hnot
      omega
    rw [carlitzStirlingFirst_eq_zero_of_lt lam hlt, mul_zero]
  have hcollapse : ∑ m ∈ Finset.Icc 1 j,
      (degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1)) *
        ∑ l ∈ Finset.Icc m j,
          degenerateStirlingSecond lam j l * carlitzStirlingFirst lam l m =
      degenerateDescFactorial lam 1 j / (j : ℝ) ^ (k - 1) := by
    have hterm : ∀ m ∈ Finset.Icc 1 j,
        (degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1)) *
          ∑ l ∈ Finset.Icc m j,
            degenerateStirlingSecond lam j l * carlitzStirlingFirst lam l m =
          if j = m then degenerateDescFactorial lam 1 j / (j : ℝ) ^ (k - 1) else 0 := by
      intro m hm
      rw [horth m hm]
      split_ifs with hjm
      · subst hjm; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩]
  rw [hcollapse]

/-- Triple-sum Bernoulli($p$) formula for `probDegPolyBellPoly` when $n \ge 1$:
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) =
\sum_{j=1}^n \sum_{l=1}^j \sum_{m=1}^l \frac{(1)_{m, \lambda}}{m^{k - 1}}
S_{1, \lambda}(l, m) {j \brace l}_\lambda {n \brace j}_\lambda p^j x^j$. -/
theorem probDegPolyBellPoly_bernoulli_eq_triple_sum (k : ℤ) {p : I}
    (hY : HasLaw Y (bernoulliMeasure (1 : ℝ) 0 p) μ) (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellPoly k Y μ lam x n =
      ∑ j ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 j, ∑ m ∈ Finset.Icc 1 l,
        degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) *
          carlitzStirlingFirst lam l m * degenerateStirlingSecond lam j l *
          degenerateStirlingSecond lam n j * (p : ℝ) ^ j * x ^ j := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rw [probDegPolyBellPoly_eq_triple_sum k Y μ lam x hn]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  rw [probDegStirlingSecond_bernoulli hY lam n j]
  ring

end BernoulliSpecializations

/-! ### Exponential Gamma(1, 1) specialization -/

section GammaOneOne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

private lemma inv_mul_log_lt_one_of_lt_div {lam t : ℝ} (hlam : lam ≠ 0) (ht1 : 0 < 1 + lam * t)
    (ht2 : t < (Real.exp lam - 1) / lam) :
    lam⁻¹ * Real.log (1 + lam * t) < 1 := by
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · have hnp : 0 < -lam := neg_pos.mpr hneg
    have ht2' : t < (1 - Real.exp lam) / (-lam) := by
      have : (Real.exp lam - 1) / lam = (1 - Real.exp lam) / (-lam) := by field_simp [hlam]; ring
      rwa [← this]
    have hmul : t * (-lam) < 1 - Real.exp lam := (lt_div_iff₀ hnp).mp ht2'
    have hexp : Real.exp lam < 1 + lam * t := by linarith
    have hlog : lam < Real.log (1 + lam * t) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos lam) hexp
    have hinv_neg : -lam⁻¹ > 0 := neg_pos.mpr (inv_lt_zero.mpr hneg)
    have hmul2 : (-lam⁻¹) * lam < (-lam⁻¹) * Real.log (1 + lam * t) :=
      mul_lt_mul_of_pos_left hlog hinv_neg
    have h1 : (-lam⁻¹) * lam = -1 := by field_simp [hlam]
    linarith
  · have hmul : t * lam < Real.exp lam - 1 := (lt_div_iff₀ hpos).mp ht2
    have hexp : 1 + lam * t < Real.exp lam := by linarith
    have hlog : Real.log (1 + lam * t) < lam := by
      simpa [Real.log_exp] using Real.log_lt_log ht1 hexp
    have hmul2 : lam⁻¹ * Real.log (1 + lam * t) < lam⁻¹ * lam :=
      mul_lt_mul_of_pos_left hlog (inv_pos.mpr hpos)
    rwa [inv_mul_cancel₀ hlam] at hmul2

/-- Integrability of $e_\lambda^Y(t)$ for $Y \sim \Gamma(1, 1)$ when $\lambda \neq 0$,
$1 + \lambda t > 0$, and $t < \frac{e^\lambda - 1}{\lambda}$. -/
theorem integrable_degenerateExp_gamma_one_one (hY : HasLaw Y (gammaMeasure 1 1) μ)
    {lam t : ℝ} (hlam : lam ≠ 0) (ht1 : 0 < 1 + lam * t)
    (ht2 : t < (Real.exp lam - 1) / lam) :
    Integrable (fun ω ↦ Real.degenerateExp lam (Y ω) t) μ := by
  have hs : lam⁻¹ * Real.log (1 + lam * t) < 1 := inv_mul_log_lt_one_of_lt_div hlam ht1 ht2
  have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure zero_lt_one zero_lt_one hs
  have heq : (fun y : ℝ ↦ Real.degenerateExp lam y t) =
      fun y : ℝ ↦ Real.exp (lam⁻¹ * Real.log (1 + lam * t) * y) := by
    ext y
    rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos ht1]
    congr 1
    field_simp [hlam]
  change Integrable ((fun y : ℝ ↦ Real.degenerateExp lam y t) ∘ Y) μ
  rw [heq]
  exact hY.integrable_comp hint

/-- Degenerate exponential expectation of $Y \sim \Gamma(1, 1)$:
$E[e_\lambda^Y(t)] = \frac{1}{1 - \frac{1}{\lambda} \log(1 + \lambda t)}$ for $\lambda \neq 0$,
$1 + \lambda t > 0$, and $t < \frac{e^\lambda - 1}{\lambda}$. -/
theorem degExpMoment_gamma_one_one (hY : HasLaw Y (gammaMeasure 1 1) μ)
    {lam t : ℝ} (hlam : lam ≠ 0) (ht1 : 0 < 1 + lam * t)
    (ht2 : t < (Real.exp lam - 1) / lam) :
    degExpMoment Y μ lam t = 1 / (1 - lam⁻¹ * Real.log (1 + lam * t)) := by
  have hs : lam⁻¹ * Real.log (1 + lam * t) < 1 := inv_mul_log_lt_one_of_lt_div hlam ht1 ht2
  have heq : (fun y : ℝ ↦ Real.degenerateExp lam y t) =
      fun y : ℝ ↦ Real.exp (lam⁻¹ * Real.log (1 + lam * t) * y) := by
    ext y
    rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos ht1]
    congr 1
    field_simp [hlam]
  rw [degExpMoment_eq_of_hasLaw hY, degExpMoment_def]
  simp_rw [id_eq]
  rw [heq]
  change mgf id (gammaMeasure 1 1) (lam⁻¹ * Real.log (1 + lam * t)) = _
  rw [TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one zero_lt_one hs, div_one,
    Real.rpow_neg (sub_nonneg.mpr hs.le), Real.rpow_one, one_div]

/-- Lebesgue integral representation of $E[e_\lambda^Y(t)]$ for $Y \sim \Gamma(1, 1)$:
$\int_0^\infty e_\lambda^y(t) e^{-y}\, dy = \frac{1}{1 - \frac{1}{\lambda} \log(1 + \lambda t)}$. -/
theorem integral_Ioi_degenerateExp_mul_exp_neg {lam t : ℝ} (hlam : lam ≠ 0)
    (ht1 : 0 < 1 + lam * t) (ht2 : t < (Real.exp lam - 1) / lam) :
    ∫ y in Set.Ioi (0 : ℝ), Real.degenerateExp lam y t * Real.exp (-y) =
      1 / (1 - lam⁻¹ * Real.log (1 + lam * t)) := by
  have hdeg := degExpMoment_gamma_one_one (Y := id) (μ := gammaMeasure 1 1)
    ProbabilityTheory.HasLaw.id hlam ht1 ht2
  simp_rw [degExpMoment_def, id_eq] at hdeg
  have hint := TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one
    (fun y : ℝ ↦ Real.degenerateExp lam y t)
  rw [hdeg] at hint
  rw [hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have hy1 : y ^ ((1 : ℝ) - 1) = 1 := by simp [sub_self]
  simp only [smul_eq_mul, Real.one_rpow, Real.Gamma_one, div_one, hy1, mul_one, one_mul]
  exact mul_comm _ _

/-- Classical ($\lambda = 0$) degenerate exponential expectation of $Y \sim \Gamma(1, 1)$:
$E[e_0^Y(t)] = \frac{1}{1 - t}$ for $t < 1$. -/
theorem degExpMoment_gamma_one_one_zero_left (hY : HasLaw Y (gammaMeasure 1 1) μ)
    {t : ℝ} (ht : t < 1) :
    degExpMoment Y μ 0 t = 1 / (1 - t) := by
  rw [degExpMoment_zero_left, mgf_eq_of_hasLaw hY,
    TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one zero_lt_one ht, div_one,
    Real.rpow_neg (sub_nonneg.mpr ht.le), Real.rpow_one, one_div]

/-- Formal MGF series of $Y \sim \Gamma(1, 1)$ equals $\frac{1}{1 - X} =
\sum_{n=0}^{\infty} X^n$. -/
theorem mgfPowerSeries_gamma_one_one (hY : HasLaw Y (gammaMeasure 1 1) μ) :
    mgfPowerSeries Y μ = (PowerSeries.invOneSubPow ℝ 1).val := by
  ext n
  rw [coeff_mgfPowerSeries, moment_gammaMeasure zero_lt_one zero_lt_one hY n,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, Nat.zero_add,
    Nat.choose_zero_right, Nat.cast_one, one_pow, div_one]
  have hdesc : (descPochhammer ℝ n).eval (1 + (n : ℝ) - 1) = (n.factorial : ℝ) := by
    have hsub : 1 + (n : ℝ) - 1 = (n : ℝ) := by ring
    rw [hsub, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  rw [hdesc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Divided power identity for $Y \sim \Gamma(1, 1)$:
$\frac{1}{m!} \bigl(E[e_\lambda^Y(X)] - 1\bigr)^m = L_m(L_\lambda(X))$, where $L_m(X) =
\sum_{l=m}^{\infty} L(l, m) \frac{X^l}{l!}$. -/
theorem inv_factorial_smul_degExpMomentSeries_sub_one_pow_gamma_one_one
    (hY : HasLaw Y (gammaMeasure 1 1) μ) (lam : ℝ) (m : ℕ) :
    (m.factorial : ℝ)⁻¹ • (degExpMomentSeries Y μ lam - 1) ^ m =
      (lahPow ℝ m).subst (PowerSeries.degLog lam) := by
  have hY0 : 0 ∈ interior (integrableExpSet Y μ) := by
    rw [integrableExpSet_gammaMeasure zero_lt_one zero_lt_one hY, interior_Iio]
    exact zero_lt_one
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hinv_sub : (PowerSeries.invOneSubPow ℝ 1).val - 1 =
      PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1).val := by
    ext n
    cases n with
    | zero => simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    | succ n => simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have h1 : degExpMomentSeries Y μ lam - 1 =
      (PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1).val).subst (PowerSeries.degLog lam) := by
    rw [degExpMomentSeries_eq_mgfPowerSeries_subst_degLog hY0 lam, mgfPowerSeries_gamma_one_one hY,
      ← hinv_sub, PowerSeries.subst_sub hsub, ← PowerSeries.coe_substAlgHom hsub, map_one,
      PowerSeries.coe_substAlgHom hsub]
  have hcast : (m.factorial : ℝ)⁻¹ = algebraMap ℚ ℝ (1 / (m.factorial : ℚ)) := by simp
  have hlah : algebraMap ℚ ℝ (1 / (m.factorial : ℚ)) •
      (PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1).val) ^ m = lahPow ℝ m := by
    rw [X_mul_invOneSubPow_pow_eq_factorial_smul_lahPow, smul_smul,
      ← map_natCast (algebraMap ℚ ℝ), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_smul]
  rw [h1, ← PowerSeries.subst_pow hsub, hcast, ← PowerSeries.subst_smul hsub, hlah]

/-- Probabilistic degenerate Stirling numbers of the second kind for $Y \sim \Gamma(1, 1)$:
${n \brace m}_{Y, \lambda} = \sum_{l=m}^n L(l, m) S_1(n, l) \lambda^{n - l}$. -/
theorem probDegStirlingSecond_gamma_one_one (hY : HasLaw Y (gammaMeasure 1 1) μ) (lam : ℝ)
    (n m : ℕ) :
    probDegStirlingSecond Y μ lam n m =
      ∑ l ∈ Finset.Icc m n,
        (Nat.lahNumber l m : ℝ) * (Nat.signedStirlingFirst n l : ℝ) * lam ^ (n - l) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [probDegStirlingSecond_def,
    inv_factorial_smul_degExpMomentSeries_sub_one_pow_gamma_one_one hY lam m,
    PowerSeries.coeff_subst' hsub]
  have hpow : ∀ l : ℕ, PowerSeries.coeff n ((PowerSeries.degLog lam) ^ l) =
      (l.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * degenerateStirlingFirst lam n l) := fun l ↦ by
    rw [degLog_pow_eq_factorial_smul_degStirlingFirstPow, PowerSeries.coeff_smul,
      coeff_degStirlingFirstPow, smul_eq_mul, eq_ratCast]
    simp [Rat.cast_natCast]
  have hfin : (fun l : ℕ ↦ PowerSeries.coeff l (lahPow ℝ m) •
        PowerSeries.coeff n ((PowerSeries.degLog lam) ^ l)).support ⊆
      (Finset.Icc m n : Set ℕ) := by
    intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hml
      exact hl (by simp [Nat.lahNumber_eq_zero_of_lt (by omega : l < m)])
    · by_contra hln
      exact hl (by simp [hpow l, degenerateStirlingFirst_eq_zero_of_lt lam (by omega : n < l)])
  rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_eq_mul, coeff_lahPow, hpow l, eq_ratCast, degenerateStirlingFirst_def]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hn0, hl0]

/-- Explicit Lah--Stirling formula for $Y \sim \Gamma(1, 1)$ when $n \ge 1$:
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) =
\sum_{m=1}^n \sum_{l=m}^n \frac{(1)_{m, \lambda}}{m^{k - 1}} \lambda^{n - l} L(l, m)
S_1(n, l) x^m$. -/
theorem probDegPolyBellPoly_gamma_one_one_eq_sum (k : ℤ) (hY : HasLaw Y (gammaMeasure 1 1) μ)
    (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellPoly k Y μ lam x n =
      ∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc m n,
        degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) * lam ^ (n - l) *
          (Nat.lahNumber l m : ℝ) * (Nat.signedStirlingFirst n l : ℝ) * x ^ m := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rw [probDegPolyBellPoly_eq_sum k Y μ lam x hn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [probDegStirlingSecond_gamma_one_one hY lam n m, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Explicit Lah--Stirling formula for the $\Gamma(1, 1)$ poly-Bell numbers ($x = 1$, $n \ge 1$):
$\mathrm{Bel}_{n, \lambda}^{(k, Y)} =
\sum_{m=1}^n \sum_{l=m}^n \frac{(1)_{m, \lambda}}{m^{k - 1}} \lambda^{n - l} L(l, m)
S_1(n, l)$. -/
theorem probDegPolyBellNum_gamma_one_one_eq_sum (k : ℤ) (hY : HasLaw Y (gammaMeasure 1 1) μ)
    (lam : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellNum k Y μ lam n =
      ∑ m ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc m n,
        degenerateDescFactorial lam 1 m / (m : ℝ) ^ (k - 1) * lam ^ (n - l) *
          (Nat.lahNumber l m : ℝ) * (Nat.signedStirlingFirst n l : ℝ) := by
  simpa [probDegPolyBellNum_def] using probDegPolyBellPoly_gamma_one_one_eq_sum k hY lam 1 hn

end GammaOneOne

/-! ### Poisson distribution and Section 3 alternating binomial identity -/

section PoissonSection3

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

/-- Probability mass function of a Poisson($\alpha$) random variable:
$P\{Y = i\} = e^{-\alpha} \frac{\alpha^i}{i!}$ for $i \in \mathbb{N}$. -/
theorem poisson_pmf_apply {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ) (i : ℕ) :
    μ {ω | Y ω = (i : ℝ)} =
      ENNReal.ofReal (Real.exp (-(alpha : ℝ)) * (alpha : ℝ) ^ i / (i.factorial : ℝ)) := by
  rw [hY.measure_eq (MeasurableSet.singleton (i : ℝ))]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(i : ℝ)} = {i} := by
    ext k
    simp
  change ((poissonMeasure alpha).map (Nat.cast : ℕ → ℝ)) {(i : ℝ)} = _
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton (i : ℝ)), hpre,
    poissonMeasure_singleton]

/-- Real-valued probability mass function of a Poisson($\alpha$) random variable. -/
theorem poisson_real_pmf_apply {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ) (i : ℕ) :
    μ.real {ω | Y ω = (i : ℝ)} =
      Real.exp (-(alpha : ℝ)) * (alpha : ℝ) ^ i / (i.factorial : ℝ) := by
  rw [MeasureTheory.measureReal_def, poisson_pmf_apply hY i, ENNReal.toReal_ofReal (by positivity)]

/-- Exponential integrability domain of a Poisson($\alpha$) random variable is $\mathbb{R}$. -/
theorem integrableExpSet_poisson {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ) :
    integrableExpSet Y μ = Set.univ := by
  rw [integrableExpSet_eq_of_hasLaw hY]
  change integrableExpSet (fun x : ℝ ↦ x) Po(ℝ, alpha) = Set.univ
  exact TauCeti.Probability.integrableExpSet_id_map_cast_poissonMeasure alpha

/-- Integrability of $e_\lambda^Y(t)$ under Poisson($\alpha$) when $\lambda = 0$ or
$1 + \lambda t > 0$. -/
theorem integrable_degenerateExp_poisson {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ)
    {lam t : ℝ} (ht : lam = 0 ∨ 0 < 1 + lam * t) :
    Integrable (fun ω ↦ Real.degenerateExp lam (Y ω) t) μ := by
  by_cases hlam : lam = 0
  · subst hlam
    simp_rw [Real.degenerateExp_zero_left, mul_comm _ t]
    exact hY.integrable_comp (f := fun x : ℝ ↦ Real.exp (t * x))
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure alpha t)
  · have ht1 : 0 < 1 + lam * t := ht.resolve_left hlam
    have heq : (fun y : ℝ ↦ Real.degenerateExp lam y t) =
        fun y : ℝ ↦ Real.exp (lam⁻¹ * Real.log (1 + lam * t) * y) := by
      ext y
      rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos ht1]
      congr 1
      field_simp [hlam]
    change Integrable ((fun y : ℝ ↦ Real.degenerateExp lam y t) ∘ Y) μ
    rw [heq]
    exact hY.integrable_comp
      (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure alpha _)

/-- Degenerate exponential expectation of a Poisson($\alpha$) random variable:
$E[e_\lambda^Y(t)] = \exp\bigl(\alpha (e_\lambda(t) - 1)\bigr)$ when $\lambda = 0$ or
$1 + \lambda t > 0$. -/
theorem degExpMoment_poisson {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ)
    {lam t : ℝ} (ht : lam = 0 ∨ 0 < 1 + lam * t) :
    degExpMoment Y μ lam t = Real.exp ((alpha : ℝ) * (Real.degenerateExp lam 1 t - 1)) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [degExpMoment_zero_left, mgf_eq_of_hasLaw hY]
    change mgf (fun x : ℝ ↦ x) Po(ℝ, alpha) t = _
    rw [TauCeti.Probability.mgf_id_map_cast_poissonMeasure]
    simp
  · have ht1 : 0 < 1 + lam * t := ht.resolve_left hlam
    have heq : (fun y : ℝ ↦ Real.degenerateExp lam y t) =
        fun y : ℝ ↦ Real.exp (lam⁻¹ * Real.log (1 + lam * t) * y) := by
      ext y
      rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos ht1]
      congr 1
      field_simp [hlam]
    rw [degExpMoment_eq_of_hasLaw hY, degExpMoment_def]
    simp_rw [id_eq]
    rw [heq]
    change mgf (fun x : ℝ ↦ x) Po(ℝ, alpha) (lam⁻¹ * Real.log (1 + lam * t)) = _
    rw [TauCeti.Probability.mgf_id_map_cast_poissonMeasure, Real.degenerateExp_of_ne_zero hlam,
      one_div, Real.rpow_def_of_pos ht1, mul_comm (Real.log (1 + lam * t)) lam⁻¹]

/-- Formal degenerate exponential moment series of a Poisson($\alpha$) random variable:
$E[e_\lambda^Y(X)] = \exp\bigl(\alpha (e_\lambda(X) - 1)\bigr) =
\sum_{n=0}^{\infty} \phi_{n, \lambda}(\alpha) \frac{X^n}{n!}$. -/
theorem degExpMomentSeries_poisson {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ) (lam : ℝ) :
    degExpMomentSeries Y μ lam =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degenerateBellPoly lam (alpha : ℝ) n := by
  have hY0 : 0 ∈ interior (integrableExpSet Y μ) := by
    rw [integrableExpSet_poisson hY]
    simp
  have hmgf_bell : mgfPowerSeries Y μ =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degenerateBellPoly 0 (alpha : ℝ) n := by
    ext n
    rw [coeff_mgfPowerSeries, moment_eq_of_hasLaw hY, moment_def]
    change (n.factorial : ℝ)⁻¹ * ∫ y : ℝ, y ^ n ∂((poissonMeasure alpha).map Nat.cast) = _
    rw [integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop)]
    have hpow : ∀ k : ℕ, (k : ℝ) ^ n = ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℝ) * (k.descFactorial j : ℝ) := fun k ↦ by
      have h1 := congrArg (Polynomial.eval (k : ℝ))
        (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ n)
      simpa [Polynomial.eval_finsetSum, descPochhammer_eval_eq_descFactorial] using h1
    have hsum : HasSum (fun k : ℕ ↦
        Real.exp (-(alpha : ℝ)) * (alpha : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ n)
        (degenerateBellPoly 0 (alpha : ℝ) n) := by
      rw [degenerateBellPoly_zero_left]
      have hinner : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          (n.stirlingSecond j : ℝ) *
            (Real.exp (-(alpha : ℝ)) * (alpha : ℝ) ^ k / (k.factorial : ℝ) *
              (k.descFactorial j : ℝ)))
          (∑ j ∈ Finset.range (n + 1), (n.stirlingSecond j : ℝ) * (alpha : ℝ) ^ j) :=
        hasSum_sum fun j _ ↦
          (TauCeti.Probability.hasSum_descFactorial_poissonMeasure alpha j).mul_left _
      refine hinner.congr_fun fun k ↦ ?_
      rw [hpow k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hint_k : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (poissonMeasure alpha) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure alpha (Nat.cast_nonneg n)
    rw [integral_poissonMeasure' hint_k]
    simp_rw [smul_eq_mul]
    rw [hsum.tsum_eq, PowerSeries.coeff_mk]
  have hmgf_exp : mgfPowerSeries Y μ =
      (PowerSeries.exp ℝ).subst (PowerSeries.C (alpha : ℝ) * (PowerSeries.exp ℝ - 1)) := by
    rw [hmgf_bell]
    have h0 := PowerSeries.exp_C_mul_degExp_sub_one (0 : ℝ) (alpha : ℝ)
    simp only [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, eq_ratCast, one_div] at h0
    ext n
    simpa using (congrArg (PowerSeries.coeff n) h0).symm
  rw [degExpMomentSeries_eq_mgfPowerSeries_subst_degLog hY0 lam, hmgf_exp]
  have hu : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hv : PowerSeries.HasSubst (PowerSeries.C (alpha : ℝ) * (PowerSeries.exp ℝ - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.subst_comp_subst_apply hv hu, PowerSeries.subst_mul hu, PowerSeries.subst_C,
    PowerSeries.subst_sub hu, ← PowerSeries.coe_substAlgHom hu, map_one,
    PowerSeries.coe_substAlgHom hu, ← one_mul (PowerSeries.degLog lam),
    ← map_one (PowerSeries.C (R := ℝ)), ← degExp_eq_exp_subst_degLog, map_one]
  change (PowerSeries.exp ℝ).subst (PowerSeries.C (alpha : ℝ) * (PowerSeries.degExp lam 1 - 1)) =
    _
  rw [PowerSeries.exp_C_mul_degExp_sub_one lam (alpha : ℝ)]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eq_ratCast]
  simp [one_div]

/-- Power identity $(E[e_\lambda^Y(X)])^m = \sum_{n=0}^{\infty} \phi_{n, \lambda}(\alpha m)
\frac{X^n}{n!}$ for Poisson($\alpha$). -/
theorem degExpMomentSeries_pow_poisson {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ)
    (lam : ℝ) (m : ℕ) :
    (degExpMomentSeries Y μ lam) ^ m =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degenerateBellPoly lam ((alpha : ℝ) * m) n := by
  have h1 : degExpMomentSeries Y μ lam =
      (PowerSeries.exp ℝ).subst (PowerSeries.C (alpha : ℝ) * (PowerSeries.degExp lam 1 - 1)) := by
    rw [degExpMomentSeries_poisson hY lam, PowerSeries.exp_C_mul_degExp_sub_one lam (alpha : ℝ)]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eq_ratCast]
    simp [one_div]
  have hu : PowerSeries.HasSubst (PowerSeries.C (alpha : ℝ) * (PowerSeries.degExp lam 1 - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_degExp])
  have hcx : PowerSeries.HasSubst ((m : ℝ) • (PowerSeries.X : ℝ⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [h1, ← PowerSeries.subst_pow hu, PowerSeries.exp_pow_eq_rescale_exp,
    PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hcx hu,
    PowerSeries.subst_smul hu, PowerSeries.subst_X hu, PowerSeries.smul_eq_C_mul,
    ← mul_assoc, ← map_mul, mul_comm (m : ℝ) (alpha : ℝ),
    PowerSeries.exp_C_mul_degExp_sub_one lam ((alpha : ℝ) * m)]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eq_ratCast]
  simp [one_div]

/-- Moment identity $E[(S_m)_{n, \lambda}] = \phi_{n, \lambda}(\alpha m)$ for partial sums $S_m$
of independent Poisson($\alpha$) random variables. -/
theorem expect_degenerateDescFactorial_sum_poisson {alpha : ℝ≥0} (hY : HasLaw Y Po(ℝ, alpha) μ)
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ) (idx : ℕ → ι) (hInj : Function.Injective idx)
    (lam : ℝ) (m n : ℕ) :
    ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z (idx i) ω) n ∂μ =
      degenerateBellPoly lam ((alpha : ℝ) * m) n := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hY0 : 0 ∈ interior (integrableExpSet Y μ) := by
    rw [integrableExpSet_poisson hY]
    simp
  have hser := degExpMomentSeries_pow_indep hIndep hIdent hY0 idx hInj lam m
  rw [degExpMomentSeries_pow_poisson hY lam m] at hser
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_mk, coeff_degExpMomentSeries] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_left_cancel₀ (inv_ne_zero hn0) hcoeff).symm

/-- Convergent generating series
$\sum_{n=0}^{\infty} E[(S_m)_{n, \lambda}] \frac{t^n}{n!} =
\exp\bigl(\alpha m (e_\lambda(t) - 1)\bigr) =
\sum_{n=0}^{\infty} \phi_{n, \lambda}(\alpha m) \frac{t^n}{n!}$ for independent Poisson($\alpha$)
partial sums on $|\lambda t| < 1$. -/
theorem hasSum_expect_degenerateDescFactorial_sum_poisson {alpha : ℝ≥0}
    (hY : HasLaw Y Po(ℝ, alpha) μ) {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ) (idx : ℕ → ι) (hInj : Function.Injective idx)
    {lam t : ℝ} (m : ℕ) (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦
        (∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z (idx i) ω) n ∂μ) *
          (t ^ n / (n.factorial : ℝ)))
      (Real.exp ((alpha : ℝ) * m * (Real.degenerateExp lam 1 t - 1))) := by
  have hbell := Real.hasSum_degenerateBellPoly (lam := lam) ((alpha : ℝ) * m) ht
  refine hbell.congr_fun fun n ↦ ?_
  rw [expect_degenerateDescFactorial_sum_poisson hY hIndep hIdent idx hInj lam m n]

/-- General alternating binomial vanishing identity for degenerate Bell polynomials:
for all $\lambda, \alpha$ in any commutative ring $R$ and $l \ge n + 1$,
$\sum_{m=0}^l \binom{l}{m} (-1)^{l - m} \phi_{n, \lambda}(\alpha m) = 0$. -/
theorem sum_choose_degenerateBellPoly_eq_zero {R : Type*} [CommRing R] (lam alpha : R)
    {n l : ℕ} (hl : n + 1 ≤ l) :
    ∑ m ∈ Finset.range (l + 1),
        (l.choose m : R) * (-1 : R) ^ (l - m) * degenerateBellPoly lam (alpha * (m : R)) n = 0 := by
  have hdeg : ((Polynomial.degenerateBell R lam n).comp
      (Polynomial.C alpha * Polynomial.X)).natDegree < l := by
    have hd1 : (Polynomial.degenerateBell R lam n).natDegree ≤ n := by
      rw [Polynomial.degenerateBell_def]
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le k).trans hkn)
    have hd2 : (Polynomial.C alpha * Polynomial.X : Polynomial R).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact lt_of_le_of_lt ((Polynomial.natDegree_comp_le).trans (Nat.mul_le_mul hd1 hd2))
      (by omega)
  have hvanish : ∀ (Q : Polynomial R), Q.natDegree < l →
      ∑ m ∈ Finset.range (l + 1),
        (l.choose m : R) * (-1 : R) ^ (l - m) * Q.eval (m : R) = 0 := by
    intro Q hQ
    have hcoeff : ∑ m ∈ Finset.range (l + 1),
        (l.choose m : R) * (-1 : R) ^ (l - m) * Q.eval (m : R) =
        ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k *
          ∑ m ∈ Finset.range (l + 1), (l.choose m : R) * (-1 : R) ^ (l - m) * (m : R) ^ k := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkl : k < l := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hQ
    have hpow : ∑ m ∈ Finset.range (l + 1),
        (l.choose m : R) * (-1 : R) ^ (l - m) * (m : R) ^ k = 0 := by
      have hst : ∀ m : ℕ, (m : R) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.stirlingSecond j : R) * (descPochhammer R j).eval (m : R) := fun m ↦ by
        have h1 := congrArg (Polynomial.eval (m : R))
          (X_pow_eq_sum_stirlingSecond_descPochhammer R k)
        simpa [Polynomial.eval_finsetSum] using h1
      have hmul : ∀ m ∈ Finset.range (l + 1),
          (l.choose m : R) * (-1 : R) ^ (l - m) * (m : R) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (l.choose m : R) * (-1 : R) ^ (l - m) *
              ((k.stirlingSecond j : R) * (descPochhammer R j).eval (m : R)) := fun m _ ↦ by
        rw [hst m, Finset.mul_sum]
      rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjl : j < l := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkl
      have hdesc : ∀ m : ℕ, (descPochhammer R j).eval (m : R) =
          (j.factorial : R) * (m.choose j : R) := fun m ↦ by
        rw [descPochhammer_eval_eq_descFactorial]
        simpa [Nat.cast_mul] using
          congrArg (Nat.cast (R := R)) (Nat.descFactorial_eq_factorial_mul_choose m j)
      have hbin : ∑ m ∈ Finset.range (l + 1),
          (l.choose m : R) * (-1 : R) ^ (l - m) * ((k.stirlingSecond j : R) *
            ((j.factorial : R) * (m.choose j : R))) =
          (k.stirlingSecond j : R) * (j.factorial : R) * ((l.choose j : R) *
            ∑ m ∈ Finset.range (l - j + 1), ((l - j).choose m : R) * (-1 : R) ^ (l - j - m)) := by
        have hsub : ∑ m ∈ Finset.range (l + 1),
            (l.choose m : R) * (-1 : R) ^ (l - m) * ((k.stirlingSecond j : R) *
              ((j.factorial : R) * (m.choose j : R))) =
            (k.stirlingSecond j : R) * (j.factorial : R) *
              ∑ m ∈ Finset.Icc j l, (l.choose m : R) * (m.choose j : R) * (-1 : R) ^ (l - m) := by
          have hIcc : ∑ m ∈ Finset.Icc j l,
                (l.choose m : R) * (-1 : R) ^ (l - m) * ((k.stirlingSecond j : R) *
                  ((j.factorial : R) * (m.choose j : R))) =
              ∑ m ∈ Finset.range (l + 1),
                (l.choose m : R) * (-1 : R) ^ (l - m) * ((k.stirlingSecond j : R) *
                  ((j.factorial : R) * (m.choose j : R))) := by
            refine Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_
            · rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
            · have hmj : m < j := by
                rw [Finset.mem_range] at hm
                rw [Finset.mem_Icc, not_and] at hnot
                omega
              simp [Nat.choose_eq_zero_of_lt hmj]
          rw [← hIcc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsub]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (s := Finset.Icc j l) (t := Finset.range (l - j + 1))
          (f := fun m : ℕ ↦ (l.choose m : R) * (m.choose j : R) * (-1 : R) ^ (l - m))
          (g := fun m : ℕ ↦ (l.choose j : R) * (((l - j).choose m : R) * (-1 : R) ^ (l - j - m)))
          (fun m _ ↦ m - j)
          (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have h1 := Finset.mem_Icc.mp hm₁
            have h2 := Finset.mem_Icc.mp hm₂
            omega)
          (fun m hm ↦ ⟨m + j, Finset.mem_Icc.mpr ⟨Nat.le_add_left j m, by
            have := Finset.mem_range.mp hm; omega⟩, Nat.add_sub_cancel m j⟩)
          (fun m hm ↦ ?_)
        have hj_le : j ≤ m := (Finset.mem_Icc.mp hm).1
        have hch_r : ((l.choose m : R) * (m.choose j : R)) =
            (l.choose j : R) * ((l - j).choose (m - j) : R) := by
          simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) (Nat.choose_mul hj_le)
        rw [show l - j - (m - j) = l - m by omega, hch_r]
        ring
      simp_rw [hdesc]
      rw [hbin]
      have hadd := add_pow (1 : R) (-1 : R) (l - j)
      have hlj0 : l - j ≠ 0 := by omega
      rw [add_neg_cancel, zero_pow hlj0] at hadd
      have hsum0 : ∑ m ∈ Finset.range (l - j + 1),
          ((l - j).choose m : R) * (-1 : R) ^ (l - j - m) = 0 := by
        simpa [one_pow, one_mul, mul_comm ((-1 : R) ^ _)] using hadd.symm
      rw [hsum0, mul_zero, mul_zero]
    rw [hpow, mul_zero]
  simpa [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_degenerateBell] using
      hvanish ((Polynomial.degenerateBell R lam n).comp (Polynomial.C alpha * Polynomial.X)) hdeg

/-- Probabilistic Poisson($\alpha$) derivation of the alternating binomial degenerate Bell
identity for $\lambda \notin \{1, 1/2, \dots, 1/(l-1)\}$ and $l \ge n + 1$. -/
theorem sum_choose_degenerateBellPoly_eq_zero_of_poisson (alpha : ℝ≥0)
    (lam : ℝ) {n l : ℕ} (hl : n + 1 ≤ l)
    (hlam : ∀ j ∈ Finset.Ico 1 l, lam ≠ 1 / (j : ℝ)) :
    ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * degenerateBellPoly lam ((alpha : ℝ) * m) n = 0 := by
  let Ω := ℕ → ℝ
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ Po(ℝ, alpha)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ω i
  have : IsProbabilityMeasure μ := inferInstance
  have hIndep : iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hLaw : ∀ j : ℕ, HasLaw (Z j) Po(ℝ, alpha) μ := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Po(ℝ, alpha)) j).hasLaw
  have hIdent : ∀ j : ℕ, IdentDistrib (Z j) (Z 0) μ μ := fun j ↦
    (hLaw j).identDistrib (hLaw 0)
  have hY0 : 0 ∈ interior (integrableExpSet (Z 0) μ) := by
    rw [integrableExpSet_poisson (hLaw 0)]
    simp
  have h0 := sum_choose_degDescFactorial_indep_eq_zero hIndep hIdent hY0 id Function.injective_id
    lam hl hlam
  have hrew : ∀ m : ℕ,
      ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z i ω) n ∂μ =
        degenerateBellPoly lam ((alpha : ℝ) * m) n := fun m ↦ by
    simpa using expect_degenerateDescFactorial_sum_poisson (hLaw 0) hIndep hIdent id
      Function.injective_id lam m n
  simpa [hrew] using h0

end PoissonSection3

/-! ### Joint intended-domain non-vacuity witnesses -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witnesses via `Measure.infinitePi`, simultaneously
constructing i.i.d. infinite sequences and verifying non-zero evaluations for Bernoulli($1/2$),
Gamma($2, 3$), $\Gamma(1, 1)$, and Poisson($1$). -/
theorem exists_probDegPolyBell_infinitePi_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (P_ber P_gam P_exp P_poi : Measure Ω) (Z : ℕ → Ω → ℝ),
      IsProbabilityMeasure P_ber ∧ IsProbabilityMeasure P_gam ∧
        IsProbabilityMeasure P_exp ∧ IsProbabilityMeasure P_poi ∧
      iIndepFun Z P_ber ∧ iIndepFun Z P_gam ∧ iIndepFun Z P_exp ∧ iIndepFun Z P_poi ∧
      (∀ j, HasLaw (Z j) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P_ber) ∧
      (∀ j, HasLaw (Z j) (gammaMeasure 2 3) P_gam) ∧
      (∀ j, HasLaw (Z j) (gammaMeasure 1 1) P_exp) ∧
      (∀ j, HasLaw (Z j) Po(ℝ, (1 : ℝ≥0)) P_poi) ∧
      probDegPolyBellPoly 2 (Z 0) P_ber (1 / 2) 3 2 ≠ 0 ∧
      moment (fun ω ↦ ∑ i ∈ Finset.range 2, Z i ω) 2 P_gam ≠ 0 ∧
      probDegPolyBellPoly 1 (Z 0) P_exp (-1) 2 2 ≠ 0 ∧
      probDegPolyBellPoly 1 (Z 0) P_poi (1 / 3) 2 2 ≠ 0 := by
  have : IsProbabilityMeasure (gammaMeasure 2 3) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let phalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let P_ber : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) 0 phalf
  let P_gam : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gammaMeasure 2 3
  let P_exp : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gammaMeasure 1 1
  let P_poi : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Po(ℝ, (1 : ℝ≥0))
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hI_ber : iIndepFun Z P_ber :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hI_gam : iIndepFun Z P_gam :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hI_exp : iIndepFun Z P_exp :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hI_poi : iIndepFun Z P_poi :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hL_ber : ∀ j, HasLaw (Z j) (bernoulliMeasure (1 : ℝ) 0 phalf) P_ber := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) 0 phalf) j).hasLaw
  have hL_gam : ∀ j, HasLaw (Z j) (gammaMeasure 2 3) P_gam := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gammaMeasure 2 3) j).hasLaw
  have hL_exp : ∀ j, HasLaw (Z j) (gammaMeasure 1 1) P_exp := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gammaMeasure 1 1) j).hasLaw
  have hL_poi : ∀ j, HasLaw (Z j) Po(ℝ, (1 : ℝ≥0)) P_poi := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Po(ℝ, (1 : ℝ≥0))) j).hasLaw
  refine ⟨ℕ → ℝ, inferInstance, P_ber, P_gam, P_exp, P_poi, Z,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hI_ber, hI_gam, hI_exp, hI_poi, hL_ber, hL_gam, hL_exp, hL_poi, ?_, ?_, ?_, ?_⟩
  · rw [probDegPolyBellPoly_bernoulli_eq_sum 2 (hL_ber 0) (1 / 2) 3 (by decide : (2 : ℕ) ≠ 0)]
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    have hs21 : degenerateStirlingSecond (1 / 2 : ℝ) 2 1 = 1 / 2 := by
      simp [degenerateStirlingSecond_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def,
        Finset.sum_range_succ]
      norm_num [Nat.stirlingFirst, Nat.stirlingSecond]
    have hs22 : degenerateStirlingSecond (1 / 2 : ℝ) 2 2 = 1 := degenerateStirlingSecond_self _ 2
    rw [degenerateDescFactorial_one, degenerateDescFactorial_two, hs21, hs22]
    norm_num [phalf]
  · have hId_gam : ∀ j, IdentDistrib (Z j) (Z 0) P_gam P_gam := fun j ↦
      (hL_gam j).identDistrib (hL_gam 0)
    change moment (fun ω ↦ ∑ i ∈ Finset.range 2, Z (id i) ω) 2 P_gam ≠ 0
    rw [moment_sum_gammaMeasure (by norm_num) (by norm_num) (hL_gam 0) hI_gam hId_gam id
      Function.injective_id 2 2, descPochhammer_succ_right, descPochhammer_one,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    norm_num
  · rw [probDegPolyBellPoly_gamma_one_one_eq_sum 1 (hL_exp 0) (-1) 2 (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, sub_self, zpow_zero, div_one, degenerateDescFactorial_one,
      Nat.lahNumber_self, Nat.lahNumber_succ_succ, Nat.lahNumber_succ_zero,
      Nat.signedStirlingFirst_self, Nat.signedStirlingFirst_one_right]
    norm_num [degenerateDescFactorial_two]
  · have : IsProbabilityMeasure P_poi := inferInstance
    rw [probDegPolyBellPoly_eq_sum 1 (Z 0) P_poi (1 / 3) 2 (by decide : (2 : ℕ) ≠ 0)]
    have hst1 : probDegStirlingSecond (Z 0) P_poi (1 / 3) 2 1 = 5 / 3 := by
      rw [probDegStirlingSecond_def, pow_one, PowerSeries.coeff_smul, map_sub,
        degExpMomentSeries_poisson (hL_poi 0), PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (by decide), sub_zero]
      have hb2 : degenerateBellPoly (1 / 3 : ℝ) ((1 : ℝ≥0) : ℝ) 2 = 5 / 3 := by
        simp [degenerateBellPoly_def, Finset.sum_range_succ, degenerateStirlingSecond_def,
          degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
        norm_num [Nat.stirlingFirst, Nat.stirlingSecond]
      rw [hb2]
      norm_num [Nat.factorial]
    have hst2 : probDegStirlingSecond (Z 0) P_poi (1 / 3) 2 2 = 1 := by
      rw [probDegStirlingSecond_def, PowerSeries.coeff_smul, pow_two, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, degExpMomentSeries_poisson (hL_poi 0)]
      have hc0 : PowerSeries.coeff 0
          ((PowerSeries.mk fun k ↦ (k.factorial : ℝ)⁻¹ *
            degenerateBellPoly (1 / 3 : ℝ) ((1 : ℝ≥0) : ℝ) k) - 1) = 0 := by
        simp
      have hc1 : PowerSeries.coeff 1
          ((PowerSeries.mk fun k ↦ (k.factorial : ℝ)⁻¹ *
            degenerateBellPoly (1 / 3 : ℝ) ((1 : ℝ≥0) : ℝ) k) - 1) = 1 := by
        simp
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.reduceSub, Nat.sub_self, hc0, hc1, zero_mul, mul_zero, add_zero]
      norm_num [Nat.factorial]
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    simp only [sub_self, zpow_zero, div_one, degenerateDescFactorial_one, hst1, hst2]
    norm_num [degenerateDescFactorial_two]

end NonVacuityWitness

end Papers.arxiv_2503_06616
