module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277 (v1), https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02277.BranchingAsymptotics
public import Papers.arxiv_2501_02277.PoissonImmigration
public import Papers.arxiv_2501_02277.NonExtinction

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Witness Distributions and Joint Non-Vacuity Across All Regimes

Explicit probability measures on $\mathbb{N}$ inhabiting `IsCriticalInfiniteVarOffspring` and
`IsInfiniteMeanImmigrant` across all four regimes of Kosto V. Mitov and Nikolay M. Yanev,
*On a class of critical Markov branching processes with non-homogeneous Poisson immigration*
(`arXiv:2501.02277v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02277.fairCoinOffspring`: critical offspring law with $\gamma = 1$,
  $L = 1/2$.
- `Papers.arxiv_2501_02277.unitImmigrant`: unit immigrant law $\delta_1$ with $\alpha = 1$,
  $l = 1$.
- `Papers.arxiv_2501_02277.sibuyaHalfImmigrant`: Sibuya($1/2$) immigrant law with
  $\alpha = 1/2$, $l = 1$.
- `Papers.arxiv_2501_02277.critHalfOffspring`: critical infinite-variance offspring law with
  $\gamma = 1/2$, $L = 2/3$.
- `Papers.arxiv_2501_02277.harmonicLogImmigrant`: infinite-mean immigrant law with $\alpha = 1$,
  $l(x) \sim \log x$.
- `Papers.arxiv_2501_02277.logVarOffspring`: critical infinite-variance offspring law with
  $\gamma = 1$, $L(x) \sim \log x$.
- `Papers.arxiv_2501_02277.isAsymptoticPoissonRate_const`,
  `Papers.arxiv_2501_02277.tendsto_mul_zeroSurvivalTailQ_regime_i`,
  `Papers.arxiv_2501_02277.tendsto_mul_zeroSurvivalTailQ_regime_i_alpha_one`,
  `Papers.arxiv_2501_02277.tendsto_mul_zeroSurvivalTailQ_regime_ii`,
  `Papers.arxiv_2501_02277.tendsto_mul_zeroSurvivalTailQ_regime_ii_unit`,
  `Papers.arxiv_2501_02277.integrableOn_zeroSurvivalTailQ_regime_iii`,
  `Papers.arxiv_2501_02277.tendsto_mul_zeroSurvivalTailQ_regime_iv`,
  `Papers.arxiv_2501_02277.tendsto_cumSurvivalTailQ_regime_iv`: joint model hypotheses verified
  across all four regimes.

## Source correspondence

Provides concrete intended-domain probability measures witnessing the standing hypotheses
`\label{rt-3-g}`, and `\label{im-fin}` across the four limit regimes in
`\label{thm-2-5}` and `\label{thm4.6}` of `main.tex`
(`arXiv:2501.02277v1`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Probability Mass Function Measure and Analytic Helpers -/

private noncomputable def pmfMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (p k) • Measure.dirac k

private lemma pmfMeasure_isProbabilityMeasure {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) : IsProbabilityMeasure (pmfMeasure p) := ⟨by
  rw [pmfMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp [← ENNReal.ofReal_tsum_of_nonneg hp0 hp1.summable, hp1.tsum_eq]⟩

private lemma pmfMeasure_pgf_eq {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    {s val : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hsum : HasSum (fun k ↦ p k * s ^ k) val) :
    TauCeti.Probability.pgf id (pmfMeasure p) s = val := by
  have : IsProbabilityMeasure (pmfMeasure p) := pmfMeasure_isProbabilityMeasure hp0 hp1
  rw [TauCeti.Probability.pgf_eq_tsum (pmfMeasure p) (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
  refine (tsum_congr fun k ↦ ?_).trans hsum.tsum_eq
  simp only [pmfMeasure, Measure.real, Measure.sum_apply _ (measurableSet_singleton k), smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_singleton, smul_eq_mul]
  rw [tsum_eq_single k (fun j hj ↦ by simp [hj])]; simp [ENNReal.toReal_ofReal (hp0 k)]

private lemma hasSum_one_of_pgf_continuous {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) {F : ℝ → ℝ}
    (hF : ∀ s ∈ Ico (0 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (F s))
    (hc : Continuous F) (hF1 : F 1 = 1) : HasSum p 1 := by
  have h1 := (hc.continuousAt (x := 1)).tendsto; rw [hF1] at h1
  have hlim : Tendsto F (𝓝[<] 1) (𝓝 1) := h1.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 := by
    rw [Filter.Eventually, ← Ici_inter_Iio]
    exact Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range N, p k ≤ 1 := fun N ↦ by
    have hcn : Continuous (fun s : ℝ ↦ ∑ k ∈ Finset.range N, p k * s ^ k) := by fun_prop
    exact le_of_tendsto_of_tendsto (by simpa only [one_pow, mul_one] using
      (hcn.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
      hlim (hmem.mono fun s hs ↦ sum_le_hasSum _
        (fun k _ ↦ mul_nonneg (hp0 k) (pow_nonneg hs.1 k)) (hF s hs))
  have hsum := summable_of_sum_range_le hp0 hrange
  refine (le_antisymm (le_of_tendsto ((hasSum_iff_tendsto_nat_of_nonneg hp0 _).mp hsum.hasSum)
    (Eventually.of_forall hrange)) (le_of_tendsto hlim (hmem.mono fun s hs ↦
      (hF s hs).tsum_eq ▸ Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right
        (hp0 k) (pow_le_one₀ hs.1 hs.2.le)) (hF s hs).summable hsum))) ▸ hsum.hasSum

private lemma hasSum_one_of_telescoping {p : ℕ → ℝ} (hp0 : ∀ n, 0 ≤ p n) (f : ℕ → ℝ)
    (hpart : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), p n = 1 - f (k + 1))
    (hf : Tendsto f atTop (𝓝 0)) : HasSum p 1 :=
  (hasSum_iff_tendsto_nat_of_nonneg hp0 1).mpr ((by simpa using tendsto_const_nhds.sub hf :
    Tendsto (fun N : ℕ ↦ 1 - f N) atTop (𝓝 1)).congr' ((eventually_ge_atTop 1).mono fun N hN ↦
      by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN; exact (hpart k).symm))

private lemma ring_choose_succ (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right]
  simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, pow_one,
    Polynomial.smeval_natCast, pow_zero, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_rev]; ring

private lemma signed_ring_choose_nonneg {s a : ℝ} {n₀ : ℕ} (ha : a ≤ n₀)
    (h0 : 0 ≤ s * (-1 : ℝ) ^ n₀ * Ring.choose a n₀) :
    ∀ {n : ℕ}, n₀ ≤ n → 0 ≤ s * (-1 : ℝ) ^ n * Ring.choose a n := by
  intro n hn; induction n, hn using Nat.le_induction with | base => exact h0 | succ k hk ih =>
    have hk' : (n₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [ring_choose_succ, pow_succ']; convert div_nonneg (mul_nonneg ih (sub_nonneg.mpr
      (ha.trans hk'))) (by positivity : (0 : ℝ) < (k : ℝ) + 1).le using 1; ring

private lemma hasSum_binom_neg_pow (a : ℝ) {s : ℝ} (hs : |s| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Ring.choose a n * s ^ n) ((1 - s) ^ a) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub (by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hs : (-s) ∈ Metric.eball (0 : ℝ) 1)
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    neg_pow s] at h; rw [← sub_eq_add_neg] at h; exact h.congr_fun fun n ↦ by ring

private lemma isCriticalInfiniteVarOffspring_const {ν : Measure ℕ}
    (hP : IsProbabilityMeasure ν) {γ c : ℝ} (hγ : γ ∈ Ioc 0 1) (hc : 0 < c)
    (hpgf : ∀ s ∈ Ico (0 : ℝ) 1, offspringPgf ν s = s + c * (1 - s) ^ (γ + 1)) :
    IsCriticalInfiniteVarOffspring ν γ (fun _ ↦ c) :=
  isCriticalInfiniteVarOffspring_iff.mpr ⟨hP, hγ, Asymptotics.isSlowlyVarying_const hc,
    continuousOn_const, fun _ _ ↦ hc, fun s hs ↦ by rw [hpgf s hs, mul_comm]⟩

private lemma isInfiniteMeanImmigrant_const {ν : Measure ℕ}
    (hP : IsProbabilityMeasure ν) {α c : ℝ} (hα : α ∈ Ioc 0 1) (hc : 0 < c)
    (hpgf : ∀ s ∈ Ico (0 : ℝ) 1, immigrantPgf ν s = 1 - c * (1 - s) ^ α) :
    IsInfiniteMeanImmigrant ν α (fun _ ↦ c) :=
  isInfiniteMeanImmigrant_iff.mpr ⟨hP, hα, Asymptotics.isSlowlyVarying_const hc,
    continuousOn_const, fun _ _ ↦ hc, fun s hs ↦ by rw [hpgf s hs, mul_comm]⟩

private lemma scaleV_const {ν : Measure ℕ} {γ c : ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν γ (fun _ ↦ c)) {x : ℝ} (hx : 1 ≤ x) :
    scaleV ν x = (x ^ γ - 1) / (γ * c) := by
  rw [scaleV_eq_integral hoff hx]; simp_rw [div_eq_inv_mul]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hoff.2.1.1])),
    sub_add_cancel, Real.one_rpow]; field_simp [hoff.2.1.1.ne', (hoff.2.2.2.2.1 1 le_rfl).ne']

/-! ### 2. `fairCoinOffspring` and `unitImmigrant` -/

/-- Fair-coin critical offspring $\frac{1}{2}(\delta_0 + \delta_2)$ ($\gamma = 1, L = 1/2$). -/
@[expose] noncomputable def fairCoinOffspring : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- `fairCoinOffspring` is a probability measure on $\mathbb{N}$. -/
lemma isProbabilityMeasure_fairCoinOffspring : IsProbabilityMeasure fairCoinOffspring :=
  ⟨by rw [fairCoinOffspring]; simp; simpa only [one_div] using ENNReal.add_halves 1⟩

/-- Exact p.g.f. of `fairCoinOffspring`: $f(s) = \frac{1}{2} + \frac{1}{2} s^2$. -/
theorem offspringPgf_fairCoinOffspring (s : ℝ) :
    offspringPgf fairCoinOffspring s = 1 / 2 + 1 / 2 * s ^ 2 := by
  rw [offspringPgf_def, fairCoinOffspring, TauCeti.Probability.pgf_def]; simp only [id_eq]
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp [integral_smul_measure, smul_eq_mul]

/-- `fairCoinOffspring` satisfies `IsCriticalInfiniteVarOffspring` with $\gamma = 1$, $L = 1/2$. -/
theorem isCriticalInfiniteVarOffspring_fairCoinOffspring :
    IsCriticalInfiniteVarOffspring fairCoinOffspring 1 (fun _ ↦ 1 / 2) :=
  isCriticalInfiniteVarOffspring_const isProbabilityMeasure_fairCoinOffspring
    ⟨zero_lt_one, le_rfl⟩ (by norm_num) fun s _ ↦ by
      rw [offspringPgf_fairCoinOffspring, one_add_one_eq_two, Real.rpow_two]; ring

/-- Explicit scale function $V(x) = 2(x - 1)$ for `fairCoinOffspring` on $x \ge 1$. -/
theorem scaleV_fairCoinOffspring {x : ℝ} (hx : 1 ≤ x) :
    scaleV fairCoinOffspring x = 2 * (x - 1) := by
  rw [scaleV_const isCriticalInfiniteVarOffspring_fairCoinOffspring hx, Real.rpow_one]; ring

/-- Explicit inverse scale function $W(y) = 1 + y / 2$ for `fairCoinOffspring` on $y \ge 0$. -/
theorem invScaleW_fairCoinOffspring {y : ℝ} (hy : 0 ≤ y) :
    invScaleW fairCoinOffspring y = 1 + y / 2 := by
  have hw : 1 ≤ 1 + y / 2 := by linarith
  nth_rw 1 [show y = scaleV fairCoinOffspring (1 + y / 2) by rw [scaleV_fairCoinOffspring hw]; ring]
  exact invScaleW_scaleV isCriticalInfiniteVarOffspring_fairCoinOffspring hw

/-- Deterministic unit immigrant count measure $\delta_1$ with $\alpha = 1$ and $l(x) = 1$. -/
@[expose] noncomputable def unitImmigrant : Measure ℕ := Measure.dirac 1

/-- `unitImmigrant` is a probability measure on $\mathbb{N}$. -/
lemma isProbabilityMeasure_unitImmigrant : IsProbabilityMeasure unitImmigrant := by
  rw [unitImmigrant]; infer_instance

/-- Exact p.g.f. of `unitImmigrant`: $g(s) = s$. -/
theorem immigrantPgf_unitImmigrant (s : ℝ) : immigrantPgf unitImmigrant s = s := by
  rw [immigrantPgf_def, unitImmigrant, TauCeti.Probability.pgf_def]; simp

/-- `unitImmigrant` satisfies `IsInfiniteMeanImmigrant` with $\alpha = 1$ and $l(x) = 1$. -/
theorem isInfiniteMeanImmigrant_unitImmigrant :
    IsInfiniteMeanImmigrant unitImmigrant 1 (fun _ ↦ 1) :=
  isInfiniteMeanImmigrant_const isProbabilityMeasure_unitImmigrant ⟨zero_lt_one, le_rfl⟩
    zero_lt_one fun s _ ↦ by rw [immigrantPgf_unitImmigrant, Real.rpow_one]; ring

/-- Explicit immigrant scale function $\Psi(x) = x$ for `unitImmigrant` on $x \ge 1$. -/
theorem immigScalePsi_unitImmigrant {x : ℝ} (hx : 1 ≤ x) : immigScalePsi unitImmigrant x = x := by
  rw [immigScalePsi_eq_rpow_div isInfiniteMeanImmigrant_unitImmigrant hx, Real.rpow_one, div_one]

/-! ### 3. `sibuyaHalfImmigrant` ($\alpha = 1/2, l(x) = 1$) -/

/-- Probability mass function of the Sibuya($1/2$) distribution on $\mathbb{N}$. -/
noncomputable def sibuyaHalfPmf (n : ℕ) : ℝ :=
  if n = 0 then 0 else (-1 : ℝ) ^ (n - 1) * Ring.choose (1 / 2 : ℝ) n

/-- Nonnegativity of `sibuyaHalfPmf`. -/
lemma sibuyaHalfPmf_nonneg (n : ℕ) : 0 ≤ sibuyaHalfPmf n := by
  rcases n with _ | k; · simp [sibuyaHalfPmf]
  simp only [sibuyaHalfPmf, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  convert signed_ring_choose_nonneg (s := (-1 : ℝ)) (a := 1 / 2) (n₀ := 1) (by norm_num)
    (by simp) (Nat.succ_le_succ (Nat.zero_le k)) using 1; rw [pow_succ']; ring

/-- Generating function series of the Sibuya($1/2$) distribution on $[0, 1)$. -/
theorem hasSum_sibuyaHalfPmf_mul_pow {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ sibuyaHalfPmf n * s ^ n) (1 - (1 - s) ^ (1 / 2 : ℝ)) := by
  refine ((hasSum_ite_eq 0 (1 : ℝ)).sub (hasSum_binom_neg_pow (1 / 2 : ℝ)
    (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩))).congr_fun fun n ↦ ?_
  rcases n with _ | m <;> simp [sibuyaHalfPmf, pow_succ']

/-- Normalization $\sum_{n=0}^\infty \mathrm{sibuyaHalfPmf}(n) = 1$. -/
theorem hasSum_sibuyaHalfPmf_one : HasSum sibuyaHalfPmf 1 :=
  hasSum_one_of_pgf_continuous sibuyaHalfPmf_nonneg (fun _ hs ↦ hasSum_sibuyaHalfPmf_mul_pow hs)
    (continuous_const.sub ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr (by norm_num))) (by norm_num)

/-- Sibuya($1/2$) immigrant measure with $\alpha = 1/2$ and $l(x) = 1$. -/
noncomputable def sibuyaHalfImmigrant : Measure ℕ := pmfMeasure sibuyaHalfPmf

/-- `sibuyaHalfImmigrant` is a probability measure on $\mathbb{N}$. -/
lemma isProbabilityMeasure_sibuyaHalfImmigrant : IsProbabilityMeasure sibuyaHalfImmigrant :=
  pmfMeasure_isProbabilityMeasure sibuyaHalfPmf_nonneg hasSum_sibuyaHalfPmf_one

/-- Exact p.g.f. of `sibuyaHalfImmigrant`: $g(s) = 1 - (1 - s)^{1/2}$ on $[0, 1)$. -/
theorem immigrantPgf_sibuyaHalfImmigrant {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    immigrantPgf sibuyaHalfImmigrant s = 1 - (1 - s) ^ (1 / 2 : ℝ) :=
  immigrantPgf_def .. ▸ pmfMeasure_pgf_eq sibuyaHalfPmf_nonneg hasSum_sibuyaHalfPmf_one hs
    (hasSum_sibuyaHalfPmf_mul_pow hs)

/-- `sibuyaHalfImmigrant` satisfies `IsInfiniteMeanImmigrant` with $\alpha = 1/2$, $l = 1$. -/
theorem isInfiniteMeanImmigrant_sibuyaHalfImmigrant :
    IsInfiniteMeanImmigrant sibuyaHalfImmigrant (1 / 2) (fun _ ↦ 1) :=
  isInfiniteMeanImmigrant_const isProbabilityMeasure_sibuyaHalfImmigrant ⟨by norm_num, by norm_num⟩
    zero_lt_one fun s hs ↦ by rw [immigrantPgf_sibuyaHalfImmigrant hs, one_mul]

/-- Explicit immigrant scale function $\Psi(x) = \sqrt{x}$ for `sibuyaHalfImmigrant`. -/
theorem immigScalePsi_sibuyaHalfImmigrant {x : ℝ} (hx : 1 ≤ x) :
    immigScalePsi sibuyaHalfImmigrant x = Real.sqrt x := by
  rw [immigScalePsi_eq_rpow_div isInfiniteMeanImmigrant_sibuyaHalfImmigrant hx, div_one,
    Real.sqrt_eq_rpow]

/-! ### 4. `critHalfOffspring` ($\gamma = 1/2, L(x) = 2/3$) -/

/-- Probability mass function of a critical offspring law with $\gamma = 1/2$ and $L(x) = 2/3$. -/
noncomputable def critHalfPmf (n : ℕ) : ℝ := if n = 0 then 2 / 3 else
  if n = 1 then 0 else (2 / 3 : ℝ) * (-1 : ℝ) ^ n * Ring.choose (3 / 2 : ℝ) n

/-- Nonnegativity of `critHalfPmf`. -/
lemma critHalfPmf_nonneg (n : ℕ) : 0 ≤ critHalfPmf n := by
  rcases n with _ | _ | k; · norm_num [critHalfPmf]
  · simp [critHalfPmf]
  · dsimp only [critHalfPmf]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact signed_ring_choose_nonneg (s := 2 / 3) (a := 3 / 2) (n₀ := 2) (by norm_num) (by
      rw [ring_choose_succ (3 / 2 : ℝ) 1, Ring.choose_one_right]; norm_num) (by omega)

/-- Generating function series of `critHalfPmf` on $[0, 1)$. -/
theorem hasSum_critHalfPmf_mul_pow {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ critHalfPmf n * s ^ n) (s + (2 / 3) * (1 - s) ^ (3 / 2 : ℝ)) := by
  refine ((hasSum_ite_eq 1 s).add ((hasSum_binom_neg_pow (3 / 2 : ℝ)
    (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)).mul_left (2 / 3))).congr_fun fun n ↦ ?_
  rcases n with _ | _ | m <;> simp [critHalfPmf] <;> ring

/-- Normalization $\sum_{n=0}^\infty \mathrm{critHalfPmf}(n) = 1$. -/
theorem hasSum_critHalfPmf_one : HasSum critHalfPmf 1 :=
  hasSum_one_of_pgf_continuous critHalfPmf_nonneg (fun _ hs ↦ hasSum_critHalfPmf_mul_pow hs)
    (continuous_id.add (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr (by norm_num)))) (by norm_num)

/-- Critical infinite-variance offspring measure with $\gamma = 1/2$ and $L(x) = 2/3$. -/
noncomputable def critHalfOffspring : Measure ℕ := pmfMeasure critHalfPmf

/-- `critHalfOffspring` is a probability measure on $\mathbb{N}$. -/
lemma isProbabilityMeasure_critHalfOffspring : IsProbabilityMeasure critHalfOffspring :=
  pmfMeasure_isProbabilityMeasure critHalfPmf_nonneg hasSum_critHalfPmf_one

/-- Exact p.g.f. of `critHalfOffspring`: $f(s) = s + \frac{2}{3}(1 - s)^{3/2}$ on $[0, 1)$. -/
theorem offspringPgf_critHalfOffspring {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    offspringPgf critHalfOffspring s = s + (2 / 3) * (1 - s) ^ (3 / 2 : ℝ) :=
  offspringPgf_def .. ▸ pmfMeasure_pgf_eq critHalfPmf_nonneg hasSum_critHalfPmf_one hs
    (hasSum_critHalfPmf_mul_pow hs)

/-- `critHalfOffspring` satisfies `IsCriticalInfiniteVarOffspring` ($\gamma = 1/2, L = 2/3$). -/
theorem isCriticalInfiniteVarOffspring_critHalfOffspring :
    IsCriticalInfiniteVarOffspring critHalfOffspring (1 / 2) (fun _ ↦ 2 / 3) :=
  isCriticalInfiniteVarOffspring_const isProbabilityMeasure_critHalfOffspring
    ⟨by norm_num, by norm_num⟩ (by norm_num) fun s hs ↦ by
      rw [offspringPgf_critHalfOffspring hs, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]

/-- Explicit scale function $V(x) = 3(x^{1/2} - 1)$ for `critHalfOffspring` on $x \ge 1$. -/
theorem scaleV_critHalfOffspring {x : ℝ} (hx : 1 ≤ x) :
    scaleV critHalfOffspring x = 3 * (x ^ (1 / 2 : ℝ) - 1) := by
  rw [scaleV_const isCriticalInfiniteVarOffspring_critHalfOffspring hx]; ring

/-- Explicit inverse scale function $W(y) = (1 + y / 3)^2$ for `critHalfOffspring` on $y \ge 0$. -/
theorem invScaleW_critHalfOffspring {y : ℝ} (hy : 0 ≤ y) :
    invScaleW critHalfOffspring y = (1 + y / 3) ^ 2 := by
  have hw : 1 ≤ (1 + y / 3) ^ 2 := one_le_pow₀ (by linarith)
  nth_rw 1 [show y = scaleV critHalfOffspring ((1 + y / 3) ^ 2) by
    rw [scaleV_critHalfOffspring hw, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]
    norm_num [Real.rpow_one]; ring]
  exact invScaleW_scaleV isCriticalInfiniteVarOffspring_critHalfOffspring hw

/-! ### 5. `harmonicLogImmigrant` ($\alpha = 1, l(x) \sim \log x$) -/

/-- Probability mass function $p_n = (n(n+1))^{-1}$ ($n \ge 1$) with infinite mean. -/
@[expose] noncomputable def harmonicPmf (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / ((n : ℝ) * (n + 1))

/-- Nonnegativity of `harmonicPmf`. -/
lemma harmonicPmf_nonneg (n : ℕ) : 0 ≤ harmonicPmf n := by
  dsimp only [harmonicPmf]; split_ifs <;> positivity

/-- Normalization $\sum_{n=0}^\infty \mathrm{harmonicPmf}(n) = 1$. -/
theorem hasSum_harmonicPmf_one : HasSum harmonicPmf 1 := by
  refine hasSum_one_of_telescoping harmonicPmf_nonneg (fun k : ℕ ↦ 1 / (k : ℝ)) (fun k ↦ ?_)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  induction k with | zero => simp [harmonicPmf] | succ m ih =>
    rw [Finset.sum_range_succ, ih]; simp [harmonicPmf]; field_simp; ring

/-- Slowly varying function $l(x) = x \log x / (x - 1)$ for $x > 1$ and $l(x) = 1$ for $x \le 1$. -/
@[expose] noncomputable def harmonicLogSlow (x : ℝ) : ℝ :=
  if x ≤ 1 then 1 else x * Real.log x / (x - 1)

/-- Definitional unfolding of `harmonicLogSlow`. -/
lemma harmonicLogSlow_def (x : ℝ) :
    harmonicLogSlow x = if x ≤ 1 then 1 else x * Real.log x / (x - 1) := rfl

/-- Closed-form expression of `harmonicLogSlow` on $(1, \infty)$. -/
lemma harmonicLogSlow_of_one_lt {x : ℝ} (hx : 1 < x) :
    harmonicLogSlow x = x * Real.log x / (x - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Strict positivity of `harmonicLogSlow`. -/
lemma harmonicLogSlow_pos (x : ℝ) : 0 < harmonicLogSlow x := by
  dsimp only [harmonicLogSlow]; split_ifs with h; · exact zero_lt_one
  exact div_pos (mul_pos (by linarith) (Real.log_pos (not_le.mp h))) (by linarith)

/-- Continuity of `harmonicLogSlow` on $[1, \infty)$. -/
lemma continuousOn_harmonicLogSlow : ContinuousOn harmonicLogSlow (Ici 1) := by
  intro x (hx : 1 ≤ x); rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [show Ici (1 : ℝ) = insert 1 (Ioi 1) by ext; simp [le_iff_eq_or_lt, eq_comm],
      continuousWithinAt_insert_self, ContinuousWithinAt,
      show harmonicLogSlow 1 = 1 by simp [harmonicLogSlow]]
    have hmul := (continuousWithinAt_id (s := Ioi (1 : ℝ))).tendsto.mul
      ((Real.hasDerivAt_log one_ne_zero).tendsto_slope.mono_left
        (nhdsWithin_mono (s := Ioi 1) (t := {1}ᶜ) 1 fun _ hy ↦ ne_of_gt hy))
    rw [inv_one, mul_one] at hmul
    refine hmul.congr' (eventually_mem_nhdsWithin.mono fun y (hy : 1 < y) ↦ ?_)
    simp [harmonicLogSlow, slope_def_field,
      ite_eq_right_iff.mpr fun (h : y ≤ 1) ↦ absurd h (not_le.mpr hy)]; ring
  · have hcont : ContinuousOn (fun y : ℝ ↦ y * Real.log y / (y - 1)) (Ioi 1) :=
      (continuousOn_id.mul (Real.continuousOn_log.mono fun _ hy ↦ (zero_lt_one.trans hy).ne')).div
        (continuousOn_id.sub continuousOn_const) fun _ hy ↦ (sub_pos.mpr hy).ne'
    exact ((hcont.congr fun y (hy : 1 < y) ↦ ite_eq_right_iff.mpr fun (h : y ≤ 1) ↦
      absurd h (not_le.mpr hy)).continuousWithinAt hlt).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Ioi_mem_nhds hlt))

/-- Slow variation of `harmonicLogSlow` at $+\infty$. -/
lemma isSlowlyVarying_harmonicLogSlow : Asymptotics.IsSlowlyVarying harmonicLogSlow := by
  refine Asymptotics.isSlowlyVarying_log.of_isEquivalent ((Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 1).mono fun _ hx ↦ (Real.log_pos hx).ne')).mpr ?_)
  have hlim : Tendsto (fun x : ℝ ↦ 1 / (1 - 1 / x)) atTop (𝓝 1) := by
    simpa only [one_div, sub_zero, inv_one] using (tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  refine hlim.congr' ((eventually_gt_atTop 1).mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply, harmonicLogSlow]
  rw [ite_eq_right_iff.mpr fun (h : x ≤ 1) ↦ absurd h (not_le.mpr hx)]
  field_simp [(zero_lt_one.trans hx).ne', (Real.log_pos hx).ne', (sub_pos.mpr hx).ne']

/-- Infinite-mean immigrant measure $p_n = (n(n+1))^{-1}$ ($n \ge 1$) with $\alpha = 1$. -/
noncomputable def harmonicLogImmigrant : Measure ℕ := pmfMeasure harmonicPmf

/-- `harmonicLogImmigrant` is a probability measure on $\mathbb{N}$. -/
lemma isProbabilityMeasure_harmonicLogImmigrant : IsProbabilityMeasure harmonicLogImmigrant :=
  pmfMeasure_isProbabilityMeasure harmonicPmf_nonneg hasSum_harmonicPmf_one

/-- Exact p.g.f. of `harmonicLogImmigrant`: $g(s) = 1 - (1 - s)\,l((1 - s)^{-1})$ on $[0, 1)$. -/
theorem immigrantPgf_harmonicLogImmigrant {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    immigrantPgf harmonicLogImmigrant s = 1 - (1 - s) * harmonicLogSlow (1 / (1 - s)) := by
  rw [immigrantPgf_def, harmonicLogImmigrant]; rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · refine pmfMeasure_pgf_eq harmonicPmf_nonneg hasSum_harmonicPmf_one hs ?_
    rw [sub_zero, div_one, show harmonicLogSlow 1 = 1 by simp [harmonicLogSlow], mul_one, sub_self]
    exact hasSum_zero.congr_fun fun k ↦ by by_cases hk : k = 0 <;> simp [harmonicPmf, hk]
  · have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)
    have hdiff := hlog.sub (((hasSum_nat_add_iff' 1).mpr hlog).mul_left s⁻¹)
    refine pmfMeasure_pgf_eq harmonicPmf_nonneg hasSum_harmonicPmf_one hs ?_
    rw [show 1 - (1 - s) * harmonicLogSlow (1 / (1 - s)) = 1 + (1 - s) / s * Real.log (1 - s) by
      dsimp only [harmonicLogSlow]; rw [ite_eq_right_iff.mpr fun (h : 1 / (1 - s) ≤ 1) ↦
        absurd h (not_le.mpr ((one_lt_div h1s).mpr (by linarith))), one_div, Real.log_inv]
      field_simp [h1s.ne', hs0.ne']; ring, ← hasSum_nat_add_iff' 1]
    convert hdiff.congr_fun fun n ↦ ?_ using 1 <;> (simp [harmonicPmf]; field_simp [hs0.ne']; ring)

/-- `harmonicLogImmigrant` satisfies `IsInfiniteMeanImmigrant` with $\alpha = 1$. -/
theorem isInfiniteMeanImmigrant_harmonicLogImmigrant :
    IsInfiniteMeanImmigrant harmonicLogImmigrant 1 harmonicLogSlow :=
  isInfiniteMeanImmigrant_iff.mpr ⟨isProbabilityMeasure_harmonicLogImmigrant, ⟨zero_lt_one, le_rfl⟩,
    isSlowlyVarying_harmonicLogSlow, continuousOn_harmonicLogSlow,
    fun x _ ↦ harmonicLogSlow_pos x, fun s hs ↦ by
      rw [immigrantPgf_harmonicLogImmigrant hs, Real.rpow_one]⟩

/-! ### 6. `logVarOffspring` ($\gamma = 1, L(x) \sim \log x$) -/

/-- Critical offspring PMF with $\gamma = 1$ and $L(x) \sim \log x$. -/
@[expose] noncomputable def logVarPmf (n : ℕ) : ℝ :=
  if n = 0 then 1 / 2 else 2 / ((n : ℝ) * (n + 1) * (n + 2))

/-- Nonnegativity of `logVarPmf`. -/
lemma logVarPmf_nonneg (n : ℕ) : 0 ≤ logVarPmf n := by dsimp [logVarPmf]; split_ifs <;> positivity

/-- Normalization $\sum_{n=0}^\infty \mathrm{logVarPmf}(n) = 1$. -/
theorem hasSum_logVarPmf_one : HasSum logVarPmf 1 := by
  refine hasSum_one_of_telescoping logVarPmf_nonneg (fun k : ℕ ↦ 1 / ((k : ℝ) * (k + 1)))
    (fun k ↦ ?_) (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)))
  induction k with | zero => norm_num [logVarPmf] | succ m ih =>
    rw [Finset.sum_range_succ, ih]; simp [logVarPmf]; field_simp; ring

/-- Slowly varying function $L(x) = \sum_{n=0}^\infty \frac{(1 - 1/x)^n}{n+2} \sim \log x$. -/
@[expose] noncomputable def logVarSlow (x : ℝ) : ℝ := ∑' n : ℕ, (1 - 1 / x) ^ n / ((n : ℝ) + 2)

private lemma summable_logVarSlow {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun n : ℕ ↦ (1 - 1 / x) ^ n / ((n : ℝ) + 2)) := by
  have hx0 := zero_lt_one.trans_le hx
  have hu0 : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  exact (summable_geometric_of_lt_one hu0 (sub_lt_self 1 (div_pos zero_lt_one hx0))).of_nonneg_of_le
    (fun _ ↦ by positivity) fun _ ↦ div_le_self (pow_nonneg hu0 _) (by linarith)

/-- Strict positivity of `logVarSlow` on $[1, \infty)$. -/
lemma logVarSlow_pos {x : ℝ} (hx : 1 ≤ x) : 0 < logVarSlow x := by
  have hle := (summable_logVarSlow hx).le_tsum 0 fun k _ ↦ div_nonneg
    (pow_nonneg (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hx)).mpr hx)) k) (by positivity)
  simp only [pow_zero, Nat.cast_zero, zero_add] at hle; rw [logVarSlow]; linarith

/-- Continuity of `logVarSlow` on $[1, \infty)$. -/
lemma continuousOn_logVarSlow : ContinuousOn logVarSlow (Ici 1) := by
  intro x (hx : 1 ≤ x); let M : ℝ := x + 1; have hM : 1 < M := by dsimp only [M]; linarith
  have hcont : ContinuousOn logVarSlow (Icc 1 M) := continuousOn_tsum
    (fun n ↦ ((continuousOn_const.sub (continuousOn_const.div (continuousOn_id (s := Icc 1 M))
      fun _ hy ↦ (zero_lt_one.trans_le hy.1).ne')).pow n).div_const _)
    (summable_geometric_of_lt_one (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hM)).mpr hM.le))
      (sub_lt_self 1 (div_pos zero_lt_one (zero_lt_one.trans hM)))) fun n y hy ↦ by
      have hy0 := zero_lt_one.trans_le hy.1
      have h1y : 0 ≤ 1 - 1 / y := sub_nonneg.mpr ((div_le_one hy0).mpr hy.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_self (pow_nonneg h1y n) (by linarith)).trans
        (pow_le_pow_left₀ h1y (by linarith [one_div_le_one_div_of_le hy0 hy.2]) n)
  exact (hcont x ⟨hx, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio M, isOpen_Iio, lt_add_one x, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)

/-- Closed-form logarithmic identity for `logVarSlow` on $(1, \infty)$. -/
lemma logVarSlow_eq_log_sub {x : ℝ} (hx : 1 < x) :
    logVarSlow x = (Real.log x - (1 - 1 / x)) / (1 - 1 / x) ^ 2 := by
  have hx0 := zero_lt_one.trans hx
  let u : ℝ := 1 - 1 / x; have hu0 : 0 < u := sub_pos.mpr ((div_lt_one hx0).mpr hx)
  have hshift := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one
    (abs_lt.mpr ⟨by linarith, sub_lt_self 1 (div_pos zero_lt_one hx0)⟩))).mul_left (u ^ 2)⁻¹
  rw [logVarSlow, (hshift.congr_fun fun n ↦ by dsimp only [u]; rw [show (n + 1 + 1 : ℕ) = n + 2
    from rfl, pow_add, Nat.cast_add, Nat.cast_one]; field_simp [hu0.ne']; ring).tsum_eq,
    show 1 - u = x⁻¹ by dsimp only [u]; ring, Real.log_inv, neg_neg]
  simp [u]; field_simp [hu0.ne']

private lemma isEquivalent_logVarSlow_log : logVarSlow ~[atTop] Real.log := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 1).mono fun _ hx ↦ (Real.log_pos hx).ne')]
  have hu : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
    simpa only [one_div, sub_zero] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hlim : Tendsto (fun x : ℝ ↦ (1 - (1 - 1 / x) / Real.log x) / (1 - 1 / x) ^ 2)
      atTop (𝓝 1) := by
    convert (tendsto_const_nhds.sub (hu.div_atTop Real.tendsto_log_atTop)).div (hu.pow 2)
      (by norm_num) using 1; norm_num
  refine hlim.congr' ((eventually_gt_atTop 1).mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply]; rw [logVarSlow_eq_log_sub hx]
  field_simp [(Real.log_pos hx).ne', (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hx)).mpr hx)).ne']

/-- Slow variation of `logVarSlow` at $+\infty$. -/
lemma isSlowlyVarying_logVarSlow : Asymptotics.IsSlowlyVarying logVarSlow :=
  Asymptotics.isSlowlyVarying_log.of_isEquivalent isEquivalent_logVarSlow_log

/-- Critical infinite-variance offspring measure with $\gamma = 1$ and $L(x) \sim \log x$. -/
noncomputable def logVarOffspring : Measure ℕ := pmfMeasure logVarPmf

/-- `logVarOffspring` is a probability measure on $\mathbb{N}$. -/
lemma isProbabilityMeasure_logVarOffspring : IsProbabilityMeasure logVarOffspring :=
  pmfMeasure_isProbabilityMeasure logVarPmf_nonneg hasSum_logVarPmf_one

/-- Exact p.g.f. of `logVarOffspring`: $f(s) = s + (1 - s)^2 L((1 - s)^{-1})$ on $[0, 1)$. -/
theorem offspringPgf_logVarOffspring {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    offspringPgf logVarOffspring s = s + (1 - s) ^ 2 * logVarSlow (1 / (1 - s)) := by
  rw [offspringPgf_def, logVarOffspring]
  have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hs.2)).mpr (by linarith [hs.1])
  have hsum : Summable (fun n : ℕ ↦ s ^ n / ((n : ℝ) + 2)) := by
    simpa [one_div_one_div] using summable_logVarSlow hx
  have hcomb := (((hasSum_nat_add_iff' 2).mpr hsum.hasSum).add (((hasSum_nat_add_iff' 1).mpr
    hsum.hasSum).mul_left (-2 * s))).add (hsum.hasSum.mul_left (s ^ 2))
  refine pmfMeasure_pgf_eq logVarPmf_nonneg hasSum_logVarPmf_one hs ?_
  simp only [logVarSlow, one_div_one_div, sub_sub_cancel]; rw [← hasSum_nat_add_iff' 2]
  have hcomb' : HasSum (fun n : ℕ ↦ logVarPmf (n + 2) * s ^ (n + 2)) _ :=
    hcomb.congr_fun fun n ↦ by simp [logVarPmf]; field_simp; ring
  convert hcomb' using 1; simp [Finset.sum_range_succ, logVarPmf]; norm_num; ring

/-- `logVarOffspring` satisfies `IsCriticalInfiniteVarOffspring` with $\gamma = 1$. -/
theorem isCriticalInfiniteVarOffspring_logVarOffspring :
    IsCriticalInfiniteVarOffspring logVarOffspring 1 logVarSlow :=
  isCriticalInfiniteVarOffspring_iff.mpr
    ⟨isProbabilityMeasure_logVarOffspring, ⟨zero_lt_one, le_rfl⟩, isSlowlyVarying_logVarSlow,
      continuousOn_logVarSlow, fun _ hx ↦ logVarSlow_pos hx, fun s hs ↦ by
        rw [offspringPgf_logVarOffspring hs, one_add_one_eq_two, Real.rpow_two]⟩

/-! ### 7. Joint Non-Vacuity Witnesses Across Regimes (i)–(iv) -/

/-- Any constant positive rate $r(t) = \rho > 0$ satisfies `IsAsymptoticPoissonRate r ρ`. -/
lemma isAsymptoticPoissonRate_const {ρ : ℝ} (hρ : 0 < ρ) :
    IsAsymptoticPoissonRate (fun _ ↦ ρ) ρ :=
  ⟨hρ, locallyIntegrableOn_const _, fun _ _ ↦ hρ.le, tendsto_const_nhds⟩

private lemma integral_ge_of_mono_split {f g : ℝ → ℝ} {a U b : ℝ} (ha : a ≤ U) (hU : U ≤ b)
    (hf1 : IntervalIntegrable f volume a U) (hf2 : IntervalIntegrable f volume U b)
    (hg : IntervalIntegrable g volume U b) (hf_nn : ∀ x ∈ Icc a U, 0 ≤ f x)
    (hfg : ∀ x ∈ Icc U b, g x ≤ f x) : ∫ x in U..b, g x ≤ ∫ x in a..b, f x := by
  linarith [intervalIntegral.integral_nonneg (μ := volume) ha hf_nn,
    intervalIntegral.integral_mono_on hU hg hf2 hfg,
    intervalIntegral.integral_add_adjacent_intervals hf1 hf2]

private lemma zeroSurvivalTailQ_unit {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t : ℝ} (ht : 0 ≤ t) :
    zeroSurvivalTailQ 1 ν_ξ unitImmigrant t = 1 / invScaleW ν_ξ t := by
  rw [zeroSurvivalTailQ_eq_inv_immigScalePsi zero_lt_one hoff isInfiniteMeanImmigrant_unitImmigrant
    ht, one_mul, immigScalePsi_unitImmigrant (one_le_invScaleW hoff ht)]

private lemma tendsto_cumSurvivalTailQ_atTop_of_tendsto_mul {μ γ α : ℝ}
    {ν_ξ ν_I : Measure ℕ} {L l : ℝ → ℝ} (hμ : 0 < μ)
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hmul : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop atTop) :
    Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop := by
  have : IsProbabilityMeasure ν_I := himm.1
  obtain ⟨U, hU⟩ := eventually_atTop.mp ((hmul.eventually_ge_atTop 1).and (eventually_gt_atTop 1))
  have hU0 : 0 < U := zero_lt_one.trans (hU U le_rfl).2
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_atTop_add_const_right atTop (-Real.log U)
    Real.tendsto_log_atTop).congr fun t ↦ (sub_eq_add_neg _ _).symm)
  filter_upwards [eventually_ge_atTop U] with t ht
  rw [cumSurvivalTailQ_def, ← Real.log_div (hU0.trans_le ht).ne' hU0.ne',
    ← integral_inv_of_pos hU0 (hU0.trans_le ht)]
  exact integral_ge_of_mono_split hU0.le ht
    (intervalIntegrable_zeroSurvivalTailQ (ν_I := ν_I) hμ hoff le_rfl hU0.le)
    (intervalIntegrable_zeroSurvivalTailQ (ν_I := ν_I) hμ hoff hU0.le (hU0.le.trans ht))
    ((continuousOn_inv₀.mono fun u (hu : u ∈ Icc U t) ↦ (hU0.trans_le hu.1).ne'
      ).intervalIntegrable_of_Icc ht)
    (fun u hu ↦ survivalTailQ_nonneg (ν_I := ν_I) hμ hoff hu.1 le_rfl zero_le_one) fun u hu ↦
    (inv_eq_one_div u).symm ▸ (div_le_iff₀' (zero_lt_one.trans (hU u hu.1).2)).mpr (hU u hu.1).1

private lemma tendsto_div_one_add_div {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ ↦ t / (1 + t / C)) atTop (𝓝 C) :=
  ((by simpa using (tendsto_inv_atTop_zero.add tendsto_const_nhds).inv₀ (by positivity :
    (0 : ℝ) + C⁻¹ ≠ 0) : Tendsto (fun t : ℝ ↦ (t⁻¹ + C⁻¹)⁻¹) atTop (𝓝 C))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; field_simp [ht.ne', hC.ne'])

/-- Regime (i) ($\alpha = 1/2, \gamma = 1$): `fairCoinOffspring` + `sibuyaHalfImmigrant`. -/
theorem tendsto_mul_zeroSurvivalTailQ_regime_i :
    Tendsto (fun t ↦ t * zeroSurvivalTailQ 1 fairCoinOffspring sibuyaHalfImmigrant t)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  rw [zeroSurvivalTailQ_eq_inv_immigScalePsi zero_lt_one
      isCriticalInfiniteVarOffspring_fairCoinOffspring isInfiniteMeanImmigrant_sibuyaHalfImmigrant
      (by linarith), one_mul, invScaleW_fairCoinOffspring (by linarith),
    immigScalePsi_sibuyaHalfImmigrant (by linarith), mul_one_div,
    le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← Real.sqrt_mul (by linarith : 0 ≤ t)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Regime (i) cumulative divergence $Q(t) \to \infty$ ($\alpha = 1/2, \gamma = 1$). -/
theorem tendsto_cumSurvivalTailQ_regime_i :
    Tendsto (cumSurvivalTailQ 1 fairCoinOffspring sibuyaHalfImmigrant) atTop atTop :=
  tendsto_cumSurvivalTailQ_atTop_of_tendsto_mul zero_lt_one
    isCriticalInfiniteVarOffspring_fairCoinOffspring
    isInfiniteMeanImmigrant_sibuyaHalfImmigrant tendsto_mul_zeroSurvivalTailQ_regime_i

/-- Regime (i) at $\alpha = \gamma = 1$: `fairCoinOffspring` + `harmonicLogImmigrant`. -/
theorem tendsto_mul_zeroSurvivalTailQ_regime_i_alpha_one :
    Tendsto (fun t ↦ t * zeroSurvivalTailQ 1 fairCoinOffspring harmonicLogImmigrant t)
      atTop atTop := by
  refine ((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1
    (tendsto_id.atTop_div_const two_pos))).const_mul_atTop two_pos).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]; rw [zeroSurvivalTailQ_eq_inv_immigScalePsi zero_lt_one
      isCriticalInfiniteVarOffspring_fairCoinOffspring isInfiniteMeanImmigrant_harmonicLogImmigrant
      ht.le, one_mul, invScaleW_fairCoinOffspring ht.le, immigScalePsi_eq_rpow_div
      isInfiniteMeanImmigrant_harmonicLogImmigrant (by linarith), Real.rpow_one, harmonicLogSlow,
    ite_eq_right_iff.mpr fun (h : 1 + t / 2 ≤ 1) ↦ absurd h (by linarith)]
  field_simp [ht.ne', (by linarith : 1 + t / 2 ≠ 0),
    (Real.log_pos (by linarith : 1 < 1 + t / 2)).ne']; ring

/-- Regime (i) cumulative divergence $Q(t) \to \infty$ ($\alpha = \gamma = 1$). -/
theorem tendsto_cumSurvivalTailQ_regime_i_alpha_one :
    Tendsto (cumSurvivalTailQ 1 fairCoinOffspring harmonicLogImmigrant) atTop atTop :=
  tendsto_cumSurvivalTailQ_atTop_of_tendsto_mul zero_lt_one
    isCriticalInfiniteVarOffspring_fairCoinOffspring
    isInfiniteMeanImmigrant_harmonicLogImmigrant tendsto_mul_zeroSurvivalTailQ_regime_i_alpha_one

/-- Regime (ii) ($\gamma = \alpha = 1/2, C = 3/2, \mu = 2$): `critHalfOffspring` + Sibuya. -/
theorem tendsto_mul_zeroSurvivalTailQ_regime_ii :
    Tendsto (fun t ↦ t * zeroSurvivalTailQ 2 critHalfOffspring sibuyaHalfImmigrant t)
      atTop (𝓝 (3 / 2)) :=
  (tendsto_div_one_add_div (C := 3 / 2) (by norm_num)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only; rw [zeroSurvivalTailQ_eq_inv_immigScalePsi two_pos
        isCriticalInfiniteVarOffspring_critHalfOffspring isInfiniteMeanImmigrant_sibuyaHalfImmigrant
        ht.le, invScaleW_critHalfOffspring (by linarith), immigScalePsi_sibuyaHalfImmigrant
        (one_le_pow₀ (by linarith)), Real.sqrt_sq (by linarith)]; ring)

/-- Regime (ii) ($\gamma = \alpha = 1, C = 2, \mu = 1$): `fairCoinOffspring` + `unitImmigrant`. -/
theorem tendsto_mul_zeroSurvivalTailQ_regime_ii_unit :
    Tendsto (fun t ↦ t * zeroSurvivalTailQ 1 fairCoinOffspring unitImmigrant t) atTop (𝓝 2) :=
  (tendsto_div_one_add_div (C := 2) two_pos).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
    by dsimp only; rw [zeroSurvivalTailQ_unit isCriticalInfiniteVarOffspring_fairCoinOffspring
      ht.le, invScaleW_fairCoinOffspring ht.le]; ring)

/-- Regime (iii) ($\gamma = 1/2, \alpha = 1, \mu = 1$): $q(t) = (1 + t/3)^{-2} \in L^1$. -/
theorem integrableOn_zeroSurvivalTailQ_regime_iii :
    IntegrableOn (zeroSurvivalTailQ 1 critHalfOffspring unitImmigrant) (Ioi 0) volume := by
  have : IsProbabilityMeasure unitImmigrant := isProbabilityMeasure_unitImmigrant
  have hoff := isCriticalInfiniteVarOffspring_critHalfOffspring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (intervalIntegrable_zeroSurvivalTailQ zero_lt_one hoff le_rfl zero_le_one).1.union
    (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 9).mono'
      (((continuousOn_survivalTailQ_left zero_lt_one hoff le_rfl zero_le_one).mono
        fun _ hx ↦ (zero_lt_one.trans hx).le).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ by
        rw [zeroSurvivalTailQ_unit hoff (by linarith), invScaleW_critHalfOffspring (by linarith),
          Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by linarith),
          Real.rpow_two, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith))

private lemma isEquivalent_scaleV_logVarOffspring :
    scaleV logVarOffspring ~[atTop] (fun x ↦ x / logVarSlow x) := by
  let L₁ : ℝ → ℝ := fun u ↦ 1 / logVarSlow (max 1 u)
  have hL₁ : ∀ u ≥ (1 : ℝ), L₁ u = 1 / logVarSlow u := fun u hu ↦ by simp [L₁, max_eq_right hu]
  have hcont : Continuous L₁ := Continuous.div continuous_const
    (continuousOn_logVarSlow.comp_continuous (continuous_const.max continuous_id)
      fun _ ↦ le_max_left 1 _) fun u ↦ (logVarSlow_pos (le_max_left 1 u)).ne'
  have hloc : LocallyIntegrableOn (fun x ↦ x ^ (0 : ℝ) * L₁ x) (Ici 1) volume := by
    simpa using hcont.continuousOn.locallyIntegrableOn isClosed_Ici.measurableSet
  have heq := (isSlowlyVarying_logVarSlow.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦
    by simp [← one_div, hL₁ u hu])).isEquivalent_integral_rpow_mul hcont.measurable
    (by norm_num : (-1 : ℝ) < 0) zero_lt_one hloc
  refine (Filter.EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
    (scaleV_eq_integral isCriticalInfiniteVarOffspring_logVarOffspring hx).trans
      (intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hx] at hu; rw [sub_self, Real.rpow_zero, one_mul, hL₁ u hu.1]))).trans
    (heq.trans (Filter.EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      by dsimp only; rw [zero_add, Real.rpow_one, div_one, hL₁ x hx, mul_one_div])))

/-- Regime (iv) condition $t q(t) \to 0$: `logVarOffspring` + `unitImmigrant` ($\mu = 1$). -/
theorem tendsto_mul_zeroSurvivalTailQ_regime_iv :
    Tendsto (fun t ↦ t * zeroSurvivalTailQ 1 logVarOffspring unitImmigrant t) atTop (𝓝 0) := by
  have hoff := isCriticalInfiniteVarOffspring_logVarOffspring
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_ge_atTop (1 : ℝ)).mono
    fun x hx ↦ div_ne_zero (zero_lt_one.trans_le hx).ne' (logVarSlow_pos hx).ne')).mp
    isEquivalent_scaleV_logVarOffspring
  have hinv_zero : Tendsto (fun x ↦ 1 / logVarSlow x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (isEquivalent_logVarSlow_log.symm.tendsto_atTop Real.tendsto_log_atTop)
  have hVx : Tendsto (fun x ↦ scaleV logVarOffspring x / x) atTop (𝓝 0) :=
    (mul_zero (1 : ℝ) ▸ hratio.mul hinv_zero).congr' ((eventually_ge_atTop (1 : ℝ)).mono
      fun x hx ↦ by dsimp only [Pi.mul_apply, Pi.div_apply]; field_simp
        [(zero_lt_one.trans_le hx).ne', (logVarSlow_pos hx).ne'])
  refine (hVx.comp (tendsto_invScaleW_atTop hoff)).congr' ((eventually_ge_atTop (0 : ℝ)).mono
    fun t ht ↦ by dsimp only [Function.comp_apply]; rw [zeroSurvivalTailQ_unit hoff ht,
      scaleV_invScaleW hoff ht, mul_one_div])

private lemma cumSurvivalTailQ_logVar_eq {t : ℝ} (ht : 0 ≤ t) :
    cumSurvivalTailQ 1 logVarOffspring unitImmigrant t =
      ∫ x in (1 : ℝ)..invScaleW logVarOffspring t, 1 / (x * logVarSlow x) := by
  have hoff := isCriticalInfiniteVarOffspring_logVarOffspring
  let W := invScaleW logVarOffspring t; have hW1 : 1 ≤ W := one_le_invScaleW hoff ht
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 1) (b := W)
    (f := scaleV logVarOffspring) (f' := fun x ↦ 1 / logVarSlow x)
    (g := fun u ↦ 1 / invScaleW logVarOffspring u)
    ((continuousOn_scaleV hoff).mono fun x hx ↦ (uIcc_of_le hW1 ▸ hx).1)
    (fun x hx ↦ by rw [min_eq_left hW1] at hx; simpa [sub_self] using hasDerivAt_scaleV hoff hx.1)
    (fun x hx ↦ by rw [min_eq_left hW1] at hx; have := logVarSlow_pos hx.1.le; positivity)
  dsimp only [Function.comp_apply] at hcomp; rw [scaleV_one, scaleV_invScaleW hoff ht] at hcomp
  rw [cumSurvivalTailQ_def, intervalIntegral.integral_congr fun u hu ↦
    zeroSurvivalTailQ_unit hoff (uIcc_of_le ht ▸ hu).1, ← hcomp]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    rw [invScaleW_scaleV hoff (uIcc_of_le hW1 ▸ hx).1]; ring

/-- Regime (iv) divergence $Q(t) \to \infty$: `logVarOffspring` + `unitImmigrant` ($\mu = 1$). -/
theorem tendsto_cumSurvivalTailQ_regime_iv :
    Tendsto (cumSurvivalTailQ 1 logVarOffspring unitImmigrant) atTop atTop := by
  have hoff := isCriticalInfiniteVarOffspring_logVarOffspring
  have hlog_div : Tendsto (fun x ↦ logVarSlow x / Real.log x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop 1).mono fun _ hx ↦
      (Real.log_pos hx).ne')).mp isEquivalent_logVarSlow_log
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlog_div.eventually (eventually_lt_nhds one_lt_two))
  let X₀ : ℝ := max 4 X₁; have hX₀4 : 4 ≤ X₀ := le_max_left 4 X₁; have hX₀1 : 1 < X₀ := by linarith
  have hcont_lvs : ContinuousOn (fun x : ℝ ↦ 1 / (x * logVarSlow x)) (Ici 1) :=
    continuousOn_const.div (continuousOn_id.mul continuousOn_logVarSlow)
      fun x hx ↦ mul_ne_zero (zero_lt_one.trans_le hx).ne' (logVarSlow_pos hx).ne'
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ 1 / (x * logVarSlow x)) volume 1 X₀ :=
    (hcont_lvs.mono (Icc_subset_Ici_self : Icc 1 X₀ ⊆ Ici 1)).intervalIntegrable_of_Icc hX₀1.le
  refine tendsto_atTop_mono' atTop ?_ (((tendsto_atTop_add_const_right atTop
    (-Real.log (Real.log X₀)) (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_invScaleW_atTop hoff)))).congr fun t ↦ (sub_eq_add_neg _ _).symm).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_invScaleW_atTop hoff).eventually (eventually_ge_atTop X₀)] with t ht hWX
  rw [cumSurvivalTailQ_logVar_eq ht]; let W := invScaleW logVarOffspring t
  have hx1 : ∀ x ∈ Icc X₀ W, 1 < x := fun x hx ↦ by linarith [hX₀4, hx.1]
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ 1 / (x * logVarSlow x)) volume X₀ W :=
    (hcont_lvs.mono (fun _ (hx : _ ∈ Icc X₀ W) ↦ hX₀1.le.trans hx.1 :
      Icc X₀ W ⊆ Ici 1)).intervalIntegrable_of_Icc hWX
  have hcont_ll : ContinuousOn (fun x : ℝ ↦ 1 / (2 * x * Real.log x)) (Icc X₀ W) :=
    continuousOn_const.div ((continuousOn_const.mul (continuousOn_id (s := Icc X₀ W))).mul
      (Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans (hx1 x hx)).ne'))
      fun x hx ↦ mul_ne_zero (by linarith [hx1 x hx]) (Real.log_pos (hx1 x hx)).ne'
  have hint_ll : IntervalIntegrable (fun x : ℝ ↦ 1 / (2 * x * Real.log x)) volume X₀ W :=
    hcont_ll.intervalIntegrable_of_Icc hWX
  have h_ge := integral_ge_of_mono_split hX₀1.le hWX hint1 hint2 hint_ll
    (fun x hx ↦ by have := logVarSlow_pos hx.1; have := hx.1; positivity) fun x hx ↦ by
      have hxi := hx1 x hx; have hdiv := (div_lt_iff₀ (Real.log_pos hxi)).mp
        (hX₁ x ((le_max_right 4 X₁).trans hx.1))
      exact one_div_le_one_div_of_le (mul_pos (by linarith) (logVarSlow_pos hxi.le)) (by nlinarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
    have hxi := hx1 x (uIcc_of_le hWX ▸ hx)
    convert ((Real.hasDerivAt_log (Real.log_pos hxi).ne').comp x
      (Real.hasDerivAt_log (zero_lt_one.trans hxi).ne')).const_mul (1 / 2 : ℝ) using 1
    field_simp [(zero_lt_one.trans hxi).ne', (Real.log_pos hxi).ne']) hint_ll] at h_ge
  dsimp only [Function.comp_apply] at h_ge ⊢; linarith

end Papers.arxiv_2501_02277
