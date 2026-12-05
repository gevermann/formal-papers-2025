module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.ExplosionLaplace
public import Papers.arxiv_2511_11076.CtrwTransfer
public import Papers.arxiv_2511_11076.HeavyTailExamples
public import Papers.arxiv_2511_11076.DiffusionComparison

import Papers.arxiv_2511_11076.ScaleAndRecurrence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytical Explosion Theorem and Upward-Sum Shift Counterexample

Formalization of the main explosion criterion (`\ref{explosion theorem}`) from Section 3 and its
proof in Section 5.4 (`\label{regularity proof}`) of Pilipenko and Tkachenko
(`arXiv:2511.11076`), together with waiting-time scaling invariance (Section 3 Remark),
non-vacuous concrete instantiations, and the index-shift counterexample and repair for
Remark 5.4, proved under standard Lean axioms.

## Main declarations

* `hitTimeLaplace_le_one`, `hitTimeLaplaceDefect_nonneg`, `hitTimeLaplaceDefect_le_one`,
  `explosionLaplace_le_one`.
* `hitTimeLaplaceDefect_le_poissonPartialSum_sub`,
  `tendsto_explosionLaplace_one_of_explosionSeriesConv`,
  `explosionSeriesConv_of_explosionLaplace_zero_pos`.
* `canonical_explosion_prob_eq_one_iff`, `canonical_non_explosion_prob_eq_one_iff`,
  `canonical_explosion_prob_eq_zero_iff`.
* `ctrw_explosion_prob_eq_one_iff`, `ctrw_explosion_prob_eq_zero_iff`,
  `ctrw_non_explosion_prob_eq_one_iff`, `ctrw_explosion_prob_scaleMul_eq_one_iff`.
* `hitTimeLaplace_succ_lt_one`, `explosionLaplace_eq_hitTimeLaplace_mul_succ`,
  `altConstruction_explosion_shift_ne_dist`, `altConstruction_explosion_shift_ne_dist_example`,
  `altConstruction_explosion_eq_dist`.
* `exampleExplosive_explosion_prob_eq_one`, `exampleImplosive_non_explosion_prob_eq_one`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Section 3 (`\ref{explosion theorem}`, `\eqref{eqn: explosion condition}`,
  `\eqref{eqn: no explosion condition}`): `ctrw_explosion_prob_eq_one_iff`,
  `ctrw_explosion_prob_eq_zero_iff`, `ctrw_non_explosion_prob_eq_one_iff`.
* Section 3 Remark (waiting-time rescaling invariance):
  `ctrw_explosion_prob_scaleMul_eq_one_iff`.
* Section 5.4 (`\label{regularity proof}`): `hitTimeLaplaceDefect_le_poissonPartialSum_sub`,
  `tendsto_explosionLaplace_one_of_explosionSeriesConv`,
  `explosionSeriesConv_of_explosionLaplace_zero_pos`.
* Section 5.1 (Remark `\ref{alt construction for mom of exp}`):
  `altConstruction_explosion_shift_ne_dist`, `altConstruction_explosion_shift_ne_dist_example`,
  `altConstruction_explosion_eq_dist`.

## Formalization notes

See `README.md#formalization-notes` (Item 1): in Remark 5.4
(`Pilipenko-Tkachenko-arXiv.tex:495`), the printed upward-sum formula for `σ_∞` under `P_i` starts
at `k = i + 1` rather than `k = i`. Theorems `altConstruction_explosion_shift_ne_dist` and
`altConstruction_explosion_shift_ne_dist_example` establish that the shifted sum starting at
`i + 1` fails to match the distribution of `σ_∞` whenever `ExplosionSeriesConv` holds (and
unconditionally for the explosive example), while `altConstruction_explosion_eq_dist` provides the
sharp repair summing from `k = i`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Basic Bounds and Poisson Upper Estimate (`\label{regularity proof}`, Forward Part) -/

/-- Upper bound `f_i^n ≤ 1` for the hitting-time Laplace transform. -/
theorem hitTimeLaplace_le_one {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (n i : ℕ) :
    hitTimeLaplace p μPlus μMinus n i ≤ 1 := by
  have := hμ.1; have := hμ.2.1
  rw [hitTimeLaplace_def]
  refine (integral_mono (integrable_ennrealExpNeg_hitTime hμ n) (integrable_const (1 : ℝ))
    fun ω ↦ ennrealExpNeg_le_one _).trans_eq ?_
  simp

/-- Nonnegativity `0 ≤ F_i^n = 1 - f_i^n` of the Laplace transform defect. -/
theorem hitTimeLaplaceDefect_nonneg {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (n i : ℕ) :
    0 ≤ hitTimeLaplaceDefect p μPlus μMinus n i := by
  rw [hitTimeLaplaceDefect_def]
  linarith [hitTimeLaplace_le_one (p := p) hμ n i]

/-- Upper bound `F_i^n = 1 - f_i^n ≤ 1` for the Laplace transform defect. -/
theorem hitTimeLaplaceDefect_le_one {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (n i : ℕ) :
    hitTimeLaplaceDefect p μPlus μMinus n i ≤ 1 := by
  rw [hitTimeLaplaceDefect_def]
  linarith [hitTimeLaplace_nonneg (p := p) (μPlus := μPlus) (μMinus := μMinus) n i]

/-- Upper bound `f_i ≤ 1` for the explosion-time Laplace transform. -/
theorem explosionLaplace_le_one {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    explosionLaplace p μPlus μMinus i ≤ 1 := by
  have := hμ.1; have := hμ.2.1
  rw [explosionLaplace_def]
  refine (integral_mono (integrable_ennrealExpNeg_explosionTime hμ) (integrable_const (1 : ℝ))
    fun ω ↦ ennrealExpNeg_le_one _).trans_eq ?_
  simp

private noncomputable def hitDefectSource (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (n k : ℕ) : ℝ :=
  if k = 0 then
    rightWaitDefect μPlus 0 * (1 - hitTimeLaplaceDefect p μPlus μMinus n 1)
  else
    p k * rightWaitDefect μPlus k * (1 - hitTimeLaplaceDefect p μPlus μMinus n (k + 1)) +
      (1 - p k) * leftWaitDefect μMinus k * (1 - hitTimeLaplaceDefect p μPlus μMinus n (k - 1))

private lemma hitTimeLaplaceDefect_satisfies_system {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {n : ℕ} (hn : 1 ≤ n) :
    hitTimeLaplaceDefect p μPlus μMinus n 0 =
        hitDefectSource p μPlus μMinus n 0 + hitTimeLaplaceDefect p μPlus μMinus n 1 ∧
      (∀ k, 1 ≤ k → k < n →
        hitTimeLaplaceDefect p μPlus μMinus n k =
          hitDefectSource p μPlus μMinus n k +
            p k * hitTimeLaplaceDefect p μPlus μMinus n (k + 1) +
            (1 - p k) * hitTimeLaplaceDefect p μPlus μMinus n (k - 1)) ∧
      hitTimeLaplaceDefect p μPlus μMinus n n = 0 := by
  refine ⟨?_, ?_, hitTimeLaplaceDefect_self hμ n⟩
  · simp only [hitDefectSource, ↓reduceIte]
    exact hitTimeLaplaceDefect_zero hμ hn
  · intro k hk hkn
    simp only [hitDefectSource, show k ≠ 0 by omega, ↓reduceIte]
    exact hitTimeLaplaceDefect_step hp hμ hk hkn

private lemma rightWaitDefect_nonneg {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (k : ℕ) :
    0 ≤ rightWaitDefect μPlus k := by
  rw [rightWaitDefect_def]
  linarith [(rightWaitLaplace_pos_and_lt_one hμ k).2]

private lemma leftWaitDefect_nonneg {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (k : ℕ) :
    0 ≤ leftWaitDefect μMinus k := by
  rw [leftWaitDefect_def]
  linarith [(leftWaitLaplace_pos_and_lt_one hμ k).2]

private lemma jumpLaplaceDefect_eq_waitDefects (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (k : ℕ) :
    jumpLaplaceDefect p μPlus μMinus k =
      p k * rightWaitDefect μPlus k + (1 - p k) * leftWaitDefect μMinus k := by
  rw [jumpLaplaceDefect_eq_convex, rightWaitDefect_def, rightWaitLaplace_def,
    leftWaitDefect_def, leftWaitLaplace_def]

private lemma hitDefectSource_le_jumpLaplaceDefect {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (n k : ℕ) :
    hitDefectSource p μPlus μMinus n k ≤ jumpLaplaceDefect p μPlus μMinus k := by
  have hdp := rightWaitDefect_nonneg hμ k
  have hdm := leftWaitDefect_nonneg hμ k
  have h1m : ∀ m : ℕ, 1 - hitTimeLaplaceDefect p μPlus μMinus n m ≤ 1 := fun m ↦ by
    linarith [hitTimeLaplaceDefect_nonneg (p := p) hμ n m]
  rw [jumpLaplaceDefect_eq_waitDefects]
  dsimp only [hitDefectSource]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, hp.1, one_mul, sub_self, zero_mul, add_zero]
    exact mul_le_of_le_one_right hdp (h1m 1)
  · simp only [hk0, ↓reduceIte]
    obtain ⟨hp0, hp1⟩ := hp.2 k (Nat.one_le_iff_ne_zero.mpr hk0)
    have hq0 : 0 ≤ 1 - p k := (sub_pos.mpr hp1).le
    calc p k * rightWaitDefect μPlus k * (1 - hitTimeLaplaceDefect p μPlus μMinus n (k + 1)) +
          (1 - p k) * leftWaitDefect μMinus k *
            (1 - hitTimeLaplaceDefect p μPlus μMinus n (k - 1))
        ≤ p k * rightWaitDefect μPlus k + (1 - p k) * leftWaitDefect μMinus k :=
          add_le_add
            (mul_le_of_le_one_right (mul_nonneg hp0.le hdp) (h1m (k + 1)))
            (mul_le_of_le_one_right (mul_nonneg hq0 hdm) (h1m (k - 1)))

/-- Upper estimate `F_i^n ≤ S_n(Φ) - S_i(Φ)` from Section 5.4 (`\label{regularity proof}`). -/
theorem hitTimeLaplaceDefect_le_poissonPartialSum_sub
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {n i : ℕ} (hin : i ≤ n) :
    hitTimeLaplaceDefect p μPlus μMinus n i ≤
      poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) n -
        poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) i := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : i = 0 := Nat.le_zero.mp hin
    rw [hitTimeLaplaceDefect_self hμ 0, sub_self]
  · obtain ⟨hy10, hy1, hy1n⟩ :=
      hitTimeLaplaceDefect_satisfies_system hp hμ (Nat.one_le_iff_ne_zero.mpr hn0)
    obtain ⟨hy20, hy2, hy2n⟩ :=
      birthDeathPoissonSum_sub_satisfies_system hp.1 hp.2 (jumpLaplaceDefect p μPlus μMinus) n
    simpa only [poissonPartialSum_def] using birthDeathSystem_mono hp n hy10 hy1 hy1n hy20 hy2 hy2n
      (fun k _ ↦ hitDefectSource_le_jumpLaplaceDefect hp hμ n k) hin

/-- Forward implication of `\ref{explosion theorem}` in Laplace-transform form:
if the explosion series converges, then `lim_{i → ∞} f_i = 1`. -/
theorem tendsto_explosionLaplace_one_of_explosionSeriesConv
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    (hexp : ExplosionSeriesConv p μPlus μMinus) :
    Tendsto (explosionLaplace p μPlus μMinus) atTop (𝓝 1) := by
  let S_inf : ℝ := ∑' k : ℕ,
    (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k
  have htend_S : Tendsto (fun n ↦ poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) n)
      atTop (𝓝 S_inf) := by
    have heq : (fun n ↦ poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) n) =
        fun n ↦ ∑ k ∈ Finset.range n,
          (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k :=
      funext (poissonPartialSum_jumpLaplaceDefect_eq_sum_speedMeasure hp μPlus μMinus)
    rw [heq]
    exact (explosionSeriesConv_iff p μPlus μMinus |>.mp hexp).tendsto_sum_tsum_nat
  have hle_inf : ∀ i : ℕ, 1 - explosionLaplace p μPlus μMinus i ≤
      S_inf - poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) i := by
    intro i
    have hlim_lhs : Tendsto (fun n ↦ hitTimeLaplaceDefect p μPlus μMinus n i) atTop
        (𝓝 (1 - explosionLaplace p μPlus μMinus i)) := by
      simp_rw [hitTimeLaplaceDefect_def]
      exact tendsto_const_nhds.sub (tendsto_hitTimeLaplace_explosionLaplace hp hμ i)
    have hlim_rhs : Tendsto (fun n ↦ poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) n -
        poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) i) atTop
        (𝓝 (S_inf - poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) i)) :=
      htend_S.sub tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact hitTimeLaplaceDefect_le_poissonPartialSum_sub hp hμ hn
  have hlim_diff : Tendsto (fun i ↦ 1 - explosionLaplace p μPlus μMinus i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ by linarith [explosionLaplace_le_one (p := p) hμ i]) hle_inf ?_
    simpa using (tendsto_const_nhds (x := S_inf)).sub htend_S
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_diff

/-! ### 2. Converse Implication (`\label{regularity proof}`, Converse Part) -/

private lemma poissonPartialSum_const_mul (c : ℝ) (p A : ℕ → ℝ) (j : ℕ) :
    poissonPartialSum p (fun k ↦ c * A k) j = c * poissonPartialSum p A j := by
  simp only [poissonPartialSum_def, birthDeathPoissonSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma const_mul_jumpLaplaceDefect_le_hitDefectSource
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {n : ℕ} {c : ℝ}
    (hc_le : ∀ m ≤ n, c ≤ 1 - hitTimeLaplaceDefect p μPlus μMinus n m)
    {k : ℕ} (hkn : k < n) :
    c * jumpLaplaceDefect p μPlus μMinus k ≤ hitDefectSource p μPlus μMinus n k := by
  have hdp := rightWaitDefect_nonneg hμ k
  have hdm := leftWaitDefect_nonneg hμ k
  rw [jumpLaplaceDefect_eq_waitDefects]
  dsimp only [hitDefectSource]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, hp.1, one_mul, sub_self, zero_mul, add_zero]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc_le 1 hkn) hdp
  · simp only [hk0, ↓reduceIte]
    obtain ⟨hp0, hp1⟩ := hp.2 k (Nat.one_le_iff_ne_zero.mpr hk0)
    have hq0 : 0 ≤ 1 - p k := (sub_pos.mpr hp1).le
    calc c * (p k * rightWaitDefect μPlus k + (1 - p k) * leftWaitDefect μMinus k)
        = p k * rightWaitDefect μPlus k * c + (1 - p k) * leftWaitDefect μMinus k * c := by ring
      _ ≤ p k * rightWaitDefect μPlus k * (1 - hitTimeLaplaceDefect p μPlus μMinus n (k + 1)) +
            (1 - p k) * leftWaitDefect μMinus k *
              (1 - hitTimeLaplaceDefect p μPlus μMinus n (k - 1)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hc_le (k + 1) hkn) (mul_nonneg hp0.le hdp))
            (mul_le_mul_of_nonneg_left (hc_le (k - 1) (by omega)) (mul_nonneg hq0 hdm))

/-- Converse implication of `\ref{explosion theorem}` in Laplace-transform form:
if `f_0 > 0`, then the analytical explosion series converges. -/
theorem explosionSeriesConv_of_explosionLaplace_zero_pos
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    (hc : 0 < explosionLaplace p μPlus μMinus 0) :
    ExplosionSeriesConv p μPlus μMinus := by
  set c : ℝ := explosionLaplace p μPlus μMinus 0
  have hS_le : ∀ n : ℕ,
      poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) n ≤ c⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [poissonPartialSum_zero]; exact (inv_pos.mpr hc).le
    · have hc_le_hit : ∀ m ≤ n, c ≤ 1 - hitTimeLaplaceDefect p μPlus μMinus n m := by
        intro m hmn
        rw [hitTimeLaplaceDefect_def, sub_sub_cancel]
        have h0_le_m : hitTimeLaplace p μPlus μMinus n 0 ≤ hitTimeLaplace p μPlus μMinus n m :=
          hitTimeLaplace_monotone_left hp hμ n (mem_Iic.mpr (Nat.zero_le n))
            (mem_Iic.mpr hmn) (Nat.zero_le m)
        have hc_le_0 : c ≤ hitTimeLaplace p μPlus μMinus n 0 := by
          refine le_of_tendsto (tendsto_hitTimeLaplace_explosionLaplace hp hμ 0) ?_
          filter_upwards [eventually_ge_atTop n] with M hM
          exact hitTimeLaplace_antitone_right hp hμ 0 (mem_Ici.mpr (Nat.zero_le n))
            (mem_Ici.mpr (Nat.zero_le M)) hM
        exact hc_le_0.trans h0_le_m
      let A₁ : ℕ → ℝ := fun k ↦ c * jumpLaplaceDefect p μPlus μMinus k
      obtain ⟨hy10, hy1, hy1n⟩ := birthDeathPoissonSum_sub_satisfies_system hp.1 hp.2 A₁ n
      obtain ⟨hy20, hy2, hy2n⟩ :=
        hitTimeLaplaceDefect_satisfies_system hp hμ (Nat.one_le_iff_ne_zero.mpr hn0)
      have hmono := birthDeathSystem_mono hp n hy10 hy1 hy1n hy20 hy2 hy2n
        (fun k hk ↦ const_mul_jumpLaplaceDefect_le_hitDefectSource hp hμ hc_le_hit hk)
        (Nat.zero_le n)
      dsimp only [A₁] at hmono
      simp only [← poissonPartialSum_def, poissonPartialSum_zero, sub_zero,
        poissonPartialSum_const_mul] at hmono
      have hle1 : c * poissonPartialSum p (jumpLaplaceDefect p μPlus μMinus) n ≤ 1 :=
        hmono.trans (hitTimeLaplaceDefect_le_one n 0)
      exact ((le_inv_mul_iff₀ hc).mpr hle1).trans_eq (mul_one _)
  rw [explosionSeriesConv_iff]
  refine summable_of_sum_range_le (c := c⁻¹) (fun k ↦ mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ speedMeasure_nonneg hp hμ i) (scaleStep_pos hp k).le) fun n ↦ ?_
  rw [← poissonPartialSum_jumpLaplaceDefect_eq_sum_speedMeasure hp μPlus μMinus n]
  exact hS_le n

/-! ### 3. Main Explosion Criteria (`\ref{explosion theorem}`) and Scaling Invariance -/

/-- Canonical version of Theorem `\ref{explosion theorem}` (`\eqref{eqn: explosion condition}`):
almost-sure explosion holds iff the analytical explosion series converges. -/
theorem canonical_explosion_prob_eq_one_iff
    (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω < ⊤} = 1 ↔
      ExplosionSeriesConv p μPlus μMinus := by
  obtain ⟨h12, h23, h34⟩ := explosionLaplace_dichotomy_pos hp hμ ν₀
  refine ⟨fun hprob ↦ ?_, fun hexp ↦ ?_⟩
  · exact explosionSeriesConv_of_explosionLaplace_zero_pos hp hμ (h34.mpr hprob 0)
  · exact h34.mp (h23.mp (h12.mp (tendsto_explosionLaplace_one_of_explosionSeriesConv hp hμ hexp)))

/-- Canonical non-explosion criterion (`\eqref{eqn: no explosion condition}`):
regularity (`σ_∞ = ∞` a.s.) holds iff the explosion series diverges. -/
theorem canonical_non_explosion_prob_eq_one_iff
    (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω = ⊤} = 1 ↔
      ¬ ExplosionSeriesConv p μPlus μMinus := by
  have := hμ.1; have := hμ.2.1
  have hcan := canonicalCtrw_isBirthDeathCTRW ν₀ p μPlus μMinus
  have h01 := hcan.prob_ctrwExplosionTime_lt_top_eq_zero_iff hμ
  change (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω < ⊤} = 0 ↔
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω = ⊤} = 1 at h01
  obtain ⟨_, h23_pos, h34_pos⟩ := explosionLaplace_dichotomy_pos hp hμ ν₀
  obtain ⟨_, h23_zero, h34_zero⟩ := explosionLaplace_dichotomy_zero hp hμ ν₀
  refine ⟨fun htop hexp ↦ ?_, fun hdiv ↦ ?_⟩
  · have hlt := (canonical_explosion_prob_eq_one_iff ν₀ hp hμ).mpr hexp
    have hzero := h01.mpr htop
    rw [hzero] at hlt
    exact zero_ne_one hlt
  · refine h34_zero.mp (h23_zero.mp ?_)
    by_contra! hall
    have hpos : ∀ i, 0 < explosionLaplace p μPlus μMinus i := fun i ↦
      lt_of_le_of_ne (explosionLaplace_nonneg i) (Ne.symm (hall i))
    exact hdiv ((canonical_explosion_prob_eq_one_iff ν₀ hp hμ).mp (h34_pos.mp hpos))

/-- Canonical version of `\eqref{eqn: no explosion condition}`: zero explosion probability holds
iff the explosion series diverges. -/
theorem canonical_explosion_prob_eq_zero_iff
    (ν₀ : Measure ℕ) [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω < ⊤} = 0 ↔
      ¬ ExplosionSeriesConv p μPlus μMinus := by
  have := hμ.1; have := hμ.2.1
  have hcan := canonicalCtrw_isBirthDeathCTRW ν₀ p μPlus μMinus
  have h01 := hcan.prob_ctrwExplosionTime_lt_top_eq_zero_iff hμ
  change (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω < ⊤} = 0 ↔
    (canonicalCtrwMeasure ν₀ p μPlus μMinus) {ω | canonicalCtrwExplosionTime ω = ⊤} = 1 at h01
  exact h01.trans (canonical_non_explosion_prob_eq_one_iff ν₀ hp hμ)

/-- Theorem `\ref{explosion theorem}` (`\eqref{eqn: explosion condition}`): for any
birth-and-death CTRW realization `(X, τPlus, τMinus)` with any initial distribution `ν₀`,
`P {σ_∞ < ∞} = 1` iff the analytical explosion series converges. -/
theorem ctrw_explosion_prob_eq_one_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω < ⊤} = 1 ↔
      ExplosionSeriesConv p μPlus μMinus := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  rw [h.prob_ctrwExplosionTime_lt_top hμ]
  exact canonical_explosion_prob_eq_one_iff ν₀ hp hμ

/-- Theorem `\ref{explosion theorem}` (`\eqref{eqn: no explosion condition}`): for any
birth-and-death CTRW realization `(X, τPlus, τMinus)` with any initial distribution `ν₀`,
`P {σ_∞ < ∞} = 0` iff the analytical explosion series diverges. -/
theorem ctrw_explosion_prob_eq_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω < ⊤} = 0 ↔
      ¬ ExplosionSeriesConv p μPlus μMinus := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  rw [h.prob_ctrwExplosionTime_lt_top hμ]
  exact canonical_explosion_prob_eq_zero_iff ν₀ hp hμ

/-- Non-explosion characterization (`\eqref{eqn: no explosion condition}`): for any
birth-and-death CTRW realization `(X, τPlus, τMinus)` with any initial distribution `ν₀`,
the process is regular (`P {σ_∞ = ∞} = 1`) iff the explosion series diverges. -/
theorem ctrw_non_explosion_prob_eq_one_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus) :
    P {ω | ctrwExplosionTime X τPlus τMinus ω = ⊤} = 1 ↔
      ¬ ExplosionSeriesConv p μPlus μMinus := by
  have : IsProbabilityMeasure ν₀ := h.isProbabilityMeasure_init
  rw [h.prob_ctrwExplosionTime_eq_top hμ]
  exact canonical_non_explosion_prob_eq_one_iff ν₀ hp hμ

/-- Section 3 Remark: rescaling all waiting-time distributions by any `λ > 0` preserves
almost-sure explosion `P {σ_∞ < ∞} = 1`. -/
theorem ctrw_explosion_prob_scaleMul_eq_one_iff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {ν₀ ν₀' : Measure ℕ} {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ}
    {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    {X' : ℕ → Ω' → ℕ} {τPlus' τMinus' : ℕ → ℕ → Ω' → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hp : BirthDeathRatesValid p) (hμ : WaitingLawsValid μPlus μMinus)
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (h' : IsBirthDeathCTRW P' ν₀' p (fun i ↦ (μPlus i).map (lam * ·))
      (fun i ↦ (μMinus i).map (lam * ·)) X' τPlus' τMinus') :
    P' {ω | ctrwExplosionTime X' τPlus' τMinus' ω < ⊤} = 1 ↔
      P {ω | ctrwExplosionTime X τPlus τMinus ω < ⊤} = 1 := by
  rw [ctrw_explosion_prob_eq_one_iff h' hp (waitingLawsValid_scaleMul hμ hlam),
    ctrw_explosion_prob_eq_one_iff h hp hμ,
    explosionSeriesConv_scaleWait_iff hp hμ hlam]

/-! ### 4. Index-Shift Counterexample and Repair for Remark 5.4 -/

/-- Strict upper bound `f_i^{i+1} < 1`: hitting `i + 1` from `i` requires at least one positive
waiting time. -/
theorem hitTimeLaplace_succ_lt_one
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    hitTimeLaplace p μPlus μMinus (i + 1) i < 1 := by
  have := hμ.1; have := hμ.2.1
  let Pi := canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
  let g : CanonicalCtrwSpace → ℝ := fun ω ↦ 1 - ennrealExpNeg (canonicalCtrwHitTimeMeas (i + 1) ω)
  have hg_meas : Measurable g :=
    measurable_const.sub
      (measurable_ennrealExpNeg.comp (measurable_canonicalCtrwHitTimeMeas (i + 1)))
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    dsimp only [g]; linarith [ennrealExpNeg_le_one (canonicalCtrwHitTimeMeas (i + 1) ω)]
  have hg_int : Integrable g Pi :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_nn ω)]
      dsimp only [g]; linarith [ennrealExpNeg_nonneg (canonicalCtrwHitTimeMeas (i + 1) ω)])
  have hae_pos : ∀ᵐ ω ∂Pi, 0 < g ω := by
    filter_upwards [ae_canonicalCtrw_eval_zero p μPlus μMinus i,
      ae_canonicalCtrw_tau_pos (ν₀ := Measure.dirac i) (p := p) hμ,
      ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := Measure.dirac i) (p := p) hμ (i + 1)]
      with ω h0 hpos hmeas
    have hhit : canonicalCtrwHitTime (i + 1) ω =
        ENNReal.ofReal (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω) +
          canonicalCtrwHitTime (i + 1) (shiftOneCtrw ω) :=
      canonicalHitTime_eq_step_add_shift (by change ω.1 0 ≠ i + 1; omega) hpos
    have hstep_pos : 0 < ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω :=
      ctrwStepDuration_pos (X := canonicalChain) hpos 0
    have hexp_lt : ennrealExpNeg (canonicalCtrwHitTimeMeas (i + 1) ω) < 1 := by
      rw [← hmeas, hhit]
      calc ennrealExpNeg
            (ENNReal.ofReal
                (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω) +
              canonicalCtrwHitTime (i + 1) (shiftOneCtrw ω))
          ≤ ennrealExpNeg
              (ENNReal.ofReal
                (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω)) :=
            ennrealExpNeg_anti le_self_add
        _ = Real.exp (-ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω) :=
            ennrealExpNeg_ofReal hstep_pos.le
        _ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hstep_pos)
    dsimp only [g]; linarith
  have hsupp : 0 < Pi (Function.support g) := by
    have hcompl0 : Pi (Function.support g)ᶜ = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_pos)
      simp only [mem_compl_iff, Function.mem_support, not_not] at hω
      simp only [Set.mem_ofPred_eq, not_lt, hω, le_refl]
    have hmeas_supp : MeasurableSet (Function.support g) :=
      (measurableSet_singleton (0 : ℝ)).preimage hg_meas |>.compl
    rw [(prob_compl_eq_zero_iff hmeas_supp).mp hcompl0]
    exact zero_lt_one
  have hg_pos : 0 < ∫ ω, g ω ∂Pi :=
    (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hg_nn) hg_int).mpr hsupp
  have hg_eq : ∫ ω, g ω ∂Pi = 1 - hitTimeLaplace p μPlus μMinus (i + 1) i := by
    have hint_hit : Integrable (fun ω ↦ ennrealExpNeg (canonicalCtrwHitTimeMeas (i + 1) ω)) Pi :=
      integrable_ennrealExpNeg_of_aemeasurable
        (measurable_canonicalCtrwHitTimeMeas (i + 1)).aemeasurable
    have hsub := integral_sub (integrable_const (1 : ℝ)) hint_hit
    rw [integral_const, probReal_univ, one_smul] at hsub
    have hcongr : ∫ ω, ennrealExpNeg (canonicalCtrwHitTimeMeas (i + 1) ω) ∂Pi =
        hitTimeLaplace p μPlus μMinus (i + 1) i := by
      rw [hitTimeLaplace_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := Measure.dirac i) (p := p) hμ
        (i + 1)] with ω hω
      rw [hω]
    dsimp only [g]; rw [hsub, hcongr]
  linarith

private lemma ae_tsum_upwardHitTime_eq_meas'
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (j : ℕ) :
    (fun ω : AltCtrwFamilySpace ↦ ∑' k : ℕ, upwardHitTime (j + k) ω) =ᵐ[
      altCtrwFamilyMeasure p μPlus μMinus]
      fun ω ↦ ∑' k : ℕ, canonicalCtrwHitTimeMeas (j + k + 1) (ω (j + k)) := by
  have := hμ.1; have := hμ.2.1
  filter_upwards [ae_all_iff.mpr fun k ↦
    ae_eval_infinitePi_hitTime_eq_meas hp hμ (j + k) (j + k + 1)] with ω hω
  exact tsum_congr fun k ↦ by rw [upwardHitTime_def]; exact hω k

private lemma integral_ennrealExpNeg_tsum_upwardHitTime_meas
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (j : ℕ) :
    ∫ ω, ennrealExpNeg (∑' k : ℕ, canonicalCtrwHitTimeMeas (j + k + 1) (ω (j + k)))
        ∂(altCtrwFamilyMeasure p μPlus μMinus) =
      explosionLaplace p μPlus μMinus j := by
  have := hμ.1; have := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let η : AltCtrwFamilySpace → ℝ≥0∞ :=
    fun ω ↦ ∑' k : ℕ, canonicalCtrwHitTimeMeas (j + k + 1) (ω (j + k))
  have hη_meas : Measurable η :=
    Measurable.tsum fun k ↦ (measurable_canonicalCtrwHitTimeMeas (j + k + 1)).comp
      (measurable_pi_apply (j + k))
  have hmap : μ.map η =
      (canonicalCtrwMeasure (Measure.dirac j) p μPlus μMinus).map canonicalCtrwExplosionTime := by
    rw [← Measure.map_congr (ae_tsum_upwardHitTime_eq_meas' hp hμ j)]
    exact map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime hp hμ j
  rw [← integral_map hη_meas.aemeasurable measurable_ennrealExpNeg.aestronglyMeasurable, hmap,
    integral_map (aemeasurable_canonicalCtrwExplosionTime hμ)
      measurable_ennrealExpNeg.aestronglyMeasurable,
    ← explosionLaplace_def]

/-- Factorization `f_i = f_i^{i+1} f_{i+1}` derived from the independent upward decomposition. -/
theorem explosionLaplace_eq_hitTimeLaplace_mul_succ
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    explosionLaplace p μPlus μMinus i =
      hitTimeLaplace p μPlus μMinus (i + 1) i *
        explosionLaplace p μPlus μMinus (i + 1) := by
  have := hμ.1; have := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let S : Set ℕ := {i}
  let T : Set ℕ := Ici (i + 1)
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [S, T, mem_singleton_iff, mem_Ici] at hx1 hx2
    omega
  have hind_set : (fun ω (s : S) ↦ ω s.1) ⟂ᵢ[μ] (fun ω (t : T) ↦ ω t.1) :=
    (iIndepFun_altCtrwFamily p μPlus μMinus).indepFun_set S T hdisj
      fun _ ↦ measurable_pi_apply _
  let φ₁ : (S → CanonicalCtrwSpace) → ℝ :=
    fun u ↦ ennrealExpNeg (canonicalCtrwHitTimeMeas (i + 1) (u ⟨i, rfl⟩))
  let φ₂ : (T → CanonicalCtrwSpace) → ℝ := fun v ↦
    ennrealExpNeg (∑' k : ℕ,
      canonicalCtrwHitTimeMeas (i + 1 + k + 1) (v ⟨i + 1 + k, Nat.le_add_right _ _⟩))
  have hφ₁ : Measurable φ₁ :=
    measurable_ennrealExpNeg.comp
      ((measurable_canonicalCtrwHitTimeMeas (i + 1)).comp (measurable_pi_apply (⟨i, rfl⟩ : S)))
  have hφ₂ : Measurable φ₂ :=
    measurable_ennrealExpNeg.comp (Measurable.tsum fun k ↦
      (measurable_canonicalCtrwHitTimeMeas (i + 1 + k + 1)).comp
        (measurable_pi_apply (⟨i + 1 + k, Nat.le_add_right _ _⟩ : T)))
  let X₁ : AltCtrwFamilySpace → ℝ := φ₁ ∘ fun ω (s : S) ↦ ω s.1
  let X₂ : AltCtrwFamilySpace → ℝ := φ₂ ∘ fun ω (t : T) ↦ ω t.1
  have hind_X : X₁ ⟂ᵢ[μ] X₂ := hind_set.comp hφ₁ hφ₂
  have hX₁_meas : Measurable X₁ :=
    measurable_ennrealExpNeg.comp
      ((measurable_canonicalCtrwHitTimeMeas (i + 1)).comp (measurable_pi_apply i))
  have hX₂_meas : Measurable X₂ :=
    measurable_ennrealExpNeg.comp (Measurable.tsum fun k ↦
      (measurable_canonicalCtrwHitTimeMeas (i + 1 + k + 1)).comp
        (measurable_pi_apply (i + 1 + k)))
  have hprod_int := hind_X.integral_fun_mul_eq_mul_integral
    hX₁_meas.aestronglyMeasurable hX₂_meas.aestronglyMeasurable
  have hlhs_eq : (∫ ω, X₁ ω * X₂ ω ∂μ) = explosionLaplace p μPlus μMinus i := by
    have hfn : (fun ω ↦ X₁ ω * X₂ ω) = fun ω ↦
        ennrealExpNeg (∑' k : ℕ, canonicalCtrwHitTimeMeas (i + k + 1) (ω (i + k))) := by
      ext ω
      dsimp only [X₁, X₂, Function.comp_apply, φ₁, φ₂]
      rw [← ennrealExpNeg_add]
      congr 1
      symm
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      congr 1
      refine tsum_congr fun k ↦ ?_
      have hk : i + (k + 1) = i + 1 + k := by omega
      simp [hk]
    rw [hfn]
    exact integral_ennrealExpNeg_tsum_upwardHitTime_meas hp hμ i
  have hX₁_eq : (∫ ω, X₁ ω ∂μ) = hitTimeLaplace p μPlus μMinus (i + 1) i := by
    let ηi : AltCtrwFamilySpace → ℝ≥0∞ := fun ω ↦ canonicalCtrwHitTimeMeas (i + 1) (ω i)
    have hηi_meas : Measurable ηi :=
      (measurable_canonicalCtrwHitTimeMeas (i + 1)).comp (measurable_pi_apply i)
    change (∫ ω, ennrealExpNeg (ηi ω) ∂μ) = _
    rw [← integral_map hηi_meas.aemeasurable measurable_ennrealExpNeg.aestronglyMeasurable,
      map_eval_infinitePi_hitTimeMeas p μPlus μMinus i (i + 1),
      integral_map (measurable_canonicalCtrwHitTimeMeas (i + 1)).aemeasurable
        measurable_ennrealExpNeg.aestronglyMeasurable,
      hitTimeLaplace_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := Measure.dirac i) (p := p) hμ
      (i + 1)] with w hw
    rw [hw]
  have hX₂_eq : (∫ ω, X₂ ω ∂μ) = explosionLaplace p μPlus μMinus (i + 1) :=
    integral_ennrealExpNeg_tsum_upwardHitTime_meas hp hμ (i + 1)
  rw [hlhs_eq, hX₁_eq, hX₂_eq] at hprod_int
  exact hprod_int

/-- Index-shift counterexample (Remark 5.4):
whenever `ExplosionSeriesConv` holds, the shifted sum `∑_{k = i + 1}^∞ η_k` does not match the
distribution of `σ_∞` under `P_i`. -/
theorem altConstruction_explosion_shift_ne_dist
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    (hexp : ExplosionSeriesConv p μPlus μMinus) (i : ℕ) :
    (altCtrwFamilyMeasure p μPlus μMinus).map
        (fun ω ↦ ∑' k : ℕ, upwardHitTime (i + 1 + k) ω) ≠
      (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).map
        canonicalCtrwExplosionTime := by
  have := hμ.1; have := hμ.2.1
  intro hdist
  rw [map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime hp hμ (i + 1)] at hdist
  have hlap_eq : explosionLaplace p μPlus μMinus (i + 1) = explosionLaplace p μPlus μMinus i := by
    calc explosionLaplace p μPlus μMinus (i + 1)
        = ∫ t, ennrealExpNeg t
            ∂((canonicalCtrwMeasure (Measure.dirac (i + 1)) p μPlus μMinus).map
              canonicalCtrwExplosionTime) := by
          rw [integral_map (aemeasurable_canonicalCtrwExplosionTime hμ)
            measurable_ennrealExpNeg.aestronglyMeasurable, ← explosionLaplace_def]
      _ = ∫ t, ennrealExpNeg t
            ∂((canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).map
              canonicalCtrwExplosionTime) := by rw [hdist]
      _ = explosionLaplace p μPlus μMinus i := by
          rw [integral_map (aemeasurable_canonicalCtrwExplosionTime hμ)
            measurable_ennrealExpNeg.aestronglyMeasurable, ← explosionLaplace_def]
  have hfac := explosionLaplace_eq_hitTimeLaplace_mul_succ hp hμ i
  have hf_pos : 0 < explosionLaplace p μPlus μMinus (i + 1) := by
    obtain ⟨h12, h23, _⟩ := explosionLaplace_dichotomy_pos hp hμ (Measure.dirac i)
    exact h23.mp (h12.mp (tendsto_explosionLaplace_one_of_explosionSeriesConv hp hμ hexp)) (i + 1)
  have hlt1 := hitTimeLaplace_succ_lt_one (p := p) hμ i
  nlinarith

/-- Unconditional concrete counterexample at `i = 0` showing that `∑_{k = 1}^∞ η_k` has a
strictly different distribution from `σ_∞` under `P_0` for the explosive Markov example. -/
theorem altConstruction_explosion_shift_ne_dist_example :
    (altCtrwFamilyMeasure exampleRatesExplosive
        (fun i ↦ expMeasure (exampleRatesGeom i))
        (fun i ↦ expMeasure (exampleRatesGeom i))).map
        (fun ω ↦ ∑' k : ℕ, upwardHitTime (1 + k) ω) ≠
      (canonicalCtrwMeasure (Measure.dirac 0) exampleRatesExplosive
        (fun i ↦ expMeasure (exampleRatesGeom i))
        (fun i ↦ expMeasure (exampleRatesGeom i))).map
        canonicalCtrwExplosionTime := by
  simpa using altConstruction_explosion_shift_ne_dist
    birthDeathRatesValid_exampleRatesExplosive
    waitingLawsValid_exampleRatesGeom
    explosionSeriesConv_exampleRatesExplosive 0

/-- Sharp repair for Remark `\ref{alt construction for mom of exp}`: starting the sum at `k = i`
(i.e. `∑_{k = 0}^∞ η_{i+k}`) gives the exact distribution of `σ_∞` under `P_i`. -/
theorem altConstruction_explosion_eq_dist
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    (altCtrwFamilyMeasure p μPlus μMinus).map
        (fun ω ↦ ∑' k : ℕ, upwardHitTime (i + k) ω) =
      (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).map
        canonicalCtrwExplosionTime :=
  map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime hp hμ i

/-! ### 5. Non-Vacuous Domain Instantiations -/

/-- Non-vacuous concrete instantiation: the explosive Markov birth-and-death CTRW
(`p_i = 3/4`, `a_i = 2^i`) explodes almost surely (`P_0 {σ_∞ < ∞} = 1`). -/
theorem exampleExplosive_explosion_prob_eq_one :
    (canonicalCtrwMeasure (Measure.dirac 0) exampleRatesExplosive
        (fun i ↦ expMeasure (exampleRatesGeom i))
        (fun i ↦ expMeasure (exampleRatesGeom i)))
      {ω | canonicalCtrwExplosionTime ω < ⊤} = 1 :=
  (canonical_explosion_prob_eq_one_iff (Measure.dirac 0)
    birthDeathRatesValid_exampleRatesExplosive waitingLawsValid_exampleRatesGeom).mpr
    explosionSeriesConv_exampleRatesExplosive

/-- Non-vacuous concrete instantiation: the implosive Markov birth-and-death CTRW
(`p_i = 1/4`, `a_i = 2^i`) does not explode (`P_0 {σ_∞ = ∞} = 1`). -/
theorem exampleImplosive_non_explosion_prob_eq_one :
    (canonicalCtrwMeasure (Measure.dirac 0) exampleRatesImplosive
        (fun i ↦ expMeasure (exampleRatesGeom i))
        (fun i ↦ expMeasure (exampleRatesGeom i)))
      {ω | canonicalCtrwExplosionTime ω = ⊤} = 1 :=
  (canonical_non_explosion_prob_eq_one_iff (Measure.dirac 0)
    birthDeathRatesValid_exampleRatesImplosive waitingLawsValid_exampleRatesGeom).mpr
    not_explosionSeriesConv_exampleRatesImplosive

end Papers.arxiv_2511_11076
