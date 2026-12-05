module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Bagourd, Julian Jang-Jaccard, Vincent
   Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel, "Practical Challenges in Executing
   Shor's Algorithm on Existing Quantum Platforms", arXiv:2512.15330,
   https://arxiv.org/abs/2512.15330. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_15330.AcceptanceWindows
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Expected Runtime and Polylogarithmic Scaling Regimes

Formalizes the randomized repetition model, the total expected runtime identity, the failure of a
flat uniform spectrum against polylogarithmic thresholds, and the asymptotic runtime bounds for
both the ideal and experimental regimes from `arXiv:2512.15330` (§4.1 eq. `eq:expected_time`,
Appendix A.2 eq. `eq:psucc_factor`, Appendix A.3 eq. `eq:excess`, Appendix A.5, and Appendix A.6
eqs. `eq:crun_exp`–`eq:polylog_total`).

## Main definitions

* `Papers.arxiv_2512_15330.geomTrialProb`: probability `(1 - p)^k * p` that the first success
  occurs on repetition `k + 1`.
* `Papers.arxiv_2512_15330.expectedRepetitions`: expected number of independent runs
  `𝔼[R] = ∑' k, (k + 1) * (1 - p)^k * p`.
* `Papers.arxiv_2512_15330.expectedRuntime`: total expected runtime `C_run * 𝔼[R]`
  (eq. `eq:expected_time`).
* `Papers.arxiv_2512_15330.excessProb`: excess acceptance probability `Δ = Pr(𝒜_N) - 1 / r`
  (eq. `eq:excess`).

## Main results

* `Papers.arxiv_2512_15330.expectedRepetitions_eq_inv` and
  `Papers.arxiv_2512_15330.expectedRuntime_eq_div`: `𝔼[R] = 1 / p` and
  `𝔼[time] = C_run / p_succ` for `0 < p_succ ≤ 1` (eq. `eq:expected_time`).
* `Papers.arxiv_2512_15330.flat_spectrum_fails_polylog_threshold` and
  `Papers.arxiv_2512_15330.excessProb_pos_of_polylog_threshold`: a flat spectrum with
  `Pr(𝒜_N) = 1 / r` fails the threshold `(log N)^{-k}` whenever `r > (log N)^k`, so `Δ > 0` is
  necessary (Appendix A.3).
* `Papers.arxiv_2512_15330.ideal_expectedRuntime_isBigO`: constant per-run success probability
  yields `𝔼[R] = O(1)` and `𝔼[time] = O((log N)^2)` (Appendix A.5).
* `Papers.arxiv_2512_15330.experimental_expectedRuntime_isBigO` and its specializations
  `experimental_regime_ideal` (`k = 0`), `experimental_regime_mild` (`k = 1`), and
  `experimental_regime_stronger` (`k = 2`): if `C_run(N) = O((log N)^2 log log N)` and
  `p_succ(N) ≥ c (log N)^{-k}`, then `𝔼[time] = O((log N)^{2 + k} log log N)` (Appendix A.6,
  eqs. `eq:crun_exp`–`eq:polylog_total`).
-/

public section

namespace Papers.arxiv_2512_15330

open Asymptotics Filter
open scoped Real

/-! ### Geometric Repetitions and Expected Runtime (§4.1 eq. `eq:expected_time`) -/

/-- Probability `(1 - p) ^ k * p` that the first successful order-finding run occurs on trial
`k + 1` under independent repetitions with per-run success probability `p`. -/
def geomTrialProb (p : ℝ) (k : ℕ) : ℝ :=
  (1 - p) ^ k * p

/-- The geometric trial probabilities sum to `1` for any `p ∈ (0, 1]`. -/
theorem hasSum_geomTrialProb {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (geomTrialProb p) 1 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hgeom := hasSum_geometric_of_lt_one hq0 hq1
  have hmul := hgeom.mul_right p
  have hone : (1 - (1 - p))⁻¹ * p = 1 := by
    rw [sub_sub_cancel, inv_mul_cancel₀ hp0.ne']
  rw [hone] at hmul
  exact hmul

/-- Expected number of independent runs `𝔼[R] = ∑' k, (k + 1) * (1 - p)^k * p` until the first
success (Section 4.1, `main.tex:221`). -/
noncomputable def expectedRepetitions (p : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * geomTrialProb p k

/-- The geometric expectation series converges to `1 / p` for `0 < p ≤ 1`. -/
theorem hasSum_expectedRepetitions {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * geomTrialProb p k) (1 / p) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hnorm : ‖1 - p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_lt_one hq0 hq1
  have hsum := (h1.add h2).mul_right p
  have hval : ((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) * p = 1 / p := by
    field_simp [hp0.ne']
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k => ?_
  unfold geomTrialProb
  push_cast
  ring

/-- `𝔼[R] = 1 / p` for any `p ∈ (0, 1]` (Section 4.1, `main.tex:221`). -/
theorem expectedRepetitions_eq_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    expectedRepetitions p = 1 / p :=
  (hasSum_expectedRepetitions hp0 hp1).tsum_eq

/-- Total expected runtime `𝔼[time] = C_run * 𝔼[R]` (Section 4.1 eq. `eq:expected_time`,
`main.tex:223`). -/
noncomputable def expectedRuntime (cRun pSucc : ℝ) : ℝ :=
  cRun * expectedRepetitions pSucc

/-- Total expected runtime identity `𝔼[time] = C_run / p_succ` for `0 < p_succ ≤ 1`
(Section 4.1 eq. `eq:expected_time`, `main.tex:223`). -/
theorem expectedRuntime_eq_div (cRun : ℝ) {pSucc : ℝ} (hp0 : 0 < pSucc) (hp1 : pSucc ≤ 1) :
    expectedRuntime cRun pSucc = cRun / pSucc := by
  rw [expectedRuntime, expectedRepetitions_eq_inv hp0 hp1, mul_one_div]

/-- Factored expected runtime `𝔼[time] = C_run / (Pr(𝒜_N) * ν_N)` under `p_succ = Pr(𝒜_N) * ν_N`
(Section 4.1 eq. `eq:expected_time` & Appendix A.2 eq. `eq:psucc_factor`). -/
theorem expectedRuntime_of_factorization (cRun : ℝ) {qpeProb classicalProb : ℝ}
    (hq0 : 0 < qpeProb) (hq1 : qpeProb ≤ 1) (hc0 : 0 < classicalProb) (hc1 : classicalProb ≤ 1) :
    expectedRuntime cRun (qpeProb * classicalProb) = cRun / (qpeProb * classicalProb) :=
  expectedRuntime_eq_div cRun (mul_pos hq0 hc0) (by nlinarith)

/-! ### Importance of Quantum Signal and Excess Mass (Appendix A.3) -/

/-- Excess acceptance mass `Δ = Pr(𝒜_N) - b` above the continuous uniform baseline `b = 1 / r`
(Appendix A.3, eq. `eq:excess`, `main.tex:536`). -/
noncomputable def excessProb (qpeProb : ℝ) (r : ℕ) : ℝ :=
  qpeProb - uniformBaselineCont r

/-- **Flat-spectrum failure** (Appendix A.3, `main.tex:532`): if `N ≥ 3` (so `log N > 0`) and
`r > (log N) ^ k`, then the uniform baseline `b = 1 / r` falls strictly below the polylogarithmic
threshold `(log N) ^ (-k)`. -/
theorem flat_spectrum_fails_polylog_threshold {N r : ℕ} {k : ℝ} (hN : 3 ≤ N)
    (hr : (Real.log (N : ℝ)) ^ k < (r : ℝ)) :
    uniformBaselineCont r < (Real.log (N : ℝ)) ^ (-k) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hpow_pos : 0 < (Real.log (N : ℝ)) ^ k := Real.rpow_pos_of_pos hlog_pos k
  rw [uniformBaselineCont_eq_inv, Real.rpow_neg hlog_pos.le]
  exact inv_strictAnti₀ hpow_pos hr

/-- Any distribution meeting the polylogarithmic threshold `Pr(𝒜_N) ≥ (log N) ^ (-k)` when
`r > (log N) ^ k` must exhibit strictly positive excess mass `Δ > 0`
(Appendix A.3, eq. `eq:excess`, `main.tex:532-538`). -/
theorem excessProb_pos_of_polylog_threshold {N r : ℕ} {k qpeProb : ℝ} (hN : 3 ≤ N)
    (hr : (Real.log (N : ℝ)) ^ k < (r : ℝ))
    (hthresh : (Real.log (N : ℝ)) ^ (-k) ≤ qpeProb) :
    0 < excessProb qpeProb r := by
  unfold excessProb
  linarith [flat_spectrum_fails_polylog_threshold hN hr]

/-! ### Ideal and Experimental Asymptotic Runtime Regimes (Appendix A.5–A.6) -/

/-- Upper bound on expected repetitions when `Pr(𝒜_N) ≥ 4 / π ^ 2` and `ν_N ≥ c₀ > 0`
(Appendix A.5, `main.tex:565-567`). -/
theorem ideal_expectedRepetitions_le {qpeProb classicalProb c₀ : ℝ}
    (hq_lb : 4 / π ^ 2 ≤ qpeProb) (hq_ub : qpeProb ≤ 1)
    (hc0 : 0 < c₀) (hc_lb : c₀ ≤ classicalProb) (hc_ub : classicalProb ≤ 1) :
    expectedRepetitions (qpeProb * classicalProb) ≤ π ^ 2 / (4 * c₀) := by
  have h4pi : 0 < 4 / π ^ 2 := by positivity
  have hq0 : 0 < qpeProb := lt_of_lt_of_le h4pi hq_lb
  have hc_pos : 0 < classicalProb := lt_of_lt_of_le hc0 hc_lb
  rw [expectedRepetitions_eq_inv (mul_pos hq0 hc_pos) (by nlinarith)]
  have hprod_lb : (4 / π ^ 2) * c₀ ≤ qpeProb * classicalProb :=
    mul_le_mul hq_lb hc_lb hc0.le hq0.le
  calc
    1 / (qpeProb * classicalProb) ≤ 1 / ((4 / π ^ 2) * c₀) :=
      one_div_le_one_div_of_le (by positivity) hprod_lb
    _ = π ^ 2 / (4 * c₀) := by field_simp [Real.pi_ne_zero, hc0.ne']

/-- **Ideal regime asymptotics** (Appendix A.5, `main.tex:565-567`): if `p_succ(N) ≥ c > 0`
eventually and `C_run(N) = O((log N)^2)`, then `𝔼[R] = O(1)` and
`𝔼[time] = O((log N)^2)`. -/
theorem ideal_expectedRuntime_isBigO {cRun pSucc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ N in atTop, c ≤ pSucc N ∧ pSucc N ≤ 1)
    (hC : cRun =O[atTop] fun N : ℕ => (Real.log (N : ℝ)) ^ 2) :
    (fun N => expectedRepetitions (pSucc N)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
      (fun N => expectedRuntime (cRun N) (pSucc N)) =O[atTop]
        (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) := by
  have hR : (fun N => expectedRepetitions (pSucc N)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1 / c, hp.mono fun N ⟨hlo, hhi⟩ => ?_⟩
    have hp0 : 0 < pSucc N := lt_of_lt_of_le hc hlo
    rw [expectedRepetitions_eq_inv hp0 hhi, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hp0), abs_one, mul_one]
    exact one_div_le_one_div_of_le hc hlo
  refine ⟨hR, ?_⟩
  have hmul := hC.mul hR
  simpa [expectedRuntime] using hmul

/-- **Experimental regime polylogarithmic runtime** (Appendix A.6,
eqs. `eq:crun_exp`–`eq:polylog_total`, `main.tex:570-578`): if
`C_run(N) = O((log N)^2 log log N)` and `p_succ(N) ≥ c * (log N)^{-k}` eventually for some `c > 0`
and integer penalty exponent `k : ℕ`, then `𝔼[R] = O((log N)^k)` and
`𝔼[time] = O((log N)^{2 + k} log log N)`. -/
theorem experimental_expectedRuntime_isBigO {cRun pSucc : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (hp : ∀ᶠ N : ℕ in atTop, c * ((Real.log (N : ℝ)) ^ k)⁻¹ ≤ pSucc N ∧ pSucc N ≤ 1)
    (hC : cRun =O[atTop] fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :
    (fun N => expectedRepetitions (pSucc N)) =O[atTop] (fun N : ℕ => (Real.log (N : ℝ)) ^ k) ∧
      (fun N => expectedRuntime (cRun N) (pSucc N)) =O[atTop]
        (fun N : ℕ => (Real.log (N : ℝ)) ^ (2 + k) * Real.log (Real.log (N : ℝ))) := by
  have hR : (fun N => expectedRepetitions (pSucc N)) =O[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ k) := by
    rw [isBigO_iff]
    refine ⟨1 / c, (hp.and (eventually_ge_atTop 3)).mono fun N ⟨⟨hlo, hhi⟩, hN3⟩ => ?_⟩
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hpow_pos : 0 < (Real.log (N : ℝ)) ^ k := pow_pos hlog_pos k
    have hlb_pos : 0 < c * ((Real.log (N : ℝ)) ^ k)⁻¹ := by positivity
    have hp0 : 0 < pSucc N := lt_of_lt_of_le hlb_pos hlo
    rw [expectedRepetitions_eq_inv hp0 hhi, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hp0), abs_of_pos hpow_pos]
    calc
      1 / pSucc N ≤ 1 / (c * ((Real.log (N : ℝ)) ^ k)⁻¹) :=
        one_div_le_one_div_of_le hlb_pos hlo
      _ = (1 / c) * (Real.log (N : ℝ)) ^ k := by field_simp [hc.ne', hpow_pos.ne']
  refine ⟨hR, ?_⟩
  have hmul := hC.mul hR
  refine hmul.congr (fun _ => rfl) fun N => ?_
  rw [pow_add]
  ring

/-- Experimental regime, ideal penalty `k = 0`: `O((log N)^2 log log N)` (Appendix A.6,
`main.tex:580`). -/
theorem experimental_regime_ideal {cRun pSucc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ N : ℕ in atTop, c ≤ pSucc N ∧ pSucc N ≤ 1)
    (hC : cRun =O[atTop] fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :
    (fun N => expectedRuntime (cRun N) (pSucc N)) =O[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
  have hp' : ∀ᶠ N : ℕ in atTop, c * ((Real.log (N : ℝ)) ^ 0)⁻¹ ≤ pSucc N ∧ pSucc N ≤ 1 := by
    simpa using hp
  simpa using (experimental_expectedRuntime_isBigO hc 0 hp' hC).2

/-- Experimental regime, mild degradation `k = 1`: `O((log N)^3 log log N)` (Appendix A.6,
`main.tex:581`). -/
theorem experimental_regime_mild {cRun pSucc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ N : ℕ in atTop, c * (Real.log (N : ℝ))⁻¹ ≤ pSucc N ∧ pSucc N ≤ 1)
    (hC : cRun =O[atTop] fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :
    (fun N => expectedRuntime (cRun N) (pSucc N)) =O[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ))) := by
  have hp' : ∀ᶠ N : ℕ in atTop, c * ((Real.log (N : ℝ)) ^ 1)⁻¹ ≤ pSucc N ∧ pSucc N ≤ 1 := by
    simpa using hp
  simpa using (experimental_expectedRuntime_isBigO hc 1 hp' hC).2

/-- Experimental regime, stronger degradation `k = 2`: `O((log N)^4 log log N)` (Appendix A.6,
`main.tex:582`). -/
theorem experimental_regime_stronger {cRun pSucc : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ N : ℕ in atTop, c * ((Real.log (N : ℝ)) ^ 2)⁻¹ ≤ pSucc N ∧ pSucc N ≤ 1)
    (hC : cRun =O[atTop] fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :
    (fun N => expectedRuntime (cRun N) (pSucc N)) =O[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 * Real.log (Real.log (N : ℝ))) :=
  (experimental_expectedRuntime_isBigO hc 2 hp hC).2

/-- Concrete non-vacuity witness instantiating the ideal repetition bound, the asymptotic runtime
scaling theorems (`ideal_expectedRuntime_isBigO` and `experimental_regime_mild`), and the
positive-excess threshold (`excessProb_pos_of_polylog_threshold`) on explicit non-degenerate
functions and parameters. -/
theorem runtimeScaling_nonvacuity_witness :
    expectedRepetitions ((4 / π ^ 2) * (1 / 2)) ≤ π ^ 2 / 2 ∧
      0 < excessProb ((Real.log (15 : ℝ)) ^ (-1 : ℝ)) 4 ∧
      ((fun N : ℕ => expectedRuntime ((Real.log (N : ℝ)) ^ 2) (2 / π ^ 2)) =O[atTop]
        fun N : ℕ => (Real.log (N : ℝ)) ^ 2) ∧
      ((fun N : ℕ =>
          expectedRuntime ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))
            (min 1 ((Real.log (N : ℝ))⁻¹))) =O[atTop]
        fun N : ℕ => (Real.log (N : ℝ)) ^ 3 * Real.log (Real.log (N : ℝ))) := by
  have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
  have hpi_sq_gt : (4 : ℝ) < π ^ 2 := by nlinarith
  have h4pi_le1 : 4 / π ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2pi_pos : (0 : ℝ) < 2 / π ^ 2 := by positivity
  have h2pi_le1 : 2 / π ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ideal_expectedRepetitions_le (le_refl (4 / π ^ 2)) h4pi_le1
      (by norm_num : (0 : ℝ) < 1 / 2) (le_refl (1 / 2)) (by norm_num)
    rwa [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h
  · refine excessProb_pos_of_polylog_threshold (N := 15) (r := 4) (k := 1) (by decide) ?_
      (le_refl _)
    rw [Real.rpow_one]
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h15 : (15 : ℝ) < Real.exp 4 := by
      have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      linarith
    calc Real.log (15 : ℝ) < Real.log (Real.exp 4) := Real.log_lt_log (by norm_num) h15
      _ = (4 : ℝ) := Real.log_exp 4
  · exact (ideal_expectedRuntime_isBigO h2pi_pos
      (Filter.Eventually.of_forall fun _ => ⟨le_refl _, h2pi_le1⟩) (isBigO_refl _ _)).2
  · refine experimental_regime_mild (c := 1) (by norm_num) ?_ (isBigO_refl _ _)
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hinv_le : (Real.log (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1
    rw [one_mul, min_eq_right hinv_le]
    exact ⟨le_refl _, hinv_le⟩

end Papers.arxiv_2512_15330
