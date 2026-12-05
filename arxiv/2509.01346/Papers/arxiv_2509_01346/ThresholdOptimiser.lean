module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ozan Hur, "Robust Stochastic Outperformance
   under Kullback-Leibler Ambiguity", arXiv:2509.01346 (v1, 2025-09-01),
   https://arxiv.org/abs/2509.01346. Original paper copyright (c) 2025 Ozan Hur, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2509_01346.ExponentialTilt
public import Papers.arxiv_2509_01346.TransportDuality

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Optimal Threshold Selection, Multiplier Calibration, and Reverse Sensitivity

This module completes the analysis of the dual and fixed-multiplier exponential-tilt programmes for
robust stochastic outperformance under Kullback-Leibler ambiguity, proved in Lean with standard
axioms:

1. **Inner `klBall` minimization and single-variable reduction**: bridges `klBall P ε` with the
   exponentially tilted minimizer `tiltedMeasure P (optimalMultiplier P ε a) a`, evaluates the inner
   infimum `sInf ((fun Q ↦ cdf Q a) '' klBall P ε)` across all three threshold regimes
   (`cdf P a ≤ 1 - exp (-ε)`, `1 - exp (-ε) < cdf P a < 1`, and `cdf P a = 1`), and proves the
   single-variable reduction of `robustOutperfVal P ε` over interior thresholds when `cdf P` is
   continuous.
2. **Threshold profile `tiltProfile` and optimal threshold `a*`**: analyzes the rational profile
   `h_lam(x) = (1 - exp (-1 / lam)) * x * (1 - x) / (1 - (1 - exp (-1 / lam)) * x)` on `[0, 1]`,
   proving its unique global maximum at `optCdfLevel lam = (1 + exp (-1 / (2 * lam)))⁻¹ ∈ (1/2, 1)`,
   derivative characterization, strict unimodality, existence of a maximizing threshold `a* ∈ ℝ`
   whenever `closure (Set.range (cdf P)) ⊆ Set.range (cdf P) ∪ {0, 1}` (covering all continuous
   CDFs and all finite-range discrete CDFs), and unconditional uniqueness of any maximizer under
   `StrictMono (cdf P)`.
3. **Multiplier calibration and reverse sensitivity**: establishes strict decrease of
   `lam ↦ fixedLambdaObj P lam a` on `(0, ∞)` when `0 < cdf P a < 1`, identifies the critical
   outperformance multiplier `critOutperfMultiplier = 1 / (2 * log 3)` and general stress
   multiplier `fixedLambdaStressMultiplier p_dag = 1 / (2 * log ((1 + p_dag) / (1 - p_dag)))`,
   and proves Pinsker and conditional-tail sandwich bounds
   `2 * p_dag ^ 2 ≤ klStressRadius P p_dag ≤ -log (1 - p_dag)` for the Kullback-Leibler reverse
   sensitivity radius.
4. **Standard Gaussian benchmark**: instantiates the full chain of duality, threshold existence and
   uniqueness, strict outperformance, first-order stochastic dominance, and Kullback-Leibler ball
   robust outperformance on `ProbabilityTheory.gaussianReal 0 1` at `lam = 1 / 4`.

## Main declarations

* `Papers.arxiv_2509_01346.tiltedMeasure_optimalMultiplier_mem_klBall`,
  `Papers.arxiv_2509_01346.existsUnique_mem_klBall_cdf_le`: `klBall` membership and unique inner
  CDF minimization for `tiltedMeasure P (optimalMultiplier P ε a) a`.
* `Papers.arxiv_2509_01346.sInf_cdf_klBall_of_le`,
  `Papers.arxiv_2509_01346.sInf_cdf_klBall_of_mem_Ioo`,
  `Papers.arxiv_2509_01346.sInf_cdf_klBall_of_eq_one`,
  `Papers.arxiv_2509_01346.robustOutperfVal_eq_iSup_fixedLambdaObj`: three-regime inner infimum
  evaluation and single-variable reduction of `robustOutperfVal P ε`.
* `Papers.arxiv_2509_01346.tiltProfile`, `Papers.arxiv_2509_01346.optCdfLevel`,
  `Papers.arxiv_2509_01346.tiltProfile_optCdfLevel`,
  `Papers.arxiv_2509_01346.strictMonoOn_tiltProfile`,
  `Papers.arxiv_2509_01346.strictAntiOn_tiltProfile`: closed-form profile `h_lam`, optimal CDF
  level `x*(lam)`, maximum value `(1 - exp (-1 / (2 * lam))) / (1 + exp (-1 / (2 * lam)))`, and
  strict unimodality on `[0, 1]`.
* `Papers.arxiv_2509_01346.exists_isMaxOn_fixedLambdaObj_of_closure_range_subset`,
  `Papers.arxiv_2509_01346.exists_isMaxOn_fixedLambdaObj_of_continuous`,
  `Papers.arxiv_2509_01346.exists_isMaxOn_fixedLambdaObj_of_finite_range`,
  `Papers.arxiv_2509_01346.eq_of_isMaxOn_fixedLambdaObj_of_strictMono`,
  `Papers.arxiv_2509_01346.existsUnique_isMaxOn_fixedLambdaObj_of_continuous_of_strictMono`:
  existence and uniqueness of optimal thresholds `a* ∈ ℝ` maximizing `fixedLambdaObj P lam`.
* `Papers.arxiv_2509_01346.strictAntiOn_fixedLambdaObj`,
  `Papers.arxiv_2509_01346.critOutperfMultiplier`,
  `Papers.arxiv_2509_01346.exists_half_lt_fixedLambdaObj_iff`,
  `Papers.arxiv_2509_01346.fixedLambdaStressMultiplier`,
  `Papers.arxiv_2509_01346.sInf_fixedLambdaObj_le_eq`: multiplier monotonicity, critical
  outperformance threshold `1 / (2 * log 3)`, and fixed-multiplier reverse sensitivity.
* `Papers.arxiv_2509_01346.two_mul_sq_robustOutperfVal_le`,
  `Papers.arxiv_2509_01346.klStressRadius`,
  `Papers.arxiv_2509_01346.klStressRadius_eq_sSup_le`,
  `Papers.arxiv_2509_01346.two_mul_sq_le_klStressRadius`,
  `Papers.arxiv_2509_01346.klStressRadius_le_neg_log`: Pinsker upper bound on `V_ε(P)` and
  two-sided bounds on the Kullback-Leibler reverse-sensitivity radius.
* `Papers.arxiv_2509_01346.gaussianReal_zero_one_benchmark`: concrete joint benchmark on the
  standard normal law `gaussianReal 0 1` at `lam = 1 / 4`.

## Source correspondence

* Section 2 of `outperformance.tex`
  (`arXiv:2509.01346v1`):
  - Proposition 2.2(i): `tiltedMeasure_optimalMultiplier_mem_klBall`,
    `existsUnique_mem_klBall_cdf_le`, `sInf_cdf_klBall_of_le`, `sInf_cdf_klBall_of_mem_Ioo`,
    `sInf_cdf_klBall_of_eq_one`.
  - Remark 2.3 (single-variable reduction): `robustOutperfVal_eq_iSup_fixedLambdaObj`,
    `robustOutperfVal_eq_sSup_fixedLambdaObj`.
  - Remark 2.4: `fixedLambdaObj_eq_tiltProfile`.
  - Proposition 2.5: `tiltProfile`, `optCdfLevel`, `optCdfLevel_mem_Ioo`,
    `tiltProfile_optCdfLevel`, `hasDerivAt_tiltProfile`, `deriv_tiltProfile_eq_zero_iff`,
    `tiltProfile_le_optCdfLevel`, `tiltProfile_lt_optCdfLevel`, `strictMonoOn_tiltProfile`,
    `strictAntiOn_tiltProfile`, `exists_isMaxOn_fixedLambdaObj_of_closure_range_subset`,
    `exists_isMaxOn_fixedLambdaObj_of_continuous`, `exists_isMaxOn_fixedLambdaObj_of_finite_range`,
    `eq_of_isMaxOn_fixedLambdaObj_of_strictMono`,
    `existsUnique_isMaxOn_fixedLambdaObj_of_continuous_of_strictMono`.
  - Selection of multiplier `λ` (lines 331–343): `strictAntiOn_fixedLambdaObj`,
    `critOutperfMultiplier`, `exists_half_lt_fixedLambdaObj_iff`,
    `half_lt_iSup_fixedLambdaObj_iff`, `setOf_pos_and_half_lt_iSup_fixedLambdaObj`.
* Section 3 (lines 393–409) of `outperformance.tex`
  (`arXiv:2509.01346v1`):
  - Reverse sensitivity (`λ` formulation): `fixedLambdaStressMultiplier`,
    `iSup_fixedLambdaObj_le_iff`, `sInf_fixedLambdaObj_le_eq`.
  - Reverse sensitivity (KL-radius formulation): `two_mul_sq_robustOutperfVal_le`,
    `klStressRadius`, `klStressRadius_eq_sSup_le`, `two_mul_sq_le_klStressRadius`,
    `klStressRadius_le_neg_log`.

## Formalization Notes

* **Proposition 2.5(i) (`\label{prop:a-star}` in `arXiv:2509.01346v1`)**: The proof argues that
  `Set.range (cdf P)` is compact for every probability measure `P` on `ℝ`. For a general
  right-continuous cumulative distribution function with countably many atoms or a one-sided jump,
  `Set.range (cdf P)` need not be closed: if `cdf P a` approaches `optCdfLevel lam` strictly from
  the left as `a → a₀⁻` and jumps above `optCdfLevel lam` at `a₀`, then `optCdfLevel lam` lies in
  `closure (Set.range (cdf P)) \ Set.range (cdf P)` and `fixedLambdaObj P lam` may fail to attain
  its supremum. Existence of a maximizer `a* ∈ ℝ` holds whenever
  `closure (Set.range (cdf P)) ⊆ Set.range (cdf P) ∪ {0, 1}`
  (`exists_isMaxOn_fixedLambdaObj_of_closure_range_subset`), which covers all continuous CDFs
  (`exists_isMaxOn_fixedLambdaObj_of_continuous`) and all finite-range discrete CDFs
  (`exists_isMaxOn_fixedLambdaObj_of_finite_range`). Meanwhile, Proposition 2.5(ii) uniqueness of
  any maximizer holds unconditionally under `StrictMono (cdf P)` without requiring continuity or
  surjectivity onto `[0, 1]` (`eq_of_isMaxOn_fixedLambdaObj_of_strictMono`).
* **Selection of multiplier `λ` (Section 2, lines 333–342 of `arXiv:2509.01346v1`)**: Because the
  exponential tilt weight `exp (-1 / lam)` increases toward `1` as `lam` increases, the objective
  `lam ↦ fixedLambdaObj P lam a` is strictly decreasing on `(0, ∞)` whenever `0 < cdf P a < 1`
  (`strictAntiOn_fixedLambdaObj`), meaning larger `lam` corresponds to stronger KL regularization
  (smaller KL divergence) rather than weaker regularization. For continuous benchmark CDFs,
  `{lam : ℝ | 0 < lam ∧ 1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a} =
  Set.Ioo 0 critOutperfMultiplier` with `critOutperfMultiplier = 1 / (2 * Real.log 3)`
  (`setOf_pos_and_half_lt_iSup_fixedLambdaObj`), so outperformance occurs for
  `0 < lam < critOutperfMultiplier` (the supremum of admissible multipliers, whereas the infimum of
  that set is `0`). Consistently, in the Section 3 reverse-sensitivity dual, the set
  `{lam : ℝ | 0 < lam ∧ (⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag}` equals
  `Set.Ici (fixedLambdaStressMultiplier p_dag)` and attains its positive infimum at
  `fixedLambdaStressMultiplier p_dag` (`sInf_fixedLambdaObj_le_eq`).
* **Reverse sensitivity KL radius (Section 3, lines 403–406 of `arXiv:2509.01346v1`)**: Because
  `robustOutperfVal P 0 = 0` and `2 * robustOutperfVal P ε ^ 2 ≤ ε` for all `ε ≥ 0`
  (`two_mul_sq_robustOutperfVal_le`), the sublevel set `{ε > 0 | robustOutperfVal P ε ≤ p_dag}`
  contains `(0, p_dag ^ 2]` for every `p_dag > 0`, so its infimum is `0`. The non-trivial critical
  radius where `robustOutperfVal P ε` crosses `p_dag` is
  `klStressRadius P p_dag = sInf {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}`, which equals
  `sSup {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}` for continuous benchmark CDFs and
  `p_dag ∈ (0, 1)` (`klStressRadius_eq_sSup_le`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_01346

/-! ### Continuous CDF Range Helpers -/

/-- For any Borel measure `P` on `ℝ` with continuous `cdf P`, every intermediate level `y ∈ (0, 1)`
is attained at some real threshold `a ∈ ℝ`. -/
private theorem exists_cdf_eq_of_continuous {P : Measure ℝ}
    (hcont : Continuous (cdf P)) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃ a : ℝ, cdf P a = y := by
  obtain ⟨A, hA⟩ :=
    eventually_atBot.mp ((tendsto_cdf_atBot P).eventually (eventually_lt_nhds hy0))
  obtain ⟨B, hB⟩ :=
    eventually_atTop.mp ((tendsto_cdf_atTop P).eventually (eventually_gt_nhds hy1))
  have hAa : cdf P A < y := hA A le_rfl
  have hBb : y < cdf P B := hB B le_rfl
  have hAB : A ≤ B := le_of_not_gt fun hBA ↦ by linarith [(monotone_cdf P) hBA.le]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc hAB hcont.continuousOn ⟨hAa.le, hBb.le⟩
  exact ⟨a, ha⟩

/-! ### Bridging `klBall` Inner Minimization and Single-Variable Reduction -/

/-- Equivalence between the threshold lower bound `1 - exp (-ε) < cdf P a` and the relative-entropy
budget bound `ε < -log (1 - cdf P a)` when `cdf P a < 1`. -/
private theorem one_sub_exp_neg_lt_cdf_iff {P : Measure ℝ} {ε a : ℝ} (hcdf1 : cdf P a < 1) :
    1 - Real.exp (-ε) < cdf P a ↔ ε < -Real.log (1 - cdf P a) := by
  have h1p : 0 < 1 - cdf P a := sub_pos.2 hcdf1
  rw [sub_lt_comm, ← Real.log_lt_iff_lt_exp h1p, lt_neg]

/-- Equivalence between `cdf P a ≤ 1 - exp (-ε)` and `-log (1 - cdf P a) ≤ ε` when `cdf P a < 1`. -/
private theorem cdf_le_one_sub_exp_neg_iff {P : Measure ℝ} {ε a : ℝ} (hcdf1 : cdf P a < 1) :
    cdf P a ≤ 1 - Real.exp (-ε) ↔ -Real.log (1 - cdf P a) ≤ ε := by
  rw [← not_lt, one_sub_exp_neg_lt_cdf_iff hcdf1, not_lt]

/-- For `lam > 0`, if `(klDiv (tiltedMeasure P lam a) P).toReal ≤ ε`, then `tiltedMeasure P lam a`
belongs to `klBall P ε`. -/
theorem tiltedMeasure_mem_klBall_of_toReal_klDiv_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {lam a ε : ℝ} (hlam : 0 < lam) (hkl : (klDiv (tiltedMeasure P lam a) P).toReal ≤ ε) :
    tiltedMeasure P lam a ∈ klBall P ε := by
  rw [mem_klBall_iff]
  refine ⟨isProbabilityMeasure_tiltedMeasure P lam a, tiltedMeasure_absolutelyContinuous P lam a,
    ?_⟩
  rw [← ENNReal.ofReal_toReal (klDiv_tiltedMeasure_ne_top P hlam a)]
  exact ENNReal.ofReal_le_ofReal hkl

/-- Under `0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`, the exponentially tilted measure at
`optimalMultiplier P ε a` belongs to `klBall P ε`. -/
theorem tiltedMeasure_optimalMultiplier_mem_klBall {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    tiltedMeasure P (optimalMultiplier P ε a) a ∈ klBall P ε := by
  rw [mem_klBall_iff]
  exact ⟨isProbabilityMeasure_tiltedMeasure P (optimalMultiplier P ε a) a,
    tiltedMeasure_absolutelyContinuous P (optimalMultiplier P ε a) a,
    (klDiv_tiltedMeasure_optimalMultiplier hcdf0 hcdf1 hε0 hε1).le⟩

/-- `klBall` formulation of unique inner CDF minimization: when `0 < cdf P a < 1` and
`0 < ε < -log (1 - cdf P a)`, there is a unique `Q ∈ klBall P ε` minimizing `cdf Q a` over
`klBall P ε`, namely `tiltedMeasure P (optimalMultiplier P ε a) a`. -/
theorem existsUnique_mem_klBall_cdf_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    ∃! Q : Measure ℝ, Q ∈ klBall P ε ∧ ∀ R ∈ klBall P ε, cdf Q a ≤ cdf R a := by
  refine ⟨tiltedMeasure P (optimalMultiplier P ε a) a,
    ⟨tiltedMeasure_optimalMultiplier_mem_klBall hcdf0 hcdf1 hε0 hε1, ?_⟩, ?_⟩
  · intro R hR
    rw [mem_klBall_iff] at hR
    have : IsProbabilityMeasure R := hR.1
    exact cdf_tiltedMeasure_optimalMultiplier_le hcdf0 hcdf1 hε0 hε1 hR.2.2
  · rintro Q ⟨hQ, hQmin⟩
    have hmem_tilt := tiltedMeasure_optimalMultiplier_mem_klBall hcdf0 hcdf1 hε0 hε1
    have hle1 : cdf Q a ≤ cdf (tiltedMeasure P (optimalMultiplier P ε a) a) a :=
      hQmin _ hmem_tilt
    rw [mem_klBall_iff] at hQ
    have : IsProbabilityMeasure Q := hQ.1
    have hle2 : cdf (tiltedMeasure P (optimalMultiplier P ε a) a) a ≤ cdf Q a :=
      cdf_tiltedMeasure_optimalMultiplier_le hcdf0 hcdf1 hε0 hε1 hQ.2.2
    have heq_real :
        Q.real (Set.Iic a) = (tiltedMeasure P (optimalMultiplier P ε a) a).real (Set.Iic a) := by
      rw [← cdf_eq_real, ← cdf_eq_real]
      exact le_antisymm hle1 hle2
    have hkl_tilt := klDiv_tiltedMeasure_optimalMultiplier hcdf0 hcdf1 hε0 hε1
    exact (eq_tiltedMeasure_iff (optimalMultiplier_pos hcdf0 hcdf1 hε0 hε1)
      (hkl_tilt.symm ▸ hQ.2.2)).1 heq_real

/-- In the lower-tail regime `cdf P a ≤ 1 - exp (-ε)`, the conditional upper-tail probability
measure in `klBall P ε` puts zero mass on `(-∞, a]`, so the inner infimum of `cdf Q a` over
`klBall P ε` vanishes. -/
theorem sInf_cdf_klBall_of_le {P : Measure ℝ} [IsProbabilityMeasure P] {ε a : ℝ}
    (hcdf : cdf P a ≤ 1 - Real.exp (-ε)) :
    sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) = 0 := by
  have hexp : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hcdf1 : cdf P a < 1 := by linarith
  have hlog : -Real.log (1 - cdf P a) ≤ ε := (cdf_le_one_sub_exp_neg_iff hcdf1).1 hcdf
  obtain ⟨Q, hQprob, hQac, hQkl, hQ0⟩ :=
    exists_feasible_measureReal_Iic_eq_zero_of_neg_log_le hcdf1 hlog
  have hQmem : Q ∈ klBall P ε := by
    rw [mem_klBall_iff]
    exact ⟨hQprob, hQac, hQkl⟩
  have : IsProbabilityMeasure Q := hQprob
  refine le_antisymm ?_ ?_
  · calc sInf ((fun R : Measure ℝ ↦ cdf R a) '' klBall P ε)
        ≤ cdf Q a := csInf_le (bddBelow_image_cdf_klBall P ε a) ⟨Q, hQmem, rfl⟩
      _ = 0 := by rw [cdf_eq_real, hQ0]
  · refine le_csInf (nonempty_image_cdf_klBall P ε a) ?_
    rintro _ ⟨R, _, rfl⟩
    exact cdf_nonneg R a

/-- In the interior threshold regime `1 - exp (-ε) < cdf P a < 1` with `0 < ε`, the inner infimum
`sInf ((fun Q ↦ cdf Q a) '' klBall P ε)` equals
`cdf (tiltedMeasure P (optimalMultiplier P ε a) a) a`. -/
theorem sInf_cdf_klBall_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P] {ε a : ℝ}
    (hε0 : 0 < ε) (hcdf0 : 1 - Real.exp (-ε) < cdf P a) (hcdf1 : cdf P a < 1) :
    sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) =
      cdf (tiltedMeasure P (optimalMultiplier P ε a) a) a := by
  have hexp1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε0)
  have hp_pos : 0 < cdf P a := by linarith
  have hε1 : ε < -Real.log (1 - cdf P a) := (one_sub_exp_neg_lt_cdf_iff hcdf1).1 hcdf0
  refine le_antisymm ?_ ?_
  · exact csInf_le (bddBelow_image_cdf_klBall P ε a)
      ⟨tiltedMeasure P (optimalMultiplier P ε a) a,
        tiltedMeasure_optimalMultiplier_mem_klBall hp_pos hcdf1 hε0 hε1, rfl⟩
  · refine le_csInf (nonempty_image_cdf_klBall P ε a) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [mem_klBall_iff] at hQ
    have : IsProbabilityMeasure Q := hQ.1
    exact cdf_tiltedMeasure_optimalMultiplier_le hp_pos hcdf1 hε0 hε1 hQ.2.2

/-- In the interior threshold regime `1 - exp (-ε) < cdf P a < 1` with `0 < ε`, the inner optimal
CDF gap `cdf P a - sInf ((fun Q ↦ cdf Q a) '' klBall P ε)` equals
`fixedLambdaObj P (optimalMultiplier P ε a) a`. -/
theorem cdf_sub_sInf_klBall_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P] {ε a : ℝ}
    (hε0 : 0 < ε) (hcdf0 : 1 - Real.exp (-ε) < cdf P a) (hcdf1 : cdf P a < 1) :
    cdf P a - sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) =
      fixedLambdaObj P (optimalMultiplier P ε a) a := by
  rw [sInf_cdf_klBall_of_mem_Ioo hε0 hcdf0 hcdf1, fixedLambdaObj_def]

/-- When `cdf P a = 1`, absolute continuity forces `cdf Q a = 1` for every `Q ∈ klBall P ε`, so
`sInf ((fun Q ↦ cdf Q a) '' klBall P ε) = 1`. -/
theorem sInf_cdf_klBall_of_eq_one {P : Measure ℝ} [IsProbabilityMeasure P] {ε a : ℝ}
    (hcdf1 : cdf P a = 1) :
    sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) = 1 := by
  have hP_compl : P (Set.Iic a)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Iic, ← ofReal_cdf P a, hcdf1, ENNReal.ofReal_one]
  refine le_antisymm ?_ ?_
  · calc sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε)
        ≤ cdf P a := csInf_le (bddBelow_image_cdf_klBall P ε a) ⟨P, self_mem_klBall P, rfl⟩
      _ = 1 := hcdf1
  · refine le_csInf (nonempty_image_cdf_klBall P ε a) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    change 1 ≤ cdf Q a
    rw [mem_klBall_iff] at hQ
    have : IsProbabilityMeasure Q := hQ.1
    have hQ_compl : Q (Set.Iic a)ᶜ = 0 := hQ.2.1 hP_compl
    have hQ_Iic : Q (Set.Iic a) = 1 := (prob_compl_eq_zero_iff measurableSet_Iic).1 hQ_compl
    rw [cdf_eq_real, measureReal_def, hQ_Iic, ENNReal.toReal_one]

/-- Lower bound on the inner optimal CDF gap at `optimalMultiplier P ε a` from
`Z(lam, a) ≤ exp (-ε)`:
`cdf P a - 1 + (1 - cdf P a) * exp ε ≤ fixedLambdaObj P (optimalMultiplier P ε a) a`. -/
private theorem sub_one_add_mul_exp_le_fixedLambdaObj_optimalMultiplier {P : Measure ℝ}
    [IsProbabilityMeasure P] {ε a : ℝ} (hε0 : 0 < ε) (hcdf0 : 1 - Real.exp (-ε) < cdf P a)
    (hcdf1 : cdf P a < 1) :
    cdf P a - 1 + (1 - cdf P a) * Real.exp ε ≤ fixedLambdaObj P (optimalMultiplier P ε a) a := by
  have hexp1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε0)
  have hp_pos : 0 < cdf P a := by linarith
  have hε1 : ε < -Real.log (1 - cdf P a) := (one_sub_exp_neg_lt_cdf_iff hcdf1).1 hcdf0
  let lam := optimalMultiplier P ε a
  have hlam : 0 < lam := optimalMultiplier_pos hp_pos hcdf1 hε0 hε1
  have hZ_pos : 0 < tiltPartition P lam a := tiltPartition_pos hlam
  have hkl : -Real.log (tiltPartition P lam a) -
      (1 / lam) * cdf (tiltedMeasure P lam a) a = ε := by
    rw [← toReal_klDiv_tiltedMeasure P hlam a]
    exact toReal_klDiv_tiltedMeasure_optimalMultiplier hp_pos hcdf1 hε0 hε1
  have hterm_nonneg : 0 ≤ (1 / lam) * cdf (tiltedMeasure P lam a) a :=
    mul_nonneg (one_div_nonneg.2 hlam.le) (cdf_nonneg _ a)
  have hlog_le : Real.log (tiltPartition P lam a) ≤ -ε := by linarith
  have hZ_le : tiltPartition P lam a ≤ Real.exp (-ε) := by
    rw [← Real.exp_log hZ_pos]
    exact Real.exp_le_exp.2 hlog_le
  have h1q : 1 - cdf (tiltedMeasure P lam a) a = (1 - cdf P a) / tiltPartition P lam a := by
    have hZ_ne : tiltPartition P lam a ≠ 0 := hZ_pos.ne'
    rw [cdf_tiltedMeasure_self P hlam a, eq_div_iff hZ_ne, sub_mul, one_mul,
      div_mul_cancel₀ _ hZ_ne, tiltPartition_eq_add]
    ring
  have h1q_ge : (1 - cdf P a) * Real.exp ε ≤ 1 - cdf (tiltedMeasure P lam a) a := by
    rw [h1q, ← div_inv_eq_mul, ← Real.exp_neg]
    exact div_le_div_of_nonneg_left (sub_pos.2 hcdf1).le hZ_pos hZ_le
  rw [fixedLambdaObj_def]
  linarith

/-- For any probability measure `P` with continuous `cdf P` and any radius `ε ≥ 0`,
`1 - exp (-ε) ≤ robustOutperfVal P ε`. -/
theorem one_sub_exp_neg_le_robustOutperfVal {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - Real.exp (-ε) ≤ robustOutperfVal P ε := by
  rcases hε.eq_or_lt with rfl | hε0
  · simp [robustOutperfVal_zero]
  · have hexp0 : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hexp1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε0)
    obtain ⟨a₀, ha₀⟩ :=
      exists_cdf_eq_of_continuous hcont (sub_pos.2 hexp1) (by linarith : 1 - Real.exp (-ε) < 1)
    have hbnd :
        BddAbove (Set.range fun a : ℝ ↦
          cdf P a - sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨a, rfl⟩
      change cdf P a - sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) ≤ 1
      rw [← sSup_cdf_sub_klBall_eq_sub_sInf]
      refine csSup_le (nonempty_image_cdf_sub_klBall P ε a) ?_
      rintro _ ⟨Q, _, rfl⟩
      linarith [cdf_le_one P a, cdf_nonneg Q a]
    rw [robustOutperfVal_eq_iSup_cdf_sub_sInf_klBall]
    calc 1 - Real.exp (-ε)
        = cdf P a₀ - sInf ((fun Q : Measure ℝ ↦ cdf Q a₀) '' klBall P ε) := by
          rw [sInf_cdf_klBall_of_le ha₀.le, sub_zero, ha₀]
      _ ≤ ⨆ a : ℝ, (cdf P a - sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε)) :=
          le_ciSup hbnd a₀

/-- Single-variable reduction of `robustOutperfVal P ε`: when `cdf P` is continuous and `0 < ε`,
`V_ε(P)` equals the supremum of `fixedLambdaObj P (optimalMultiplier P ε a) a` over interior
thresholds `{a : ℝ // 1 - exp (-ε) < cdf P a ∧ cdf P a < 1}`. -/
theorem robustOutperfVal_eq_iSup_fixedLambdaObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {ε : ℝ} (hε0 : 0 < ε) :
    robustOutperfVal P ε =
      ⨆ a : {a : ℝ // 1 - Real.exp (-ε) < cdf P a ∧ cdf P a < 1},
        fixedLambdaObj P (optimalMultiplier P ε a.1) a.1 := by
  let S := {a : ℝ // 1 - Real.exp (-ε) < cdf P a ∧ cdf P a < 1}
  have hexp0 : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hexp1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε0)
  have hS_ne : Nonempty S := by
    obtain ⟨a₀, ha₀⟩ := exists_cdf_eq_of_continuous hcont
      (by linarith : 0 < 1 - Real.exp (-ε) / 2) (by linarith : 1 - Real.exp (-ε) / 2 < 1)
    exact ⟨⟨a₀, by linarith, by linarith⟩⟩
  have hS_bdd :
      BddAbove (Set.range fun a : S ↦ fixedLambdaObj P (optimalMultiplier P ε a.1) a.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    change fixedLambdaObj P (optimalMultiplier P ε a.1) a.1 ≤ 1
    rw [fixedLambdaObj_def]
    linarith [cdf_le_one P a.1, cdf_nonneg (tiltedMeasure P (optimalMultiplier P ε a.1) a.1) a.1]
  have hM_ge :
      1 - Real.exp (-ε) ≤
        ⨆ a : S, fixedLambdaObj P (optimalMultiplier P ε a.1) a.1 := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let η := min (Real.exp (-ε) / 2) (δ / (2 * Real.exp ε))
    have hη_pos : 0 < η :=
      lt_min (half_pos hexp0) (div_pos hδ (mul_pos zero_lt_two (Real.exp_pos ε)))
    have hη1 : η ≤ Real.exp (-ε) / 2 := min_le_left _ _
    have hη2 : η ≤ δ / (2 * Real.exp ε) := min_le_right _ _
    set p := 1 - Real.exp (-ε) + η with hp_def
    obtain ⟨a, ha⟩ := exists_cdf_eq_of_continuous hcont (by linarith : 0 < p) (by linarith : p < 1)
    have haS : 1 - Real.exp (-ε) < cdf P a ∧ cdf P a < 1 := ⟨by linarith, by linarith⟩
    have hlow := sub_one_add_mul_exp_le_fixedLambdaObj_optimalMultiplier hε0 haS.1 haS.2
    have hsup_le := le_ciSup hS_bdd ⟨a, haS⟩
    have hexp_mul : Real.exp (-ε) * Real.exp ε = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_id :
        p - 1 + (1 - p) * Real.exp ε = 1 - Real.exp (-ε) - η * (Real.exp ε - 1) := by
      rw [hp_def]
      calc (1 - Real.exp (-ε) + η) - 1 + (1 - (1 - Real.exp (-ε) + η)) * Real.exp ε
          = -Real.exp (-ε) + η + Real.exp (-ε) * Real.exp ε - η * Real.exp ε := by ring
        _ = 1 - Real.exp (-ε) - η * (Real.exp ε - 1) := by rw [hexp_mul]; ring
    have hη_mul : η * (Real.exp ε - 1) < δ := by
      have hexp_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε0
      calc η * (Real.exp ε - 1)
          ≤ η * Real.exp ε := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
        _ ≤ (δ / (2 * Real.exp ε)) * Real.exp ε :=
            mul_le_mul_of_nonneg_right hη2 (Real.exp_pos ε).le
        _ = δ / 2 := by field_simp [(Real.exp_pos ε).ne']
        _ < δ := half_lt_self hδ
    rw [ha, hprod_id] at hlow
    linarith
  rw [robustOutperfVal_eq_iSup_cdf_sub_sInf_klBall]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun a ↦ ?_
    rcases le_or_gt (cdf P a) (1 - Real.exp (-ε)) with hle | hgt
    · rw [sInf_cdf_klBall_of_le hle, sub_zero]
      exact hle.trans hM_ge
    · rcases (cdf_le_one P a).eq_or_lt with heq1 | hlt1
      · rw [sInf_cdf_klBall_of_eq_one heq1, heq1, sub_self]
        linarith
      · rw [cdf_sub_sInf_klBall_of_mem_Ioo hε0 hgt hlt1]
        exact le_ciSup hS_bdd ⟨a, hgt, hlt1⟩
  · refine ciSup_le fun a ↦ ?_
    have hbnd :
        BddAbove (Set.range fun x : ℝ ↦
          cdf P x - sInf ((fun Q : Measure ℝ ↦ cdf Q x) '' klBall P ε)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      change cdf P x - sInf ((fun Q : Measure ℝ ↦ cdf Q x) '' klBall P ε) ≤ 1
      rw [← sSup_cdf_sub_klBall_eq_sub_sInf]
      refine csSup_le (nonempty_image_cdf_sub_klBall P ε x) ?_
      rintro _ ⟨Q, _, rfl⟩
      linarith [cdf_le_one P x, cdf_nonneg Q x]
    rw [← cdf_sub_sInf_klBall_of_mem_Ioo hε0 a.2.1 a.2.2]
    exact le_ciSup hbnd a.1

/-- Set-supremum formulation of the single-variable reduction of `robustOutperfVal P ε` for
continuous benchmark CDFs and `0 < ε`. -/
theorem robustOutperfVal_eq_sSup_fixedLambdaObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {ε : ℝ} (hε0 : 0 < ε) :
    robustOutperfVal P ε =
      sSup {fixedLambdaObj P (optimalMultiplier P ε a) a |
        (a : ℝ) (_ : 1 - Real.exp (-ε) < cdf P a ∧ cdf P a < 1)} := by
  rw [robustOutperfVal_eq_iSup_fixedLambdaObj hcont hε0, iSup]
  congr 1
  ext y
  simp only [mem_range, Subtype.exists, mem_ofPred_eq]

/-! ### Profile `tiltProfile` and Optimal Threshold `a*` -/

/-- Rational profile `h_lam(x) = (1 - exp (-1 / lam)) * x * (1 - x) /
(1 - (1 - exp (-1 / lam)) * x)` representing `fixedLambdaObj P lam a` at `x = cdf P a`. -/
def tiltProfile (lam x : ℝ) : ℝ :=
  (1 - Real.exp (-1 / lam)) * x * (1 - x) / (1 - (1 - Real.exp (-1 / lam)) * x)

/-- Definitional unfolding of `tiltProfile`. -/
theorem tiltProfile_def (lam x : ℝ) :
    tiltProfile lam x =
      (1 - Real.exp (-1 / lam)) * x * (1 - x) / (1 - (1 - Real.exp (-1 / lam)) * x) := by
  rfl

/-- At `x = 0`, `tiltProfile lam 0 = 0`. -/
@[simp, grind =]
theorem tiltProfile_zero (lam : ℝ) : tiltProfile lam 0 = 0 := by
  rw [tiltProfile_def]
  simp

/-- At `x = 1`, `tiltProfile lam 1 = 0`. -/
@[simp, grind =]
theorem tiltProfile_one (lam : ℝ) : tiltProfile lam 1 = 0 := by
  rw [tiltProfile_def]
  simp

/-- For `lam > 0`, `fixedLambdaObj P lam a` factors as `tiltProfile lam (cdf P a)`. -/
theorem fixedLambdaObj_eq_tiltProfile (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    fixedLambdaObj P lam a = tiltProfile lam (cdf P a) := by
  rw [fixedLambdaObj_eq P hlam a, tiltProfile_def]
  congr 1 <;> ring

/-- Positivity of the denominator `1 - (1 - exp (-1 / lam)) * x` on `[0, 1]` for `lam > 0`. -/
private theorem one_sub_mul_pos_of_mem_Icc {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1) :
    0 < 1 - (1 - Real.exp (-1 / lam)) * x := by
  have hexp0 : 0 < Real.exp (-1 / lam) := Real.exp_pos (-1 / lam)
  have hexp1 : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hprod : 0 ≤ (1 - x) * (1 - Real.exp (-1 / lam)) :=
    mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hexp1.le)
  linarith

/-- Nonnegativity of `tiltProfile lam x` for `lam > 0` and `x ∈ [0, 1]`. -/
theorem tiltProfile_nonneg {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1) :
    0 ≤ tiltProfile lam x := by
  have hexp1 : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hden : 0 < 1 - (1 - Real.exp (-1 / lam)) * x := one_sub_mul_pos_of_mem_Icc hlam hx
  rw [tiltProfile_def]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.2 hexp1.le) hx.1) (sub_nonneg.2 hx.2)) hden.le

/-- Strict positivity of `tiltProfile lam x` for `lam > 0` and `x ∈ (0, 1)`. -/
theorem tiltProfile_pos {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Ioo 0 1) :
    0 < tiltProfile lam x := by
  have hexp1 : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hden : 0 < 1 - (1 - Real.exp (-1 / lam)) * x :=
    one_sub_mul_pos_of_mem_Icc hlam ⟨hx.1.le, hx.2.le⟩
  rw [tiltProfile_def]
  exact div_pos (mul_pos (mul_pos (sub_pos.2 hexp1) hx.1) (sub_pos.2 hx.2)) hden

/-- Continuity of `tiltProfile lam` on `[0, 1]` for `lam > 0`. -/
theorem continuousOn_tiltProfile {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (tiltProfile lam) (Set.Icc 0 1) := by
  rw [show tiltProfile lam = fun x ↦
    (1 - Real.exp (-1 / lam)) * x * (1 - x) / (1 - (1 - Real.exp (-1 / lam)) * x) from
      funext (tiltProfile_def lam)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x hx ↦ (one_sub_mul_pos_of_mem_Icc hlam hx).ne'

/-- Optimal cumulative probability level `x*(lam) = (1 + exp (-1 / (2 * lam)))⁻¹` maximizing
`tiltProfile lam` on `[0, 1]`. -/
def optCdfLevel (lam : ℝ) : ℝ :=
  (1 + Real.exp (-1 / (2 * lam)))⁻¹

/-- Definitional unfolding of `optCdfLevel`. -/
theorem optCdfLevel_def (lam : ℝ) :
    optCdfLevel lam = (1 + Real.exp (-1 / (2 * lam)))⁻¹ := by
  rfl

/-- For `lam > 0`, `optCdfLevel lam` lies strictly between `1 / 2` and `1`. -/
theorem optCdfLevel_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    optCdfLevel lam ∈ Set.Ioo (1 / 2) 1 := by
  have hr0 : 0 < Real.exp (-1 / (2 * lam)) := Real.exp_pos _
  have hr1 : Real.exp (-1 / (2 * lam)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))
  rw [optCdfLevel_def, Set.mem_Ioo, one_div]
  exact ⟨inv_strictAnti₀ (by linarith) (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- For `lam > 0`, `optCdfLevel lam ∈ [0, 1]`. -/
theorem optCdfLevel_mem_Icc {lam : ℝ} (hlam : 0 < lam) :
    optCdfLevel lam ∈ Set.Icc 0 1 := by
  have h := optCdfLevel_mem_Ioo hlam
  exact ⟨by linarith [h.1], h.2.le⟩

private lemma exp_neg_one_div_eq_sq (lam : ℝ) :
    Real.exp (-1 / lam) = Real.exp (-1 / (2 * lam)) ^ 2 := by
  rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 1
  ring

/-- Closed-form value of `tiltProfile lam` at `optCdfLevel lam`:
`tiltProfile lam (optCdfLevel lam) =
(1 - exp (-1 / (2 * lam))) / (1 + exp (-1 / (2 * lam)))`. -/
theorem tiltProfile_optCdfLevel (lam : ℝ) :
    tiltProfile lam (optCdfLevel lam) =
      (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))) := by
  let r := Real.exp (-1 / (2 * lam))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have h1r : 1 + r ≠ 0 := by linarith
  have h1 : (1 - r ^ 2) * (1 + r)⁻¹ = 1 - r := by
    calc (1 - r ^ 2) * (1 + r)⁻¹
        = (1 - r) * (1 + r) * (1 + r)⁻¹ := by ring
      _ = 1 - r := mul_inv_cancel_right₀ h1r (1 - r)
  have h2 : 1 - (1 + r)⁻¹ = r / (1 + r) := by
    rw [eq_div_iff h1r]
    calc (1 - (1 + r)⁻¹) * (1 + r)
        = 1 + r - (1 + r)⁻¹ * (1 + r) := by ring
      _ = r := by rw [inv_mul_cancel₀ h1r]; ring
  rw [tiltProfile_def, optCdfLevel_def, exp_neg_one_div_eq_sq lam]
  change (1 - r ^ 2) * (1 + r)⁻¹ * (1 - (1 + r)⁻¹) / (1 - (1 - r ^ 2) * (1 + r)⁻¹) =
    (1 - r) / (1 + r)
  rw [h1, h2]
  field_simp [h1r, hr_ne]
  ring

/-- Exact quadratic deficit identity for `tiltProfile lam` around `optCdfLevel lam` when `lam > 0`
and `x ∈ [0, 1]`:
`tiltProfile lam (optCdfLevel lam) - tiltProfile lam x =
(1 - r) * (1 - (1 + r) * x) ^ 2 / ((1 + r) * (1 - (1 - r ^ 2) * x))`
where `r = exp (-1 / (2 * lam))`. -/
theorem tiltProfile_optCdfLevel_sub_eq {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1) :
    tiltProfile lam (optCdfLevel lam) - tiltProfile lam x =
      (1 - Real.exp (-1 / (2 * lam))) * (1 - (1 + Real.exp (-1 / (2 * lam))) * x) ^ 2 /
        ((1 + Real.exp (-1 / (2 * lam))) *
          (1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * x)) := by
  let r := Real.exp (-1 / (2 * lam))
  have hr_pos : 0 < r := Real.exp_pos _
  have h1r : 1 + r ≠ 0 := by linarith
  have hden : 1 - (1 - r ^ 2) * x ≠ 0 := by
    rw [← exp_neg_one_div_eq_sq lam]
    exact (one_sub_mul_pos_of_mem_Icc hlam hx).ne'
  rw [tiltProfile_optCdfLevel lam, tiltProfile_def, exp_neg_one_div_eq_sq lam]
  change (1 - r) / (1 + r) - (1 - r ^ 2) * x * (1 - x) / (1 - (1 - r ^ 2) * x) =
    (1 - r) * (1 - (1 + r) * x) ^ 2 / ((1 + r) * (1 - (1 - r ^ 2) * x))
  field_simp [h1r, hden]
  ring

/-- For `lam > 0` and every `x ∈ [0, 1]`,
`tiltProfile lam x ≤ tiltProfile lam (optCdfLevel lam)`. -/
theorem tiltProfile_le_optCdfLevel {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1) :
    tiltProfile lam x ≤ tiltProfile lam (optCdfLevel lam) := by
  suffices 0 ≤ tiltProfile lam (optCdfLevel lam) - tiltProfile lam x by linarith
  rw [tiltProfile_optCdfLevel_sub_eq hlam hx]
  have hr0 : 0 < Real.exp (-1 / (2 * lam)) := Real.exp_pos _
  have hr1 : Real.exp (-1 / (2 * lam)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))
  have hden : 0 < 1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * x := by
    rw [← exp_neg_one_div_eq_sq lam]
    exact one_sub_mul_pos_of_mem_Icc hlam hx
  exact div_nonneg (mul_nonneg (sub_nonneg.2 hr1.le) (sq_nonneg _))
    (mul_pos (by linarith) hden).le

/-- Strict global optimality of `optCdfLevel lam` on `[0, 1]`: for `lam > 0`, `x ∈ [0, 1]`, and
`x ≠ optCdfLevel lam`, `tiltProfile lam x < tiltProfile lam (optCdfLevel lam)`. -/
theorem tiltProfile_lt_optCdfLevel {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1)
    (hne : x ≠ optCdfLevel lam) :
    tiltProfile lam x < tiltProfile lam (optCdfLevel lam) := by
  suffices 0 < tiltProfile lam (optCdfLevel lam) - tiltProfile lam x by linarith
  rw [tiltProfile_optCdfLevel_sub_eq hlam hx]
  let r := Real.exp (-1 / (2 * lam))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))
  have hsq : 0 < (1 - (1 + r) * x) ^ 2 := by
    refine sq_pos_of_ne_zero ?_
    intro h0
    apply hne
    rw [optCdfLevel_def]
    change x = (1 + r)⁻¹
    have h1r : 1 + r ≠ 0 := by linarith
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hden : 0 < 1 - (1 - r ^ 2) * x := by
    change 0 < 1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * x
    rw [← exp_neg_one_div_eq_sq lam]
    exact one_sub_mul_pos_of_mem_Icc hlam hx
  exact div_pos (mul_pos (sub_pos.2 hr1) hsq) (mul_pos (by linarith) hden)

/-- Derivative formula for `tiltProfile lam` at any `x ∈ [0, 1]` when `lam > 0`. -/
theorem hasDerivAt_tiltProfile {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1) :
    HasDerivAt (tiltProfile lam)
      ((1 - Real.exp (-1 / lam)) * (1 - 2 * x + (1 - Real.exp (-1 / lam)) * x ^ 2) /
        (1 - (1 - Real.exp (-1 / lam)) * x) ^ 2) x := by
  have hden : 1 - (1 - Real.exp (-1 / lam)) * x ≠ 0 := (one_sub_mul_pos_of_mem_Icc hlam hx).ne'
  have hfun : tiltProfile lam = fun u ↦
      (1 - Real.exp (-1 / lam)) * u * (1 - u) / (1 - (1 - Real.exp (-1 / lam)) * u) :=
    funext (tiltProfile_def lam)
  rw [hfun]
  set C := 1 - Real.exp (-1 / lam)
  have hdenC : 1 - C * x ≠ 0 := hden
  have hnum_d : HasDerivAt (fun u : ℝ ↦ C * u * (1 - u))
      ((C * 1) * (1 - x) + (C * x) * (-1)) x :=
    ((hasDerivAt_id x).const_mul C).mul ((hasDerivAt_id x).const_sub 1)
  have hden_d : HasDerivAt (fun u : ℝ ↦ 1 - C * u) (-(C * 1)) x :=
    ((hasDerivAt_id x).const_mul C).const_sub 1
  convert hnum_d.div hden_d hdenC using 1
  field_simp [hdenC]
  ring

/-- On `[0, 1]`, the derivative `deriv (tiltProfile lam) x` vanishes if and only if
`x = optCdfLevel lam` (`lam > 0`). -/
theorem deriv_tiltProfile_eq_zero_iff {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Icc 0 1) :
    deriv (tiltProfile lam) x = 0 ↔ x = optCdfLevel lam := by
  rw [(hasDerivAt_tiltProfile hlam hx).deriv]
  let r := Real.exp (-1 / (2 * lam))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))
  have hden : (1 - (1 - Real.exp (-1 / lam)) * x) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (one_sub_mul_pos_of_mem_Icc hlam hx).ne'
  have hC : 1 - Real.exp (-1 / lam) ≠ 0 := by
    rw [exp_neg_one_div_eq_sq lam]
    change 1 - r ^ 2 ≠ 0
    nlinarith
  have hfac :
      1 - 2 * x + (1 - Real.exp (-1 / lam)) * x ^ 2 =
        (1 - (1 + r) * x) * (1 - (1 - r) * x) := by
    rw [exp_neg_one_div_eq_sq lam]
    change 1 - 2 * x + (1 - r ^ 2) * x ^ 2 = (1 - (1 + r) * x) * (1 - (1 - r) * x)
    ring
  have hpos_fac : 1 - (1 - r) * x ≠ 0 := by
    have : (1 - r) * x ≤ 1 - r := mul_le_of_le_one_right (sub_pos.2 hr1).le hx.2
    linarith
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, or_iff_right hC, hfac, mul_eq_zero,
    or_iff_left hpos_fac, optCdfLevel_def]
  change 1 - (1 + r) * x = 0 ↔ x = (1 + r)⁻¹
  have h1r : 1 + r ≠ 0 := by linarith
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left (by linarith),
    fun h ↦ by rw [h, mul_inv_cancel₀ h1r, sub_self]⟩

private lemma tiltProfile_sub_tiltProfile_eq {lam x y : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    tiltProfile lam y - tiltProfile lam x =
      (1 - Real.exp (-1 / (2 * lam)) ^ 2) * (y - x) *
        ((1 - x) * (1 - y) - Real.exp (-1 / (2 * lam)) ^ 2 * x * y) /
        ((1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * y) *
          (1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * x)) := by
  let r := Real.exp (-1 / (2 * lam))
  have hdx : 1 - (1 - r ^ 2) * x ≠ 0 := by
    rw [← exp_neg_one_div_eq_sq lam]
    exact (one_sub_mul_pos_of_mem_Icc hlam hx).ne'
  have hdy : 1 - (1 - r ^ 2) * y ≠ 0 := by
    rw [← exp_neg_one_div_eq_sq lam]
    exact (one_sub_mul_pos_of_mem_Icc hlam hy).ne'
  rw [tiltProfile_def, tiltProfile_def, exp_neg_one_div_eq_sq lam]
  change (1 - r ^ 2) * y * (1 - y) / (1 - (1 - r ^ 2) * y) -
      (1 - r ^ 2) * x * (1 - x) / (1 - (1 - r ^ 2) * x) =
    (1 - r ^ 2) * (y - x) * ((1 - x) * (1 - y) - r ^ 2 * x * y) /
      ((1 - (1 - r ^ 2) * y) * (1 - (1 - r ^ 2) * x))
  field_simp [hdx, hdy]
  ring

/-- For `lam > 0`, `tiltProfile lam` is strictly increasing on `[0, optCdfLevel lam]`. -/
theorem strictMonoOn_tiltProfile {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (tiltProfile lam) (Set.Icc 0 (optCdfLevel lam)) := by
  intro x hx y hy hxy
  have hopt := optCdfLevel_mem_Ioo hlam
  have hx01 : x ∈ Set.Icc 0 1 := ⟨hx.1, hx.2.trans hopt.2.le⟩
  have hy01 : y ∈ Set.Icc 0 1 := ⟨hy.1, hy.2.trans hopt.2.le⟩
  suffices 0 < tiltProfile lam y - tiltProfile lam x by linarith
  rw [tiltProfile_sub_tiltProfile_eq hlam hx01 hy01]
  let r := Real.exp (-1 / (2 * lam))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))
  have h1r_pos : 0 < 1 + r := by linarith
  have hy_bound : (1 + r) * y ≤ 1 := by
    have hy_le : y ≤ 1 / (1 + r) := by
      simpa only [optCdfLevel_def, one_div] using hy.2
    exact (le_div_iff₀' h1r_pos).1 hy_le
  have hry : r * y ≤ 1 - y := by linarith
  have hrx : r * x < 1 - x := by
    have : r * x < r * y := mul_lt_mul_of_pos_left hxy hr0
    linarith
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hmul : (r * x) * (r * y) < (1 - x) * (1 - y) :=
    mul_lt_mul hrx hry (mul_pos hr0 hy_pos) (sub_nonneg.2 hx01.2)
  have hfac : 0 < (1 - x) * (1 - y) - r ^ 2 * x * y := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hdy : 0 < 1 - (1 - r ^ 2) * y := by
    change 0 < 1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * y
    rw [← exp_neg_one_div_eq_sq lam]
    exact one_sub_mul_pos_of_mem_Icc hlam hy01
  have hdx : 0 < 1 - (1 - r ^ 2) * x := by
    change 0 < 1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * x
    rw [← exp_neg_one_div_eq_sq lam]
    exact one_sub_mul_pos_of_mem_Icc hlam hx01
  exact div_pos (mul_pos (mul_pos h1r2 (sub_pos.2 hxy)) hfac) (mul_pos hdy hdx)

/-- For `lam > 0`, `tiltProfile lam` is strictly decreasing on `[optCdfLevel lam, 1]`. -/
theorem strictAntiOn_tiltProfile {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (tiltProfile lam) (Set.Icc (optCdfLevel lam) 1) := by
  intro x hx y hy hxy
  have hopt := optCdfLevel_mem_Ioo hlam
  have hx01 : x ∈ Set.Icc 0 1 := ⟨(by linarith [hopt.1] : 0 ≤ optCdfLevel lam).trans hx.1, hx.2⟩
  have hy01 : y ∈ Set.Icc 0 1 := ⟨(by linarith [hopt.1] : 0 ≤ optCdfLevel lam).trans hy.1, hy.2⟩
  suffices tiltProfile lam y - tiltProfile lam x < 0 by linarith
  rw [tiltProfile_sub_tiltProfile_eq hlam hx01 hy01]
  let r := Real.exp (-1 / (2 * lam))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))
  have h1r_pos : 0 < 1 + r := by linarith
  have hx_bound : 1 ≤ (1 + r) * x := by
    have hx_ge : 1 / (1 + r) ≤ x := by
      simpa only [optCdfLevel_def, one_div] using hx.1
    exact (div_le_iff₀' h1r_pos).1 hx_ge
  have hrx : 1 - x ≤ r * x := by linarith
  have hry : 1 - y < r * y := by
    have : r * x < r * y := mul_lt_mul_of_pos_left hxy hr0
    linarith
  have hx_lt1 : x < 1 := hxy.trans_le hy.2
  have hmul : (1 - y) * (1 - x) < (r * y) * (r * x) :=
    mul_lt_mul hry hrx (sub_pos.2 hx_lt1) (mul_nonneg hr0.le hy01.1)
  have hfac : (1 - x) * (1 - y) - r ^ 2 * x * y < 0 := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hdy : 0 < 1 - (1 - r ^ 2) * y := by
    change 0 < 1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * y
    rw [← exp_neg_one_div_eq_sq lam]
    exact one_sub_mul_pos_of_mem_Icc hlam hy01
  have hdx : 0 < 1 - (1 - r ^ 2) * x := by
    change 0 < 1 - (1 - Real.exp (-1 / (2 * lam)) ^ 2) * x
    rw [← exp_neg_one_div_eq_sq lam]
    exact one_sub_mul_pos_of_mem_Icc hlam hx01
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos h1r2 (sub_pos.2 hxy)) hfac) (mul_pos hdy hdx)

/-- For `lam > 0` and any probability measure `P`, `fixedLambdaObj P lam a` is nonnegative. -/
theorem fixedLambdaObj_nonneg (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ) :
    0 ≤ fixedLambdaObj P lam a := by
  rw [fixedLambdaObj_eq_tiltProfile P hlam a]
  exact tiltProfile_nonneg hlam ⟨cdf_nonneg P a, cdf_le_one P a⟩

/-- Universal upper bound on `fixedLambdaObj P lam a` for `lam > 0`:
`fixedLambdaObj P lam a ≤ (1 - exp (-1 / (2 * lam))) / (1 + exp (-1 / (2 * lam)))`. -/
theorem fixedLambdaObj_le_opt (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ) :
    fixedLambdaObj P lam a ≤
      (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))) := by
  rw [fixedLambdaObj_eq_tiltProfile P hlam a, ← tiltProfile_optCdfLevel lam]
  exact tiltProfile_le_optCdfLevel hlam ⟨cdf_nonneg P a, cdf_le_one P a⟩

/-- For `lam > 0`, `Set.range (fixedLambdaObj P lam)` is bounded above. -/
theorem bddAbove_range_fixedLambdaObj (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) :
    BddAbove (Set.range (fixedLambdaObj P lam)) := by
  refine ⟨(1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))), ?_⟩
  rintro _ ⟨a, rfl⟩
  exact fixedLambdaObj_le_opt P hlam a

/-- Existence of a threshold `a* ∈ ℝ` maximizing `fixedLambdaObj P lam` whenever `lam > 0` and
`closure (Set.range (cdf P)) ⊆ Set.range (cdf P) ∪ {0, 1}`. -/
theorem exists_isMaxOn_fixedLambdaObj_of_closure_range_subset {P : Measure ℝ}
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (hclosed : closure (Set.range (cdf P)) ⊆ Set.range (cdf P) ∪ {0, 1}) :
    ∃ a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  let K := closure (Set.range (cdf P))
  have hK_sub : K ⊆ Set.Icc 0 1 :=
    closure_minimal (range_subset_iff.2 fun a ↦ ⟨cdf_nonneg P a, cdf_le_one P a⟩) isClosed_Icc
  have hK_comp : IsCompact K := IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure hK_sub
  have hK_ne : K.Nonempty := ⟨cdf P 0, subset_closure ⟨0, rfl⟩⟩
  obtain ⟨x₀, hx₀K, hx₀max⟩ :=
    hK_comp.exists_isMaxOn hK_ne ((continuousOn_tiltProfile hlam).mono hK_sub)
  rcases hclosed hx₀K with ⟨a_star, rfl⟩ | hx₀_end
  · refine ⟨a_star, fun a ↦ ?_⟩
    rw [fixedLambdaObj_eq_tiltProfile P hlam a, fixedLambdaObj_eq_tiltProfile P hlam a_star]
    exact isMaxOn_iff.1 hx₀max (cdf P a) (subset_closure ⟨a, rfl⟩)
  · have hx₀_zero : tiltProfile lam x₀ = 0 := by
      rcases hx₀_end with rfl | rfl <;> simp
    refine ⟨0, fun a ↦ ?_⟩
    have ha_le : fixedLambdaObj P lam a ≤ 0 := by
      rw [fixedLambdaObj_eq_tiltProfile P hlam a, ← hx₀_zero]
      exact isMaxOn_iff.1 hx₀max (cdf P a) (subset_closure ⟨a, rfl⟩)
    exact ha_le.trans (fixedLambdaObj_nonneg P hlam 0)

/-- Existence of a threshold `a* ∈ ℝ` maximizing `fixedLambdaObj P lam` (`lam > 0`) for any
discrete benchmark distribution whose cumulative distribution function has finite range. -/
theorem exists_isMaxOn_fixedLambdaObj_of_finite_range {P : Measure ℝ} [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (hfin : (Set.range (cdf P)).Finite) :
    ∃ a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  refine exists_isMaxOn_fixedLambdaObj_of_closure_range_subset hlam ?_
  rw [hfin.isClosed.closure_eq]
  exact subset_union_left

/-- Existence and closed-form value of a maximizing threshold `a* ∈ ℝ` for `fixedLambdaObj P lam`
when `cdf P` is continuous and `lam > 0`: `cdf P a* = optCdfLevel lam` and
`fixedLambdaObj P lam a* = (1 - exp (-1 / (2 * lam))) / (1 + exp (-1 / (2 * lam)))`. -/
theorem exists_isMaxOn_fixedLambdaObj_of_continuous {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ a_star : ℝ, cdf P a_star = optCdfLevel lam ∧
      fixedLambdaObj P lam a_star =
        (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))) ∧
      ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  have hopt := optCdfLevel_mem_Ioo hlam
  obtain ⟨a_star, ha_star⟩ :=
    exists_cdf_eq_of_continuous hcont (by linarith [hopt.1]) hopt.2
  have hval :
      fixedLambdaObj P lam a_star =
        (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))) := by
    rw [fixedLambdaObj_eq_tiltProfile P hlam a_star, ha_star, tiltProfile_optCdfLevel lam]
  refine ⟨a_star, ha_star, hval, fun a ↦ ?_⟩
  rw [hval]
  exact fixedLambdaObj_le_opt P hlam a

/-- Closed-form supremum `⨆ a : ℝ, fixedLambdaObj P lam a` for continuous benchmark CDFs and
`lam > 0`. -/
theorem iSup_fixedLambdaObj_of_continuous {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {lam : ℝ} (hlam : 0 < lam) :
    (⨆ a : ℝ, fixedLambdaObj P lam a) =
      (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))) := by
  obtain ⟨a_star, _, hval, hmax⟩ := exists_isMaxOn_fixedLambdaObj_of_continuous hcont hlam
  refine le_antisymm (ciSup_le fun a ↦ fixedLambdaObj_le_opt P hlam a) ?_
  rw [← hval]
  exact le_ciSup (bddAbove_range_fixedLambdaObj P hlam) a_star

/-- Unconditional uniqueness of a maximizer of `fixedLambdaObj P lam` when `cdf P` is strictly
increasing and `lam > 0` (no continuity or surjectivity hypothesis on `cdf P` is needed). -/
theorem eq_of_isMaxOn_fixedLambdaObj_of_strictMono {P : Measure ℝ} [IsProbabilityMeasure P]
    (hmono : StrictMono (cdf P)) {lam a₁ a₂ : ℝ} (hlam : 0 < lam)
    (ha₁ : ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a₁)
    (ha₂ : ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a₂) :
    a₁ = a₂ := by
  have hlt_absurd : ∀ {u v : ℝ}, u < v →
      (∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam u) →
      (∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam v) → False := by
    intro u v huv hu hv
    set b := (u + v) / 2 with hb_def
    have hub : u < b := by linarith
    have hbv : b < v := by linarith
    have hfu_fb : cdf P u < cdf P b := hmono hub
    have hfb_fv : cdf P b < cdf P v := hmono hbv
    rcases le_or_gt (cdf P b) (optCdfLevel lam) with hble | hbgt
    · have hlt := strictMonoOn_tiltProfile hlam
        ⟨cdf_nonneg P u, hfu_fb.le.trans hble⟩ ⟨cdf_nonneg P b, hble⟩ hfu_fb
      rw [← fixedLambdaObj_eq_tiltProfile P hlam u, ← fixedLambdaObj_eq_tiltProfile P hlam b] at hlt
      exact hlt.not_ge (hu b)
    · have hlt := strictAntiOn_tiltProfile hlam
        ⟨hbgt.le, cdf_le_one P b⟩ ⟨hbgt.le.trans hfb_fv.le, cdf_le_one P v⟩ hfb_fv
      rw [← fixedLambdaObj_eq_tiltProfile P hlam v, ← fixedLambdaObj_eq_tiltProfile P hlam b] at hlt
      exact hlt.not_ge (hv b)
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exact False.elim (hlt_absurd hlt ha₁ ha₂)
  · exact heq
  · exact False.elim (hlt_absurd hgt ha₂ ha₁)

/-- Existence and uniqueness of the optimal threshold `a* ∈ ℝ` maximizing `fixedLambdaObj P lam`
when `cdf P` is continuous and strictly increasing and `lam > 0`. -/
theorem existsUnique_isMaxOn_fixedLambdaObj_of_continuous_of_strictMono {P : Measure ℝ}
    [IsProbabilityMeasure P] (hcont : Continuous (cdf P)) (hmono : StrictMono (cdf P))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  obtain ⟨a_star, _, _, hmax⟩ := exists_isMaxOn_fixedLambdaObj_of_continuous hcont hlam
  exact ⟨a_star, hmax, fun b hb ↦ eq_of_isMaxOn_fixedLambdaObj_of_strictMono hmono hlam hb hmax⟩

/-! ### Multiplier Calibration and Fixed-`λ` Reverse Sensitivity -/

/-- When `0 < cdf P a < 1`, the fixed-multiplier objective `lam ↦ fixedLambdaObj P lam a` is
strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_fixedLambdaObj {P : Measure ℝ} [IsProbabilityMeasure P] {a : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) :
    StrictAntiOn (fun lam : ℝ ↦ fixedLambdaObj P lam a) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have h1 : 0 < lam₁ := hlam₁
  have h2 : 0 < lam₂ := hlam₂
  have hexp_lt : Real.exp (-1 / lam₁) < Real.exp (-1 / lam₂) := by
    rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt h1 hlt
  have hZ₁ : 0 < tiltPartition P lam₁ a := tiltPartition_pos h1
  have hZ₂ : 0 < tiltPartition P lam₂ a := tiltPartition_pos h2
  change fixedLambdaObj P lam₂ a < fixedLambdaObj P lam₁ a
  suffices 0 < fixedLambdaObj P lam₁ a - fixedLambdaObj P lam₂ a by linarith
  have hdiff :
      fixedLambdaObj P lam₁ a - fixedLambdaObj P lam₂ a =
        cdf P a * (1 - cdf P a) * (Real.exp (-1 / lam₂) - Real.exp (-1 / lam₁)) /
          (tiltPartition P lam₁ a * tiltPartition P lam₂ a) := by
    rw [fixedLambdaObj_def, fixedLambdaObj_def, cdf_tiltedMeasure_self P h1 a,
      cdf_tiltedMeasure_self P h2 a]
    have hZ₁_ne : tiltPartition P lam₁ a ≠ 0 := hZ₁.ne'
    have hZ₂_ne : tiltPartition P lam₂ a ≠ 0 := hZ₂.ne'
    rw [eq_div_iff (mul_ne_zero hZ₁_ne hZ₂_ne)]
    calc (cdf P a - Real.exp (-1 / lam₁) * cdf P a / tiltPartition P lam₁ a -
            (cdf P a - Real.exp (-1 / lam₂) * cdf P a / tiltPartition P lam₂ a)) *
            (tiltPartition P lam₁ a * tiltPartition P lam₂ a)
        = (Real.exp (-1 / lam₂) * cdf P a / tiltPartition P lam₂ a) *
            tiltPartition P lam₂ a * tiltPartition P lam₁ a -
          (Real.exp (-1 / lam₁) * cdf P a / tiltPartition P lam₁ a) *
            tiltPartition P lam₁ a * tiltPartition P lam₂ a := by ring
      _ = Real.exp (-1 / lam₂) * cdf P a * tiltPartition P lam₁ a -
          Real.exp (-1 / lam₁) * cdf P a * tiltPartition P lam₂ a := by
            rw [div_mul_cancel₀ _ hZ₂_ne, div_mul_cancel₀ _ hZ₁_ne]
      _ = cdf P a * (1 - cdf P a) * (Real.exp (-1 / lam₂) - Real.exp (-1 / lam₁)) := by
            rw [tiltPartition_eq_add P lam₁ a, tiltPartition_eq_add P lam₂ a]
            ring
  rw [hdiff]
  exact div_pos
    (mul_pos (mul_pos hcdf0 (sub_pos.2 hcdf1)) (sub_pos.2 hexp_lt))
    (mul_pos hZ₁ hZ₂)

/-- Critical fixed-multiplier stress value `1 / (2 * log ((1 + p_dag) / (1 - p_dag)))` at target
outperformance level `p_dag`. -/
def fixedLambdaStressMultiplier (p_dag : ℝ) : ℝ :=
  1 / (2 * Real.log ((1 + p_dag) / (1 - p_dag)))

/-- Definitional unfolding of `fixedLambdaStressMultiplier`. -/
theorem fixedLambdaStressMultiplier_def (p_dag : ℝ) :
    fixedLambdaStressMultiplier p_dag =
      1 / (2 * Real.log ((1 + p_dag) / (1 - p_dag))) := by
  rfl

/-- Critical outperformance multiplier `λ_crit = 1 / (2 * log 3)` corresponding to the benchmark
outperformance threshold `p_dag = 1 / 2`. -/
def critOutperfMultiplier : ℝ :=
  1 / (2 * Real.log 3)

/-- Definitional unfolding of `critOutperfMultiplier`. -/
theorem critOutperfMultiplier_def :
    critOutperfMultiplier = 1 / (2 * Real.log 3) := by
  rfl

/-- `critOutperfMultiplier` is strictly positive. -/
theorem critOutperfMultiplier_pos : 0 < critOutperfMultiplier := by
  rw [critOutperfMultiplier_def]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

/-- At `2⁻¹`, `fixedLambdaStressMultiplier 2⁻¹` equals `critOutperfMultiplier`. -/
@[simp, grind =]
theorem fixedLambdaStressMultiplier_inv_two :
    fixedLambdaStressMultiplier 2⁻¹ = critOutperfMultiplier := by
  rw [fixedLambdaStressMultiplier_def, critOutperfMultiplier_def]
  norm_num

/-- At `p_dag = 1 / 2`, `fixedLambdaStressMultiplier (1 / 2)` equals `critOutperfMultiplier`. -/
theorem fixedLambdaStressMultiplier_half :
    fixedLambdaStressMultiplier (1 / 2) = critOutperfMultiplier := by
  rw [one_div, fixedLambdaStressMultiplier_inv_two]

/-- For any target level `p_dag ∈ (0, 1)`, `fixedLambdaStressMultiplier p_dag > 0`. -/
theorem fixedLambdaStressMultiplier_pos {p_dag : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1) :
    0 < fixedLambdaStressMultiplier p_dag := by
  have hratio : 1 < (1 + p_dag) / (1 - p_dag) :=
    (one_lt_div (sub_pos.2 hp1)).2 (by linarith)
  have hlog : 0 < Real.log ((1 + p_dag) / (1 - p_dag)) := Real.log_pos hratio
  rw [fixedLambdaStressMultiplier_def]
  positivity

private lemma lt_opt_val_iff_lt_fixedLambdaStressMultiplier {p_dag lam : ℝ}
    (hp0 : 0 < p_dag) (hp1 : p_dag < 1) (hlam : 0 < lam) :
    p_dag < (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam))) ↔
      lam < fixedLambdaStressMultiplier p_dag := by
  let r := Real.exp (-1 / (2 * lam))
  have hr0 : 0 < r := Real.exp_pos _
  have h1r : 0 < 1 + r := by linarith
  have h1p_pos : 0 < 1 + p_dag := by linarith
  have h1p_sub : 0 < 1 - p_dag := sub_pos.2 hp1
  have hratio_gt1 : 1 < (1 + p_dag) / (1 - p_dag) := (one_lt_div h1p_sub).2 (by linarith)
  have hlog_pos : 0 < Real.log ((1 + p_dag) / (1 - p_dag)) := Real.log_pos hratio_gt1
  have h1 : p_dag < (1 - r) / (1 + r) ↔ r < (1 - p_dag) / (1 + p_dag) := by
    rw [lt_div_iff₀ h1r, lt_div_iff₀ h1p_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hexp_eq :
      (1 - p_dag) / (1 + p_dag) = Real.exp (-Real.log ((1 + p_dag) / (1 - p_dag))) := by
    rw [Real.exp_neg, Real.exp_log (div_pos h1p_pos h1p_sub), inv_div]
  change p_dag < (1 - r) / (1 + r) ↔ lam < fixedLambdaStressMultiplier p_dag
  rw [h1, hexp_eq, show r = Real.exp (-1 / (2 * lam)) from rfl, Real.exp_lt_exp,
    neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity : 0 < 2 * lam),
    fixedLambdaStressMultiplier_def, lt_div_iff₀ (mul_pos zero_lt_two hlog_pos)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For continuous `cdf P`, `p_dag ∈ (0, 1)`, and `lam > 0`,
`p_dag < ⨆ a : ℝ, fixedLambdaObj P lam a` holds if and only if
`lam < fixedLambdaStressMultiplier p_dag`. -/
theorem lt_iSup_fixedLambdaObj_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag lam : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1)
    (hlam : 0 < lam) :
    p_dag < (⨆ a : ℝ, fixedLambdaObj P lam a) ↔ lam < fixedLambdaStressMultiplier p_dag := by
  rw [iSup_fixedLambdaObj_of_continuous hcont hlam]
  exact lt_opt_val_iff_lt_fixedLambdaStressMultiplier hp0 hp1 hlam

/-- For continuous `cdf P`, `p_dag ∈ (0, 1)`, and `lam > 0`, some threshold `a ∈ ℝ` achieves
`p_dag < fixedLambdaObj P lam a` if and only if `lam < fixedLambdaStressMultiplier p_dag`. -/
theorem exists_lt_fixedLambdaObj_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag lam : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1)
    (hlam : 0 < lam) :
    (∃ a : ℝ, p_dag < fixedLambdaObj P lam a) ↔ lam < fixedLambdaStressMultiplier p_dag := by
  rw [← lt_ciSup_iff (bddAbove_range_fixedLambdaObj P hlam),
    lt_iSup_fixedLambdaObj_iff hcont hp0 hp1 hlam]

/-- For continuous `cdf P`, `p_dag ∈ (0, 1)`, and `lam > 0`,
`(⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag` holds if and only if
`fixedLambdaStressMultiplier p_dag ≤ lam`. -/
theorem iSup_fixedLambdaObj_le_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag lam : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1)
    (hlam : 0 < lam) :
    (⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag ↔ fixedLambdaStressMultiplier p_dag ≤ lam := by
  rw [← not_lt, lt_iSup_fixedLambdaObj_iff hcont hp0 hp1 hlam, not_lt]

/-- Specialization to the stochastic outperformance level `1 / 2`: for continuous `cdf P` and
`lam > 0`, `(∃ a : ℝ, 1 / 2 < fixedLambdaObj P lam a) ↔ lam < critOutperfMultiplier`. -/
theorem exists_half_lt_fixedLambdaObj_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {lam : ℝ} (hlam : 0 < lam) :
    (∃ a : ℝ, 1 / 2 < fixedLambdaObj P lam a) ↔ lam < critOutperfMultiplier := by
  rw [exists_lt_fixedLambdaObj_iff hcont (by norm_num) (by norm_num) hlam,
    fixedLambdaStressMultiplier_half]

/-- Specialization to `1 / 2` in supremum form: for continuous `cdf P` and `lam > 0`,
`1 / 2 < (⨆ a : ℝ, fixedLambdaObj P lam a) ↔ lam < critOutperfMultiplier`. -/
theorem half_lt_iSup_fixedLambdaObj_iff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {lam : ℝ} (hlam : 0 < lam) :
    1 / 2 < (⨆ a : ℝ, fixedLambdaObj P lam a) ↔ lam < critOutperfMultiplier := by
  rw [lt_iSup_fixedLambdaObj_iff hcont (by norm_num) (by norm_num) hlam,
    fixedLambdaStressMultiplier_half]

/-- For continuous `cdf P`, the set of positive multipliers achieving outperformance
`1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a` equals `Set.Ioo 0 critOutperfMultiplier`. -/
theorem setOf_pos_and_half_lt_iSup_fixedLambdaObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) :
    {lam : ℝ | 0 < lam ∧ 1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a} =
      Set.Ioo 0 critOutperfMultiplier := by
  ext lam
  simp only [mem_ofPred_eq, mem_Ioo]
  exact ⟨fun ⟨hlam, hgt⟩ ↦ ⟨hlam, (half_lt_iSup_fixedLambdaObj_iff hcont hlam).1 hgt⟩,
    fun ⟨hlam, hlt⟩ ↦ ⟨hlam, (half_lt_iSup_fixedLambdaObj_iff hcont hlam).2 hlt⟩⟩

/-- Fixed-`λ` reverse sensitivity: for continuous `cdf P` and `p_dag ∈ (0, 1)`, the set of positive
multipliers satisfying `(⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag` equals
`Set.Ici (fixedLambdaStressMultiplier p_dag)`. -/
theorem setOf_pos_and_iSup_fixedLambdaObj_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1) :
    {lam : ℝ | 0 < lam ∧ (⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag} =
      Set.Ici (fixedLambdaStressMultiplier p_dag) := by
  ext lam
  simp only [mem_ofPred_eq, mem_Ici]
  refine ⟨fun ⟨hlam, hle⟩ ↦ (iSup_fixedLambdaObj_le_iff hcont hp0 hp1 hlam).1 hle, fun hge ↦ ?_⟩
  have hlam : 0 < lam := (fixedLambdaStressMultiplier_pos hp0 hp1).trans_le hge
  exact ⟨hlam, (iSup_fixedLambdaObj_le_iff hcont hp0 hp1 hlam).2 hge⟩

/-- Fixed-`λ` reverse sensitivity critical multiplier: for continuous `cdf P` and `p_dag ∈ (0, 1)`,
the smallest `lam > 0` with `(⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag` equals
`fixedLambdaStressMultiplier p_dag`. -/
theorem sInf_fixedLambdaObj_le_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1) :
    sInf {lam : ℝ | 0 < lam ∧ (⨆ a : ℝ, fixedLambdaObj P lam a) ≤ p_dag} =
      fixedLambdaStressMultiplier p_dag := by
  rw [setOf_pos_and_iSup_fixedLambdaObj_le hcont hp0 hp1, csInf_Ici]

/-! ### Kullback-Leibler Radius Reverse Sensitivity -/

/-- Pinsker upper bound on `robustOutperfVal P ε`: for any probability measure `P` on `ℝ` and
`0 ≤ ε`, `2 * robustOutperfVal P ε ^ 2 ≤ ε`. -/
theorem two_mul_sq_robustOutperfVal_le (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ}
    (hε : 0 ≤ ε) :
    2 * robustOutperfVal P ε ^ 2 ≤ ε := by
  have hbound : robustOutperfVal P ε ≤ Real.sqrt (ε / 2) := by
    rw [robustOutperfVal_eq_iSup_klBall_iSup_cdf_sub]
    have : Nonempty (klBall P ε) := (klBall_nonempty P ε).to_subtype
    refine ciSup_le fun Q ↦ ciSup_le fun a ↦ ?_
    have hQmem := Q.2
    rw [mem_klBall_iff] at hQmem
    have : IsProbabilityMeasure Q.1 := hQmem.1
    have hpin : ENNReal.ofReal (2 * (Q.1.real (Set.Iic a) - P.real (Set.Iic a)) ^ 2) ≤
        ENNReal.ofReal ε :=
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv
        (μ := Q.1) (ν := P) (s := Set.Iic a) measurableSet_Iic).trans hQmem.2.2
    have hreal : 2 * (cdf P a - cdf Q.1 a) ^ 2 ≤ ε := by
      have hle := (ENNReal.ofReal_le_ofReal_iff hε).1 hpin
      rw [cdf_eq_real, cdf_eq_real]
      linarith [show (Q.1.real (Set.Iic a) - P.real (Set.Iic a)) ^ 2 =
        (P.real (Set.Iic a) - Q.1.real (Set.Iic a)) ^ 2 by ring]
    have hsq : (cdf P a - cdf Q.1 a) ^ 2 ≤ ε / 2 := by linarith
    exact (le_abs_self _).trans ((Real.abs_le_sqrt hsq))
  have hsq : robustOutperfVal P ε ^ 2 ≤ Real.sqrt (ε / 2) ^ 2 :=
    pow_le_pow_left₀ (robustOutperfVal_nonneg P ε) hbound 2
  rw [Real.sq_sqrt (div_nonneg hε zero_le_two)] at hsq
  linarith

/-- Critical Kullback-Leibler stress radius
`klStressRadius P p_dag = sInf {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}` at target
outperformance level `p_dag`. -/
def klStressRadius (P : Measure ℝ) (p_dag : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}

/-- Definitional unfolding of `klStressRadius`. -/
theorem klStressRadius_def (P : Measure ℝ) (p_dag : ℝ) :
    klStressRadius P p_dag = sInf {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε} := by
  rfl

/-- The superlevel radius set `{ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}` is bounded below
by `0`. -/
theorem bddBelow_klStressRadius_set (P : Measure ℝ) (p_dag : ℝ) :
    BddBelow {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε} :=
  ⟨0, fun _ hε ↦ hε.1.le⟩

/-- For continuous `cdf P` and `p_dag < 1`, `{ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}` is
nonempty. -/
theorem nonempty_klStressRadius_set {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp1 : p_dag < 1) :
    {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}.Nonempty := by
  let q := max (1 / 2) ((p_dag + 1) / 2)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hq1 : q < 1 := max_lt (by norm_num) (by linarith)
  have hpq : p_dag < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let ε := -Real.log (1 - q)
  have hε0 : 0 < ε := neg_pos.2 (Real.log_neg (sub_pos.2 hq1) (by linarith))
  have hexp : 1 - Real.exp (-ε) = q := by
    change 1 - Real.exp (-(-Real.log (1 - q))) = q
    rw [neg_neg, Real.exp_log (sub_pos.2 hq1)]
    ring
  refine ⟨ε, hε0, ?_⟩
  calc p_dag
      < q := hpq
    _ = 1 - Real.exp (-ε) := hexp.symm
    _ ≤ robustOutperfVal P ε := one_sub_exp_neg_le_robustOutperfVal hcont hε0.le

/-- Pinsker lower bound on `klStressRadius`: for continuous `cdf P` and `p_dag ∈ [0, 1)`,
`2 * p_dag ^ 2 ≤ klStressRadius P p_dag`. -/
theorem two_mul_sq_le_klStressRadius {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp0 : 0 ≤ p_dag) (hp1 : p_dag < 1) :
    2 * p_dag ^ 2 ≤ klStressRadius P p_dag := by
  rw [klStressRadius_def]
  refine le_csInf (nonempty_klStressRadius_set hcont hp1) fun ε ⟨hε0, hp_lt⟩ ↦ ?_
  have hsq : p_dag ^ 2 ≤ robustOutperfVal P ε ^ 2 := pow_le_pow_left₀ hp0 hp_lt.le 2
  linarith [two_mul_sq_robustOutperfVal_le P hε0.le]

/-- Conditional-tail upper bound on `klStressRadius`: for continuous `cdf P` and `p_dag ∈ [0, 1)`,
`klStressRadius P p_dag ≤ -log (1 - p_dag)`. -/
theorem klStressRadius_le_neg_log {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp0 : 0 ≤ p_dag) (hp1 : p_dag < 1) :
    klStressRadius P p_dag ≤ -Real.log (1 - p_dag) := by
  have hseq : ∀ n : ℕ,
      klStressRadius P p_dag ≤ -Real.log ((1 - p_dag) - (1 - p_dag) / (n + 2 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < n + 2 := by positivity
    set q := p_dag + (1 - p_dag) / (n + 2 : ℝ) with hq_def
    have hdiv_pos : 0 < (1 - p_dag) / (n + 2 : ℝ) := div_pos (sub_pos.2 hp1) hn_pos
    have hdiv_lt : (1 - p_dag) / (n + 2 : ℝ) < 1 - p_dag :=
      div_lt_self (sub_pos.2 hp1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpq : p_dag < q := by linarith
    have hq0 : 0 < q := lt_of_le_of_lt hp0 hpq
    have hq1 : q < 1 := by linarith
    set ε := -Real.log (1 - q)
    have hε0 : 0 < ε := neg_pos.2 (Real.log_neg (sub_pos.2 hq1) (by linarith))
    have hexp : 1 - Real.exp (-ε) = q := by
      change 1 - Real.exp (-(-Real.log (1 - q))) = q
      rw [neg_neg, Real.exp_log (sub_pos.2 hq1)]
      ring
    have hmem : ε ∈ {r : ℝ | 0 < r ∧ p_dag < robustOutperfVal P r} :=
      ⟨hε0, hpq.trans_le (hexp ▸ one_sub_exp_neg_le_robustOutperfVal hcont hε0.le)⟩
    have hle := csInf_le (bddBelow_klStressRadius_set P p_dag) hmem
    have h1q : 1 - q = (1 - p_dag) - (1 - p_dag) / (n + 2 : ℝ) := by rw [hq_def]; ring
    change klStressRadius P p_dag ≤ -Real.log ((1 - p_dag) - (1 - p_dag) / (n + 2 : ℝ))
    rw [klStressRadius_def, ← h1q]
    exact hle
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 - p_dag) / (n + 2 : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_arg :
      Tendsto (fun n : ℕ ↦ (1 - p_dag) - (1 - p_dag) / (n + 2 : ℝ)) atTop (𝓝 (1 - p_dag)) := by
    simpa using tendsto_const_nhds.sub htend_inv
  have htend_log :
      Tendsto (fun n : ℕ ↦ -Real.log ((1 - p_dag) - (1 - p_dag) / (n + 2 : ℝ))) atTop
        (𝓝 (-Real.log (1 - p_dag))) :=
    ((Real.continuousAt_log (sub_pos.2 hp1).ne').tendsto.comp htend_arg).neg
  exact ge_of_tendsto htend_log (Eventually.of_forall hseq)

/-- Monotonicity equivalence between the superlevel infimum `klStressRadius P p_dag` and the
sublevel supremum `sSup {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}` for continuous `cdf P` and
`p_dag ∈ (0, 1)`. -/
theorem klStressRadius_eq_sSup_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp0 : 0 < p_dag) (hp1 : p_dag < 1) :
    klStressRadius P p_dag = sSup {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag} := by
  let A := {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}
  let B := {ε : ℝ | 0 < ε ∧ p_dag < robustOutperfVal P ε}
  have hA_ne : A.Nonempty := by
    refine ⟨p_dag ^ 2, sq_pos_of_pos hp0, ?_⟩
    have h2 := two_mul_sq_robustOutperfVal_le P (sq_nonneg p_dag)
    have hsq : robustOutperfVal P (p_dag ^ 2) ^ 2 ≤ p_dag ^ 2 := by
      linarith [sq_nonneg (robustOutperfVal P (p_dag ^ 2))]
    exact (abs_le_of_sq_le_sq' hsq hp0.le).2
  have hB_ne : B.Nonempty := nonempty_klStressRadius_set hcont hp1
  have hab : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    intro a ha b hb
    refine le_of_not_gt fun hba ↦ ?_
    exact (hb.2.trans_le (robustOutperfVal_mono P hba.le)).not_ge ha.2
  have ⟨b₀, hb₀⟩ := hB_ne
  have hA_bdd : BddAbove A := ⟨b₀, fun a ha ↦ hab a ha b₀ hb₀⟩
  rw [klStressRadius_def]
  change sInf B = sSup A
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hlt ↦ ?_
    set m := (sSup A + sInf B) / 2 with hm_def
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have ha₀_le : a₀ ≤ sSup A := le_csSup hA_bdd ha₀
    have hm_pos : 0 < m := by linarith [ha₀.1]
    have hm_gt : sSup A < m := by linarith
    have hm_lt : m < sInf B := by linarith
    rcases le_or_gt (robustOutperfVal P m) p_dag with hmle | hmgt
    · exact hm_gt.not_ge (le_csSup hA_bdd ⟨hm_pos, hmle⟩)
    · exact hm_lt.not_ge (csInf_le (bddBelow_klStressRadius_set P p_dag) ⟨hm_pos, hmgt⟩)
  · exact csSup_le hA_ne fun a ha ↦ le_csInf hB_ne fun b hb ↦ hab a ha b hb

/-- Sandwich bounds on `klStressRadius P p_dag` in the paper's reverse-sensitivity regime
`p_dag ∈ (1 / 2, 1)`: `1 / 2 < 2 * p_dag ^ 2 ≤ klStressRadius P p_dag ≤ -log (1 - p_dag)`. -/
theorem klStressRadius_bounds_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P]
    (hcont : Continuous (cdf P)) {p_dag : ℝ} (hp : p_dag ∈ Set.Ioo (1 / 2) 1) :
    1 / 2 < 2 * p_dag ^ 2 ∧ 2 * p_dag ^ 2 ≤ klStressRadius P p_dag ∧
      klStressRadius P p_dag ≤ -Real.log (1 - p_dag) :=
  ⟨by nlinarith [hp.1], two_mul_sq_le_klStressRadius hcont (by linarith [hp.1]) hp.2,
    klStressRadius_le_neg_log hcont (by linarith [hp.1]) hp.2⟩

/-! ### Standard Gaussian Joint Intended-Domain Benchmark -/

/-- Joint intended-domain benchmark on the standard Gaussian law `gaussianReal 0 1` at fixed
multiplier `lam = 1 / 4`:
1. `cdf (gaussianReal 0 1)` is continuous and strictly increasing,
2. `0 < 1 / 4 < critOutperfMultiplier`,
3. `fixedLambdaObj (gaussianReal 0 1) (1 / 4)` has a unique maximizer `a* > 0`,
4. at `a*`, `1 / 2 < fixedLambdaObj (gaussianReal 0 1) (1 / 4) a*`, the tilted measure strictly
   differs from `gaussianReal 0 1` and first-order stochastically dominates it, and the induced
   relative-entropy radius `ε = (klDiv (tiltedMeasure P (1 / 4) a*) P).toReal > 0` satisfies
   `IsRobustlyOutperforming (gaussianReal 0 1) ε`. -/
theorem gaussianReal_zero_one_benchmark :
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let lam : ℝ := 1 / 4
    IsProbabilityMeasure P ∧ Continuous (cdf P) ∧ StrictMono (cdf P) ∧
      0 < lam ∧ lam < critOutperfMultiplier ∧
      (∃! a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star) ∧
      ∃ a_star : ℝ,
        (∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star) ∧
        0 < a_star ∧
        cdf P a_star = optCdfLevel lam ∧
        1 / 2 < fixedLambdaObj P lam a_star ∧
        tiltedMeasure P lam a_star ≠ P ∧
        IsStochasticallyDominated P (tiltedMeasure P lam a_star) ∧
        0 < (klDiv (tiltedMeasure P lam a_star) P).toReal ∧
        IsRobustlyOutperforming P (klDiv (tiltedMeasure P lam a_star) P).toReal := by
  intro P lam
  have hPprob : IsProbabilityMeasure P := inferInstance
  have hcont : Continuous (cdf P) :=
    continuous_iff_continuousAt.2 fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hmono : StrictMono (cdf P) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hlam : 0 < lam := by norm_num [lam]
  have hlog3_lt2 : Real.log 3 < 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ)
          = 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ zero_le_two he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlam_crit : lam < critOutperfMultiplier := by
    rw [critOutperfMultiplier_def]
    change (1 / 4 : ℝ) < 1 / (2 * Real.log 3)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hex_uniq := existsUnique_isMaxOn_fixedLambdaObj_of_continuous_of_strictMono hcont hmono hlam
  obtain ⟨a_star, hcdf_eq, hval_eq, hmax⟩ := exists_isMaxOn_fixedLambdaObj_of_continuous hcont hlam
  have ha_star_pos : 0 < a_star := by
    have hcdf0 : cdf P 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    have hlt_cdf : cdf P 0 < cdf P a_star := by
      rw [hcdf0, hcdf_eq]
      exact (optCdfLevel_mem_Ioo hlam).1
    exact lt_of_not_ge fun hle ↦ ((monotone_cdf P) hle).not_gt hlt_cdf
  have hhalf_lt : 1 / 2 < fixedLambdaObj P lam a_star := by
    rw [hval_eq, ← iSup_fixedLambdaObj_of_continuous hcont hlam]
    exact (half_lt_iSup_fixedLambdaObj_iff hcont hlam).2 hlam_crit
  have hcdf_pos : 0 < cdf P a_star :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero a_star
  have hcdf_lt1 : cdf P a_star < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero a_star
  have hkl_pos : 0 < (klDiv (tiltedMeasure P lam a_star) P).toReal :=
    toReal_klDiv_tiltedMeasure_pos hcdf_pos hcdf_lt1 hlam
  have hne_P : tiltedMeasure P lam a_star ≠ P := by
    intro heq
    rw [heq, klDiv_self, ENNReal.toReal_zero] at hkl_pos
    exact lt_irrefl 0 hkl_pos
  have hfsd : IsStochasticallyDominated P (tiltedMeasure P lam a_star) :=
    isStochasticallyDominated_tiltedMeasure P hlam a_star
  have hrob : IsRobustlyOutperforming P (klDiv (tiltedMeasure P lam a_star) P).toReal := by
    rw [isRobustlyOutperforming_iff_exists]
    refine ⟨tiltedMeasure P lam a_star,
      tiltedMeasure_mem_klBall_of_toReal_klDiv_le hlam le_rfl, ?_⟩
    have hsub_le := cdf_sub_le_transportOutperf P (tiltedMeasure P lam a_star) a_star
    rw [← fixedLambdaObj_def] at hsub_le
    exact hhalf_lt.trans_le hsub_le
  exact ⟨hPprob, hcont, hmono, hlam, hlam_crit, hex_uniq,
    ⟨a_star, hmax, ha_star_pos, hcdf_eq, hhalf_lt, hne_P, hfsd, hkl_pos, hrob⟩⟩

end Papers.arxiv_2509_01346

end
