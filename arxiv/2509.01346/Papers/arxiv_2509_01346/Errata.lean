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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2509_01346.ExponentialTilt
public import Papers.arxiv_2509_01346.ThresholdOptimiser
public import Papers.arxiv_2509_01346.TransportDuality

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Boundary and Attainment Counterexamples for Robust Stochastic Outperformance

This module formalizes standing-assumption-compliant boundary and attainment counterexamples on
Borel probability measures over `ℝ` for five statement discrepancies in `arXiv:2509.01346v1`,
proved under standard Lean axioms:

1. **Supremum versus maximum in the one-dimensional transport dual**:
   - Even for smooth Gaussian laws `P = gaussianReal 1 1` and `Q = gaussianReal 0 1` with
     `Q ∈ klBall P 1`, the transport value `transportOutperf P Q = 0` is approached only as
     `a → ±∞`, while `cdf P a - cdf Q a < 0` for every `a ∈ ℝ`
     (`gaussian_shift_no_dual_maximizer`).
   - Even in the strictly outperforming regime `1 / 2 < transportOutperf P Q` with `Q ∈ klBall P ε`
     (`ε > 0`), mixed uniform-atomic probability laws on `ℝ` achieve `transportOutperf P Q = 5 / 8`
     with `cdf P a - cdf Q a < 5 / 8` for every `a ∈ ℝ`
     (`exists_mem_klBall_outperforming_no_dual_maximizer`).
2. **Bounded Kullback–Leibler range and boundary regime of the inner minimization programme**:
   - On the smooth benchmark `P = gaussianReal 0 1` at the median threshold `a = 0` (`F(0) = 1 / 2`)
     and radius `ε = 1 > log 2 = -log (1 - F(0))`, no positive multiplier `lam > 0` solves
     `(klDiv (tiltedMeasure P lam 0) P).toReal = 1`, no exponential tilt `tiltedMeasure P lam 0`
     (`lam > 0`) minimizes `Q((-∞, 0])` over `klBall P 1`, and `klBall P 1` admits distinct
     minimizers `Q₁ ≠ Q₂` both attaining `Q((-∞, 0]) = 0` (`gaussian_inner_problem_counterexample`).
3. **Non-compactness of cumulative distribution ranges and non-attainment of `a* ∈ ℝ` for `φ_lam`**:
   - For every `lam > 0`, there exists a Borel probability measure `P` on `ℝ` whose cumulative
     distribution function `cdf P` is strictly increasing on `ℝ`, yet `Set.range (cdf P)` is not
     compact and `fixedLambdaObj P lam` has no maximizer `a* ∈ ℝ`
     (`exists_strictMono_cdf_no_maximizer_fixedLambdaObj`).
   - For every `lam > 0`, there exists a purely atomic countable discrete Borel probability measure
     `P` on `ℝ` whose cumulative distribution range `Set.range (cdf P)` is countable and
     non-compact, and for which `fixedLambdaObj P lam` has no maximizer `a* ∈ ℝ`
     (`exists_countable_discrete_no_maximizer_fixedLambdaObj`).
4. **Direction of the critical-multiplier selection inequality**:
   - Because `lam ↦ ⨆ a : ℝ, fixedLambdaObj P lam a` decreases with the penalty parameter `lam > 0`,
     the critical threshold `sInf {lam > 0 | 1 / 2 < ⨆ a, fixedLambdaObj P lam a}` vanishes for
     `P = gaussianReal 0 1`, whereas at `lam = 1 > 0` the supremum satisfies
     `⨆ a : ℝ, fixedLambdaObj P 1 a < 1 / 2` (`gaussian_multiplier_selection_counterexample`).
5. **Sublevel infimum versus transition radius in Section 3 reverse sensitivity**:
   - Because `2 * robustOutperfVal P ε ^ 2 ≤ ε` for all `ε ≥ 0`, for `P = gaussianReal 0 1` and
     every `p_dag ∈ Set.Ioo (1 / 2) 1` the sublevel set `{ε > 0 | robustOutperfVal P ε ≤ p_dag}`
     contains `(0, 2 * p_dag ^ 2]` and has infimum `0`, whereas the transition radius
     `klStressRadius P p_dag` satisfies `1 / 2 < klStressRadius P p_dag` and equals the sublevel
     supremum `sSup {ε > 0 | robustOutperfVal P ε ≤ p_dag}`
     (`gaussian_klStressRadius_sublevel_sInf_counterexample`).

## Main declarations

* `Papers.arxiv_2509_01346.gaussian_shift_no_dual_maximizer`: Gaussian location-shift witness
  `P = N(1, 1)`, `Q = N(0, 1) ∈ klBall P 1` with `transportOutperf P Q = 0` and no real dual
  maximizer.
* `Papers.arxiv_2509_01346.mixedUniformAtomBench`,
  `Papers.arxiv_2509_01346.mixedUniformAtomComp`,
  `Papers.arxiv_2509_01346.mixed_uniform_atom_outperforming_no_dual_maximizer`,
  `Papers.arxiv_2509_01346.exists_mem_klBall_outperforming_no_dual_maximizer`: explicit mutually
  absolutely continuous probability laws with finite relative entropy and
  `transportOutperf P Q = 5 / 8 > 1 / 2` admitting no dual threshold maximizer `a ∈ ℝ`.
* `Papers.arxiv_2509_01346.gaussian_inner_problem_counterexample`: smooth Gaussian witness at
  `a = 0`, `ε = 1` exhibiting absence of `lam > 0` with KL divergence `1`, non-optimality of all
  exponential tilts `lam > 0`, and non-uniqueness of inner-problem minimizers over `klBall P 1`.
* `Papers.arxiv_2509_01346.exists_strictMono_cdf_no_maximizer_fixedLambdaObj`: strictly
  increasing CDF witness with one atom whose range is non-compact and for which `fixedLambdaObj`
  attains no maximum on `ℝ`.
* `Papers.arxiv_2509_01346.countableDiscreteMeasure`,
  `Papers.arxiv_2509_01346.countableDiscreteMeasure_no_maximizer_fixedLambdaObj`,
  `Papers.arxiv_2509_01346.exists_countable_discrete_no_maximizer_fixedLambdaObj`: purely atomic
  denumerable discrete distribution whose CDF range is countable and non-compact and for which
  `fixedLambdaObj` attains no maximum on `ℝ`.
* `Papers.arxiv_2509_01346.gaussian_multiplier_selection_counterexample`: standard Gaussian
  witness showing `sInf {lam > 0 | 1 / 2 < ⨆ a, fixedLambdaObj P lam a} = 0` while
  `⨆ a, fixedLambdaObj P 1 a < 1 / 2`.
* `Papers.arxiv_2509_01346.gaussian_klStressRadius_sublevel_sInf_counterexample`: standard
  Gaussian witness showing that for every `p_dag ∈ Set.Ioo (1 / 2) 1`,
  `sInf {ε > 0 | robustOutperfVal P ε ≤ p_dag} = 0` while `1 / 2 < klStressRadius P p_dag` and
  `klStressRadius P p_dag = sSup {ε > 0 | robustOutperfVal P ε ≤ p_dag}`.

## Source correspondence

* Proposition 2.1 and Equation `\label{eq:dual}` in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `gaussian_shift_no_dual_maximizer`, `mixed_uniform_atom_outperforming_no_dual_maximizer`,
  `exists_mem_klBall_outperforming_no_dual_maximizer`.
* Proposition 2.2(i) and (iii) in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `gaussian_inner_problem_counterexample`.
* Proposition 2.5(i) in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `exists_strictMono_cdf_no_maximizer_fixedLambdaObj`,
  `countableDiscreteMeasure_no_maximizer_fixedLambdaObj`,
  `exists_countable_discrete_no_maximizer_fixedLambdaObj`.
* Section 2 paragraph "Selection of multiplier `\lambda`" (lines 331–342) in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `gaussian_multiplier_selection_counterexample`.
* Section 3 paragraph "Reverse sensitivity" (lines 402–406) in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `gaussian_klStressRadius_sublevel_sInf_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for detailed mathematical context pairing each witness in
this file with its corresponding repaired statement in `TransportDuality`, `ExponentialTilt`, and
`ThresholdOptimiser`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_01346

/-! ### Discrepancy 1: Supremum versus maximum in the one-dimensional transport dual -/

section DualAttainmentCounterexamples

/-- Gaussian location-shift boundary witness (`P = gaussianReal 1 1`, `Q = gaussianReal 0 1`):
both laws are Borel probability measures on `ℝ` with continuous, strictly increasing cumulative
distribution functions, `Q ∈ klBall P 1` (with `klDiv Q P = 1 / 2`), and
`transportOutperf P Q = 0`, yet `cdf P a - cdf Q a < 0` for every `a ∈ ℝ`, so no real threshold
`a` attains `transportOutperf P Q`. -/
theorem gaussian_shift_no_dual_maximizer :
    let P : Measure ℝ := gaussianReal 1 1
    let Q : Measure ℝ := gaussianReal 0 1
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (Continuous (cdf P) ∧ StrictMono (cdf P)) ∧
      (Continuous (cdf Q) ∧ StrictMono (cdf Q)) ∧
      Q ∈ klBall P 1 ∧
      transportOutperf P Q = 0 ∧
      (∀ a : ℝ, cdf P a - cdf Q a < 0) ∧
      ¬ ∃ a : ℝ, cdf P a - cdf Q a = transportOutperf P Q := by
  intro P Q
  have hnoP : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hnoQ : NullSingletonClass Q := nullSingletonClass_gaussianReal one_ne_zero
  have hcontP : Continuous (cdf P) := Measure.continuous_cdf_of_noAtoms P
  have hcontQ : Continuous (cdf Q) := Measure.continuous_cdf_of_noAtoms Q
  have hmonoP : StrictMono (cdf P) := TauCeti.Probability.strictMono_cdf_gaussianReal 1 one_ne_zero
  have hmonoQ : StrictMono (cdf Q) := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hQ_mem : Q ∈ klBall P 1 := by
    rw [mem_klBall_iff_klDiv_le]
    refine ⟨inferInstance, ?_⟩
    rw [InformationTheory.klDiv_gaussianReal_same_var 0 1 one_ne_zero]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hlt : ∀ a : ℝ, cdf P a - cdf Q a < 0 := by
    intro a
    have hshift : cdf P a = cdf Q (a - 1) := by
      simpa [P, Q] using TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 one_ne_zero a
    rw [hshift, sub_neg]
    exact hmonoQ (sub_one_lt a)
  have hT0 : transportOutperf P Q = 0 :=
    (transportOutperf_eq_zero_iff_cdf_le P Q).mpr fun a ↦ (sub_neg.mp (hlt a)).le
  refine ⟨inferInstance, inferInstance, ⟨hcontP, hmonoP⟩, ⟨hcontQ, hmonoQ⟩, hQ_mem, hT0, hlt, ?_⟩
  rintro ⟨a, ha⟩
  exact (hlt a).ne (ha.trans hT0)

/-- Benchmark Borel probability measure `(3 / 4) Uniform(-1, 0) + (1 / 4) δ_0` on `ℝ` combining a
uniform continuous component on `(-1, 0)` with an atom at `0`. -/
def mixedUniformAtomBench : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • volume.restrict (Ioo (-1 : ℝ) 0) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ)

/-- Unfolding lemma for `mixedUniformAtomBench`. -/
theorem mixedUniformAtomBench_def :
    mixedUniformAtomBench =
      ENNReal.ofReal (3 / 4) • volume.restrict (Ioo (-1 : ℝ) 0) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ) := by
  rfl

/-- Competing Borel probability measure `(1 / 8) Uniform(-1, 0) + (7 / 8) δ_0` on `ℝ` shifting mass
from `(-1, 0)` to the atom at `0` while remaining mutually absolutely continuous with
`mixedUniformAtomBench`. -/
def mixedUniformAtomComp : Measure ℝ :=
  ENNReal.ofReal (1 / 8) • volume.restrict (Ioo (-1 : ℝ) 0) +
    ENNReal.ofReal (7 / 8) • Measure.dirac (0 : ℝ)

/-- Unfolding lemma for `mixedUniformAtomComp`. -/
theorem mixedUniformAtomComp_def :
    mixedUniformAtomComp =
      ENNReal.ofReal (1 / 8) • volume.restrict (Ioo (-1 : ℝ) 0) +
        ENNReal.ofReal (7 / 8) • Measure.dirac (0 : ℝ) := by
  rfl

private lemma volume_Ioo_neg_one_zero : volume (Ioo (-1 : ℝ) 0) = 1 := by
  rw [Real.volume_Ioo]
  norm_num

/-- `mixedUniformAtomBench` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureMixedUniformAtomBench :
    IsProbabilityMeasure mixedUniformAtomBench where
  measure_univ := by
    rw [mixedUniformAtomBench_def, add_apply, smul_apply, smul_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_Ioo_neg_one_zero,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- `mixedUniformAtomComp` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureMixedUniformAtomComp :
    IsProbabilityMeasure mixedUniformAtomComp where
  measure_univ := by
    rw [mixedUniformAtomComp_def, add_apply, smul_apply, smul_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_Ioo_neg_one_zero,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private def mixedUniformAtomDensity (x : ℝ) : ℝ≥0∞ :=
  if x = 0 then ENNReal.ofReal (7 / 2) else ENNReal.ofReal (1 / 6)

private lemma measurable_mixedUniformAtomDensity : Measurable mixedUniformAtomDensity :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

private lemma withDensity_mixedUniformAtomDensity :
    mixedUniformAtomBench.withDensity mixedUniformAtomDensity = mixedUniformAtomComp := by
  ext s hs
  let U : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 0)
  rw [withDensity_apply _ hs, mixedUniformAtomBench_def, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure]
  have hU : ∫⁻ x in s, mixedUniformAtomDensity x ∂U =
      ENNReal.ofReal (1 / 6) * U s := by
    rw [Measure.restrict_restrict hs]
    have hcongr : EqOn mixedUniformAtomDensity (fun _ ↦ ENNReal.ofReal (1 / 6))
        (s ∩ Ioo (-1 : ℝ) 0) := by
      intro x hx
      have hne : x ≠ 0 := hx.2.2.ne
      simp [mixedUniformAtomDensity, hne]
    rw [setLIntegral_congr_fun (hs.inter measurableSet_Ioo) hcongr, setLIntegral_const,
      Measure.restrict_apply hs]
  have hD : ∫⁻ x in s, mixedUniformAtomDensity x ∂Measure.dirac (0 : ℝ) =
      ENNReal.ofReal (7 / 2) * (Measure.dirac (0 : ℝ)) s := by
    rw [← lintegral_indicator hs,
      lintegral_dirac' 0 (measurable_mixedUniformAtomDensity.indicator hs)]
    by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [mixedUniformAtomDensity, Measure.dirac_apply' _ hs, h0]
  rw [hU, hD, mixedUniformAtomComp_def, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num [U]

private lemma exists_pos_mem_klBall_mixedUniformAtom :
    ∃ ε > 0, mixedUniformAtomComp ∈ klBall mixedUniformAtomBench ε := by
  let M : ℝ := max (klFun (7 / 2)) (klFun (1 / 6)) + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ klFun (7 / 2) := klFun_nonneg (by norm_num)
    have hmax : klFun (7 / 2) ≤ max (klFun (7 / 2)) (klFun (1 / 6)) := le_max_left _ _
    linarith
  have hQP : mixedUniformAtomComp ≪ mixedUniformAtomBench := by
    rw [← withDensity_mixedUniformAtomDensity]
    exact withDensity_absolutelyContinuous mixedUniformAtomBench mixedUniformAtomDensity
  have hrn : mixedUniformAtomComp.rnDeriv mixedUniformAtomBench =ᵐ[mixedUniformAtomBench]
      mixedUniformAtomDensity := by
    rw [← withDensity_mixedUniformAtomDensity]
    exact mixedUniformAtomBench.rnDeriv_withDensity measurable_mixedUniformAtomDensity
  have hkl_le : klDiv mixedUniformAtomComp mixedUniformAtomBench ≤ ENNReal.ofReal M := by
    rw [klDiv_eq_lintegral_klFun_of_ac hQP]
    have hae : (fun x ↦ ENNReal.ofReal
        (klFun (mixedUniformAtomComp.rnDeriv mixedUniformAtomBench x).toReal)) ≤ᵐ[
          mixedUniformAtomBench]
        fun _ ↦ ENNReal.ofReal M := by
      filter_upwards [hrn] with x hx
      rw [hx]
      apply ENNReal.ofReal_le_ofReal
      unfold mixedUniformAtomDensity
      split_ifs
      · rw [ENNReal.toReal_ofReal (by norm_num)]
        linarith [le_max_left (klFun (7 / 2)) (klFun (1 / 6))]
      · rw [ENNReal.toReal_ofReal (by norm_num)]
        linarith [le_max_right (klFun (7 / 2)) (klFun (1 / 6))]
    calc ∫⁻ x, ENNReal.ofReal
          (klFun (mixedUniformAtomComp.rnDeriv mixedUniformAtomBench x).toReal)
          ∂mixedUniformAtomBench
        ≤ ∫⁻ _, ENNReal.ofReal M ∂mixedUniformAtomBench := lintegral_mono_ae hae
      _ = ENNReal.ofReal M := by simp
  exact ⟨M, hM_pos, mem_klBall_iff.mpr ⟨inferInstance, hQP, hkl_le⟩⟩

private lemma cdf_smul_uniform_add_dirac {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (R : Measure ℝ) [IsProbabilityMeasure R]
    (hR : R = ENNReal.ofReal c₁ • volume.restrict (Ioo (-1 : ℝ) 0) +
      ENNReal.ofReal c₂ • Measure.dirac (0 : ℝ)) (a : ℝ) :
    cdf R a =
      if a ≤ -1 then 0
      else if a < 0 then c₁ * (a + 1)
      else c₁ + c₂ := by
  rw [cdf_eq_real, measureReal_def, hR, add_apply, smul_apply,
    smul_apply, Measure.restrict_apply measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul, smul_eq_mul]
  split_ifs with ha1 ha0
  · have hempty : Iic a ∩ Ioo (-1 : ℝ) 0 = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxa, hx1, _⟩ ↦ (hx1.trans_le hxa).not_ge ha1
    have h0 : (0 : ℝ) ∉ Iic a := fun h ↦ by linarith [mem_Iic.mp h]
    simp [hempty, h0]
  · push Not at ha1
    have hinter : Iic a ∩ Ioo (-1 : ℝ) 0 = Ioc (-1) a := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨hxa, hx1, _⟩ ↦ ⟨hx1, hxa⟩, fun ⟨hx1, hxa⟩ ↦ ⟨hxa, hx1, hxa.trans_lt ha0⟩⟩
    have h0 : (0 : ℝ) ∉ Iic a := not_le.mpr ha0
    rw [hinter, Real.volume_Ioc, sub_neg_eq_add, indicator_of_notMem h0, mul_zero,
      add_zero, ← ENNReal.ofReal_mul hc₁, ENNReal.toReal_ofReal (by nlinarith)]
  · push Not at ha0
    have hinter : Iic a ∩ Ioo (-1 : ℝ) 0 = Ioo (-1) 0 :=
      inter_eq_self_of_subset_right fun x hx ↦ hx.2.le.trans ha0
    have h0 : (0 : ℝ) ∈ Iic a := ha0
    rw [hinter, volume_Ioo_neg_one_zero, indicator_of_mem h0, Pi.one_apply, mul_one, mul_one,
      ← ENNReal.ofReal_add hc₁ hc₂, ENNReal.toReal_ofReal (add_nonneg hc₁ hc₂)]

private lemma cdf_sub_mixedUniformAtom (a : ℝ) :
    cdf mixedUniformAtomBench a - cdf mixedUniformAtomComp a =
      if a ≤ -1 then 0 else if a < 0 then (5 / 8) * (a + 1) else 0 := by
  rw [cdf_smul_uniform_add_dirac (by norm_num) (by norm_num) mixedUniformAtomBench
      mixedUniformAtomBench_def a,
    cdf_smul_uniform_add_dirac (by norm_num) (by norm_num) mixedUniformAtomComp
      mixedUniformAtomComp_def a]
  split_ifs <;> ring

private lemma cdf_sub_mixedUniformAtom_lt (a : ℝ) :
    cdf mixedUniformAtomBench a - cdf mixedUniformAtomComp a < 5 / 8 := by
  rw [cdf_sub_mixedUniformAtom a]
  split_ifs with ha1 ha0
  · norm_num
  · push Not at ha1
    nlinarith
  · norm_num

private lemma transportOutperf_mixedUniformAtom :
    transportOutperf mixedUniformAtomBench mixedUniformAtomComp = 5 / 8 := by
  let P := mixedUniformAtomBench
  let Q := mixedUniformAtomComp
  refine le_antisymm ?_ ?_
  · rw [transportOutperf_eq_iSup_cdf_sub P Q]
    exact ciSup_le fun a ↦ (cdf_sub_mixedUniformAtom_lt a).le
  · by_contra hlt
    push Not at hlt
    have hT0 : 0 ≤ transportOutperf P Q := transportOutperf_nonneg P Q
    let a : ℝ := ((8 / 5) * transportOutperf P Q - 1) / 2
    have ha1 : ¬ a ≤ -1 := by
      dsimp [a]
      linarith
    have ha0 : a < 0 := by
      dsimp [a]
      linarith
    have hle := cdf_sub_le_transportOutperf P Q a
    rw [cdf_sub_mixedUniformAtom a, ite_eq_right ha1, ite_eq_left ha0] at hle
    dsimp [a] at hle
    linarith

/-- Explicit mixed uniform-atomic witness (`P = mixedUniformAtomBench`, `Q = mixedUniformAtomComp`):
`Q ∈ klBall P ε` for some `ε > 0`, `transportOutperf P Q = 5 / 8 > 1 / 2` (so `P` is robustly
outperforming at radius `ε`), yet `cdf P a - cdf Q a < 5 / 8` for every `a ∈ ℝ` and no real
threshold `a` attains `transportOutperf P Q`. -/
theorem mixed_uniform_atom_outperforming_no_dual_maximizer :
    IsProbabilityMeasure mixedUniformAtomBench ∧
      IsProbabilityMeasure mixedUniformAtomComp ∧
      (∃ ε > 0, mixedUniformAtomComp ∈ klBall mixedUniformAtomBench ε ∧
        IsRobustlyOutperforming mixedUniformAtomBench ε) ∧
      transportOutperf mixedUniformAtomBench mixedUniformAtomComp = 5 / 8 ∧
      1 / 2 < transportOutperf mixedUniformAtomBench mixedUniformAtomComp ∧
      (∀ a : ℝ, cdf mixedUniformAtomBench a - cdf mixedUniformAtomComp a < 5 / 8) ∧
      ¬ ∃ a : ℝ, cdf mixedUniformAtomBench a - cdf mixedUniformAtomComp a =
          transportOutperf mixedUniformAtomBench mixedUniformAtomComp := by
  obtain ⟨ε, hε, hQ⟩ := exists_pos_mem_klBall_mixedUniformAtom
  have hT : transportOutperf mixedUniformAtomBench mixedUniformAtomComp = 5 / 8 :=
    transportOutperf_mixedUniformAtom
  have hgt : 1 / 2 < transportOutperf mixedUniformAtomBench mixedUniformAtomComp := by
    rw [hT]
    norm_num
  have hrob : IsRobustlyOutperforming mixedUniformAtomBench ε :=
    isRobustlyOutperforming_iff_exists.mpr ⟨mixedUniformAtomComp, hQ, hgt⟩
  refine ⟨inferInstance, inferInstance, ⟨ε, hε, hQ, hrob⟩, hT, hgt, cdf_sub_mixedUniformAtom_lt,
    ?_⟩
  rintro ⟨a, ha⟩
  exact (cdf_sub_mixedUniformAtom_lt a).ne (ha.trans hT)

/-- Existential witness in the strictly outperforming Kullback–Leibler regime: there exist Borel
probability measures `P, Q : Measure ℝ` and a radius `ε > 0` such that `Q ∈ klBall P ε`,
`1 / 2 < transportOutperf P Q`, and no threshold `a ∈ ℝ` attains
`cdf P a - cdf Q a = transportOutperf P Q`. -/
theorem exists_mem_klBall_outperforming_no_dual_maximizer :
    ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∃ ε > 0, Q ∈ klBall P ε) ∧
      1 / 2 < transportOutperf P Q ∧
      ¬ ∃ a : ℝ, cdf P a - cdf Q a = transportOutperf P Q := by
  obtain ⟨hP, hQ, ⟨ε, hε, hmem, _⟩, _, hgt, _, hno⟩ :=
    mixed_uniform_atom_outperforming_no_dual_maximizer
  exact ⟨mixedUniformAtomBench, mixedUniformAtomComp, hP, hQ, ⟨ε, hε, hmem⟩, hgt, hno⟩

end DualAttainmentCounterexamples

/-! ### Discrepancy 2: Bounded KL range and non-uniqueness in the inner problem -/

section InnerProblemCounterexample

private def upperTailCondMeasure (P : Measure ℝ) (b : ℝ) : Measure ℝ :=
  (P (Ioi b))⁻¹ • P.restrict (Ioi b)

private lemma upperTailCondMeasure_mem_klBall {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε b : ℝ} (hcdf1 : cdf P b < 1) (hε : -Real.log (1 - cdf P b) ≤ ε) :
    upperTailCondMeasure P b ∈ klBall P ε := by
  have hprob_compl : P.real (Ioi b) = 1 - cdf P b := Measure.measureReal_Ioi_eq_one_sub_cdf P b
  have hpos_real : 0 < P.real (Ioi b) := by
    rw [hprob_compl]
    exact sub_pos.2 hcdf1
  have hP_ne_zero : P (Ioi b) ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hpos_real
  have hP_ne_top : P (Ioi b) ≠ ⊤ := measure_ne_top P (Ioi b)
  let c : ℝ≥0∞ := (P (Ioi b))⁻¹
  have hc_ne_zero : c ≠ 0 := ENNReal.inv_ne_zero.2 hP_ne_top
  have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.2 hP_ne_zero
  let μ := P.restrict (Ioi b)
  have hQ_prob : IsProbabilityMeasure (upperTailCondMeasure P b) := by
    constructor
    simp [upperTailCondMeasure, ENNReal.inv_mul_cancel hP_ne_zero hP_ne_top]
  have hμP : μ ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hQP : upperTailCondMeasure P b ≪ P := hμP.smul_left c
  have hllr_μ : llr μ P =ᵐ[μ] 0 := by
    filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_restrict_self P measurableSet_Ioi),
      ae_restrict_mem measurableSet_Ioi] with x hx hmem
    change Real.log (((P.restrict (Ioi b)).rnDeriv P x).toReal) = 0
    rw [hx, indicator_of_mem hmem]
    simp
  have hllr_Q : llr (upperTailCondMeasure P b) P =ᵐ[upperTailCondMeasure P b]
      fun _ ↦ -Real.log (1 - cdf P b) := by
    have hsmul : llr (upperTailCondMeasure P b) P =ᵐ[μ] fun x ↦ llr μ P x + Real.log c.toReal :=
      llr_smul_left hμP c hc_ne_zero hc_ne_top
    have hae : ∀ᵐ x ∂μ, llr (upperTailCondMeasure P b) P x = -Real.log (1 - cdf P b) := by
      filter_upwards [hsmul, hllr_μ] with x hx1 hx0
      rw [hx1, hx0, Pi.zero_apply, zero_add]
      simp [c, ENNReal.toReal_inv, ← measureReal_def, hprob_compl, Real.log_inv]
    exact (Measure.AbsolutelyContinuous.rfl.smul_left c).ae_le hae
  have hint_Q : Integrable (llr (upperTailCondMeasure P b) P) (upperTailCondMeasure P b) :=
    (integrable_congr hllr_Q).2 (integrable_const (-Real.log (1 - cdf P b)))
  have hkl_Q : klDiv (upperTailCondMeasure P b) P = ENNReal.ofReal (-Real.log (1 - cdf P b)) := by
    have : IsProbabilityMeasure (upperTailCondMeasure P b) := hQ_prob
    rw [klDiv_of_ac_of_integrable hQP hint_Q, integral_congr_ae hllr_Q, integral_const,
      probReal_univ, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right]
  exact mem_klBall_iff.mpr ⟨hQ_prob, hQP, hkl_Q.trans_le (ENNReal.ofReal_le_ofReal hε)⟩

private lemma upperTailCondMeasure_Iic_eq_zero {P : Measure ℝ} {a b : ℝ} (hab : a ≤ b) :
    upperTailCondMeasure P b (Iic a) = 0 := by
  have hdisj : Iic a ∩ Ioi b = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨hxa, hbx⟩ ↦ (hxa.trans hab).not_gt hbx
  simp [upperTailCondMeasure, Measure.restrict_apply measurableSet_Iic, hdisj]

private lemma upperTailCondMeasure_real_Iic_eq_zero {P : Measure ℝ} {a b : ℝ} (hab : a ≤ b) :
    (upperTailCondMeasure P b).real (Iic a) = 0 := by
  rw [measureReal_def, upperTailCondMeasure_Iic_eq_zero hab, ENNReal.toReal_zero]

/-- Smooth Gaussian counterexample for the inner Kullback–Leibler minimization problem at `a = 0`
and radius `ε = 1` (`P = gaussianReal 0 1`, `cdf P 0 = 1 / 2`, `-log (1 - cdf P 0) = log 2 < 1`):
1. No multiplier `lam > 0` satisfies `(klDiv (tiltedMeasure P lam 0) P).toReal = 1`.
2. No exponential tilt `tiltedMeasure P lam 0` (`lam > 0`) minimizes `Q.real (Iic 0)` over
   `Q ∈ klBall P 1`.
3. There exist two distinct probability measures `Q₁, Q₂ ∈ klBall P 1` (`Q₁ ≠ Q₂`) that both
   attain `Q.real (Iic 0) = 0` and hence both minimize `Q.real (Iic 0)` over `klBall P 1`. -/
theorem gaussian_inner_problem_counterexample :
    let P : Measure ℝ := gaussianReal 0 1
    IsProbabilityMeasure P ∧
      Continuous (cdf P) ∧
      StrictMono (cdf P) ∧
      cdf P 0 = 1 / 2 ∧
      (0 : ℝ) < 1 ∧
      (¬ ∃ lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam 0) P).toReal = 1) ∧
      (¬ ∃ lam : ℝ, 0 < lam ∧
        ∀ Q ∈ klBall P 1, (tiltedMeasure P lam 0).real (Iic 0) ≤ Q.real (Iic 0)) ∧
      (∃ Q₁ ∈ klBall P 1, ∃ Q₂ ∈ klBall P 1,
        Q₁ ≠ Q₂ ∧
        Q₁.real (Iic 0) = 0 ∧
        Q₂.real (Iic 0) = 0 ∧
        (∀ R ∈ klBall P 1, Q₁.real (Iic 0) ≤ R.real (Iic 0)) ∧
        (∀ R ∈ klBall P 1, Q₂.real (Iic 0) ≤ R.real (Iic 0))) := by
  intro P
  have hnoP : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hcontP : Continuous (cdf P) := Measure.continuous_cdf_of_noAtoms P
  have hmonoP : StrictMono (cdf P) := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hcdf0_eq : cdf P 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf0_pos : 0 < cdf P 0 := by rw [hcdf0_eq]; norm_num
  have hcdf0_lt : cdf P 0 < 1 := by rw [hcdf0_eq]; norm_num
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log zero_lt_two hexp1
  have hneg_log0 : -Real.log (1 - cdf P 0) = Real.log 2 := by
    rw [hcdf0_eq, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hcrit0 : -Real.log (1 - cdf P 0) ≤ 1 := by linarith
  have hno_lam : ¬ ∃ lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam 0) P).toReal = 1 :=
    not_exists_pos_toReal_klDiv_tiltedMeasure_eq_of_ge_neg_log hcdf0_pos hcdf0_lt hcrit0
  have hno_tilt_min : ¬ ∃ lam : ℝ, 0 < lam ∧
      ∀ Q ∈ klBall P 1, (tiltedMeasure P lam 0).real (Iic 0) ≤ Q.real (Iic 0) := by
    rintro ⟨lam, hlam, hmin⟩
    refine not_inner_minimizer_tiltedMeasure_of_neg_log_le hcdf0_pos hcdf0_lt hcrit0 hlam ?_
    intro R hR_prob hRP hR_kl
    exact hmin R (mem_klBall_iff.mpr ⟨hR_prob, hRP, hR_kl⟩)
  have hcont_nlog : ContinuousAt (fun x : ℝ ↦ -Real.log (1 - cdf P x)) 0 := by
    have hne0 : 1 - cdf P 0 ≠ 0 := by linarith
    fun_prop (disch := exact hne0)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), -Real.log (1 - cdf P x) < 1 :=
    hcont_nlog.eventually (eventually_lt_nhds (by linarith : -Real.log (1 - cdf P 0) < 1))
  obtain ⟨l, r, ⟨hl0, hr0⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  let c : ℝ := r / 2
  have hc_pos : 0 < c := half_pos hr0
  have hc_mem : c ∈ Ioo l r := ⟨hl0.trans hc_pos, half_lt_self hr0⟩
  have hcrit_c : -Real.log (1 - cdf P c) ≤ 1 := (hsub hc_mem).le
  have hcdf_c_lt : cdf P c < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero c
  let Q₁ := upperTailCondMeasure P 0
  let Q₂ := upperTailCondMeasure P c
  have hQ₁_mem : Q₁ ∈ klBall P 1 := upperTailCondMeasure_mem_klBall hcdf0_lt hcrit0
  have hQ₂_mem : Q₂ ∈ klBall P 1 := upperTailCondMeasure_mem_klBall hcdf_c_lt hcrit_c
  have hQ₁_zero : Q₁.real (Iic 0) = 0 := upperTailCondMeasure_real_Iic_eq_zero le_rfl
  have hQ₂_zero : Q₂.real (Iic 0) = 0 := upperTailCondMeasure_real_Iic_eq_zero hc_pos.le
  have hQ₁_ne_Q₂ : Q₁ ≠ Q₂ := by
    intro heq
    have hQ₂_c : Q₂ (Iic c) = 0 := upperTailCondMeasure_Iic_eq_zero le_rfl
    have hIoc_pos : 0 < P (Ioc 0 c) := (Measure.measure_Ioc_pos_iff_cdf_lt P).mpr (hmonoP hc_pos)
    have hinter : Iic c ∩ Ioi (0 : ℝ) = Ioc 0 c := by
      ext x
      simp [and_comm]
    have hQ₁_c_ne : Q₁ (Iic c) ≠ 0 := by
      dsimp [Q₁, upperTailCondMeasure]
      rw [smul_apply, Measure.restrict_apply measurableSet_Iic, hinter, smul_eq_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P (Ioi 0))) hIoc_pos.ne'
    exact hQ₁_c_ne (congrArg (fun μ : Measure ℝ ↦ μ (Iic c)) heq |>.trans hQ₂_c)
  refine ⟨inferInstance, hcontP, hmonoP, hcdf0_eq, zero_lt_one, hno_lam, hno_tilt_min,
    Q₁, hQ₁_mem, Q₂, hQ₂_mem, hQ₁_ne_Q₂, hQ₁_zero, hQ₂_zero,
    fun R _ ↦ hQ₁_zero.symm ▸ measureReal_nonneg,
    fun R _ ↦ hQ₂_zero.symm ▸ measureReal_nonneg⟩

end InnerProblemCounterexample

/-! ### Discrepancy 3: Non-compact CDF ranges and non-attainment of `a* ∈ ℝ` for `φ_lam` -/

section ThresholdAttainmentCounterexamples

private def optFixedLambdaVal (lam : ℝ) : ℝ :=
  (1 - Real.exp (-1 / (2 * lam))) / (1 + Real.exp (-1 / (2 * lam)))

private def fixedLambdaProfile (lam x : ℝ) : ℝ :=
  x * ((1 - x) * (1 - Real.exp (-1 / lam))) /
    (1 - x + Real.exp (-1 / lam) * x)

private lemma exp_neg_one_div_two_mul_lt_one {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-1 / (2 * lam)) < 1 :=
  Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity))

private lemma exp_neg_one_div_eq_sq' {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-1 / lam) = Real.exp (-1 / (2 * lam)) ^ 2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hlam.ne']

private lemma fixedLambdaProfile_denom_pos {lam x : ℝ} (hlam : 0 < lam)
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 1 - x + Real.exp (-1 / lam) * x := by
  have hexp_lt : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have h1 : (1 - x) * Real.exp (-1 / lam) ≤ 1 - x :=
    mul_le_of_le_one_right (sub_nonneg.2 hx1) hexp_lt.le
  linarith [Real.exp_pos (-1 / lam)]

private lemma optFixedLambdaVal_sub_profile {lam x : ℝ} (hlam : 0 < lam)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    optFixedLambdaVal lam - fixedLambdaProfile lam x =
      (1 - Real.exp (-1 / (2 * lam))) *
        (1 - (1 + Real.exp (-1 / (2 * lam))) * x) ^ 2 /
        ((1 + Real.exp (-1 / (2 * lam))) *
          (1 - x + Real.exp (-1 / lam) * x)) := by
  have hden2 : 1 - x + Real.exp (-1 / lam) * x ≠ 0 :=
    (fixedLambdaProfile_denom_pos hlam hx0 hx1).ne'
  unfold optFixedLambdaVal fixedLambdaProfile
  rw [exp_neg_one_div_eq_sq' hlam] at hden2 ⊢
  set e : ℝ := Real.exp (-1 / (2 * lam))
  have hden1 : 1 + e ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

private lemma fixedLambdaProfile_le_optFixedLambdaVal {lam x : ℝ} (hlam : 0 < lam)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fixedLambdaProfile lam x ≤ optFixedLambdaVal lam := by
  have he1 : 0 < 1 - Real.exp (-1 / (2 * lam)) :=
    sub_pos.2 (exp_neg_one_div_two_mul_lt_one hlam)
  have hden : 0 < 1 - x + Real.exp (-1 / lam) * x := fixedLambdaProfile_denom_pos hlam hx0 hx1
  have hdiff := optFixedLambdaVal_sub_profile hlam hx0 hx1
  have hnonneg : 0 ≤ (1 - Real.exp (-1 / (2 * lam))) *
      (1 - (1 + Real.exp (-1 / (2 * lam))) * x) ^ 2 /
      ((1 + Real.exp (-1 / (2 * lam))) * (1 - x + Real.exp (-1 / lam) * x)) := by
    positivity
  linarith

private lemma fixedLambdaProfile_lt_optFixedLambdaVal_of_ne {lam x : ℝ} (hlam : 0 < lam)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne : x ≠ optCdfLevel lam) :
    fixedLambdaProfile lam x < optFixedLambdaVal lam := by
  have he1 : 0 < 1 - Real.exp (-1 / (2 * lam)) :=
    sub_pos.2 (exp_neg_one_div_two_mul_lt_one hlam)
  have hden : 0 < 1 - x + Real.exp (-1 / lam) * x := fixedLambdaProfile_denom_pos hlam hx0 hx1
  have hlin_ne : 1 - (1 + Real.exp (-1 / (2 * lam))) * x ≠ 0 := by
    intro h0
    apply hne
    rw [optCdfLevel_def]
    have h1e : 1 + Real.exp (-1 / (2 * lam)) ≠ 0 := by positivity
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hsq : 0 < (1 - (1 + Real.exp (-1 / (2 * lam))) * x) ^ 2 := sq_pos_of_ne_zero hlin_ne
  have hdiff := optFixedLambdaVal_sub_profile hlam hx0 hx1
  have hpos : 0 < (1 - Real.exp (-1 / (2 * lam))) *
      (1 - (1 + Real.exp (-1 / (2 * lam))) * x) ^ 2 /
      ((1 + Real.exp (-1 / (2 * lam))) * (1 - x + Real.exp (-1 / lam) * x)) := by
    positivity
  linarith

private lemma fixedLambdaProfile_optCdfLevel {lam : ℝ} (hlam : 0 < lam) :
    fixedLambdaProfile lam (optCdfLevel lam) = optFixedLambdaVal lam := by
  obtain ⟨hx0, hx1⟩ := optCdfLevel_mem_Ioo hlam
  have hdiff := optFixedLambdaVal_sub_profile hlam (by linarith) hx1.le
  have h1e : 1 + Real.exp (-1 / (2 * lam)) ≠ 0 := by positivity
  have hzero : 1 - (1 + Real.exp (-1 / (2 * lam))) * optCdfLevel lam = 0 := by
    rw [optCdfLevel_def, mul_inv_cancel₀ h1e, sub_self]
  rw [hzero] at hdiff
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at hdiff
  linarith

private lemma continuousAt_fixedLambdaProfile_optCdfLevel {lam : ℝ} (hlam : 0 < lam) :
    ContinuousAt (fixedLambdaProfile lam) (optCdfLevel lam) := by
  obtain ⟨hx0, hx1⟩ := optCdfLevel_mem_Ioo hlam
  have hden : 1 - optCdfLevel lam + Real.exp (-1 / lam) * optCdfLevel lam ≠ 0 :=
    (fixedLambdaProfile_denom_pos hlam (by linarith) hx1.le).ne'
  unfold fixedLambdaProfile
  fun_prop (disch := exact hden)

private lemma fixedLambdaObj_eq_profile (P : Measure ℝ) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    fixedLambdaObj P lam a = fixedLambdaProfile lam (cdf P a) :=
  fixedLambdaObj_eq P hlam a

private lemma fixedLambdaObj_le_optFixedLambdaVal (P : Measure ℝ) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    fixedLambdaObj P lam a ≤ optFixedLambdaVal lam := by
  rw [fixedLambdaObj_eq_profile P hlam a]
  exact fixedLambdaProfile_le_optFixedLambdaVal hlam (cdf_nonneg P a) (cdf_le_one P a)

private lemma not_isCompact_and_no_maximizer_of_seq {P : Measure ℝ} [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (a_seq : ℕ → ℝ)
    (htend : Tendsto (fun n : ℕ ↦ cdf P (a_seq n)) atTop (𝓝 (optCdfLevel lam)))
    (hnmem : optCdfLevel lam ∉ Set.range (cdf P)) :
    ¬ IsCompact (Set.range (cdf P)) ∧
      ¬ ∃ a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  have hclos : optCdfLevel lam ∈ closure (Set.range (cdf P)) :=
    mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ mem_range_self (a_seq n))
  have hnot_comp : ¬ IsCompact (Set.range (cdf P)) := fun hcomp ↦
    hnmem (hcomp.isClosed.closure_eq ▸ hclos)
  have htend_obj : Tendsto (fun n : ℕ ↦ fixedLambdaObj P lam (a_seq n)) atTop
      (𝓝 (optFixedLambdaVal lam)) := by
    have hcomp := (continuousAt_fixedLambdaProfile_optCdfLevel hlam).tendsto.comp htend
    rw [fixedLambdaProfile_optCdfLevel hlam] at hcomp
    exact hcomp.congr fun n ↦ (fixedLambdaObj_eq_profile P hlam (a_seq n)).symm
  have hsup_ge : optFixedLambdaVal lam ≤ ⨆ a : ℝ, fixedLambdaObj P lam a :=
    le_of_tendsto htend_obj
      (Eventually.of_forall fun n ↦ le_ciSup (bddAbove_range_fixedLambdaObj P hlam) (a_seq n))
  refine ⟨hnot_comp, ?_⟩
  rintro ⟨a_star, hmax⟩
  have hle : optFixedLambdaVal lam ≤ fixedLambdaObj P lam a_star :=
    hsup_ge.trans (ciSup_le hmax)
  have hne : cdf P a_star ≠ optCdfLevel lam := fun heq ↦ hnmem ⟨a_star, heq⟩
  have hlt : fixedLambdaObj P lam a_star < optFixedLambdaVal lam := by
    rw [fixedLambdaObj_eq_profile P hlam a_star]
    exact fixedLambdaProfile_lt_optFixedLambdaVal_of_ne hlam
      (cdf_nonneg P a_star) (cdf_le_one P a_star) hne
  exact hlt.not_ge hle

private lemma exists_cdf_gaussianReal_zero_one_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ a₀ : ℝ, cdf (gaussianReal 0 1) a₀ = u := by
  let G : Measure ℝ := gaussianReal 0 1
  have hnoG : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have hcontG : Continuous (cdf G) := Measure.continuous_cdf_of_noAtoms G
  obtain ⟨A, hA⟩ :=
    eventually_atBot.mp ((tendsto_cdf_atBot G).eventually (eventually_lt_nhds hu0))
  obtain ⟨B, hB⟩ :=
    eventually_atTop.mp ((tendsto_cdf_atTop G).eventually (eventually_gt_nhds hu1))
  have hGA : cdf G A < u := hA A le_rfl
  have hGB : u < cdf G B := hB B le_rfl
  have hAB : A ≤ B := by
    by_contra hlt
    push Not at hlt
    have hle : cdf G B ≤ cdf G A := (cdf G).mono hlt.le
    linarith
  obtain ⟨a₀, -, ha₀⟩ := intermediate_value_Icc hAB hcontG.continuousOn ⟨hGA.le, hGB.le⟩
  exact ⟨a₀, ha₀⟩

/-- Strict-monotonicity counterexample for the fixed-multiplier threshold maximization problem:
for every `lam > 0`, there exists a Borel probability measure `P` on `ℝ` (constructed as a mixture
of `gaussianReal 0 1` and a single atom chosen so the jump straddles
`(1 + exp (-1 / (2 * lam)))⁻¹`) such that `cdf P` is strictly increasing on `ℝ`, yet
`Set.range (cdf P)` is not compact and `fixedLambdaObj P lam` admits no maximizer `a* ∈ ℝ`. -/
theorem exists_strictMono_cdf_no_maximizer_fixedLambdaObj {lam : ℝ} (hlam : 0 < lam) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ StrictMono (cdf P) ∧
      ¬ IsCompact (Set.range (cdf P)) ∧
      ¬ ∃ a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  let x_star : ℝ := optCdfLevel lam
  obtain ⟨hx_half, hx1⟩ := optCdfLevel_mem_Ioo hlam
  have hx0 : 0 < x_star := by linarith
  let α : ℝ := (x_star + 1) / 2
  have hα_gt : x_star < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_pos : 0 < α := hx0.trans hα_gt
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt
  obtain ⟨a₀, ha₀⟩ := exists_cdf_gaussianReal_zero_one_eq
    (div_pos hx0 hα_pos) ((div_lt_one hα_pos).2 hα_gt)
  let G : Measure ℝ := gaussianReal 0 1
  have hnoG : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have hcontG : Continuous (cdf G) := Measure.continuous_cdf_of_noAtoms G
  have hmonoG : StrictMono (cdf G) := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  let P : Measure ℝ := ENNReal.ofReal α • G + ENNReal.ofReal (1 - α) • Measure.dirac a₀
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hα_pos.le h1α_pos.le]
    norm_num [α]
  have hcdfP : ∀ a : ℝ, cdf P a = α * cdf G a + (1 - α) * (if a₀ ≤ a then 1 else 0) := by
    intro a
    rw [cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul, smul_eq_mul,
      ← ofReal_cdf G a, ← ENNReal.ofReal_mul hα_pos.le]
    split_ifs with ha
    · rw [indicator_of_mem (mem_Iic.mpr ha), Pi.one_apply, mul_one,
        ← ENNReal.ofReal_add (mul_nonneg hα_pos.le (cdf_nonneg G a)) h1α_pos.le,
        ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hα_pos.le (cdf_nonneg G a)) h1α_pos.le)]
      ring
    · rw [indicator_of_notMem ha, mul_zero, add_zero, mul_zero, add_zero,
        ENNReal.toReal_ofReal (mul_nonneg hα_pos.le (cdf_nonneg G a))]
  have hmonoP : StrictMono (cdf P) := by
    intro a b hab
    rw [hcdfP a, hcdfP b]
    have hGlt : α * cdf G a < α * cdf G b := mul_lt_mul_of_pos_left (hmonoG hab) hα_pos
    have hDle : (1 - α) * (if a₀ ≤ a then 1 else 0) ≤ (1 - α) * (if a₀ ≤ b then 1 else 0) := by
      apply mul_le_mul_of_nonneg_left _ h1α_pos.le
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd (ha.trans hab.le) hb
      · exact zero_le_one
      · exact le_rfl
    linarith
  have hnmem : x_star ∉ Set.range (cdf P) := by
    rintro ⟨a, ha⟩
    rw [hcdfP a] at ha
    rcases lt_or_ge a a₀ with hlt | hge
    · rw [ite_eq_right (not_le.mpr hlt), mul_zero, add_zero] at ha
      have hlt' : α * cdf G a < x_star :=
        calc α * cdf G a < α * cdf G a₀ := mul_lt_mul_of_pos_left (hmonoG hlt) hα_pos
          _ = α * (x_star / α) := by rw [ha₀]
          _ = x_star := mul_div_cancel₀ x_star hα_pos.ne'
      exact hlt'.ne ha
    · rw [ite_eq_left hge, mul_one] at ha
      have hge' : x_star ≤ α * cdf G a :=
        calc x_star = α * (x_star / α) := (mul_div_cancel₀ x_star hα_pos.ne').symm
          _ = α * cdf G a₀ := by rw [ha₀]
          _ ≤ α * cdf G a := mul_le_mul_of_nonneg_left ((cdf G).mono hge) hα_pos.le
      linarith
  let a_seq : ℕ → ℝ := fun n ↦ a₀ - 1 / ((n : ℝ) + 1)
  have htend_a : Tendsto a_seq atTop (𝓝 a₀) := by
    simpa [a_seq] using
      (tendsto_const_nhds (x := a₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_cdf : Tendsto (fun n : ℕ ↦ cdf P (a_seq n)) atTop (𝓝 x_star) := by
    have h1 : Tendsto (fun n : ℕ ↦ α * cdf G (a_seq n)) atTop (𝓝 x_star) := by
      have hlim : α * cdf G a₀ = x_star := by
        rw [ha₀, mul_div_cancel₀ x_star hα_pos.ne']
      rw [← hlim]
      exact (hcontG.tendsto a₀ |>.comp htend_a).const_mul α
    refine h1.congr fun n ↦ ?_
    have hlt : a_seq n < a₀ := by
      dsimp [a_seq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hcdfP (a_seq n), ite_eq_right (not_le.mpr hlt), mul_zero, add_zero]
  obtain ⟨hnot_comp, hno_max⟩ :=
    not_isCompact_and_no_maximizer_of_seq hlam a_seq htend_cdf hnmem
  exact ⟨P, hP_prob, hmonoP, hnot_comp, hno_max⟩

/-- Purely atomic denumerable discrete Borel probability measure on `ℝ` placing geometric weights
`(1 + exp (-1 / (2 * lam)))⁻¹ * (1 / 2) ^ (n + 1)` at `-(1 / (n + 1))` (`n : ℕ`) and the remaining
mass `1 - (1 + exp (-1 / (2 * lam)))⁻¹` at `0`. -/
def countableDiscreteMeasure (lam : ℝ) : Measure ℝ :=
  let x_star : ℝ := (1 + Real.exp (-1 / (2 * lam)))⁻¹
  Measure.sum (fun n : ℕ ↦
    ENNReal.ofReal (x_star * (1 / 2) ^ (n + 1)) • Measure.dirac (-(1 / ((n : ℝ) + 1)))) +
    ENNReal.ofReal (1 - x_star) • Measure.dirac (0 : ℝ)

/-- Unfolding lemma for `countableDiscreteMeasure`. -/
theorem countableDiscreteMeasure_def (lam : ℝ) :
    countableDiscreteMeasure lam =
      Measure.sum (fun n : ℕ ↦
        ENNReal.ofReal ((1 + Real.exp (-1 / (2 * lam)))⁻¹ * (1 / 2) ^ (n + 1)) •
          Measure.dirac (-(1 / ((n : ℝ) + 1)))) +
        ENNReal.ofReal (1 - (1 + Real.exp (-1 / (2 * lam)))⁻¹) • Measure.dirac (0 : ℝ) := by
  rfl

private lemma tsum_geometric_weight (x_star : ℝ) :
    (∑' n : ℕ, x_star * (1 / 2 : ℝ) ^ (n + 1)) = x_star := by
  have heq : (fun n : ℕ ↦ x_star * (1 / 2 : ℝ) ^ (n + 1)) =
      fun n : ℕ ↦ (x_star * (1 / 2)) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [pow_succ]
    ring
  rw [heq, tsum_mul_left, tsum_geometric_two]
  ring

private lemma summable_geometric_weight (x_star : ℝ) :
    Summable (fun n : ℕ ↦ x_star * (1 / 2 : ℝ) ^ (n + 1)) := by
  have heq : (fun n : ℕ ↦ x_star * (1 / 2 : ℝ) ^ (n + 1)) =
      fun n : ℕ ↦ (x_star * (1 / 2)) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [pow_succ]
    ring
  rw [heq]
  exact summable_geometric_two.mul_left _

private lemma sum_range_geometric_weight (x_star : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, x_star * (1 / 2 : ℝ) ^ (n + 1)) =
      x_star * (1 - (1 / 2 : ℝ) ^ N) := by
  have heq : ∀ n : ℕ, x_star * (1 / 2 : ℝ) ^ (n + 1) = (x_star * (1 / 2)) * (1 / 2) ^ n := by
    intro n
    rw [pow_succ]
    ring
  simp_rw [heq, ← Finset.mul_sum]
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

private lemma isProbabilityMeasure_countableDiscreteMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (countableDiscreteMeasure lam) := by
  obtain ⟨hx_half, hx1⟩ := optCdfLevel_mem_Ioo hlam
  have hx0 : 0 < optCdfLevel lam := by linarith
  have h1x : 0 ≤ 1 - optCdfLevel lam := sub_nonneg.2 hx1.le
  constructor
  rw [countableDiscreteMeasure_def, ← optCdfLevel_def, add_apply,
    Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ, smul_eq_mul, mul_one]
  change (∑' n : ℕ,
      (ENNReal.ofReal (optCdfLevel lam * (1 / 2) ^ (n + 1)) •
        Measure.dirac (-(1 / ((n : ℝ) + 1)))) univ) +
    ENNReal.ofReal (1 - optCdfLevel lam) = 1
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_geometric_weight (optCdfLevel lam)),
    tsum_geometric_weight, ← ENNReal.ofReal_add hx0.le h1x]
  norm_num

private lemma cdf_countableDiscreteMeasure {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    cdf (countableDiscreteMeasure lam) a =
      if a < -1 then 0
      else if a < 0 then optCdfLevel lam * (1 - (1 / 2 : ℝ) ^ ⌊(-a)⁻¹⌋₊)
      else 1 := by
  have : IsProbabilityMeasure (countableDiscreteMeasure lam) :=
    isProbabilityMeasure_countableDiscreteMeasure hlam
  obtain ⟨hx_half, hx1⟩ := optCdfLevel_mem_Ioo hlam
  have hx0 : 0 < optCdfLevel lam := by linarith
  have h1x : 0 ≤ 1 - optCdfLevel lam := sub_nonneg.2 hx1.le
  rw [cdf_eq_real, measureReal_def, countableDiscreteMeasure_def, ← optCdfLevel_def, add_apply,
    Measure.sum_apply _ measurableSet_Iic, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
  change ((∑' n : ℕ,
      ENNReal.ofReal (optCdfLevel lam * (1 / 2) ^ (n + 1)) *
        (Measure.dirac (-(1 / ((n : ℝ) + 1)))) (Iic a)) +
    ENNReal.ofReal (1 - optCdfLevel lam) * (Iic a).indicator 1 0).toReal = _
  split_ifs with ha1 ha0
  · have hdirac0 : ∀ n : ℕ, (Measure.dirac (-(1 / ((n : ℝ) + 1)))) (Iic a) = 0 := by
      intro n
      have hge : -1 ≤ -(1 / ((n : ℝ) + 1)) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hnot : -(1 / ((n : ℝ) + 1)) ∉ Iic a := not_le.mpr (ha1.trans_le hge)
      rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem hnot]
    have h0 : (0 : ℝ) ∉ Iic a := not_le.mpr (ha1.trans (by norm_num))
    simp_rw [hdirac0, mul_zero]
    rw [tsum_zero, zero_add, indicator_of_notMem h0, mul_zero, ENNReal.toReal_zero]
  · push Not at ha1
    have h0 : (0 : ℝ) ∉ Iic a := not_le.mpr ha0
    have hneg_pos : 0 < -a := neg_pos.mpr ha0
    let N : ℕ := ⌊(-a)⁻¹⌋₊
    have hmem_iff : ∀ n : ℕ, -(1 / ((n : ℝ) + 1)) ∈ Iic a ↔ n ∈ Finset.range N := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [mem_Iic, Finset.mem_range]
      calc -(1 / ((n : ℝ) + 1)) ≤ a
          ↔ -a ≤ 1 / ((n : ℝ) + 1) := by constructor <;> intro h <;> linarith
        _ ↔ (n : ℝ) + 1 ≤ (-a)⁻¹ := by
            rw [le_div_iff₀ hn_pos, ← le_div_iff₀' hneg_pos, one_div]
        _ ↔ ((n + 1 : ℕ) : ℝ) ≤ (-a)⁻¹ := by push_cast; rfl
        _ ↔ n + 1 ≤ N := (Nat.le_floor_iff (inv_nonneg.mpr hneg_pos.le)).symm
        _ ↔ n < N := Nat.succ_le_iff
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal (optCdfLevel lam * (1 / 2) ^ (n + 1)) *
          (Measure.dirac (-(1 / ((n : ℝ) + 1)))) (Iic a) =
        if n ∈ Finset.range N then ENNReal.ofReal (optCdfLevel lam * (1 / 2) ^ (n + 1)) else 0 := by
      intro n
      rw [Measure.dirac_apply' _ measurableSet_Iic]
      by_cases hn : n ∈ Finset.range N
      · rw [ite_eq_left hn, indicator_of_mem ((hmem_iff n).mpr hn), Pi.one_apply, mul_one]
      · rw [ite_eq_right hn, indicator_of_notMem (mt (hmem_iff n).mp hn), mul_zero]
    simp_rw [hterm]
    rw [tsum_eq_sum fun n hn ↦ ite_eq_right hn,
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn,
      indicator_of_notMem h0, mul_zero, add_zero,
      ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity,
      sum_range_geometric_weight,
      ENNReal.toReal_ofReal (mul_nonneg hx0.le
        (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))))]
  · push Not at ha0
    have hdirac1 : ∀ n : ℕ, (Measure.dirac (-(1 / ((n : ℝ) + 1)))) (Iic a) = 1 := by
      intro n
      have hlt : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
      have hmem : -(1 / ((n : ℝ) + 1)) ∈ Iic a := hlt.le.trans ha0
      rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem hmem, Pi.one_apply]
    have h0 : (0 : ℝ) ∈ Iic a := ha0
    simp_rw [hdirac1, mul_one]
    rw [indicator_of_mem h0, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
        (summable_geometric_weight (optCdfLevel lam)),
      tsum_geometric_weight, ← ENNReal.ofReal_add hx0.le h1x]
    norm_num

/-- Explicit purely atomic denumerable discrete counterexample (`countableDiscreteMeasure lam`) for
the fixed-multiplier threshold maximization problem: for every `lam > 0`, `countableDiscreteMeasure`
is a Borel probability measure concentrated on a countable set of atoms whose cumulative
distribution range is countable and non-compact, and `fixedLambdaObj (countableDiscreteMeasure lam)
lam` has no maximizer `a* ∈ ℝ`. -/
theorem countableDiscreteMeasure_no_maximizer_fixedLambdaObj {lam : ℝ} (hlam : 0 < lam) :
    let P := countableDiscreteMeasure lam
    IsProbabilityMeasure P ∧
      (Set.range (cdf P)).Countable ∧
      (∃ S : Set ℝ, S.Countable ∧ P Sᶜ = 0) ∧
      ¬ IsCompact (Set.range (cdf P)) ∧
      ¬ ∃ a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star := by
  intro P
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_countableDiscreteMeasure hlam
  obtain ⟨hx_half, hx1⟩ := optCdfLevel_mem_Ioo hlam
  have hx0 : 0 < optCdfLevel lam := by linarith
  have hrange_sub : Set.range (cdf P) ⊆
      insert (0 : ℝ) (insert 1
        (Set.range fun N : ℕ ↦ optCdfLevel lam * (1 - (1 / 2 : ℝ) ^ N))) := by
    rintro _ ⟨a, rfl⟩
    rw [cdf_countableDiscreteMeasure hlam a]
    split_ifs
    · exact mem_insert 0 _
    · exact mem_insert_of_mem 0 (mem_insert_of_mem 1 ⟨⌊(-a)⁻¹⌋₊, rfl⟩)
    · exact mem_insert_of_mem 0 (mem_insert 1 _)
  have hcount : (Set.range (cdf P)).Countable :=
    ((countable_range _).insert 1 |>.insert 0).mono hrange_sub
  let S : Set ℝ := insert (0 : ℝ) (Set.range fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)))
  have hS_count : S.Countable := (countable_range _).insert 0
  have hS_meas : MeasurableSet Sᶜ := hS_count.measurableSet.compl
  have hP_compl : P Sᶜ = 0 := by
    dsimp only [P]
    rw [countableDiscreteMeasure_def, add_apply, Measure.sum_apply _ hS_meas,
      smul_apply, Measure.dirac_apply' _ hS_meas]
    have h0 : (0 : ℝ) ∉ Sᶜ := fun h ↦ h (mem_insert 0 _)
    have hsum0 : ∀ n : ℕ,
        (ENNReal.ofReal ((1 + Real.exp (-1 / (2 * lam)))⁻¹ * (1 / 2) ^ (n + 1)) •
          Measure.dirac (-(1 / ((n : ℝ) + 1)))) Sᶜ = 0 := by
      intro n
      have hn : -(1 / ((n : ℝ) + 1)) ∉ Sᶜ := fun h ↦ h (mem_insert_of_mem 0 ⟨n, rfl⟩)
      rw [smul_apply, Measure.dirac_apply' _ hS_meas, indicator_of_notMem hn, smul_zero]
    simp_rw [hsum0]
    rw [tsum_zero, zero_add, indicator_of_notMem h0, smul_zero]
  have hnmem : optCdfLevel lam ∉ Set.range (cdf P) := by
    rintro ⟨a, ha⟩
    rw [cdf_countableDiscreteMeasure hlam a] at ha
    split_ifs at ha with ha1 ha0
    · exact hx0.ne ha
    · have hpow : 0 < (1 / 2 : ℝ) ^ ⌊(-a)⁻¹⌋₊ := by positivity
      have hlt : optCdfLevel lam * (1 - (1 / 2 : ℝ) ^ ⌊(-a)⁻¹⌋₊) < optCdfLevel lam := by
        nlinarith
      exact hlt.ne ha
    · exact hx1.ne' ha
  let a_seq : ℕ → ℝ := fun k ↦ -(1 / ((k : ℝ) + 1))
  have htend_cdf : Tendsto (fun k : ℕ ↦ cdf P (a_seq k)) atTop (𝓝 (optCdfLevel lam)) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hgeom : Tendsto (fun k : ℕ ↦ optCdfLevel lam * (1 - (1 / 2 : ℝ) ^ (k + 1))) atTop
        (𝓝 (optCdfLevel lam)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (optCdfLevel lam)
    refine hgeom.congr fun k ↦ ?_
    have hk_not_lt : ¬ a_seq k < -1 := by
      dsimp [a_seq]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hk_neg : a_seq k < 0 := neg_neg_of_pos (by positivity)
    have hfloor : ⌊(-(a_seq k))⁻¹⌋₊ = k + 1 := by
      dsimp [a_seq]
      rw [neg_neg, one_div, inv_inv, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
        Nat.floor_natCast]
    rw [cdf_countableDiscreteMeasure hlam (a_seq k), ite_eq_right hk_not_lt, ite_eq_left hk_neg,
      hfloor]
  obtain ⟨hnot_comp, hno_max⟩ :=
    not_isCompact_and_no_maximizer_of_seq hlam a_seq htend_cdf hnmem
  exact ⟨hP_prob, hcount, ⟨S, hS_count, hP_compl⟩, hnot_comp, hno_max⟩

/-- Existential purely atomic denumerable discrete counterexample for the fixed-multiplier threshold
maximization problem: for every `lam > 0`, there exists a Borel probability measure `P` on `ℝ`
concentrated on a countable set of atoms such that `(Set.range (cdf P)).Countable` holds,
`Set.range (cdf P)` is not compact, and `fixedLambdaObj P lam` admits no maximizer `a* ∈ ℝ`. -/
theorem exists_countable_discrete_no_maximizer_fixedLambdaObj {lam : ℝ} (hlam : 0 < lam) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      (Set.range (cdf P)).Countable ∧
      (∃ S : Set ℝ, S.Countable ∧ P Sᶜ = 0) ∧
      ¬ IsCompact (Set.range (cdf P)) ∧
      ¬ ∃ a_star : ℝ, ∀ a : ℝ, fixedLambdaObj P lam a ≤ fixedLambdaObj P lam a_star :=
  ⟨countableDiscreteMeasure lam, countableDiscreteMeasure_no_maximizer_fixedLambdaObj hlam⟩

end ThresholdAttainmentCounterexamples

/-! ### Discrepancy 4: Direction of the critical-multiplier selection inequality -/

section MultiplierSelectionCounterexample

/-- Standard Gaussian counterexample (`P = gaussianReal 0 1`) for the multiplier-selection
inequality direction: the set `{lam : ℝ | 0 < lam ∧ 1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a}` is
nonempty and has infimum `0`, whereas at `lam = 1 > 0` the supremum satisfies
`⨆ a : ℝ, fixedLambdaObj P 1 a < 1 / 2` (and `fixedLambdaObj P 1 a < 1 / 2` for every `a ∈ ℝ`). -/
theorem gaussian_multiplier_selection_counterexample :
    let P : Measure ℝ := gaussianReal 0 1
    IsProbabilityMeasure P ∧
      Continuous (cdf P) ∧
      StrictMono (cdf P) ∧
      {lam : ℝ | 0 < lam ∧ 1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a}.Nonempty ∧
      sInf {lam : ℝ | 0 < lam ∧ 1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a} = 0 ∧
      (0 : ℝ) < 1 ∧
      (⨆ a : ℝ, fixedLambdaObj P 1 a) < 1 / 2 ∧
      ∀ a : ℝ, fixedLambdaObj P 1 a < 1 / 2 := by
  intro P
  have hnoP : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hcontP : Continuous (cdf P) := Measure.continuous_cdf_of_noAtoms P
  have hmonoP : StrictMono (cdf P) := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  obtain ⟨a₁, ha₁⟩ := exists_cdf_gaussianReal_zero_one_eq
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ 1 / 2 < ⨆ a : ℝ, fixedLambdaObj P lam a}
  have hsmall_mem : ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 / 9 → lam ∈ S := by
    intro lam hlam hle
    refine ⟨hlam, ?_⟩
    have h9 : (9 : ℝ) ≤ 1 / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    have hexp_gt : (10 : ℝ) < Real.exp (1 / lam) := by
      linarith [Real.add_one_lt_exp (one_div_pos.2 hlam).ne']
    have hexp_lt : Real.exp (-1 / lam) < 1 / 9 := by
      rw [neg_div, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
    have hexp_pos : 0 < Real.exp (-1 / lam) := Real.exp_pos _
    have hval_gt : 1 / 2 < fixedLambdaObj P lam a₁ := by
      rw [fixedLambdaObj_eq P hlam a₁, ha₁]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    exact hval_gt.trans_le (le_ciSup (bddAbove_range_fixedLambdaObj P hlam) a₁)
  have hS_ne : S.Nonempty := ⟨1 / 9, hsmall_mem (by norm_num) le_rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hsInf : sInf S = 0 := by
    refine le_antisymm ?_ (le_csInf hS_ne fun _ h ↦ h.1.le)
    by_contra hpos
    push Not at hpos
    let lam₀ : ℝ := min (1 / 9) (sInf S / 2)
    have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (half_pos hpos)
    have hlam₀_le9 : lam₀ ≤ 1 / 9 := min_le_left _ _
    have hlam₀_lt : lam₀ < sInf S := (min_le_right _ _).trans_lt (half_lt_self hpos)
    exact hlam₀_lt.not_ge (csInf_le hS_bdd (hsmall_mem hlam₀_pos hlam₀_le9))
  have hopt1_lt : optFixedLambdaVal 1 < 1 / 2 := by
    have he_gt : (1 / 2 : ℝ) < Real.exp (-1 / (2 * (1 : ℝ))) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / (2 * (1 : ℝ))) ≠ 0)
      linarith
    unfold optFixedLambdaVal
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hsup1_le : (⨆ a : ℝ, fixedLambdaObj P 1 a) ≤ optFixedLambdaVal 1 :=
    ciSup_le (fixedLambdaObj_le_optFixedLambdaVal P zero_lt_one)
  have hsup1_lt : (⨆ a : ℝ, fixedLambdaObj P 1 a) < 1 / 2 := hsup1_le.trans_lt hopt1_lt
  have hall1_lt : ∀ a : ℝ, fixedLambdaObj P 1 a < 1 / 2 := fun a ↦
    (fixedLambdaObj_le_optFixedLambdaVal P zero_lt_one a).trans_lt hopt1_lt
  exact ⟨inferInstance, hcontP, hmonoP, hS_ne, hsInf, zero_lt_one, hsup1_lt, hall1_lt⟩

end MultiplierSelectionCounterexample

/-! ### Discrepancy 5: Sublevel infimum versus transition radius in Section 3 reverse sensitivity -/

section StressRadiusSublevelCounterexample

/-- Standard Gaussian counterexample (`P = gaussianReal 0 1`) for the Section 3 critical
Kullback–Leibler stress-radius sublevel infimum: for every target level `p_dag ∈ Set.Ioo (1 / 2) 1`,
the sublevel set `{ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}` contains `(0, 2 * p_dag ^ 2]`,
is nonempty, and has infimum `0`, whereas the transition radius `klStressRadius P p_dag` satisfies
`1 / 2 < klStressRadius P p_dag` and
`klStressRadius P p_dag = sSup {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}`. -/
theorem gaussian_klStressRadius_sublevel_sInf_counterexample {p_dag : ℝ}
    (hp : p_dag ∈ Set.Ioo (1 / 2) 1) :
    let P : Measure ℝ := gaussianReal 0 1
    IsProbabilityMeasure P ∧
      Continuous (cdf P) ∧
      StrictMono (cdf P) ∧
      Set.Ioc 0 (2 * p_dag ^ 2) ⊆ {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag} ∧
      {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}.Nonempty ∧
      sInf {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag} = 0 ∧
      1 / 2 < klStressRadius P p_dag ∧
      klStressRadius P p_dag = sSup {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag} := by
  intro P
  have hnoP : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hcontP : Continuous (cdf P) := Measure.continuous_cdf_of_noAtoms P
  have hmonoP : StrictMono (cdf P) := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hp_pos : 0 < p_dag := by linarith [hp.1]
  have hhalf_lt : 1 / 2 < 2 * p_dag ^ 2 := by nlinarith [hp.1]
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ robustOutperfVal P ε ≤ p_dag}
  have hsub : Set.Ioc 0 (2 * p_dag ^ 2) ⊆ S := by
    rintro ε ⟨hε0, hε_le⟩
    refine ⟨hε0, ?_⟩
    have hpinsker : 2 * robustOutperfVal P ε ^ 2 ≤ ε := two_mul_sq_robustOutperfVal_le P hε0.le
    have hsq : robustOutperfVal P ε ^ 2 ≤ p_dag ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq hp_pos.le).2
  have hS_ne : S.Nonempty := ⟨1 / 2, hsub ⟨by norm_num, hhalf_lt.le⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hsInf : sInf S = 0 := by
    refine le_antisymm ?_ (le_csInf hS_ne fun _ h ↦ h.1.le)
    by_contra hpos
    push Not at hpos
    let ε₀ : ℝ := min (1 / 2) (sInf S / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hpos)
    have hε₀_le : ε₀ ≤ 2 * p_dag ^ 2 := (min_le_left _ _).trans hhalf_lt.le
    have hε₀_lt : ε₀ < sInf S := (min_le_right _ _).trans_lt (half_lt_self hpos)
    exact hε₀_lt.not_ge (csInf_le hS_bdd (hsub ⟨hε₀_pos, hε₀_le⟩))
  have hbounds := klStressRadius_bounds_of_mem_Ioo hcontP hp
  have hgt_half : 1 / 2 < klStressRadius P p_dag := hbounds.1.trans_le hbounds.2.1
  have heq_sSup : klStressRadius P p_dag = sSup S := klStressRadius_eq_sSup_le hcontP hp_pos hp.2
  exact ⟨inferInstance, hcontP, hmonoP, hsub, hS_ne, hsInf, hgt_half, heq_sSup⟩

end StressRadiusSublevelCounterexample

end Papers.arxiv_2509_01346
