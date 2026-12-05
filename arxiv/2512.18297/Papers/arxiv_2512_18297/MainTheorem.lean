module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "Sharp large deviation
   estimates for Gaussian extrema", arXiv:2512.18297, https://arxiv.org/abs/2512.18297. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18297.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Sharp Large Deviation Estimates for Gaussian Extrema (Main Theorem)

Establishes the sharp large-deviation limit
$$\lim_{n\to\infty} \frac{1}{\log n} \log \mathbb{P}(Z_n \in A)
  = -\mathrm{ess\,inf}_{x \in A} \left(x + \frac{x^2}{4}\right)$$
for every Borel subset $A \subset [0, \infty)$ of the positive half-line, both in extended real
arithmetic (`EReal`, covering all Borel subsets including Lebesgue-null sets) and in real
arithmetic (`ℝ`, for every Borel subset of positive Lebesgue measure), together with an explicit
instantiation on the canonical infinite product space of i.i.d. standard normal random variables.

## Main declarations

- `Papers.arxiv_2512_18297.essInf_rateFunction_nonneg`,
  `Papers.arxiv_2512_18297.exists_Icc_inter_sublevel_measure_pos`: essential infimum bounds and
  truncated positive-measure sublevel sets of $I(x) = x + x^2/4$ on Borel subsets
  $A \subset [0, \infty)$.
- `Papers.arxiv_2512_18297.liminf_log_probReal_rescaledMax_ge`,
  `Papers.arxiv_2512_18297.limsup_log_probReal_rescaledMax_le`: matching logarithmic `liminf`
  lower bound and `limsup` upper bound.
- `Papers.arxiv_2512_18297.tendsto_log_probReal_rescaledMax`: main theorem for every Borel subset
  $A \subset [0, \infty)$ with positive Lebesgue measure (`ℝ`-valued).
- `Papers.arxiv_2512_18297.tendsto_log_prob_rescaledMax`: main theorem for every Borel subset
  $A \subset [0, \infty)$ (`EReal`-valued, including Lebesgue-null sets).
- `Papers.arxiv_2512_18297.essInf_rateFunction_Ici`,
  `Papers.arxiv_2512_18297.tendsto_log_probReal_rescaledMax_infinitePi_Ici`,
  `Papers.arxiv_2512_18297.tendsto_log_prob_rescaledMax_infinitePi_Ici`: concrete evaluation
  on $A = [1, \infty)$ for the canonical coordinate sequence on `Measure.infinitePi`.

## Source correspondence

`paper.tex` (`arXiv:2512.18297`):
- Section 1, Theorem 1 (`thm:main`, `eq:LDP`, lines 125–136) and Section 2 proof (lines 379–449):
  `liminf_log_probReal_rescaledMax_ge`, `limsup_log_probReal_rescaledMax_le`,
  `tendsto_log_probReal_rescaledMax`, `tendsto_log_prob_rescaledMax`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_18297

/-! ### Essential infimum properties of the rate function on $A \subset [0, \infty)$ -/

private lemma continuous_rateFunction : Continuous rateFunction := by
  have hfun : rateFunction = fun x : ℝ ↦ x + x ^ 2 / 4 := funext rateFunction_def
  rw [hfun]
  fun_prop

private lemma exists_Icc_inter_measure_pos {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A) :
    ∃ M : ℝ, 0 < M ∧ 0 < volume (A ∩ Set.Icc 0 M) := by
  have hunion : A = ⋃ k : ℕ, A ∩ Set.Icc 0 (k : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨k, hk⟩ := exists_nat_ge x
    exact ⟨k, hx, hA_sub hx, hk⟩
  have hnot_all : ¬ ∀ k : ℕ, volume (A ∩ Set.Icc 0 (k : ℝ)) = 0 := by
    intro hall
    have h0 : volume A = 0 := by
      rw [hunion]
      exact measure_iUnion_null hall
    exact hA_pos.ne' h0
  push Not at hnot_all
  obtain ⟨k, hk⟩ := hnot_all
  refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
  have hsub : A ∩ Set.Icc 0 (k : ℝ) ⊆ A ∩ Set.Icc 0 ((k : ℝ) + 1) := by
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans (by linarith)⟩
  exact (pos_iff_ne_zero.mpr hk).trans_le (measure_mono hsub)

private lemma bddAbove_essInf_rateFunction_set {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A) :
    BddAbove {a : ℝ | (volume.restrict A) {x | rateFunction x < a} = 0} := by
  obtain ⟨M, _, hM_pos⟩ := exists_Icc_inter_measure_pos hA_sub hA_pos
  refine ⟨rateFunction M, fun a ha ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub : A ∩ Set.Icc 0 M ⊆ A ∩ {x | rateFunction x < a} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases eq_or_lt_of_le hx.2.2 with rfl | hxM
    · exact hlt
    · exact (rateFunction_strictMonoOn hx.2.1 (hx.2.1.trans hxM.le) hxM).trans hlt
  have hmeas_lt : MeasurableSet {x : ℝ | rateFunction x < a} :=
    continuous_rateFunction.measurable measurableSet_Iio
  rw [Set.mem_ofPred_eq, Measure.restrict_apply hmeas_lt, Set.inter_comm] at ha
  exact hM_pos.ne' (measure_mono_null hsub ha)

private lemma zero_mem_essInf_rateFunction_set {A : Set ℝ} (hA_sub : A ⊆ Set.Ici 0) :
    0 ∈ {a : ℝ | (volume.restrict A) {x | rateFunction x < a} = 0} := by
  have hmeas_lt : MeasurableSet {x : ℝ | rateFunction x < 0} :=
    continuous_rateFunction.measurable measurableSet_Iio
  rw [Set.mem_ofPred_eq, Measure.restrict_apply hmeas_lt]
  have hemp : {x | rateFunction x < 0} ∩ A = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hlt hxA
    linarith [rateFunction_nonneg (hA_sub hxA)]
  rw [hemp, measure_empty]

/-- Nonnegativity of $\mathrm{ess\,inf}_{x \in A} I(x)$ for every Borel subset
$A \subset [0, \infty)$ of positive Lebesgue measure. -/
theorem essInf_rateFunction_nonneg {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A) :
    0 ≤ essInf rateFunction (volume.restrict A) := by
  rw [essInf_eq_sSup]
  exact le_csSup (bddAbove_essInf_rateFunction_set hA_sub hA_pos)
    (zero_mem_essInf_rateFunction_set hA_sub)

/-- For every Borel subset $A \subset [0, \infty)$ of positive Lebesgue measure and every
$\varepsilon > 0$, there exists $M > 0$ such that
$A \cap [0, M] \cap \{x : I(x) < \mathrm{ess\,inf}_A I + \varepsilon\}$ has positive
Lebesgue measure. -/
theorem exists_Icc_inter_sublevel_measure_pos {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      0 < volume (A ∩ Set.Icc 0 M ∩
        {x | rateFunction x < essInf rateFunction (volume.restrict A) + ε}) := by
  set I_A : ℝ := essInf rateFunction (volume.restrict A)
  set B_ε : Set ℝ := A ∩ {x | rateFunction x < I_A + ε}
  have hmeas_lt : MeasurableSet {x : ℝ | rateFunction x < I_A + ε} :=
    continuous_rateFunction.measurable measurableSet_Iio
  have hB_pos : 0 < volume B_ε := by
    rw [pos_iff_ne_zero]
    intro h0
    have hmem : I_A + ε ∈ {a : ℝ | (volume.restrict A) {x | rateFunction x < a} = 0} := by
      rw [Set.mem_ofPred_eq, Measure.restrict_apply hmeas_lt, Set.inter_comm]
      exact h0
    have hle : I_A + ε ≤ sSup {a : ℝ | (volume.restrict A) {x | rateFunction x < a} = 0} :=
      le_csSup (bddAbove_essInf_rateFunction_set hA_sub hA_pos) hmem
    rw [← essInf_eq_sSup] at hle
    linarith
  obtain ⟨M, hM_pos, hM_meas⟩ :=
    exists_Icc_inter_measure_pos (Set.inter_subset_left.trans hA_sub) hB_pos
  refine ⟨M, hM_pos, ?_⟩
  have heq : A ∩ Set.Icc 0 M ∩ {x | rateFunction x < I_A + ε} = B_ε ∩ Set.Icc 0 M := by
    ext x
    simp only [B_ε, Set.mem_inter_iff]
    tauto
  rwa [heq]

private lemma restrict_sublevel_measure_eq_zero {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ici 0) {ε : ℝ} (hε : 0 < ε) :
    (volume.restrict A) {x | rateFunction x < essInf rateFunction (volume.restrict A) - ε} = 0 := by
  set I_A : ℝ := essInf rateFunction (volume.restrict A)
  have hlt_sSup : I_A - ε < sSup {a : ℝ | (volume.restrict A) {x | rateFunction x < a} = 0} := by
    rw [← essInf_eq_sSup]
    linarith
  obtain ⟨a, ha_mem, ha_gt⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero_mem_essInf_rateFunction_set hA_sub⟩ hlt_sSup
  have hsub : {x : ℝ | rateFunction x < I_A - ε} ⊆ {x : ℝ | rateFunction x < a} :=
    fun x hx ↦ hx.trans ha_gt
  exact measure_mono_null hsub ha_mem

private lemma probReal_rescaledMax_pos_of_volume_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < P.real (rescaledMax X n ⁻¹' A) := by
  obtain ⟨K, _, hK_pos⟩ := exists_Icc_inter_measure_pos hA_sub hA_pos
  set E : Set ℝ := A ∩ Set.Icc 0 K
  have hE_meas : MeasurableSet E := hA.inter measurableSet_Icc
  have hE_int : IntegrableOn (rescaledMaxPDF n) E volume :=
    (continuous_rescaledMaxPDF n).continuousOn.integrableOn_Icc.mono_set Set.inter_subset_right
  have hsupp : Function.support (rescaledMaxPDF n) ∩ E = E := by
    ext x
    simp [(rescaledMaxPDF_pos hn x).ne']
  have hint_pos : 0 < ∫ x in E, rescaledMaxPDF n x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ (rescaledMaxPDF_pos hn x).le) hE_int, hsupp]
    exact hK_pos
  have hprob_E : P.real (rescaledMax X n ⁻¹' E) = ∫ x in E, rescaledMaxPDF n x :=
    probReal_rescaledMax_mem_eq_integral hX_meas hX_law hX_indep hn hE_meas
  exact hint_pos.trans_le (hprob_E.symm.trans_le (measureReal_mono (Set.preimage_mono
    Set.inter_subset_left)))

private lemma eventually_log_probReal_rescaledMax_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (A : Set ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A)) ≤ 0 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hprob_le1 : P.real (rescaledMax X n ⁻¹' A) ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hlog_pos.le)
    (Real.log_nonpos measureReal_nonneg hprob_le1)

/-! ### Matching `liminf` lower bound and `limsup` upper bound -/

private lemma eventually_log_probReal_rescaledMax_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop,
        -essInf rateFunction (volume.restrict A) - 2 * ε +
            Real.log (volume.real (A ∩ Set.Icc 0 M ∩
              {x | rateFunction x < essInf rateFunction (volume.restrict A) + ε})) / Real.log n ≤
          (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A)) := by
  set I_A : ℝ := essInf rateFunction (volume.restrict A)
  obtain ⟨M, hM_pos, hS_pos⟩ := exists_Icc_inter_sublevel_measure_pos hA_sub hA_pos hε
  refine ⟨M, hM_pos, ?_⟩
  set S : Set ℝ := A ∩ Set.Icc 0 M ∩ {x | rateFunction x < I_A + ε}
  have hS_meas : MeasurableSet S :=
    (hA.inter measurableSet_Icc).inter (continuous_rateFunction.measurable measurableSet_Iio)
  have hS_sub_A : S ⊆ A := Set.inter_subset_left.trans Set.inter_subset_left
  have hS_sub_Icc : S ⊆ Set.Icc 0 M := Set.inter_subset_left.trans Set.inter_subset_right
  have hS_lt_top : volume S < ⊤ :=
    (measure_mono hS_sub_Icc).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hS_real_pos : 0 < volume.real S :=
    ENNReal.toReal_pos hS_pos.ne' hS_lt_top.ne
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_log_rescaledMaxPDF M) ε hε
  filter_upwards [eventually_ge_atTop 2, hunif] with n hn hclose
  have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hpt : ∀ x ∈ S, Real.exp ((-I_A - 2 * ε) * Real.log n) ≤ rescaledMaxPDF n x := by
    intro x hxS
    have hxIcc : x ∈ Set.Icc 0 M := hS_sub_Icc hxS
    have hdist := hclose x hxIcc
    rw [Real.dist_eq, abs_lt] at hdist
    have hrate_lt : rateFunction x < I_A + ε := hxS.2
    have hexp_le : -I_A - 2 * ε ≤ (1 / Real.log n) * Real.log (rescaledMaxPDF n x) := by
      linarith [hdist.1]
    have hmul_le : (-I_A - 2 * ε) * Real.log n ≤ Real.log (rescaledMaxPDF n x) := by
      calc
        (-I_A - 2 * ε) * Real.log n
          ≤ ((1 / Real.log n) * Real.log (rescaledMaxPDF n x)) * Real.log n :=
            mul_le_mul_of_nonneg_right hexp_le hlog_pos.le
        _ = Real.log (rescaledMaxPDF n x) := by field_simp [hlog_pos.ne']
    calc
      Real.exp ((-I_A - 2 * ε) * Real.log n)
        ≤ Real.exp (Real.log (rescaledMaxPDF n x)) := Real.exp_le_exp.mpr hmul_le
      _ = rescaledMaxPDF n x := Real.exp_log (rescaledMaxPDF_pos hn x)
  have hint_ge : Real.exp ((-I_A - 2 * ε) * Real.log n) * volume.real S ≤
      ∫ x in S, rescaledMaxPDF n x := by
    have hconst : (∫ _ in S, Real.exp ((-I_A - 2 * ε) * Real.log n)) =
        Real.exp ((-I_A - 2 * ε) * Real.log n) * volume.real S := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := hS_lt_top.ne)) ?_ hS_meas hpt
    exact (continuous_rescaledMaxPDF n).continuousOn.integrableOn_Icc.mono_set hS_sub_Icc
  have hprob_S : P.real (rescaledMax X n ⁻¹' S) = ∫ x in S, rescaledMaxPDF n x :=
    probReal_rescaledMax_mem_eq_integral hX_meas hX_law hX_indep hn hS_meas
  have hprob_mono : P.real (rescaledMax X n ⁻¹' S) ≤ P.real (rescaledMax X n ⁻¹' A) :=
    measureReal_mono (Set.preimage_mono hS_sub_A)
  have hprod_pos : 0 < Real.exp ((-I_A - 2 * ε) * Real.log n) * volume.real S :=
    mul_pos (Real.exp_pos _) hS_real_pos
  have hlog_prob : (-I_A - 2 * ε) * Real.log n + Real.log (volume.real S) ≤
      Real.log (P.real (rescaledMax X n ⁻¹' A)) := by
    calc
      (-I_A - 2 * ε) * Real.log n + Real.log (volume.real S)
        = Real.log (Real.exp ((-I_A - 2 * ε) * Real.log n) * volume.real S) := by
            rw [Real.log_mul (Real.exp_ne_zero _) hS_real_pos.ne', Real.log_exp]
      _ ≤ Real.log (P.real (rescaledMax X n ⁻¹' A)) :=
            Real.log_le_log hprod_pos (hint_ge.trans (hprob_S.symm.trans_le hprob_mono))
  calc
    -I_A - 2 * ε + Real.log (volume.real S) / Real.log n
      = (1 / Real.log n) * ((-I_A - 2 * ε) * Real.log n + Real.log (volume.real S)) := by
          field_simp [hlog_pos.ne']
    _ ≤ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A)) :=
          mul_le_mul_of_nonneg_left hlog_prob (one_div_nonneg.mpr hlog_pos.le)

/-- Logarithmic `liminf` lower bound for every Borel subset $A \subset [0, \infty)$ of positive
Lebesgue measure and every $\varepsilon > 0$. -/
theorem liminf_log_probReal_rescaledMax_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A)
    {ε : ℝ} (hε : 0 < ε) :
    -essInf rateFunction (volume.restrict A) - 2 * ε ≤
      Filter.liminf
        (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) atTop := by
  set I_A : ℝ := essInf rateFunction (volume.restrict A)
  obtain ⟨M, _, hev_ge⟩ :=
    eventually_log_probReal_rescaledMax_ge hX_meas hX_law hX_indep hA hA_sub hA_pos hε
  set S : Set ℝ := A ∩ Set.Icc 0 M ∩ {x | rateFunction x < I_A + ε}
  have hlim_lhs : Tendsto (fun n : ℕ ↦ -I_A - 2 * ε + Real.log (volume.real S) / Real.log n)
      atTop (𝓝 (-I_A - 2 * ε)) := by
    have hlogS : Tendsto (fun n : ℕ ↦ Real.log (volume.real S) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := -I_A - 2 * ε)).add hlogS
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 0)
      (eventually_log_probReal_rescaledMax_nonpos X A)
  calc
    -I_A - 2 * ε = Filter.liminf
        (fun n : ℕ ↦ -I_A - 2 * ε + Real.log (volume.real S) / Real.log n) atTop :=
      hlim_lhs.liminf_eq.symm
    _ ≤ Filter.liminf
        (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) atTop :=
      Filter.liminf_le_liminf hev_ge hlim_lhs.isBoundedUnder_ge hcobdd

/-- Logarithmic `limsup` upper bound for every Borel subset $A \subset [0, \infty)$ of positive
Lebesgue measure and every $\varepsilon > 0$. -/
theorem limsup_log_probReal_rescaledMax_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup
        (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) atTop ≤
      -essInf rateFunction (volume.restrict A) + ε := by
  set I_A : ℝ := essInf rateFunction (volume.restrict A)
  have hI_nonneg : 0 ≤ I_A := essInf_rateFunction_nonneg hA_sub hA_pos
  set M : ℝ := I_A + 1
  have hM_pos : 0 < M := by linarith
  have hrateM_gt : I_A < rateFunction M := by
    rw [rateFunction_def]
    dsimp only [M]
    nlinarith
  have hε2 : 0 < ε / 2 := half_pos hε
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_log_rescaledMaxPDF M)
    (ε / 2) hε2
  have htail_lim := limsup_log_probReal_rescaledMax_gt_le hX_meas hX_law hX_indep hM_pos
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      (1 / Real.log n) * Real.log (P.real {ω | M < rescaledMax X n ω}) < -I_A + ε := by
    have hlt : -rateFunction M < -I_A + ε := by linarith
    exact eventually_lt_of_limsup_lt (htail_lim.trans_lt hlt)
      ⟨0, eventually_log_probReal_rescaledMax_nonpos X (Set.Ioi M)⟩
  have hae_ge : ∀ᵐ x ∂volume, x ∈ A ∩ Set.Icc 0 M → I_A - ε / 2 ≤ rateFunction x := by
    have hnull := restrict_sublevel_measure_eq_zero hA_sub hε2
    have hmeas_lt : MeasurableSet {x : ℝ | rateFunction x < I_A - ε / 2} :=
      continuous_rateFunction.measurable measurableSet_Iio
    rw [Measure.restrict_apply hmeas_lt] at hnull
    have hae := compl_mem_ae_iff.mpr hnull
    filter_upwards [hae] with x hx hxAM
    by_contra hlt
    push Not at hlt
    exact hx ⟨hlt, hxAM.1⟩
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (-I_A + ε) + Real.log (M + 1) / Real.log n)
      atTop (𝓝 (-I_A + ε)) := by
    have hlogM : Tendsto (fun n : ℕ ↦ Real.log (M + 1) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := -I_A + ε)).add hlogM
  have hev_le : (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (-I_A + ε) + Real.log (M + 1) / Real.log n) := by
    filter_upwards [eventually_ge_atTop 2, hunif, htail_ev] with n hn hclose htail
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have hA_split : A ⊆ (A ∩ Set.Icc 0 M) ∪ Set.Ioi M := by
      intro x hxA
      rcases le_or_gt x M with hxM | hxM
      · exact Or.inl ⟨hxA, hA_sub hxA, hxM⟩
      · exact Or.inr hxM
    have hunion_le : P.real (rescaledMax X n ⁻¹' A) ≤
        P.real (rescaledMax X n ⁻¹' (A ∩ Set.Icc 0 M)) + P.real {ω | M < rescaledMax X n ω} := by
      calc
        P.real (rescaledMax X n ⁻¹' A)
          ≤ P.real ((rescaledMax X n ⁻¹' (A ∩ Set.Icc 0 M)) ∪ {ω | M < rescaledMax X n ω}) :=
            measureReal_mono fun ω hω ↦ hA_split hω
        _ ≤ P.real (rescaledMax X n ⁻¹' (A ∩ Set.Icc 0 M)) +
              P.real {ω | M < rescaledMax X n ω} :=
            measureReal_union_le _ _
    have hbulk_le : P.real (rescaledMax X n ⁻¹' (A ∩ Set.Icc 0 M)) ≤
        M * Real.exp ((-I_A + ε) * Real.log n) := by
      have hAM_meas : MeasurableSet (A ∩ Set.Icc 0 M) := hA.inter measurableSet_Icc
      have hIcc_ne_top : volume (Set.Icc 0 M) ≠ ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      have hAM_lt_top : volume (A ∩ Set.Icc 0 M) < ⊤ :=
        (measure_mono Set.inter_subset_right).trans_lt hIcc_ne_top.lt_top
      rw [probReal_rescaledMax_mem_eq_integral hX_meas hX_law hX_indep hn hAM_meas]
      have hint_mono : ∫ x in A ∩ Set.Icc 0 M, rescaledMaxPDF n x ≤
          ∫ _ in A ∩ Set.Icc 0 M, Real.exp ((-I_A + ε) * Real.log n) := by
        refine setIntegral_mono_ae_restrict
          ((continuous_rescaledMaxPDF n).continuousOn.integrableOn_Icc.mono_set
            Set.inter_subset_right)
          (integrableOn_const (hs := hAM_lt_top.ne)) ?_
        refine (ae_restrict_iff' hAM_meas).mpr ?_
        filter_upwards [hae_ge] with x hge hxAM
        have hdist := hclose x hxAM.2
        rw [Real.dist_eq, abs_lt] at hdist
        have hrate_ge := hge hxAM
        have hexp_le : (1 / Real.log n) * Real.log (rescaledMaxPDF n x) ≤ -I_A + ε := by
          linarith [hdist.2]
        have hmul_le : Real.log (rescaledMaxPDF n x) ≤ (-I_A + ε) * Real.log n := by
          calc
            Real.log (rescaledMaxPDF n x)
              = ((1 / Real.log n) * Real.log (rescaledMaxPDF n x)) * Real.log n := by
                  field_simp [hlog_pos.ne']
            _ ≤ (-I_A + ε) * Real.log n := mul_le_mul_of_nonneg_right hexp_le hlog_pos.le
        calc
          rescaledMaxPDF n x = Real.exp (Real.log (rescaledMaxPDF n x)) :=
            (Real.exp_log (rescaledMaxPDF_pos hn x)).symm
          _ ≤ Real.exp ((-I_A + ε) * Real.log n) := Real.exp_le_exp.mpr hmul_le
      have hvol_le : volume.real (A ∩ Set.Icc 0 M) ≤ M := by
        calc
          volume.real (A ∩ Set.Icc 0 M) ≤ volume.real (Set.Icc 0 M) :=
            measureReal_mono Set.inter_subset_right hIcc_ne_top
          _ = M := by simp [Real.volume_real_Icc, hM_pos.le]
      calc
        ∫ x in A ∩ Set.Icc 0 M, rescaledMaxPDF n x
          ≤ ∫ _ in A ∩ Set.Icc 0 M, Real.exp ((-I_A + ε) * Real.log n) := hint_mono
        _ = volume.real (A ∩ Set.Icc 0 M) * Real.exp ((-I_A + ε) * Real.log n) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ M * Real.exp ((-I_A + ε) * Real.log n) :=
            mul_le_mul_of_nonneg_right hvol_le (Real.exp_pos _).le
    have htail_prob_le : P.real {ω | M < rescaledMax X n ω} ≤
        Real.exp ((-I_A + ε) * Real.log n) := by
      have hmul_le : Real.log (P.real {ω | M < rescaledMax X n ω}) ≤ (-I_A + ε) * Real.log n := by
        calc
          Real.log (P.real {ω | M < rescaledMax X n ω})
            = ((1 / Real.log n) * Real.log (P.real {ω | M < rescaledMax X n ω})) * Real.log n := by
                field_simp [hlog_pos.ne']
          _ ≤ (-I_A + ε) * Real.log n := mul_le_mul_of_nonneg_right htail.le hlog_pos.le
      have hgt_pos : 0 < P.real {ω | M < rescaledMax X n ω} := by
        rw [probReal_rescaledMax_gt_eq_one_sub_cdf hX_meas hX_law hX_indep hn M]
        exact sub_pos.mpr (rescaledMaxCDF_lt_one (le_trans (by decide : 1 ≤ 2) hn) M)
      calc
        P.real {ω | M < rescaledMax X n ω}
          = Real.exp (Real.log (P.real {ω | M < rescaledMax X n ω})) :=
            (Real.exp_log hgt_pos).symm
        _ ≤ Real.exp ((-I_A + ε) * Real.log n) := Real.exp_le_exp.mpr hmul_le
    have htot_le : P.real (rescaledMax X n ⁻¹' A) ≤
        (M + 1) * Real.exp ((-I_A + ε) * Real.log n) := by
      linarith
    have hA_prob_pos : 0 < P.real (rescaledMax X n ⁻¹' A) :=
      probReal_rescaledMax_pos_of_volume_pos hX_meas hX_law hX_indep hA hA_sub hA_pos hn
    have hlog_tot : Real.log (P.real (rescaledMax X n ⁻¹' A)) ≤
        (-I_A + ε) * Real.log n + Real.log (M + 1) := by
      calc
        Real.log (P.real (rescaledMax X n ⁻¹' A))
          ≤ Real.log ((M + 1) * Real.exp ((-I_A + ε) * Real.log n)) :=
            Real.log_le_log hA_prob_pos htot_le
        _ = (-I_A + ε) * Real.log n + Real.log (M + 1) := by
            rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
            ring
    calc
      (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))
        ≤ (1 / Real.log n) * ((-I_A + ε) * Real.log n + Real.log (M + 1)) :=
          mul_le_mul_of_nonneg_left hlog_tot (one_div_nonneg.mpr hlog_pos.le)
      _ = (-I_A + ε) + Real.log (M + 1) / Real.log n := by
          field_simp [hlog_pos.ne']
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) := by
    obtain ⟨M₀, _, hge₀⟩ :=
      eventually_log_probReal_rescaledMax_ge hX_meas hX_law hX_indep hA hA_sub hA_pos zero_lt_one
    set S₀ : Set ℝ := A ∩ Set.Icc 0 M₀ ∩ {x | rateFunction x < I_A + 1}
    have hlogS₀ : Tendsto (fun n : ℕ ↦ Real.log (volume.real S₀) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -I_A - 3) ?_
    filter_upwards [hge₀, hlogS₀.eventually (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0))]
      with n h1 h2
    linarith
  calc
    Filter.limsup
        (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))) atTop
      ≤ Filter.limsup (fun n : ℕ ↦ (-I_A + ε) + Real.log (M + 1) / Real.log n) atTop :=
        Filter.limsup_le_limsup hev_le hcobdd hlim_rhs.isBoundedUnder_le
    _ = -I_A + ε := hlim_rhs.limsup_eq

/-! ### Main sharp large deviation theorems -/

/-- **Main Theorem (positive-measure Borel subsets, `ℝ`-valued)**: for i.i.d. standard normal
random variables $(X_i)_{i \in \mathbb{N}}$ and every Borel subset $A \subset [0, \infty)$ of
positive Lebesgue measure,
$$\lim_{n\to\infty} \frac{1}{\log n} \log \mathbb{P}(Z_n \in A)
  = -\mathrm{ess\,inf}_{x \in A} \left(x + \frac{x^2}{4}\right).$$ -/
theorem tendsto_log_probReal_rescaledMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A) :
    Tendsto
      (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A)))
      atTop (𝓝 (-essInf rateFunction (volume.restrict A))) := by
  set I_A : ℝ := essInf rateFunction (volume.restrict A)
  let u : ℕ → ℝ := fun n ↦ (1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A))
  have hliminf : -I_A ≤ Filter.liminf u atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have h := liminf_log_probReal_rescaledMax_ge hX_meas hX_law hX_indep hA hA_sub hA_pos hε2
    linarith
  have hlimsup : Filter.limsup u atTop ≤ -I_A := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact limsup_log_probReal_rescaledMax_le hX_meas hX_law hX_indep hA hA_sub hA_pos hε
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨0, eventually_log_probReal_rescaledMax_nonpos X A⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop u := by
    obtain ⟨M₀, _, hge₀⟩ :=
      eventually_log_probReal_rescaledMax_ge hX_meas hX_law hX_indep hA hA_sub hA_pos zero_lt_one
    set S₀ : Set ℝ := A ∩ Set.Icc 0 M₀ ∩ {x | rateFunction x < I_A + 1}
    have hlogS₀ : Tendsto (fun n : ℕ ↦ Real.log (volume.real S₀) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine ⟨-I_A - 3, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hge₀, hlogS₀.eventually (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0))]
      with n h1 h2
    dsimp only [u]
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_above hbdd_below

private lemma coe_essInf_rateFunction_eq {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ici 0) (hA_pos : 0 < volume A) :
    ((essInf rateFunction (volume.restrict A) : ℝ) : EReal) =
      essInf (fun x ↦ (rateFunction x : EReal)) (volume.restrict A) := by
  rw [essInf_eq_sSup, essInf_eq_sSup]
  set S_R : Set ℝ := {a : ℝ | (volume.restrict A) {x | rateFunction x < a} = 0}
  set S_E : Set EReal := {a : EReal | (volume.restrict A) {x | (rateFunction x : EReal) < a} = 0}
  have hmem_iff : ∀ a : ℝ, (a : EReal) ∈ S_E ↔ a ∈ S_R := by
    intro a
    simp only [S_E, S_R, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]
  have h0_mem : 0 ∈ S_R := zero_mem_essInf_rateFunction_set hA_sub
  have hbdd := bddAbove_essInf_rateFunction_set hA_sub hA_pos
  apply le_antisymm
  · cases htop : sSup S_E with
    | bot =>
      have h0E : (0 : EReal) ∈ S_E := (hmem_iff 0).mpr h0_mem
      have hle := le_sSup h0E
      rw [htop] at hle
      exact absurd hle (by simp)
    | top => exact le_top
    | coe b =>
      rw [EReal.coe_le_coe_iff]
      refine csSup_le ⟨0, h0_mem⟩ fun a ha ↦ ?_
      have hle := le_sSup ((hmem_iff a).mpr ha)
      rw [htop, EReal.coe_le_coe_iff] at hle
      exact hle
  · refine sSup_le fun c hc ↦ ?_
    cases c with
    | bot => exact bot_le
    | top =>
      exfalso
      have huniv : {x : ℝ | (rateFunction x : EReal) < ⊤} = Set.univ := by
        ext x
        simp [EReal.coe_lt_top]
      simp only [S_E, Set.mem_ofPred_eq, huniv, Measure.restrict_apply_univ] at hc
      exact hA_pos.ne' hc
    | coe a =>
      rw [EReal.coe_le_coe_iff]
      exact le_csSup hbdd ((hmem_iff a).mp hc)

/-- **Main Theorem (all Borel subsets of $[0, \infty)$, `EReal`-valued)**: for i.i.d. standard
normal random variables $(X_i)_{i \in \mathbb{N}}$ and every Borel subset $A \subset [0, \infty)$
(including Lebesgue-null sets, where both sides equal $-\infty$),
$$\lim_{n\to\infty} \frac{\log \mathbb{P}(Z_n \in A)}{\log n}
  = -\mathrm{ess\,inf}_{x \in A} \left(x + \frac{x^2}{4}\right).$$ -/
theorem tendsto_log_prob_rescaledMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ici 0) :
    Tendsto
      (fun n : ℕ ↦ ENNReal.log (P (rescaledMax X n ⁻¹' A)) / (Real.log n : EReal))
      atTop (𝓝 (-essInf (fun x ↦ (rateFunction x : EReal)) (volume.restrict A))) := by
  by_cases hA_zero : volume A = 0
  · have hres_zero : volume.restrict A = 0 := Measure.restrict_eq_zero.mpr hA_zero
    have hrhs : -essInf (fun x ↦ (rateFunction x : EReal)) (volume.restrict A) = ⊥ := by
      rw [hres_zero, essInf_measure_zero, EReal.neg_top]
    rw [hrhs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have hreal_zero : P.real (rescaledMax X n ⁻¹' A) = 0 := by
      rw [probReal_rescaledMax_mem_eq_integral hX_meas hX_law hX_indep hn hA, hres_zero,
        integral_zero_measure]
    have hmeas_zero : P (rescaledMax X n ⁻¹' A) = 0 :=
      (ENNReal.toReal_eq_zero_iff (x := P (rescaledMax X n ⁻¹' A))).mp hreal_zero |>.resolve_right
        (measure_ne_top P _)
    rw [hmeas_zero, ENNReal.log_zero,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hlog_pos) (EReal.coe_ne_top _)]
  · have hA_pos : 0 < volume A := pos_iff_ne_zero.mpr hA_zero
    have hreal_lim := tendsto_log_probReal_rescaledMax hX_meas hX_law hX_indep hA hA_sub hA_pos
    have hcoe_lim : Tendsto
        (fun n : ℕ ↦
          (((1 / Real.log n) * Real.log (P.real (rescaledMax X n ⁻¹' A)) : ℝ) : EReal))
        atTop (𝓝 ((-essInf rateFunction (volume.restrict A) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hreal_lim
    rw [EReal.coe_neg, coe_essInf_rateFunction_eq hA_sub hA_pos] at hcoe_lim
    refine hcoe_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hprob_pos : 0 < P.real (rescaledMax X n ⁻¹' A) :=
      probReal_rescaledMax_pos_of_volume_pos hX_meas hX_law hX_indep hA hA_sub hA_pos hn
    rw [Measure.real, ENNReal.log_pos_real' hprob_pos, ← EReal.coe_div]
    congr 1
    ring_nf

/-! ### Intended-domain non-vacuity and concrete evaluation on $[a, \infty)$ -/

/-- For every $a \ge 0$, the essential infimum of $I(x) = x + x^2 / 4$ on $A = [a, \infty)$ equals
$I(a) = a + a^2 / 4$. -/
theorem essInf_rateFunction_Ici {a : ℝ} (ha : 0 ≤ a) :
    essInf rateFunction (volume.restrict (Set.Ici a)) = rateFunction a := by
  have hA_sub : Set.Ici a ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr ha
  have hA_pos : 0 < volume (Set.Ici a) := by
    rw [Real.volume_Ici]
    exact WithTop.top_pos
  rw [essInf_eq_sSup]
  apply le_antisymm
  · refine csSup_le ⟨0, zero_mem_essInf_rateFunction_set hA_sub⟩ fun r hr ↦ ?_
    · by_contra hgt
      push Not at hgt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp
        continuous_rateFunction.continuousAt (r - rateFunction a) (sub_pos.mpr hgt)
      have hsub : Set.Ioo a (a + δ) ⊆ {x | rateFunction x < r} ∩ Set.Ici a := by
        intro x hx
        refine ⟨?_, hx.1.le⟩
        simp only [Set.mem_ofPred_eq]
        have hdist : dist x a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
          linarith [hx.2]
        have hf := hball hdist
        rw [Real.dist_eq, abs_lt] at hf
        linarith [hf.2]
      have hmeas_lt : MeasurableSet {x : ℝ | rateFunction x < r} :=
        continuous_rateFunction.measurable measurableSet_Iio
      rw [Set.mem_ofPred_eq, Measure.restrict_apply hmeas_lt] at hr
      have hpos_ioo : 0 < volume (Set.Ioo a (a + δ)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hpos_ioo.ne' (measure_mono_null hsub hr)
  · refine le_csSup (bddAbove_essInf_rateFunction_set hA_sub hA_pos) ?_
    have hmeas_lt : MeasurableSet {x : ℝ | rateFunction x < rateFunction a} :=
      continuous_rateFunction.measurable measurableSet_Iio
    rw [Set.mem_ofPred_eq, Measure.restrict_apply hmeas_lt]
    have hemp : {x | rateFunction x < rateFunction a} ∩ Set.Ici a = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hlt hxa
      exact not_lt_of_ge (rateFunction_strictMonoOn.monotoneOn ha (ha.trans hxa) hxa) hlt
    rw [hemp, measure_empty]

/-- Concrete instantiation on the canonical infinite product space
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` for the Borel half-line $A = [1, \infty)$,
confirming joint satisfiability of all hypotheses and yielding the sharp decay exponent $-5 / 4$. -/
theorem tendsto_log_probReal_rescaledMax_infinitePi_Ici :
    Tendsto
      (fun n : ℕ ↦
        (1 / Real.log n) *
          Real.log ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).real
            (rescaledMax (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) n ⁻¹' Set.Ici 1)))
      atTop (𝓝 (-5 / 4 : ℝ)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) i }
  have hX_indep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hA_pos : 0 < volume (Set.Ici (1 : ℝ)) := by
    rw [Real.volume_Ici]
    exact WithTop.top_pos
  have hlim := tendsto_log_probReal_rescaledMax hX_meas hX_law hX_indep measurableSet_Ici
    (Set.Ici_subset_Ici.mpr zero_le_one) hA_pos
  have hess : -essInf rateFunction (volume.restrict (Set.Ici (1 : ℝ))) = (-5 / 4 : ℝ) := by
    rw [essInf_rateFunction_Ici zero_le_one, rateFunction_def]
    norm_num
  rwa [hess] at hlim

/-- Concrete `EReal`-valued instantiation of `tendsto_log_prob_rescaledMax` on the canonical
infinite product space `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` for $A = [1, \infty)$,
confirming joint satisfiability of all hypotheses of the general Borel main theorem. -/
theorem tendsto_log_prob_rescaledMax_infinitePi_Ici :
    Tendsto
      (fun n : ℕ ↦
        ENNReal.log ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
          (rescaledMax (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) n ⁻¹' Set.Ici 1)) /
          (Real.log n : EReal))
      atTop (𝓝 (((-5 / 4 : ℝ) : EReal))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) i }
  have hX_indep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hA_sub : Set.Ici (1 : ℝ) ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr zero_le_one
  have hA_pos : 0 < volume (Set.Ici (1 : ℝ)) := by
    rw [Real.volume_Ici]
    exact WithTop.top_pos
  have hlim := tendsto_log_prob_rescaledMax hX_meas hX_law hX_indep measurableSet_Ici hA_sub
  have hess : -essInf (fun x ↦ (rateFunction x : EReal)) (volume.restrict (Set.Ici (1 : ℝ))) =
      ((-5 / 4 : ℝ) : EReal) := by
    rw [← coe_essInf_rateFunction_eq hA_sub hA_pos, essInf_rateFunction_Ici zero_le_one,
      rateFunction_def, ← EReal.coe_neg]
    norm_num
  rwa [hess] at hlim

end Papers.arxiv_2512_18297
