module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02647.ClassicalStats
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Geometric and Circular UMP Tests, Sided Discrete `p`-Values, and Binomial Symmetry

Exact likelihood-ratio and uniformly most powerful (`UMP`) optimality for geometric and circular
wrapped-exponential data, iterative minimum-mass peeling for two-sided discrete `p`-values with
its `Binomial(2k, 1/2)` specialization, and finite-support cumulative reversal duality with
`Binomial(m, θ)` variance symmetries from Contador and Wu (`arXiv:2508.02647v1`), proved under
standard Lean axioms.

## Main declarations
* `geomOneMeasure`, `geomSampleMeasure`, `geomSampleRealMeasure`, `geomRightPVal`, `geomLeftPVal`,
  `geomLeftCdfSeq`, `isUMPTest_fisherStat_geomRightPVal`,
  `isUMPTest_neg_pearsonStat_geomLeftPVal`.
* `circDist`, `circNormConst`, `circPMF`, `circMeasure`, `circSampleMeasure`, `circPVal`,
  `isUMPTest_neg_edgingtonStat_circPVal`.
* `twoSidedPVal`, `twoSidedRemSet`, `twoSidedCdfSeq`, `isDiscretePValueSeq_twoSidedCdfSeq`,
  `map_twoSidedPVal_eq_discretePValueMeasure`, `binomHalf_twoSided_properties`.
* `revCdfSeq`, `binomLeftCdfSeq`, `binomLeftPVal`,
  `pearsonNu_binomLeftCdfSeq_eq_fisherNu_one_sub`.

## Source correspondence
* `main.tex:527-543`, `main.tex:604-620`, `main.tex:964-993`
  (`\label{sec:p_sided}`, Algorithm 1), `main.tex:1185, 1199-1203` (`\label{sec:bin}`, Appendix E).

## Formalization Notes
None in this module.
-/

public section
namespace Papers.arxiv_2508_02647
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal unitInterval

/-! ### Countable-space Karlin–Rubin and finite-support helpers -/

private lemma countable_eq_withDensity {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ = Measure.count.withDensity (fun x ↦ ENNReal.ofReal (μ.real {x})) :=
  Measure.ext_of_singleton fun x ↦ by
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
      Measure.count_singleton, mul_one, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ {x})]

private lemma countable_excess_power {X : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (T : X → ℝ) (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁]
    (hmlr : ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ ∀ x, P₁.real {x} = g (T x) * P₀.real {x})
    (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    testPower (statThresholdTest T t γ) P₀ ≤ testPower (statThresholdTest T t γ) P₁ ∧
      ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ testPower (statThresholdTest T t γ) P₀ →
        testPower φ P₁ ≤ testPower (statThresholdTest T t γ) P₁ := by
  have hint : ∀ (P : Measure X) [IsProbabilityMeasure P],
      Integrable (fun x ↦ P.real {x}) .count := fun P _ ↦
    ⟨Measurable.of_discrete.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)).mpr <| by
        have hu := (congrArg (· univ) (countable_eq_withDensity P)).symm.trans measure_univ
        rw [withDensity_apply _ .univ, Measure.restrict_univ] at hu
        exact hu.trans_lt ENNReal.one_lt_top⟩
  have hrep : ∀ (P : Measure X) [IsProbabilityMeasure P] (ψ : X → ℝ),
      testPower ψ P = ∫ x, ψ x * P.real {x} ∂Measure.count := fun P _ ψ ↦ by
    conv_lhs => rw [countable_eq_withDensity P]
    exact testPower_withDensity_ofReal .count .of_discrete (fun _ ↦ measureReal_nonneg) ψ
  obtain ⟨g, hg_mono, hg_nn, hg_eq⟩ := hmlr
  have hex : ∀ {φ}, IsRandomizedTest φ → g t * (testPower (statThresholdTest T t γ) P₀ -
      testPower φ P₀) ≤ testPower (statThresholdTest T t γ) P₁ - testPower φ P₁ := fun hφ ↦
    statThresholdTest_excess_power_le .of_discrete (fun _ ↦ measureReal_nonneg) (hint P₀)
      (hint P₁) (fun ψ _ ↦ hrep P₀ ψ) (fun ψ _ ↦ hrep P₁ ψ) hg_mono
      (Filter.Eventually.of_forall hg_eq) t hγ hφ
  refine ⟨?_, fun φ hφ hs ↦ by linarith [hex hφ, mul_nonneg (hg_nn t) (sub_nonneg.mpr hs)]⟩
  let c := testPower (statThresholdTest T t γ) P₀
  have hc := hex (isRandomizedTest_const
    ((isRandomizedTest_statThresholdTest (.of_discrete : Measurable T) t hγ).testPower_mem_Icc
      P₀))
  rw [testPower_const, probReal_univ, mul_one, testPower_const, probReal_univ, mul_one] at hc
  change g t * (c - c) ≤ testPower (statThresholdTest T t γ) P₁ - c at hc; linarith

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (S : Finset ι)
    (μ : ι → Measure X) {s : Set X} (hs : MeasurableSet s) :
    (∑ i ∈ S, μ i) s = ∑ i ∈ S, μ i s := by
  rw [← Measure.sum_coe_finset, Measure.sum_apply _ hs, tsum_fintype,
    Finset.sum_coe_sort S (fun i ↦ μ i s)]

private lemma sum_ofReal_dirac_apply {X ι : Type*} [MeasurableSpace X] (S : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (f : ι → X) {s : Set X} (hs : MeasurableSet s) :
    (∑ i ∈ S, ENNReal.ofReal (w i) • Measure.dirac (f i)) s =
      ENNReal.ofReal (∑ i ∈ S, s.indicator (fun _ ↦ w i) (f i)) := by
  rw [measure_finset_sum_apply _ _ hs, ENNReal.ofReal_sum_of_nonneg fun i hi ↦
    Set.indicator_nonneg (fun _ _ ↦ hw i hi) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : f i ∈ s <;> simp [Measure.dirac_apply' _ hs, hi]

private lemma discretePValueMeasure_eq_sum_range {F : ℕ → ℝ} {M : ℕ} (hM : ∀ k ≥ M, F k = 1) :
    discretePValueMeasure F =
      ∑ k ∈ Finset.range M, ENNReal.ofReal (F (k + 1) - F k) • Measure.dirac (F (k + 1)) := by
  ext s hs; rw [discretePValueMeasure_def, Measure.sum_apply _ hs,
    measure_finset_sum_apply _ _ hs, tsum_eq_sum fun k hk ↦ by
      have hmk : M ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
      rw [hM k hmk, hM (k + 1) (by omega)]; simp]

/-! ### Geometric likelihood ratio and Fisher/Pearson UMP optimality -/

/-- The 1-indexed geometric law on `{1, 2, ...} ⊆ ℕ` with success parameter `p : unitInterval`. -/
noncomputable def geomOneMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map (· + 1)
theorem geomOneMeasure_def (p : unitInterval) :
    geomOneMeasure p = (geometricMeasure p).map (· + 1) := by rfl
instance isProbabilityMeasure_geomOneMeasure (p : unitInterval) :
    IsProbabilityMeasure (geomOneMeasure p) := by
  rw [geomOneMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The `n`-sample i.i.d. product law on `Fin n → ℕ` of 1-indexed geometric observations. -/
noncomputable def geomSampleMeasure (n : ℕ) (p : unitInterval) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ ↦ geomOneMeasure p
theorem geomSampleMeasure_def (n : ℕ) (p : unitInterval) :
    geomSampleMeasure n p = Measure.pi fun _ ↦ geomOneMeasure p := by rfl
instance isProbabilityMeasure_geomSampleMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (geomSampleMeasure n p) := by rw [geomSampleMeasure_def]; infer_instance

/-- Real-parameterized `n`-sample 1-indexed geometric product law via `Set.projIcc 0 1`. -/
noncomputable def geomSampleRealMeasure (n : ℕ) (p : ℝ) : Measure (Fin n → ℕ) :=
  geomSampleMeasure n (Set.projIcc 0 1 zero_le_one p)
theorem geomSampleRealMeasure_def (n : ℕ) (p : ℝ) :
    geomSampleRealMeasure n p = geomSampleMeasure n (Set.projIcc 0 1 zero_le_one p) := by rfl
@[simp] theorem geomSampleRealMeasure_coe (n : ℕ) (p : unitInterval) :
    geomSampleRealMeasure n (p : ℝ) = geomSampleMeasure n p := by
  rw [geomSampleRealMeasure_def, Set.projIcc_val]
instance isProbabilityMeasure_geomSampleRealMeasure (n : ℕ) (p : ℝ) :
    IsProbabilityMeasure (geomSampleRealMeasure n p) := by
  rw [geomSampleRealMeasure_def]; infer_instance

@[simp] theorem geomOneMeasure_singleton_zero (p : unitInterval) : geomOneMeasure p {0} = 0 := by
  rw [geomOneMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    show (· + 1) ⁻¹' ({0} : Set ℕ) = ∅ by ext k; simp, measure_empty]

theorem geomOneMeasure_singleton_of_one_le {p : unitInterval} (hp : p ≠ 0) {x : ℕ} (hx : 1 ≤ x) :
    geomOneMeasure p {x} = ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ (x - 1)) := by
  rw [geomOneMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton x),
    show (· + 1) ⁻¹' ({x} : Set ℕ) = {x - 1} by ext k; simp; omega,
    geometricMeasure_singleton hp (x - 1), mul_comm]

theorem geomSampleMeasure_real_singleton (n : ℕ) {p : unitInterval} (hp : p ≠ 0) (x : Fin n → ℕ) :
    (geomSampleMeasure n p).real {x} =
      if ∀ j, 1 ≤ x j then ∏ j, ((p : ℝ) * (1 - (p : ℝ)) ^ (x j - 1)) else 0 := by
  rw [Measure.real, geomSampleMeasure_def,
    show ({x} : Set (Fin n → ℕ)) = Set.univ.pi fun j ↦ {x j} by ext y; simp [funext_iff],
    Measure.pi_pi]
  by_cases hx : ∀ j, 1 ≤ x j
  · have hnn : ∀ j ∈ Finset.univ, 0 ≤ (p : ℝ) * (1 - (p : ℝ)) ^ (x j - 1) := fun j _ ↦ by
      rw [mul_comm]; exact geometricMeasure_nonneg p (x j - 1)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Finset.prod_congr rfl fun j _ ↦ geomOneMeasure_singleton_of_one_le hp (hx j),
      ← ENNReal.ofReal_prod_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.prod_nonneg hnn)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]; push Not at hx; obtain ⟨j₀, hj₀⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [show x j₀ = 0 by omega]),
      ENNReal.toReal_zero]

theorem geom_null_alt_lr_eq {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    {x : ℕ} (hx : 1 ≤ x) : (p₀ * (1 - p₀) ^ (x - 1)) / (p₁ * (1 - p₁) ^ (x - 1)) =
      (p₀ * (1 - p₁)) / (p₁ * (1 - p₀)) * ((1 - p₀) / (1 - p₁)) ^ x := by
  cases x with
  | zero => omega
  | succ k =>
    have := sub_ne_zero.mpr hp₀.2.ne'; have := sub_ne_zero.mpr hp₁.2.ne'; have := hp₁.1.ne'
    simp only [Nat.add_sub_cancel, pow_succ, div_pow]; field_simp

theorem strictMonoOn_geom_null_alt_lr_iff {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun x : ℕ ↦ (p₀ * (1 - p₁)) / (p₁ * (1 - p₀)) * ((1 - p₀) / (1 - p₁)) ^ x)
      {x : ℕ | 1 ≤ x} ↔ p₀ < p₁ := by
  have hc := div_pos (mul_pos hp₀.1 (sub_pos.mpr hp₁.2)) (mul_pos hp₁.1 (sub_pos.mpr hp₀.2))
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  refine ⟨fun hmono ↦ ?_, fun hlt a _ b _ hab ↦
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ((one_lt_div h1p₁).mpr (by linarith)) hab) hc⟩
  have hpow := lt_of_mul_lt_mul_left
    (hmono (by simp : 1 ∈ {x : ℕ | 1 ≤ x}) (by simp : 2 ∈ {x : ℕ | 1 ≤ x}) (by omega)) hc.le
  have hr_pos : 0 < (1 - p₀) / (1 - p₁) := div_pos (sub_pos.mpr hp₀.2) h1p₁
  linarith [(one_lt_div h1p₁).mp (by nlinarith : 1 < (1 - p₀) / (1 - p₁))]

/-- Right-sided 1-indexed geometric `p`-value `(1 - p₀)^(x - 1)`. -/
noncomputable def geomRightPVal (p₀ : ℝ) (x : ℕ) : ℝ := (1 - p₀) ^ (x - 1)
theorem geomRightPVal_def (p₀ : ℝ) (x : ℕ) : geomRightPVal p₀ x = (1 - p₀) ^ (x - 1) := by rfl
/-- Left-sided 1-indexed geometric `p`-value `1 - (1 - p₀)^x`. -/
noncomputable def geomLeftPVal (p₀ : ℝ) (x : ℕ) : ℝ := 1 - (1 - p₀) ^ x
theorem geomLeftPVal_def (p₀ : ℝ) (x : ℕ) : geomLeftPVal p₀ x = 1 - (1 - p₀) ^ x := by rfl
/-- Cumulative support sequence `F_k = 1 - (1 - p₀)^k` of the left-sided geometric `p`-value. -/
noncomputable def geomLeftCdfSeq (p₀ : ℝ) (k : ℕ) : ℝ := 1 - (1 - p₀) ^ k
theorem geomLeftCdfSeq_def (p₀ : ℝ) (k : ℕ) : geomLeftCdfSeq p₀ k = 1 - (1 - p₀) ^ k := by rfl

theorem isDiscretePValueSeq_geomLeftCdfSeq {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    IsDiscretePValueSeq (geomLeftCdfSeq p₀) := by
  have hq0 : 0 < 1 - p₀ := sub_pos.mpr hp₀.2; have hq1 : 1 - p₀ < 1 := by linarith [hp₀.1]
  rw [isDiscretePValueSeq_iff]
  refine ⟨by simp [geomLeftCdfSeq_def], fun j k hjk ↦ ?_, ?_, fun k _ ↦ ?_⟩
  · simp only [geomLeftCdfSeq_def]
    exact sub_le_sub_left (pow_le_pow_of_le_one hq0.le hq1.le hjk) 1
  · rw [show geomLeftCdfSeq p₀ = fun k ↦ 1 - (1 - p₀) ^ k from funext (geomLeftCdfSeq_def p₀)]
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  · simp only [geomLeftCdfSeq_def]
    exact sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.lt_succ_self k)) 1

theorem map_geomLeftPVal_eq_discretePValueMeasure {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) ∈ Ioo (0 : ℝ) 1) : (geomOneMeasure p₀).map (geomLeftPVal (p₀ : ℝ)) =
      discretePValueMeasure (geomLeftCdfSeq (p₀ : ℝ)) := by
  rw [geomOneMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    geometricMeasure_eq (fun h ↦ by simp [h] at hp₀), Measure.map_sum (by fun_prop),
    discretePValueMeasure_def]
  refine congrArg Measure.sum (funext fun k ↦ ?_)
  rw [Measure.map_smul, Measure.map_dirac' .of_discrete]
  · congr 2; simp only [geomLeftCdfSeq_def, pow_succ]; ring
  · exact Measurable.of_discrete.aemeasurable

theorem sum_eq_add_fisherStat_geomRightPVal {n : ℕ} {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    {x : Fin n → ℕ} (hx : ∀ j, 1 ≤ x j) : (∑ j, (x j : ℝ)) =
      (n : ℝ) + fisherStat (fun j ↦ geomRightPVal p₀ (x j)) / (-2 * Real.log (1 - p₀)) := by
  have hlog : Real.log (1 - p₀) < 0 := Real.log_neg (sub_pos.mpr hp₀.2) (by linarith [hp₀.1])
  have hsum : -2 * ∑ j, Real.log (geomRightPVal p₀ (x j)) =
      (-2 * Real.log (1 - p₀)) * ((∑ j, (x j : ℝ)) - (n : ℝ)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [geomRightPVal_def, Real.log_pow, Nat.cast_sub (hx j), Nat.cast_one]]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]; ring
  rw [fisherStat_def, hsum, mul_div_cancel_left₀ _ (by linarith)]; ring

theorem sum_eq_pearsonStat_geomLeftPVal {n : ℕ} {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (x : Fin n → ℕ) : (∑ j, (x j : ℝ)) =
      pearsonStat (fun j ↦ geomLeftPVal p₀ (x j)) / (-2 * Real.log (1 - p₀)) := by
  have hlog : Real.log (1 - p₀) < 0 := Real.log_neg (sub_pos.mpr hp₀.2) (by linarith [hp₀.1])
  have hsum : -2 * ∑ j, Real.log (1 - geomLeftPVal p₀ (x j)) =
      (-2 * Real.log (1 - p₀)) * ∑ j, (x j : ℝ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [geomLeftPVal_def, sub_sub_cancel, Real.log_pow],
      ← Finset.sum_mul]; ring
  rw [pearsonStat_def, hsum, mul_div_cancel_left₀ _ (by linarith)]

private lemma geom_mlr_of_affine {n : ℕ} {q₀ q₁ : ℝ} (a b : ℝ) (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1)
    (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (T : (Fin n → ℕ) → ℝ)
    (haff : ∀ x : Fin n → ℕ, (∀ j, 1 ≤ x j) → (∑ j, (x j : ℝ)) = a * T x + b)
    (hslope : 0 ≤ (Real.log (1 - q₁) - Real.log (1 - q₀)) * a) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ ∀ x : Fin n → ℕ,
      (geomSampleRealMeasure n q₁).real {x} =
        g (T x) * (geomSampleRealMeasure n q₀).real {x} := by
  have hexp_pmf : ∀ {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : Fin n → ℕ),
      (geomSampleRealMeasure n p).real {x} = if ∀ j, 1 ≤ x j then
        (p / (1 - p)) ^ n * Real.exp (Real.log (1 - p) * ∑ j, (x j : ℝ)) else 0 :=
    fun {p} hp x ↦ by
      let pu : unitInterval := ⟨p, hp.1.le, hp.2.le⟩
      rw [show p = (pu : ℝ) from rfl, geomSampleRealMeasure_coe,
        geomSampleMeasure_real_singleton n (fun h ↦ hp.1.ne' (congrArg Subtype.val h))]
      split_ifs with hx
      · have h1p : 0 < 1 - p := sub_pos.mpr hp.2
        have hfac : ∀ j, p * (1 - p) ^ (x j - 1) =
            (p / (1 - p)) * Real.exp (Real.log (1 - p) * (x j : ℝ)) := fun j ↦ by
          cases hxj : x j with
          | zero => have := hx j; omega
          | succ k =>
            rw [Nat.add_sub_cancel, ← Real.rpow_natCast (1 - p) k, Real.rpow_def_of_pos h1p,
              Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, Real.exp_log h1p]
            field_simp [h1p.ne']
        simp_rw [pu, hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
      · rfl
  have hb0 := div_nonneg (mul_nonneg hq₁.1.le (sub_nonneg.mpr hq₀.2.le))
    (mul_nonneg hq₀.1.le (sub_nonneg.mpr hq₁.2.le))
  refine ⟨fun u ↦ (q₁ * (1 - q₀) / (q₀ * (1 - q₁))) ^ n *
      Real.exp (((Real.log (1 - q₁) - Real.log (1 - q₀)) * a) * u +
        (Real.log (1 - q₁) - Real.log (1 - q₀)) * b),
    fun u v huv ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left huv hslope])) (pow_nonneg hb0 _),
    fun _ ↦ mul_nonneg (pow_nonneg hb0 _) (Real.exp_pos _).le, fun x ↦ ?_⟩
  rw [hexp_pmf hq₁, hexp_pmf hq₀]; split_ifs with hx
  · dsimp only
    have hpow : (q₁ * (1 - q₀) / (q₀ * (1 - q₁))) ^ n * (q₀ / (1 - q₀)) ^ n =
        (q₁ / (1 - q₁)) ^ n := by
      rw [← mul_pow]; congr 1
      have := hq₀.1.ne'; have := (sub_pos.mpr hq₀.2).ne'; have := (sub_pos.mpr hq₁.2).ne'
      field_simp
    have hexp : Real.exp (((Real.log (1 - q₁) - Real.log (1 - q₀)) * a) * T x +
          (Real.log (1 - q₁) - Real.log (1 - q₀)) * b) *
        Real.exp (Real.log (1 - q₀) * ∑ j, (x j : ℝ)) =
        Real.exp (Real.log (1 - q₁) * ∑ j, (x j : ℝ)) := by
      rw [← Real.exp_add]; congr 1
      linear_combination (Real.log (1 - q₁) - Real.log (1 - q₀)) * (-(haff x hx))
    rw [← hpow, ← hexp]; ring
  · simp

private lemma fisher_mlr_step {n : ℕ} {p₀ q₀ q₁ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (hq : q₁ ≤ q₀) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ ∀ x : Fin n → ℕ, (geomSampleRealMeasure n q₁).real
      {x} = g (fisherStat (fun j ↦ geomRightPVal p₀ (x j))) *
        (geomSampleRealMeasure n q₀).real {x} := by
  have hlog : Real.log (1 - p₀) < 0 := Real.log_neg (sub_pos.mpr hp₀.2) (by linarith [hp₀.1])
  refine geom_mlr_of_affine (-2 * Real.log (1 - p₀))⁻¹ (n : ℝ) hq₀ hq₁ _ (fun x hx ↦ ?_)
    (mul_nonneg (sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr hq₀.2) (by linarith)))
      (inv_nonneg.mpr (by linarith)))
  rw [sum_eq_add_fisherStat_geomRightPVal hp₀ hx, div_eq_inv_mul, add_comm]

/-- Uniformly most powerful optimality of Fisher's right-sided geometric combination test. -/
theorem isUMPTest_fisherStat_geomRightPVal (n : ℕ) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (t : ℝ)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let T := fun x : Fin n → ℕ ↦ fisherStat (fun j ↦ geomRightPVal p₀ (x j))
    IsUMPTest (geomSampleRealMeasure n) (Ico p₀ 1) (Ioo 0 p₀)
      (testPower (statThresholdTest T t γ) (geomSampleRealMeasure n p₀))
      (statThresholdTest T t γ) := by
  intro T; rw [isUMPTest_iff]
  exact ⟨isRandomizedTest_statThresholdTest .of_discrete t hγ, fun θ hθ ↦
    (countable_excess_power T _ _ (fisher_mlr_step hp₀ ⟨hp₀.1.trans_le hθ.1, hθ.2⟩ hp₀ hθ.1)
      t hγ).1, fun φ hφ hs θ₁ hθ₁ ↦ (countable_excess_power T _ _
      (fisher_mlr_step hp₀ hp₀ ⟨hθ₁.1, hθ₁.2.trans hp₀.2⟩ hθ₁.2.le) t hγ).2 φ hφ
        (hs p₀ ⟨le_rfl, hp₀.2⟩)⟩

theorem isMostPowerfulTest_fisherStat_geomRightPVal (n : ℕ) {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) p₀) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let T := fun x : Fin n → ℕ ↦ fisherStat (fun j ↦ geomRightPVal p₀ (x j))
    IsMostPowerfulTest (geomSampleRealMeasure n p₀) (geomSampleRealMeasure n p₁)
      (testPower (statThresholdTest T t γ) (geomSampleRealMeasure n p₀))
      (statThresholdTest T t γ) := by
  intro T; rw [isMostPowerfulTest_iff]
  exact ⟨isRandomizedTest_statThresholdTest .of_discrete t hγ, le_rfl,
    (countable_excess_power T _ _ (fisher_mlr_step hp₀ hp₀ ⟨hp₁.1, hp₁.2.trans hp₀.2⟩ hp₁.2.le)
      t hγ).2⟩

private lemma pearson_mlr_step {n : ℕ} {p₀ q₀ q₁ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (hq : q₀ ≤ q₁) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ ∀ x : Fin n → ℕ, (geomSampleRealMeasure n q₁).real
      {x} = g (-pearsonStat (fun j ↦ geomLeftPVal p₀ (x j))) *
        (geomSampleRealMeasure n q₀).real {x} := by
  have hlog : Real.log (1 - p₀) < 0 := Real.log_neg (sub_pos.mpr hp₀.2) (by linarith [hp₀.1])
  refine geom_mlr_of_affine (-(-2 * Real.log (1 - p₀))⁻¹) 0 hq₀ hq₁ _ (fun x _ ↦ ?_)
    (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log (sub_pos.mpr hq₁.2) (by linarith)))
      (neg_nonpos.mpr (inv_nonneg.mpr (by linarith))))
  rw [sum_eq_pearsonStat_geomLeftPVal hp₀ x, div_eq_inv_mul]; ring

/-- Uniformly most powerful optimality of Pearson's left-sided geometric combination test. -/
theorem isUMPTest_neg_pearsonStat_geomLeftPVal (n : ℕ) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (t : ℝ)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let T := fun x : Fin n → ℕ ↦ -pearsonStat (fun j ↦ geomLeftPVal p₀ (x j))
    IsUMPTest (geomSampleRealMeasure n) (Ioc 0 p₀) (Ioo p₀ 1)
      (testPower (statThresholdTest T t γ) (geomSampleRealMeasure n p₀))
      (statThresholdTest T t γ) := by
  intro T; rw [isUMPTest_iff]
  exact ⟨isRandomizedTest_statThresholdTest .of_discrete t hγ, fun θ hθ ↦
    (countable_excess_power T _ _ (pearson_mlr_step hp₀ ⟨hθ.1, hθ.2.trans_lt hp₀.2⟩ hp₀ hθ.2)
      t hγ).1, fun φ hφ hs θ₁ hθ₁ ↦ (countable_excess_power T _ _
      (pearson_mlr_step hp₀ hp₀ ⟨hp₀.1.trans hθ₁.1, hθ₁.2⟩ hθ₁.1.le) t hγ).2 φ hφ
        (hs p₀ ⟨hp₀.1, le_rfl⟩)⟩

theorem isMostPowerfulTest_neg_pearsonStat_geomLeftPVal (n : ℕ) {p₀ p₁ : ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (hp₁ : p₁ ∈ Ioo p₀ 1) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let T := fun x : Fin n → ℕ ↦ -pearsonStat (fun j ↦ geomLeftPVal p₀ (x j))
    IsMostPowerfulTest (geomSampleRealMeasure n p₀) (geomSampleRealMeasure n p₁)
      (testPower (statThresholdTest T t γ) (geomSampleRealMeasure n p₀))
      (statThresholdTest T t γ) := by
  intro T; rw [isMostPowerfulTest_iff]
  exact ⟨isRandomizedTest_statThresholdTest .of_discrete t hγ, le_rfl,
    (countable_excess_power T _ _ (pearson_mlr_step hp₀ hp₀ ⟨hp₀.1.trans hp₁.1, hp₁.2⟩ hp₁.1.le)
      t hγ).2⟩

/-! ### Circular wrapped-exponential likelihood ratio and Edgington UMP optimality -/

/-- Circular grid distance `min(i + 1, 2m + 1 - (i + 1))` on `Fin (2 * m + 1)`. -/
def circDist (m : ℕ) (i : Fin (2 * m + 1)) : ℕ := min (i.val + 1) (2 * m + 1 - (i.val + 1))
theorem circDist_def (m : ℕ) (i : Fin (2 * m + 1)) :
    circDist m i = min (i.val + 1) (2 * m + 1 - (i.val + 1)) := by rfl
theorem circDist_le (m : ℕ) (i : Fin (2 * m + 1)) : circDist m i ≤ m := by
  rw [circDist_def]; omega

/-- Normalizing constant `1 + 2 ∑_{k=1}^m exp(-λ k)` of the wrapped-exponential circular law. -/
noncomputable def circNormConst (m : ℕ) (lam : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 m, Real.exp (-lam * (k : ℝ))
theorem circNormConst_def (m : ℕ) (lam : ℝ) :
    circNormConst m lam = 1 + 2 * ∑ k ∈ Finset.Icc 1 m, Real.exp (-lam * (k : ℝ)) := by rfl
theorem circNormConst_pos (m : ℕ) (lam : ℝ) : 0 < circNormConst m lam := by
  rw [circNormConst_def]
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 1 m) ↦ (Real.exp_pos (-lam * (k : ℝ))).le]
@[simp] theorem circNormConst_zero (m : ℕ) : circNormConst m 0 = 2 * (m : ℝ) + 1 := by
  rw [circNormConst_def]; simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]; ring

private lemma sum_circDist_le (m : ℕ) {d : ℕ} (hd : d ≤ m) (g : ℕ → ℝ) :
    (∑ u : Fin (2 * m + 1) with circDist m u ≤ d, g (circDist m u)) =
      g 0 + 2 * ∑ k ∈ Finset.Icc 1 d, g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Iic d)
      (fun u hu ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hu).2),
    show Finset.Iic d = insert 0 (Finset.Icc 1 d) by ext k; simp; omega,
    Finset.sum_insert (by simp)]; congr 1
  · rw [show (Finset.univ.filter (fun u : Fin (2 * m + 1) ↦ circDist m u ≤ d)).filter
      (fun u ↦ circDist m u = 0) = {⟨2 * m, by omega⟩} by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          circDist_def, Fin.ext_iff]; omega, Finset.sum_singleton]; simp [circDist_def]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_icc := Finset.mem_Icc.mp hk
    rw [show (Finset.univ.filter (fun u : Fin (2 * m + 1) ↦ circDist m u ≤ d)).filter
      (fun u ↦ circDist m u = k) = {⟨k - 1, by omega⟩, ⟨2 * m - k, by omega⟩} by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, circDist_def, Fin.ext_iff]; have := u.isLt; omega,
      Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega),
      show circDist m ⟨k - 1, by omega⟩ = k by rw [circDist_def]; dsimp only; omega,
      show circDist m ⟨2 * m - k, by omega⟩ = k by rw [circDist_def]; dsimp only; omega, two_mul]

theorem sum_exp_neg_mul_circDist (m : ℕ) (lam : ℝ) :
    (∑ i : Fin (2 * m + 1), Real.exp (-lam * (circDist m i : ℝ))) = circNormConst m lam := by
  have h := sum_circDist_le m le_rfl (fun k ↦ Real.exp (-lam * (k : ℝ)))
  rw [Finset.filter_true_of_mem fun u _ ↦ circDist_le m u] at h; simpa [circNormConst_def] using h

/-- Wrapped-exponential circular probability mass function on `Fin (2 * m + 1)`. -/
noncomputable def circPMF (m : ℕ) (lam : ℝ) (i : Fin (2 * m + 1)) : ℝ :=
  Real.exp (-lam * (circDist m i : ℝ)) / circNormConst m lam
theorem circPMF_def (m : ℕ) (lam : ℝ) (i : Fin (2 * m + 1)) :
    circPMF m lam i = Real.exp (-lam * (circDist m i : ℝ)) / circNormConst m lam := by rfl
@[simp] theorem circPMF_zero (m : ℕ) (i : Fin (2 * m + 1)) :
    circPMF m 0 i = (2 * (m : ℝ) + 1)⁻¹ := by simp [circPMF_def, div_eq_inv_mul]
theorem circPMF_pos (m : ℕ) (lam : ℝ) (i : Fin (2 * m + 1)) : 0 < circPMF m lam i :=
  div_pos (Real.exp_pos _) (circNormConst_pos m lam)
theorem sum_circPMF (m : ℕ) (lam : ℝ) : (∑ i : Fin (2 * m + 1), circPMF m lam i) = 1 := by
  simp_rw [circPMF_def, ← Finset.sum_div, sum_exp_neg_mul_circDist,
    div_self (circNormConst_pos m lam).ne']

/-- Wrapped-exponential circular probability measure on `Fin (2 * m + 1)`. -/
noncomputable def circMeasure (m : ℕ) (lam : ℝ) : Measure (Fin (2 * m + 1)) :=
  ∑ i : Fin (2 * m + 1), ENNReal.ofReal (circPMF m lam i) • Measure.dirac i
theorem circMeasure_def (m : ℕ) (lam : ℝ) : circMeasure m lam =
    ∑ i : Fin (2 * m + 1), ENNReal.ofReal (circPMF m lam i) • Measure.dirac i := by rfl
instance isProbabilityMeasure_circMeasure (m : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (circMeasure m lam) where
  measure_univ := by
    rw [circMeasure_def, sum_ofReal_dirac_apply _ (fun i _ ↦ (circPMF_pos m lam i).le) _ .univ]
    simp [sum_circPMF]
theorem circMeasure_singleton (m : ℕ) (lam : ℝ) (i : Fin (2 * m + 1)) :
    circMeasure m lam {i} = ENNReal.ofReal (circPMF m lam i) := by
  rw [circMeasure_def,
    sum_ofReal_dirac_apply _ (fun j _ ↦ (circPMF_pos m lam j).le) _ .of_discrete]
  simp [Set.indicator_apply]

/-- Uniform-null circular `p`-value `(2 circDist m i + 1) / (2m + 1)`. -/
noncomputable def circPVal (m : ℕ) (i : Fin (2 * m + 1)) : ℝ :=
  (2 * (circDist m i : ℝ) + 1) / (2 * (m : ℝ) + 1)
theorem circPVal_def (m : ℕ) (i : Fin (2 * m + 1)) :
    circPVal m i = (2 * (circDist m i : ℝ) + 1) / (2 * (m : ℝ) + 1) := by rfl

theorem cos_le_cos_iff_circDist_le (m : ℕ) (i u : Fin (2 * m + 1)) :
    Real.cos (2 * Real.pi * (((i.val : ℝ) + 1) / (2 * (m : ℝ) + 1))) ≤
        Real.cos (2 * Real.pi * (((u.val : ℝ) + 1) / (2 * (m : ℝ) + 1))) ↔
      circDist m u ≤ circDist m i := by
  have hN : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  let c := 2 * Real.pi / (2 * (m : ℝ) + 1); have hc : 0 < c := div_pos (by positivity) hN
  have hcos_eq : ∀ v : Fin (2 * m + 1),
      Real.cos (2 * Real.pi * (((v.val : ℝ) + 1) / (2 * (m : ℝ) + 1))) =
        Real.cos (c * (circDist m v : ℝ)) := fun v ↦ by
    rw [circDist_def]; by_cases hv : v.val + 1 ≤ 2 * m + 1 - (v.val + 1)
    · rw [Nat.min_eq_left hv, Nat.cast_add, Nat.cast_one]; dsimp [c]; ring_nf
    · rw [Nat.min_eq_right (le_of_not_ge hv), Nat.cast_sub (by omega : v.val + 1 ≤ 2 * m + 1)]
      have harg : 2 * Real.pi * ((((2 * m + 1 : ℕ) : ℝ) - ((v.val + 1 : ℕ) : ℝ)) /
          (2 * (m : ℝ) + 1)) = 2 * Real.pi - 2 * Real.pi * (((v.val : ℝ) + 1) /
          (2 * (m : ℝ) + 1)) := by push_cast; field_simp [hN.ne']
      rw [← Real.cos_two_pi_sub]; congr 1; rw [← harg]; dsimp [c]; push_cast; ring
  have hmem : ∀ v : Fin (2 * m + 1), c * (circDist m v : ℝ) ∈ Icc 0 Real.pi := fun v ↦ by
    refine ⟨mul_nonneg hc.le (Nat.cast_nonneg _), ?_⟩
    have hdv : (circDist m v : ℝ) ≤ m := by exact_mod_cast circDist_le m v
    dsimp [c]; rw [div_mul_eq_mul_div, div_le_iff₀ hN]; nlinarith [Real.pi_pos]
  rw [hcos_eq i, hcos_eq u, Real.strictAntiOn_cos.le_iff_ge (hmem i) (hmem u),
    mul_le_mul_iff_right₀ hc, Nat.cast_le]

theorem circMeasure_zero_real_cos_ge_eq_circPVal (m : ℕ) (i : Fin (2 * m + 1)) :
    (circMeasure m 0).real {u : Fin (2 * m + 1) |
      Real.cos (2 * Real.pi * (((i.val : ℝ) + 1) / (2 * (m : ℝ) + 1))) ≤
        Real.cos (2 * Real.pi * (((u.val : ℝ) + 1) / (2 * (m : ℝ) + 1)))} = circPVal m i := by
  simp_rw [cos_le_cos_iff_circDist_le m i]
  rw [Measure.real, circMeasure_def, sum_ofReal_dirac_apply _
      (fun u _ ↦ (circPMF_pos m 0 u).le) _ .of_discrete,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦
      Set.indicator_nonneg (fun _ _ ↦ (circPMF_pos m 0 u).le) _),
    show (∑ u : Fin (2 * m + 1), {v | circDist m v ≤ circDist m i}.indicator
        (fun _ ↦ circPMF m 0 u) u) =
      ∑ u : Fin (2 * m + 1) with circDist m u ≤ circDist m i, (2 * (m : ℝ) + 1)⁻¹ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : circDist m u ≤ circDist m i <;> simp [hu],
    sum_circDist_le m (circDist_le m i) (fun _ ↦ (2 * (m : ℝ) + 1)⁻¹), circPVal_def]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-- The `n`-sample i.i.d. product law on `Fin n → Fin (2 * m + 1)` of circular observations. -/
noncomputable def circSampleMeasure (m n : ℕ) (lam : ℝ) : Measure (Fin n → Fin (2 * m + 1)) :=
  Measure.pi fun _ ↦ circMeasure m lam
theorem circSampleMeasure_def (m n : ℕ) (lam : ℝ) :
    circSampleMeasure m n lam = Measure.pi fun _ ↦ circMeasure m lam := by rfl
instance isProbabilityMeasure_circSampleMeasure (m n : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (circSampleMeasure m n lam) := by
  rw [circSampleMeasure_def]; infer_instance

theorem prod_circPMF_div_zero_eq (m n : ℕ) (lam : ℝ) (x : Fin n → Fin (2 * m + 1)) :
    (∏ j : Fin n, (circPMF m lam (x j) / circPMF m 0 (x j))) =
      (2 * (m : ℝ) + 1) ^ n * (circNormConst m lam) ^ (-(n : ℤ)) *
        Real.exp (-lam * ∑ j, (circDist m (x j) : ℝ)) := by
  simp_rw [show ∀ j, circPMF m lam (x j) / circPMF m 0 (x j) = (2 * (m : ℝ) + 1) *
      (circNormConst m lam)⁻¹ * Real.exp (-lam * (circDist m (x j) : ℝ)) from
    fun j ↦ by rw [circPMF_def, circPMF_zero, div_inv_eq_mul]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zpow_neg, zpow_natCast, inv_pow, ← Real.exp_sum, ← Finset.mul_sum]

theorem edgingtonStat_circPVal_eq (m n : ℕ) (x : Fin n → Fin (2 * m + 1)) :
    edgingtonStat (fun j ↦ circPVal m (x j)) =
      (2 * (∑ j, (circDist m (x j) : ℝ)) + (n : ℝ)) / (2 * (m : ℝ) + 1) := by
  rw [edgingtonStat_def]; simp_rw [circPVal_def, ← Finset.sum_div]
  congr 1; simp [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Uniformly most powerful optimality of Edgington's lower-tail circular combination test. -/
theorem isUMPTest_neg_edgingtonStat_circPVal (m n : ℕ) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let T := fun x : Fin n → Fin (2 * m + 1) ↦ -edgingtonStat (fun j ↦ circPVal m (x j))
    IsUMPTest (circSampleMeasure m n) {0} (Ioi 0)
      (testPower (statThresholdTest T t γ) (circSampleMeasure m n 0))
      (statThresholdTest T t γ) := by
  intro T; rw [isUMPTest_iff]
  have hsing : ∀ lam x, (circSampleMeasure m n lam).real {x} = ∏ j, circPMF m lam (x j) :=
    fun lam x ↦ by
      rw [Measure.real, circSampleMeasure_def,
        show ({x} : Set (Fin n → Fin (2 * m + 1))) = Set.univ.pi fun j ↦ {x j} by
          ext y; simp [funext_iff],
        Measure.pi_pi, Finset.prod_congr rfl fun j _ ↦ circMeasure_singleton m lam (x j),
        ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (circPMF_pos m lam (x j)).le,
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (circPMF_pos m lam (x j)).le)]
  refine ⟨isRandomizedTest_statThresholdTest .of_discrete t hγ,
    fun lam hlam ↦ by rw [Set.mem_singleton_iff.mp hlam], fun φ hφ hsize lam₁ hlam₁ ↦ ?_⟩
  have hcoeff : 0 ≤ lam₁ * (2 * (m : ℝ) + 1) / 2 :=
    div_nonneg (mul_nonneg hlam₁.le (by positivity)) (by norm_num)
  have hb := div_nonneg (circNormConst_pos m 0).le (circNormConst_pos m lam₁).le
  refine (countable_excess_power T _ _ ⟨fun u ↦ (circNormConst m 0 / circNormConst m lam₁) ^ n *
      Real.exp ((lam₁ * (2 * (m : ℝ) + 1) / 2) * u + lam₁ * (n : ℝ) / 2),
    fun u v huv ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left huv hcoeff])) (pow_nonneg hb _),
    fun _ ↦ mul_nonneg (pow_nonneg hb _) (Real.exp_pos _).le, fun x ↦ ?_⟩
      t hγ).2 φ hφ (hsize 0 rfl)
  rw [hsing lam₁ x, hsing 0 x]; dsimp only
  have hN : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hc₀ := (circNormConst_pos m 0).ne'; have hc₁ := (circNormConst_pos m lam₁).ne'
  have hexp : (lam₁ * (2 * (m : ℝ) + 1) / 2) * T x + lam₁ * (n : ℝ) / 2 =
      -lam₁ * ∑ j, (circDist m (x j) : ℝ) := by
    dsimp only [T]; rw [edgingtonStat_circPVal_eq]; field_simp [hN]; ring
  simp_rw [circPMF_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum, neg_zero, zero_mul, Real.exp_zero]
  rw [hexp, div_pow]; field_simp [pow_ne_zero n hc₀, pow_ne_zero n hc₁]

/-! ### Two-sided discrete `p`-values and `Binomial(2k, 1/2)` specialization -/

/-- Two-sided discrete `p`-value `∑_{b : w b ≤ w a} w b` associated with finite weights `w`. -/
noncomputable def twoSidedPVal {α : Type*} [Fintype α] (w : α → ℝ) (a : α) : ℝ :=
  ∑ b : α, {c : α | w c ≤ w a}.indicator w b
theorem twoSidedPVal_def {α : Type*} [Fintype α] (w : α → ℝ) (a : α) :
    twoSidedPVal w a = ∑ b : α, {c : α | w c ≤ w a}.indicator w b := by rfl

/-- Remaining support set `J_k ⊆ α` after `k` minimum-mass level-set peeling steps. -/
def twoSidedRemSet {α : Type*} (w : α → ℝ) : ℕ → Set α
  | 0 => Set.univ
  | k + 1 => {a ∈ twoSidedRemSet w k | ∃ b ∈ twoSidedRemSet w k, w b < w a}
theorem twoSidedRemSet_zero {α : Type*} (w : α → ℝ) : twoSidedRemSet w 0 = Set.univ := by rfl
theorem twoSidedRemSet_succ {α : Type*} (w : α → ℝ) (k : ℕ) :
    twoSidedRemSet w (k + 1) =
      {a ∈ twoSidedRemSet w k | ∃ b ∈ twoSidedRemSet w k, w b < w a} := by rfl

/-- Cumulative probability sequence `F_0, F_1, ...` produced by iterative minimum-mass peeling. -/
noncomputable def twoSidedCdfSeq {α : Type*} [Fintype α] (w : α → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    twoSidedCdfSeq w k + ∑ a : α, (twoSidedRemSet w k \ twoSidedRemSet w (k + 1)).indicator w a
theorem twoSidedCdfSeq_zero {α : Type*} [Fintype α] (w : α → ℝ) : twoSidedCdfSeq w 0 = 0 := by rfl
theorem twoSidedCdfSeq_succ {α : Type*} [Fintype α] (w : α → ℝ) (k : ℕ) :
    twoSidedCdfSeq w (k + 1) = twoSidedCdfSeq w k +
      ∑ a : α, (twoSidedRemSet w k \ twoSidedRemSet w (k + 1)).indicator w a := by rfl

theorem twoSidedCdfSeq_succ_of_isLeast {α : Type*} [Fintype α] (w : α → ℝ) (k : ℕ) {p : ℝ}
    (hp : IsLeast (w '' twoSidedRemSet w k) p) :
    twoSidedCdfSeq w (k + 1) =
      twoSidedCdfSeq w k + p * (Nat.card {a : α // a ∈ twoSidedRemSet w k ∧ w a = p} : ℝ) := by
  classical
  obtain ⟨⟨b₀, hb₀, rfl⟩, hmin⟩ := hp
  have hsdiff : twoSidedRemSet w k \ twoSidedRemSet w (k + 1) =
      {a ∈ twoSidedRemSet w k | w a = w b₀} := by
    ext a; refine ⟨fun ⟨ha, hna⟩ ↦ ⟨ha, le_antisymm ?_ (hmin ⟨a, ha, rfl⟩)⟩,
      fun ⟨ha, heq⟩ ↦ ⟨ha, fun ⟨_, b, hb, hlt⟩ ↦ not_lt_of_ge (hmin ⟨b, hb, rfl⟩) (heq ▸ hlt)⟩⟩
    exact not_lt.mp fun hlt ↦ hna ⟨ha, b₀, hb₀, hlt⟩
  rw [twoSidedCdfSeq_succ, hsdiff, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1
  have hsum : (∑ a : α, {a ∈ twoSidedRemSet w k | w a = w b₀}.indicator w a) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ twoSidedRemSet w k ∧ w a = w b₀), w b₀ := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : a ∈ twoSidedRemSet w k ∧ w a = w b₀
    · rcases h with ⟨h1, h2⟩; simp [h1, h2]
    · simp [h]
  rw [hsum]; simp [mul_comm]

private lemma twoSidedCdfSeq_eq_sum_compl {α : Type*} [Fintype α] (w : α → ℝ) :
    ∀ k, twoSidedCdfSeq w k = ∑ a : α, (twoSidedRemSet w k)ᶜ.indicator w a
  | 0 => by simp [twoSidedCdfSeq_zero, twoSidedRemSet_zero]
  | k + 1 => by
    rw [twoSidedCdfSeq_succ, twoSidedCdfSeq_eq_sum_compl w k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hak : a ∈ twoSidedRemSet w k
    · by_cases ha1 : a ∈ twoSidedRemSet w (k + 1) <;> simp [hak, ha1]
    · have ha1 : a ∉ twoSidedRemSet w (k + 1) := fun h ↦ hak h.1
      simp [hak, ha1]

private lemma twoSidedRemSet_lt_of_notMem {α : Type*} (w : α → ℝ) :
    ∀ k {a b : α}, a ∉ twoSidedRemSet w k → b ∈ twoSidedRemSet w k → w a < w b
  | 0, _, _, ha, _ => absurd (mem_univ _) ha
  | k + 1, a, b, ha, hb => by
    obtain ⟨hbJ, c, hcJ, hcb⟩ := hb
    by_cases haJ : a ∈ twoSidedRemSet w k
    · exact (not_lt.mp fun hlt ↦ ha ⟨haJ, c, hcJ, hlt⟩).trans_lt hcb
    · exact twoSidedRemSet_lt_of_notMem w k haJ hbJ

private lemma twoSidedRemSet_eq_empty_iff {α : Type*} [Finite α] (w : α → ℝ) (k : ℕ) :
    twoSidedRemSet w k = ∅ ↔ Nat.card (Set.range w) ≤ k := by
  classical
  let _ := Fintype.ofFinite α
  have hcard : ∀ m, ((twoSidedRemSet w m).toFinset.image w).card =
      ((Finset.univ : Finset α).image w).card - m := by
    intro m; induction m with
    | zero => simp [twoSidedRemSet_zero]
    | succ m ih =>
      by_cases hne : ((twoSidedRemSet w m).toFinset.image w).Nonempty
      · let p := ((twoSidedRemSet w m).toFinset.image w).min' hne
        obtain ⟨b₀, hb₀, hwb₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
        have hb₀' : b₀ ∈ twoSidedRemSet w m := Set.mem_toFinset.mp hb₀
        have himg : (twoSidedRemSet w (m + 1)).toFinset.image w =
            ((twoSidedRemSet w m).toFinset.image w).erase p := by
          ext y; simp only [Finset.mem_image, Set.mem_toFinset, Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · rintro ⟨a, ⟨ha, b, hb, hba⟩, rfl⟩
            exact ⟨ne_of_gt ((Finset.min'_le _ _
              (Finset.mem_image_of_mem w (Set.mem_toFinset.mpr hb))).trans_lt hba), a, ha, rfl⟩
          · rintro ⟨hy, a, ha, rfl⟩
            exact ⟨a, ⟨ha, b₀, hb₀', lt_of_le_of_ne (hwb₀ ▸ Finset.min'_le _ _
              (Finset.mem_image_of_mem w (Set.mem_toFinset.mpr ha))) (hwb₀ ▸ hy.symm)⟩, rfl⟩
        rw [himg, Finset.card_erase_of_mem (Finset.min'_mem _ hne), ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty, Set.toFinset_eq_empty] at hne
        have h1 : twoSidedRemSet w (m + 1) = ∅ := by simp [twoSidedRemSet_succ, hne]
        have h0 : ((twoSidedRemSet w m).toFinset.image w).card = 0 := by simp [hne]
        simp [h1]; omega
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_range, ← Set.toFinset_eq_empty,
    ← Finset.image_eq_empty (f := w), ← Finset.card_eq_zero, hcard]; omega

private lemma twoSidedCdfSeq_eq_sum_of_ge {α : Type*} [Fintype α] (w : α → ℝ) {k : ℕ}
    (hk : Nat.card (Set.range w) ≤ k) : twoSidedCdfSeq w k = ∑ a : α, w a := by
  rw [twoSidedCdfSeq_eq_sum_compl, (twoSidedRemSet_eq_empty_iff w k).mpr hk]; simp

private lemma twoSidedCdfSeq_lt_sum_of_lt {α : Type*} [Fintype α] {w : α → ℝ}
    (hw_pos : ∀ a, 0 < w a) {k : ℕ} (hk : k < Nat.card (Set.range w)) :
    twoSidedCdfSeq w k < ∑ a : α, w a := by
  classical
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr fun he ↦
    not_le_of_gt hk ((twoSidedRemSet_eq_empty_iff w k).mp he)
  rw [twoSidedCdfSeq_eq_sum_compl]
  exact Finset.sum_lt_sum
    (fun a _ ↦ by by_cases h : a ∈ twoSidedRemSet w k <;> simp [h, (hw_pos a).le])
    ⟨a₀, Finset.mem_univ a₀, by simp [ha₀, hw_pos a₀]⟩

private lemma twoSidedPVal_eq_of_mem_sdiff {α : Type*} [Fintype α] (w : α → ℝ) {k : ℕ} {a : α}
    (ha : a ∈ twoSidedRemSet w k \ twoSidedRemSet w (k + 1)) :
    twoSidedPVal w a = twoSidedCdfSeq w (k + 1) := by
  obtain ⟨hak, hanext⟩ := ha
  rw [twoSidedPVal_def, twoSidedCdfSeq_eq_sum_compl]; congr 1; ext b
  have hset : {c : α | w c ≤ w a} = (twoSidedRemSet w (k + 1))ᶜ := by
    ext c; refine ⟨fun hca hc1 ↦
      not_lt_of_ge hca (twoSidedRemSet_lt_of_notMem w (k + 1) hanext hc1), fun hc1 ↦ ?_⟩
    by_cases hck : c ∈ twoSidedRemSet w k
    · exact not_lt.mp fun hlt ↦ hc1 ⟨hck, a, hak, hlt⟩
    · exact (twoSidedRemSet_lt_of_notMem w k hck hak).le
  rw [hset]

theorem isDiscretePValueSeq_twoSidedCdfSeq {α : Type*} [Fintype α] {w : α → ℝ}
    (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a, w a = 1) : IsDiscretePValueSeq (twoSidedCdfSeq w) := by
  classical
  have heq1 : ∀ k ≥ Nat.card (Set.range w), twoSidedCdfSeq w k = 1 :=
    fun k hk ↦ (twoSidedCdfSeq_eq_sum_of_ge w hk).trans hw_sum
  rw [isDiscretePValueSeq_iff]
  refine ⟨twoSidedCdfSeq_zero w, monotone_nat_of_le_succ fun k ↦ ?_,
    tendsto_atTop_of_eventually_const heq1, fun k hk ↦ ?_⟩
  · rw [twoSidedCdfSeq_succ]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦
      Set.indicator_nonneg (fun _ _ ↦ (hw_pos a).le) _)
  · have hne : ((twoSidedRemSet w k).toFinset.image w).Nonempty := by
      rw [Finset.image_nonempty, Set.toFinset_nonempty]
      exact Set.nonempty_iff_ne_empty.mpr fun hempty ↦
        hk.ne (heq1 k ((twoSidedRemSet_eq_empty_iff w k).mp hempty))
    obtain ⟨a₀, ha₀, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    have ha₀' : a₀ ∈ twoSidedRemSet w k \ twoSidedRemSet w (k + 1) :=
      ⟨Set.mem_toFinset.mp ha₀, fun ⟨_, b, hb, hlt⟩ ↦ not_lt_of_ge (hp_eq ▸ Finset.min'_le _ _
        (Finset.mem_image_of_mem w (Set.mem_toFinset.mpr hb))) hlt⟩
    rw [twoSidedCdfSeq_succ]; exact lt_add_of_pos_right _ (Finset.sum_pos'
      (fun a _ ↦ Set.indicator_nonneg (fun _ _ ↦ (hw_pos a).le) _)
      ⟨a₀, Finset.mem_univ a₀, by simp [ha₀', hw_pos a₀]⟩)

theorem map_twoSidedPVal_eq_discretePValueMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {w : α → ℝ} (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a, w a = 1) :
    (∑ a : α, ENNReal.ofReal (w a) • Measure.dirac a).map (twoSidedPVal w) =
      discretePValueMeasure (twoSidedCdfSeq w) := by
  classical
  have hF := isDiscretePValueSeq_twoSidedCdfSeq hw_pos hw_sum
  let M := Nat.card (Set.range w)
  rw [discretePValueMeasure_eq_sum_range (M := M)
    fun k hk ↦ (twoSidedCdfSeq_eq_sum_of_ge w hk).trans hw_sum]
  ext s hs; rw [Measure.map_apply .of_discrete hs,
    sum_ofReal_dirac_apply _ (fun a _ ↦ (hw_pos a).le) _ .of_discrete,
    sum_ofReal_dirac_apply _ (fun k _ ↦ hF.diff_nonneg k) _ hs]; congr 1
  let g : α → ℝ := fun a ↦ (twoSidedPVal w ⁻¹' s).indicator (fun _ ↦ w a) a
  let G : ℕ → ℝ := fun m ↦ ∑ a : α, (twoSidedRemSet w m).indicator g a
  rw [show (∑ a : α, g a) = ∑ k ∈ Finset.range M, (G k - G (k + 1)) by
    rw [Finset.sum_range_sub']; simp [G, twoSidedRemSet_zero,
      (twoSidedRemSet_eq_empty_iff w M).mpr le_rfl]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hGd : G k - G (k + 1) =
      ∑ a : α, (twoSidedRemSet w k \ twoSidedRemSet w (k + 1)).indicator g a := by
    dsimp only [G]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hak : a ∈ twoSidedRemSet w k
    · by_cases ha1 : a ∈ twoSidedRemSet w (k + 1) <;> simp [hak, ha1]
    · have ha1 : a ∉ twoSidedRemSet w (k + 1) := fun h ↦ hak h.1
      simp [hak, ha1]
  rw [hGd, show twoSidedCdfSeq w (k + 1) - twoSidedCdfSeq w k =
    ∑ a : α, (twoSidedRemSet w k \ twoSidedRemSet w (k + 1)).indicator w a by
      rw [twoSidedCdfSeq_succ, add_sub_cancel_left]]
  by_cases hks : twoSidedCdfSeq w (k + 1) ∈ s
  · rw [Set.indicator_of_mem hks]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ twoSidedRemSet w k \ twoSidedRemSet w (k + 1)
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      simp [g, twoSidedPVal_eq_of_mem_sdiff w ha, hks]
    · simp [Set.indicator_of_notMem ha]
  · rw [Set.indicator_of_notMem hks]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a ∈ twoSidedRemSet w k \ twoSidedRemSet w (k + 1)
    · rw [Set.indicator_of_mem ha]; simp [g, twoSidedPVal_eq_of_mem_sdiff w ha, hks]
    · simp [Set.indicator_of_notMem ha]

theorem card_range_twoSidedPVal_eq {α : Type*} [Fintype α] {w : α → ℝ} (hw_pos : ∀ a, 0 < w a) :
    Nat.card (Set.range (twoSidedPVal w)) = Nat.card (Set.range w) := by
  classical
  rw [show Set.range (twoSidedPVal w) =
      (fun x ↦ ∑ b : α, {c : α | w c ≤ x}.indicator w b) '' Set.range w by
    rw [← Set.range_comp]; rfl]
  refine Nat.card_image_of_injOn (StrictMonoOn.injOn fun x _ y hy hxy ↦ ?_)
  obtain ⟨b₀, rfl⟩ := hy
  exact Finset.sum_lt_sum
    (fun c _ ↦ by
      by_cases h1 : w c ≤ x
      · simp [h1, h1.trans hxy.le]
      · by_cases h2 : w c ≤ w b₀ <;> simp [h1, h2, (hw_pos c).le])
    ⟨b₀, Finset.mem_univ b₀, by simp [not_le_of_gt hxy, hw_pos b₀]⟩

/-- Symmetric `Binomial(2k, 1/2)` probability weights on `Fin (2 * k + 1)`. -/
noncomputable def binomHalfWeight (k : ℕ) (j : Fin (2 * k + 1)) : ℝ :=
  ((2 * k).choose j.val : ℝ) * (1 / 2 : ℝ) ^ (2 * k)
theorem binomHalfWeight_def (k : ℕ) (j : Fin (2 * k + 1)) :
    binomHalfWeight k j = ((2 * k).choose j.val : ℝ) * (1 / 2 : ℝ) ^ (2 * k) := by rfl
theorem binomHalfWeight_eq_binomial_real_singleton (k : ℕ) (j : Fin (2 * k + 1)) :
    binomHalfWeight k j = (Bin(2 * k, ⟨1 / 2, by norm_num⟩)).real {j.val} := by
  rw [binomial_real_singleton, binomHalfWeight_def,
    show (1 : ℝ) - (⟨1 / 2, by norm_num⟩ : unitInterval) = 1 / 2 by norm_num,
    show ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 from rfl,
    mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
theorem binomHalfWeight_pos (k : ℕ) (j : Fin (2 * k + 1)) : 0 < binomHalfWeight k j :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))) (by positivity)
theorem sum_binomHalfWeight (k : ℕ) : (∑ j : Fin (2 * k + 1), binomHalfWeight k j) = 1 := by
  simp_rw [binomHalfWeight_def, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun m ↦ ((2 * k).choose m : ℝ)) (2 * k + 1),
    show (∑ m ∈ Finset.range (2 * k + 1), ((2 * k).choose m : ℝ)) = (2 : ℝ) ^ (2 * k) by
      exact_mod_cast Nat.sum_range_choose (2 * k), ← mul_pow]; norm_num

private lemma choose_two_mul_strictMono (k : ℕ) :
    StrictMonoOn (fun m : ℕ ↦ (2 * k).choose m) (Iic k) := by
  have hstep : ∀ m < k, (2 * k).choose m < (2 * k).choose (m + 1) := fun m hm ↦
    Nat.lt_of_mul_lt_mul_right ((Nat.choose_succ_right_eq (2 * k) m).symm ▸
      Nat.mul_lt_mul_of_pos_left (by omega : m + 1 < 2 * k - m) (Nat.choose_pos (by omega)))
  intro a _ b hb hab; induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact hstep a (lt_of_lt_of_le hab hb)
    · exact (ih (Nat.le_of_succ_le hb) hlt).trans (hstep b (Nat.lt_of_succ_le hb))

private lemma card_range_binomHalfWeight (k : ℕ) :
    Nat.card (Set.range (binomHalfWeight k)) = k + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_range,
    show Finset.univ.image (binomHalfWeight k) =
      (Finset.range (k + 1)).image (fun m ↦ ((2 * k).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * k)) by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range,
      binomHalfWeight_def]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨m, hm, hy⟩ ↦ ⟨⟨m, by omega⟩, hy⟩⟩
    by_cases hjk : j.val ≤ k
    · exact ⟨j.val, by omega, hj⟩
    · exact ⟨2 * k - j.val, by omega, Nat.choose_symm (Nat.le_of_lt_succ j.isLt) ▸ hj⟩,
    Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq; have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
  exact (choose_two_mul_strictMono k).injOn
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_coe.mp ha)))
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_coe.mp hb)))
    (by exact_mod_cast mul_right_cancel₀ hp.ne' heq)

/-- Symmetric `Binomial(2k, 1/2)` two-sided `p`-value cardinality and cumulative values. -/
theorem binomHalf_twoSided_properties (k : ℕ) :
    Nat.card (Set.range (twoSidedPVal (binomHalfWeight k))) = k + 1 ∧
      twoSidedCdfSeq (binomHalfWeight k) k < 1 ∧
      twoSidedCdfSeq (binomHalfWeight k) (k + 1) = 1 ∧
      (1 ≤ k → twoSidedCdfSeq (binomHalfWeight k) 1 = 2 * (1 / 2 : ℝ) ^ (2 * k)) := by
  classical
  have hcard := card_range_binomHalfWeight k
  refine ⟨by rw [card_range_twoSidedPVal_eq (binomHalfWeight_pos k), hcard],
    (twoSidedCdfSeq_lt_sum_of_lt (binomHalfWeight_pos k) (by omega)).trans_eq
      (sum_binomHalfWeight k),
    (twoSidedCdfSeq_eq_sum_of_ge (binomHalfWeight k) (by omega)).trans (sum_binomHalfWeight k),
    fun hk ↦ ?_⟩
  have hleast : IsLeast (binomHalfWeight k '' twoSidedRemSet (binomHalfWeight k) 0)
      ((1 / 2 : ℝ) ^ (2 * k)) := by
    refine ⟨⟨⟨0, by omega⟩, by simp [twoSidedRemSet_zero], by simp [binomHalfWeight_def]⟩, ?_⟩
    rintro _ ⟨j, _, rfl⟩
    have h1 : (1 : ℝ) ≤ ((2 * k).choose j.val : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
    rw [binomHalfWeight_def]; nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) by positivity]
  rw [twoSidedCdfSeq_succ_of_isLeast _ 0 hleast, twoSidedCdfSeq_zero, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpair : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦
      j ∈ twoSidedRemSet (binomHalfWeight k) 0 ∧ binomHalfWeight k j = (1 / 2 : ℝ) ^ (2 * k)) =
      {⟨0, by omega⟩, ⟨2 * k, by omega⟩} := by
    ext j; simp only [twoSidedRemSet_zero, mem_univ, true_and, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, binomHalfWeight_def]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
    refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with hj | hj <;> simp [hj]⟩
    have hc1 : (2 * k).choose j.val = 1 := by
      exact_mod_cast mul_right_cancel₀ hp.ne' (by linarith :
        ((2 * k).choose j.val : ℝ) * (1 / 2 : ℝ) ^ (2 * k) = 1 * (1 / 2 : ℝ) ^ (2 * k))
    by_contra hne0; push Not at hne0
    have hgt := choose_two_mul_strictMono k (Nat.zero_le k)
      (by omega : min j.val (2 * k - j.val) ≤ k) (by have := j.isLt; omega)
    dsimp only at hgt; rcases le_total j.val (2 * k - j.val) with hle | hle
    · rw [Nat.min_eq_left hle, hc1] at hgt; simp at hgt
    · rw [Nat.min_eq_right hle, Nat.choose_symm (Nat.le_of_lt_succ j.isLt), hc1] at hgt
      simp at hgt
  rw [hpair, Finset.card_pair (by simp [Fin.ext_iff]; omega)]; push_cast; ring

/-! ### Finite-support reversal duality and `Binomial(m, θ)` symmetry -/

/-- Reversed cumulative sequence `F'_i = 1 - F_{m - i}` for `i ≤ m` and `1` for `i > m`. -/
noncomputable def revCdfSeq (m : ℕ) (F : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ m then 1 - F (m - i) else 1
theorem revCdfSeq_def (m : ℕ) (F : ℕ → ℝ) (i : ℕ) :
    revCdfSeq m F i = if i ≤ m then 1 - F (m - i) else 1 := by rfl

theorem isDiscretePValueSeq_revCdfSeq {m : ℕ} {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hm : F m = 1) (hlt : ∀ k < m, F k < 1) : IsDiscretePValueSeq (revCdfSeq m F) := by
  have heq1 : ∀ i ≥ m, revCdfSeq m F i = 1 := fun i hi ↦ by
    rw [revCdfSeq_def]; split_ifs with hle
    · simp [le_antisymm hle hi, hF.zero]
    · rfl
  rw [isDiscretePValueSeq_iff]
  refine ⟨by simp [revCdfSeq_def, hm], monotone_nat_of_le_succ fun k ↦ ?_,
    tendsto_atTop_of_eventually_const heq1, fun k hk ↦ ?_⟩
  · by_cases hk : k < m
    · rw [revCdfSeq_def, revCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hk.le h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hk) h]
      linarith [hF.monotone (show m - (k + 1) ≤ m - k by omega)]
    · rw [heq1 k (not_lt.mp hk), heq1 (k + 1) (by omega)]
  · have hkm : k < m := by_contra fun hge ↦ hk.ne (heq1 k (not_lt.mp hge))
    rw [revCdfSeq_def, revCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hkm.le h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_of_lt hkm) h,
      show m - k = (m - (k + 1)) + 1 by omega]
    linarith [hF.lt_succ_of_lt_one (hlt (m - (k + 1)) (by omega))]

private lemma tsum_revCdfSeq_eq (m : ℕ) {F : ℕ → ℝ} (h0 : F 0 = 0) (hm : ∀ k ≥ m, F k = 1)
    (φ ψ : ℝ → ℝ → ℝ) (hφ : ∀ x, φ x x = 0) (hψ : ∀ x, ψ x x = 0)
    (heq : ∑ k ∈ Finset.range m, φ (1 - F (k + 1)) (1 - F k) =
      ∑ k ∈ Finset.range m, ψ (F k) (F (k + 1))) :
    (∑' k : ℕ, φ (revCdfSeq m F k) (revCdfSeq m F (k + 1))) = ∑' k : ℕ, ψ (F k) (F (k + 1)) := by
  have hrev1 : ∀ k ≥ m, revCdfSeq m F k = 1 := fun k hk ↦ by
    rw [revCdfSeq_def]; split_ifs with hle
    · simp [le_antisymm hle hk, h0]
    · rfl
  rw [tsum_eq_sum fun k hk ↦ by
      have hmk : m ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
      rw [hrev1 k hmk, hrev1 (k + 1) (by omega), hφ 1], ← Finset.sum_range_reflect,
    tsum_eq_sum fun k hk ↦ by
      have hmk : m ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
      rw [hm k hmk, hm (k + 1) (by omega), hψ 1], ← heq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  rw [revCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - 1 - k ≤ m) h,
    revCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - 1 - k + 1 ≤ m) h,
    show m - (m - 1 - k) = k + 1 by omega, show m - (m - 1 - k + 1) = k by omega]

theorem nu_revCdfSeq_identities {m : ℕ} {F : ℕ → ℝ} (h0 : F 0 = 0) (hm : ∀ k ≥ m, F k = 1) :
    pearsonNu F = fisherNu (revCdfSeq m F) ∧
      georgeNu (revCdfSeq m F) = georgeNu F ∧
      stoufferNu (revCdfSeq m F) = stoufferNu F ∧
      edgingtonNu (revCdfSeq m F) = edgingtonNu F := by
  classical
  have hK : ∀ u, gaussianQuantileDensity (1 - u) = gaussianQuantileDensity u := fun u ↦ by
    rw [gaussianQuantileDensity_def, gaussianQuantileDensity_def]
    by_cases hu : 0 < u ∧ u < 1
    · have hu' : 0 < 1 - u ∧ 1 - u < 1 := ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu' h, ite_eq_left_iff.mpr fun h ↦ absurd hu h,
        stdNormalQuantile_one_sub hu.1 hu.2]; ring_nf
    · have hu' : ¬ (0 < 1 - u ∧ 1 - u < 1) := fun h ↦ hu ⟨by linarith, by linarith⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu', ite_eq_right_iff.mpr fun h ↦ absurd h hu]
  have hsame : ∀ (φ : ℝ → ℝ → ℝ), (∀ x, φ x x = 0) →
      (∑ k ∈ Finset.range m, φ (1 - F (k + 1)) (1 - F k) =
        ∑ k ∈ Finset.range m, φ (F k) (F (k + 1))) →
      (∑' k, φ (revCdfSeq m F k) (revCdfSeq m F (k + 1))) = ∑' k, φ (F k) (F (k + 1)) :=
    fun φ hφ heq ↦ tsum_revCdfSeq_eq m h0 hm φ φ hφ hφ heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pearsonNu_def, fisherNu_def]; symm; congr 1
    exact tsum_revCdfSeq_eq m h0 hm (fun a b ↦ (b * Real.log b - a * Real.log a) ^ 2 / (b - a))
      (fun a b ↦ ((1 - a) * Real.log (1 - a) - (1 - b) * Real.log (1 - b)) ^ 2 / (b - a))
      (by simp) (by simp) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · rw [georgeNu_def, georgeNu_def]; exact hsame (fun a b ↦ ((b * Real.log b +
      (1 - b) * Real.log (1 - b)) - (a * Real.log a + (1 - a) * Real.log (1 - a))) ^ 2 / (b - a))
      (by simp) (Finset.sum_congr rfl fun _ _ ↦ by simp only [sub_sub_cancel]; ring)
  · rw [stoufferNu_def, stoufferNu_def]; exact hsame
      (fun a b ↦ (gaussianQuantileDensity b - gaussianQuantileDensity a) ^ 2 / (b - a))
      (by simp) (Finset.sum_congr rfl fun _ _ ↦ by rw [hK, hK]; ring)
  · rw [edgingtonNu_def, edgingtonNu_def]
    refine hsame (fun a b ↦ b * a * (b - a) / 4) (by simp) (sub_eq_zero.mp ?_)
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ (by ring :
        (1 - F k) * (1 - F (k + 1)) * (1 - F k - (1 - F (k + 1))) / 4 -
          F (k + 1) * F k * (F (k + 1) - F k) / 4 =
          ((F (k + 1) - F (k + 1) ^ 2) / 4) - ((F k - F k ^ 2) / 4)),
      Finset.sum_range_sub (fun k ↦ (F k - F k ^ 2) / 4), hm m le_rfl, h0]; ring

theorem binomial_real_Iic_eq_symm_Ici (m : ℕ) {k : ℕ} (hk : k ≤ m) (θ : unitInterval) :
    (Bin(m, θ)).real (Iic k) = (Bin(m, unitInterval.symm θ)).real (Ici (m - k)) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [TauCeti.Probability.binomial_real_Iic k k θ, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      Nat.sub_self, show Ici (0 : ℕ) = univ by ext j; simp, probReal_univ]
  · rw [← TauCeti.Probability.map_sub_binomial m θ,
      map_measureReal_apply .of_discrete measurableSet_Ici]
    congr 1; ext j; simp only [mem_Iic, mem_preimage, mem_Ici]; omega

/-- Cumulative sequence of the `Binomial(m, θ)` left-sided `p`-value. -/
noncomputable def binomLeftCdfSeq (m : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ m + 1 then ∑ k ∈ Finset.range i, (m.choose k : ℝ) * θ ^ k * (1 - θ) ^ (m - k) else 1
theorem binomLeftCdfSeq_def (m : ℕ) (θ : ℝ) (i : ℕ) : binomLeftCdfSeq m θ i =
    if i ≤ m + 1 then ∑ k ∈ Finset.range i, (m.choose k : ℝ) * θ ^ k * (1 - θ) ^ (m - k)
    else 1 := by rfl
/-- Left-sided `Binomial(m, θ)` `p`-value `P(X ≤ x)`. -/
noncomputable def binomLeftPVal (m : ℕ) (θ : ℝ) (x : ℕ) : ℝ := binomLeftCdfSeq m θ (x + 1)
theorem binomLeftPVal_def (m : ℕ) (θ : ℝ) (x : ℕ) :
    binomLeftPVal m θ x = binomLeftCdfSeq m θ (x + 1) := by rfl
@[simp] theorem binomLeftCdfSeq_zero (m : ℕ) (θ : ℝ) : binomLeftCdfSeq m θ 0 = 0 := by
  simp [binomLeftCdfSeq_def]

theorem binomLeftCdfSeq_eq_one_of_ge (m : ℕ) (θ : ℝ) {i : ℕ} (hi : m + 1 ≤ i) :
    binomLeftCdfSeq m θ i = 1 := by
  rw [binomLeftCdfSeq_def]; split_ifs with hle
  · rw [le_antisymm hle hi, Finset.sum_congr rfl fun k _ ↦ (by ring :
        (m.choose k : ℝ) * θ ^ k * (1 - θ) ^ (m - k) =
          θ ^ k * (1 - θ) ^ (m - k) * (m.choose k : ℝ)),
      ← add_pow θ (1 - θ) m]; simp
  · rfl

theorem binomLeftPVal_eq_binomial_real_Iic (m : ℕ) (θ : unitInterval) (x : ℕ) :
    binomLeftPVal m (θ : ℝ) x = (Bin(m, θ)).real (Iic x) := by
  by_cases hx : x ≤ m
  · have hnn : ∀ k ∈ Finset.Iic m,
        0 ≤ (m.choose k : ℝ) * (θ : ℝ) ^ k * (1 - (θ : ℝ)) ^ (m - k) := fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg θ.2.1 _))
        (pow_nonneg (sub_nonneg.mpr θ.2.2) _)
    rw [binomLeftPVal_def, binomLeftCdfSeq_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.succ_le_succ hx) h, Measure.real,
      binomial_eq_sum_dirac, sum_ofReal_dirac_apply _ hnn _ measurableSet_Iic,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun k hk ↦
        Set.indicator_nonneg (fun _ _ ↦ hnn k hk) _), Nat.range_succ_eq_Iic,
      ← Finset.sum_subset (Finset.Iic_subset_Iic.mpr hx)
        (fun k _ hk ↦ by simp [mt Finset.mem_Iic.mpr hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_Iic.mp hk]
  · rw [binomLeftPVal_def, binomLeftCdfSeq_eq_one_of_ge m θ (by omega),
      TauCeti.Probability.binomial_real_Iic m x θ,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]

theorem isDiscretePValueSeq_binomLeftCdfSeq (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    IsDiscretePValueSeq (binomLeftCdfSeq m θ) := by
  have hlt_step : ∀ k ≤ m, binomLeftCdfSeq m θ k < binomLeftCdfSeq m θ (k + 1) := fun k hk ↦ by
    rw [binomLeftCdfSeq_def, binomLeftCdfSeq_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ m + 1) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k + 1 ≤ m + 1) h, Finset.sum_range_succ]
    linarith [mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hθ.1 k))
      (pow_pos (sub_pos.mpr hθ.2) (m - k))]
  rw [isDiscretePValueSeq_iff]
  refine ⟨binomLeftCdfSeq_zero m θ, monotone_nat_of_le_succ fun k ↦ ?_,
    tendsto_atTop_of_eventually_const (fun _ hi ↦ binomLeftCdfSeq_eq_one_of_ge m θ hi),
    fun k hk ↦ hlt_step k (by_contra fun hgt ↦
      hk.ne (binomLeftCdfSeq_eq_one_of_ge m θ (by omega)))⟩
  by_cases hk : k ≤ m
  · exact (hlt_step k hk).le
  · rw [binomLeftCdfSeq_eq_one_of_ge m θ (by omega), binomLeftCdfSeq_eq_one_of_ge m θ (by omega)]

theorem map_binomLeftPVal_eq_discretePValueMeasure (m : ℕ) (θ : unitInterval) :
    (Bin(m, θ)).map (binomLeftPVal m (θ : ℝ)) =
      discretePValueMeasure (binomLeftCdfSeq m (θ : ℝ)) := by
  rw [discretePValueMeasure_eq_sum_range (M := m + 1)
    fun k hk ↦ binomLeftCdfSeq_eq_one_of_ge m θ hk]
  ext s hs; rw [Measure.map_apply .of_discrete hs, binomial_eq_sum_dirac,
    measure_finset_sum_apply _ _ .of_discrete, measure_finset_sum_apply _ _ hs,
    ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hw : (m.choose k : ℝ) * (θ : ℝ) ^ k * (1 - (θ : ℝ)) ^ (m - k) =
      binomLeftCdfSeq m (θ : ℝ) (k + 1) - binomLeftCdfSeq m (θ : ℝ) k := by
    rw [binomLeftCdfSeq_def, binomLeftCdfSeq_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k + 1 ≤ m + 1) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ m + 1) h,
      Finset.sum_range_succ, add_sub_cancel_left]
  by_cases hks : binomLeftCdfSeq m (θ : ℝ) (k + 1) ∈ s <;>
    simp [Measure.dirac_apply' _ .of_discrete, Measure.dirac_apply' _ hs, binomLeftPVal_def,
      hks, hw]

theorem binomLeftCdfSeq_one_sub_eq_revCdfSeq (m : ℕ) (θ : ℝ) :
    binomLeftCdfSeq m (1 - θ) = revCdfSeq (m + 1) (binomLeftCdfSeq m θ) := by
  ext i; by_cases hi : i ≤ m + 1
  · have htot :
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * θ ^ k * (1 - θ) ^ (m - k)) = 1 := by
      simpa [binomLeftCdfSeq_def] using binomLeftCdfSeq_eq_one_of_ge m θ le_rfl
    rw [revCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      binomLeftCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      binomLeftCdfSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le (m + 1) i) h]
    let f : ℕ → ℝ := fun x ↦
      (m.choose (m + 1 - i + x) : ℝ) * θ ^ (m + 1 - i + x) * (1 - θ) ^ (m - (m + 1 - i + x))
    calc (∑ k ∈ Finset.range i, (m.choose k : ℝ) * (1 - θ) ^ k * (1 - (1 - θ)) ^ (m - k))
      _ = ∑ k ∈ Finset.range i, f (i - 1 - k) := Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.mp hk; dsimp only [f]
          rw [show m + 1 - i + (i - 1 - k) = m - k by omega, show m - (m - k) = k by omega,
            Nat.choose_symm (by omega : k ≤ m), sub_sub_cancel]; ring
      _ = ∑ x ∈ Finset.range i, f x := Finset.sum_range_reflect f i
      _ = 1 - ∑ k ∈ Finset.range (m + 1 - i), (m.choose k : ℝ) * θ ^ k * (1 - θ) ^ (m - k) := by
          have hadd := Finset.sum_range_add
            (fun x ↦ (m.choose x : ℝ) * θ ^ x * (1 - θ) ^ (m - x)) (m + 1 - i) i
          rw [show m + 1 - i + i = m + 1 by omega, htot] at hadd; dsimp only [f]; linarith
  · rw [binomLeftCdfSeq_eq_one_of_ge m (1 - θ) (by omega),
      revCdfSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- Binomial variance reversal symmetry between `θ` and `1 - θ`. -/
theorem pearsonNu_binomLeftCdfSeq_eq_fisherNu_one_sub (m : ℕ) (θ : ℝ) :
    pearsonNu (binomLeftCdfSeq m θ) = fisherNu (binomLeftCdfSeq m (1 - θ)) ∧
      georgeNu (binomLeftCdfSeq m (1 - θ)) = georgeNu (binomLeftCdfSeq m θ) ∧
      stoufferNu (binomLeftCdfSeq m (1 - θ)) = stoufferNu (binomLeftCdfSeq m θ) ∧
      edgingtonNu (binomLeftCdfSeq m (1 - θ)) = edgingtonNu (binomLeftCdfSeq m θ) := by
  rw [binomLeftCdfSeq_one_sub_eq_revCdfSeq]
  exact nu_revCdfSeq_identities (binomLeftCdfSeq_zero m θ)
    (fun k hk ↦ binomLeftCdfSeq_eq_one_of_ge m θ hk)

end Papers.arxiv_2508_02647
