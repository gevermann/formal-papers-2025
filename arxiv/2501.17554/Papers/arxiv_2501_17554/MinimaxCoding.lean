module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17554.EmpiricalCoding
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Sion
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Point Processes, Minimax Coding, Cost Stability, and Scoring Rules

Formalizes Sections 3.2–3.3 of Peter Harremoës, *Information Theory for Expectation Measures*
(`arXiv:2501.17554v1`): point processes and expectation measures (Definition 6), minimax
equilibria (`thm5_minimax_ext`, `thm5_minimax_real`, Theorem 5), saddle-point characterization
(`thm7_saddle_characterization_ext`, `thm7_saddle_characterization_real`, Theorem 7), uniqueness
(`thm8_unique_max_entropy`, `thm8_unique_saddle_ext`, `thm8_unique_code_ext`,
`thm8_unique_code_real`, `thm8_unique_saddle_real`, Theorem 8), minimax vs. min-mean coding
(`thm9_minimax_eq_minMean_iff`, `thm9_minimax_eq_minMean_real_iff`, Theorem 9), subset
projection (`IsCostStableOn`, `thm10_entropy_eq_sub_infoDiv`, `thm10_maxEntropy_iff_minInfoDiv`,
Theorem 10), and logarithmic scoring rules (`expertPayoff`, `scoringRule_minimax_guarantee`,
`scoringRule_bayesian_properness`, Section 3.3).
-/

public section

open MeasureTheory InformationTheory Real Set Filter Function
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

/-! ### 1. Point processes, expectation measures, and convex hulls -/

section PointProcessesAndHull
variable {Ω α : Type*}

section PointProcess
variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- A kernel `κ : Ω → Measure α` on `(Ω, P)` is a point process if `P` is a probability measure,
`κ` is `P`-a.e. measurable, and each instance `κ ω` is an empirical measure. -/
def IsPointProcess (P : Measure Ω) (κ : Ω → Measure α) : Prop :=
  IsProbabilityMeasure P ∧ AEMeasurable κ P ∧ ∀ ω, IsEmpiricalMeasure (κ ω)
theorem isPointProcess_def (P : Measure Ω) (κ : Ω → Measure α) : IsPointProcess P κ ↔
    IsProbabilityMeasure P ∧ AEMeasurable κ P ∧ ∀ ω, IsEmpiricalMeasure (κ ω) := Iff.rfl

/-- Expectation measure `P.bind κ` of a kernel `κ : Ω → Measure α` under `P`. -/
noncomputable def expectationMeasure (P : Measure Ω) (κ : Ω → Measure α) : Measure α := P.bind κ
theorem expectationMeasure_def (P : Measure Ω) (κ : Ω → Measure α) :
    expectationMeasure P κ = P.bind κ := by rw [expectationMeasure]
@[simp] theorem expectationMeasure_apply {P : Measure Ω} {κ : Ω → Measure α}
    (hκ : AEMeasurable κ P) {s : Set α} (hs : MeasurableSet s) :
    expectationMeasure P κ s = ∫⁻ ω, κ ω s ∂P := by
  rw [expectationMeasure_def, Measure.bind_apply hs hκ]

theorem expectationMeasure_eq_sum [Fintype Ω] [MeasurableSingletonClass Ω] (P : Measure Ω)
    (κ : Ω → Measure α) : expectationMeasure P κ = ∑ ω : Ω, P {ω} • κ ω := by
  have : DiscreteMeasurableSpace Ω := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [expectationMeasure_apply (Measurable.of_discrete).aemeasurable hs, lintegral_fintype,
    FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [smul_apply, smul_eq_mul, mul_comm]

theorem isFiniteMeasure_expectationMeasure [Finite Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (κ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (κ ω)) :
    IsFiniteMeasure (expectationMeasure P κ) := by
  let _ := Fintype.ofFinite Ω; rw [expectationMeasure_eq_sum]; refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]; exact ENNReal.sum_lt_top.mpr fun ω _ ↦ by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (measure_lt_top P {ω})
      (measure_lt_top (κ ω) Set.univ)

end PointProcess

/-- The standard probability simplex `{w : Ω → ℝ | (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1}`. -/
def probWeights (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) := {w | (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1}
theorem probWeights_def [Fintype Ω] (w : Ω → ℝ) :
    w ∈ probWeights Ω ↔ (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 := Iff.rfl

theorem convex_probWeights (Ω : Type*) [Fintype Ω] : Convex ℝ (probWeights Ω) := fun _ hw₁ _ hw₂
    a b ha hb hab ↦ ⟨fun ω ↦ add_nonneg (mul_nonneg ha (hw₁.1 ω)) (mul_nonneg hb (hw₂.1 ω)), by
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one, hab]⟩

theorem isCompact_probWeights (Ω : Type*) [Fintype Ω] : IsCompact (probWeights Ω) := by
  have hcl : IsClosed (probWeights Ω) := by
    rw [show probWeights Ω = (⋂ ω : Ω, {w : Ω → ℝ | 0 ≤ w ω}) ∩ {w | ∑ ω, w ω = 1} by
      ext w; simp [probWeights_def]]
    exact (isClosed_iInter fun ω ↦ isClosed_Ici.preimage (continuous_apply ω)).inter
      (isClosed_singleton.preimage (continuous_finsetSum _ fun ω _ ↦ continuous_apply ω))
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ))
    (b := 1)) hcl fun w hw ω _ ↦
    ⟨hw.1 ω, (Finset.single_le_sum (fun ω' _ ↦ hw.1 ω') (Finset.mem_univ ω)).trans_eq hw.2⟩

theorem nonempty_probWeights (Ω : Type*) [Fintype Ω] [Nonempty Ω] : (probWeights Ω).Nonempty := by
  classical
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  exact ⟨fun ω ↦ if ω = ω₀ then 1 else 0, fun ω ↦ by dsimp; split_ifs <;> norm_num, by simp⟩

section ConvexHull
variable [Fintype Ω] [MeasurableSpace α]

/-- Mixture measure `∑ ω, ENNReal.ofReal (w ω) • μ ω` for weights `w : Ω → ℝ`. -/
noncomputable def mixMeasure (μ : Ω → Measure α) (w : Ω → ℝ) : Measure α :=
  ∑ ω : Ω, ENNReal.ofReal (w ω) • μ ω
theorem mixMeasure_def (μ : Ω → Measure α) (w : Ω → ℝ) :
    mixMeasure μ w = ∑ ω : Ω, ENNReal.ofReal (w ω) • μ ω := by rw [mixMeasure]
@[simp] theorem mixMeasure_apply (μ : Ω → Measure α) (w : Ω → ℝ) (s : Set α) :
    mixMeasure μ w s = ∑ ω : Ω, ENNReal.ofReal (w ω) * μ ω s := by
  rw [mixMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [smul_apply, smul_eq_mul]

theorem mixMeasure_real_apply (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (s : Set α) :
    (mixMeasure μ w).real s = ∑ ω : Ω, w ω * (μ ω).real s := by
  rw [Measure.real, mixMeasure_apply, ENNReal.toReal_sum fun ω _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (μ ω) s)]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw ω), Measure.real]

theorem isFiniteMeasure_mixMeasure (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (w : Ω → ℝ) : IsFiniteMeasure (mixMeasure μ w) :=
  ⟨by rw [mixMeasure_apply]; exact ENNReal.sum_lt_top.mpr fun ω _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (μ ω) Set.univ)⟩

theorem expectationMeasure_eq_mixMeasure [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (μ : Ω → Measure α) :
    expectationMeasure P μ = mixMeasure μ (fun ω ↦ P.real {ω}) := by
  rw [expectationMeasure_eq_sum, mixMeasure_def]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [ofReal_measureReal]

theorem totalCodeLengthExt_mixMeasure [Fintype α] (ℓ : α → ℝ≥0∞) (μ : Ω → Measure α) (w : Ω → ℝ) :
    totalCodeLengthExt ℓ (mixMeasure μ w) =
      ∑ ω : Ω, ENNReal.ofReal (w ω) * totalCodeLengthExt ℓ (μ ω) := by
  simp only [totalCodeLengthExt_def, mixMeasure_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem totalCodeLength_mixMeasure [Fintype α] (ℓ : α → ℝ) (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) :
    totalCodeLength ℓ (mixMeasure μ w) = ∑ ω : Ω, w ω * totalCodeLength ℓ (μ ω) := by
  simp only [totalCodeLength_def, mixMeasure_real_apply μ hfin hw, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convex hull of a finite family of measures `μ : Ω → Measure α`. -/
def empiricalConvexHull (μ : Ω → Measure α) : Set (Measure α) :=
  {ν | ∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧ ν = mixMeasure μ w}
theorem mem_empiricalConvexHull_iff (μ : Ω → Measure α) (ν : Measure α) :
    ν ∈ empiricalConvexHull μ ↔
      ∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧ ν = mixMeasure μ w := Iff.rfl

theorem mem_empiricalConvexHull_self (μ : Ω → Measure α) (ω₀ : Ω) :
    μ ω₀ ∈ empiricalConvexHull μ := by
  classical
  refine ⟨fun ω ↦ if ω = ω₀ then 1 else 0, fun ω ↦ by dsimp; split_ifs <;> norm_num, by simp, ?_⟩
  rw [mixMeasure_def, Finset.sum_eq_single ω₀ (fun ω _ h ↦ by simp [h])
    (fun h ↦ absurd (Finset.mem_univ ω₀) h)]; simp

theorem empiricalConvexHull_nonempty [Nonempty Ω] (μ : Ω → Measure α) :
    (empiricalConvexHull μ).Nonempty :=
  ⟨μ (Classical.arbitrary Ω), mem_empiricalConvexHull_self μ _⟩

theorem isFiniteMeasure_of_mem_empiricalConvexHull {μ : Ω → Measure α}
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {ν : Measure α} (hν : ν ∈ empiricalConvexHull μ) :
    IsFiniteMeasure ν := by obtain ⟨w, _, _, rfl⟩ := hν; exact isFiniteMeasure_mixMeasure μ hfin w

theorem empiricalConvexHull_mix (μ : Ω → Measure α) {ν₁ ν₂ : Measure α}
    (h₁ : ν₁ ∈ empiricalConvexHull μ) (h₂ : ν₂ ∈ empiricalConvexHull μ)
    {a b : ℝ≥0} (hab : a + b = 1) : a • ν₁ + b • ν₂ ∈ empiricalConvexHull μ := by
  obtain ⟨w₁, hw₁0, hw₁1, rfl⟩ := h₁; obtain ⟨w₂, hw₂0, hw₂1, rfl⟩ := h₂
  refine ⟨fun ω ↦ (a : ℝ) * w₁ ω + (b : ℝ) * w₂ ω,
    fun ω ↦ add_nonneg (mul_nonneg a.coe_nonneg (hw₁0 ω)) (mul_nonneg b.coe_nonneg (hw₂0 ω)),
    by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one]; exact_mod_cast hab,
    by ext s _; simp only [add_apply, Measure.coe_nnreal_smul_apply, mixMeasure_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (hw₁0 ω))
            (mul_nonneg b.coe_nonneg (hw₂0 ω)), ENNReal.ofReal_mul a.coe_nonneg,
          ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          add_mul, mul_assoc, mul_assoc]⟩

/-- `empiricalConvexHull μ` equals the range of expectation measures `P.bind μ`. -/
theorem empiricalConvexHull_eq_range_expectationMeasure [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Ω → Measure α) : empiricalConvexHull μ =
      {ν | ∃ (P : Measure Ω), IsProbabilityMeasure P ∧ ν = expectationMeasure P μ} := by
  ext ν; rw [mem_empiricalConvexHull_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω,
      ⟨by simp [measure_univ, ← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hw0 ω, hw1]⟩, ?_⟩
    rw [expectationMeasure_eq_sum, mixMeasure_def]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    classical
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single ω
      (fun ω' _ h ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton ω), Ne.symm h])
      (fun h ↦ absurd (Finset.mem_univ ω) h)]; simp
  · rintro ⟨P, _, rfl⟩
    refine ⟨fun ω ↦ P.real {ω}, fun _ ↦ measureReal_nonneg, ?_,
      expectationMeasure_eq_mixMeasure P μ⟩
    rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, probReal_univ]

/-- Existence of a maximum-entropy measure in `empiricalConvexHull μ`. -/
theorem exists_max_entropy_empiricalConvexHull [Nonempty Ω] [Fintype α] [MeasurableSingletonClass α]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    ∃ μstar ∈ empiricalConvexHull μ, IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar := by
  have hg : Continuous (fun w : Ω → ℝ ↦ (∑ a : α, Real.negMulLog (∑ ω, w ω * (μ ω).real {a})) -
      Real.negMulLog (∑ ω : Ω, w ω * (μ ω).real Set.univ)) :=
    (continuous_finsetSum _ fun _ _ ↦ Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun ω _ ↦ (continuous_apply ω).mul continuous_const)).sub
      (Real.continuous_negMulLog.comp (continuous_finsetSum _ fun ω _ ↦
        (continuous_apply ω).mul continuous_const))
  have hcont : ContinuousOn (fun w ↦ measureEntropyReal (mixMeasure μ w)) (probWeights Ω) :=
    hg.continuousOn.congr fun w hw ↦ by
      have := isFiniteMeasure_mixMeasure μ hfin w
      rw [measureEntropyReal_eq_sum_negMulLog]; simp_rw [mixMeasure_real_apply μ hfin hw.1]
  obtain ⟨wstar, hwstar, hmax⟩ := (isCompact_probWeights Ω).exists_isMaxOn
    (nonempty_probWeights Ω) hcont
  exact ⟨mixMeasure μ wstar, ⟨wstar, hwstar.1, hwstar.2, rfl⟩,
    fun ν ⟨w, hw0, hw1, hν⟩ ↦ hν ▸ hmax ⟨hw0, hw1⟩⟩

/-- If at least one `μ ω` is nonzero, there is a nonzero maximum-entropy measure in the hull. -/
theorem exists_nonzero_max_entropy_empiricalConvexHull [Nonempty Ω] [Fintype α]
    [MeasurableSingletonClass α] (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hne : ∃ ω, μ ω ≠ 0) : ∃ μstar ∈ empiricalConvexHull μ,
      μstar ≠ 0 ∧ IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar := by
  obtain ⟨μstar, hmem, hmax⟩ := exists_max_entropy_empiricalConvexHull μ hfin
  by_cases h0 : μstar = 0
  · obtain ⟨ω₁, hω₁⟩ := hne; have := hfin ω₁
    exact ⟨μ ω₁, mem_empiricalConvexHull_self μ ω₁, hω₁, fun ν hν ↦
      ((hmax hν).trans_eq (by rw [h0, measureEntropyReal_zero])).trans
        (measureEntropyReal_nonneg (μ ω₁))⟩
  · exact ⟨μstar, hmem, h0, hmax⟩

end ConvexHull
end PointProcessesAndHull

/-! ### 2. Optimal extended code lengths and directional derivatives -/

section OptimalExtendedCode
variable {Ω α : Type*} [MeasurableSpace α]

/-- Optimal extended code length `log (‖μ‖ / μ{a})` (taking `⊤` where `μ{a} = 0`). -/
noncomputable def optimalCodeLengthExt (μ : Measure α) (a : α) : ℝ≥0∞ :=
  if μ {a} = 0 then ⊤ else ENNReal.ofReal (Real.log (μ.real Set.univ / μ.real {a}))
@[simp] theorem optimalCodeLengthExt_apply (μ : Measure α) (a : α) :
    optimalCodeLengthExt μ a =
      if μ {a} = 0 then ⊤ else ENNReal.ofReal (Real.log (μ.real Set.univ / μ.real {a})) := by
  rw [optimalCodeLengthExt]
theorem optimalCodeLengthExt_def (μ : Measure α) : optimalCodeLengthExt μ = fun a ↦
    if μ {a} = 0 then ⊤ else ENNReal.ofReal (Real.log (μ.real Set.univ / μ.real {a})) :=
  funext (optimalCodeLengthExt_apply μ)

theorem satisfiesKraftExt_optimalCodeLengthExt [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] : SatisfiesKraftExt (optimalCodeLengthExt μ) := by
  rw [satisfiesKraftExt_def]; rcases eq_or_ne μ 0 with rfl | hμ; · simp
  simp_rw [fun a ↦ (expNeg_eq_normalized_singleton_iff hμ a).mpr (optimalCodeLengthExt_apply μ a),
    ← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ]
  exact (ENNReal.inv_mul_cancel (Measure.measure_univ_eq_zero.not.mpr hμ) (measure_ne_top μ _)).le

theorem totalCodeLengthExt_optimalCodeLengthExt_self [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    totalCodeLengthExt (optimalCodeLengthExt μ) μ = measureEntropy μ := by
  rcases eq_or_ne μ 0 with rfl | hμ; · simp
  exact ((measureEntropy_eq_totalCodeLengthExt_iff
    (satisfiesKraftExt_optimalCodeLengthExt μ) hμ).mpr fun a ↦
      (expNeg_eq_normalized_singleton_iff hμ a).mpr (optimalCodeLengthExt_apply μ a)).symm

private noncomputable def entropyRay (A : Finset α) (μ ν : Measure α) (t : ℝ) : ℝ :=
  (∑ a ∈ A, Real.negMulLog (μ.real {a} + t * (ν.real {a} - μ.real {a}))) -
    Real.negMulLog (μ.real Set.univ + t * (ν.real Set.univ - μ.real Set.univ))

omit [MeasurableSpace α] in
private lemma tendsto_slope_zero_right_of_hasDerivAt {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) :
    Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 d) :=
  ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left
    (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).congr fun _ ↦ by simp [slope_def_field]

omit [MeasurableSpace α] in
private lemma hasDerivAt_negMulLog_affine {u v : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ Real.negMulLog (u + t * (v - u))) ((-Real.log u - 1) * (v - u)) 0 := by
  have haff : HasDerivAt (fun t : ℝ ↦ u + t * (v - u)) (v - u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v - u)).const_add u
  have houter := Real.hasDerivAt_negMulLog (show u + 0 * (v - u) ≠ 0 by simpa using hu.ne')
  simpa only [Function.comp_def, zero_mul, add_zero] using houter.comp (0 : ℝ) haff

private lemma hasDerivAt_entropyRay (μ ν : Measure α) (hne : μ ≠ 0)
    [IsFiniteMeasure μ] (A : Finset α) (hA : ∀ a ∈ A, 0 < μ.real {a}) :
    HasDerivAt (entropyRay A μ ν)
      ((∑ a ∈ A, (-Real.log (μ.real {a}) - 1) * (ν.real {a} - μ.real {a})) -
        (-Real.log (μ.real Set.univ) - 1) * (ν.real Set.univ - μ.real Set.univ)) 0 :=
  (HasDerivAt.fun_sum fun a ha ↦ hasDerivAt_negMulLog_affine (hA a ha)).sub
    (hasDerivAt_negMulLog_affine (ENNReal.toReal_pos
      (Measure.measure_univ_eq_zero.not.mpr hne) (measure_ne_top μ _)))

private lemma convexCombo_measureReal (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : Set α) :
    (Real.toNNReal (1 - t) • μ + Real.toNNReal t • ν).real s =
      μ.real s + t * (ν.real s - μ.real s) := by
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht1), Real.coe_toNNReal _ ht0]; ring

private lemma convexCombo_mem_hull [Fintype Ω] {μ : Ω → Measure α} {μstar ν : Measure α}
    (hmem : μstar ∈ empiricalConvexHull μ) (hν : ν ∈ empiricalConvexHull μ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.toNNReal (1 - t) • μstar + Real.toNNReal t • ν ∈ empiricalConvexHull μ :=
  empiricalConvexHull_mix μ hmem hν (NNReal.coe_inj.mp (by
    simp [Real.coe_toNNReal _ (sub_nonneg.mpr ht1), Real.coe_toNNReal _ ht0]))

private lemma measureEntropyReal_convexCombo_eq [Fintype α] [MeasurableSingletonClass α]
    (μstar ν : Measure α) [IsFiniteMeasure μstar] [IsFiniteMeasure ν] {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : measureEntropyReal (Real.toNNReal (1 - t) • μstar + Real.toNNReal t • ν) =
      entropyRay (Finset.univ.filter fun a : α ↦ 0 < μstar.real {a}) μstar ν t +
      ∑ a ∈ Finset.univ.filter fun a : α ↦ ¬ 0 < μstar.real {a},
        Real.negMulLog (t * ν.real {a}) := by
  classical
  rw [measureEntropyReal_eq_sum_negMulLog, entropyRay, convexCombo_measureReal μstar ν ht0 ht1
    Set.univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α ↦ 0 < μstar.real {a})]
  simp_rw [convexCombo_measureReal μstar ν ht0 ht1]
  rw [Finset.sum_congr (s₁ := Finset.univ.filter fun a : α ↦ ¬ 0 < μstar.real {a}) rfl
    fun a ha ↦ by rw [le_antisymm (not_lt.mp (Finset.mem_filter.mp ha).2) measureReal_nonneg,
      zero_add, sub_zero]]; ring

/-- If `μstar ≠ 0` maximizes `measureEntropyReal` on `empiricalConvexHull μ`, then every measure
in `empiricalConvexHull μ` is absolutely continuous with respect to `μstar`. -/
theorem singleton_eq_zero_of_isMaxOn [Fintype Ω] [Fintype α] [MeasurableSingletonClass α]
    {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {μstar : Measure α}
    (hmem : μstar ∈ empiricalConvexHull μ) (hne : μstar ≠ 0)
    (hmax : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar) {ν : Measure α}
    (hν : ν ∈ empiricalConvexHull μ) {a₀ : α} (ha₀ : μstar {a₀} = 0) : ν {a₀} = 0 := by
  classical
  by_contra hνa₀
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
  have hva₀_pos : 0 < ν.real {a₀} := ENNReal.toReal_pos hνa₀ (measure_ne_top ν _)
  let A_pos : Finset α := Finset.univ.filter fun a ↦ 0 < μstar.real {a}
  let φ := entropyRay A_pos μstar ν
  have hslope := tendsto_slope_zero_right_of_hasDerivAt
    (hasDerivAt_entropyRay μstar ν hne A_pos fun _ ha ↦ (Finset.mem_filter.mp ha).2)
  have hlim_inf : Tendsto (fun t : ℝ ↦ Real.negMulLog (t * ν.real {a₀}) / t) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun t : ℝ ↦ t * ν.real {a₀}) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simpa using ((continuous_mul_const (ν.real {a₀})).continuousAt
        (x := (0 : ℝ))).tendsto : Tendsto (fun t ↦ t * ν.real {a₀}) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos ht hva₀_pos⟩
    exact (tendsto_neg_atBot_atTop.comp ((Real.tendsto_log_nhdsGT_zero.comp hmul).const_mul_atBot
      hva₀_pos)).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
        dsimp only [Function.comp_def]; change -(ν.real {a₀} * Real.log (t * ν.real {a₀})) = _
        rw [Real.negMulLog_def]; field_simp [ne_of_gt ht])
  let S_v : ℝ := (Finset.univ.sup' ⟨a₀, Finset.mem_univ a₀⟩ fun a ↦ ν.real {a}) + 1
  have hS_pos : 0 < S_v := add_pos_of_nonneg_of_pos
    (le_trans measureReal_nonneg (Finset.le_sup' (fun a ↦ ν.real {a}) (Finset.mem_univ a₀))) one_pos
  obtain ⟨t, ⟨hslope_pos, ht0, ht_lt⟩⟩ := (((hlim_inf.atTop_add hslope).eventually_gt_atTop 0).and
    (Ioo_mem_nhdsGT (lt_min one_pos (one_div_pos.mpr hS_pos)))).exists
  have ht_le : t ≤ 1 := (ht_lt.trans_le (min_le_left _ _)).le
  have htA : ∀ a : α, t * ν.real {a} ≤ 1 := fun a ↦ (mul_le_mul (ht_lt.le.trans (min_le_right _ _))
    ((Finset.le_sup' (fun b ↦ ν.real {b}) (Finset.mem_univ a)).trans (le_add_of_nonneg_right
      zero_le_one)) measureReal_nonneg (by positivity)).trans_eq (one_div_mul_cancel hS_pos.ne')
  have hφ₀ : measureEntropyReal μstar = φ 0 := by
    simpa [φ, A_pos, entropyRay] using measureEntropyReal_convexCombo_eq μstar ν le_rfl zero_le_one
  have hle : measureEntropyReal (Real.toNNReal (1 - t) • μstar + Real.toNNReal t • ν) ≤
      measureEntropyReal μstar := hmax (convexCombo_mem_hull hmem hν ht0.le ht_le)
  rw [measureEntropyReal_convexCombo_eq μstar ν ht0.le ht_le] at hle
  have hsing : Real.negMulLog (t * ν.real {a₀}) ≤
      ∑ a ∈ Finset.univ.filter fun a : α ↦ ¬ 0 < μstar.real {a}, Real.negMulLog (t * ν.real {a}) :=
    Finset.single_le_sum (fun a _ ↦ Real.negMulLog_nonneg
      (mul_nonneg ht0.le measureReal_nonneg) (htA a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀,
        by rw [Measure.real_def, ha₀, ENNReal.toReal_zero]; exact lt_irrefl 0⟩)
  have hnum_pos : 0 < Real.negMulLog (t * ν.real {a₀}) + (φ t - φ 0) := by
    have := mul_pos hslope_pos ht0
    have hmul : (Real.negMulLog (t * ν.real {a₀}) / t + (φ t - φ 0) / t) * t =
        Real.negMulLog (t * ν.real {a₀}) + (φ t - φ 0) := by field_simp [ht0.ne']
    linarith
  linarith

/-- Directional derivative inequality at a nonzero maximum-entropy measure `μstar` in
`empiricalConvexHull μ`:
`totalCodeLengthExt (optimalCodeLengthExt μstar) ν ≤ measureEntropy μstar`. -/
theorem totalCodeLengthExt_optimal_le_of_isMaxOn [Fintype Ω] [Fintype α]
    [MeasurableSingletonClass α] {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    {μstar : Measure α} (hmem : μstar ∈ empiricalConvexHull μ) (hne : μstar ≠ 0)
    (hmax : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar) {ν : Measure α}
    (hν : ν ∈ empiricalConvexHull μ) :
    totalCodeLengthExt (optimalCodeLengthExt μstar) ν ≤ measureEntropy μstar := by
  classical
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
  have hsupp : ∀ a : α, μstar {a} = 0 → ν {a} = 0 :=
    fun a ha ↦ singleton_eq_zero_of_isMaxOn hfin hmem hne hmax hν ha
  have hM_pos : 0 < μstar.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hne) (measure_ne_top μstar _)
  let A_pos : Finset α := Finset.univ.filter fun a ↦ 0 < μstar.real {a}
  have hzero_uv : ∀ a, a ∉ A_pos → μstar.real {a} = 0 ∧ ν.real {a} = 0 := fun a ha ↦ by
    have ha' : ¬ 0 < μstar.real {a} := by simpa [A_pos] using ha
    have hμa : μstar {a} = 0 := by
      by_contra h0; exact ha' (ENNReal.toReal_pos h0 (measure_ne_top _ _))
    exact ⟨le_antisymm (not_lt.mp ha') measureReal_nonneg, by simp [Measure.real, hsupp a hμa]⟩
  let φ := entropyRay A_pos μstar ν
  let D : ℝ := (∑ a ∈ A_pos, (-Real.log (μstar.real {a}) - 1) * (ν.real {a} - μstar.real {a})) -
      (-Real.log (μstar.real Set.univ) - 1) * (ν.real Set.univ - μstar.real Set.univ)
  have hD_le : D ≤ 0 := le_of_tendsto (tendsto_slope_zero_right_of_hasDerivAt
    (hasDerivAt_entropyRay μstar ν hne A_pos fun _ ha ↦ (Finset.mem_filter.mp ha).2)) (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hle : measureEntropyReal (Real.toNNReal (1 - t) • μstar + Real.toNNReal t • ν) ≤
        measureEntropyReal μstar := hmax (convexCombo_mem_hull hmem hν ht.1.le ht.2.le)
    have h0 : measureEntropyReal μstar = φ 0 := by
      simpa [φ, A_pos, entropyRay] using
        measureEntropyReal_convexCombo_eq μstar ν le_rfl zero_le_one
    have ht_eq :
        measureEntropyReal (Real.toNNReal (1 - t) • μstar + Real.toNNReal t • ν) = φ t := by
      rw [measureEntropyReal_convexCombo_eq μstar ν ht.1.le ht.2.le, Finset.sum_eq_zero fun a
        ha ↦ by simp [(hzero_uv a (by simpa [A_pos] using (Finset.mem_filter.mp ha).2)).2],
        add_zero]
    rw [ht_eq, h0] at hle; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) ht.1.le)
  have hsf : ∀ (m : Measure α) [IsFiniteMeasure m],
      (∀ a, a ∉ A_pos → m.real {a} = 0) → ∑ a ∈ A_pos, m.real {a} = m.real Set.univ :=
    fun m _ hz ↦ (Finset.sum_subset (Finset.subset_univ A_pos) fun a _ ha ↦ hz a ha).trans
      ((sum_measureReal_singleton Finset.univ).trans (by simp))
  have hsum_uv :
      ∑ a ∈ A_pos, (ν.real {a} - μstar.real {a}) = ν.real Set.univ - μstar.real Set.univ := by
    rw [Finset.sum_sub_distrib, hsf ν fun a ha ↦ (hzero_uv a ha).2,
      hsf μstar fun a ha ↦ (hzero_uv a ha).1]
  have hD_eq : D = (∑ a ∈ A_pos, Real.log (μstar.real Set.univ / μstar.real {a}) * ν.real {a}) -
      (∑ a ∈ A_pos, Real.log (μstar.real Set.univ / μstar.real {a}) * μstar.real {a}) := by
    have h1 : D = ∑ a ∈ A_pos, Real.log (μstar.real Set.univ / μstar.real {a}) *
        (ν.real {a} - μstar.real {a}) := by
      dsimp [D]; rw [← hsum_uv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [Real.log_div hM_pos.ne' (Finset.mem_filter.mp ha).2.ne']; ring
    simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
  have hlen_ν : totalCodeLengthExt (optimalCodeLengthExt μstar) ν = ENNReal.ofReal
      (∑ a ∈ A_pos, Real.log (μstar.real Set.univ / μstar.real {a}) * ν.real {a}) := by
    rw [totalCodeLengthExt_def, ENNReal.ofReal_sum_of_nonneg fun a ha ↦ mul_nonneg (Real.log_nonneg
      ((one_le_div (Finset.mem_filter.mp ha).2).mpr (measureReal_mono (Set.subset_univ _))))
      measureReal_nonneg, ← Finset.sum_subset (Finset.subset_univ A_pos) fun a _ ha ↦ by
        have hμa : μstar {a} = 0 := by by_contra h0; exact ha (Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, ENNReal.toReal_pos h0 (measure_ne_top _ _)⟩)
        simp [hsupp a hμa]]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hua : 0 < μstar.real {a} := (Finset.mem_filter.mp ha).2
    rw [optimalCodeLengthExt_apply, ite_eq_right_iff.mpr fun h0 ↦ by simp [Measure.real, h0] at hua,
      ENNReal.ofReal_mul (Real.log_nonneg ((one_le_div hua).mpr
        (measureReal_mono (Set.subset_univ _)))), ofReal_measureReal]
  have hlen_star : measureEntropyReal μstar =
      ∑ a ∈ A_pos, Real.log (μstar.real Set.univ / μstar.real {a}) * μstar.real {a} := by
    rw [measureEntropyReal_eq_sum_log, ← Finset.sum_subset (Finset.subset_univ A_pos)
      fun a _ ha ↦ by simp [(hzero_uv a ha).1]]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp ha).2.ne']; ring
  rw [hlen_ν, measureEntropy_eq_ofReal_measureEntropyReal]
  exact ENNReal.ofReal_le_ofReal (by linarith [hD_le, hD_eq, hlen_star])

end OptimalExtendedCode

/-! ### 3. Minimax source coding equilibrium (Theorem 5) -/

section MinimaxEquilibrium
variable {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

omit [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass α] in
private lemma totalCodeLength_linear (ℓ₁ ℓ₂ : α → ℝ) (a b : ℝ) (ν : Measure α) :
    totalCodeLength (a • ℓ₁ + b • ℓ₂) ν = a * totalCodeLength ℓ₁ ν + b * totalCodeLength ℓ₂ ν := by
  simp only [totalCodeLength_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Extended-length minimax source coding theorem (Theorem 5). -/
theorem thm5_minimax_ext (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    ∃ μstar ∈ empiricalConvexHull μ, ∃ ℓstar : α → ℝ≥0∞, SatisfiesKraftExt ℓstar ∧
      ∃ c : ℝ≥0∞, (∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓstar ν ≤ c) ∧
        (∀ ℓ : α → ℝ≥0∞, SatisfiesKraftExt ℓ → c ≤ totalCodeLengthExt ℓ μstar) := by
  by_cases hne : ∃ ω, μ ω ≠ 0
  · obtain ⟨μstar, hmem, hμstar0, hmax⟩ := exists_nonzero_max_entropy_empiricalConvexHull μ hfin hne
    have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
    exact ⟨μstar, hmem, optimalCodeLengthExt μstar, satisfiesKraftExt_optimalCodeLengthExt μstar,
      measureEntropy μstar, fun ν hν ↦ totalCodeLengthExt_optimal_le_of_isMaxOn hfin hmem hμstar0
        hmax hν, fun ℓ hℓ ↦ measureEntropy_le_totalCodeLengthExt hℓ μstar⟩
  · push Not at hne; obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    refine ⟨0, ?_, fun _ ↦ ⊤, by simp [satisfiesKraftExt_def], 0, fun ν ⟨w, _, _, hν⟩ ↦ ?_,
      fun _ _ ↦ zero_le⟩
    · simpa [hne ω₀] using mem_empiricalConvexHull_self μ ω₀
    · rw [hν, totalCodeLengthExt_mixMeasure]
      exact (Finset.sum_eq_zero fun ω _ ↦ by simp [totalCodeLengthExt_def, hne ω]).le

/-- Real-valued minimax source coding theorem via Sion's theorem under `∀ a, ∃ ω, 0 < μ ω {a}`. -/
theorem thm5_minimax_real (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hsupp : ∀ a : α, ∃ ω : Ω, 0 < (μ ω) {a}) :
    ∃ μstar ∈ empiricalConvexHull μ, ∃ ℓstar : α → ℝ, SatisfiesKraft ℓstar ∧
      ∃ c : ℝ, (∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓstar ν ≤ c) ∧
        (∀ ℓ : α → ℝ, SatisfiesKraft ℓ → c ≤ totalCodeLength ℓ μstar) := by
  by_cases hcard : Fintype.card α ≤ 1
  · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    refine ⟨μ ω₀, mem_empiricalConvexHull_self μ ω₀, 0, ?_, 0, ?_, ?_⟩
    · rw [satisfiesKraft_def]; simp only [Pi.zero_apply, neg_zero, Real.exp_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
    · intro _ _; simp [totalCodeLength_def]
    · intro ℓ hℓ; rw [totalCodeLength_def]
      exact Finset.sum_nonneg fun a _ ↦
        mul_nonneg (nonneg_of_satisfiesKraft hℓ a) measureReal_nonneg
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let wbar : Ω → ℝ := fun _ ↦ (Fintype.card Ω : ℝ)⁻¹
    have hwbar : wbar ∈ probWeights Ω := ⟨fun _ ↦ by positivity, by simp [wbar]⟩
    let νbar := mixMeasure μ wbar
    have hνbar_pos : ∀ a : α, 0 < νbar.real {a} := fun a ↦ by
      obtain ⟨ω, hω⟩ := hsupp a; rw [mixMeasure_real_apply μ hfin hwbar.1 {a}]
      exact (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (ENNReal.toReal_pos hω.ne'
        (measure_ne_top _ _))).trans_le (Finset.single_le_sum
          (f := fun ω' ↦ wbar ω' * (μ ω').real {a})
          (fun ω' _ ↦ mul_nonneg (hwbar.1 ω') measureReal_nonneg) (Finset.mem_univ ω))
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a ↦ νbar.real {a}
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hνbar_pos a
    let Mbar : ℝ := ∑ ω : Ω, (μ ω).real Set.univ
    have hlog_nn : 0 ≤ Real.log (Fintype.card α) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card α))
    let B : ℝ := Mbar * Real.log (Fintype.card α) / m₀ + Real.log (Fintype.card α) + 1
    have hB₀_nn : 0 ≤ Mbar * Real.log (Fintype.card α) / m₀ :=
      div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hlog_nn) hm₀_pos.le
    let X : Set (α → ℝ) := {ℓ | (∀ a, 0 ≤ ℓ a ∧ ℓ a ≤ B) ∧ SatisfiesKraft ℓ}
    let f : (α → ℝ) → (Ω → ℝ) → ℝ := fun ℓ w ↦ ∑ ω : Ω, w ω * totalCodeLength ℓ (μ ω)
    let ℓ_unif : α → ℝ := fun _ ↦ Real.log (Fintype.card α)
    have hℓ_unif_X : ℓ_unif ∈ X := ⟨fun _ ↦ ⟨hlog_nn, by dsimp [B]; linarith⟩, by
      rw [satisfiesKraft_def]; simp only [ℓ_unif, Real.exp_neg,
        Real.exp_log (by positivity : (0 : ℝ) < Fintype.card α), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]; exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).le⟩
    have hX_eq : X = (Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) B) ∩ {ℓ | SatisfiesKraft ℓ} := by
      ext ℓ; simp only [X, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_const, Set.mem_ofPred_eq]
    have hcX : Convex ℝ X :=
      hX_eq ▸ (convex_pi fun _ _ ↦ convex_Icc 0 B).inter convex_satisfiesKraft
    have hkX : IsCompact X := hX_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      closed_satisfiesKraft
    have hf_cont : ∀ w : Ω → ℝ, Continuous (fun ℓ ↦ f ℓ w) := fun w ↦ by
      simp_rw [f, totalCodeLength_def]; exact continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul
          (continuous_finsetSum _ fun a _ ↦ (continuous_apply a).mul continuous_const)
    obtain ⟨ℓstar, hℓstarX, wstar, hwstarY, hsaddle⟩ := Sion.exists_isSaddlePointOn
      ⟨ℓ_unif, hℓ_unif_X⟩ hcX hkX (fun w _ ↦ (hf_cont w).continuousOn.lowerSemicontinuousOn)
      (fun w _ ↦ ConvexOn.quasiconvexOn (𝕜 := ℝ) ⟨hcX, fun ℓ₁ _ ℓ₂ _ a b _ _ _ ↦ le_of_eq (by
        simp_rw [f, totalCodeLength_linear, mul_add, Finset.sum_add_distrib, smul_eq_mul,
          Finset.mul_sum]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
          (Finset.sum_congr rfl fun _ _ ↦ by ring))⟩)
      (convex_probWeights Ω) ⟨wbar, hwbar⟩ (isCompact_probWeights Ω)
      (fun ℓ _ ↦ (continuous_finsetSum _ fun ω _ ↦
        (continuous_apply ω).mul continuous_const).continuousOn.upperSemicontinuousOn)
      (fun ℓ _ ↦ ConcaveOn.quasiconcaveOn (𝕜 := ℝ) ⟨convex_probWeights Ω,
        fun w₁ _ w₂ _ a b _ _ _ ↦ le_of_eq (Eq.symm (by simp only [f, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]))⟩)
    let μstar := mixMeasure μ wstar
    have hfin_star := isFiniteMeasure_mixMeasure μ hfin wstar
    have hupper : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓstar ν ≤ f ℓstar wstar := by
      rintro ν ⟨w, hw0, hw1, rfl⟩
      rw [totalCodeLength_mixMeasure ℓstar μ hfin hw0]; exact hsaddle ℓstar hℓstarX w ⟨hw0, hw1⟩
    have hc_le : f ℓstar wstar ≤ Mbar * Real.log (Fintype.card α) := by
      have h2 : f ℓ_unif wstar = Real.log (Fintype.card α) * μstar.real Set.univ := by
        dsimp only [f]; rw [← totalCodeLength_mixMeasure ℓ_unif μ hfin hwstarY.1,
          totalCodeLength_def]; simp_rw [ℓ_unif, ← Finset.mul_sum, sum_measureReal_singleton,
            Finset.coe_univ]; rfl
      have h3 : μstar.real Set.univ ≤ Mbar := by
        rw [mixMeasure_real_apply μ hfin hwstarY.1]; exact Finset.sum_le_sum fun ω _ ↦
          mul_le_of_le_one_left measureReal_nonneg ((Finset.single_le_sum (fun ω' _ ↦
            hwstarY.1 ω') (Finset.mem_univ ω)).trans_eq hwstarY.2)
      exact (hsaddle ℓ_unif hℓ_unif_X wstar hwstarY).trans (h2.symm ▸ (mul_le_mul_of_nonneg_left
        h3 hlog_nn).trans_eq (mul_comm _ _))
    have hℓstar_lt : ∀ a : α, ℓstar a < B := fun a ↦ by
      have h2 : νbar.real {a} * ℓstar a ≤ totalCodeLength ℓstar νbar := by
        rw [totalCodeLength_def]
        simpa only [mul_comm] using Finset.single_le_sum (f := fun b ↦ ℓstar b * νbar.real {b})
          (fun b _ ↦ mul_nonneg (hℓstarX.1 b).1 measureReal_nonneg) (Finset.mem_univ a)
      exact ((le_div_iff₀' hm₀_pos).mpr ((mul_le_mul_of_nonneg_right (Finset.inf'_le _
        (Finset.mem_univ a)) (hℓstarX.1 a).1).trans (h2.trans ((hupper νbar
        ⟨wbar, hwbar.1, hwbar.2, rfl⟩).trans hc_le)))).trans_lt (by dsimp [B]; linarith)
    refine ⟨μstar, ⟨wstar, hwstarY.1, hwstarY.2, rfl⟩, ℓstar, hℓstarX.2, f ℓstar wstar, hupper,
      fun ℓ hℓ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let δ : ℝ := B - Finset.univ.sup' Finset.univ_nonempty ℓstar
    have hδ_pos : 0 < δ := sub_pos.mpr ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun a _ ↦
      hℓstar_lt a)
    let Mℓ : ℝ := Finset.univ.sup' Finset.univ_nonempty ℓ + 1
    have hMℓ_pos : 0 < Mℓ := add_pos_of_nonneg_of_pos (le_trans (nonneg_of_satisfiesKraft hℓ
      (Classical.arbitrary α)) (Finset.le_sup' ℓ (Finset.mem_univ _))) one_pos
    let t : ℝ := min (1 / 2 : ℝ) (δ / Mℓ)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos hMℓ_pos)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let ℓt : α → ℝ := (1 - t) • ℓstar + t • ℓ
    have hℓtX : ℓt ∈ X := ⟨fun a ↦ ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht_lt1.le)
        (hℓstarX.1 a).1) (mul_nonneg ht_pos.le (nonneg_of_satisfiesKraft hℓ a)), by
      have ht_le : t * Mℓ ≤ δ := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        hMℓ_pos.le).trans_eq (div_mul_cancel₀ δ hMℓ_pos.ne')
      have h1 : (1 - t) * ℓstar a ≤ ℓstar a := mul_le_of_le_one_left (hℓstarX.1 a).1 (by linarith)
      have h2 : t * ℓ a ≤ t * Mℓ := mul_le_mul_of_nonneg_left ((Finset.le_sup' ℓ
        (Finset.mem_univ a)).trans (le_add_of_nonneg_right zero_le_one)) ht_pos.le
      have hstar_le := Finset.le_sup' ℓstar (Finset.mem_univ a)
      dsimp only [ℓt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩,
      convex_satisfiesKraft hℓstarX.2 hℓ (sub_nonneg.mpr ht_lt1.le) ht_pos.le (by ring)⟩
    have hcomb : f ℓt wstar = (1 - t) * f ℓstar wstar + t * totalCodeLength ℓ μstar := by
      dsimp only [f]; rw [← totalCodeLength_mixMeasure _ μ hfin hwstarY.1,
        ← totalCodeLength_mixMeasure _ μ hfin hwstarY.1, totalCodeLength_linear]
    nlinarith [hsaddle ℓt hℓtX wstar hwstarY]

end MinimaxEquilibrium

/-! ### 4. Saddle-point characterization and uniqueness (Theorems 7 and 8) -/

section SaddleAndUniqueness
variable {Ω α : Type*}

private lemma neg_log_normalize_real [MeasurableSpace α] (μ : Measure α) (a : α) :
    -Real.log (((μ Set.univ)⁻¹ • μ).real {a}) = Real.log (μ.real Set.univ / μ.real {a}) := by
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ← Measure.real_def,
    show (μ.real Set.univ)⁻¹ * μ.real {a} = (μ.real Set.univ / μ.real {a})⁻¹ by
      rw [inv_div, div_eq_mul_inv, mul_comm], Real.log_inv, neg_neg]

private lemma eq_of_sum_mul_eq_const [Fintype Ω] {p f : Ω → ℝ} {c : ℝ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hle : ∀ ω, f ω ≤ c)
    (hsum : ∑ ω, p ω * f ω = c) {ω : Ω} (hω : 0 < p ω) : f ω = c := by
  have hz : ∑ ω', p ω' * (c - f ω') = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, hsum, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦
    mul_nonneg (hp0 ω') (sub_nonneg.mpr (hle ω'))).mp hz ω (Finset.mem_univ ω)
  rcases mul_eq_zero.mp h0 with hpz | hsubz
  · exact absurd hpz hω.ne'
  · linarith

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma satisfiesKraft_epsPerturb [Nonempty α] (ν : Measure α) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    SatisfiesKraft (fun a : α ↦ if ν {a} = 0 then -Real.log (ε / Fintype.card α)
      else Real.log (ν.real Set.univ / ((1 - ε) * ν.real {a}))) := by
  have hM_pos : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hν) (measure_ne_top ν _)
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [satisfiesKraft_def]
  calc ∑ a : α, Real.exp (-(if ν {a} = 0 then -Real.log (ε / Fintype.card α)
        else Real.log (ν.real Set.univ / ((1 - ε) * ν.real {a}))))
      ≤ ∑ a : α, (ε / Fintype.card α + (1 - ε) * (ν.real {a} / ν.real Set.univ)) :=
        Finset.sum_le_sum fun a _ ↦ by
          by_cases ha : ν {a} = 0
          · simp only [ha, ↓reduceIte, neg_neg, Real.exp_log (div_pos hε0 hcard_pos)]
            linarith [mul_nonneg h1ε.le
              (div_nonneg (measureReal_nonneg (μ := ν) (s := {a})) hM_pos.le)]
          · have har : 0 < ν.real {a} := ENNReal.toReal_pos ha (measure_ne_top ν _)
            simp only [ha, ↓reduceIte]; rw [← Real.log_inv, inv_div,
              Real.exp_log (div_pos (mul_pos h1ε har) hM_pos)]
            linarith [div_nonneg hε0.le hcard_pos.le, show (1 - ε) * ν.real {a} /
              ν.real Set.univ = (1 - ε) * (ν.real {a} / ν.real Set.univ) by ring]
    _ = 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_div, mul_div_cancel₀ ε hcard_pos.ne',
          sum_measureReal_singleton, Finset.coe_univ, div_self hM_pos.ne', mul_one, add_sub_cancel]

private lemma forall_satisfiesKraft_le_implies_le_measureEntropyReal (ν : Measure α)
    [IsFiniteMeasure ν] {c : ℝ} (hc : ∀ ℓ : α → ℝ, SatisfiesKraft ℓ → c ≤ totalCodeLength ℓ ν) :
    c ≤ measureEntropyReal ν := by
  classical
  rcases eq_or_ne ν 0 with rfl | hν
  · let M : ℝ := max (Fintype.card α : ℝ) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    simpa using hc (fun _ ↦ Real.log M) (by
      rw [satisfiesKraft_def]; simp only [Real.exp_neg, Real.exp_log hM_pos, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hM_pos.le)).trans_eq
        (mul_inv_cancel₀ hM_pos.ne'))
  have hM_pos : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hν) (measure_ne_top ν _)
  have : Nonempty α := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hν (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s])
  have hbound_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      c ≤ measureEntropyReal ν - ν.real Set.univ * Real.log (1 - ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    let ℓε : α → ℝ := fun a ↦ if ν {a} = 0 then -Real.log (ε / Fintype.card α)
      else Real.log (ν.real Set.univ / ((1 - ε) * ν.real {a}))
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
    refine (hc ℓε (satisfiesKraft_epsPerturb ν hν hε.1 hε.2)).trans_eq ?_
    rw [totalCodeLength_def, measureEntropyReal_eq_sum_log]
    have hterm : ∀ a : α, ℓε a * ν.real {a} =
        (if ν.real {a} = 0 then 0 else ν.real {a} * Real.log (ν.real Set.univ / ν.real {a})) -
          Real.log (1 - ε) * ν.real {a} := fun a ↦ by
      by_cases ha : ν {a} = 0; · simp [Measure.real, ha]
      have har : 0 < ν.real {a} := ENNReal.toReal_pos ha (measure_ne_top ν _)
      simp only [ℓε, ha, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h har.ne']
      rw [show ν.real Set.univ / ((1 - ε) * ν.real {a}) =
          (ν.real Set.univ / ν.real {a}) * (1 - ε)⁻¹ by field_simp,
        Real.log_mul (div_pos hM_pos har).ne' (inv_pos.mpr h1ε).ne', Real.log_inv]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_measureReal_singleton,
      Finset.coe_univ]; ring
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ measureEntropyReal ν - ν.real Set.univ * Real.log (1 - ε)) 0 :=
    continuousAt_const.sub (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
      (ContinuousAt.sub continuousAt_const continuousAt_id)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) hbound_ev

variable [Fintype Ω]

/-- Extended-length characterization of minimax saddle points (Theorem 7). -/
theorem thm7_saddle_characterization_ext {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {μstar : Measure α} (hμstar : μstar = mixMeasure μ p) (hne : μstar ≠ 0)
    {ℓstar : α → ℝ≥0∞} (hℓstar : SatisfiesKraftExt ℓstar) {c : ℝ≥0∞}
    (h1 : ∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓstar ν ≤ c)
    (h2 : ∀ ℓ : α → ℝ≥0∞, SatisfiesKraftExt ℓ → c ≤ totalCodeLengthExt ℓ μstar) :
    (∀ ω, 0 < p ω → totalCodeLengthExt ℓstar (μ ω) = c) ∧
      IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar ∧
      c = measureEntropy μstar ∧ ℓstar = optimalCodeLengthExt μstar := by
  have hmem : μstar ∈ empiricalConvexHull μ := ⟨p, hp0, hp1, hμstar⟩
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have htot_eq : totalCodeLengthExt ℓstar μstar = c := le_antisymm (h1 μstar hmem) (h2 ℓstar hℓstar)
  have hc_eq : c = measureEntropy μstar := le_antisymm ((h2 _
    (satisfiesKraftExt_optimalCodeLengthExt μstar)).trans_eq
    (totalCodeLengthExt_optimalCodeLengthExt_self μstar))
    (htot_eq ▸ measureEntropy_le_totalCodeLengthExt hℓstar μstar)
  have hc_ne_top : c ≠ ⊤ := hc_eq ▸ measureEntropy_ne_top μstar
  refine ⟨fun ω hω ↦ ?_, fun ν hν ↦ ?_, hc_eq, funext fun a ↦
    (expNeg_eq_normalized_singleton_iff hne a).mp
      ((measureEntropy_eq_totalCodeLengthExt_iff hℓstar hne).mp (hc_eq ▸ htot_eq.symm) a)⟩
  · have hr := congrArg ENNReal.toReal
      (show ∑ ω' : Ω, ENNReal.ofReal (p ω') * totalCodeLengthExt ℓstar (μ ω') = c by
        rw [← totalCodeLengthExt_mixMeasure, ← hμstar, htot_eq])
    rw [ENNReal.toReal_sum fun ω' _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hc_ne_top (h1 _ (mem_empiricalConvexHull_self μ ω')))] at hr
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 _)] at hr
    exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hc_ne_top
      (h1 _ (mem_empiricalConvexHull_self μ ω))) hc_ne_top).mp (eq_of_sum_mul_eq_const hp0 hp1
        (fun ω' ↦ ENNReal.toReal_mono hc_ne_top (h1 _ (mem_empiricalConvexHull_self μ ω'))) hr hω)
  · have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
    change measureEntropyReal ν ≤ measureEntropyReal μstar
    rw [← toReal_measureEntropy ν, ← toReal_measureEntropy μstar]
    exact ENNReal.toReal_mono (measureEntropy_ne_top μstar)
      ((measureEntropy_le_totalCodeLengthExt hℓstar ν).trans ((h1 ν hν).trans_eq hc_eq))

/-- Real-valued characterization of minimax saddle points (Theorem 7). -/
theorem thm7_saddle_characterization_real {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {μstar : Measure α} (hμstar : μstar = mixMeasure μ p) (hne : μstar ≠ 0)
    {ℓstar : α → ℝ} (hℓstar : SatisfiesKraft ℓstar) {c : ℝ}
    (h1 : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓstar ν ≤ c)
    (h2 : ∀ ℓ : α → ℝ, SatisfiesKraft ℓ → c ≤ totalCodeLength ℓ μstar) :
    (∀ ω, 0 < p ω → totalCodeLength ℓstar (μ ω) = c) ∧
      IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar ∧
      c = measureEntropyReal μstar ∧ (∀ a, 0 < μstar {a}) ∧
      (∀ a, ℓstar a = Real.log (μstar.real Set.univ / μstar.real {a})) := by
  have hmem : μstar ∈ empiricalConvexHull μ := ⟨p, hp0, hp1, hμstar⟩
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have htot_eq : totalCodeLength ℓstar μstar = c := le_antisymm (h1 μstar hmem) (h2 ℓstar hℓstar)
  have hc_eq : c = measureEntropyReal μstar := le_antisymm
    (forall_satisfiesKraft_le_implies_le_measureEntropyReal μstar h2)
    (htot_eq ▸ measureEntropyReal_le_totalCodeLength hℓstar μstar)
  let Q := codingMeasureOfKraft (fun a ↦ ENNReal.ofReal (ℓstar a))
  have hQ : IsCodingMeasure Q :=
    isCodingMeasure_codingMeasureOfKraft (satisfiesKraftExt_of_real hℓstar)
  have hQr : ∀ a : α, Q.real {a} = Real.exp (-ℓstar a) := fun a ↦ by
    rw [Measure.real, codingMeasureOfKraft_apply,
      show ENNReal.ofReal (ℓstar a) = (Real.toNNReal (ℓstar a) : ℝ≥0∞) from rfl,
      ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (nonneg_of_satisfiesKraft hℓstar a)]
  have hQ_eq : Q = (μstar Set.univ)⁻¹ • μstar :=
    (measureEntropyReal_eq_sum_neg_log_iff hne hQ fun a _ ↦ by
      rw [codingMeasureOfKraft_apply]
      exact ENNReal.coe_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr ENNReal.ofReal_ne_top)).mp
      (by
        simp_rw [hQr, Real.log_exp, neg_neg, ← totalCodeLength_def]
        exact hc_eq.symm.trans htot_eq.symm)
  refine ⟨fun ω hω ↦ eq_of_sum_mul_eq_const hp0 hp1 (fun ω' ↦ h1 _
      (mem_empiricalConvexHull_self μ ω')) (by rw [← totalCodeLength_mixMeasure ℓstar μ hfin hp0,
        ← hμstar, htot_eq]) hω, fun ν hν ↦ by
      have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
      exact (measureEntropyReal_le_totalCodeLength hℓstar ν).trans ((h1 ν hν).trans_eq hc_eq),
    hc_eq, fun a ↦ by
      have h1a := congrArg (· {a}) hQ_eq.symm
      rw [smul_apply, smul_eq_mul, codingMeasureOfKraft_apply] at h1a
      rw [pos_iff_ne_zero]; intro h0; rw [h0, mul_zero] at h1a
      exact ENNReal.coe_ne_zero.mpr (ENNReal.expNeg_eq_zero_iff.not.mpr ENNReal.ofReal_ne_top)
        h1a.symm, fun a ↦ by
      have h1a := congrArg (fun m : Measure α ↦ -Real.log (m.real {a})) hQ_eq
      rw [hQr, Real.log_exp, neg_neg, neg_log_normalize_real] at h1a; exact h1a⟩

private lemma isMaxOn_measureEntropyReal_iff_iSup {μ : Ω → Measure α}
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {μstar : Measure α} (hmem : μstar ∈ empiricalConvexHull μ) :
    IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar ↔
      measureEntropyReal μstar = ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν := by
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  let M : ℝ := (∑ ω : Ω, (μ ω).real Set.univ) * Real.log (Fintype.card α)
  have hbdd_in : ∀ ν ∈ empiricalConvexHull μ, measureEntropyReal ν ≤ M :=
      fun ν ⟨w, hw0, hw1, hν⟩ ↦ by
    subst hν; have := isFiniteMeasure_mixMeasure μ hfin w
    refine (measureEntropyReal_le_mul_log_card _).trans ?_
    have huniv : (mixMeasure μ w).real Set.univ ≤ ∑ ω : Ω, (μ ω).real Set.univ := by
      rw [mixMeasure_real_apply μ hfin hw0]; exact Finset.sum_le_sum fun ω _ ↦
        mul_le_of_le_one_left measureReal_nonneg ((Finset.single_le_sum (fun ω' _ ↦ hw0 ω')
          (Finset.mem_univ ω)).trans_eq hw1)
    by_cases hα : IsEmpty α
    · simp [M, Fintype.card_eq_zero]
    · have : Nonempty α := not_isEmpty_iff.mp hα
      exact mul_le_mul_of_nonneg_right huniv
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
  have hbdd : BddAbove (Set.range fun ν ↦
      ⨆ (_ : ν ∈ empiricalConvexHull μ), measureEntropyReal ν) :=
    ⟨max M 0, Set.forall_mem_range.mpr fun ν ↦ by
      by_cases hν : ν ∈ empiricalConvexHull μ
      · simp [hν, (hbdd_in ν hν).trans (le_max_left _ _)]
      · simp [hν]⟩
  refine ⟨fun hmax ↦ le_antisymm ((show measureEntropyReal μstar =
      ⨆ (_ : μstar ∈ empiricalConvexHull μ), measureEntropyReal μstar by simp [hmem]) ▸
      le_ciSup hbdd μstar) (ciSup_le fun ν ↦ ?_), fun heq ν hν ↦ ?_⟩
  · by_cases hν : ν ∈ empiricalConvexHull μ
    · simp only [ciSup_pos hν]; exact hmax hν
    · simp [hν, measureEntropyReal_nonneg μstar]
  · change measureEntropyReal ν ≤ measureEntropyReal μstar; rw [heq]
    exact (show measureEntropyReal ν =
      ⨆ (_ : ν ∈ empiricalConvexHull μ), measureEntropyReal ν by simp [hν]) ▸ le_ciSup hbdd ν

/-- Uniqueness of the maximum-entropy measure (Theorem 8) when maximum entropy is positive. -/
theorem thm8_unique_max_entropy {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μ₁ μ₂ : Measure α} (hmem₁ : μ₁ ∈ empiricalConvexHull μ) (hmem₂ : μ₂ ∈ empiricalConvexHull μ)
    (hmax₁ : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μ₁)
    (hmax₂ : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μ₂) : μ₁ = μ₂ := by
  have hfin₁ := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem₁
  have hfin₂ := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem₂
  have heq₁ := (isMaxOn_measureEntropyReal_iff_iSup hfin hmem₁).mp hmax₁
  have heq₂ := (isMaxOn_measureEntropyReal_iff_iSup hfin hmem₂).mp hmax₂
  have hpos₁ : 0 < measureEntropyReal μ₁ := heq₁ ▸ hpos
  have hne₁ : μ₁ ≠ 0 := fun h0 ↦ by simp [h0] at hpos₁
  have hne₂ : μ₂ ≠ 0 := fun h0 ↦ by
    have h : 0 < measureEntropyReal μ₂ := heq₂ ▸ hpos; simp [h0] at h
  by_cases hnorm : (μ₁ Set.univ)⁻¹ • μ₁ = (μ₂ Set.univ)⁻¹ • μ₂
  · have hM₁_pos : 0 < μ₁.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hne₁) (measure_ne_top _ _)
    have hsh_pos : 0 < shannonEntropyReal ((μ₁ Set.univ)⁻¹ • μ₁) := by
      rw [measureEntropyReal_def] at hpos₁; exact (mul_pos_iff_of_pos_left hM₁_pos).mp hpos₁
    have hmr_eq : μ₁.real Set.univ = μ₂.real Set.univ := by
      have h := heq₁.trans heq₂.symm
      rw [measureEntropyReal_def, measureEntropyReal_def, hnorm] at h
      exact mul_right_cancel₀ (hnorm ▸ hsh_pos.ne') h
    have hm_eq : μ₁ Set.univ = μ₂ Set.univ := by
      rw [← ofReal_measureReal (measure_ne_top μ₁ _), ← ofReal_measureReal (measure_ne_top μ₂ _),
        hmr_eq]
    have h1 := congrArg (μ₁ Set.univ • ·) hnorm
    rwa [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_eq_zero.not.mpr hne₁)
        (measure_ne_top _ _), one_smul, hm_eq, smul_smul, ENNReal.mul_inv_cancel
        (Measure.measure_univ_eq_zero.not.mpr hne₂) (measure_ne_top _ _), one_smul] at h1
  · have hlt := strict_concavity_measureEntropyReal_lt hne₁ hne₂ hnorm
      (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num)
    have hle := hmax₁ (empiricalConvexHull_mix μ hmem₁ hmem₂
      (a := (1 / 2 : ℝ≥0)) (b := (1 / 2 : ℝ≥0)) (by norm_num))
    change measureEntropyReal ((1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂) ≤
      measureEntropyReal μ₁ at hle
    push_cast at hlt; linarith [heq₁.trans heq₂.symm]

private lemma saddle_ext_ne_zero {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μs : Measure α} (hmem : μs ∈ empiricalConvexHull μ)
    {ℓs : α → ℝ≥0∞} (hℓs : SatisfiesKraftExt ℓs) {cs : ℝ≥0∞}
    (hus : ∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓs ν ≤ cs)
    (hls : ∀ ℓ : α → ℝ≥0∞, SatisfiesKraftExt ℓ → cs ≤ totalCodeLengthExt ℓ μs) : μs ≠ 0 := by
  intro h0
  have : Nonempty Ω := by
    obtain ⟨w, _, hw1, _⟩ := hmem
    by_contra h; rw [not_nonempty_iff] at h; simp at hw1
  have hcs0 : cs = 0 := le_antisymm
    (by simpa [h0] using hls (fun _ ↦ ⊤) (by simp [satisfiesKraftExt_def])) zero_le
  obtain ⟨μm, hm_mem, hm_max⟩ := exists_max_entropy_empiricalConvexHull μ hfin
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hm_mem
  have hm0 : measureEntropy μm = 0 := le_antisymm
    ((measureEntropy_le_totalCodeLengthExt hℓs μm).trans ((hus μm hm_mem).trans_eq hcs0)) zero_le
  have hmr0 : measureEntropyReal μm = 0 := by rw [← toReal_measureEntropy μm, hm0]; simp
  rw [(isMaxOn_measureEntropyReal_iff_iSup hfin hm_mem).mp hm_max] at hmr0; linarith

private lemma saddle_real_ne_zero {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μs : Measure α} (hmem : μs ∈ empiricalConvexHull μ) {ℓs : α → ℝ} (hℓs : SatisfiesKraft ℓs)
    {cs : ℝ} (hus : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓs ν ≤ cs)
    (hls : ∀ ℓ : α → ℝ, SatisfiesKraft ℓ → cs ≤ totalCodeLength ℓ μs) : μs ≠ 0 := by
  intro h0
  have : Nonempty Ω := by
    obtain ⟨w, _, hw1, _⟩ := hmem
    by_contra h; rw [not_nonempty_iff] at h; simp at hw1
  obtain ⟨μm, hm_mem, hm_max⟩ := exists_max_entropy_empiricalConvexHull μ hfin
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hm_mem
  have hm_pos : 0 < measureEntropyReal μm := by
    rw [(isMaxOn_measureEntropyReal_iff_iSup hfin hm_mem).mp hm_max]; exact hpos
  have : Nonempty α := by
    by_contra h; rw [not_nonempty_iff] at h
    have hμ0 : μm = 0 := Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]
    simp [hμ0] at hm_pos
  have hℓ_unif : SatisfiesKraft (fun _ : α ↦ Real.log (Fintype.card α)) := by
    rw [satisfiesKraft_def]; simp only [Real.exp_neg, Real.exp_log (by positivity :
      (0 : ℝ) < Fintype.card α), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).le
  have hcs0 : cs ≤ 0 := by simpa [h0, totalCodeLength_def] using hls _ hℓ_unif
  have hle := (measureEntropyReal_le_totalCodeLength hℓs μm).trans (hus μm hm_mem)
  linarith

/-- Uniqueness of extended-length minimax saddle points (Theorem 8). -/
theorem thm8_unique_saddle_ext {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μ₁ μ₂ : Measure α} (hmem₁ : μ₁ ∈ empiricalConvexHull μ) (hmem₂ : μ₂ ∈ empiricalConvexHull μ)
    {ℓ₁ ℓ₂ : α → ℝ≥0∞} (hℓ₁ : SatisfiesKraftExt ℓ₁) (hℓ₂ : SatisfiesKraftExt ℓ₂) {c₁ c₂ : ℝ≥0∞}
    (hu₁ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓ₁ ν ≤ c₁)
    (hl₁ : ∀ ℓ : α → ℝ≥0∞, SatisfiesKraftExt ℓ → c₁ ≤ totalCodeLengthExt ℓ μ₁)
    (hu₂ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓ₂ ν ≤ c₂)
    (hl₂ : ∀ ℓ : α → ℝ≥0∞, SatisfiesKraftExt ℓ → c₂ ≤ totalCodeLengthExt ℓ μ₂) :
    μ₁ = μ₂ ∧ ℓ₁ = ℓ₂ ∧ c₁ = c₂ := by
  obtain ⟨p₁, hp₁0, hp₁1, hμ₁⟩ := (mem_empiricalConvexHull_iff μ μ₁).mp hmem₁
  obtain ⟨p₂, hp₂0, hp₂1, hμ₂⟩ := (mem_empiricalConvexHull_iff μ μ₂).mp hmem₂
  obtain ⟨_, hmax₁, hc₁, hcode₁⟩ := thm7_saddle_characterization_ext hfin hp₁0 hp₁1 hμ₁
    (saddle_ext_ne_zero hfin hpos hmem₁ hℓ₁ hu₁ hl₁) hℓ₁ hu₁ hl₁
  obtain ⟨_, hmax₂, hc₂, hcode₂⟩ := thm7_saddle_characterization_ext hfin hp₂0 hp₂1 hμ₂
    (saddle_ext_ne_zero hfin hpos hmem₂ hℓ₂ hu₂ hl₂) hℓ₂ hu₂ hl₂
  have hμeq := thm8_unique_max_entropy hfin hpos hmem₁ hmem₂ hmax₁ hmax₂
  exact ⟨hμeq, by rw [hcode₁, hcode₂, hμeq], by rw [hc₁, hc₂, hμeq]⟩

/-- Uniqueness of extended-length minimax codes (Theorem 8). -/
theorem thm8_unique_code_ext {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μstar : Measure α} (hmem : μstar ∈ empiricalConvexHull μ)
    {ℓ₁ ℓ₂ : α → ℝ≥0∞} (hℓ₁ : SatisfiesKraftExt ℓ₁) (hℓ₂ : SatisfiesKraftExt ℓ₂)
    (hu₁ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓ₁ ν ≤ measureEntropy μstar)
    (hu₂ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLengthExt ℓ₂ ν ≤ measureEntropy μstar) :
    ℓ₁ = ℓ₂ := by
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have hl : ∀ ℓ : α → ℝ≥0∞, SatisfiesKraftExt ℓ →
      measureEntropy μstar ≤ totalCodeLengthExt ℓ μstar :=
    fun _ hℓ ↦ measureEntropy_le_totalCodeLengthExt hℓ μstar
  exact (thm8_unique_saddle_ext hfin hpos hmem hmem hℓ₁ hℓ₂ hu₁ hl hu₂ hl).2.1

/-- Direct midpoint uniqueness proof for real-valued minimax optimal codes (Theorem 8). -/
theorem thm8_unique_code_real {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    {μstar : Measure α} (hmem : μstar ∈ empiricalConvexHull μ) (hne : μstar ≠ 0)
    {ℓ₁ ℓ₂ : α → ℝ} (hℓ₁ : SatisfiesKraft ℓ₁) (hℓ₂ : SatisfiesKraft ℓ₂) {c : ℝ}
    (hu₁ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓ₁ ν ≤ c)
    (hu₂ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓ₂ ν ≤ c)
    (hl : ∀ ℓ : α → ℝ, SatisfiesKraft ℓ → c ≤ totalCodeLength ℓ μstar) : ℓ₁ = ℓ₂ := by
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have hM_pos : 0 < μstar.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hne) (measure_ne_top μstar _)
  have : Nonempty α := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hne (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s])
  let e₁ : α → ℝ := fun a ↦ Real.exp (-ℓ₁ a / 2)
  let e₂ : α → ℝ := fun a ↦ Real.exp (-ℓ₂ a / 2)
  have he₁ : ∀ a, e₁ a ^ 2 = Real.exp (-ℓ₁ a) := fun a ↦ by
    dsimp [e₁]; rw [sq, ← Real.exp_add]; ring_nf
  have he₂ : ∀ a, e₂ a ^ 2 = Real.exp (-ℓ₂ a) := fun a ↦ by
    dsimp [e₂]; rw [sq, ← Real.exp_add]; ring_nf
  have he₁₂ : ∀ a, e₁ a * e₂ a = Real.exp (-((ℓ₁ a + ℓ₂ a) / 2)) := fun a ↦ by
    dsimp [e₁, e₂]; rw [← Real.exp_add]; ring_nf
  let S : ℝ := ∑ a : α, Real.exp (-((ℓ₁ a + ℓ₂ a) / 2))
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let ℓt : α → ℝ := fun a ↦ (ℓ₁ a + ℓ₂ a) / 2 + Real.log S
  have hℓt : SatisfiesKraft ℓt := by
    rw [satisfiesKraft_def]; simp_rw [fun a ↦ show Real.exp (-ℓt a) =
      Real.exp (-((ℓ₁ a + ℓ₂ a) / 2)) / S by
        rw [show -ℓt a = -((ℓ₁ a + ℓ₂ a) / 2) + -Real.log S by dsimp [ℓt]; ring,
          Real.exp_add, Real.exp_neg (Real.log S), Real.exp_log hS_pos, ← div_eq_mul_inv],
      ← Finset.sum_div]; change S / S ≤ 1; rw [div_self hS_pos.ne']
  have htot_lt : totalCodeLength ℓt μstar ≤ c + μstar.real Set.univ * Real.log S := by
    have hconst : ∑ a : α, Real.log S * μstar.real {a} = μstar.real Set.univ * Real.log S := by
      rw [← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, mul_comm]
    have hadd : ∑ a : α, (ℓ₁ a + ℓ₂ a) / 2 * μstar.real {a} =
        (totalCodeLength ℓ₁ μstar + totalCodeLength ℓ₂ μstar) / 2 := by
      rw [totalCodeLength_def, totalCodeLength_def, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : totalCodeLength ℓt μstar = (totalCodeLength ℓ₁ μstar + totalCodeLength ℓ₂ μstar) / 2 +
        μstar.real Set.univ * Real.log S := by
      rw [totalCodeLength_def]; simp_rw [ℓt, add_mul, Finset.sum_add_distrib, hconst, hadd]
    linarith [h1, hu₁ μstar hmem, hu₂ μstar hmem]
  have hS_ge : 1 ≤ S := (Real.log_nonneg_iff hS_pos).mp (by nlinarith [hl ℓt hℓt, htot_lt, hM_pos])
  have hsum_sq : ∑ a : α, (e₁ a - e₂ a) ^ 2 ≤ 0 := by
    have h1 := (satisfiesKraft_def ℓ₁).mp hℓ₁; have h2 := (satisfiesKraft_def ℓ₂).mp hℓ₂
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, he₁, he₂, mul_assoc,
      ← Finset.mul_sum, he₁₂]
    change _ - 2 * S + _ ≤ 0; linarith
  ext a
  have hle0 : (e₁ a - e₂ a) ^ 2 ≤ 0 := (Finset.single_le_sum (fun b _ ↦ sq_nonneg (e₁ b - e₂ b))
    (Finset.mem_univ a)).trans hsum_sq
  have heq : e₁ a = e₂ a := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
  linarith [Real.exp_injective heq]

/-- Uniqueness of real-valued minimax saddle points when the maximum entropy is positive. -/
theorem thm8_unique_saddle_real {μ : Ω → Measure α} (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μ₁ μ₂ : Measure α} (hmem₁ : μ₁ ∈ empiricalConvexHull μ) (hmem₂ : μ₂ ∈ empiricalConvexHull μ)
    {ℓ₁ ℓ₂ : α → ℝ} (hℓ₁ : SatisfiesKraft ℓ₁) (hℓ₂ : SatisfiesKraft ℓ₂) {c₁ c₂ : ℝ}
    (hu₁ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓ₁ ν ≤ c₁)
    (hl₁ : ∀ ℓ : α → ℝ, SatisfiesKraft ℓ → c₁ ≤ totalCodeLength ℓ μ₁)
    (hu₂ : ∀ ν ∈ empiricalConvexHull μ, totalCodeLength ℓ₂ ν ≤ c₂)
    (hl₂ : ∀ ℓ : α → ℝ, SatisfiesKraft ℓ → c₂ ≤ totalCodeLength ℓ μ₂) :
    μ₁ = μ₂ ∧ ℓ₁ = ℓ₂ ∧ c₁ = c₂ := by
  obtain ⟨p₁, hp₁0, hp₁1, hμ₁⟩ := (mem_empiricalConvexHull_iff μ μ₁).mp hmem₁
  obtain ⟨p₂, hp₂0, hp₂1, hμ₂⟩ := (mem_empiricalConvexHull_iff μ μ₂).mp hmem₂
  obtain ⟨_, hmax₁, hc₁, _, hcode₁⟩ := thm7_saddle_characterization_real hfin hp₁0 hp₁1 hμ₁
    (saddle_real_ne_zero hfin hpos hmem₁ hℓ₁ hu₁ hl₁) hℓ₁ hu₁ hl₁
  obtain ⟨_, hmax₂, hc₂, _, hcode₂⟩ := thm7_saddle_characterization_real hfin hp₂0 hp₂1 hμ₂
    (saddle_real_ne_zero hfin hpos hmem₂ hℓ₂ hu₂ hl₂) hℓ₂ hu₂ hl₂
  have hμeq := thm8_unique_max_entropy hfin hpos hmem₁ hmem₂ hmax₁ hmax₂
  exact ⟨hμeq, funext fun a ↦ by rw [hcode₁ a, hcode₂ a, hμeq], by rw [hc₁, hc₂, hμeq]⟩

end SaddleAndUniqueness

/-! ### 5. Minimax vs. min-mean, subset projection, and scoring rules -/

section MinimaxMinMeanAndScoring
variable {Ω α : Type*}

private lemma nonempty_satisfiesKraft [Fintype α] : Nonempty {ℓ : α → ℝ // SatisfiesKraft ℓ} := by
  by_cases hα : IsEmpty α
  · exact ⟨⟨0, by simp [satisfiesKraft_def]⟩⟩
  · have : Nonempty α := not_isEmpty_iff.mp hα
    exact ⟨⟨fun _ ↦ Real.log (Fintype.card α), by
      rw [satisfiesKraft_def]; simp only [Real.exp_neg, Real.exp_log (by positivity :
        (0 : ℝ) < Fintype.card α), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).le⟩⟩

private lemma nonempty_of_prob [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 := IsProbabilityMeasure.measure_univ (μ := P)
  simp [Set.eq_empty_of_isEmpty Set.univ] at h1

variable [Fintype α] [MeasurableSpace α]

/-- Extended minimax total code length `⨅ ℓ, ⨆ ω, totalCodeLengthExt ℓ (μ ω)`. -/
noncomputable def minimaxCodeLengthExt (μ : Ω → Measure α) : ℝ≥0∞ :=
  ⨅ (ℓ : α → ℝ≥0∞) (_ : SatisfiesKraftExt ℓ), ⨆ ω : Ω, totalCodeLengthExt ℓ (μ ω)
theorem minimaxCodeLengthExt_def (μ : Ω → Measure α) : minimaxCodeLengthExt μ =
    ⨅ (ℓ : α → ℝ≥0∞) (_ : SatisfiesKraftExt ℓ), ⨆ ω : Ω, totalCodeLengthExt ℓ (μ ω) := by
  rw [minimaxCodeLengthExt]

/-- Extended minimum mean code length `⨅ ℓ, ∫⁻ ω, totalCodeLengthExt ℓ (μ ω) ∂P`. -/
noncomputable def minMeanCodeLengthExt [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure α) :
    ℝ≥0∞ := ⨅ (ℓ : α → ℝ≥0∞) (_ : SatisfiesKraftExt ℓ), ∫⁻ ω, totalCodeLengthExt ℓ (μ ω) ∂P
theorem minMeanCodeLengthExt_def [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure α) :
    minMeanCodeLengthExt P μ =
      ⨅ (ℓ : α → ℝ≥0∞) (_ : SatisfiesKraftExt ℓ), ∫⁻ ω, totalCodeLengthExt ℓ (μ ω) ∂P := by
  rw [minMeanCodeLengthExt]

/-- Real-valued minimax total code length over `SatisfiesKraft`. -/
noncomputable def minimaxCodeLength (μ : Ω → Measure α) : ℝ :=
  ⨅ ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ}, ⨆ ω : Ω, totalCodeLength ℓ.1 (μ ω)
theorem minimaxCodeLength_def (μ : Ω → Measure α) : minimaxCodeLength μ =
    ⨅ ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ}, ⨆ ω : Ω, totalCodeLength ℓ.1 (μ ω) := by
  rw [minimaxCodeLength]

/-- Real-valued minimum mean code length over `SatisfiesKraft`. -/
noncomputable def minMeanCodeLength [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure α) : ℝ :=
  ⨅ ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ}, ∫ ω, totalCodeLength ℓ.1 (μ ω) ∂P
theorem minMeanCodeLength_def [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure α) :
    minMeanCodeLength P μ =
      ⨅ ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ}, ∫ ω, totalCodeLength ℓ.1 (μ ω) ∂P := by
  rw [minMeanCodeLength]

/-- A measure `μstar` induces a cost-stable code on `C` if `totalCodeLengthExt (optimalCodeLengthExt
μstar) ν = measureEntropy μstar` for every `ν ∈ C`. -/
def IsCostStableOn (C : Set (Measure α)) (μstar : Measure α) : Prop :=
  ∀ ν ∈ C, totalCodeLengthExt (optimalCodeLengthExt μstar) ν = measureEntropy μstar
theorem isCostStableOn_def (C : Set (Measure α)) (μstar : Measure α) : IsCostStableOn C μstar ↔
    ∀ ν ∈ C, totalCodeLengthExt (optimalCodeLengthExt μstar) ν = measureEntropy μstar := Iff.rfl

/-- Expert payoff under the logarithmic scoring rule `f - k * ∑ a, (-log Q{a}) * ν{a}`. -/
noncomputable def expertPayoff (f k : ℝ) (Q ν : Measure α) : ℝ :=
  f - k * ∑ a : α, (-Real.log (Q.real {a})) * ν.real {a}
theorem expertPayoff_def (f k : ℝ) (Q ν : Measure α) :
    expertPayoff f k Q ν = f - k * ∑ a : α, (-Real.log (Q.real {a})) * ν.real {a} := by
  rw [expertPayoff]

section MinimaxMinMean
variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

omit [Fintype Ω] in
theorem lintegral_totalCodeLengthExt_eq [Finite Ω] (P : Measure Ω) (μ : Ω → Measure α)
    (ℓ : α → ℝ≥0∞) :
    ∫⁻ ω, totalCodeLengthExt ℓ (μ ω) ∂P = totalCodeLengthExt ℓ (expectationMeasure P μ) := by
  let _ := Fintype.ofFinite Ω
  rw [lintegral_fintype, expectationMeasure_eq_sum]
  simp only [totalCodeLengthExt_def, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

omit [Fintype Ω] in
theorem integral_totalCodeLength_eq [Finite Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) (ℓ : α → ℝ) :
    ∫ ω, totalCodeLength ℓ (μ ω) ∂P = totalCodeLength ℓ (expectationMeasure P μ) := by
  let _ := Fintype.ofFinite Ω
  have : DiscreteMeasurableSpace Ω := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  rw [integral_fintype Integrable.of_finite, expectationMeasure_eq_mixMeasure,
    totalCodeLength_mixMeasure ℓ μ hfin (fun _ ↦ measureReal_nonneg)]; simp [smul_eq_mul]

variable [MeasurableSingletonClass α]

omit [Fintype Ω] in
theorem minMeanCodeLengthExt_eq [Finite Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    minMeanCodeLengthExt P μ = measureEntropy (expectationMeasure P μ) := by
  let _ := Fintype.ofFinite Ω
  have := isFiniteMeasure_expectationMeasure P μ hfin
  rw [minMeanCodeLengthExt_def]; simp_rw [lintegral_totalCodeLengthExt_eq]
  exact le_antisymm ((iInf₂_le (optimalCodeLengthExt (expectationMeasure P μ))
    (satisfiesKraftExt_optimalCodeLengthExt _)).trans_eq
    (totalCodeLengthExt_optimalCodeLengthExt_self _))
    (le_iInf₂ fun ℓ hℓ ↦ measureEntropy_le_totalCodeLengthExt hℓ _)

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem minimaxCodeLengthExt_eq [Nonempty Ω] (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    minimaxCodeLengthExt μ = ⨆ ν ∈ empiricalConvexHull μ, measureEntropy ν := by
  obtain ⟨μstar, hmem, ℓstar, hℓstar, c, hupper, hlower⟩ := thm5_minimax_ext μ hfin
  have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have hle_c : minimaxCodeLengthExt μ ≤ c := by
    rw [minimaxCodeLengthExt_def]
    exact iInf₂_le_of_le ℓstar hℓstar (iSup_le fun ω ↦ hupper _ (mem_empiricalConvexHull_self μ ω))
  have hc_le : c ≤ minimaxCodeLengthExt μ := by
    rw [minimaxCodeLengthExt_def]; refine le_iInf₂ fun ℓ hℓ ↦ (hlower ℓ hℓ).trans ?_
    obtain ⟨w, hw0, hw1, rfl⟩ := hmem; rw [totalCodeLengthExt_mixMeasure]
    exact (Finset.sum_le_sum fun ω _ ↦ mul_le_mul' le_rfl (le_iSup (fun ω' ↦
      totalCodeLengthExt ℓ (μ ω')) ω)).trans_eq (by rw [← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw0 ω), hw1, ENNReal.ofReal_one, one_mul])
  rw [le_antisymm hle_c hc_le]
  refine le_antisymm ?_ (iSup₂_le fun ν hν ↦ by
    have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
    exact (measureEntropy_le_totalCodeLengthExt hℓstar ν).trans (hupper ν hν))
  exact ((hlower _ (satisfiesKraftExt_optimalCodeLengthExt μstar)).trans_eq
    (totalCodeLengthExt_optimalCodeLengthExt_self μstar)).trans
    (le_iSup₂ (f := fun ν _ ↦ measureEntropy ν) μstar hmem)

omit [Fintype Ω] in
theorem minMeanCodeLength_eq [Finite Ω] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    minMeanCodeLength P μ = measureEntropyReal (expectationMeasure P μ) := by
  let _ := Fintype.ofFinite Ω
  have := isFiniteMeasure_expectationMeasure P μ hfin; have := nonempty_satisfiesKraft (α := α)
  rw [minMeanCodeLength_def]; simp_rw [integral_totalCodeLength_eq P μ hfin]
  have hbdd : BddBelow (Set.range fun ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ} ↦
      totalCodeLength ℓ.1 (expectationMeasure P μ)) := ⟨measureEntropyReal (expectationMeasure P μ),
    Set.forall_mem_range.mpr fun ℓ ↦ measureEntropyReal_le_totalCodeLength ℓ.2 _⟩
  exact le_antisymm
    (forall_satisfiesKraft_le_implies_le_measureEntropyReal _ fun ℓ hℓ ↦ ciInf_le hbdd ⟨ℓ, hℓ⟩)
    (le_ciInf fun ℓ ↦ measureEntropyReal_le_totalCodeLength ℓ.2 _)

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem minimaxCodeLength_eq [Nonempty Ω] (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    minimaxCodeLength μ = ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν := by
  have := nonempty_satisfiesKraft (α := α)
  have hnn : ∀ ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ}, 0 ≤ ⨆ ω : Ω, totalCodeLength ℓ.1 (μ ω) :=
    fun ℓ ↦ le_ciSup_of_le (Finite.bddAbove_range _) (Classical.arbitrary Ω) (by
      rw [totalCodeLength_def]
      exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (nonneg_of_satisfiesKraft ℓ.2 a)
        measureReal_nonneg)
  by_cases hne : ∃ ω, μ ω ≠ 0
  · obtain ⟨μstar, hmem, hμstar0, hmax⟩ := exists_nonzero_max_entropy_empiricalConvexHull μ hfin hne
    have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
    obtain ⟨p, hp0, hp1, hμstar⟩ := (mem_empiricalConvexHull_iff μ μstar).mp hmem
    have : Nonempty α := by
      by_contra hemp; rw [not_nonempty_iff] at hemp
      exact hμstar0 (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s])
    have hlow : ∀ ℓ : {ℓ : α → ℝ // SatisfiesKraft ℓ},
        measureEntropyReal μstar ≤ ⨆ ω : Ω, totalCodeLength ℓ.1 (μ ω) := fun ℓ ↦ by
      refine (measureEntropyReal_le_totalCodeLength ℓ.2 μstar).trans ?_
      rw [hμstar, totalCodeLength_mixMeasure _ μ hfin hp0]
      exact (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (le_ciSup
        (Finite.bddAbove_range (fun ω' ↦ totalCodeLength ℓ.1 (μ ω'))) ω) (hp0 ω)).trans_eq
        (by rw [← Finset.sum_mul, hp1, one_mul])
    have hge : measureEntropyReal μstar ≤ minimaxCodeLength μ := by
      rw [minimaxCodeLength_def]; exact le_ciInf hlow
    let Mbar : ℝ := ∑ ω : Ω, (μ ω).real Set.univ
    have hM_pos : 0 < μstar.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr hμstar0) (measure_ne_top _ _)
    have hbound_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        minimaxCodeLength μ ≤ measureEntropyReal μstar - Mbar * Real.log (1 - ε) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      let ℓε : α → ℝ := fun a ↦ if μstar {a} = 0 then -Real.log (ε / Fintype.card α)
        else Real.log (μstar.real Set.univ / ((1 - ε) * μstar.real {a}))
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
      have hlog1ε : Real.log (1 - ε) ≤ 0 := Real.log_nonpos h1ε.le (sub_le_self 1 hε.1.le)
      refine (ciInf_le ⟨measureEntropyReal μstar, Set.forall_mem_range.mpr hlow⟩
        ⟨ℓε, satisfiesKraft_epsPerturb μstar hμstar0 hε.1 hε.2⟩).trans (ciSup_le fun ω ↦ ?_)
      have := hfin ω
      have hsupp_ω : ∀ a : α, μstar {a} = 0 → (μ ω) {a} = 0 := fun a ha ↦
        singleton_eq_zero_of_isMaxOn hfin hmem hμstar0 hmax (mem_empiricalConvexHull_self μ ω) ha
      have htop_ω : totalCodeLengthExt (optimalCodeLengthExt μstar) (μ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top (measureEntropy_ne_top μstar)
          (totalCodeLengthExt_optimal_le_of_isMaxOn hfin hmem hμstar0 hmax
            (mem_empiricalConvexHull_self μ ω))
      have hsum_ω : totalCodeLength ℓε (μ ω) =
          (totalCodeLengthExt (optimalCodeLengthExt μstar) (μ ω)).toReal -
            Real.log (1 - ε) * (μ ω).real Set.univ := by
        rw [totalCodeLength_def, totalCodeLengthExt_def, ENNReal.toReal_sum fun a _ ↦
          ne_top_of_le_ne_top htop_ω (by
            rw [totalCodeLengthExt_def]; exact Finset.single_le_sum (f := fun b ↦
              optimalCodeLengthExt μstar b * (μ ω) {b}) (fun _ _ ↦ zero_le) (Finset.mem_univ a)),
          ← Finset.coe_univ, ← sum_measureReal_singleton Finset.univ, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : μstar {a} = 0
        · have hμa := hsupp_ω a ha; simp [Measure.real, ha, hμa]
        · have har : 0 < μstar.real {a} := ENNReal.toReal_pos ha (measure_ne_top _ _)
          simp only [ℓε, ha, ↓reduceIte, optimalCodeLengthExt_apply]
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div har).mpr
            (measureReal_mono (Set.subset_univ _)))), ← Measure.real_def,
            show μstar.real Set.univ / ((1 - ε) * μstar.real {a}) =
              (μstar.real Set.univ / μstar.real {a}) * (1 - ε)⁻¹ by field_simp,
            Real.log_mul (div_pos hM_pos har).ne' (inv_pos.mpr h1ε).ne', Real.log_inv]
          ring
      have hle_opt : (totalCodeLengthExt (optimalCodeLengthExt μstar) (μ ω)).toReal ≤
          measureEntropyReal μstar := by
        rw [← toReal_measureEntropy μstar]
        exact ENNReal.toReal_mono (measureEntropy_ne_top μstar)
          (totalCodeLengthExt_optimal_le_of_isMaxOn hfin hmem hμstar0 hmax
            (mem_empiricalConvexHull_self μ ω))
      have hle_Mbar : -Real.log (1 - ε) * (μ ω).real Set.univ ≤ -Real.log (1 - ε) * Mbar :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun ω' _ ↦ measureReal_nonneg)
          (Finset.mem_univ ω)) (neg_nonneg.mpr hlog1ε)
      linarith
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ measureEntropyReal μstar - Mbar * Real.log (1 - ε)) 0 :=
      continuousAt_const.sub (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
        (ContinuousAt.sub continuousAt_const continuousAt_id)))
    have hle : minimaxCodeLength μ ≤ measureEntropyReal μstar :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) hbound_ev
    rw [le_antisymm hle hge, (isMaxOn_measureEntropyReal_iff_iSup hfin hmem).mp hmax]
  · push Not at hne
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›; have hmem₀ := mem_empiricalConvexHull_self μ ω₀
    have hzero : ∀ ν ∈ empiricalConvexHull μ, measureEntropyReal ν = 0 := fun ν hν ↦ by
      obtain ⟨w, _, _, rfl⟩ := (mem_empiricalConvexHull_iff μ ν).mp hν
      simp [mixMeasure_def, hne]
    have h0 : minimaxCodeLength μ = 0 := by
      rw [minimaxCodeLength_def]; refine le_antisymm ?_ (le_ciInf hnn)
      exact (ciInf_le ⟨0, Set.forall_mem_range.mpr hnn⟩
        (Classical.arbitrary {ℓ : α → ℝ // SatisfiesKraft ℓ})).trans_eq
        (by simp [totalCodeLength_def, hne, ciSup_const])
    have hmax₀ : IsMaxOn measureEntropyReal (empiricalConvexHull μ) (μ ω₀) := fun ν hν ↦ by
      change measureEntropyReal ν ≤ measureEntropyReal (μ ω₀); rw [hzero ν hν, hzero _ hmem₀]
    rw [h0, ← (isMaxOn_measureEntropyReal_iff_iSup hfin hmem₀).mp hmax₀, hzero _ hmem₀]

/-- Extended-length Theorem 9: minimax total code length equals minimum mean code length iff the
expectation measure `expectationMeasure P μ` maximizes entropy on `empiricalConvexHull μ`. -/
theorem thm9_minimax_eq_minMean_iff (P : Measure Ω) [IsProbabilityMeasure P] (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    minimaxCodeLengthExt μ = minMeanCodeLengthExt P μ ↔
      IsMaxOn measureEntropyReal (empiricalConvexHull μ) (expectationMeasure P μ) := by
  have := nonempty_of_prob P
  have hE_mem : expectationMeasure P μ ∈ empiricalConvexHull μ :=
    (empiricalConvexHull_eq_range_expectationMeasure μ).symm ▸ ⟨P, inferInstance, rfl⟩
  have := isFiniteMeasure_expectationMeasure P μ hfin
  rw [minimaxCodeLengthExt_eq μ hfin, minMeanCodeLengthExt_eq P μ hfin]
  refine ⟨fun heq ν hν ↦ ?_, fun hmax ↦ le_antisymm (iSup₂_le fun ν hν ↦ ?_)
      (le_iSup₂ (f := fun ν _ ↦ measureEntropy ν) (expectationMeasure P μ) hE_mem)⟩
  · have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
    change measureEntropyReal ν ≤ measureEntropyReal (expectationMeasure P μ)
    rw [← toReal_measureEntropy ν, ← toReal_measureEntropy (expectationMeasure P μ)]
    exact ENNReal.toReal_mono (measureEntropy_ne_top _)
      (heq ▸ le_iSup₂ (f := fun ν _ ↦ measureEntropy ν) ν hν)
  · have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
    rw [measureEntropy_eq_ofReal_measureEntropyReal ν,
      measureEntropy_eq_ofReal_measureEntropyReal (expectationMeasure P μ)]
    exact ENNReal.ofReal_le_ofReal (hmax hν)

/-- Uniqueness form of Theorem 9 (extended lengths) when maximum entropy is strictly positive. -/
theorem thm9_minimax_eq_minMean_iff_eq (P : Measure Ω) [IsProbabilityMeasure P] (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μstar : Measure α} (hmem : μstar ∈ empiricalConvexHull μ)
    (hmax : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar) :
    minimaxCodeLengthExt μ = minMeanCodeLengthExt P μ ↔ expectationMeasure P μ = μstar := by
  have := nonempty_of_prob P
  have hE_mem : expectationMeasure P μ ∈ empiricalConvexHull μ :=
    (empiricalConvexHull_eq_range_expectationMeasure μ).symm ▸ ⟨P, inferInstance, rfl⟩
  rw [thm9_minimax_eq_minMean_iff P μ hfin]
  exact ⟨fun hmaxE ↦ thm8_unique_max_entropy hfin hpos hE_mem hmem hmaxE hmax, fun h ↦ h ▸ hmax⟩

/-- Real-valued Theorem 9: minimax total code length equals minimum mean code length iff the
expectation measure `expectationMeasure P μ` maximizes entropy on `empiricalConvexHull μ`. -/
theorem thm9_minimax_eq_minMean_real_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) :
    minimaxCodeLength μ = minMeanCodeLength P μ ↔
      IsMaxOn measureEntropyReal (empiricalConvexHull μ) (expectationMeasure P μ) := by
  have := nonempty_of_prob P
  have hE_mem : expectationMeasure P μ ∈ empiricalConvexHull μ :=
    (empiricalConvexHull_eq_range_expectationMeasure μ).symm ▸ ⟨P, inferInstance, rfl⟩
  rw [minimaxCodeLength_eq μ hfin, minMeanCodeLength_eq P μ hfin,
    isMaxOn_measureEntropyReal_iff_iSup hfin hE_mem, eq_comm]

/-- Uniqueness form of real-valued Theorem 9 when maximum entropy is strictly positive. -/
theorem thm9_minimax_eq_minMean_real_iff_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω))
    (hpos : 0 < ⨆ ν ∈ empiricalConvexHull μ, measureEntropyReal ν)
    {μstar : Measure α} (hmem : μstar ∈ empiricalConvexHull μ)
    (hmax : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar) :
    minimaxCodeLength μ = minMeanCodeLength P μ ↔ expectationMeasure P μ = μstar := by
  have := nonempty_of_prob P
  have hE_mem : expectationMeasure P μ ∈ empiricalConvexHull μ :=
    (empiricalConvexHull_eq_range_expectationMeasure μ).symm ▸ ⟨P, inferInstance, rfl⟩
  rw [thm9_minimax_eq_minMean_real_iff P μ hfin]
  exact ⟨fun hmaxE ↦ thm8_unique_max_entropy hfin hpos hE_mem hmem hmaxE hmax, fun h ↦ h ▸ hmax⟩

omit [Fintype Ω] [MeasurableSingletonClass α] in
theorem integral_sum_neg_log_eq [Finite Ω] (P : Measure Ω) [IsFiniteMeasure P] (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) (Q : Measure α) :
    ∫ ω, (∑ a : α, (-Real.log (Q.real {a})) * (μ ω).real {a}) ∂P =
      ∑ a : α, (-Real.log (Q.real {a})) * (expectationMeasure P μ).real {a} := by
  let _ := Fintype.ofFinite Ω
  simpa only [totalCodeLength_def] using
    integral_totalCodeLength_eq P μ hfin (fun a ↦ -Real.log (Q.real {a}))

omit [Fintype Ω] in
theorem integral_sum_neg_log_ge [Finite Ω] (P : Measure Ω) [IsFiniteMeasure P] (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {Q : Measure α} (hQ : IsCodingMeasure Q)
    (hsupp : ∀ a : α, (expectationMeasure P μ) {a} ≠ 0 → Q {a} ≠ 0) :
    measureEntropyReal (expectationMeasure P μ) ≤
      ∫ ω, (∑ a : α, (-Real.log (Q.real {a})) * (μ ω).real {a}) ∂P := by
  let _ := Fintype.ofFinite Ω
  have := isFiniteMeasure_expectationMeasure P μ hfin
  rw [integral_sum_neg_log_eq P μ hfin Q]
  exact measureEntropyReal_le_sum_neg_log (expectationMeasure P μ) Q hQ hsupp

omit [Fintype Ω] in
theorem integral_sum_neg_log_eq_iff [Finite Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) (hne : expectationMeasure P μ ≠ 0)
    {Q : Measure α} (hQ : IsCodingMeasure Q)
    (hsupp : ∀ a : α, (expectationMeasure P μ) {a} ≠ 0 → Q {a} ≠ 0) :
    ∫ ω, (∑ a : α, (-Real.log (Q.real {a})) * (μ ω).real {a}) ∂P =
        measureEntropyReal (expectationMeasure P μ) ↔
      Q = ((expectationMeasure P μ) Set.univ)⁻¹ • expectationMeasure P μ := by
  let _ := Fintype.ofFinite Ω
  have := isFiniteMeasure_expectationMeasure P μ hfin
  rw [integral_sum_neg_log_eq P μ hfin Q, eq_comm]
  exact measureEntropyReal_eq_sum_neg_log_iff hne hQ hsupp

end MinimaxMinMean

section CostStabilityAndScoring
variable [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
private lemma totalCodeLengthExt_optimal_eq_sum_neg_log {μstar ν : Measure α}
    [IsFiniteMeasure μstar] (hsupp : ∀ a : α, ν {a} ≠ 0 → μstar {a} ≠ 0)
    (htop : totalCodeLengthExt (optimalCodeLengthExt μstar) ν ≠ ⊤) :
    ∑ a : α, (-Real.log (((μstar Set.univ)⁻¹ • μstar).real {a})) * ν.real {a} =
      (totalCodeLengthExt (optimalCodeLengthExt μstar) ν).toReal := by
  rw [totalCodeLengthExt_def, ENNReal.toReal_sum fun a _ ↦ ne_top_of_le_ne_top htop (by
    rw [totalCodeLengthExt_def]; exact Finset.single_le_sum (f := fun b ↦
      optimalCodeLengthExt μstar b * ν {b}) (fun _ _ ↦ zero_le) (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : ν {a} = 0; · simp [Measure.real, ha]
  have hμa := hsupp a ha
  have har : 0 < μstar.real {a} := ENNReal.toReal_pos hμa (measure_ne_top _ _)
  rw [optimalCodeLengthExt_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hμa, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div har).mpr
      (measureReal_mono (Set.subset_univ _)))), ← Measure.real_def, neg_log_normalize_real]

omit [MeasurableSingletonClass α] in
private lemma supp_of_totalCodeLengthExt_optimal_ne_top {μstar ν : Measure α}
    (htop : totalCodeLengthExt (optimalCodeLengthExt μstar) ν ≠ ⊤) (a : α) (ha0 : ν {a} ≠ 0) :
    μstar {a} ≠ 0 := fun h0 ↦ htop (eq_top_iff.mpr (by
  have h1 : ⊤ ≤ optimalCodeLengthExt μstar a * ν {a} := by
    rw [optimalCodeLengthExt_apply, ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ENNReal.top_mul ha0]
  refine h1.trans ?_; rw [totalCodeLengthExt_def]
  exact Finset.single_le_sum (f := fun b ↦ optimalCodeLengthExt μstar b * ν {b})
    (fun _ _ ↦ zero_le) (Finset.mem_univ a)))

/-- Subset projection identity (Theorem 10): on any cost-stable set `C` for a nonzero finite
measure `μstar`, `H(ν) + D(ν ‖ (‖ν‖ / ‖μstar‖) • μstar) = H(μstar)`. -/
theorem thm10_entropy_eq_sub_infoDiv {C : Set (Measure α)} {μstar : Measure α}
    [IsFiniteMeasure μstar] (hne : μstar ≠ 0) (hstab : IsCostStableOn C μstar)
    {ν : Measure α} (hν : ν ∈ C) [IsFiniteMeasure ν] :
    measureEntropyReal ν + (infoDiv ν ((ν Set.univ / μstar Set.univ) • μstar)).toReal =
      measureEntropyReal μstar := by
  rcases eq_or_ne ν 0 with rfl | _
  · have hm : measureEntropy μstar = 0 := (hstab 0 hν).symm.trans (totalCodeLengthExt_zero_right _)
    simp [hm, ← toReal_measureEntropy μstar, infoDiv_self]
  · let Q : Measure α := (μstar Set.univ)⁻¹ • μstar
    have := isProbabilityMeasure_normalize μstar hne
    have hQ : IsCodingMeasure Q := (isCodingMeasure_def Q).mpr (by rw [measure_univ])
    have htop : totalCodeLengthExt (optimalCodeLengthExt μstar) ν ≠ ⊤ :=
      (hstab ν hν).symm ▸ measureEntropy_ne_top μstar
    have hsupp := supp_of_totalCodeLengthExt_optimal_ne_top htop
    have hsum := sum_neg_log_mul_measureReal_eq ν Q hQ fun a ha0 ↦ by
      rw [smul_apply, smul_eq_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hsupp a ha0)
    rw [probReal_univ (μ := Q), sub_self, mul_zero, add_zero,
      show (ν Set.univ) • Q = (ν Set.univ / μstar Set.univ) • μstar by
        rw [smul_smul, div_eq_mul_inv],
      totalCodeLengthExt_optimal_eq_sum_neg_log hsupp htop, hstab ν hν,
      toReal_measureEntropy μstar] at hsum; linarith

/-- Theorem 10: on any subset `K ⊆ C` of a cost-stable set `C`, maximizing `measureEntropyReal`
is equivalent to minimizing `infoDiv ν ((‖ν‖ / ‖μstar‖) • μstar)`. -/
theorem thm10_maxEntropy_iff_minInfoDiv {C K : Set (Measure α)} (hKC : K ⊆ C)
    {μstar : Measure α} [IsFiniteMeasure μstar] (hne : μstar ≠ 0) (hstab : IsCostStableOn C μstar)
    (hfinK : ∀ ν ∈ K, IsFiniteMeasure ν) {νstar : Measure α} (hνstar : νstar ∈ K) :
    IsMaxOn measureEntropyReal K νstar ↔
      IsMinOn (fun ν ↦ infoDiv ν ((ν Set.univ / μstar Set.univ) • μstar)) K νstar := by
  have := hfinK νstar hνstar
  have hdiv_top : ∀ ν ∈ K, infoDiv ν ((ν Set.univ / μstar Set.univ) • μstar) ≠ ⊤ := fun ν hν ↦ by
    have := hfinK ν hν; rcases eq_or_ne ν 0 with rfl | _
    · simp [infoDiv_self]
    · have : IsFiniteMeasure ((μstar Set.univ)⁻¹ • μstar) := inferInstance
      rw [show (ν Set.univ / μstar Set.univ) • μstar = (ν Set.univ) • ((μstar Set.univ)⁻¹ • μstar)
        by rw [smul_smul, div_eq_mul_inv]]
      have hsupp := supp_of_totalCodeLengthExt_optimal_ne_top
        ((hstab ν (hKC hν)).symm ▸ measureEntropy_ne_top μstar)
      refine infoDiv_smul_ne_top ν _ fun a ha0 ↦ ?_
      rw [smul_apply, smul_eq_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hsupp a ha0)
  have h1 := thm10_entropy_eq_sub_infoDiv hne hstab (hKC hνstar)
  refine ⟨fun hmax ν hν ↦ ?_, fun hmin ν hν ↦ ?_⟩
  · have := hfinK ν hν; have h2 := thm10_entropy_eq_sub_infoDiv hne hstab (hKC hν)
    have hmax_v : measureEntropyReal ν ≤ measureEntropyReal νstar := hmax hν
    change infoDiv νstar _ ≤ infoDiv ν _
    exact (ENNReal.toReal_le_toReal (hdiv_top νstar hνstar) (hdiv_top ν hν)).mp (by linarith)
  · have := hfinK ν hν; have h2 := thm10_entropy_eq_sub_infoDiv hne hstab (hKC hν)
    have hmin_v : infoDiv νstar ((νstar Set.univ / μstar Set.univ) • μstar) ≤
        infoDiv ν ((ν Set.univ / μstar Set.univ) • μstar) := hmin hν
    have hr := (ENNReal.toReal_le_toReal (hdiv_top νstar hνstar) (hdiv_top ν hν)).mpr hmin_v
    change measureEntropyReal ν ≤ measureEntropyReal νstar; linarith

/-- Minimax guarantee for the logarithmic scoring rule (Section 3.3). -/
theorem scoringRule_minimax_guarantee [Fintype Ω] (f k : ℝ) (hk : 0 ≤ k) (μ : Ω → Measure α)
    (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {μstar : Measure α} (hμstar : μstar = mixMeasure μ p) (hne : μstar ≠ 0)
    (hmax : IsMaxOn measureEntropyReal (empiricalConvexHull μ) μstar) :
    (∀ ν ∈ empiricalConvexHull μ,
        f - k * measureEntropyReal μstar ≤ expertPayoff f k ((μstar Set.univ)⁻¹ • μstar) ν) ∧
      (∀ ω, 0 < p ω →
        expertPayoff f k ((μstar Set.univ)⁻¹ • μstar) (μ ω) =
          f - k * measureEntropyReal μstar) := by
  have hmem : μstar ∈ empiricalConvexHull μ := ⟨p, hp0, hp1, hμstar⟩
  have hfin_star := isFiniteMeasure_of_mem_empiricalConvexHull hfin hmem
  have hsum_eq : ∀ ν ∈ empiricalConvexHull μ,
      ∑ a : α, (-Real.log (((μstar Set.univ)⁻¹ • μstar).real {a})) * ν.real {a} =
        (totalCodeLengthExt (optimalCodeLengthExt μstar) ν).toReal := fun ν hν ↦ by
    have := isFiniteMeasure_of_mem_empiricalConvexHull hfin hν
    exact totalCodeLengthExt_optimal_eq_sum_neg_log
      (fun a ha0 h0 ↦ ha0 (singleton_eq_zero_of_isMaxOn hfin hmem hne hmax hν h0))
      (ne_top_of_le_ne_top (measureEntropy_ne_top μstar)
        (totalCodeLengthExt_optimal_le_of_isMaxOn hfin hmem hne hmax hν))
  refine ⟨fun ν hν ↦ ?_, fun ω hω ↦ ?_⟩
  · have hle := ENNReal.toReal_mono (measureEntropy_ne_top μstar)
      (totalCodeLengthExt_optimal_le_of_isMaxOn hfin hmem hne hmax hν)
    rw [toReal_measureEntropy μstar, ← hsum_eq ν hν] at hle; rw [expertPayoff_def]; nlinarith
  · obtain ⟨hcost, _⟩ := thm7_saddle_characterization_ext hfin hp0 hp1 hμstar hne
      (satisfiesKraftExt_optimalCodeLengthExt μstar)
      (fun ν hν ↦ totalCodeLengthExt_optimal_le_of_isMaxOn hfin hmem hne hmax hν)
      (fun ℓ hℓ ↦ measureEntropy_le_totalCodeLengthExt hℓ μstar)
    rw [expertPayoff_def, hsum_eq _ (mem_empiricalConvexHull_self μ ω), hcost ω hω,
      toReal_measureEntropy μstar]

/-- Bayesian properness of the logarithmic scoring rule (Section 3.3). -/
theorem scoringRule_bayesian_properness [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f k : ℝ) (hk : 0 < k) (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → Measure α) (hfin : ∀ ω, IsFiniteMeasure (μ ω)) {μstar : Measure α}
    (hμstar : expectationMeasure P μ = μstar) (hne : μstar ≠ 0) {Q : Measure α}
    (hQ : IsCodingMeasure Q) (hsupp : ∀ a : α, μstar {a} ≠ 0 → Q {a} ≠ 0) :
    (∫ ω, expertPayoff f k Q (μ ω) ∂P ≤ f - k * measureEntropyReal μstar) ∧
      (∫ ω, expertPayoff f k Q (μ ω) ∂P = f - k * measureEntropyReal μstar ↔
        Q = (μstar Set.univ)⁻¹ • μstar) := by
  let _ := Fintype.ofFinite Ω
  have hint : ∫ ω, expertPayoff f k Q (μ ω) ∂P =
      f - k * ∫ ω, (∑ a : α, (-Real.log (Q.real {a})) * (μ ω).real {a}) ∂P := by
    simp only [expertPayoff_def]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_const_mul]
  rw [hint]; subst hμstar
  have hge := integral_sum_neg_log_ge P μ hfin hQ hsupp
  have heq := integral_sum_neg_log_eq_iff P μ hfin hne hQ hsupp
  refine ⟨by nlinarith, ?_⟩
  rw [← heq]; constructor <;> intro h <;> nlinarith

end CostStabilityAndScoring

end MinimaxMinMeanAndScoring

end Papers.arxiv_2501_17554
