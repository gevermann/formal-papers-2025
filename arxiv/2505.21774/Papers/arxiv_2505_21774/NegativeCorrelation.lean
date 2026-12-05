module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Subhra Hazra, Frank den Hollander,
   Nelly Litvak, Azadeh Parvaneh, "The friendship paradox for trees", arXiv:2505.21774,
   https://arxiv.org/abs/2505.21774, DOI: https://doi.org/10.1214/26-ejp1575. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21774.Defs

/-!
# Negative Correlation for Positive Vertices on Galton–Watson Trees

This module formalizes the negative correlation criterion for positive vertices on infinite
Galton–Watson trees from R. S. Hazra, F. den Hollander, N. Litvak, and A. Parvaneh,
*"The friendship paradox for trees"* (`arXiv:2505.21774`, *Electron. J. Probab.* 2026):

1. **Conditional and marginal positive-child probabilities**: `margChildPosProb`,
   `condChildPosProbGt`, `condMargChildPosProbGt`, `uncondChildPosProb`, and
   `condTailProbGivenChildPos`, together with product-measure identities.
2. **Tail-conditioning monotonicity and stochastic dominance**: monotonicity of the conditional
   positive-child probability given `X > k`, together with an explicit counterexample showing that
   unrestricted stochastic dominance can fail when `Y` is supported outside the support of `μ`, and
   the sharp repaired stochastic-dominance inequality under support containment in
   `{0} ∪ {y | 0 < μ {y}}`.
3. **Negative correlation between positive parent and child vertices**: proof that
   `edgeTypeCorrelation μ .pos .pos ≤ parentTypeDensity μ .pos * vertexTypeDensity μ .pos` under
   `SatisfiesOffspringCond μ` and `MonotonePositiveCriterion μ`, plus a joint non-vacuity witness.

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_21774

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Discrete measure helpers and positive-child probability functionals -/

section ProbabilityFunctionals

private lemma measureReal_eq_tsum_indicator {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Set α)
    [DecidablePred (· ∈ s)] :
    μ.real s = ∑' x : α, if x ∈ s then μ.real {x} else 0 := by
  have htsum := Measure.tsum_indicator_apply_singleton μ s MeasurableSet.of_discrete
  have hne : ∀ x : α, s.indicator (fun x ↦ μ {x}) x ≠ ⊤ := by
    intro x
    by_cases hx : x ∈ s
    · simp [hx, measure_ne_top μ {x}]
    · simp [hx]
  have htoReal : (∑' x : α, s.indicator (fun x ↦ μ {x}) x).toReal =
      ∑' x : α, (s.indicator (fun x ↦ μ {x}) x).toReal :=
    ENNReal.tsum_toReal_eq hne
  rw [Measure.real_def, ← htsum, htoReal]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp [hx, Measure.real_def]
  · simp [hx]

private lemma summable_measureReal_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    Summable (fun x : α ↦ μ.real {x}) := by
  have htsum_ne : (∑' x : α, μ {x}) ≠ ⊤ := by
    have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact measure_ne_top μ Set.univ
  simpa [Measure.real_def] using ENNReal.summable_toReal htsum_ne

private lemma tsum_measureReal_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∑' x : α, μ.real {x} = μ.real Set.univ := by
  classical
  have h := measureReal_eq_tsum_indicator μ Set.univ
  simpa using h.symm

private lemma measureReal_prod_eq_tsum {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set (α × β)) :
    (μ.prod ν).real s = ∑' x : α, μ.real {x} * ν.real (Prod.mk x ⁻¹' s) := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [Measure.real_def, Measure.prod_apply hs, lintegral_countable']
  have hne : ∀ x : α, ν (Prod.mk x ⁻¹' s) * μ {x} ≠ ⊤ := fun x ↦
    ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top μ _)
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun x ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm, Measure.real_def, Measure.real_def]

private lemma isFiniteMeasure_natSizeBias (μ : Measure ℕ) :
    IsFiniteMeasure (natSizeBias μ) := by
  have : IsZeroOrProbabilityMeasure (natSizeBias μ) := by
    rw [natSizeBias_def]
    exact Measure.isZeroOrProbabilityMeasure_weighted
  infer_instance

private lemma measure_pos_of_natSizeBias_pos {μ : Measure ℕ} {tk : ℕ}
    (htk : 0 < natSizeBias μ {tk}) : 0 < μ {tk} := by
  rw [pos_iff_ne_zero]
  intro hzero
  have h0 : natSizeBias μ {tk} = 0 := by
    rw [natSizeBias_def]
    exact Measure.weighted_absolutelyContinuous hzero
  exact htk.ne' h0

private lemma pos_of_real_pos {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : 0 < μ.real s) : 0 < μ s := by
  rw [pos_iff_ne_zero]
  intro hzero
  simp [Measure.real_def, hzero] at hs

/-- Nonnegativity of `childPosProb μ tk k`. -/
theorem childPosProb_nonneg (μ : Measure ℕ) (tk k : ℕ) : 0 ≤ childPosProb μ tk k := by
  rw [childPosProb_def]
  exact measureReal_nonneg

/-- Upper bound `childPosProb μ tk k ≤ 1` when `μ` is a probability measure. -/
theorem childPosProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (tk k : ℕ) :
    childPosProb μ tk k ≤ 1 := by
  rw [childPosProb_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Marginal probability that a child with `k` offspring whose parent has size-biased offspring
count $\tilde{X}$ is positive. -/
noncomputable def margChildPosProb (μ : Measure ℕ) (k : ℕ) : ℝ :=
  ∑' tk : ℕ, (natSizeBias μ).real {tk} * childPosProb μ tk k

/-- Definitional unfolding of `margChildPosProb`. -/
theorem margChildPosProb_def (μ : Measure ℕ) (k : ℕ) :
    margChildPosProb μ k = ∑' tk : ℕ, (natSizeBias μ).real {tk} * childPosProb μ tk k := by
  rfl

/-- Nonnegativity of `margChildPosProb μ k`. -/
theorem margChildPosProb_nonneg (μ : Measure ℕ) (k : ℕ) : 0 ≤ margChildPosProb μ k := by
  rw [margChildPosProb_def]
  exact tsum_nonneg fun tk ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk k)

/-- Upper bound `margChildPosProb μ k ≤ 1` when `μ` is a probability measure. -/
theorem margChildPosProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    margChildPosProb μ k ≤ 1 := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  have hsum := summable_measureReal_singleton (natSizeBias μ)
  rw [margChildPosProb_def]
  calc
    ∑' tk : ℕ, (natSizeBias μ).real {tk} * childPosProb μ tk k
      ≤ ∑' tk : ℕ, (natSizeBias μ).real {tk} := by
        refine Summable.tsum_le_tsum (fun tk ↦ ?_) ?_ hsum
        · exact mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk k)
        · exact Summable.of_nonneg_of_le
            (fun tk ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk k))
            (fun tk ↦ mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk k))
            hsum
    _ = (natSizeBias μ).real Set.univ := tsum_measureReal_singleton (natSizeBias μ)
    _ ≤ 1 := by
        have : IsZeroOrProbabilityMeasure (natSizeBias μ) := by
          rw [natSizeBias_def]
          exact Measure.isZeroOrProbabilityMeasure_weighted
        rcases eq_zero_or_isProbabilityMeasure (natSizeBias μ) with h0 | hprob
        · simp [h0]
        · rw [probReal_univ]

/-- Product-measure formula for `margChildPosProb`. -/
theorem margChildPosProb_eq_prod_real (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    margChildPosProb μ k =
      ((natSizeBias μ).prod (μ.convolutionPower k)).real
        {p : ℕ × ℕ | (k : ℝ) * ((k : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ)} := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  rw [measureReal_prod_eq_tsum, margChildPosProb_def]
  refine tsum_congr fun tk ↦ ?_
  rw [childPosProb_def]
  rfl

/-- Equivalent `signType = .pos` product-measure formula for `margChildPosProb`. -/
theorem margChildPosProb_eq_signType_prod_real (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    margChildPosProb μ k =
      ((natSizeBias μ).prod (μ.convolutionPower k)).real
        {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = .pos} := by
  rw [margChildPosProb_eq_prod_real]
  congr 1
  ext p
  simp [sub_pos]

/-- At `k = 0`, `margChildPosProb μ 0 = 1` under `SatisfiesOffspringCond μ`. -/
theorem margChildPosProb_zero {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ) :
    margChildPosProb μ 0 = 1 := by
  have : IsProbabilityMeasure (natSizeBias μ) := hμ.isProbabilityMeasure_natSizeBias
  rw [margChildPosProb_def]
  have hterm : ∀ tk : ℕ, (natSizeBias μ).real {tk} * childPosProb μ tk 0 =
      (natSizeBias μ).real {tk} := by
    intro tk
    by_cases h0 : tk = 0
    · subst h0
      simp [Measure.real_def, natSizeBias_singleton_zero]
    · have hpos : (0 : ℝ) < tk := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hchild : childPosProb μ tk 0 = 1 := by
        rw [childPosProb_def, Measure.convolutionPower_zero]
        have hmem : (0 : ℕ) ∈
            {s : ℕ | ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) < (tk : ℝ) + (s : ℝ)} := by
          simpa using hpos
        rw [Measure.real_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_mem hmem]
        simp
      rw [hchild, mul_one]
  simp_rw [hterm, tsum_measureReal_singleton, probReal_univ]

/-- Under `SatisfiesOffspringCond μ` and `MonotonePositiveCriterion μ`, `margChildPosProb μ` is
antitone on `{0} ∪ {k | 0 < μ {k}}`. -/
theorem margChildPosProb_antitoneOn {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) :
    AntitoneOn (fun k : ℕ ↦ margChildPosProb μ k) ({0} ∪ {k : ℕ | 0 < μ {k}}) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  have hsum := summable_measureReal_singleton (natSizeBias μ)
  intro k₁ hk₁ k₂ hk₂ hle
  rcases eq_or_ne k₁ 0 with rfl | hk₁0
  · dsimp only
    rw [margChildPosProb_zero hμ]
    exact margChildPosProb_le_one μ k₂
  · have hk₂0 : k₂ ≠ 0 := by omega
    have hk₁_supp : 0 < μ {k₁} := by simpa [hk₁0] using hk₁
    have hk₂_supp : 0 < μ {k₂} := by simpa [hk₂0] using hk₂
    dsimp only
    rw [margChildPosProb_def, margChildPosProb_def]
    refine Summable.tsum_le_tsum (fun tk ↦ ?_) ?_ ?_
    · by_cases htk : (natSizeBias μ).real {tk} = 0
      · simp [htk]
      · have htk_pos : 0 < natSizeBias μ {tk} :=
          pos_of_real_pos (natSizeBias μ) (lt_of_le_of_ne measureReal_nonneg (Ne.symm htk))
        exact mul_le_mul_of_nonneg_left
          ((monotonePositiveCriterion_iff μ).mp hmono tk htk_pos hk₁_supp hk₂_supp hle)
          measureReal_nonneg
    · exact Summable.of_nonneg_of_le
        (fun tk ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk k₂))
        (fun tk ↦ mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk k₂)) hsum
    · exact Summable.of_nonneg_of_le
        (fun tk ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk k₁))
        (fun tk ↦ mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk k₁)) hsum

/-- Conditional probability that a child with offspring count `X > k` is positive given parent
offspring count `tk`. -/
noncomputable def condChildPosProbGt (μ : Measure ℕ) (tk k : ℕ) : ℝ :=
  (∑' s : ℕ, if k < s then μ.real {s} * childPosProb μ tk s else 0) / μ.real (Set.Ioi k)

/-- Definitional unfolding of `condChildPosProbGt`. -/
theorem condChildPosProbGt_def (μ : Measure ℕ) (tk k : ℕ) :
    condChildPosProbGt μ tk k =
      (∑' s : ℕ, if k < s then μ.real {s} * childPosProb μ tk s else 0) /
        μ.real (Set.Ioi k) := by
  rfl

/-- Nonnegativity of `condChildPosProbGt`. -/
theorem condChildPosProbGt_nonneg (μ : Measure ℕ) (tk k : ℕ) :
    0 ≤ condChildPosProbGt μ tk k := by
  rw [condChildPosProbGt_def]
  refine div_nonneg (tsum_nonneg fun s ↦ ?_) measureReal_nonneg
  split_ifs
  · exact mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk s)
  · exact le_rfl

/-- Conditional probability that a child with offspring count `X > k` is positive with size-biased
parent offspring count $\tilde{X}$. -/
noncomputable def condMargChildPosProbGt (μ : Measure ℕ) (k : ℕ) : ℝ :=
  (∑' s : ℕ, if k < s then μ.real {s} * margChildPosProb μ s else 0) / μ.real (Set.Ioi k)

/-- Definitional unfolding of `condMargChildPosProbGt`. -/
theorem condMargChildPosProbGt_def (μ : Measure ℕ) (k : ℕ) :
    condMargChildPosProbGt μ k =
      (∑' s : ℕ, if k < s then μ.real {s} * margChildPosProb μ s else 0) /
        μ.real (Set.Ioi k) := by
  rfl

/-- Nonnegativity of `condMargChildPosProbGt`. -/
theorem condMargChildPosProbGt_nonneg (μ : Measure ℕ) (k : ℕ) :
    0 ≤ condMargChildPosProbGt μ k := by
  rw [condMargChildPosProbGt_def]
  refine div_nonneg (tsum_nonneg fun s ↦ ?_) measureReal_nonneg
  split_ifs
  · exact mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ s)
  · exact le_rfl

/-- Unconditional probability that a child with offspring count `X ~ μ` is positive given that its
parent has `tk` offspring. -/
noncomputable def uncondChildPosProb (μ : Measure ℕ) (tk : ℕ) : ℝ :=
  ∑' s : ℕ, μ.real {s} * childPosProb μ tk s

/-- Definitional unfolding of `uncondChildPosProb`. -/
theorem uncondChildPosProb_def (μ : Measure ℕ) (tk : ℕ) :
    uncondChildPosProb μ tk = ∑' s : ℕ, μ.real {s} * childPosProb μ tk s := by
  rfl

/-- Nonnegativity of `uncondChildPosProb`. -/
theorem uncondChildPosProb_nonneg (μ : Measure ℕ) (tk : ℕ) :
    0 ≤ uncondChildPosProb μ tk := by
  rw [uncondChildPosProb_def]
  exact tsum_nonneg fun s ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk s)

/-- Upper bound `uncondChildPosProb μ tk ≤ 1` for a probability measure `μ`. -/
theorem uncondChildPosProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (tk : ℕ) :
    uncondChildPosProb μ tk ≤ 1 := by
  have hsum := summable_measureReal_singleton μ
  rw [uncondChildPosProb_def]
  calc
    ∑' s : ℕ, μ.real {s} * childPosProb μ tk s ≤ ∑' s : ℕ, μ.real {s} := by
      refine Summable.tsum_le_tsum (fun s ↦ ?_) ?_ hsum
      · exact mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk s)
      · exact Summable.of_nonneg_of_le
          (fun s ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk s))
          (fun s ↦ mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk s)) hsum
    _ = 1 := by rw [tsum_measureReal_singleton, probReal_univ]

/-- The map `tk ↦ uncondChildPosProb μ tk` is monotone non-decreasing in `tk`. -/
theorem monotone_uncondChildPosProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Monotone (uncondChildPosProb μ) := by
  have hsum := summable_measureReal_singleton μ
  intro tk₁ tk₂ hle
  rw [uncondChildPosProb_def, uncondChildPosProb_def]
  refine Summable.tsum_le_tsum (fun s ↦ ?_) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rw [childPosProb_def, childPosProb_def]
    refine measureReal_mono (fun r hr ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hr ⊢
    have htk : (tk₁ : ℝ) ≤ (tk₂ : ℝ) := Nat.cast_le.mpr hle
    linarith
  · exact Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk₁ s))
      (fun s ↦ mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk₁ s)) hsum
  · exact Summable.of_nonneg_of_le
      (fun s ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk₂ s))
      (fun s ↦ mul_le_of_le_one_right measureReal_nonneg (childPosProb_le_one μ tk₂ s)) hsum

/-- Conditional tail probability $\mathbb{P}(Y > k \mid \tilde{X} + S_Y - Y(Y+1) > 0)$ for an
independent count law `ν` on `ℕ`. -/
noncomputable def condTailProbGivenChildPos (μ ν : Measure ℕ) (k : ℕ) : ℝ :=
  (∑' s : ℕ, if k < s then ν.real {s} * margChildPosProb μ s else 0) /
    ∑' l : ℕ, ν.real {l} * margChildPosProb μ l

/-- Definitional unfolding of `condTailProbGivenChildPos`. -/
theorem condTailProbGivenChildPos_def (μ ν : Measure ℕ) (k : ℕ) :
    condTailProbGivenChildPos μ ν k =
      (∑' s : ℕ, if k < s then ν.real {s} * margChildPosProb μ s else 0) /
        ∑' l : ℕ, ν.real {l} * margChildPosProb μ l := by
  rfl

/-- Nonnegativity of `condTailProbGivenChildPos`. -/
theorem condTailProbGivenChildPos_nonneg (μ ν : Measure ℕ) (k : ℕ) :
    0 ≤ condTailProbGivenChildPos μ ν k := by
  rw [condTailProbGivenChildPos_def]
  refine div_nonneg (tsum_nonneg fun s ↦ ?_) (tsum_nonneg fun l ↦ ?_)
  · split_ifs
    · exact mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ s)
    · exact le_rfl
  · exact mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ l)

end ProbabilityFunctionals

/-! ### 2. Tail-conditioning monotonicity and repaired stochastic dominance -/

section TailConditioning

private lemma summable_ite_mul {ν : Measure ℕ} [IsFiniteMeasure ν] {ρ : ℕ → ℝ}
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∀ s, ρ s ≤ 1) (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun s : ℕ ↦ if P s then ν.real {s} * ρ s else 0) := by
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) (summable_measureReal_singleton ν)
  · split_ifs
    · exact mul_nonneg measureReal_nonneg (hρ0 s)
    · exact le_rfl
  · split_ifs
    · exact mul_le_of_le_one_right measureReal_nonneg (hρ1 s)
    · exact measureReal_nonneg

private lemma summable_ite_real {ν : Measure ℕ} [IsFiniteMeasure ν]
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun s : ℕ ↦ if P s then ν.real {s} else 0) := by
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) (summable_measureReal_singleton ν)
  · split_ifs <;> simp [measureReal_nonneg]
  · split_ifs <;> simp [measureReal_nonneg]

private lemma cross_mul_antitone_sets {ν : Measure ℕ} [IsFiniteMeasure ν] {ρ : ℕ → ℝ}
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∀ s, ρ s ≤ 1) (hanti : AntitoneOn ρ {s : ℕ | 0 < ν {s}})
    {A B : Set ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hab : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    (∑' b : ℕ, if b ∈ B then ν.real {b} * ρ b else 0) *
        (∑' a : ℕ, if a ∈ A then ν.real {a} else 0) ≤
      (∑' a : ℕ, if a ∈ A then ν.real {a} * ρ a else 0) *
        (∑' b : ℕ, if b ∈ B then ν.real {b} else 0) := by
  let fB : ℕ → ℝ := fun b ↦ if b ∈ B then ν.real {b} * ρ b else 0
  let gA : ℕ → ℝ := fun a ↦ if a ∈ A then ν.real {a} else 0
  let fA : ℕ → ℝ := fun a ↦ if a ∈ A then ν.real {a} * ρ a else 0
  let gB : ℕ → ℝ := fun b ↦ if b ∈ B then ν.real {b} else 0
  have hfB : Summable fB := summable_ite_mul hρ0 hρ1 (· ∈ B)
  have hgA : Summable gA := summable_ite_real (· ∈ A)
  have hfA : Summable fA := summable_ite_mul hρ0 hρ1 (· ∈ A)
  have hgB : Summable gB := summable_ite_real (· ∈ B)
  have hfB0 : ∀ b, 0 ≤ fB b := fun b ↦ by
    dsimp [fB]; split_ifs <;> [exact mul_nonneg measureReal_nonneg (hρ0 b); exact le_rfl]
  have hgA0 : ∀ a, 0 ≤ gA a := fun a ↦ by
    dsimp [gA]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have hfA0 : ∀ a, 0 ≤ fA a := fun a ↦ by
    dsimp [fA]; split_ifs <;> [exact mul_nonneg measureReal_nonneg (hρ0 a); exact le_rfl]
  have hgB0 : ∀ b, 0 ≤ gB b := fun b ↦ by
    dsimp [gB]; split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have hp1 : Summable (fun p : ℕ × ℕ ↦ fB p.1 * gA p.2) :=
    hfB.mul_of_nonneg hgA hfB0 hgA0
  have hp2 : Summable (fun p : ℕ × ℕ ↦ fA p.2 * gB p.1) := by
    have hsw : Summable (fun p : ℕ × ℕ ↦ fA p.1 * gB p.2) := hfA.mul_of_nonneg hgB hfA0 hgB0
    exact hsw.comp_injective Prod.swap_injective
  rw [hfB.tsum_mul_tsum hgA hp1, hfA.tsum_mul_tsum hgB (hfA.mul_of_nonneg hgB hfA0 hgB0)]
  have heqv : (∑' p : ℕ × ℕ, fA p.1 * gB p.2) = ∑' p : ℕ × ℕ, fA p.2 * gB p.1 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ fA p.2 * gB p.1)
  rw [heqv]
  refine hp1.tsum_le_tsum (fun p ↦ ?_) hp2
  dsimp [fB, gA, fA, gB]
  by_cases hb : p.1 ∈ B <;> by_cases ha : p.2 ∈ A
  · simp only [hb, ha, ↓reduceIte]
    by_cases hna : ν.real {p.2} = 0
    · simp [hna]
    · by_cases hnb : ν.real {p.1} = 0
      · simp [hnb]
      · have hpa : 0 < ν {p.2} :=
          pos_of_real_pos ν (lt_of_le_of_ne measureReal_nonneg (Ne.symm hna))
        have hpb : 0 < ν {p.1} :=
          pos_of_real_pos ν (lt_of_le_of_ne measureReal_nonneg (Ne.symm hnb))
        have hrho : ρ p.1 ≤ ρ p.2 := hanti hpa hpb (hab p.2 ha p.1 hb)
        calc
          ν.real {p.1} * ρ p.1 * ν.real {p.2}
            = (ν.real {p.1} * ν.real {p.2}) * ρ p.1 := by ring
          _ ≤ (ν.real {p.1} * ν.real {p.2}) * ρ p.2 :=
              mul_le_mul_of_nonneg_left hrho (mul_nonneg measureReal_nonneg measureReal_nonneg)
          _ = ν.real {p.2} * ρ p.2 * ν.real {p.1} := by ring
  · simp [hb, ha]
  · simp [hb, ha]
  · simp [hb, ha]

private lemma cross_mul_Ioi_antitone {ν : Measure ℕ} [IsFiniteMeasure ν] {ρ : ℕ → ℝ}
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∀ s, ρ s ≤ 1) (hanti : AntitoneOn ρ {s : ℕ | 0 < ν {s}})
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑' s : ℕ, if k₂ < s then ν.real {s} * ρ s else 0) * ν.real (Set.Ioi k₁) ≤
      (∑' s : ℕ, if k₁ < s then ν.real {s} * ρ s else 0) * ν.real (Set.Ioi k₂) := by
  classical
  have h1 : ν.real (Set.Ioi k₁) =
      (∑' a : ℕ, if a ∈ Set.Ioc k₁ k₂ then ν.real {a} else 0) +
        (∑' b : ℕ, if b ∈ Set.Ioi k₂ then ν.real {b} else 0) := by
    rw [measureReal_eq_tsum_indicator, ← (summable_ite_real (· ∈ Set.Ioc k₁ k₂)).tsum_add
      (summable_ite_real (· ∈ Set.Ioi k₂))]
    refine tsum_congr fun s ↦ ?_
    simp only [Set.mem_Ioi, Set.mem_Ioc]
    split_ifs <;> first | ring1 | (exfalso; omega)
  have h2 : (∑' s : ℕ, if k₁ < s then ν.real {s} * ρ s else 0) =
      (∑' a : ℕ, if a ∈ Set.Ioc k₁ k₂ then ν.real {a} * ρ a else 0) +
        (∑' b : ℕ, if b ∈ Set.Ioi k₂ then ν.real {b} * ρ b else 0) := by
    rw [← (summable_ite_mul hρ0 hρ1 (· ∈ Set.Ioc k₁ k₂)).tsum_add
      (summable_ite_mul hρ0 hρ1 (· ∈ Set.Ioi k₂))]
    refine tsum_congr fun s ↦ ?_
    simp only [Set.mem_Ioc, Set.mem_Ioi]
    split_ifs <;> first | ring1 | (exfalso; omega)
  have h3 : ν.real (Set.Ioi k₂) = ∑' b : ℕ, if b ∈ Set.Ioi k₂ then ν.real {b} else 0 :=
    measureReal_eq_tsum_indicator ν (Set.Ioi k₂)
  have h4 : (∑' s : ℕ, if k₂ < s then ν.real {s} * ρ s else 0) =
      ∑' b : ℕ, if b ∈ Set.Ioi k₂ then ν.real {b} * ρ b else 0 := by
    simp [Set.mem_Ioi]
  have hcross := cross_mul_antitone_sets hρ0 hρ1 hanti (A := Set.Ioc k₁ k₂) (B := Set.Ioi k₂)
    fun a ha b hb ↦ le_trans ha.2 hb.le
  rw [h1, h2, h3, h4]
  linarith

private lemma cross_mul_univ_antitone {ν : Measure ℕ} [IsFiniteMeasure ν] {ρ : ℕ → ℝ}
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∀ s, ρ s ≤ 1) (hanti : AntitoneOn ρ {s : ℕ | 0 < ν {s}})
    (k : ℕ) :
    (∑' s : ℕ, if k < s then ν.real {s} * ρ s else 0) * ν.real Set.univ ≤
      ν.real (Set.Ioi k) * ∑' l : ℕ, ν.real {l} * ρ l := by
  classical
  have huniv : ν.real Set.univ =
      (∑' a : ℕ, if a ∈ Set.Iic k then ν.real {a} else 0) +
        (∑' b : ℕ, if b ∈ Set.Ioi k then ν.real {b} else 0) := by
    rw [measureReal_eq_tsum_indicator, ← (summable_ite_real (· ∈ Set.Iic k)).tsum_add
      (summable_ite_real (· ∈ Set.Ioi k))]
    refine tsum_congr fun s ↦ ?_
    simp only [Set.mem_univ, ↓reduceIte, Set.mem_Iic, Set.mem_Ioi]
    split_ifs <;> first | ring1 | (exfalso; omega)
  have hsum : (∑' l : ℕ, ν.real {l} * ρ l) =
      (∑' a : ℕ, if a ∈ Set.Iic k then ν.real {a} * ρ a else 0) +
        (∑' b : ℕ, if b ∈ Set.Ioi k then ν.real {b} * ρ b else 0) := by
    rw [← (summable_ite_mul hρ0 hρ1 (· ∈ Set.Iic k)).tsum_add
      (summable_ite_mul hρ0 hρ1 (· ∈ Set.Ioi k))]
    refine tsum_congr fun s ↦ ?_
    simp only [Set.mem_Iic, Set.mem_Ioi]
    split_ifs <;> first | ring1 | (exfalso; omega)
  have hioi : ν.real (Set.Ioi k) = ∑' b : ℕ, if b ∈ Set.Ioi k then ν.real {b} else 0 :=
    measureReal_eq_tsum_indicator ν (Set.Ioi k)
  have htail : (∑' s : ℕ, if k < s then ν.real {s} * ρ s else 0) =
      ∑' b : ℕ, if b ∈ Set.Ioi k then ν.real {b} * ρ b else 0 := by
    simp [Set.mem_Ioi]
  have hcross := cross_mul_antitone_sets hρ0 hρ1 hanti (A := Set.Iic k) (B := Set.Ioi k)
    fun a ha b hb ↦ le_trans ha hb.le
  rw [huniv, hsum, hioi, htail]
  linarith

/-- Cross-multiplied monotonicity inequality for conditional positive-child tail sums. -/
theorem condChildPosProbGt_cross_le {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) {tk : ℕ} (htk : 0 < natSizeBias μ {tk})
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑' s : ℕ, if k₂ < s then μ.real {s} * childPosProb μ tk s else 0) * μ.real (Set.Ioi k₁) ≤
      (∑' s : ℕ, if k₁ < s then μ.real {s} * childPosProb μ tk s else 0) * μ.real (Set.Ioi k₂) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact cross_mul_Ioi_antitone (childPosProb_nonneg μ tk) (childPosProb_le_one μ tk)
    ((monotonePositiveCriterion_iff μ).mp hmono tk htk) hk

/-- Monotonicity of `k ↦ condChildPosProbGt μ tk k` when `0 < μ.real (Set.Ioi k₂)`. -/
theorem condChildPosProbGt_antitone {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) {tk : ℕ} (htk : 0 < natSizeBias μ {tk})
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hpos : 0 < μ.real (Set.Ioi k₂)) :
    condChildPosProbGt μ tk k₂ ≤ condChildPosProbGt μ tk k₁ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hle1 : μ.real (Set.Ioi k₂) ≤ μ.real (Set.Ioi k₁) :=
    measureReal_mono (Set.Ioi_subset_Ioi hk)
  have hpos1 : 0 < μ.real (Set.Ioi k₁) := hpos.trans_le hle1
  rw [condChildPosProbGt_def, condChildPosProbGt_def, div_le_div_iff₀ hpos hpos1]
  exact condChildPosProbGt_cross_le hμ hmono htk hk

/-- `condChildPosProbGt μ tk` is antitone on `{k | 0 < μ (Set.Ioi k)}`. -/
theorem condChildPosProbGt_antitoneOn {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) {tk : ℕ} (htk : 0 < natSizeBias μ {tk}) :
    AntitoneOn (condChildPosProbGt μ tk) {k : ℕ | 0 < μ (Set.Ioi k)} := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  intro k₁ _ k₂ hk₂ hle
  have hpos2 : 0 < μ.real (Set.Ioi k₂) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hk₂.ne' (measure_ne_top μ _)
  exact condChildPosProbGt_antitone hμ hmono htk hle hpos2

/-- Cross-multiplied monotonicity inequality for marginal positive-child tail sums. -/
theorem condMargChildPosProbGt_cross_le {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑' s : ℕ, if k₂ < s then μ.real {s} * margChildPosProb μ s else 0) * μ.real (Set.Ioi k₁) ≤
      (∑' s : ℕ, if k₁ < s then μ.real {s} * margChildPosProb μ s else 0) *
        μ.real (Set.Ioi k₂) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hanti : AntitoneOn (margChildPosProb μ) {s : ℕ | 0 < μ {s}} :=
    (margChildPosProb_antitoneOn hμ hmono).mono Set.subset_union_right
  exact cross_mul_Ioi_antitone (margChildPosProb_nonneg μ) (margChildPosProb_le_one μ) hanti hk

/-- Monotonicity of `k ↦ condMargChildPosProbGt μ k` when `0 < μ.real (Set.Ioi k₂)`. -/
theorem condMargChildPosProbGt_antitone {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hpos : 0 < μ.real (Set.Ioi k₂)) :
    condMargChildPosProbGt μ k₂ ≤ condMargChildPosProbGt μ k₁ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hpos1 : 0 < μ.real (Set.Ioi k₁) :=
    hpos.trans_le (measureReal_mono (Set.Ioi_subset_Ioi hk))
  rw [condMargChildPosProbGt_def, condMargChildPosProbGt_def, div_le_div_iff₀ hpos hpos1]
  exact condMargChildPosProbGt_cross_le hμ hmono hk

/-- `condMargChildPosProbGt μ` is antitone on `{k | 0 < μ (Set.Ioi k)}`. -/
theorem condMargChildPosProbGt_antitoneOn {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) :
    AntitoneOn (condMargChildPosProbGt μ) {k : ℕ | 0 < μ (Set.Ioi k)} := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  intro k₁ _ k₂ hk₂ hle
  have hpos2 : 0 < μ.real (Set.Ioi k₂) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hk₂.ne' (measure_ne_top μ _)
  exact condMargChildPosProbGt_antitone hμ hmono hle hpos2

/-- Integer-cutoff version of the tail-conditioning bound for `childPosProb`. -/
theorem sum_mul_childPosProb_intGt_le {μ : Measure ℕ} (hμ : SatisfiesOffspringCond μ)
    (hmono : MonotonePositiveCriterion μ) {tk : ℕ} (htk : 0 < natSizeBias μ {tk})
    (m : ℤ) :
    (∑' k : ℕ, if m < (k : ℤ) then μ.real {k} * childPosProb μ tk k else 0) ≤
      μ.real {k : ℕ | m < (k : ℤ)} * uncondChildPosProb μ tk := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases lt_or_ge m 0 with hm | hm
  · have hset : {k : ℕ | m < (k : ℤ)} = Set.univ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le hm (Int.natCast_nonneg k)
    have hcond : ∀ k : ℕ, m < (k : ℤ) := fun k ↦ lt_of_lt_of_le hm (Int.natCast_nonneg k)
    rw [hset, probReal_univ, one_mul, uncondChildPosProb_def]
    have hcongr : (fun k : ℕ ↦ if m < (k : ℤ) then μ.real {k} * childPosProb μ tk k else 0) =
        fun k : ℕ ↦ μ.real {k} * childPosProb μ tk k := by
      funext k
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hcond k) h
    rw [hcongr]
  · lift m to ℕ using hm
    have hset : {k : ℕ | (m : ℤ) < (k : ℤ)} = Set.Ioi m := by
      ext k
      simp
    have hcross := cross_mul_univ_antitone (childPosProb_nonneg μ tk) (childPosProb_le_one μ tk)
      ((monotonePositiveCriterion_iff μ).mp hmono tk htk) m
    rw [probReal_univ, mul_one] at hcross
    rw [hset, uncondChildPosProb_def]
    simp_rw [Int.ofNat_lt]
    exact hcross

/-- Repaired cross-multiplied stochastic-dominance bound when `ν` is supported in
`{0} ∪ {y | 0 < μ {y}}`. -/
theorem condTailProbGivenChildPos_cross_le {μ ν : Measure ℕ}
    (hμ : SatisfiesOffspringCond μ) (hmono : MonotonePositiveCriterion μ)
    [IsProbabilityMeasure ν] (hsupp : ∀ y : ℕ, 0 < ν {y} → y = 0 ∨ 0 < μ {y}) (k : ℕ) :
    (∑' s : ℕ, if k < s then ν.real {s} * margChildPosProb μ s else 0) ≤
      ν.real (Set.Ioi k) * ∑' l : ℕ, ν.real {l} * margChildPosProb μ l := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hanti : AntitoneOn (margChildPosProb μ) {y : ℕ | 0 < ν {y}} :=
    (margChildPosProb_antitoneOn hμ hmono).mono fun y hy ↦ by simpa using hsupp y hy
  have hcross := cross_mul_univ_antitone (margChildPosProb_nonneg μ) (margChildPosProb_le_one μ)
    hanti k
  simpa [probReal_univ] using hcross

/-- Repaired stochastic-dominance bound: conditioning on `{X̃ + S_Y - Y(Y+1) > 0}` makes `Y`
stochastically smaller whenever `ν` is supported in `{0} ∪ {y | 0 < μ {y}}`. -/
theorem condTailProbGivenChildPos_le {μ ν : Measure ℕ}
    (hμ : SatisfiesOffspringCond μ) (hmono : MonotonePositiveCriterion μ)
    [IsProbabilityMeasure ν] (hsupp : ∀ y : ℕ, 0 < ν {y} → y = 0 ∨ 0 < μ {y}) (k : ℕ) :
    condTailProbGivenChildPos μ ν k ≤ ν.real (Set.Ioi k) := by
  rw [condTailProbGivenChildPos_def]
  set denom := ∑' l : ℕ, ν.real {l} * margChildPosProb μ l
  have hnonneg : 0 ≤ denom := tsum_nonneg fun l ↦
    mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ l)
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0, div_zero]
    exact measureReal_nonneg
  · rw [div_le_iff₀ hpos]
    exact condTailProbGivenChildPos_cross_le hμ hmono hsupp k

end TailConditioning

/-! ### 3. Counterexample to unrestricted stochastic dominance -/

section CounterexampleHelpers

private lemma convolutionPower_Ioi_eq_zero {μ : Measure ℕ} [SFinite μ] {M : ℕ}
    (hM : μ (Set.Ioi M) = 0) (n : ℕ) :
    (μ.convolutionPower n) (Set.Ioi (n * M)) = 0 := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, zero_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ← lintegral_indicator_one MeasurableSet.of_discrete,
      Measure.lintegral_conv Measurable.of_discrete]
    have hae1 : ∀ᵐ x ∂(μ.convolutionPower n), x ≤ n * M := by
      rw [ae_iff, show {x : ℕ | ¬x ≤ n * M} = Set.Ioi (n * M) from by ext; simp [not_le]]
      exact ih
    have hae2 : ∀ᵐ y ∂μ, y ≤ M := by
      rw [ae_iff, show {y : ℕ | ¬y ≤ M} = Set.Ioi M from by ext; simp [not_le]]
      exact hM
    rw [lintegral_eq_zero_iff Measurable.of_discrete]
    filter_upwards [hae1] with x hx
    simp only [Pi.zero_apply]
    refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr ?_
    filter_upwards [hae2] with y hy
    have hle : x + y ≤ (n + 1) * M := by nlinarith
    simp [Set.mem_Ioi, not_lt.mpr hle]

private lemma conv_smul_right (μ ν : Measure ℕ) [IsFiniteMeasure ν]
    {s : ℝ≥0∞} (hs : s ≠ ⊤) : μ ∗ (s • ν) = s • (μ ∗ ν) := by
  have : IsFiniteMeasure (s • ν) := ⟨by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hs.lt_top (measure_lt_top ν Set.univ)⟩
  rw [Measure.conv_comm, Measure.conv_smul_left, Measure.conv_comm]

private lemma natSizeBias_real_singleton {μ : Measure ℕ}
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (k : ℕ) :
    (natSizeBias μ).real {k} = (offspringMean μ)⁻¹ * ((k : ℝ) * μ.real {k}) := by
  have hfun : (fun j : ℕ ↦ (j : ℝ≥0∞)) = fun j : ℕ ↦ ENNReal.ofReal (j : ℝ) := by
    funext j; simp
  have hlint : (∫⁻ j : ℕ, (j : ℝ≥0∞) ∂μ).toReal = offspringMean μ := by
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal h1
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _), offspringMean_def]
  rw [Measure.real_def, natSizeBias_def,
    Measure.weighted_apply _ _ (measurableSet_singleton k), lintegral_singleton]
  simp only [ENNReal.coe_natCast]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, hlint, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    Measure.real_def]

private lemma halfDirac_real (a b : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b).real S =
      (if a ∈ S then (1 / 2 : ℝ) else 0) + (if b ∈ S then (1 / 2 : ℝ) else 0) := by
  have hne : ∀ x : ℕ, ((1 / 2 : ℝ≥0∞) * S.indicator 1 x) ≠ ⊤ := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [Measure.real_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    ENNReal.toReal_add (hne a) (hne b), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  rw [hhalf]
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

private lemma halfDirac_isProbabilityMeasure (a b : ℕ) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩

private lemma halfDirac_integrable (a b : ℕ) (f : ℕ → ℝ) :
    Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma halfDirac_offspringMean (a b : ℕ) :
    offspringMean ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) =
      (a : ℝ) / 2 + (b : ℝ) / 2 := by
  have hiA : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hiB : Integrable (fun k : ℕ ↦ (k : ℝ)) ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [offspringMean_def, integral_add_measure hiA hiB, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]
  ring

private lemma eq_of_mem_support_of_real_zero {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hzero : ∀ x : ℕ, x ≠ 1 → x ≠ 10 → μ.real {x} = 0) {x : ℕ} (hx : 0 < μ {x}) :
    x = 1 ∨ x = 10 := by
  by_contra hnot
  push Not at hnot
  have h0 : μ.real {x} = 0 := hzero x hnot.1 hnot.2
  have h0' : μ {x} = 0 := by
    simpa [Measure.real_def, ENNReal.toReal_eq_zero_iff, measure_ne_top μ {x}] using h0
  exact hx.ne' h0'

end CounterexampleHelpers

/-- Counterexample showing that unrestricted stochastic dominance fails when `ν` places mass
outside `{0} ∪ {y | 0 < μ {y}}`: taking `μ = (1/2) δ₁ + (1/2) δ₁₀` and
`ν = (1/2) δ₁ + (1/2) δ₂` gives `SatisfiesOffspringCond μ`, `MonotonePositiveCriterion μ`,
`IsProbabilityMeasure ν`, and
`ν.real (Set.Ioi 1) = 1/2 < 43/85 = condTailProbGivenChildPos μ ν 1`. -/
theorem lemma_aux_b_counterexample :
    ∃ (μ ν : Measure ℕ) (k : ℕ),
      SatisfiesOffspringCond μ ∧ MonotonePositiveCriterion μ ∧ IsProbabilityMeasure ν ∧
        ν.real (Set.Ioi k) < condTailProbGivenChildPos μ ν k := by
  let μ : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 10
  let ν : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_real : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  have hprobμ : IsProbabilityMeasure μ := halfDirac_isProbabilityMeasure 1 10
  have hprobν : IsProbabilityMeasure ν := halfDirac_isProbabilityMeasure 1 2
  have hμ_sing : ∀ s : ℕ,
      μ.real {s} = (if s = 1 then (1 / 2 : ℝ) else 0) +
        (if s = 10 then (1 / 2 : ℝ) else 0) := fun s ↦ by
    simpa [μ, eq_comm] using halfDirac_real 1 10 {s}
  have hν_sing : ∀ s : ℕ,
      ν.real {s} = (if s = 1 then (1 / 2 : ℝ) else 0) +
        (if s = 2 then (1 / 2 : ℝ) else 0) := fun s ↦ by
    simpa [ν, eq_comm] using halfDirac_real 1 2 {s}
  have hcond : SatisfiesOffspringCond μ := by
    rw [satisfiesOffspringCond_iff]
    refine ⟨hprobμ, halfDirac_integrable 1 10 _, ?_, ?_⟩
    · simp [μ]
    · rw [hμ_sing 1]
      norm_num
  have hmono : MonotonePositiveCriterion μ := by
    rw [monotonePositiveCriterion_iff]
    intro tk htk k₁ hk₁ k₂ hk₂ hle
    have hz : ∀ x : ℕ, x ≠ 1 → x ≠ 10 → μ.real {x} = 0 := fun x hx1 hx10 ↦ by
      simp [hμ_sing x, hx1, hx10]
    have htk_mem := eq_of_mem_support_of_real_zero hz (measure_pos_of_natSizeBias_pos htk)
    have hk₁_mem := eq_of_mem_support_of_real_zero hz hk₁
    have hk₂_mem := eq_of_mem_support_of_real_zero hz hk₂
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hk12 : k₁ = 1 ∧ k₂ = 10 := by omega
      rcases hk12 with ⟨rfl, rfl⟩
      have hIoi : μ (Set.Ioi 10) = 0 := by simp [μ]
      have hpow10 : (μ.convolutionPower 10) (Set.Ioi 100) = 0 := by
        simpa using convolutionPower_Ioi_eq_zero hIoi 10
      have hsub : {s : ℕ | ((10 : ℕ) : ℝ) * (((10 : ℕ) : ℝ) + 1) < (tk : ℝ) + (s : ℝ)} ⊆
          Set.Ioi 100 := by
        intro s hs
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hs ⊢
        have htkR : (tk : ℝ) ≤ 10 := by rcases htk_mem with rfl | rfl <;> norm_num
        norm_num at hs
        exact_mod_cast (by linarith : (100 : ℝ) < (s : ℝ))
      have hcp10 : childPosProb μ tk 10 = 0 := by
        rw [childPosProb_def, Measure.real_def, measure_mono_null hsub hpow10, ENNReal.toReal_zero]
      dsimp only
      rw [hcp10]
      exact childPosProb_nonneg μ tk 1
  have hmean : offspringMean μ = 11 / 2 := by
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 10 from rfl,
      halfDirac_offspringMean]
    norm_num
  have hsb_sing : ∀ tk : ℕ,
      (natSizeBias μ).real {tk} = (if tk = 1 then (1 / 11 : ℝ) else 0) +
        (if tk = 10 then (10 / 11 : ℝ) else 0) := fun tk ↦ by
    rw [natSizeBias_real_singleton (halfDirac_integrable 1 10 _) tk, hmean, hμ_sing tk]
    by_cases h1 : tk = 1
    · subst h1; norm_num
    · by_cases h10 : tk = 10
      · subst h10; norm_num
      · simp only [h1, h10, ↓reduceIte, add_zero, mul_zero]
  have hmarg : ∀ k : ℕ,
      margChildPosProb μ k =
        (1 / 11 : ℝ) * childPosProb μ 1 k + (10 / 11 : ℝ) * childPosProb μ 10 k := fun k ↦ by
    rw [margChildPosProb_def, tsum_eq_sum (s := ({1, 10} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide), hsb_sing 1, hsb_sing 10]
      norm_num
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [hsb_sing b, hb.1, hb.2]
  have hcp11 : childPosProb μ 1 1 = 1 / 2 := by
    classical
    rw [childPosProb_def, Measure.convolutionPower_one, halfDirac_real 1 10]
    simp only [Set.mem_ofPred_eq]; norm_num
  have hcp101 : childPosProb μ 10 1 = 1 := by
    classical
    rw [childPosProb_def, Measure.convolutionPower_one, halfDirac_real 1 10]
    simp only [Set.mem_ofPred_eq]; norm_num
  have hpow2 : μ.convolutionPower 2 =
      (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • Measure.dirac 2) +
        (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • Measure.dirac 11) +
        ((1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • Measure.dirac 11) +
          (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • Measure.dirac 20)) := by
    have h1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      ⟨by simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]; exact hhalf_ne.lt_top⟩
    have h10 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac 10) :=
      ⟨by simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]; exact hhalf_ne.lt_top⟩
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_one]
    change μ ∗ μ = _
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 10 from rfl,
      Measure.add_conv, Measure.conv_add, Measure.conv_add,
      Measure.conv_smul_left, conv_smul_right _ _ hhalf_ne, Measure.dirac_conv_dirac,
      Measure.conv_smul_left, conv_smul_right _ _ hhalf_ne, Measure.dirac_conv_dirac,
      Measure.conv_smul_left, conv_smul_right _ _ hhalf_ne, Measure.dirac_conv_dirac,
      Measure.conv_smul_left, conv_smul_right _ _ hhalf_ne, Measure.dirac_conv_dirac]
  have hpow2_real : ∀ (S : Set ℕ) [DecidablePred (· ∈ S)],
      (μ.convolutionPower 2).real S =
        (if 2 ∈ S then (1 / 4 : ℝ) else 0) + (if 11 ∈ S then (1 / 2 : ℝ) else 0) +
          (if 20 ∈ S then (1 / 4 : ℝ) else 0) := by
    intro S _
    have hne : ∀ x : ℕ, ((1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * S.indicator 1 x)) ≠ ⊤ := fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx, ENNReal.mul_ne_top]
    rw [Measure.real_def, hpow2]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne 2, hne 11⟩)
        (ENNReal.add_ne_top.mpr ⟨hne 11, hne 20⟩),
      ENNReal.toReal_add (hne 2) (hne 11), ENNReal.toReal_add (hne 11) (hne 20)]
    simp only [ENNReal.toReal_mul, hhalf_real, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hcp12 : childPosProb μ 1 2 = 3 / 4 := by
    classical
    rw [childPosProb_def, hpow2_real]; simp only [Set.mem_ofPred_eq]; norm_num
  have hcp102 : childPosProb μ 10 2 = 1 := by
    classical
    rw [childPosProb_def, hpow2_real]; simp only [Set.mem_ofPred_eq]; norm_num
  have hmarg1 : margChildPosProb μ 1 = 21 / 22 := by rw [hmarg 1, hcp11, hcp101]; norm_num
  have hmarg2 : margChildPosProb μ 2 = 43 / 44 := by rw [hmarg 2, hcp12, hcp102]; norm_num
  have hν_ioi : ν.real (Set.Ioi 1) = 1 / 2 := by
    classical
    rw [show ν = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 from rfl,
      halfDirac_real 1 2 (Set.Ioi 1)]
    simp
  have hcond_val : condTailProbGivenChildPos μ ν 1 = 43 / 85 := by
    rw [condTailProbGivenChildPos_def]
    have hnum : (∑' s : ℕ, if 1 < s then ν.real {s} * margChildPosProb μ s else 0) =
        43 / 88 := by
      rw [tsum_eq_single 2]
      · simp [hν_sing 2, hmarg2]; norm_num
      · intro b hb
        by_cases hlt : 1 < b
        · have hb1 : b ≠ 1 := by omega
          simp [hν_sing b, hb, hb1, hlt]
        · simp [hlt]
    have hden : (∑' l : ℕ, ν.real {l} * margChildPosProb μ l) = 85 / 88 := by
      rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ))]
      · rw [Finset.sum_pair (by decide), hν_sing 1, hν_sing 2, hmarg1, hmarg2]; norm_num
      · intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [hν_sing b, hb.1, hb.2]
    rw [hnum, hden]; norm_num
  refine ⟨μ, ν, 1, hcond, hmono, hprobν, ?_⟩
  rw [hν_ioi, hcond_val]; norm_num

/-! ### 4. Negative correlation theorem for positive vertices -/

section NegativeCorrelationTheorem

private lemma summable_mul_of_le_one {α : Type*} {a b : α → ℝ} (ha : Summable a)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) :
    Summable fun x ↦ a x * b x :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (ha0 x) (hb0 x))
    (fun x ↦ mul_le_of_le_one_right (ha0 x) (hb1 x)) ha

private lemma summable_ite_of_nonneg {α : Type*} {f : α → ℝ} (hf : Summable f)
    (hf0 : ∀ x, 0 ≤ f x) (P : α → Prop) [DecidablePred P] :
    Summable fun x ↦ if P x then f x else 0 :=
  Summable.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact hf0 x; exact le_rfl])
    (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf0 x]) hf

private lemma summable_ite_prod {α β : Type*} {a : α → ℝ} {b : β → ℝ} (ha : Summable a)
    (hb : Summable b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ y, 0 ≤ b y) (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    Summable (Function.uncurry fun x y ↦ if P x y then a x * b y else 0) :=
  summable_ite_of_nonneg (ha.mul_of_nonneg hb ha0 hb0) (fun p ↦ mul_nonneg (ha0 p.1) (hb0 p.2))
    (Function.uncurry P)

/-- Expression for `parentTypeDensity μ .pos` in terms of `margChildPosProb`. -/
theorem parentTypeDensity_pos_eq (μ : Measure ℕ) [IsFiniteMeasure μ] :
    parentTypeDensity μ .pos =
      ∑' tk : ℕ, (natSizeBias μ).real {tk} * margChildPosProb μ tk := by
  rw [parentTypeDensity_def]
  exact tsum_congr fun tk ↦ by rw [margChildPosProb_eq_signType_prod_real]

/-- Expression for `vertexTypeDensity μ .pos` in terms of `margChildPosProb`. -/
theorem vertexTypeDensity_pos_eq (μ : Measure ℕ) [IsFiniteMeasure μ] :
    vertexTypeDensity μ .pos =
      ∑' k : ℕ, μ.real {k} * margChildPosProb μ k := by
  rw [vertexTypeDensity_def]
  exact tsum_congr fun k ↦ by rw [margChildPosProb_eq_signType_prod_real]

/-- Dual representation of `vertexTypeDensity μ .pos` in terms of `uncondChildPosProb`. -/
theorem tsum_mul_margChildPosProb_eq_uncond (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∑' k : ℕ, μ.real {k} * margChildPosProb μ k) =
      ∑' tk : ℕ, (natSizeBias μ).real {tk} * uncondChildPosProb μ tk := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  let f : ℕ → ℕ → ℝ := fun k tk ↦ μ.real {k} * ((natSizeBias μ).real {tk} * childPosProb μ tk k)
  have hf : Summable (Function.uncurry f) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg measureReal_nonneg
        (mul_nonneg measureReal_nonneg (childPosProb_nonneg μ p.2 p.1)))
      (fun p ↦ by
        dsimp [Function.uncurry, f]
        calc
          μ.real {p.1} * ((natSizeBias μ).real {p.2} * childPosProb μ p.2 p.1)
            ≤ μ.real {p.1} * ((natSizeBias μ).real {p.2} * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (childPosProb_le_one μ p.2 p.1) measureReal_nonneg)
                measureReal_nonneg
          _ = μ.real {p.1} * (natSizeBias μ).real {p.2} := by rw [mul_one])
      ((summable_measureReal_singleton μ).mul_of_nonneg
        (summable_measureReal_singleton (natSizeBias μ))
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg))
  calc
    ∑' k : ℕ, μ.real {k} * margChildPosProb μ k
      = ∑' k : ℕ, ∑' tk : ℕ, f k tk := by
        refine tsum_congr fun k ↦ ?_
        rw [margChildPosProb_def, tsum_mul_left]
    _ = ∑' tk : ℕ, ∑' k : ℕ, f k tk := hf.tsum_comm.symm
    _ = ∑' tk : ℕ, (natSizeBias μ).real {tk} * uncondChildPosProb μ tk := by
        refine tsum_congr fun tk ↦ ?_
        have hreord : (∑' k : ℕ, f k tk) =
            ∑' k : ℕ, (natSizeBias μ).real {tk} * (μ.real {k} * childPosProb μ tk k) :=
          tsum_congr fun k ↦ by dsimp [f]; ring
        rw [hreord, uncondChildPosProb_def, tsum_mul_left]

/-- Convolution identity for `margChildPosProb μ tk` when `1 ≤ tk`:
summing `μ.real {k}` times the parent-positivity probability with `tk - 1` sibling terms
recovers `margChildPosProb μ tk`. -/
theorem tsum_mul_prod_convolutionPower_sub_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {tk : ℕ} (htk : 1 ≤ tk) :
    (∑' k : ℕ, μ.real {k} *
        ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
          {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)}) =
      margChildPosProb μ tk := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  let g : ℕ → ℕ → ℝ := fun k tks ↦
    μ.real {k} * ((natSizeBias μ).real {tks} *
      (μ.convolutionPower (tk - 1)).real
        {s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (s : ℝ) + (k : ℝ)})
  have hg : Summable (Function.uncurry g) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg))
      (fun p ↦ by
        dsimp [Function.uncurry, g]
        have hle1 : (μ.convolutionPower (tk - 1)).real
            {s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.2 : ℝ) + (s : ℝ) + (p.1 : ℝ)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        calc
          μ.real {p.1} * ((natSizeBias μ).real {p.2} * (μ.convolutionPower (tk - 1)).real _)
            ≤ μ.real {p.1} * ((natSizeBias μ).real {p.2} * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle1 measureReal_nonneg) measureReal_nonneg
          _ = μ.real {p.1} * (natSizeBias μ).real {p.2} := by rw [mul_one])
      ((summable_measureReal_singleton μ).mul_of_nonneg
        (summable_measureReal_singleton (natSizeBias μ))
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg))
  have hstep : ∀ tks : ℕ,
      (∑' k : ℕ, μ.real {k} *
          (μ.convolutionPower (tk - 1)).real
            {s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (s : ℝ) + (k : ℝ)}) =
        childPosProb μ tks tk := by
    intro tks
    let S : Set ℕ := {r : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (r : ℝ)}
    have hpow : μ.convolutionPower tk = μ ∗ μ.convolutionPower (tk - 1) := by
      have htk_eq : tk = (tk - 1) + 1 := (Nat.sub_add_cancel htk).symm
      conv_lhs => rw [htk_eq, Measure.convolutionPower_succ, Measure.conv_comm]
    have hS : (μ.convolutionPower tk) S =
        ∑' k : ℕ, μ {k} *
          (μ.convolutionPower (tk - 1))
            {s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (s : ℝ) + (k : ℝ)} := by
      rw [hpow, ← lintegral_indicator_one MeasurableSet.of_discrete,
        Measure.lintegral_conv Measurable.of_discrete, lintegral_countable']
      refine tsum_congr fun k ↦ ?_
      rw [mul_comm]
      congr 1
      have hind : (fun s : ℕ ↦ S.indicator (1 : ℕ → ℝ≥0∞) (k + s)) =
          ({s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (s : ℝ) + (k : ℝ)}).indicator 1 := by
        funext s
        simp only [S, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Nat.cast_add]
        rw [show (tks : ℝ) + ((k : ℝ) + (s : ℝ)) = (tks : ℝ) + (s : ℝ) + (k : ℝ) by ring]
      rw [hind, lintegral_indicator_one MeasurableSet.of_discrete]
    have hne : ∀ k : ℕ,
        μ {k} * (μ.convolutionPower (tk - 1))
          {s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (s : ℝ) + (k : ℝ)} ≠ ⊤ := fun k ↦
      ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top _ _)
    rw [childPosProb_def, Measure.real_def, hS, ENNReal.tsum_toReal_eq hne]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.toReal_mul, Measure.real_def, Measure.real_def]
  calc
    (∑' k : ℕ, μ.real {k} *
        ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
          {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)})
      = ∑' k : ℕ, ∑' tks : ℕ, g k tks := by
        refine tsum_congr fun k ↦ ?_
        rw [measureReal_prod_eq_tsum, tsum_mul_left]
        congr 1
    _ = ∑' tks : ℕ, ∑' k : ℕ, g k tks := hg.tsum_comm.symm
    _ = ∑' tks : ℕ, (natSizeBias μ).real {tks} * childPosProb μ tks tk := by
        refine tsum_congr fun tks ↦ ?_
        have hreord : (∑' k : ℕ, g k tks) = ∑' k : ℕ, (natSizeBias μ).real {tks} *
            (μ.real {k} * (μ.convolutionPower (tk - 1)).real
              {s : ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (tks : ℝ) + (s : ℝ) + (k : ℝ)}) :=
          tsum_congr fun k ↦ by dsimp [g]; ring
        rw [hreord, tsum_mul_left, hstep tks]
    _ = margChildPosProb μ tk := (margChildPosProb_def μ tk).symm

private lemma inner_edgeTypeCorrelation_pos_pos_le {μ : Measure ℕ}
    (hμ : SatisfiesOffspringCond μ) (hmono : MonotonePositiveCriterion μ)
    {tk : ℕ} (htk : 0 < natSizeBias μ {tk}) :
    (∑' k : ℕ, μ.real {k} *
        ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
          {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)} *
        childPosProb μ tk k) ≤
      margChildPosProb μ tk * uncondChildPosProb μ tk := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (natSizeBias μ) := hμ.isProbabilityMeasure_natSizeBias
  have htk0 : tk ≠ 0 := fun h0 ↦ by subst h0; simp [natSizeBias_singleton_zero] at htk
  have htk1 : 1 ≤ tk := Nat.pos_of_ne_zero htk0
  let ν : Measure (ℕ × ℕ) := (natSizeBias μ).prod (μ.convolutionPower (tk - 1))
  let m : ℕ × ℕ → ℤ := fun p ↦ (tk : ℤ) * ((tk : ℤ) + 1) - (p.2 : ℤ) - (p.1 : ℤ)
  have hm_iff : ∀ (p : ℕ × ℕ) (k : ℕ),
      (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) ↔ m p < (k : ℤ) := by
    intro p k
    dsimp [m]
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    constructor <;> intro <;> linarith
  let F : ℕ → ℕ × ℕ → ℝ := fun k p ↦
    if m p < (k : ℤ) then ν.real {p} * (μ.real {k} * childPosProb μ tk k) else 0
  let G : ℕ × ℕ → ℕ → ℝ := fun p k ↦ if m p < (k : ℤ) then ν.real {p} * μ.real {k} else 0
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_)
      ((summable_measureReal_singleton μ).mul_of_nonneg (summable_measureReal_singleton ν)
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg))
    · dsimp [Function.uncurry, F]
      split_ifs
      · exact mul_nonneg measureReal_nonneg
          (mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk q.1))
      · exact le_rfl
    · dsimp [Function.uncurry, F]
      split_ifs
      · calc
          ν.real {q.2} * (μ.real {q.1} * childPosProb μ tk q.1)
            ≤ ν.real {q.2} * (μ.real {q.1} * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (childPosProb_le_one μ tk q.1) measureReal_nonneg)
                measureReal_nonneg
          _ = μ.real {q.1} * ν.real {q.2} := by ring
      · exact mul_nonneg measureReal_nonneg measureReal_nonneg
  have hG : Summable (Function.uncurry G) :=
    summable_ite_prod (summable_measureReal_singleton ν) (summable_measureReal_singleton μ)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) (fun p k ↦ m p < (k : ℤ))
  have hsum_lhs : Summable (fun p : ℕ × ℕ ↦
      ν.real {p} * ∑' k : ℕ, if m p < (k : ℤ) then μ.real {k} * childPosProb μ tk k else 0) :=
    summable_mul_of_le_one (summable_measureReal_singleton ν) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ tsum_nonneg fun k ↦ by
        split_ifs <;> [exact mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk k); rfl])
      (fun p ↦ calc
        (∑' k : ℕ, if m p < (k : ℤ) then μ.real {k} * childPosProb μ tk k else 0)
          ≤ ∑' k : ℕ, μ.real {k} := Summable.tsum_le_tsum (fun k ↦ by
            split_ifs <;> [exact mul_le_of_le_one_right measureReal_nonneg
              (childPosProb_le_one μ tk k); exact measureReal_nonneg])
            (summable_ite_mul (childPosProb_nonneg μ tk) (childPosProb_le_one μ tk)
              (fun k ↦ m p < (k : ℤ)))
            (summable_measureReal_singleton μ)
        _ = 1 := by rw [tsum_measureReal_singleton, probReal_univ])
  have hsum_rhs : Summable (fun p : ℕ × ℕ ↦
      ν.real {p} * (μ.real {k : ℕ | m p < (k : ℤ)} * uncondChildPosProb μ tk)) :=
    summable_mul_of_le_one (summable_measureReal_singleton ν) (fun _ ↦ measureReal_nonneg)
      (fun p ↦ mul_nonneg measureReal_nonneg (uncondChildPosProb_nonneg μ tk))
      (fun p ↦ (mul_le_of_le_one_right measureReal_nonneg (uncondChildPosProb_le_one μ tk)).trans
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  calc
    (∑' k : ℕ, μ.real {k} *
        ν.real {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)} *
        childPosProb μ tk k)
      = ∑' k : ℕ, ∑' p : ℕ × ℕ, F k p := by
        refine tsum_congr fun k ↦ ?_
        rw [measureReal_eq_tsum_indicator ν
          {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)},
          ← tsum_mul_left, ← tsum_mul_right]
        refine tsum_congr fun p ↦ ?_
        simp only [Set.mem_ofPred_eq, hm_iff p k, F]
        split_ifs <;> ring
    _ = ∑' p : ℕ × ℕ, ∑' k : ℕ, F k p := hF.tsum_comm.symm
    _ = ∑' p : ℕ × ℕ,
          ν.real {p} * ∑' k : ℕ,
            if m p < (k : ℤ) then μ.real {k} * childPosProb μ tk k else 0 := by
        refine tsum_congr fun p ↦ ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp [F]
        split_ifs <;> ring
    _ ≤ ∑' p : ℕ × ℕ,
          ν.real {p} * (μ.real {k : ℕ | m p < (k : ℤ)} * uncondChildPosProb μ tk) :=
        hsum_lhs.tsum_le_tsum
          (fun p ↦ mul_le_mul_of_nonneg_left
            (sum_mul_childPosProb_intGt_le hμ hmono htk (m p)) measureReal_nonneg)
          hsum_rhs
    _ = (∑' p : ℕ × ℕ, ∑' k : ℕ, G p k) * uncondChildPosProb μ tk := by
        rw [← tsum_mul_right]
        refine tsum_congr fun p ↦ ?_
        rw [measureReal_eq_tsum_indicator μ {k : ℕ | m p < (k : ℤ)}, ← mul_assoc]
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        simp only [Set.mem_ofPred_eq, G]
        split_ifs <;> ring
    _ = (∑' k : ℕ, ∑' p : ℕ × ℕ, G p k) * uncondChildPosProb μ tk := by rw [hG.tsum_comm]
    _ = (∑' k : ℕ, μ.real {k} *
          ν.real {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)}) *
          uncondChildPosProb μ tk := by
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [measureReal_eq_tsum_indicator ν
          {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)},
          ← tsum_mul_left]
        refine tsum_congr fun p ↦ ?_
        simp only [Set.mem_ofPred_eq, hm_iff p k, G]
        split_ifs <;> ring
    _ = margChildPosProb μ tk * uncondChildPosProb μ tk := by
        rw [tsum_mul_prod_convolutionPower_sub_one μ htk1]

/-- Under `SatisfiesOffspringCond μ` and `MonotonePositiveCriterion μ`, positive parent and child
vertices are non-positively correlated:
`edgeTypeCorrelation μ .pos .pos ≤ parentTypeDensity μ .pos * vertexTypeDensity μ .pos`. -/
theorem edgeTypeCorrelation_pos_pos_le_of_monotone {μ : Measure ℕ}
    (hμ : SatisfiesOffspringCond μ) (hmono : MonotonePositiveCriterion μ) :
    edgeTypeCorrelation μ .pos .pos ≤
      parentTypeDensity μ .pos * vertexTypeDensity μ .pos := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let ν : Measure ℕ := natSizeBias μ
  have : IsProbabilityMeasure ν := hμ.isProbabilityMeasure_natSizeBias
  let g : ℕ → ℝ := uncondChildPosProb μ
  let w : ℕ → ℝ := fun tk ↦ ν.real {tk} * margChildPosProb μ tk
  let Δ : ℕ → ℝ := fun j ↦ g (j + 1) - g j
  have hw0 : ∀ tk : ℕ, 0 ≤ w tk := fun tk ↦
    mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ tk)
  have hw_le : ∀ tk : ℕ, w tk ≤ ν.real {tk} := fun tk ↦
    mul_le_of_le_one_right measureReal_nonneg (margChildPosProb_le_one μ tk)
  have hw_sum : Summable w :=
    summable_mul_of_le_one (summable_measureReal_singleton ν) (fun _ ↦ measureReal_nonneg)
      (margChildPosProb_nonneg μ) (margChildPosProb_le_one μ)
  have hΔ0 : ∀ j : ℕ, 0 ≤ Δ j := fun j ↦
    sub_nonneg.mpr (monotone_uncondChildPosProb μ (Nat.le_succ j))
  have hΔ_sum : Summable Δ := by
    refine summable_of_sum_range_le (c := 1) hΔ0 fun n ↦ ?_
    dsimp [Δ]
    rw [Finset.sum_range_sub]
    linarith [uncondChildPosProb_nonneg μ 0, uncondChildPosProb_le_one μ n]
  have hg_eq : ∀ tk : ℕ, g tk = g 0 + ∑' j : ℕ, if j < tk then Δ j else 0 := fun tk ↦ by
    have hfin : (∑' j : ℕ, if j < tk then Δ j else 0) = ∑ j ∈ Finset.range tk, Δ j := by
      rw [tsum_eq_sum (s := Finset.range tk)]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
      · intro j hj
        simp only [Finset.mem_range, not_lt] at hj
        simp [not_lt.mpr hj]
    rw [hfin]
    dsimp [Δ]
    rw [Finset.sum_range_sub]
    ring
  let inner : ℕ → ℝ := fun tk ↦
    ∑' k : ℕ, μ.real {k} *
      (ν.prod (μ.convolutionPower (tk - 1))).real
        {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)} *
      childPosProb μ tk k
  have hcorr_eq : edgeTypeCorrelation μ .pos .pos = ∑' tk : ℕ, ν.real {tk} * inner tk := by
    rw [edgeTypeCorrelation_def]
    refine tsum_congr fun tk ↦ ?_
    dsimp [inner]
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hset : {p : ℕ × ℕ |
        signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = .pos} =
        {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)} := by
      ext p; simp [sub_pos]
    rw [hset, ← childPosProb_eq_signType]
    ring
  have hinner_le_one : ∀ tk : ℕ, inner tk ≤ 1 := fun tk ↦ by
    have hp1 : ∀ k : ℕ,
        (ν.prod (μ.convolutionPower (tk - 1))).real
          {p : ℕ × ℕ | (tk : ℝ) * ((tk : ℝ) + 1) < (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ)} ≤ 1 :=
      fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    calc
      inner tk ≤ ∑' k : ℕ, μ.real {k} := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          (Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
              (childPosProb_nonneg μ tk k))
            (fun k ↦ (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
              (childPosProb_le_one μ tk k)).trans
              (mul_le_of_le_one_right measureReal_nonneg (hp1 k)))
            (summable_measureReal_singleton μ))
          (summable_measureReal_singleton μ)
        exact (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
          (childPosProb_le_one μ tk k)).trans (mul_le_of_le_one_right measureReal_nonneg (hp1 k))
      _ = 1 := by rw [tsum_measureReal_singleton, probReal_univ]
  have hstep1 : edgeTypeCorrelation μ .pos .pos ≤ ∑' tk : ℕ, w tk * g tk := by
    rw [hcorr_eq]
    refine Summable.tsum_le_tsum (fun tk ↦ ?_)
      (summable_mul_of_le_one (summable_measureReal_singleton ν) (fun _ ↦ measureReal_nonneg)
        (fun tk ↦ tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg measureReal_nonneg
          measureReal_nonneg) (childPosProb_nonneg μ tk k)) hinner_le_one)
      (summable_mul_of_le_one hw_sum hw0 (uncondChildPosProb_nonneg μ)
        (uncondChildPosProb_le_one μ))
    by_cases htk : ν.real {tk} = 0
    · simp [htk, w]
    · have htk_pos : 0 < ν {tk} :=
        pos_of_real_pos ν (lt_of_le_of_ne measureReal_nonneg (Ne.symm htk))
      calc
        ν.real {tk} * inner tk
          ≤ ν.real {tk} * (margChildPosProb μ tk * g tk) :=
            mul_le_mul_of_nonneg_left
              (inner_edgeTypeCorrelation_pos_pos_le hμ hmono htk_pos) measureReal_nonneg
        _ = w tk * g tk := by ring
  have hsupp : ∀ y : ℕ, 0 < ν {y} → y = 0 ∨ 0 < μ {y} :=
    fun y hy ↦ Or.inr (measure_pos_of_natSizeBias_pos hy)
  let H : ℕ → ℕ → ℝ := fun tk j ↦ if j < tk then w tk * Δ j else 0
  have hH : Summable (Function.uncurry H) :=
    summable_ite_prod hw_sum hΔ_sum hw0 hΔ0 (fun tk j ↦ j < tk)
  have hsum_tail_w : Summable (fun tk : ℕ ↦ ∑' j : ℕ, H tk j) := by
    refine Summable.of_nonneg_of_le (fun tk ↦ ?_) (fun tk ↦ ?_)
      (hw_sum.mul_right (∑' j : ℕ, Δ j))
    · exact tsum_nonneg fun j ↦ by
        dsimp [H]; split_ifs <;> [exact mul_nonneg (hw0 tk) (hΔ0 j); exact le_rfl]
    · calc
        ∑' j : ℕ, H tk j ≤ ∑' j : ℕ, w tk * Δ j := Summable.tsum_le_tsum
          (fun j ↦ by dsimp [H]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hw0 tk) (hΔ0 j)])
          (summable_ite_of_nonneg (hΔ_sum.mul_left (w tk))
            (fun j ↦ mul_nonneg (hw0 tk) (hΔ0 j)) (· < tk))
          (hΔ_sum.mul_left (w tk))
        _ = w tk * ∑' j : ℕ, Δ j := tsum_mul_left
  have hsum_j1 : Summable (fun j : ℕ ↦ (∑' tk : ℕ, if j < tk then w tk else 0) * Δ j) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (tsum_nonneg fun tk ↦ by
        split_ifs <;> [exact hw0 tk; exact le_rfl]) (hΔ0 j))
      (fun j ↦ mul_le_mul_of_nonneg_right
        (Summable.tsum_le_tsum (fun tk ↦ by split_ifs <;> [exact le_rfl; exact hw0 tk])
          (summable_ite_of_nonneg hw_sum hw0 (j < ·)) hw_sum)
        (hΔ0 j))
      (hΔ_sum.mul_left (∑' tk : ℕ, w tk))
  have hsum_j2 : Summable (fun j : ℕ ↦ (ν.real (Set.Ioi j) * ∑' tk : ℕ, w tk) * Δ j) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg measureReal_nonneg (tsum_nonneg hw0)) (hΔ0 j))
      (fun j ↦ mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (tsum_nonneg hw0)
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)) (hΔ0 j))
      (hΔ_sum.mul_left (∑' tk : ℕ, w tk))
  let K : ℕ → ℕ → ℝ := fun j tk ↦ if j < tk then Δ j * ν.real {tk} else 0
  have hK : Summable (Function.uncurry K) :=
    summable_ite_prod hΔ_sum (summable_measureReal_singleton ν) hΔ0
      (fun _ ↦ measureReal_nonneg) (fun j tk ↦ j < tk)
  have hsum_tail_ν :
      Summable (fun tk : ℕ ↦ ν.real {tk} * ∑' j : ℕ, if j < tk then Δ j else 0) :=
    Summable.of_nonneg_of_le
      (fun tk ↦ mul_nonneg measureReal_nonneg (tsum_nonneg fun j ↦ by
        split_ifs <;> [exact hΔ0 j; exact le_rfl]))
      (fun tk ↦ mul_le_mul_of_nonneg_left
        (Summable.tsum_le_tsum (fun j ↦ by split_ifs <;> [exact le_rfl; exact hΔ0 j])
          (summable_ite_of_nonneg hΔ_sum hΔ0 (· < tk)) hΔ_sum)
        measureReal_nonneg)
      ((summable_measureReal_singleton ν).mul_right (∑' j : ℕ, Δ j))
  have hstep2_rhs : g 0 + ∑' j : ℕ, ν.real (Set.Ioi j) * Δ j =
      ∑' tk : ℕ, ν.real {tk} * g tk := by
    have h1 : (∑' j : ℕ, ν.real (Set.Ioi j) * Δ j) = ∑' j : ℕ, ∑' tk : ℕ, K j tk := by
      refine tsum_congr fun j ↦ ?_
      rw [measureReal_eq_tsum_indicator ν (Set.Ioi j), ← tsum_mul_right]
      refine tsum_congr fun tk ↦ ?_
      simp only [Set.mem_Ioi, K]
      split_ifs <;> ring
    have h2 : (∑' j : ℕ, ∑' tk : ℕ, K j tk) =
        ∑' tk : ℕ, ν.real {tk} * ∑' j : ℕ, if j < tk then Δ j else 0 := by
      rw [hK.tsum_comm.symm]
      refine tsum_congr fun tk ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp [K]
      split_ifs <;> ring
    have h3 : g 0 = ∑' tk : ℕ, ν.real {tk} * g 0 := by
      rw [tsum_mul_right, tsum_measureReal_singleton, probReal_univ, one_mul]
    rw [h1, h2, h3, ← ((summable_measureReal_singleton ν).mul_right (g 0)).tsum_add hsum_tail_ν]
    exact tsum_congr fun tk ↦ by rw [hg_eq tk]; ring
  have hstep2 : (∑' tk : ℕ, w tk * g tk) ≤
      (∑' tk : ℕ, w tk) * ∑' tk : ℕ, ν.real {tk} * g tk := calc
    (∑' tk : ℕ, w tk * g tk)
      = ∑' tk : ℕ, (w tk * g 0 + ∑' j : ℕ, H tk j) := by
        refine tsum_congr fun tk ↦ ?_
        rw [hg_eq tk, mul_add, ← tsum_mul_left]
        congr 1
        refine tsum_congr fun j ↦ ?_
        dsimp [H]
        split_ifs <;> ring
    _ = (∑' tk : ℕ, w tk * g 0) + ∑' tk : ℕ, ∑' j : ℕ, H tk j :=
        (hw_sum.mul_right (g 0)).tsum_add hsum_tail_w
    _ = (∑' tk : ℕ, w tk) * g 0 + ∑' j : ℕ, ∑' tk : ℕ, H tk j := by
        rw [tsum_mul_right, hH.tsum_comm.symm]
    _ = (∑' tk : ℕ, w tk) * g 0 + ∑' j : ℕ, (∑' tk : ℕ, if j < tk then w tk else 0) * Δ j := by
        congr 1
        refine tsum_congr fun j ↦ ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun tk ↦ ?_
        dsimp [H]
        split_ifs <;> ring
    _ ≤ (∑' tk : ℕ, w tk) * g 0 +
          ∑' j : ℕ, (ν.real (Set.Ioi j) * ∑' tk : ℕ, w tk) * Δ j :=
        add_le_add le_rfl (hsum_j1.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_right
            (condTailProbGivenChildPos_cross_le hμ hmono hsupp j) (hΔ0 j)) hsum_j2)
    _ = (∑' tk : ℕ, w tk) * (g 0 + ∑' j : ℕ, ν.real (Set.Ioi j) * Δ j) := by
        have hcongr : (∑' j : ℕ, (ν.real (Set.Ioi j) * ∑' tk : ℕ, w tk) * Δ j) =
            ∑' j : ℕ, (∑' tk : ℕ, w tk) * (ν.real (Set.Ioi j) * Δ j) :=
          tsum_congr fun j ↦ by ring
        rw [hcongr, tsum_mul_left, ← mul_add]
    _ = (∑' tk : ℕ, w tk) * ∑' tk : ℕ, ν.real {tk} * g tk := by rw [hstep2_rhs]
  refine hstep1.trans ?_
  rw [parentTypeDensity_pos_eq, vertexTypeDensity_pos_eq, tsum_mul_margChildPosProb_eq_uncond]
  exact hstep2

end NegativeCorrelationTheorem

/-! ### 5. Joint non-vacuity witness -/

section NonVacuity

/-- Joint non-vacuity witness for `edgeTypeCorrelation_pos_pos_le_of_monotone`:
`binaryOffspringMeasure 0 (1 / 2) (1 / 2)` satisfies `SatisfiesOffspringCond` and
`MonotonePositiveCriterion`, with strictly positive `parentTypeDensity μ .pos` and
`vertexTypeDensity μ .pos`. -/
theorem exists_monotonePositiveCriterion_witness :
    ∃ μ : Measure ℕ,
      SatisfiesOffspringCond μ ∧ MonotonePositiveCriterion μ ∧
        0 < parentTypeDensity μ .pos ∧ 0 < vertexTypeDensity μ .pos := by
  let μ : Measure ℕ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hμ_sing : ∀ s : ℕ,
      μ.real {s} = (if s = 1 then (1 / 2 : ℝ) else 0) +
        (if s = 2 then (1 / 2 : ℝ) else 0) := by
    intro s
    rw [Measure.real_def, show μ = binaryOffspringMeasure 0 (1 / 2) (1 / 2) from rfl,
      binaryOffspringMeasure_apply]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, ENNReal.ofReal_zero,
      zero_mul, zero_add]
    have hne : ∀ x : ℕ, (ENNReal.ofReal (1 / 2) * if x = s then (1 : ℝ≥0∞) else 0) ≠ ⊤ := fun x ↦ by
      split_ifs <;> simp
    rw [ENNReal.toReal_add (hne 1) (hne 2), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    by_cases h1 : s = 1
    · subst h1; simp
    · by_cases h2 : s = 2
      · subst h2; simp
      · have h1' : 1 ≠ s := Ne.symm h1
        have h2' : 2 ≠ s := Ne.symm h2
        simp only [h1, h2, h1', h2', ↓reduceIte, ENNReal.toReal_zero, mul_zero, add_zero]
  have hint : ∀ f : ℕ → ℝ, Integrable f μ := fun f ↦ by
    rw [show μ = binaryOffspringMeasure 0 (1 / 2) (1 / 2) from rfl, binaryOffspringMeasure_def]
    exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hcond : SatisfiesOffspringCond μ := by
    rw [satisfiesOffspringCond_iff]
    refine ⟨hprob, hint _, ?_, ?_⟩
    · simp [μ, binaryOffspringMeasure_apply]
    · rw [hμ_sing 1]
      norm_num
  have hmono : MonotonePositiveCriterion μ := by
    rw [monotonePositiveCriterion_iff]
    intro tk htk k₁ hk₁ k₂ hk₂ hle
    have hmem : ∀ {x : ℕ}, 0 < μ {x} → x = 1 ∨ x = 2 := by
      intro x hx
      by_contra hnot
      push Not at hnot
      have h0 : μ.real {x} = 0 := by simp [hμ_sing x, hnot.1, hnot.2]
      have h0' : μ {x} = 0 := by
        simpa [Measure.real_def, ENNReal.toReal_eq_zero_iff, measure_ne_top μ {x}] using h0
      exact hx.ne' h0'
    have htk_mem := hmem (measure_pos_of_natSizeBias_pos htk)
    have hk₁_mem := hmem hk₁
    have hk₂_mem := hmem hk₂
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hk12 : k₁ = 1 ∧ k₂ = 2 := by omega
      rcases hk12 with ⟨rfl, rfl⟩
      have hIoi : μ (Set.Ioi 2) = 0 := by simp [μ, binaryOffspringMeasure_apply]
      have hpow2 : (μ.convolutionPower 2) (Set.Ioi 4) = 0 := by
        simpa using convolutionPower_Ioi_eq_zero hIoi 2
      have hsub : {s : ℕ | ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) < (tk : ℝ) + (s : ℝ)} ⊆
          Set.Ioi 4 := by
        intro s hs
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hs ⊢
        have htkR : (tk : ℝ) ≤ 2 := by rcases htk_mem with rfl | rfl <;> norm_num
        norm_num at hs
        exact_mod_cast (by linarith : (4 : ℝ) < (s : ℝ))
      have hcp2 : childPosProb μ tk 2 = 0 := by
        rw [childPosProb_def, Measure.real_def, measure_mono_null hsub hpow2, ENNReal.toReal_zero]
      dsimp only
      rw [hcp2]
      exact childPosProb_nonneg μ tk 1
  have hmean : offspringMean μ = 3 / 2 := by
    rw [show μ = binaryOffspringMeasure 0 (1 / 2) (1 / 2) from rfl,
      offspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hsb1 : (natSizeBias μ).real {1} = 1 / 3 := by
    rw [natSizeBias_real_singleton (hint _) 1, hmean, hμ_sing 1]
    norm_num
  have hcp11 : 1 / 2 ≤ childPosProb μ 1 1 := by
    rw [childPosProb_def, Measure.convolutionPower_one]
    have hsub : ({2} : Set ℕ) ⊆
        {s : ℕ | ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) < ((1 : ℕ) : ℝ) + (s : ℝ)} := by
      intro s hs
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      norm_num
    calc
      (1 / 2 : ℝ) = μ.real {2} := by rw [hμ_sing 2]; norm_num
      _ ≤ μ.real _ := measureReal_mono hsub
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  have hmarg1_pos : 0 < margChildPosProb μ 1 := by
    rw [margChildPosProb_def]
    refine (summable_mul_of_le_one (summable_measureReal_singleton (natSizeBias μ))
      (fun _ ↦ measureReal_nonneg) (fun tk ↦ childPosProb_nonneg μ tk 1)
      (fun tk ↦ childPosProb_le_one μ tk 1)).tsum_pos
      (fun tk ↦ mul_nonneg measureReal_nonneg (childPosProb_nonneg μ tk 1)) 1 ?_
    rw [hsb1]
    linarith
  have hpar_pos : 0 < parentTypeDensity μ .pos := by
    rw [parentTypeDensity_pos_eq]
    refine (summable_mul_of_le_one (summable_measureReal_singleton (natSizeBias μ))
      (fun _ ↦ measureReal_nonneg) (margChildPosProb_nonneg μ)
      (margChildPosProb_le_one μ)).tsum_pos
      (fun tk ↦ mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ tk)) 1 ?_
    rw [hsb1]
    positivity
  have hvert_pos : 0 < vertexTypeDensity μ .pos := by
    rw [vertexTypeDensity_pos_eq]
    refine (summable_mul_of_le_one (summable_measureReal_singleton μ)
      (fun _ ↦ measureReal_nonneg) (margChildPosProb_nonneg μ)
      (margChildPosProb_le_one μ)).tsum_pos
      (fun k ↦ mul_nonneg measureReal_nonneg (margChildPosProb_nonneg μ k)) 1 ?_
    rw [hμ_sing 1]
    norm_num
    exact hmarg1_pos
  exact ⟨μ, hcond, hmono, hpar_pos, hvert_pos⟩

end NonVacuity

end Papers.arxiv_2505_21774
