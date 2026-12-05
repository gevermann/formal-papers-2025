module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Andrei Tudor,
   "A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically
   Zero Mean Drift", arXiv:2510.03937 (v1), https://arxiv.org/abs/2510.03937v1.
   Original paper copyright (c) 2025 Dan Andrei Tudor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.PotentialTheory

import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Mean Drifts, Bounded Jump Conditions, and Oscillation Moduli (`arXiv:2510.03937`)

Core definitions and APIs for discrete-time homogeneous Markov chains on `ℕ`
(`ProbabilityTheory.Kernel ℕ ℕ`), formalizing the foundational framework of Dan Andrei Tudor,
*A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically Zero Mean Drift*
(`arXiv:2510.03937v1`).

## Main declarations

* **Irreducible state-classification solidarity**:
  * `Papers.arxiv_2510_03937.trichotomy_all_of_isIrreducible`: on an irreducible Markov chain on
    `ℕ`, either all states are positive recurrent, all states are null recurrent, or all states are
    transient.
* **Extended and real one-step mean drifts**:
  * `Papers.arxiv_2510_03937.extMeanDrift`, `Papers.arxiv_2510_03937.meanDrift`: one-step mean
    drift in `EReal` (`[-i, +∞]`) and in `ℝ`, with range bounds `neg_natCast_le_extMeanDrift` and
    `extMeanDrift_le_top`, finiteness characterization `extMeanDrift_lt_top_iff`, coercion bridge
    `extMeanDrift_eq_coe_meanDrift`, and path-law expectation identity
    `meanDrift_eq_integral_markovChainLaw`.
* **Downward and two-sided uniform jump bounds**:
  * `Papers.arxiv_2510_03937.IsDownwardUniformlyBoundedWith`,
    `Papers.arxiv_2510_03937.IsDownwardUniformlyBounded`,
    `Papers.arxiv_2510_03937.IsUniformlyBoundedWith`,
    `Papers.arxiv_2510_03937.IsUniformlyBounded`, together with finite-window `Finset.Icc` sum
    reductions and uniform drift bounds (`IsUniformlyBoundedWith.abs_meanDrift_le`).
* **Second-moment drift and local oscillation functionals**:
  * `Papers.arxiv_2510_03937.secondMomentDrift`,
    `Papers.arxiv_2510_03937.driftSqOscillation`, and `Papers.arxiv_2510_03937.localMaxAbs`.

## Source correspondence

In `mean_drift_conditions.tex` (`arXiv:2510.03937v1`):
* Section 1 (state classification of irreducible chains on `ℕ`):
  `Papers.arxiv_2510_03937.trichotomy_all_of_isIrreducible`.
* Section 3 (mean drift definition and range `-i ≤ γ_i ≤ +∞`):
  `Papers.arxiv_2510_03937.extMeanDrift`, `Papers.arxiv_2510_03937.meanDrift`,
  `Papers.arxiv_2510_03937.neg_natCast_le_extMeanDrift`,
  `Papers.arxiv_2510_03937.extMeanDrift_le_top`,
  `Papers.arxiv_2510_03937.extMeanDrift_lt_top_iff`,
  `Papers.arxiv_2510_03937.extMeanDrift_eq_coe_meanDrift`,
  `Papers.arxiv_2510_03937.meanDrift_eq_integral_markovChainLaw`.
* Section 3 (downward and two-sided uniformly bounded chains):
  `Papers.arxiv_2510_03937.IsDownwardUniformlyBoundedWith`,
  `Papers.arxiv_2510_03937.IsDownwardUniformlyBounded`,
  `Papers.arxiv_2510_03937.IsUniformlyBoundedWith`,
  `Papers.arxiv_2510_03937.IsUniformlyBounded`.
* Section 4 (second-moment drift `σ_i`, local squared-drift oscillation `δ_i`, and local error
  maximum): `Papers.arxiv_2510_03937.secondMomentDrift`,
  `Papers.arxiv_2510_03937.driftSqOscillation`, `Papers.arxiv_2510_03937.localMaxAbs`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_03937

/-! ### 1. Irreducible state-classification solidarity -/

/-- On an irreducible Markov chain on `ℕ`, either every state is positive recurrent, every state is
null recurrent, or every state is transient. -/
theorem trichotomy_all_of_isIrreducible (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] :
    (∀ i, κ.IsPositiveRecurrent i) ∨ (∀ i, κ.IsNullRecurrent i) ∨ (∀ i, κ.IsTransient i) := by
  have hcomm (i : ℕ) : κ.Communicates 0 i :=
    Kernel.isIrreducible_count_iff_forall_communicates.mp ‹_› 0 i
  rcases κ.trichotomy_recurrence 0 with h0 | h0 | h0
  · exact Or.inl fun i ↦ (hcomm i).isPositiveRecurrent_iff.mp h0
  · exact Or.inr (Or.inl fun i ↦ (hcomm i).isNullRecurrent_iff.mp h0)
  · exact Or.inr (Or.inr fun i ↦ (hcomm i).isTransient_iff.mp h0)

/-! ### 2. Extended and real one-step mean drifts -/

private lemma summable_and_tsum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun j : ℕ ↦ μ.real {j}) ∧ (∑' j : ℕ, μ.real {j}) = 1 := by
  have h1 : (∑' j : ℕ, μ {j}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs : Summable fun j : ℕ ↦ μ.real {j} := by
    simp_rw [measureReal_def]
    exact ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ?_⟩
  simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top μ {j}, h1, ENNReal.toReal_one]

private lemma integral_step_markovChainLaw_dirac {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] (i : ℕ)
    (g : ℕ → ℕ → ℝ) (hs : Summable fun j : ℕ ↦ (κ i).real {j} * ‖g i j‖) :
    ∫ ω, g (ω 0) (ω 1) ∂markovChainLaw (Measure.dirac i) κ =
      ∑' j : ℕ, (κ i).real {j} * g i j := by
  set P := markovChainLaw (Measure.dirac i) κ
  have hae : (fun ω : ℕ → ℕ ↦ g (ω 0) (ω 1)) =ᵐ[P] fun ω : ℕ → ℕ ↦ g i (ω 1) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ i] with ω hω
    rw [hω]
  have hmap : P.map (fun ω : ℕ → ℕ ↦ ω 1) = κ i := by
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable]
  have hf_int : Integrable (g i) (κ i) := by
    rw [← Measure.sum_smul_dirac (κ i)]
    refine integrable_sum_dirac (fun j ↦ measure_ne_top (κ i) {j}) ?_
    simpa only [measureReal_def, id_eq] using hs
  rw [integral_congr_ae hae,
    ← integral_map (measurable_pi_apply 1).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    hmap, integral_countable hf_int]
  simp only [smul_eq_mul]

/-- The **extended one-step mean drift** `γ_i ∈ [-i, +∞]` of a transition kernel `κ` on `ℕ` at
state `i : ℕ`, defined as `(∫⁻ j, j ∂(κ i)).toEReal - i`. -/
noncomputable def extMeanDrift (κ : Kernel ℕ ℕ) (i : ℕ) : EReal :=
  (κ.transitionOp (fun j : ℕ ↦ (j : ℝ≥0∞)) i).toEReal - (i : EReal)

/-- Definitional unfolding of `extMeanDrift`. -/
theorem extMeanDrift_def (κ : Kernel ℕ ℕ) (i : ℕ) :
    extMeanDrift κ i = (κ.transitionOp (fun j : ℕ ↦ (j : ℝ≥0∞)) i).toEReal - (i : EReal) := by
  rfl

/-- The **real one-step mean drift** `γ_i = ∑' j, (κ i).real {j} * (j - i)` of `κ` at `i : ℕ`. -/
noncomputable def meanDrift (κ : Kernel ℕ ℕ) (i : ℕ) : ℝ :=
  ∑' j : ℕ, (κ i).real {j} * ((j : ℝ) - (i : ℝ))

/-- Definitional unfolding of `meanDrift`. -/
theorem meanDrift_def (κ : Kernel ℕ ℕ) (i : ℕ) :
    meanDrift κ i = ∑' j : ℕ, (κ i).real {j} * ((j : ℝ) - (i : ℝ)) := by rfl

/-- Lower bound `-i ≤ extMeanDrift κ i` for every transition kernel `κ` on `ℕ` and state `i`. -/
theorem neg_natCast_le_extMeanDrift (κ : Kernel ℕ ℕ) (i : ℕ) :
    -(i : EReal) ≤ extMeanDrift κ i := by
  rw [extMeanDrift_def, ← zero_sub (i : EReal)]
  exact EReal.sub_le_sub (EReal.coe_ennreal_nonneg _) le_rfl

/-- Upper bound `extMeanDrift κ i ≤ ⊤` in `EReal` for every state `i : ℕ`. -/
theorem extMeanDrift_le_top (κ : Kernel ℕ ℕ) (i : ℕ) :
    extMeanDrift κ i ≤ ⊤ := le_top

/-- For a Markov kernel `κ` on `ℕ`, the centered drift series `∑' j, (κ i).real {j} * (j - i)` is
summable if and only if the first-moment series `∑' j, (κ i).real {j} * j` is summable. -/
theorem summable_mul_sub_iff_summable_mul_natCast (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] (i : ℕ) :
    Summable (fun j : ℕ ↦ (κ i).real {j} * ((j : ℝ) - (i : ℝ))) ↔
      Summable (fun j : ℕ ↦ (κ i).real {j} * (j : ℝ)) := by
  have hp : Summable fun j : ℕ ↦ (κ i).real {j} * (i : ℝ) :=
    (summable_and_tsum_measureReal_singleton (κ i)).1.mul_right (i : ℝ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (h.add hp).congr fun j ↦ by ring
  · exact (h.sub hp).congr fun j ↦ by ring

/-- For a Markov kernel `κ` on `ℕ`, the extended mean drift at state `i` is finite (`< ⊤`) if and
only if the first-moment series `∑' j, (κ i).real {j} * j` is summable in `ℝ`. -/
theorem extMeanDrift_lt_top_iff (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] (i : ℕ) :
    extMeanDrift κ i < ⊤ ↔ Summable (fun j : ℕ ↦ (κ i).real {j} * (j : ℝ)) := by
  rw [extMeanDrift_def, Kernel.transitionOp_apply, lintegral_countable']
  have hterm (j : ℕ) :
      (j : ℝ≥0∞) * κ i {j} = ENNReal.ofReal ((κ i).real {j} * (j : ℝ)) := by
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top (κ i) {j}), ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hterm]
  constructor
  · intro hlt
    have hne : (∑' j : ℕ, ENNReal.ofReal ((κ i).real {j} * (j : ℝ))) ≠ ∞ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, ← EReal.coe_natCast, EReal.top_sub_coe] at hlt
      exact lt_irrefl ⊤ hlt
    exact (ENNReal.summable_toReal hne).congr fun j ↦
      ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (Nat.cast_nonneg j))
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg j)) hs]
    have hnn : 0 ≤ ∑' j : ℕ, (κ i).real {j} * (j : ℝ) :=
      tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg j)
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_natCast, ← EReal.coe_sub]
    exact EReal.coe_lt_top _

/-- When the first-moment series at state `i` is summable, the real mean drift equals expected next
state minus `i`. -/
theorem meanDrift_eq_tsum_sub {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {i : ℕ}
    (h : Summable (fun j : ℕ ↦ (κ i).real {j} * (j : ℝ))) :
    meanDrift κ i = (∑' j : ℕ, (κ i).real {j} * (j : ℝ)) - (i : ℝ) := by
  obtain ⟨hp, hp1⟩ := summable_and_tsum_measureReal_singleton (κ i)
  rw [meanDrift_def]
  have hcongr : (fun j : ℕ ↦ (κ i).real {j} * ((j : ℝ) - (i : ℝ))) =
      fun j : ℕ ↦ (κ i).real {j} * (j : ℝ) - (κ i).real {j} * (i : ℝ) := by
    ext j; ring
  rw [hcongr, h.tsum_sub (hp.mul_right (i : ℝ)), tsum_mul_right, hp1, one_mul]

/-- When the extended mean drift `extMeanDrift κ i` is finite (`< ⊤`), it coincides with the
coercion of the real mean drift `meanDrift κ i` to `EReal`. -/
theorem extMeanDrift_eq_coe_meanDrift {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {i : ℕ}
    (h : extMeanDrift κ i < ⊤) :
    extMeanDrift κ i = (meanDrift κ i : EReal) := by
  have hs : Summable (fun j : ℕ ↦ (κ i).real {j} * (j : ℝ)) :=
    (extMeanDrift_lt_top_iff κ i).mp h
  rw [extMeanDrift_def, Kernel.transitionOp_apply, lintegral_countable', meanDrift_eq_tsum_sub hs]
  have hterm (j : ℕ) :
      (j : ℝ≥0∞) * κ i {j} = ENNReal.ofReal ((κ i).real {j} * (j : ℝ)) := by
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top (κ i) {j}), ENNReal.ofReal_natCast, mul_comm]
  simp_rw [hterm]
  have hnn : 0 ≤ ∑' j : ℕ, (κ i).real {j} * (j : ℝ) :=
    tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg j)
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg j)) hs,
    EReal.coe_ennreal_ofReal, max_eq_left hnn, ← EReal.coe_natCast, ← EReal.coe_sub]

/-- **Path-law expectation identity for the mean drift.** When `extMeanDrift κ i < ⊤`, the real mean
drift `meanDrift κ i` equals the expectation `∫ ω, (ω 1 - ω 0)` under the canonical Markov chain
path law started at `i`. -/
theorem meanDrift_eq_integral_markovChainLaw {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {i : ℕ}
    (h : extMeanDrift κ i < ⊤) :
    meanDrift κ i = ∫ ω, ((ω 1 : ℝ) - (ω 0 : ℝ))
      ∂markovChainLaw (Measure.dirac i) κ := by
  have hs : Summable (fun j : ℕ ↦ (κ i).real {j} * (j : ℝ)) :=
    (extMeanDrift_lt_top_iff κ i).mp h
  have hp : Summable (fun j : ℕ ↦ (κ i).real {j} * (i : ℝ)) :=
    (summable_and_tsum_measureReal_singleton (κ i)).1.mul_right (i : ℝ)
  have hnorm : Summable fun j : ℕ ↦ (κ i).real {j} * ‖(j : ℝ) - (i : ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg measureReal_nonneg (norm_nonneg _))
      (fun j ↦ ?_) (hs.add hp)
    rw [← mul_add, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    exact (abs_sub (j : ℝ) (i : ℝ)).trans_eq
      (by rw [abs_of_nonneg (Nat.cast_nonneg j), abs_of_nonneg (Nat.cast_nonneg i)])
  rw [meanDrift_def, ← integral_step_markovChainLaw_dirac i (fun a b ↦ (b : ℝ) - (a : ℝ)) hnorm]

/-! ### 3. Downward and two-sided uniform jump bounds -/

private lemma mem_Icc_sub_add_iff_abs_sub_le {d i j : ℕ} :
    j ∈ Finset.Icc (i - d) (i + d) ↔ |(i : ℤ) - (j : ℤ)| ≤ (d : ℤ) := by
  rw [Finset.mem_Icc, abs_le]; omega

/-- A transition kernel `κ` on `ℕ` is **downward uniformly bounded with bound `k`** if `κ i {j} = 0`
whenever `(i : ℤ) - (j : ℤ) > k`. -/
def IsDownwardUniformlyBoundedWith (κ : Kernel ℕ ℕ) (k : ℕ) : Prop :=
  ∀ i j : ℕ, (k : ℤ) < (i : ℤ) - (j : ℤ) → κ i {j} = 0

/-- Definitional unfolding of `IsDownwardUniformlyBoundedWith`. -/
theorem isDownwardUniformlyBoundedWith_def (κ : Kernel ℕ ℕ) (k : ℕ) :
    IsDownwardUniformlyBoundedWith κ k ↔
      ∀ i j : ℕ, (k : ℤ) < (i : ℤ) - (j : ℤ) → κ i {j} = 0 := Iff.rfl

@[simp, grind =] theorem isDownwardUniformlyBoundedWith_iff {κ : Kernel ℕ ℕ} {k : ℕ} :
    IsDownwardUniformlyBoundedWith κ k ↔
      ∀ i j : ℕ, (k : ℤ) < (i : ℤ) - (j : ℤ) → κ i {j} = 0 := Iff.rfl

/-- A transition kernel `κ` on `ℕ` is **downward uniformly bounded** if there exists `k : ℕ` for
which `IsDownwardUniformlyBoundedWith κ k` holds. -/
def IsDownwardUniformlyBounded (κ : Kernel ℕ ℕ) : Prop :=
  ∃ k : ℕ, IsDownwardUniformlyBoundedWith κ k

/-- Definitional unfolding of `IsDownwardUniformlyBounded`. -/
theorem isDownwardUniformlyBounded_def (κ : Kernel ℕ ℕ) :
    IsDownwardUniformlyBounded κ ↔ ∃ k : ℕ, IsDownwardUniformlyBoundedWith κ k := Iff.rfl

@[simp, grind =] theorem isDownwardUniformlyBounded_iff {κ : Kernel ℕ ℕ} :
    IsDownwardUniformlyBounded κ ↔ ∃ k : ℕ, IsDownwardUniformlyBoundedWith κ k := Iff.rfl

/-- A transition kernel `κ` on `ℕ` is **uniformly bounded with bound `d`** if `κ i {j} = 0`
whenever `|(i : ℤ) - (j : ℤ)| > d`. -/
def IsUniformlyBoundedWith (κ : Kernel ℕ ℕ) (d : ℕ) : Prop :=
  ∀ i j : ℕ, (d : ℤ) < |(i : ℤ) - (j : ℤ)| → κ i {j} = 0

/-- Definitional unfolding of `IsUniformlyBoundedWith`. -/
theorem isUniformlyBoundedWith_def (κ : Kernel ℕ ℕ) (d : ℕ) :
    IsUniformlyBoundedWith κ d ↔
      ∀ i j : ℕ, (d : ℤ) < |(i : ℤ) - (j : ℤ)| → κ i {j} = 0 := Iff.rfl

@[simp, grind =] theorem isUniformlyBoundedWith_iff {κ : Kernel ℕ ℕ} {d : ℕ} :
    IsUniformlyBoundedWith κ d ↔
      ∀ i j : ℕ, (d : ℤ) < |(i : ℤ) - (j : ℤ)| → κ i {j} = 0 := Iff.rfl

/-- A transition kernel `κ` on `ℕ` is **uniformly bounded** if there exists `d : ℕ` for which
`IsUniformlyBoundedWith κ d` holds. -/
def IsUniformlyBounded (κ : Kernel ℕ ℕ) : Prop :=
  ∃ d : ℕ, IsUniformlyBoundedWith κ d

/-- Definitional unfolding of `IsUniformlyBounded`. -/
theorem isUniformlyBounded_def (κ : Kernel ℕ ℕ) :
    IsUniformlyBounded κ ↔ ∃ d : ℕ, IsUniformlyBoundedWith κ d := Iff.rfl

@[simp, grind =] theorem isUniformlyBounded_iff {κ : Kernel ℕ ℕ} :
    IsUniformlyBounded κ ↔ ∃ d : ℕ, IsUniformlyBoundedWith κ d := Iff.rfl

/-- Two-sided uniform jump bound `d` implies downward uniform jump bound `d`. -/
theorem IsUniformlyBoundedWith.isDownwardUniformlyBoundedWith {κ : Kernel ℕ ℕ} {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) : IsDownwardUniformlyBoundedWith κ d :=
  fun i j hij ↦ h i j (hij.trans_le (le_abs_self _))

/-- Every uniformly bounded transition kernel on `ℕ` is downward uniformly bounded. -/
theorem IsUniformlyBounded.isDownwardUniformlyBounded {κ : Kernel ℕ ℕ}
    (h : IsUniformlyBounded κ) : IsDownwardUniformlyBounded κ :=
  let ⟨d, hd⟩ := h; ⟨d, hd.isDownwardUniformlyBoundedWith⟩

/-- If `κ` is uniformly bounded with bound `d`, transitions from `i` vanish outside the finite
interval `Finset.Icc (i - d) (i + d)`. -/
theorem IsUniformlyBoundedWith.apply_singleton_eq_zero_of_notMem_Icc {κ : Kernel ℕ ℕ} {d i j : ℕ}
    (h : IsUniformlyBoundedWith κ d) (hj : j ∉ Finset.Icc (i - d) (i + d)) : κ i {j} = 0 :=
  h i j (not_le.mp (mem_Icc_sub_add_iff_abs_sub_le.not.mp hj))

/-- Real-measure form of `IsUniformlyBoundedWith.apply_singleton_eq_zero_of_notMem_Icc`. -/
theorem IsUniformlyBoundedWith.real_singleton_eq_zero_of_notMem_Icc {κ : Kernel ℕ ℕ} {d i j : ℕ}
    (h : IsUniformlyBoundedWith κ d) (hj : j ∉ Finset.Icc (i - d) (i + d)) :
    (κ i).real {j} = 0 := by
  rw [measureReal_def, h.apply_singleton_eq_zero_of_notMem_Icc hj, ENNReal.toReal_zero]

/-- For a kernel uniformly bounded with bound `d`, every series `∑' j, (κ i).real {j} * g j` has
finite support and is therefore summable. -/
theorem IsUniformlyBoundedWith.summable_mul {κ : Kernel ℕ ℕ} {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) (g : ℕ → ℝ) (i : ℕ) :
    Summable (fun j : ℕ ↦ (κ i).real {j} * g j) :=
  summable_of_ne_finset_zero (s := Finset.Icc (i - d) (i + d)) fun j hj ↦ by
    rw [h.real_singleton_eq_zero_of_notMem_Icc hj, zero_mul]

/-- For a kernel uniformly bounded with bound `d`, the infinite sum `∑' j, (κ i).real {j} * g j`
reduces to the finite sum over `Finset.Icc (i - d) (i + d)`. -/
theorem IsUniformlyBoundedWith.tsum_mul_eq_sum_Icc {κ : Kernel ℕ ℕ} {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) (g : ℕ → ℝ) (i : ℕ) :
    (∑' j : ℕ, (κ i).real {j} * g j) =
      ∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * g j :=
  tsum_eq_sum fun j hj ↦ by rw [h.real_singleton_eq_zero_of_notMem_Icc hj, zero_mul]

/-- Every Markov kernel on `ℕ` uniformly bounded with bound `d` has finite extended mean drift at
every state. -/
theorem IsUniformlyBoundedWith.extMeanDrift_lt_top {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) (i : ℕ) :
    extMeanDrift κ i < ⊤ :=
  (extMeanDrift_lt_top_iff κ i).mpr (h.summable_mul (fun j : ℕ ↦ (j : ℝ)) i)

/-- Every uniformly bounded Markov kernel on `ℕ` has finite extended mean drift at every state. -/
theorem IsUniformlyBounded.extMeanDrift_lt_top {κ : Kernel ℕ ℕ} [IsMarkovKernel κ]
    (h : IsUniformlyBounded κ) (i : ℕ) :
    extMeanDrift κ i < ⊤ :=
  let ⟨_, hd⟩ := h
  hd.extMeanDrift_lt_top i

/-- Finite-window `Finset.Icc (i - d) (i + d)` formula for `meanDrift κ i` when `κ` has uniform
jump bound `d`. -/
theorem IsUniformlyBoundedWith.meanDrift_eq_sum_Icc {κ : Kernel ℕ ℕ} {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) (i : ℕ) :
    meanDrift κ i =
      ∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * ((j : ℝ) - (i : ℝ)) :=
  h.tsum_mul_eq_sum_Icc (fun j : ℕ ↦ (j : ℝ) - (i : ℝ)) i

/-- Uniform bound `|meanDrift κ i| ≤ d` for any Markov kernel `κ` with uniform jump bound `d`. -/
theorem IsUniformlyBoundedWith.abs_meanDrift_le {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) (i : ℕ) :
    |meanDrift κ i| ≤ d := by
  rw [h.meanDrift_eq_sum_Icc i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc (i - d) (i + d), |(κ i).real {j} * ((j : ℝ) - (i : ℝ))|
      ≤ ∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * (d : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have hji : |(i : ℤ) - (j : ℤ)| ≤ (d : ℤ) := mem_Icc_sub_add_iff_abs_sub_le.mp hj
        rw [abs_sub_comm]
        exact_mod_cast hji
    _ = (∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * 1) * (d : ℝ) := by
        simp only [mul_one, Finset.sum_mul]
    _ = (d : ℝ) := by
        rw [← h.tsum_mul_eq_sum_Icc (fun _ ↦ 1) i]
        simp only [mul_one, (summable_and_tsum_measureReal_singleton (κ i)).2, one_mul]

/-! ### 4. Second-moment drift -/

/-- The **second-moment drift** `σ_i = ∑' j, (κ i).real {j} * (j - i) ^ 2` of `κ` at `i : ℕ`. -/
noncomputable def secondMomentDrift (κ : Kernel ℕ ℕ) (i : ℕ) : ℝ :=
  ∑' j : ℕ, (κ i).real {j} * ((j : ℝ) - (i : ℝ)) ^ 2

/-- Definitional unfolding of `secondMomentDrift`. -/
theorem secondMomentDrift_def (κ : Kernel ℕ ℕ) (i : ℕ) :
    secondMomentDrift κ i = ∑' j : ℕ, (κ i).real {j} * ((j : ℝ) - (i : ℝ)) ^ 2 := by rfl

/-- The second-moment drift `secondMomentDrift κ i` is nonnegative for every `i : ℕ`. -/
theorem secondMomentDrift_nonneg (κ : Kernel ℕ ℕ) (i : ℕ) :
    0 ≤ secondMomentDrift κ i := by
  rw [secondMomentDrift_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)

/-- Finite-window `Finset.Icc (i - d) (i + d)` formula for `secondMomentDrift κ i` when `κ` has
uniform jump bound `d`. -/
theorem IsUniformlyBoundedWith.secondMomentDrift_eq_sum_Icc {κ : Kernel ℕ ℕ} {d : ℕ}
    (h : IsUniformlyBoundedWith κ d) (i : ℕ) :
    secondMomentDrift κ i =
      ∑ j ∈ Finset.Icc (i - d) (i + d), (κ i).real {j} * ((j : ℝ) - (i : ℝ)) ^ 2 := by
  rw [secondMomentDrift_def]
  exact h.tsum_mul_eq_sum_Icc (fun j : ℕ ↦ ((j : ℝ) - (i : ℝ)) ^ 2) i

/-- **Path-law expectation identity for the second-moment drift.** For a Markov kernel `κ` on `ℕ`
with uniform jump bound `d`, `secondMomentDrift κ i` equals `∫ ω, (ω 1 - ω 0) ^ 2` under the
canonical Markov chain path law started at `i`. -/
theorem IsUniformlyBoundedWith.secondMomentDrift_eq_integral_markovChainLaw
    {κ : Kernel ℕ ℕ} [IsMarkovKernel κ] {d : ℕ} (h : IsUniformlyBoundedWith κ d) (i : ℕ) :
    secondMomentDrift κ i = ∫ ω, ((ω 1 : ℝ) - (ω 0 : ℝ)) ^ 2
      ∂markovChainLaw (Measure.dirac i) κ := by
  have hs := h.summable_mul (fun j : ℕ ↦ ‖((j : ℝ) - (i : ℝ)) ^ 2‖) i
  rw [secondMomentDrift_def,
    ← integral_step_markovChainLaw_dirac i (fun a b ↦ ((b : ℝ) - (a : ℝ)) ^ 2) hs]

/-! ### 5. Local squared-drift oscillation and local error maximum -/

private lemma mem_Icc_of_abs_sub_le {d i k : ℕ} (hk : |(k : ℤ) - (i : ℤ)| ≤ (d : ℤ)) :
    k ∈ Finset.Icc (i - d) (i + d) := by
  rw [Finset.mem_Icc]
  rw [abs_le] at hk
  omega

/-- **Local squared-drift oscillation** `δ_i = max_{|k - i| ≤ d} |γ k ^ 2 - γ i ^ 2|` of a drift
sequence `γ : ℕ → ℝ` over the window `Finset.Icc (i - d) (i + d)`. -/
noncomputable def driftSqOscillation (γ : ℕ → ℝ) (d i : ℕ) : ℝ :=
  (Finset.Icc (i - d) (i + d)).sup'
    ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le i d, Nat.le_add_right i d⟩⟩
    (fun k ↦ |γ k ^ 2 - γ i ^ 2|)

/-- Definitional unfolding of `driftSqOscillation`. -/
theorem driftSqOscillation_def (γ : ℕ → ℝ) (d i : ℕ) :
    driftSqOscillation γ d i =
      (Finset.Icc (i - d) (i + d)).sup'
        ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le i d, Nat.le_add_right i d⟩⟩
        (fun k ↦ |γ k ^ 2 - γ i ^ 2|) := by rfl

/-- Nonnegativity of `driftSqOscillation`. -/
theorem driftSqOscillation_nonneg (γ : ℕ → ℝ) (d i : ℕ) :
    0 ≤ driftSqOscillation γ d i := by
  rw [driftSqOscillation_def]
  exact (abs_nonneg (γ i ^ 2 - γ i ^ 2)).trans
    (Finset.le_sup' (fun k ↦ |γ k ^ 2 - γ i ^ 2|)
      (Finset.mem_Icc.mpr ⟨Nat.sub_le i d, Nat.le_add_right i d⟩))

/-- Pointwise bound `|γ k ^ 2 - γ i ^ 2| ≤ driftSqOscillation γ d i` whenever
`|(k : ℤ) - (i : ℤ)| ≤ d`. -/
theorem abs_sq_sub_sq_le_driftSqOscillation (γ : ℕ → ℝ) {d i k : ℕ}
    (hk : |(k : ℤ) - (i : ℤ)| ≤ (d : ℤ)) :
    |γ k ^ 2 - γ i ^ 2| ≤ driftSqOscillation γ d i := by
  rw [driftSqOscillation_def]
  exact Finset.le_sup' (fun m ↦ |γ m ^ 2 - γ i ^ 2|) (mem_Icc_of_abs_sub_le hk)

@[simp, grind =]
theorem driftSqOscillation_le_iff {γ : ℕ → ℝ} {d i : ℕ} {c : ℝ} :
    driftSqOscillation γ d i ≤ c ↔
      ∀ k ∈ Finset.Icc (i - d) (i + d), |γ k ^ 2 - γ i ^ 2| ≤ c := by
  rw [driftSqOscillation_def]
  exact Finset.sup'_le_iff _ _

/-- **Local maximum absolute value** `max_{|k - i| ≤ d} |ε k|` of a sequence `ε : ℕ → ℝ` over the
window `Finset.Icc (i - d) (i + d)`. -/
noncomputable def localMaxAbs (ε : ℕ → ℝ) (d i : ℕ) : ℝ :=
  (Finset.Icc (i - d) (i + d)).sup'
    ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le i d, Nat.le_add_right i d⟩⟩
    (fun k ↦ |ε k|)

/-- Definitional unfolding of `localMaxAbs`. -/
theorem localMaxAbs_def (ε : ℕ → ℝ) (d i : ℕ) :
    localMaxAbs ε d i =
      (Finset.Icc (i - d) (i + d)).sup'
        ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le i d, Nat.le_add_right i d⟩⟩
        (fun k ↦ |ε k|) := by rfl

/-- Nonnegativity of `localMaxAbs`. -/
theorem localMaxAbs_nonneg (ε : ℕ → ℝ) (d i : ℕ) :
    0 ≤ localMaxAbs ε d i := by
  rw [localMaxAbs_def]
  exact (abs_nonneg (ε i)).trans
    (Finset.le_sup' (fun k ↦ |ε k|)
      (Finset.mem_Icc.mpr ⟨Nat.sub_le i d, Nat.le_add_right i d⟩))

/-- Pointwise bound `|ε k| ≤ localMaxAbs ε d i` whenever `|(k : ℤ) - (i : ℤ)| ≤ d`. -/
theorem abs_le_localMaxAbs (ε : ℕ → ℝ) {d i k : ℕ}
    (hk : |(k : ℤ) - (i : ℤ)| ≤ (d : ℤ)) :
    |ε k| ≤ localMaxAbs ε d i := by
  rw [localMaxAbs_def]
  exact Finset.le_sup' (fun m ↦ |ε m|) (mem_Icc_of_abs_sub_le hk)

@[simp, grind =]
theorem localMaxAbs_le_iff {ε : ℕ → ℝ} {d i : ℕ} {c : ℝ} :
    localMaxAbs ε d i ≤ c ↔
      ∀ k ∈ Finset.Icc (i - d) (i + d), |ε k| ≤ c := by
  rw [localMaxAbs_def]
  exact Finset.sup'_le_iff _ _

end Papers.arxiv_2510_03937
