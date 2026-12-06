module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Leblanc, Pascal Germain, "A
   Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes",
   arXiv:2510.25569, https://arxiv.org/abs/2510.25569. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stochastic-to-Deterministic (S2D) PAC-Bayes Bounds

This module defines the risk functionals, conditional risks, partition problem, and majority-vote
carriers used throughout the formalization of Benjamin Leblanc and Pascal Germain, *"A Framework
for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes"*
(`arXiv:2510.25569`, Sections 2–4).

## Main definitions

* `deterministicRisk`, `empiricalRisk`: deterministic true risk `L_D(h)` and empirical risk
  `L_S(h)`, reusing `Cslib.MachineLearning.trueRisk` and `Cslib.MachineLearning.empiricalRisk`.
* `stochasticRisk`, `pointwiseStochasticRisk`: expected risk `𝔼_{h' ∼ Q} L_D(h')` and pointwise
  expected loss `𝔼_{h' ∼ Q} ℓ(h', z)`.
* `IsDeterministicBound`, `IsStochasticBound`, `IsS2DBound`: formal predicates for deterministic,
  stochastic, and Stochastic-to-Deterministic (S2D) bounds (`main.tex:266-282`).
* `correctCondRisk`, `errorCondRisk`: conditional stochastic risks `b_D^Q(h)` and `c_D^Q(h)`
  conditioned on `ℓ(h, z) = 0` and `ℓ(h, z) = 1` (`main.tex:287-290`).
* `condIndices`, `condCount`, `condEmpiricalRisk`, `empiricalCorrectCondRisk`,
  `empiricalErrorCondRisk`: conditional sample subsets `S_{(h, a)}`, cardinalities `m_{(h, a)}`,
  and empirical conditional risks (`main.tex:319-321`).
* `partitionDiff`, `IsOptimalPartition`, `partitionMaxSum`: the two-way number partition problem
  (`main.tex:412-418`) and its equivalence with minimum half-exceeding subset sums and signed sums.
* `categoricalMeasure`, `errorWeight`, `categoricalVoteLoss`, `dirichletVoteLoss`,
  `binaryGaussianLoss`, `gaussianPhi`, `hardMax`, `multiclassStrictLoss`,
  `multiclassNonStrictLoss`, `multiGaussianMean`, `multiGaussianCov`, `multivariateCdfAtZero`:
  majority-vote distributions and losses for Categorical, Dirichlet, and Gaussian posteriors
  (`main.tex:376-544`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_25569

section RiskDefinitions

variable {H Z : Type*}

/-- Deterministic risk `L_D(h) = 𝔼_{z ∼ D}[ℓ(h, z)]` (`main.tex:257`), reusing
`Cslib.MachineLearning.trueRisk`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev deterministicRisk [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (h : H) : ℝ :=
  Cslib.MachineLearning.trueRisk ℓ D h

/-- Integral formula for `deterministicRisk`. -/
theorem deterministicRisk_eq_integral [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (h : H) :
    deterministicRisk ℓ D h = ∫ z, ℓ h z ∂D :=
  Cslib.MachineLearning.trueRisk_def ℓ D h

/-- Empirical risk `L_S(h) = (1 / m) ∑_{j=1}^m ℓ(h, S_j)` (`main.tex:257`), reusing
`Cslib.MachineLearning.empiricalRisk`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev empiricalRisk (ℓ : H → Z → ℝ) {m : ℕ} (S : Fin m → Z) (h : H) : ℝ :=
  Cslib.MachineLearning.empiricalRisk ℓ S h

/-- Average-sum formula for `empiricalRisk`. -/
theorem empiricalRisk_eq_sum_div (ℓ : H → Z → ℝ) {m : ℕ} (S : Fin m → Z) (h : H) :
    empiricalRisk ℓ S h = (∑ i : Fin m, ℓ h (S i)) / m :=
  Cslib.MachineLearning.empiricalRisk_eq_sum_div ℓ S h

/-- Pointwise stochastic risk `𝔼_{h' ∼ Q}[ℓ(h', z)]` at an example `z`. -/
@[nolint defsWithUnderscore]
noncomputable def pointwiseStochasticRisk [MeasurableSpace H] (ℓ : H → Z → ℝ)
    (Q : Measure H) (z : Z) : ℝ :=
  ∫ h', ℓ h' z ∂Q

/-- Integral formula for `pointwiseStochasticRisk`. -/
theorem pointwiseStochasticRisk_eq_integral [MeasurableSpace H] (ℓ : H → Z → ℝ)
    (Q : Measure H) (z : Z) :
    pointwiseStochasticRisk ℓ Q z = ∫ h', ℓ h' z ∂Q := by
  rw [pointwiseStochasticRisk]

/-- Stochastic risk `𝔼_{h' ∼ Q}[L_D(h')]` (`main.tex:261`). -/
@[nolint defsWithUnderscore]
noncomputable def stochasticRisk [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) : ℝ :=
  ∫ h', deterministicRisk ℓ D h' ∂Q

/-- Integral formula for `stochasticRisk`. -/
theorem stochasticRisk_eq_integral [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) :
    stochasticRisk ℓ D Q = ∫ h', deterministicRisk ℓ D h' ∂Q := by
  rw [stochasticRisk]

/-- Definition (Deterministic bound, `main.tex:266-268`): an upper bound on `L_D(h)` for a
specific hypothesis `h`. -/
@[nolint defsWithUnderscore]
def IsDeterministicBound [MeasurableSpace Z] (ℓ : H → Z → ℝ) (D : Measure Z)
    (h : H) (B : ℝ) : Prop :=
  deterministicRisk ℓ D h ≤ B

/-- Characterization of `IsDeterministicBound`. -/
theorem isDeterministicBound_iff [MeasurableSpace Z] (ℓ : H → Z → ℝ) (D : Measure Z)
    (h : H) (B : ℝ) :
    IsDeterministicBound ℓ D h B ↔ deterministicRisk ℓ D h ≤ B := by
  rfl

/-- Definition (Stochastic bound, `main.tex:266-270`): an upper bound on `𝔼_{h' ∼ Q} L_D(h')`. -/
@[nolint defsWithUnderscore]
def IsStochasticBound [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (B : ℝ) : Prop :=
  stochasticRisk ℓ D Q ≤ B

/-- Characterization of `IsStochasticBound`. -/
theorem isStochasticBound_iff [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (B : ℝ) :
    IsStochasticBound ℓ D Q B ↔ stochasticRisk ℓ D Q ≤ B := by
  rfl

/-- Definition (Stochastic-to-Deterministic bound, `main.tex:277-282`): an upper bound on
`L_D(h)` expressed as a function `f` of the stochastic risk `𝔼_{h' ∼ Q} L_D(h')`. -/
@[nolint defsWithUnderscore]
def IsS2DBound [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (h : H) (f : ℝ → ℝ) : Prop :=
  deterministicRisk ℓ D h ≤ f (stochasticRisk ℓ D Q)

/-- Characterization of `IsS2DBound`. -/
theorem isS2DBound_iff [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (h : H) (f : ℝ → ℝ) :
    IsS2DBound ℓ D Q h f ↔ deterministicRisk ℓ D h ≤ f (stochasticRisk ℓ D Q) := by
  rfl

/-- The event `{z | ℓ(h, z) = 0}` where hypothesis `h` makes a correct prediction. -/
@[nolint defsWithUnderscore]
def correctSet (ℓ : H → Z → ℝ) (h : H) : Set Z :=
  {z | ℓ h z = 0}

/-- Membership characterization of `correctSet`. -/
theorem mem_correctSet_iff {ℓ : H → Z → ℝ} {h : H} {z : Z} :
    z ∈ correctSet ℓ h ↔ ℓ h z = 0 := by
  rfl

/-- The event `{z | ℓ(h, z) = 1}` where hypothesis `h` makes an error. -/
@[nolint defsWithUnderscore]
def errorSet (ℓ : H → Z → ℝ) (h : H) : Set Z :=
  {z | ℓ h z = 1}

/-- Membership characterization of `errorSet`. -/
theorem mem_errorSet_iff {ℓ : H → Z → ℝ} {h : H} {z : Z} :
    z ∈ errorSet ℓ h ↔ ℓ h z = 1 := by
  rfl

/-- Conditional stochastic risk on correct predictions of `h` (`main.tex:288`):
`b_D^Q(h) = 𝔼_{z ∼ D}[𝔼_{h' ∼ Q} ℓ(h', z) | ℓ(h, z) = 0]`. -/
@[nolint defsWithUnderscore]
noncomputable def correctCondRisk [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (h : H) : ℝ :=
  ∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|correctSet ℓ h])

/-- Integral formula for `correctCondRisk`. -/
theorem correctCondRisk_eq_integral [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (h : H) :
    correctCondRisk ℓ D Q h = ∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|correctSet ℓ h]) := by
  rw [correctCondRisk]

/-- Conditional stochastic risk on incorrect predictions of `h` (`main.tex:289`):
`c_D^Q(h) = 𝔼_{z ∼ D}[𝔼_{h' ∼ Q} ℓ(h', z) | ℓ(h, z) = 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def errorCondRisk [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (h : H) : ℝ :=
  ∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|errorSet ℓ h])

/-- Integral formula for `errorCondRisk`. -/
theorem errorCondRisk_eq_integral [MeasurableSpace H] [MeasurableSpace Z] (ℓ : H → Z → ℝ)
    (D : Measure Z) (Q : Measure H) (h : H) :
    errorCondRisk ℓ D Q h = ∫ z, pointwiseStochasticRisk ℓ Q z ∂(D[|errorSet ℓ h]) := by
  rw [errorCondRisk]

/-- Indices of examples in a sample `S : Fin m → Z` belonging to an event `A`. -/
@[nolint defsWithUnderscore]
noncomputable def condIndices {m : ℕ} (A : Set Z) (S : Fin m → Z) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun j => S j ∈ A)

/-- Membership in `condIndices A S`. -/
theorem mem_condIndices_iff {m : ℕ} {A : Set Z} {S : Fin m → Z} {j : Fin m} :
    j ∈ condIndices A S ↔ S j ∈ A := by
  classical simp [condIndices]

/-- Cardinality `m_A(S) = |{j | S_j ∈ A}|` of examples in `S` landing in `A` (`main.tex:321`). -/
@[nolint defsWithUnderscore]
noncomputable def condCount {m : ℕ} (A : Set Z) (S : Fin m → Z) : ℕ :=
  (condIndices A S).card

/-- Cardinality formula for `condCount`. -/
theorem condCount_eq_card {m : ℕ} (A : Set Z) (S : Fin m → Z) :
    condCount A S = (condIndices A S).card := by
  rw [condCount]

/-- Empirical risk of `h'` restricted to the conditional subsample `S_A` (`main.tex:319-321`).
Takes the totalized value `0` when `condCount A S = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def condEmpiricalRisk (ℓ : H → Z → ℝ) {m : ℕ} (A : Set Z)
    (S : Fin m → Z) (h' : H) : ℝ :=
  (∑ j ∈ condIndices A S, ℓ h' (S j)) / condCount A S

/-- Formula for `condEmpiricalRisk` as a restricted sample average. -/
theorem condEmpiricalRisk_eq_sum_div (ℓ : H → Z → ℝ) {m : ℕ} (A : Set Z)
    (S : Fin m → Z) (h' : H) :
    condEmpiricalRisk ℓ A S h' = (∑ j ∈ condIndices A S, ℓ h' (S j)) / condCount A S := by
  rw [condEmpiricalRisk]

/-- Empirical conditional stochastic risk on correct predictions of `h` (`main.tex:319`):
`b̂_S^Q(h) = 𝔼_{h' ∼ Q} L_{S_{(h,0)}}(h')`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalCorrectCondRisk [MeasurableSpace H] (ℓ : H → Z → ℝ) {m : ℕ}
    (S : Fin m → Z) (Q : Measure H) (h : H) : ℝ :=
  ∫ h', condEmpiricalRisk ℓ (correctSet ℓ h) S h' ∂Q

/-- Integral formula for `empiricalCorrectCondRisk`. -/
theorem empiricalCorrectCondRisk_eq_integral [MeasurableSpace H] (ℓ : H → Z → ℝ) {m : ℕ}
    (S : Fin m → Z) (Q : Measure H) (h : H) :
    empiricalCorrectCondRisk ℓ S Q h =
      ∫ h', condEmpiricalRisk ℓ (correctSet ℓ h) S h' ∂Q := by
  rw [empiricalCorrectCondRisk]

/-- Empirical conditional stochastic risk on incorrect predictions of `h` (`main.tex:319`):
`ĉ_S^Q(h) = 𝔼_{h' ∼ Q} L_{S_{(h,1)}}(h')`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalErrorCondRisk [MeasurableSpace H] (ℓ : H → Z → ℝ) {m : ℕ}
    (S : Fin m → Z) (Q : Measure H) (h : H) : ℝ :=
  ∫ h', condEmpiricalRisk ℓ (errorSet ℓ h) S h' ∂Q

/-- Integral formula for `empiricalErrorCondRisk`. -/
theorem empiricalErrorCondRisk_eq_integral [MeasurableSpace H] (ℓ : H → Z → ℝ) {m : ℕ}
    (S : Fin m → Z) (Q : Measure H) (h : H) :
    empiricalErrorCondRisk ℓ S Q h =
      ∫ h', condEmpiricalRisk ℓ (errorSet ℓ h) S h' ∂Q := by
  rw [empiricalErrorCondRisk]

/-- For a binary `{0, 1}` loss, `correctSet ℓ h` is the complement of `errorSet ℓ h`. -/
theorem correctSet_eq_compl_errorSet {ℓ : H → Z → ℝ} {h : H}
    (h01 : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1) :
    correctSet ℓ h = (errorSet ℓ h)ᶜ := by
  ext z
  simp only [correctSet, errorSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
  rcases h01 z with hz | hz <;> simp [hz]

/-- For a binary `{0, 1}` loss, `errorSet ℓ h` is the complement of `correctSet ℓ h`. -/
theorem errorSet_eq_compl_correctSet {ℓ : H → Z → ℝ} {h : H}
    (h01 : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1) :
    errorSet ℓ h = (correctSet ℓ h)ᶜ := by
  rw [correctSet_eq_compl_errorSet h01, compl_compl]

/-- Measurability of `correctSet ℓ h` when `ℓ h` is measurable. -/
@[measurability]
theorem measurableSet_correctSet [MeasurableSpace Z] {ℓ : H → Z → ℝ} {h : H}
    (hm : Measurable (ℓ h)) : MeasurableSet (correctSet ℓ h) :=
  hm (measurableSet_singleton 0)

/-- Measurability of `errorSet ℓ h` when `ℓ h` is measurable. -/
@[measurability]
theorem measurableSet_errorSet [MeasurableSpace Z] {ℓ : H → Z → ℝ} {h : H}
    (hm : Measurable (ℓ h)) : MeasurableSet (errorSet ℓ h) :=
  hm (measurableSet_singleton 1)

/-- For a binary `{0, 1}` loss, `deterministicRisk ℓ D h` equals `D.real (errorSet ℓ h)`. -/
theorem deterministicRisk_eq_measureReal_errorSet [MeasurableSpace Z] {ℓ : H → Z → ℝ}
    {D : Measure Z} {h : H} (hm : Measurable (ℓ h))
    (h01 : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1) :
    deterministicRisk ℓ D h = D.real (errorSet ℓ h) := by
  rw [deterministicRisk, Cslib.MachineLearning.trueRisk_def]
  have hind : ℓ h = (errorSet ℓ h).indicator (fun _ => (1 : ℝ)) := by
    ext z
    rcases h01 z with hz | hz <;> simp [errorSet, Set.indicator, hz]
  rw [hind, integral_indicator_const _ (measurableSet_errorSet hm), smul_eq_mul, mul_one]

/-- On a `[0, 1]`-valued loss, `condEmpiricalRisk` lies in `[0, 1]`. -/
theorem condEmpiricalRisk_mem_Icc {ℓ : H → Z → ℝ} {m : ℕ} (A : Set Z) (S : Fin m → Z)
    {h' : H} (hℓ01 : ∀ z, ℓ h' z ∈ Set.Icc (0 : ℝ) 1) :
    condEmpiricalRisk ℓ A S h' ∈ Set.Icc (0 : ℝ) 1 := by
  rw [condEmpiricalRisk]
  rcases Nat.eq_zero_or_pos (condCount A S) with hc | hc
  · simp [hc]
  · have hcR : (0 : ℝ) < condCount A S := Nat.cast_pos.2 hc
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (hℓ01 (S j)).1) hcR.le, ?_⟩
    rw [div_le_one hcR]
    calc ∑ j ∈ condIndices A S, ℓ h' (S j)
        ≤ ∑ _j ∈ condIndices A S, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hℓ01 (S j)).2
      _ = condCount A S := by simp [condCount]

/-- Pointwise stochastic risk is measurable when `ℓ` is jointly measurable and `[0, 1]`-valued. -/
@[fun_prop]
theorem measurable_pointwiseStochasticRisk [MeasurableSpace H] [MeasurableSpace Z]
    {ℓ : H → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Set.Icc (0 : ℝ) 1) (Q : Measure H) [IsProbabilityMeasure Q] :
    Measurable (pointwiseStochasticRisk ℓ Q) := by
  have hfun : pointwiseStochasticRisk ℓ Q =
      fun z => (∫⁻ h', ENNReal.ofReal (ℓ h' z) ∂Q).toReal := by
    ext z
    rw [pointwiseStochasticRisk]
    refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun h' => (hℓ01 h' z).1) ?_
    exact (hℓ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [hfun]
  exact ((hℓ.comp measurable_swap).ennreal_ofReal.lintegral_prod_right).ennreal_toReal

/-- Pointwise stochastic risk of a `[0, 1]`-valued loss lies in `[0, 1]`. -/
theorem pointwiseStochasticRisk_mem_Icc [MeasurableSpace H] {ℓ : H → Z → ℝ}
    (hℓ01 : ∀ h' z, ℓ h' z ∈ Set.Icc (0 : ℝ) 1) (Q : Measure H) [IsProbabilityMeasure Q]
    {z : Z} (hm : Measurable fun h' => ℓ h' z) :
    pointwiseStochasticRisk ℓ Q z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pointwiseStochasticRisk]
  refine ⟨integral_nonneg fun h' => (hℓ01 h' z).1, ?_⟩
  have hi : Integrable (fun h' => ℓ h' z) Q :=
    Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun h' => hℓ01 h' z)
  calc ∫ h', ℓ h' z ∂Q ≤ ∫ _h', (1 : ℝ) ∂Q :=
        integral_mono hi (integrable_const 1) fun h' => (hℓ01 h' z).2
    _ = 1 := by simp

end RiskDefinitions

section PartitionProblem

/-! ### The Partition Problem (`main.tex:412-418`) -/

/-- Absolute weight discrepancy `|∑_{i ∈ s} p_i - ∑_{i ∉ s} p_i|` of a two-way partition
`(s, sᶜ)` of `Fin n`. -/
@[nolint defsWithUnderscore]
def partitionDiff {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  |∑ i ∈ s, p i - ∑ i ∈ sᶜ, p i|

/-- Explicit absolute-difference formula for `partitionDiff`. -/
theorem partitionDiff_eq_abs {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) :
    partitionDiff p s = |∑ i ∈ s, p i - ∑ i ∈ sᶜ, p i| := by
  rw [partitionDiff]

/-- Definition (The Partition Problem, `main.tex:412-418`): a subset `s ⊆ Fin n` (defining the
two-way partition `(s, sᶜ)`) is an optimal solution to the partition problem for `p` if it
minimizes `|∑_{i ∈ s} p_i - ∑_{i ∈ sᶜ} p_i|` over all partitions. -/
@[nolint defsWithUnderscore]
def IsOptimalPartition {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) : Prop :=
  ∀ t : Finset (Fin n), partitionDiff p s ≤ partitionDiff p t

/-- Characterization of `IsOptimalPartition`. -/
theorem isOptimalPartition_iff {n : ℕ} {p : Fin n → ℝ} {s : Finset (Fin n)} :
    IsOptimalPartition p s ↔ ∀ t : Finset (Fin n), partitionDiff p s ≤ partitionDiff p t := by
  rfl

/-- Almost-everywhere membership under a conditional measure `D[|E]` for a measurable event `E`. -/
theorem ae_cond_of_forall_mem {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {E : Set Z} (hEm : MeasurableSet E) {P : Z → Prop} (hP : ∀ z ∈ E, P z) :
    ∀ᵐ z ∂(D[|E]), P z := by
  rw [ae_iff, ProbabilityTheory.cond, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' hEm]
  have hemp : {z | ¬ P z} ∩ E = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun h hE => h (hP z hE)
  rw [hemp, measure_empty, mul_zero]

/-- An event holding `D`-a.e. also holds `D[|E]`-a.e. -/
theorem ae_cond_of_ae {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    {E : Set Z} {P : Z → Prop} (hP : ∀ᵐ z ∂D, P z) :
    ∀ᵐ z ∂(D[|E]), P z := by
  rw [ae_iff] at hP ⊢
  rw [ProbabilityTheory.cond, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hzero : D.restrict E {z | ¬ P z} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hP.le) zero_le
  rw [hzero, mul_zero]

/-- The larger part sum `max(∑_{i ∈ s} p_i, ∑_{i ∈ sᶜ} p_i)` of a partition `(s, sᶜ)`. -/
@[nolint defsWithUnderscore]
def partitionMaxSum {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  max (∑ i ∈ s, p i) (∑ i ∈ sᶜ, p i)

/-- Explicit maximum formula for `partitionMaxSum`. -/
theorem partitionMaxSum_eq_max {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) :
    partitionMaxSum p s = max (∑ i ∈ s, p i) (∑ i ∈ sᶜ, p i) := by
  rw [partitionMaxSum]

/-- Every finite weight vector `p : Fin n → ℝ` admits an optimal two-way partition. -/
theorem exists_isOptimalPartition {n : ℕ} (p : Fin n → ℝ) :
    ∃ s : Finset (Fin n), IsOptimalPartition p s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ (partitionDiff p) Finset.univ_nonempty
  exact ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- Exact relation between the larger part sum and the partition discrepancy:
`max(∑_{i ∈ s} p_i, ∑_{i ∈ sᶜ} p_i) = (∑_i p_i + partitionDiff p s) / 2`. -/
theorem partitionMaxSum_eq_half_add_diff {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) :
    partitionMaxSum p s = ((∑ i : Fin n, p i) + partitionDiff p s) / 2 := by
  have hsum : ∑ i ∈ s, p i + ∑ i ∈ sᶜ, p i = ∑ i : Fin n, p i := Finset.sum_add_sum_compl s p
  rw [partitionMaxSum, partitionDiff, ← hsum, max_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · push Not at h
    rw [abs_of_pos (sub_pos.mpr h)]
    ring

/-- The larger part sum is at least half the total weight. -/
theorem half_sum_le_partitionMaxSum {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ i : Fin n, p i) / 2 ≤ partitionMaxSum p s := by
  rw [partitionMaxSum_eq_half_add_diff]
  have h0 : 0 ≤ partitionDiff p s := abs_nonneg _
  linarith

/-- Any subset whose weight sum is at least half the total weight is bounded below by the
larger part sum of any optimal partition (`main.tex:953, 987`). -/
theorem partitionMaxSum_le_sum_of_half_le {n : ℕ} {p : Fin n → ℝ} {s : Finset (Fin n)}
    (hs : IsOptimalPartition p s) {t : Finset (Fin n)}
    (ht : (∑ i : Fin n, p i) / 2 ≤ ∑ i ∈ t, p i) :
    partitionMaxSum p s ≤ ∑ i ∈ t, p i := by
  have hsum : ∑ i ∈ t, p i + ∑ i ∈ tᶜ, p i = ∑ i : Fin n, p i := Finset.sum_add_sum_compl t p
  have htc : ∑ i ∈ tᶜ, p i ≤ ∑ i ∈ t, p i := by linarith
  have hmax : partitionMaxSum p t = ∑ i ∈ t, p i := max_eq_left htc
  rw [← hmax, partitionMaxSum_eq_half_add_diff, partitionMaxSum_eq_half_add_diff]
  linarith [hs t]

/-- For any sign vector `v : Fin n → ℝ` taking values in `{-1, 1}`, the partition discrepancy
of an optimal partition bounds `|∑_i p_i v_i|` from below (`main.tex:1036`). -/
theorem partitionDiff_le_abs_sum_mul_sign {n : ℕ} {p : Fin n → ℝ} {s : Finset (Fin n)}
    (hs : IsOptimalPartition p s) {v : Fin n → ℝ} (hv : ∀ i, v i = 1 ∨ v i = -1) :
    partitionDiff p s ≤ |∑ i : Fin n, p i * v i| := by
  classical
  let t : Finset (Fin n) := Finset.univ.filter (fun i => v i = 1)
  have hdot : ∑ i : Fin n, p i * v i = ∑ i ∈ t, p i - ∑ i ∈ tᶜ, p i := by
    rw [← Finset.sum_add_sum_compl t (fun i => p i * v i), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : v i = 1 := (Finset.mem_filter.mp hi).2
      rw [h1, mul_one]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : v i ≠ 1 := by
        simpa [t] using Finset.mem_compl.mp hi
      have hneg : v i = -1 := (hv i).resolve_left hne
      rw [hneg, mul_neg_one]
  rw [hdot]
  exact hs t

end PartitionProblem

section MajorityVoteCarriers

/-! ### Majority-Vote Distributions, Losses, and Special Functions (Section 4) -/

/-- The `i`-th standard basis one-hot vector in `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def oneHot {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

/-- Coordinate evaluation of `oneHot i`. -/
theorem oneHot_apply {n : ℕ} (i j : Fin n) :
    oneHot i j = if j = i then 1 else 0 := by
  simp [oneHot, EuclideanSpace.single, PiLp.single_apply]

/-- The `L¹`-norm `‖w‖₁ = ∑_{i=1}^n |w_i|` on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def l1Norm {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |w i|

/-- Sum formula for `l1Norm`. -/
theorem l1Norm_eq_sum {n : ℕ} (w : Fin n → ℝ) :
    l1Norm w = ∑ i : Fin n, |w i| := by
  rw [l1Norm]

/-- For nonnegative weights `p`, `l1Norm p` equals `∑_i p_i`. -/
theorem l1Norm_eq_sum_of_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    l1Norm p = ∑ i : Fin n, p i := by
  simp only [l1Norm]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hp i)

/-- The Categorical distribution `C(p)` supported on the one-hot vectors `oneHot i` in
`EuclideanSpace ℝ (Fin n)` with weights `p` (`main.tex:378-380`). -/
@[nolint defsWithUnderscore]
noncomputable def categoricalMeasure {n : ℕ} (p : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac (oneHot i)

/-- `categoricalMeasure p` is a probability measure whenever `p` lies on the probability simplex. -/
theorem isProbabilityMeasure_categoricalMeasure {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin n, p i = 1) :
    IsProbabilityMeasure (categoricalMeasure p) := by
  refine ⟨?_⟩
  rw [categoricalMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hsum, ENNReal.ofReal_one]

/-- Integration against `categoricalMeasure p` equals the `p`-weighted finite sum over
`oneHot i`. -/
theorem integral_categoricalMeasure {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ w, g w ∂categoricalMeasure p = ∑ i : Fin n, p i * g (oneHot i) := by
  have hint : ∀ i : Fin n, Integrable g (ENNReal.ofReal (p i) • Measure.dirac (oneHot i)) :=
    fun i => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [categoricalMeasure, Measure.sum_fintype]
  have hsum : ∀ s : Finset (Fin n),
      Integrable g (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (oneHot i)) ∧
      ∫ w, g w ∂(∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (oneHot i)) =
        ∑ i ∈ s, p i * g (oneHot i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(hint a).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hint a) ih.1,
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp a), smul_eq_mul, ih.2]
  exact (hsum Finset.univ).2

/-- Total weight `p_F(x, y) = ∑_{i=1}^n p_i 𝟙{f_i(x) ≠ y}` assigned to erring base classifiers
(`main.tex:401, 450`). -/
@[nolint defsWithUnderscore]
noncomputable def errorWeight {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (p : Fin n → ℝ) (z : X × Y) : ℝ := by
  classical exact ∑ i : Fin n, p i * if f i z.1 ≠ z.2 then 1 else 0

/-- Error-weight expression as a restricted sum over erring base classifiers. -/
theorem errorWeight_eq_sum {X Y : Type*} {n : ℕ} [DecidableEq Y] (f : Fin n → X → Y)
    (p : Fin n → ℝ) (z : X × Y) :
    errorWeight f p z = ∑ i : Fin n, p i * if f i z.1 ≠ z.2 then 1 else 0 := by
  classical
  simp only [errorWeight]
  congr!

/-- Majority-vote loss for the Categorical assumption (`main.tex:382`):
`ℓ(h_w(x), y) = 𝟙{∑_i w_i 𝟙{f_i(x) ≠ y} ≥ 1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def categoricalVoteLoss {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Y) : ℝ := by
  classical exact if (1 / 2 : ℝ) ≤ errorWeight f (fun i => w i) z then 1 else 0

/-- Evaluation of `categoricalVoteLoss` at `w` and `z`. -/
theorem categoricalVoteLoss_eq_ite {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Y) :
    categoricalVoteLoss f w z =
      if (1 / 2 : ℝ) ≤ errorWeight f (fun i => w i) z then 1 else 0 := by
  classical simp [categoricalVoteLoss]

/-- Repaired majority-vote loss for unnormalized Dirichlet weights (`main.tex:439` repaired with
factor `1/2`): `ℓ(h_w(x), y) = 𝟙{∑_i w_i 𝟙{f_i(x) ≠ y} ≥ ‖w‖₁ / 2}`. On the unit simplex
`‖w‖₁ = 1`, this coincides with `categoricalVoteLoss`. -/
@[nolint defsWithUnderscore]
noncomputable def dirichletVoteLoss {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Y) : ℝ := by
  classical
  exact if l1Norm (fun i => w i) / 2 ≤ errorWeight f (fun i => w i) z then 1 else 0

/-- Evaluation of `dirichletVoteLoss` at `w` and `z`. -/
theorem dirichletVoteLoss_eq_ite {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Y) :
    dirichletVoteLoss f w z =
      if l1Norm (fun i => w i) / 2 ≤ errorWeight f (fun i => w i) z then 1 else 0 := by
  classical simp [dirichletVoteLoss]

/-- Literal Dirichlet loss formula from `main.tex:439, 964` using threshold `‖p‖₁` without the
factor `1/2` (recorded for the formalization-note counterexample). -/
@[nolint defsWithUnderscore]
noncomputable def dirichletVoteLossLiteral {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (p w : EuclideanSpace ℝ (Fin n)) (z : X × Y) : ℝ := by
  classical
  exact if l1Norm (fun i => p i) ≤ errorWeight f (fun i => w i) z then 1 else 0

/-- Evaluation of `dirichletVoteLossLiteral` at `p`, `w`, and `z`. -/
theorem dirichletVoteLossLiteral_eq_ite {X Y : Type*} {n : ℕ} (f : Fin n → X → Y)
    (p w : EuclideanSpace ℝ (Fin n)) (z : X × Y) :
    dirichletVoteLossLiteral f p w z =
      if l1Norm (fun i => p i) ≤ errorWeight f (fun i => w i) z then 1 else 0 := by
  classical simp [dirichletVoteLossLiteral]

/-- Complementary standard Gaussian CDF `Φ(k) = (1 - erf(k / √2)) / 2` (`main.tex:483`). -/
@[nolint defsWithUnderscore]
noncomputable def gaussianPhi (k : ℝ) : ℝ :=
  (1 - TauCeti.Real.erf (k / √2)) / 2

/-- Closed-form expression for `gaussianPhi` in terms of `TauCeti.Real.erf`. -/
theorem gaussianPhi_eq_erf (k : ℝ) :
    gaussianPhi k = (1 - TauCeti.Real.erf (k / √2)) / 2 := by
  rw [gaussianPhi]

/-- `gaussianPhi` equals `erfc(k / √2) / 2`. -/
theorem gaussianPhi_eq_erfc_div_two (k : ℝ) :
    gaussianPhi k = TauCeti.Real.erfc (k / √2) / 2 := by
  rw [gaussianPhi, TauCeti.Real.erfc_def]

/-- Symmetry of `gaussianPhi`: `Φ(-k) = 1 - Φ(k)` (`main.tex:1012`). -/
theorem gaussianPhi_neg (k : ℝ) : gaussianPhi (-k) = 1 - gaussianPhi k := by
  rw [gaussianPhi, gaussianPhi, neg_div, TauCeti.Real.erf_neg]
  ring

/-- `gaussianPhi` is strictly decreasing (`main.tex:1031, 1049`). -/
theorem strictAnti_gaussianPhi : StrictAnti gaussianPhi := by
  intro a b hab
  rw [gaussianPhi, gaussianPhi]
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have herf := TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right hab hsqrt)
  linarith

/-- `gaussianPhi` is antitone. -/
theorem antitone_gaussianPhi : Antitone gaussianPhi :=
  strictAnti_gaussianPhi.antitone

/-- `gaussianPhi` is continuous. -/
@[fun_prop]
theorem continuous_gaussianPhi : Continuous gaussianPhi := by
  unfold gaussianPhi
  fun_prop

/-- `gaussianPhi` takes values in `(0, 1)`. -/
theorem gaussianPhi_mem_Ioo (k : ℝ) : gaussianPhi k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [gaussianPhi]
  have h := TauCeti.Real.abs_erf_lt_one (k / √2)
  rw [abs_lt] at h
  exact ⟨by linarith, by linarith⟩

/-- At `0`, `gaussianPhi 0 = 1 / 2`. -/
@[simp]
theorem gaussianPhi_zero : gaussianPhi 0 = 1 / 2 := by
  simp [gaussianPhi]

/-- Binary weighted majority-vote score `w · f(x) = ∑_{i=1}^n w_i f_i(x)` (`main.tex:479`). -/
@[nolint defsWithUnderscore]
def binaryVoteScore {X : Type*} {n : ℕ} (f : Fin n → X → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  ∑ i : Fin n, w i * f i x

/-- Sum formula for `binaryVoteScore`. -/
theorem binaryVoteScore_eq_sum {X : Type*} {n : ℕ} (f : Fin n → X → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (x : X) :
    binaryVoteScore f w x = ∑ i : Fin n, w i * f i x := by
  rw [binaryVoteScore]

/-- Binary Gaussian majority-vote 0–1 loss `𝟙{y (w · f(x)) ≤ 0}` (`main.tex:1003, 1010, 1018`). -/
@[nolint defsWithUnderscore]
noncomputable def binaryGaussianLoss {X : Type*} {n : ℕ} (f : Fin n → X → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × ℝ) : ℝ := by
  classical exact if z.2 * binaryVoteScore f w z.1 ≤ 0 then 1 else 0

/-- Evaluation of `binaryGaussianLoss`. -/
theorem binaryGaussianLoss_eq_ite {X : Type*} {n : ℕ} (f : Fin n → X → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × ℝ) :
    binaryGaussianLoss f w z = if z.2 * binaryVoteScore f w z.1 ≤ 0 then 1 else 0 := by
  classical simp [binaryGaussianLoss]

/-- Column vector `f_{:, c}(x) ∈ ℝ^n` whose `r`-th entry is `𝟙{f_r(x) = c}`
(`main.tex:506, 1082`). -/
@[nolint defsWithUnderscore]
noncomputable def classColumn {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (x : X) (c : Fin k) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun r => if f r x = c then 1 else 0

/-- Coordinate evaluation of `classColumn`. -/
theorem classColumn_apply {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (x : X) (c : Fin k) (r : Fin n) :
    classColumn f x c r = if f r x = c then 1 else 0 := by
  rfl

/-- Weighted score `w · f_{:, c}(x)` assigned to class `c` (`main.tex:468, 1091`). -/
@[nolint defsWithUnderscore]
def classScore {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (w : EuclideanSpace ℝ (Fin n)) (x : X) (c : Fin k) : ℝ :=
  ∑ r : Fin n, w r * if f r x = c then 1 else 0

/-- Sum formula for `classScore`. -/
theorem classScore_eq_sum {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (w : EuclideanSpace ℝ (Fin n)) (x : X) (c : Fin k) :
    classScore f w x c = ∑ r : Fin n, w r * if f r x = c then 1 else 0 := by
  rw [classScore]

/-- Hard-max operator `hmax_i(a)` (`main.tex:1074-1078`): returns `1` iff `a_i > a_j` for all
`j ≠ i`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def hardMax {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ := by
  classical exact if ∀ j : Fin k, j ≠ i → a j < a i then 1 else 0

/-- Evaluation of `hardMax`. -/
theorem hardMax_eq_ite {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    hardMax a i = if ∀ j : Fin k, j ≠ i → a j < a i then 1 else 0 := by
  classical simp [hardMax]

/-- Multiclass strict-margin 0–1 loss `1 - hmax_y(scores)` (`main.tex:468, 1074-1078`): returns
`0` iff the true class `y` strictly maximizes `classScore`, and `1` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def multiclassStrictLoss {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Fin k) : ℝ := by
  classical
  exact if ∀ j : Fin k, j ≠ z.2 → classScore f w z.1 j < classScore f w z.1 z.2 then 0 else 1

/-- Relation between `multiclassStrictLoss` and `hardMax`: `ℓ = 1 - hmax_y(scores)`. -/
theorem multiclassStrictLoss_eq_one_sub_hardMax {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Fin k) :
    multiclassStrictLoss f w z = 1 - hardMax (classScore f w z.1) z.2 := by
  classical
  simp only [multiclassStrictLoss, hardMax]
  split_ifs <;> norm_num

/-- Multiclass non-strict 0–1 loss: returns `0` iff no other class strictly beats the true class
`y`, and `1` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def multiclassNonStrictLoss {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Fin k) : ℝ := by
  classical
  exact if ∀ j : Fin k, j ≠ z.2 → classScore f w z.1 j ≤ classScore f w z.1 z.2 then 0 else 1

/-- Evaluation of `multiclassNonStrictLoss`. -/
theorem multiclassNonStrictLoss_eq_ite {X : Type*} {n k : ℕ} (f : Fin n → X → Fin k)
    (w : EuclideanSpace ℝ (Fin n)) (z : X × Fin k) :
    multiclassNonStrictLoss f w z =
      if ∀ j : Fin k, j ≠ z.2 → classScore f w z.1 j ≤ classScore f w z.1 z.2
      then 0 else 1 := by
  classical simp [multiclassNonStrictLoss]

/-- Difference vector `f_{:, i.succAbove j}(x) - f_{:, i}(x)` for class `i : Fin (k + 1)` and
competitor index `j : Fin k` (`main.tex:515-531`). -/
@[nolint defsWithUnderscore]
noncomputable def classDiffColumn {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (x : X) (i : Fin (k + 1)) (j : Fin k) : EuclideanSpace ℝ (Fin n) :=
  classColumn f x (i.succAbove j) - classColumn f x i

/-- Coordinate evaluation of `classDiffColumn`. -/
theorem classDiffColumn_apply {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (x : X) (i : Fin (k + 1)) (j : Fin k) (r : Fin n) :
    classDiffColumn f x i j r =
      classColumn f x (i.succAbove j) r - classColumn f x i r := by
  rfl

/-- Mean vector `μ_i ∈ ℝ^k` of the `k`-variate Gaussian `Z_i` in Proposition 9
(`main.tex:515-519`), for `k + 1` classes. -/
@[nolint defsWithUnderscore]
noncomputable def multiGaussianMean {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (p : EuclideanSpace ℝ (Fin n)) (x : X) (i : Fin (k + 1)) : EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
    ∑ r : Fin n, p r * classDiffColumn f x i j r

/-- Coordinate evaluation of `multiGaussianMean`. -/
theorem multiGaussianMean_apply {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (p : EuclideanSpace ℝ (Fin n)) (x : X) (i : Fin (k + 1)) (j : Fin k) :
    multiGaussianMean f p x i j = ∑ r : Fin n, p r * classDiffColumn f x i j r := by
  rfl

/-- Covariance matrix `Σ_i ∈ ℝ^{k × k}` of the `k`-variate Gaussian `Z_i` in Proposition 9
(`main.tex:525-531`), for `k + 1` classes. -/
@[nolint defsWithUnderscore]
noncomputable def multiGaussianCov {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (x : X) (i : Fin (k + 1)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j l => ∑ r : Fin n, classDiffColumn f x i j r * classDiffColumn f x i l r

/-- Entry evaluation of `multiGaussianCov`. -/
theorem multiGaussianCov_apply {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (x : X) (i : Fin (k + 1)) (j l : Fin k) :
    multiGaussianCov f x i j l =
      ∑ r : Fin n, classDiffColumn f x i j r * classDiffColumn f x i l r := by
  rfl

/-- Multivariate cumulative distribution function evaluated at the origin:
`F_Z(0) = ℙ(∀ j, Z_j ≤ 0)` (`main.tex:511, 1094`). -/
@[nolint defsWithUnderscore]
noncomputable def multivariateCdfAtZero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  μ.real {v | ∀ j : Fin d, v j ≤ 0}

/-- Measure-real formula for `multivariateCdfAtZero`. -/
theorem multivariateCdfAtZero_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    multivariateCdfAtZero μ = μ.real {v | ∀ j : Fin d, v j ≤ 0} := by
  rw [multivariateCdfAtZero]

end MajorityVoteCarriers

end Papers.arxiv_2510_25569
