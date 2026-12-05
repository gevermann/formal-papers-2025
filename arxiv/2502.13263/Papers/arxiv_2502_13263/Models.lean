module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.UnitInterval

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Observation Laws and Spectral Objective for Low-Dose Phase Retrieval

This module formalizes the probabilistic observation models, spectral estimator, expected
matrices, and phaseless distance for low-dose Poisson and Bernoulli phase retrieval from
standard Gaussian measurements under standard Lean axioms.

Given a ground-truth signal `x : EuclideanSpace ℝ (Fin n)` and `m` i.i.d. standard Gaussian
measurement vectors `a_i ~ stdGaussian (EuclideanSpace ℝ (Fin n))`, the observations are:
- Poisson model: `y_i | a_i ~ Po(ℝ, ⟪a_i, x⟫ ^ 2)` (`poissonSingleKernel`, `poissonSampleLaw`,
  `IsPoissonPhaseRetrieval`),
- Bernoulli one-bit model: `y_i | a_i ~ Ber((1 : ℝ), 0, 1 - exp (-⟪a_i, x⟫ ^ 2))`
  (`bernoulliSingleKernel`, `bernoulliSampleLaw`, `IsBernoulliPhaseRetrieval`).

The spectral method maximizes the empirical correlation `spectralObjective a y z` over the sphere
`‖z‖ ^ 2 = ‖x‖ ^ 2` by computing a normalized leading eigenvector `spectralEstimate` of the
symmetric matrix `spectralMatrix a y`.

## Main declarations

- `Papers.arxiv_2502_13263.poissonRate`, `Papers.arxiv_2502_13263.bernoulliProb`:
  intensity and success-probability parameters for the two observation models.
- `Papers.arxiv_2502_13263.poissonSingleKernel`,
  `Papers.arxiv_2502_13263.bernoulliSingleKernel`:
  canonical Markov kernels from `EuclideanSpace ℝ (Fin n)` to `ℝ`.
- `Papers.arxiv_2502_13263.poissonSingleLaw`, `Papers.arxiv_2502_13263.bernoulliSingleLaw`,
  `Papers.arxiv_2502_13263.poissonSampleLaw`, `Papers.arxiv_2502_13263.bernoulliSampleLaw`:
  single-sample `compProd` laws and `m`-fold i.i.d. product laws.
- `Papers.arxiv_2502_13263.IsPoissonPhaseRetrieval`,
  `Papers.arxiv_2502_13263.IsBernoulliPhaseRetrieval`:
  observation-model predicates with marginal, independence, support, and canonical-space lemmas.
- `Papers.arxiv_2502_13263.spectralObjective`, `Papers.arxiv_2502_13263.spectralMatrix`,
  `Papers.arxiv_2502_13263.leadingEigenvalue`,
  `Papers.arxiv_2502_13263.IsLeadingSpectralEstimate`,
  `Papers.arxiv_2502_13263.spectralEstimate`:
  spectral optimization problem, Rayleigh-quotient upper bound, and constrained optimality.
- `Papers.arxiv_2502_13263.expectedPoissonMatrix`,
  `Papers.arxiv_2502_13263.expectedBernoulliMatrix`:
  expected spectral matrices and their quadratic forms.
- `Papers.arxiv_2502_13263.phaselessDist`:
  sign-invariant phaseless Euclidean distance and its inner-product expansion.

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  - `\eqref{Poisson_RV}`: `poissonRate`, `poissonSingleKernel`, `poissonSingleLaw`,
    `poissonSampleLaw`, `IsPoissonPhaseRetrieval`.
  - `\eqref{Bernoulli_RV}`: `bernoulliProb`, `bernoulliSingleKernel`, `bernoulliSingleLaw`,
    `bernoulliSampleLaw`, `IsBernoulliPhaseRetrieval`.
  - `\eqref{eq: optimization_problem}`, `\eqref{eq: objective function}`,
    `\eqref{eq: matrix Y def}`: `spectralObjective`, `spectralMatrix`,
    `spectralObjective_eq_inner_spectralMatrix`, `leadingEigenvalue`,
    `IsLeadingSpectralEstimate`, `spectralEstimate`, `isLeadingSpectralEstimate_spectralEstimate`,
    `inner_le_leadingEigenvalue_mul_norm_sq`, `spectralObjective_le_of_isLeadingSpectralEstimate`.
  - `\label{l: expectation Y}`: `expectedPoissonMatrix`, `expectedBernoulliMatrix`,
    `inner_toEuclideanLin_expectedPoissonMatrix`,
    `inner_toEuclideanLin_expectedBernoulliMatrix`.
  - `\label{thm: recovery_guarantee}`: `phaselessDist`, `phaselessDist_sq_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal RealInnerProductSpace unitInterval

namespace Papers.arxiv_2502_13263

/-! ### Observation parameters and single-sample Markov kernels -/

section Kernels

/-- The Poisson intensity parameter `⟪a, x⟫ ^ 2` for measurement vector `a` and signal `x`. -/
def poissonRate {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) : ℝ≥0 :=
  ⟨⟪a, x⟫ ^ 2, sq_nonneg _⟩

theorem poissonRate_def {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) :
    poissonRate x a = ⟨⟪a, x⟫ ^ 2, sq_nonneg _⟩ := by
  rfl

/-- Real coercion of `poissonRate x a`. -/
@[simp, grind =]
theorem coe_poissonRate {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) :
    (poissonRate x a : ℝ) = ⟪a, x⟫ ^ 2 := by
  rfl

/-- The Poisson rate `poissonRate x` is measurable in the measurement vector `a`. -/
@[fun_prop]
theorem measurable_poissonRate {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (poissonRate x) :=
  Measurable.subtype_mk (by fun_prop)

/-- The Bernoulli success probability `1 - exp (-⟪a, x⟫ ^ 2)` for measurement vector `a` and
signal `x`. -/
def bernoulliProb {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) : unitInterval :=
  ⟨1 - Real.exp (-⟪a, x⟫ ^ 2),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))),
    sub_le_self 1 (Real.exp_pos _).le⟩

theorem bernoulliProb_def {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) :
    bernoulliProb x a =
      ⟨1 - Real.exp (-⟪a, x⟫ ^ 2),
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))),
        sub_le_self 1 (Real.exp_pos _).le⟩ := by
  rfl

/-- Real coercion of `bernoulliProb x a`. -/
@[simp, grind =]
theorem coe_bernoulliProb {n : ℕ} (x a : EuclideanSpace ℝ (Fin n)) :
    (bernoulliProb x a : ℝ) = 1 - Real.exp (-⟪a, x⟫ ^ 2) := by
  rfl

/-- The Bernoulli success probability `bernoulliProb x` is measurable in `a`. -/
@[fun_prop]
theorem measurable_bernoulliProb {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (bernoulliProb x) :=
  Measurable.subtype_mk (by fun_prop)

/-- Single-sample Markov kernel mapping `a` to the real-valued Poisson distribution
`Po(ℝ, ⟪a, x⟫ ^ 2)`. -/
def poissonSingleKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Kernel (EuclideanSpace ℝ (Fin n)) ℝ where
  toFun a := (poissonMeasure (poissonRate x a)).map Nat.cast
  measurable' := (Measure.measurable_map Nat.cast (measurable_of_countable _)).comp
    (TauCeti.Probability.measurable_poissonMeasure.comp (measurable_poissonRate x))

theorem poissonSingleKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (poissonSingleKernel n x : EuclideanSpace ℝ (Fin n) → Measure ℝ) =
      fun a ↦ (poissonMeasure (poissonRate x a)).map Nat.cast := by
  rfl

/-- Evaluation of `poissonSingleKernel n x` at a measurement vector `a`. -/
@[simp, grind =]
theorem poissonSingleKernel_apply (n : ℕ) (x a : EuclideanSpace ℝ (Fin n)) :
    poissonSingleKernel n x a = (poissonMeasure (poissonRate x a)).map Nat.cast := by
  rfl

instance isMarkovKernel_poissonSingleKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMarkovKernel (poissonSingleKernel n x) where
  isProbabilityMeasure a := by
    rw [poissonSingleKernel_apply]
    infer_instance

/-- Single-sample Markov kernel mapping `a` to the real-valued Bernoulli distribution
`Ber((1 : ℝ), 0, 1 - exp (-⟪a, x⟫ ^ 2))`. -/
def bernoulliSingleKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Kernel (EuclideanSpace ℝ (Fin n)) ℝ where
  toFun a := bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a)
  measurable' := Measurable.bernoulliMeasure measurable_const measurable_const
    (measurable_bernoulliProb x)

theorem bernoulliSingleKernel_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (bernoulliSingleKernel n x : EuclideanSpace ℝ (Fin n) → Measure ℝ) =
      fun a ↦ bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a) := by
  rfl

/-- Evaluation of `bernoulliSingleKernel n x` at a measurement vector `a`. -/
@[simp, grind =]
theorem bernoulliSingleKernel_apply (n : ℕ) (x a : EuclideanSpace ℝ (Fin n)) :
    bernoulliSingleKernel n x a = bernoulliMeasure (1 : ℝ) 0 (bernoulliProb x a) := by
  rfl

instance isMarkovKernel_bernoulliSingleKernel (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMarkovKernel (bernoulliSingleKernel n x) where
  isProbabilityMeasure a := by
    rw [bernoulliSingleKernel_apply]
    infer_instance

end Kernels

/-! ### Single-sample and product observation laws -/

section Laws

/-- Joint law of a single measurement pair `(a, y)` under the Poisson phase retrieval model
with signal `x`. -/
def poissonSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ poissonSingleKernel n x

theorem poissonSingleLaw_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonSingleLaw n x =
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ poissonSingleKernel n x := by
  rfl

instance isProbabilityMeasure_poissonSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (poissonSingleLaw n x) := by
  rw [poissonSingleLaw_def]
  infer_instance

/-- First marginal of `poissonSingleLaw n x` is the standard Gaussian measure. -/
@[simp]
theorem fst_poissonSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (poissonSingleLaw n x).fst = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [poissonSingleLaw_def, Measure.fst_compProd]

/-- Under `poissonSingleLaw n x`, the first coordinate has standard Gaussian law. -/
theorem hasLaw_fst_poissonSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasLaw Prod.fst (stdGaussian (EuclideanSpace ℝ (Fin n))) (poissonSingleLaw n x) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := fst_poissonSingleLaw n x

/-- Joint law of a single measurement pair `(a, y)` under the Bernoulli phase retrieval model
with signal `x`. -/
def bernoulliSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ bernoulliSingleKernel n x

theorem bernoulliSingleLaw_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    bernoulliSingleLaw n x =
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ⊗ₘ bernoulliSingleKernel n x := by
  rfl

instance isProbabilityMeasure_bernoulliSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (bernoulliSingleLaw n x) := by
  rw [bernoulliSingleLaw_def]
  infer_instance

/-- First marginal of `bernoulliSingleLaw n x` is the standard Gaussian measure. -/
@[simp]
theorem fst_bernoulliSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (bernoulliSingleLaw n x).fst = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [bernoulliSingleLaw_def, Measure.fst_compProd]

/-- Under `bernoulliSingleLaw n x`, the first coordinate has standard Gaussian law. -/
theorem hasLaw_fst_bernoulliSingleLaw (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasLaw Prod.fst (stdGaussian (EuclideanSpace ℝ (Fin n))) (bernoulliSingleLaw n x) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := fst_bernoulliSingleLaw n x

/-- Joint law of `m` i.i.d. measurement pairs `(a_i, y_i)` under the Poisson phase retrieval
model with signal `x`. -/
def poissonSampleLaw (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Measure (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
  Measure.pi fun _ : Fin m ↦ poissonSingleLaw n x

theorem poissonSampleLaw_def (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonSampleLaw m n x = Measure.pi fun _ : Fin m ↦ poissonSingleLaw n x := by
  rfl

instance isProbabilityMeasure_poissonSampleLaw (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (poissonSampleLaw m n x) := by
  rw [poissonSampleLaw_def]
  infer_instance

/-- Joint law of `m` i.i.d. measurement pairs `(a_i, y_i)` under the Bernoulli phase retrieval
model with signal `x`. -/
def bernoulliSampleLaw (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Measure (Fin m → EuclideanSpace ℝ (Fin n) × ℝ) :=
  Measure.pi fun _ : Fin m ↦ bernoulliSingleLaw n x

theorem bernoulliSampleLaw_def (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    bernoulliSampleLaw m n x = Measure.pi fun _ : Fin m ↦ bernoulliSingleLaw n x := by
  rfl

instance isProbabilityMeasure_bernoulliSampleLaw (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (bernoulliSampleLaw m n x) := by
  rw [bernoulliSampleLaw_def]
  infer_instance

end Laws

/-! ### Observation model predicates and characterizations -/

section Models

/-- Predicate asserting that `(a, y)` is an `m`-sample i.i.d. observation sequence from the
Poisson phase retrieval model with ground-truth signal `x` under `P`. -/
def IsPoissonPhaseRetrieval {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → Ω → EuclideanSpace ℝ (Fin n)) (y : Fin m → Ω → ℝ) : Prop :=
  HasLaw (fun ω i ↦ (a i ω, y i ω)) (poissonSampleLaw m n x) P

theorem isPoissonPhaseRetrieval_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → Ω → EuclideanSpace ℝ (Fin n)) (y : Fin m → Ω → ℝ) :
    IsPoissonPhaseRetrieval P x a y ↔
      HasLaw (fun ω i ↦ (a i ω, y i ω)) (poissonSampleLaw m n x) P :=
  Iff.rfl

/-- Under `IsPoissonPhaseRetrieval`, the ambient measure `P` is a probability measure. -/
theorem IsPoissonPhaseRetrieval.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) : IsProbabilityMeasure P :=
  HasLaw.isProbabilityMeasure h

/-- Under `IsPoissonPhaseRetrieval`, each observation pair `(a i, y i)` has law
`poissonSingleLaw n x`. -/
theorem IsPoissonPhaseRetrieval.hasLaw_pair {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) (i : Fin m) :
    HasLaw (fun ω ↦ (a i ω, y i ω)) (poissonSingleLaw n x) P :=
  (measurePreserving_eval (fun _ : Fin m ↦ poissonSingleLaw n x) i).hasLaw.comp h

/-- Under `IsPoissonPhaseRetrieval`, the observation pairs `(a i, y i)` are mutually
independent. -/
theorem IsPoissonPhaseRetrieval.iIndepFun_pair {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) :
    iIndepFun (fun i ω ↦ (a i ω, y i ω)) P := by
  have := h.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi h.hasLaw_pair).mpr h

/-- Under `IsPoissonPhaseRetrieval`, each measurement vector `a i` has standard Gaussian law. -/
theorem IsPoissonPhaseRetrieval.hasLaw_fst {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) (i : Fin m) :
    HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin n))) P :=
  (hasLaw_fst_poissonSingleLaw n x).comp (h.hasLaw_pair i)

/-- Under `IsPoissonPhaseRetrieval`, the measurement vectors `a` are mutually independent. -/
theorem IsPoissonPhaseRetrieval.iIndepFun_fst {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) :
    iIndepFun a P :=
  h.iIndepFun_pair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

/-- Characterization of `IsPoissonPhaseRetrieval` by marginal pair laws and independence. -/
theorem isPoissonPhaseRetrieval_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → Ω → EuclideanSpace ℝ (Fin n)) (y : Fin m → Ω → ℝ) :
    IsPoissonPhaseRetrieval P x a y ↔
      IsProbabilityMeasure P ∧
        (∀ i, HasLaw (fun ω ↦ (a i ω, y i ω)) (poissonSingleLaw n x) P) ∧
        iIndepFun (fun i ω ↦ (a i ω, y i ω)) P := by
  refine ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.hasLaw_pair, h.iIndepFun_pair⟩, ?_⟩
  rintro ⟨_, hpair, hind⟩
  exact (iIndepFun_iff_hasLaw_pi_pi hpair).mp hind

/-- The canonical product space `(Fin m → EuclideanSpace ℝ (Fin n) × ℝ)` with
`poissonSampleLaw m n x` satisfies `IsPoissonPhaseRetrieval`. -/
theorem isPoissonPhaseRetrieval_id (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsPoissonPhaseRetrieval (poissonSampleLaw m n x) x
      (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) :=
  HasLaw.id

/-- Under `IsPoissonPhaseRetrieval`, every observation `y i` is almost surely nonnegative. -/
theorem IsPoissonPhaseRetrieval.ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsPoissonPhaseRetrieval P x a y) :
    ∀ᵐ ω ∂P, ∀ i : Fin m, 0 ≤ y i ω := by
  rw [ae_all_iff]
  intro i
  have hsingle : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × ℝ ∂poissonSingleLaw n x, 0 ≤ p.2 := by
    refine Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_Ici) ?_
    refine Filter.Eventually.of_forall fun v ↦ ?_
    rw [poissonSingleKernel_apply,
      ae_map_iff (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall Nat.cast_nonneg
  rw [(h.hasLaw_pair i).ae_iff (p := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 0 ≤ p.2)
    (MeasurableSet.mem (measurableSet_le measurable_const measurable_snd))]
  exact hsingle

/-- Predicate asserting that `(a, y)` is an `m`-sample i.i.d. observation sequence from the
Bernoulli phase retrieval model with ground-truth signal `x` under `P`. -/
def IsBernoulliPhaseRetrieval {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → Ω → EuclideanSpace ℝ (Fin n)) (y : Fin m → Ω → ℝ) : Prop :=
  HasLaw (fun ω i ↦ (a i ω, y i ω)) (bernoulliSampleLaw m n x) P

theorem isBernoulliPhaseRetrieval_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → Ω → EuclideanSpace ℝ (Fin n)) (y : Fin m → Ω → ℝ) :
    IsBernoulliPhaseRetrieval P x a y ↔
      HasLaw (fun ω i ↦ (a i ω, y i ω)) (bernoulliSampleLaw m n x) P :=
  Iff.rfl

/-- Under `IsBernoulliPhaseRetrieval`, the ambient measure `P` is a probability measure. -/
theorem IsBernoulliPhaseRetrieval.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) : IsProbabilityMeasure P :=
  HasLaw.isProbabilityMeasure h

/-- Under `IsBernoulliPhaseRetrieval`, each observation pair `(a i, y i)` has law
`bernoulliSingleLaw n x`. -/
theorem IsBernoulliPhaseRetrieval.hasLaw_pair {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) (i : Fin m) :
    HasLaw (fun ω ↦ (a i ω, y i ω)) (bernoulliSingleLaw n x) P :=
  (measurePreserving_eval (fun _ : Fin m ↦ bernoulliSingleLaw n x) i).hasLaw.comp h

/-- Under `IsBernoulliPhaseRetrieval`, the observation pairs `(a i, y i)` are mutually
independent. -/
theorem IsBernoulliPhaseRetrieval.iIndepFun_pair {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) :
    iIndepFun (fun i ω ↦ (a i ω, y i ω)) P := by
  have := h.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi h.hasLaw_pair).mpr h

/-- Under `IsBernoulliPhaseRetrieval`, each measurement vector `a i` has standard Gaussian law. -/
theorem IsBernoulliPhaseRetrieval.hasLaw_fst {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) (i : Fin m) :
    HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin n))) P :=
  (hasLaw_fst_bernoulliSingleLaw n x).comp (h.hasLaw_pair i)

/-- Under `IsBernoulliPhaseRetrieval`, the measurement vectors `a` are mutually independent. -/
theorem IsBernoulliPhaseRetrieval.iIndepFun_fst {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) :
    iIndepFun a P :=
  h.iIndepFun_pair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

/-- Characterization of `IsBernoulliPhaseRetrieval` by marginal pair laws and independence. -/
theorem isBernoulliPhaseRetrieval_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (P : Measure Ω) (x : EuclideanSpace ℝ (Fin n))
    (a : Fin m → Ω → EuclideanSpace ℝ (Fin n)) (y : Fin m → Ω → ℝ) :
    IsBernoulliPhaseRetrieval P x a y ↔
      IsProbabilityMeasure P ∧
        (∀ i, HasLaw (fun ω ↦ (a i ω, y i ω)) (bernoulliSingleLaw n x) P) ∧
        iIndepFun (fun i ω ↦ (a i ω, y i ω)) P := by
  refine ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.hasLaw_pair, h.iIndepFun_pair⟩, ?_⟩
  rintro ⟨_, hpair, hind⟩
  exact (iIndepFun_iff_hasLaw_pi_pi hpair).mp hind

/-- The canonical product space `(Fin m → EuclideanSpace ℝ (Fin n) × ℝ)` with
`bernoulliSampleLaw m n x` satisfies `IsBernoulliPhaseRetrieval`. -/
theorem isBernoulliPhaseRetrieval_id (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsBernoulliPhaseRetrieval (bernoulliSampleLaw m n x) x
      (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) :=
  HasLaw.id

/-- Under `IsBernoulliPhaseRetrieval`, every observation `y i` almost surely takes values in
`{0, 1}`. -/
theorem IsBernoulliPhaseRetrieval.ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) :
    ∀ᵐ ω ∂P, ∀ i : Fin m, y i ω = 1 ∨ y i ω = 0 := by
  rw [ae_all_iff]
  intro i
  have hset : MeasurableSet ({1, 0} : Set ℝ) :=
    (measurableSet_singleton (0 : ℝ)).insert 1
  have hsingle : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × ℝ ∂bernoulliSingleLaw n x,
      p.2 ∈ ({1, 0} : Set ℝ) := by
    refine Measure.ae_compProd_of_ae_ae (measurable_snd hset) ?_
    refine Filter.Eventually.of_forall fun v ↦ ?_
    rw [bernoulliSingleKernel_apply, ae_iff]
    change Ber((1 : ℝ), 0, bernoulliProb x v) ({1, 0} : Set ℝ)ᶜ = 0
    have h1 : (1 : ℝ) ∉ ({1, 0} : Set ℝ)ᶜ := by simp
    have h0 : (0 : ℝ) ∉ ({1, 0} : Set ℝ)ᶜ := by simp
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ hset.compl h1 h0
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 ∈ ({1, 0} : Set ℝ)) :=
    MeasurableSet.mem (measurable_snd hset)
  simpa using ((h.hasLaw_pair i).ae_iff hmeas).mpr hsingle

/-- Under `IsBernoulliPhaseRetrieval`, every observation `y i` almost surely satisfies
`0 ≤ y i ≤ 1`. -/
theorem IsBernoulliPhaseRetrieval.ae_nonneg_le_one {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {x : EuclideanSpace ℝ (Fin n)}
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (h : IsBernoulliPhaseRetrieval P x a y) :
    ∀ᵐ ω ∂P, ∀ i : Fin m, 0 ≤ y i ω ∧ y i ω ≤ 1 := by
  filter_upwards [h.ae_zero_or_one] with ω hω i
  rcases hω i with hi | hi <;> simp [hi]

end Models

/-! ### Spectral objective, spectral matrix, and leading eigenvector optimality -/

section Spectral

private lemma inner_toEuclideanLin_vecMulVec_self {n : ℕ}
    (u z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin z⟫ = ⟪u, z⟫ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
    Finset.mul_sum, Finset.sum_mul, sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_smul_vecMulVec_add_smul_one {n : ℕ}
    (c d : ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (c • Matrix.vecMulVec x.ofLp x.ofLp +
      d • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin z⟫ =
      c * ⟪x, z⟫ ^ 2 + d * ‖z‖ ^ 2 := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right, inner_toEuclideanLin_vecMulVec_self,
    Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- The empirical correlation objective `f_x(z) = (1 / m) ∑ i, y_i * ⟪a_i, z⟫ ^ 2` maximized
over the sphere `‖z‖ ^ 2 = ‖x‖ ^ 2` by the spectral method. -/
def spectralObjective {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, y i * ⟪a i, z⟫ ^ 2

theorem spectralObjective_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    spectralObjective a y z = (m : ℝ)⁻¹ * ∑ i : Fin m, y i * ⟪a i, z⟫ ^ 2 := by
  rfl

/-- The random spectral matrix `Y = (1 / m) ∑ i, y_i * a_i * a_iᵀ` associated with
measurement vectors `a` and observations `y`. -/
def spectralMatrix {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, y i • Matrix.vecMulVec (a i).ofLp (a i).ofLp

theorem spectralMatrix_def {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) :
    spectralMatrix a y =
      (m : ℝ)⁻¹ • ∑ i : Fin m, y i • Matrix.vecMulVec (a i).ofLp (a i).ofLp := by
  rfl

/-- Entrywise formula for `spectralMatrix a y`. -/
@[simp, grind =]
theorem spectralMatrix_apply {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (j k : Fin n) :
    spectralMatrix a y j k = (m : ℝ)⁻¹ * ∑ i : Fin m, y i * (a i j * a i k) := by
  simp [spectralMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The spectral matrix `spectralMatrix a y` is Hermitian (symmetric). -/
theorem spectralMatrix_isHermitian {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) : (spectralMatrix a y).IsHermitian :=
  Matrix.IsHermitian.ext fun j k ↦ by
    simp only [star_trivial, spectralMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Quadratic form of `spectralMatrix a y` on `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_toEuclideanLin_spectralMatrix {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (spectralMatrix a y).toEuclideanLin z⟫ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, y i * ⟪a i, z⟫ ^ 2 := by
  rw [spectralMatrix_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_toEuclideanLin_vecMulVec_self]

/-- The spectral objective `spectralObjective a y z` equals the quadratic form of
`spectralMatrix a y` at `z`. -/
theorem spectralObjective_eq_inner_spectralMatrix {m n : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    spectralObjective a y z = ⟪z, (spectralMatrix a y).toEuclideanLin z⟫ :=
  (inner_toEuclideanLin_spectralMatrix a y z).symm

/-- The largest real eigenvalue of a real `n × n` matrix `Y` (for `0 < n`), equal to
`hY.eigenvalues₀ ⟨0, by simpa using hn⟩` when `Y` is Hermitian. -/
noncomputable def leadingEigenvalue {n : ℕ} (hn : 0 < n)
    (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  have := Classical.propDecidable Y.IsHermitian
  if hY : Y.IsHermitian then hY.eigenvalues₀ ⟨0, by simpa using hn⟩ else 0

/-- For a Hermitian matrix `Y`, `leadingEigenvalue hn Y` is
`hY.eigenvalues₀ ⟨0, by simpa using hn⟩`. -/
theorem leadingEigenvalue_of_isHermitian {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian) :
    leadingEigenvalue hn Y = hY.eigenvalues₀ ⟨0, by simpa using hn⟩ := by
  rw [leadingEigenvalue, dite_eq_left hY]

/-- Predicate characterizing `x₀` as a leading eigenvector of the Hermitian matrix `Y`
normalized to the signal norm `‖x₀‖ = ‖x‖`. -/
def IsLeadingSpectralEstimate {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin n) ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  Y.IsHermitian ∧ Y.toEuclideanLin x₀ = leadingEigenvalue hn Y • x₀ ∧ ‖x₀‖ = ‖x‖

theorem isLeadingSpectralEstimate_def {n : ℕ} (hn : 0 < n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLeadingSpectralEstimate hn Y x x₀ ↔
      Y.IsHermitian ∧ Y.toEuclideanLin x₀ = leadingEigenvalue hn Y • x₀ ∧ ‖x₀‖ = ‖x‖ := by
  rfl

theorem IsLeadingSpectralEstimate.isHermitian {n : ℕ} {hn : 0 < n}
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsLeadingSpectralEstimate hn Y x x₀) : Y.IsHermitian :=
  h.1

theorem IsLeadingSpectralEstimate.toEuclideanLin_eq {n : ℕ} {hn : 0 < n}
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsLeadingSpectralEstimate hn Y x x₀) :
    Y.toEuclideanLin x₀ = leadingEigenvalue hn Y • x₀ :=
  h.2.1

theorem IsLeadingSpectralEstimate.norm_eq {n : ℕ} {hn : 0 < n}
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsLeadingSpectralEstimate hn Y x x₀) : ‖x₀‖ = ‖x‖ :=
  h.2.2

theorem IsLeadingSpectralEstimate.norm_sq_eq {n : ℕ} {hn : 0 < n}
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsLeadingSpectralEstimate hn Y x x₀) : ‖x₀‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [h.norm_eq]

theorem IsLeadingSpectralEstimate.inner_self_eq {n : ℕ} {hn : 0 < n}
    {Y : Matrix (Fin n) (Fin n) ℝ} {x x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsLeadingSpectralEstimate hn Y x x₀) :
    ⟪x₀, Y.toEuclideanLin x₀⟫ = leadingEigenvalue hn Y * ‖x‖ ^ 2 := by
  rw [h.toEuclideanLin_eq, inner_smul_right, real_inner_self_eq_norm_sq, h.norm_eq]

/-- Constructive spectral estimator selecting a leading unit eigenvector of `Y` from its
spectral eigenbasis and scaling it to norm `‖x‖`. -/
noncomputable def spectralEstimate {n : ℕ} (hn : 0 < n)
    (Y : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  have := Classical.propDecidable Y.IsHermitian
  if hY : Y.IsHermitian then
    ‖x‖ • hY.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨0, by simpa using hn⟩)
  else 0

/-- The constructive estimator `spectralEstimate hn Y x` satisfies `IsLeadingSpectralEstimate`
whenever `Y` is Hermitian. -/
theorem isLeadingSpectralEstimate_spectralEstimate {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLeadingSpectralEstimate hn Y x (spectralEstimate hn Y x) := by
  let i₀ : Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨0, by simpa using hn⟩
  have hspec : spectralEstimate hn Y x = ‖x‖ • hY.eigenvectorBasis i₀ := by
    rw [spectralEstimate, dite_eq_left hY]
  refine ⟨hY, ?_, ?_⟩
  · have heig : Y.toEuclideanLin (hY.eigenvectorBasis i₀) =
        leadingEigenvalue hn Y • hY.eigenvectorBasis i₀ := by
      apply WithLp.ofLp_injective 2
      have hmul := hY.mulVec_eigenvectorBasis i₀
      have hval : hY.eigenvalues i₀ = leadingEigenvalue hn Y := by
        rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply,
          leadingEigenvalue_of_isHermitian hn hY]
      simpa [Matrix.toLpLin_apply, WithLp.ofLp_smul, hval] using hmul
    rw [hspec, map_smul, heig, smul_comm]
  · rw [hspec, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
      hY.eigenvectorBasis.norm_eq_one i₀, mul_one]

/-- Rayleigh-quotient upper bound: for any Hermitian matrix `Y`, the quadratic form at `z`
is bounded above by `leadingEigenvalue hn Y * ‖z‖ ^ 2`. -/
theorem inner_le_leadingEigenvalue_mul_norm_sq {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsHermitian)
    (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, Y.toEuclideanLin z⟫ ≤ leadingEigenvalue hn Y * ‖z‖ ^ 2 := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hY
  let b := hsymm.eigenvectorBasis finrank_euclideanSpace
  have hsum_norm : ∑ i : Fin (Fintype.card (Fin n)), ‖b.repr z i‖ ^ 2 = ‖z‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right z
  rw [real_inner_comm]
  have hdiag := hsymm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace z
  simp only [RCLike.re_to_real] at hdiag
  rw [hdiag, leadingEigenvalue_of_isHermitian hn hY, ← hsum_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi0 : (⟨0, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ i :=
    Fin.mk_le_mk.mpr (Nat.zero_le _)
  exact mul_le_mul_of_nonneg_right (hY.eigenvalues₀_antitone hi0) (sq_nonneg _)

/-- Constrained optimization optimality: among all vectors `z` satisfying `‖z‖ ^ 2 = ‖x‖ ^ 2`,
any normalized leading eigenvector `x₀` of `spectralMatrix a y` maximizes
`spectralObjective a y z`. -/
theorem spectralObjective_le_of_isLeadingSpectralEstimate {m n : ℕ} (hn : 0 < n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    {x x₀ z : EuclideanSpace ℝ (Fin n)}
    (hx₀ : IsLeadingSpectralEstimate hn (spectralMatrix a y) x x₀)
    (hz : ‖z‖ ^ 2 = ‖x‖ ^ 2) :
    spectralObjective a y z ≤ spectralObjective a y x₀ := by
  rw [spectralObjective_eq_inner_spectralMatrix, spectralObjective_eq_inner_spectralMatrix,
    hx₀.inner_self_eq, ← hz]
  exact inner_le_leadingEigenvalue_mul_norm_sq hn hx₀.isHermitian z

/-- Variant of `spectralObjective_le_of_isLeadingSpectralEstimate` taking `‖z‖ = ‖x‖`. -/
theorem spectralObjective_le_of_isLeadingSpectralEstimate_of_norm_eq {m n : ℕ} (hn : 0 < n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    {x x₀ z : EuclideanSpace ℝ (Fin n)}
    (hx₀ : IsLeadingSpectralEstimate hn (spectralMatrix a y) x x₀)
    (hz : ‖z‖ = ‖x‖) :
    spectralObjective a y z ≤ spectralObjective a y x₀ :=
  spectralObjective_le_of_isLeadingSpectralEstimate hn hx₀ (by rw [hz])

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- Bilinear form bound in terms of the Euclidean operator norm `‖A‖`. -/
theorem abs_inner_toEuclideanLin_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    |⟪u, A.toEuclideanLin v⟫| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  have hcoe : A.toEuclideanLin v = Matrix.toEuclideanCLM (𝕜 := ℝ) A v := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]
  rw [hcoe]
  calc
    |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v)
          (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        ring

/-- Quadratic form bound in terms of the Euclidean operator norm `‖A‖`. -/
theorem abs_inner_toEuclideanLin_self_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    |⟪u, A.toEuclideanLin u⟫| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  calc
    |⟪u, A.toEuclideanLin u⟫| ≤ ‖A‖ * ‖u‖ * ‖u‖ := abs_inner_toEuclideanLin_le A u u
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

end OpNorm

end Spectral

/-! ### Expected spectral matrices and phaseless distance -/

section ExpectationsAndDistance

/-- Expected spectral matrix `2 x xᵀ + ‖x‖ ^ 2 I_n` under the Poisson observation model. -/
def expectedPoissonMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • Matrix.vecMulVec x.ofLp x.ofLp + ‖x‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem expectedPoissonMatrix_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    expectedPoissonMatrix x =
      (2 : ℝ) • Matrix.vecMulVec x.ofLp x.ofLp + ‖x‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Entrywise formula for `expectedPoissonMatrix x`. -/
@[simp, grind =]
theorem expectedPoissonMatrix_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    expectedPoissonMatrix x j k = 2 * (x j * x k) + if j = k then ‖x‖ ^ 2 else 0 := by
  simp [expectedPoissonMatrix_def, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- The expected Poisson spectral matrix is Hermitian (symmetric). -/
theorem expectedPoissonMatrix_isHermitian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (expectedPoissonMatrix x).IsHermitian :=
  Matrix.IsHermitian.ext fun j k ↦ by
    simp only [star_trivial, expectedPoissonMatrix_apply]
    rw [mul_comm (x k) (x j)]
    simp only [eq_comm]

/-- Quadratic form of `expectedPoissonMatrix x`. -/
theorem inner_toEuclideanLin_expectedPoissonMatrix {n : ℕ}
    (x z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (expectedPoissonMatrix x).toEuclideanLin z⟫ =
      2 * ⟪x, z⟫ ^ 2 + ‖x‖ ^ 2 * ‖z‖ ^ 2 :=
  inner_toEuclideanLin_smul_vecMulVec_add_smul_one 2 (‖x‖ ^ 2) x z

/-- Expected spectral matrix
`(2 / (2 ‖x‖ ^ 2 + 1) ^ (3 / 2)) x xᵀ + (1 - 1 / √(2 ‖x‖ ^ 2 + 1)) I_n` under the Bernoulli
observation model. -/
noncomputable def expectedBernoulliMatrix {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 / (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) • Matrix.vecMulVec x.ofLp x.ofLp +
    (1 - 1 / √(2 * ‖x‖ ^ 2 + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem expectedBernoulliMatrix_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    expectedBernoulliMatrix x =
      (2 / (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) • Matrix.vecMulVec x.ofLp x.ofLp +
        (1 - 1 / √(2 * ‖x‖ ^ 2 + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Entrywise formula for `expectedBernoulliMatrix x`. -/
@[simp, grind =]
theorem expectedBernoulliMatrix_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    expectedBernoulliMatrix x j k =
      (2 / (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) * (x j * x k) +
        if j = k then 1 - 1 / √(2 * ‖x‖ ^ 2 + 1) else 0 := by
  simp [expectedBernoulliMatrix_def, Matrix.vecMulVec_apply, Matrix.one_apply]

/-- The expected Bernoulli spectral matrix is Hermitian (symmetric). -/
theorem expectedBernoulliMatrix_isHermitian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (expectedBernoulliMatrix x).IsHermitian :=
  Matrix.IsHermitian.ext fun j k ↦ by
    simp only [star_trivial, expectedBernoulliMatrix_apply]
    rw [mul_comm (x k) (x j)]
    simp only [eq_comm]

/-- Quadratic form of `expectedBernoulliMatrix x`. -/
theorem inner_toEuclideanLin_expectedBernoulliMatrix {n : ℕ}
    (x z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (expectedBernoulliMatrix x).toEuclideanLin z⟫ =
      (2 / (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) * ⟪x, z⟫ ^ 2 +
        (1 - 1 / √(2 * ‖x‖ ^ 2 + 1)) * ‖z‖ ^ 2 :=
  inner_toEuclideanLin_smul_vecMulVec_add_smul_one
    (2 / (2 * ‖x‖ ^ 2 + 1) ^ ((3 : ℝ) / 2)) (1 - 1 / √(2 * ‖x‖ ^ 2 + 1)) x z

/-- Phaseless Euclidean distance `min ‖u - v‖ ‖u + v‖` between two vectors `u, v ∈ ℝ^n`. -/
def phaselessDist {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min ‖u - v‖ ‖u + v‖

theorem phaselessDist_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u v = min ‖u - v‖ ‖u + v‖ := by
  rfl

/-- Phaseless distance is nonnegative. -/
theorem phaselessDist_nonneg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ phaselessDist u v :=
  le_min (norm_nonneg _) (norm_nonneg _)

/-- Phaseless distance is symmetric. -/
theorem phaselessDist_comm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u v = phaselessDist v u := by
  simp only [phaselessDist_def, norm_sub_rev, add_comm]

/-- Phaseless distance from a vector to itself is zero. -/
@[simp, grind =]
theorem phaselessDist_self {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u u = 0 := by
  simp [phaselessDist_def]

/-- Phaseless distance from `0` to `v` is `‖v‖`. -/
@[simp, grind =]
theorem phaselessDist_zero_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist 0 v = ‖v‖ := by
  simp [phaselessDist_def]

/-- Phaseless distance from `u` to `0` is `‖u‖`. -/
@[simp, grind =]
theorem phaselessDist_zero_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u 0 = ‖u‖ := by
  simp [phaselessDist_def]

/-- Negating the first argument preserves phaseless distance. -/
@[simp, grind =]
theorem phaselessDist_neg_left {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist (-u) v = phaselessDist u v := by
  simp only [phaselessDist_def]
  rw [show -u - v = -(u + v) by abel, show -u + v = -(u - v) by abel,
    norm_neg, norm_neg, min_comm]

/-- Negating the second argument preserves phaseless distance. -/
@[simp, grind =]
theorem phaselessDist_neg_right {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u (-v) = phaselessDist u v := by
  simp only [phaselessDist_def, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

/-- Phaseless distance vanishes if and only if `u = v` or `u = -v`. -/
@[simp, grind =]
theorem phaselessDist_eq_zero_iff {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u v = 0 ↔ u = v ∨ u = -v := by
  rw [phaselessDist_def, min_eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl (sub_eq_zero.mp (norm_eq_zero.mp h))
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp h))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩

/-- Positive homogeneity of phaseless distance under scalar multiplication. -/
theorem phaselessDist_smul {n : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist (c • u) (c • v) = |c| * phaselessDist u v := by
  simp only [phaselessDist_def, ← smul_sub, ← smul_add, norm_smul, Real.norm_eq_abs,
    mul_min_of_nonneg _ _ (abs_nonneg c)]

/-- Inner-product expansion of the squared phaseless distance:
`phaselessDist u v ^ 2 = ‖u‖ ^ 2 - 2 * |⟪u, v⟫| + ‖v‖ ^ 2`. -/
theorem phaselessDist_sq_eq {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    phaselessDist u v ^ 2 = ‖u‖ ^ 2 - 2 * |⟪u, v⟫| + ‖v‖ ^ 2 := by
  rw [phaselessDist_def]
  rcases le_total 0 ⟪u, v⟫ with huv | huv
  · have hle : ‖u - v‖ ≤ ‖u + v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real]
      linarith
    rw [min_eq_left hle, norm_sub_sq_real, abs_of_nonneg huv]
  · have hle : ‖u + v‖ ≤ ‖u - v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real]
      linarith
    rw [min_eq_right hle, norm_add_sq_real, abs_of_nonpos huv]
    ring

/-- Squared phaseless distance for equal-norm vectors `‖x₀‖ = ‖x‖`. -/
theorem phaselessDist_sq_eq_of_norm_eq {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (h : ‖x₀‖ = ‖x‖) :
    phaselessDist x₀ x ^ 2 = 2 * ‖x‖ ^ 2 - 2 * |⟪x₀, x⟫| := by
  rw [phaselessDist_sq_eq, h]
  ring

end ExpectationsAndDistance

end Papers.arxiv_2502_13263
