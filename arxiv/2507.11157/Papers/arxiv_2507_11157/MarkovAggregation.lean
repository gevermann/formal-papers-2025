module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, "Finding the Smallest
   Possible Exact Aggregation of a Markov Chain", arXiv:2507.11157v1,
   https://arxiv.org/abs/2507.11157v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MixingCutoff.ContinuousChain
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Markov Chains, Exact Aggregations, Error Bounds, and CTMC Uniformization

Formalization of Sections 2.1, 2.2, and 4.2 of Patrick Sonnentag,
*"Finding the Smallest Possible Exact Aggregation of a Markov Chain"* (`arXiv:2507.11157v1`):

- **Discrete-time Markov chains and transient distributions (§2.1)**: bridged to
  `TauCeti.Probability.IsMarkovChain`, `TauCeti.Probability.markovChainLaw`,
  `Matrix.rowStochastic.toKernel`, `ProbabilityTheory.IsStochasticMatrix.toRowStochastic`,
  `ProbabilityTheory.IsStochasticMatrix`, `ProbabilityTheory.IsProbDist`, and
  `ProbabilityTheory.IsStationaryMeasure` (`prop:ksteptransdistr`).
- **State space aggregations and exactness (§2.1)**: `MarkovAggregation`, `aggrTransDistr`,
  `approxTransDistr`, `IsAggrStatDistr`, `IsDynExact`, `IsExact`,
  `exact_aggr_implies_k_exact`, and `k_exact_aggr_almost_implies_exact`.
- **Maximum absolute row sum norm and error bounds (§2.2)**: Mathlib's `Matrix.linfty_opNorm`
  and `PaperLib`'s `Matrix.vecL1Norm`, norm properties (`prop_inf_norm_is_norm`), the `ℓ₁`
  vector–matrix bound (`prop:1-norm-inequ`), step-wise error `errorVec`/`errorNorm₁`, and both
  transient error bounds (`prop:bounds-support`, `prop:specific-error-bound`,
  `prop:general-error-bound`).
- **CTMC uniformization bridge (§4.2)** and the 4-state Markov chain example
  (`fig:ex-markov-chain`).

## Main declarations

- `transientDistr`, `prop_ksteptransdistr_of_isMarkovChain`, `prop_ksteptransdistr_of_hasLaw`,
  `exists_dtmc_realization`, `IsStationaryDistr`.
- `MarkovAggregation`, `aggrTransDistr`, `approxTransDistr`, `approxStatDistr`,
  `IsAggrStatDistr`, `IsDynExact`, `IsExact`, `exact_aggr_implies_k_exact`,
  `exact_aggr_implies_k_exact_of_isAggrStatDistr`, `k_exact_aggr_almost_implies_exact`.
- `prop_inf_norm_is_norm`, `absMatrix`, `prop_one_norm_inequ`, `errorVec`, `errorNorm₁`,
  `prop_bounds_support`, `prop_specific_error_bound`, `prop_general_error_bound`.
- `uniformized_ctmc_isStochasticMatrix`, `uniformized_ctmc_isStationaryMeasure_iff`,
  `exampleChainFour`, `isStochasticMatrix_exampleChainFour`.

## Source correspondence

- `main.tex` (`arXiv:2507.11157v1`), §§2.1–2.2 and §4.2:
  `def:initandtransdistr`, `prop:ksteptransdistr`, `def:statdistr`, `def:markov-chain-aggr`,
  `def:aggr-trans-distr`, `def:approx-trans-distr`, `def:aggrstatdistr`, `def:dyn-exact-aggr`,
  `prop:exact-aggr-implies-k-exact`, `prop:k-exact-aggr-almost-implies-exact`,
  `def:max-row-sum-norm`, `prop:inf-norm-is-norm`, `prop:1-norm-inequ`, `def:error-k-vec`,
  `prop:bounds-support`, `prop:specific-error-bound`, `prop:general-error-bound`,
  `fig:ex-markov-chain`, and CTMC uniformization (`§4.2`).
-/

@[expose] public section

namespace Papers.arxiv_2507_11157

open MeasureTheory Matrix PaperLib ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Discrete-Time Markov Chains and Transient Distributions (§2.1) -/

section DTMC

/-- The `k`-step transient distribution row vector `p_k = p₀ ᵥ* P ^ k` associated to an initial
distribution `p₀ : S → ℝ` and transition matrix `P : Matrix S S ℝ`. -/
def transientDistr {S : Type*} [Fintype S] [DecidableEq S]
    (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) : S → ℝ :=
  p₀ ᵥ* P ^ k

theorem transientDistr_def {S : Type*} [Fintype S] [DecidableEq S]
    (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) :
    transientDistr p₀ P k = p₀ ᵥ* P ^ k := rfl

@[simp]
theorem transientDistr_zero {S : Type*} [Fintype S] [DecidableEq S]
    (p₀ : S → ℝ) (P : Matrix S S ℝ) :
    transientDistr p₀ P 0 = p₀ := by
  simp [transientDistr]

@[simp]
theorem transientDistr_succ {S : Type*} [Fintype S] [DecidableEq S]
    (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) :
    transientDistr p₀ P (k + 1) = transientDistr p₀ P k ᵥ* P := by
  rw [transientDistr, pow_succ, ← Matrix.vecMul_vecMul, transientDistr]

/-- Preserving probability distributions along a stochastic transition matrix. -/
theorem isProbDist_vecMul {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p)
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) : IsProbDist (p ᵥ* P) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.nonneg i) (hP.nonneg i j), ?_⟩
  calc
    ∑ j : S, (p ᵥ* P) j = ∑ j : S, ∑ i : S, p i * P i j := by simp [Matrix.vecMul, dotProduct]
    _ = ∑ i : S, p i * ∑ j : S, P i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : S, p i := by simp [hP.row_sum]
    _ = 1 := hp.sum_eq_one

/-- Every `k`-step transient distribution `p₀ ᵥ* P ^ k` is a probability distribution. -/
theorem isProbDist_transientDistr {S : Type*} [Fintype S] [DecidableEq S]
    {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (k : ℕ) : IsProbDist (transientDistr p₀ P k) := by
  induction k with
  | zero => simpa using hp₀
  | succ k ih => rw [transientDistr_succ]; exact isProbDist_vecMul ih hP

/-- Probabilistic `k`-step transient distribution theorem (`prop:ksteptransdistr`) for any
homogeneous Markov chain `X : ℕ → Ω → S` relative to a filtration `ℱ` with transition matrix `P`
and initial distribution `p₀`. -/
theorem prop_ksteptransdistr_of_isMarkovChain {S Ω : Type*} [Fintype S] [DecidableEq S]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSingletonClass S]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (hinit : μ.map (X 0) = hp₀.toPMF.toMeasure)
    (hmarkov : TauCeti.Probability.IsMarkovChain ℱ X
      (Matrix.rowStochastic.toKernel hP.toRowStochastic) μ)
    (k : ℕ) (j : S) :
    μ.real (X k ⁻¹' {j}) = transientDistr p₀ P k j := by
  set κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have hcond := hmarkov.condExp_indicator_add 0 k (measurableSet_singleton j)
  simp only [zero_add] at hcond
  have hint_lhs :
      ∫ ω, μ[(X k ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | ℱ 0] ω ∂μ =
        μ.real (X k ⁻¹' {j}) := by
    have hm_k : Measurable (X k) := hmarkov.adapted.measurable
    rw [integral_condExp (ℱ.le 0),
      integral_indicator_const (1 : ℝ) (hm_k (MeasurableSet.singleton j)),
      smul_eq_mul, mul_one]
  have hint_rhs :
      ∫ ω, ((κ ^ k) (X 0 ω)).real {j} ∂μ =
        ∑ i : S, p₀ i * ((κ ^ k) i).real {j} := by
    have hm : Measurable (fun x : S ↦ ((κ ^ k) x).real {j}) :=
      (Kernel.measurable_coe _ (measurableSet_singleton j)).ennreal_toReal
    have hm0 : Measurable (X 0) := hmarkov.adapted.measurable
    have hmap : ∫ ω, ((κ ^ k) (X 0 ω)).real {j} ∂μ =
        ∫ x, ((κ ^ k) x).real {j} ∂(μ.map (X 0)) :=
      (integral_map hm0.aemeasurable hm.aestronglyMeasurable).symm
    rw [hmap, hinit, integral_fintype]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ _
        (MeasurableSet.singleton i), IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp₀.nonneg i),
        mul_comm]
    · exact Integrable.of_finite
  have hmat_entry : ∀ i : S, ((κ ^ k) i).real {j} = (P ^ k) i j := fun i ↦ by
    have hpow := Matrix.rowStochastic.toKernel_pow hP.toRowStochastic k
    have hk : (κ ^ k) i {j} = (((hP.toRowStochastic ^ k).val i j : ℝ≥0) : ℝ≥0∞) := by
      rw [← hpow]
      exact Matrix.rowStochastic.toKernel_apply_singleton _ i j
    rw [Measure.real_def, hk, ENNReal.coe_toReal]
    have hcoe : ∀ (r : ℕ) (a b : S),
        (((hP.toRowStochastic ^ r).val a b : ℝ≥0) : ℝ) = (P ^ r) a b := by
      intro r
      induction r with
      | zero =>
        intro a b
        simp only [pow_zero, Submonoid.coe_one, Matrix.one_apply]
        split_ifs <;> simp
      | succ r ih =>
        intro a b
        rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, pow_succ, Matrix.mul_apply,
          NNReal.coe_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [NNReal.coe_mul, ih a l, hP.toRowStochastic_apply]
    exact hcoe k i j
  have heq_int :
      ∫ ω, μ[(X k ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) | ℱ 0] ω ∂μ =
        ∫ ω, ((κ ^ k) (X 0 ω)).real {j} ∂μ :=
    integral_congr_ae hcond
  rw [hint_lhs, hint_rhs] at heq_int
  rw [heq_int, transientDistr_def, Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hmat_entry i]

/-- Law-based `k`-step transient distribution identity via `TauCeti.Probability.markovChainLaw`
(`prop:ksteptransdistr`). -/
theorem prop_ksteptransdistr_of_hasLaw {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {X : ℕ → Ω → S} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (hX : HasLaw (fun ω n ↦ X n ω)
      (TauCeti.Probability.markovChainLaw hp₀.toPMF.toMeasure
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)) μ)
    (hXm : ∀ n, Measurable (X n)) (k : ℕ) (j : S) :
    μ.real (X k ⁻¹' {j}) = transientDistr p₀ P k j := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n ↦ MeasurableSpace.comap (fun ω (i : Fin (n + 1)) ↦ X i ω) inferInstance,
     fun {m n} hmn s hs ↦ by
       rcases hs with ⟨t, ht, rfl⟩
       let proj : (Fin (n + 1) → S) → (Fin (m + 1) → S) :=
         fun f i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hmn)⟩
       have hp : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
       exact ⟨proj ⁻¹' t, hp ht, rfl⟩,
     fun n s hs ↦ by
       rcases hs with ⟨t, ht, rfl⟩
       exact (Measurable.of_eval fun (i : Fin (n + 1)) ↦ hXm i.1) ht⟩
  have : Nonempty S := hp₀.nonempty
  have hmc : TauCeti.Probability.IsMarkovChain ℱ X κ μ := by
    have hmap : Measure.map (fun ω n ↦ X n ω) μ =
        TauCeti.Probability.markovChainLaw hp₀.toPMF.toMeasure κ := hX.map_eq
    have hpref : ∀ n, μ.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
        TauCeti.Probability.prefixLaw μ X (n + 1) ⊗ₘ κ.comap
          (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) (measurable_pi_apply _) := by
      intro n
      have hcoord := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
        hp₀.toPMF.toMeasure κ n
      have hpre1 :
          (Measure.map (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) μ) =
            (TauCeti.Probability.markovChainLaw hp₀.toPMF.toMeasure κ).map
              (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) := by
        rw [← hmap, Measure.map_map]
        · rfl
        · exact Measurable.prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
            (measurable_pi_apply _)
        · exact Measurable.of_eval hXm
      have hpre2 : TauCeti.Probability.prefixLaw μ X (n + 1) =
          (TauCeti.Probability.markovChainLaw hp₀.toPMF.toMeasure κ).map
            (fun x : ℕ → S ↦ fun i : Fin (n + 1) ↦ x i.1) := by
        rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def, ← hmap,
          Measure.map_map]
        · rfl
        · exact Measurable.of_eval fun _ ↦ measurable_pi_apply _
        · exact Measurable.of_eval hXm
      rw [hpre1, hpre2, hcoord]
    exact (TauCeti.Probability.isMarkovChain_iff_prefix_recursion (ℱ := ℱ) (X := X) (κ := κ)
      (μ := μ) (fun _ ↦ rfl)).mpr hpref
  have hinit : μ.map (X 0) = hp₀.toPMF.toMeasure := by
    have hev := (ProbabilityTheory.HasLaw.eval_markovChainLaw hp₀.toPMF.toMeasure κ hX 0).map_eq
    simpa [pow_zero, Kernel.one_def] using hev
  exact prop_ksteptransdistr_of_isMarkovChain hP hp₀ hinit hmc k j

/-- Every finite stochastic matrix and initial probability distribution admit a concrete DTMC
realization on canonical path space satisfying `prop_ksteptransdistr_of_isMarkovChain`. -/
theorem exists_dtmc_realization {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) :
    let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
    let μ := TauCeti.Probability.markovChainLaw hp₀.toPMF.toMeasure κ
    IsProbabilityMeasure μ ∧
      μ.map (fun ω : ℕ → S ↦ ω 0) = hp₀.toPMF.toMeasure ∧
      TauCeti.Probability.IsMarkovChain Filtration.piLE (fun n (ω : ℕ → S) ↦ ω n) κ μ ∧
      ∀ k j, μ.real {ω | ω k = j} = transientDistr p₀ P k j := by
  intro κ μ
  have hinit : μ.map (fun ω : ℕ → S ↦ ω 0) = hp₀.toPMF.toMeasure :=
    TauCeti.Probability.markovChainLaw_map_eval_zero hp₀.toPMF.toMeasure κ
  have hmc := TauCeti.Probability.isMarkovChain_markovChainLaw hp₀.toPMF.toMeasure κ
  refine ⟨inferInstance, hinit, hmc, fun k j ↦ ?_⟩
  exact prop_ksteptransdistr_of_isMarkovChain hP hp₀ hinit hmc k j

/-- Stationary distribution predicate (`def:statdistr`): `p` is a probability distribution
satisfying `p ᵥ* P = p` (`IsStationaryMeasure P p`). -/
def IsStationaryDistr {S : Type*} [Fintype S] (P : Matrix S S ℝ) (p : S → ℝ) : Prop :=
  IsProbDist p ∧ p ᵥ* P = p

@[simp]
theorem isStationaryDistr_iff {S : Type*} [Fintype S] (P : Matrix S S ℝ) (p : S → ℝ) :
    IsStationaryDistr P p ↔ IsProbDist p ∧ IsStationaryMeasure P p :=
  Iff.rfl

end DTMC

/-! ### 2. State Space Aggregations and Exactness (§2.1) -/

section Aggregation

/-- State space aggregation of dimension `m` (`def:markov-chain-aggr`): aggregated step matrix
`Π ∈ ℝ^{m × m}`, disaggregation matrix `A ∈ ℝ^{m × S}`, and aggregated initial vector `π₀ ∈ ℝ^m`.
Note that `Π`, `A`, and `π₀` are arbitrary real matrices/vectors (not required to be stochastic
or probability distributions). -/
@[ext]
structure MarkovAggregation (S : Type*) (m : ℕ) where
  /-- Aggregated transition / step matrix `Π ∈ ℝ^{m × m}`. -/
  stepMatrix : Matrix (Fin m) (Fin m) ℝ
  /-- Disaggregation matrix `A ∈ ℝ^{m × S}`. -/
  disaggMatrix : Matrix (Fin m) S ℝ
  /-- Aggregated initial vector `π₀ ∈ ℝ^m`. -/
  initVec : Fin m → ℝ

/-- The `k`-step aggregated transient distribution `π_kᵀ = π₀ᵀ Π^k` (`def:aggr-trans-distr`). -/
def aggrTransDistr {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (k : ℕ) : Fin m → ℝ :=
  agg.initVec ᵥ* agg.stepMatrix ^ k

theorem aggrTransDistr_def {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (k : ℕ) :
    aggrTransDistr agg k = agg.initVec ᵥ* agg.stepMatrix ^ k := rfl

@[simp]
theorem aggrTransDistr_zero {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) :
    aggrTransDistr agg 0 = agg.initVec := by
  simp [aggrTransDistr]

@[simp]
theorem aggrTransDistr_succ {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (k : ℕ) :
    aggrTransDistr agg (k + 1) = aggrTransDistr agg k ᵥ* agg.stepMatrix := by
  rw [aggrTransDistr, pow_succ, ← Matrix.vecMul_vecMul, aggrTransDistr]

/-- The `k`-step approximated transient distribution `p̃_kᵀ = π_kᵀ A` (`def:approx-trans-distr`). -/
def approxTransDistr {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (k : ℕ) : S → ℝ :=
  aggrTransDistr agg k ᵥ* agg.disaggMatrix

theorem approxTransDistr_def {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (k : ℕ) :
    approxTransDistr agg k = aggrTransDistr agg k ᵥ* agg.disaggMatrix := rfl

/-- The approximated stationary vector `p̃ᵀ = πᵀ A` (`def:aggrstatdistr`). -/
def approxStatDistr {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (π : Fin m → ℝ) : S → ℝ :=
  π ᵥ* agg.disaggMatrix

theorem approxStatDistr_def {S : Type*} {m : ℕ} (agg : MarkovAggregation S m) (π : Fin m → ℝ) :
    approxStatDistr agg π = π ᵥ* agg.disaggMatrix := rfl

/-- An aggregated stationary distribution `π ∈ ℝ^m` satisfies `πᵀ Π = πᵀ` and `‖πᵀ A‖₁ = 1`
(`def:aggrstatdistr`). -/
def IsAggrStatDistr {S : Type*} [Fintype S] {m : ℕ} (agg : MarkovAggregation S m)
    (π : Fin m → ℝ) : Prop :=
  π ᵥ* agg.stepMatrix = π ∧ Matrix.vecL1Norm (approxStatDistr agg π) = 1

@[simp]
theorem isAggrStatDistr_iff {S : Type*} [Fintype S] {m : ℕ} (agg : MarkovAggregation S m)
    (π : Fin m → ℝ) :
    IsAggrStatDistr agg π ↔ π ᵥ* agg.stepMatrix = π ∧ ∑ i : S, |(π ᵥ* agg.disaggMatrix) i| = 1 :=
  by simp [IsAggrStatDistr, Matrix.vecL1Norm_def, approxStatDistr_def]

/-- An aggregation is dynamic-exact if `Π A = A P` (`def:dyn-exact-aggr`). -/
def IsDynExact {S : Type*} [Fintype S] {m : ℕ} (P : Matrix S S ℝ)
    (agg : MarkovAggregation S m) : Prop :=
  agg.stepMatrix * agg.disaggMatrix = agg.disaggMatrix * P

@[simp]
theorem isDynExact_iff {S : Type*} [Fintype S] {m : ℕ} (P : Matrix S S ℝ)
    (agg : MarkovAggregation S m) :
    IsDynExact P agg ↔ agg.stepMatrix * agg.disaggMatrix = agg.disaggMatrix * P := Iff.rfl

/-- An aggregation is exact if it is dynamic-exact and `π₀ᵀ A = p₀ᵀ` (`def:dyn-exact-aggr`). -/
def IsExact {S : Type*} [Fintype S] {m : ℕ} (P : Matrix S S ℝ) (p₀ : S → ℝ)
    (agg : MarkovAggregation S m) : Prop :=
  IsDynExact P agg ∧ agg.initVec ᵥ* agg.disaggMatrix = p₀

@[simp]
theorem isExact_iff {S : Type*} [Fintype S] {m : ℕ} (P : Matrix S S ℝ) (p₀ : S → ℝ)
    (agg : MarkovAggregation S m) :
    IsExact P p₀ agg ↔
      agg.stepMatrix * agg.disaggMatrix = agg.disaggMatrix * P ∧
        agg.initVec ᵥ* agg.disaggMatrix = p₀ := Iff.rfl

/-- Dynamic-exactness transfers matrix powers across the disaggregation matrix. -/
theorem IsDynExact.pow_mul {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} {agg : MarkovAggregation S m}
    (h : IsDynExact P agg) (k : ℕ) :
    agg.stepMatrix ^ k * agg.disaggMatrix = agg.disaggMatrix * P ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- Transient distribution agreement for exact aggregations without requiring an aggregated
stationary vector. -/
theorem IsExact.approxTransDistr_eq {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} {p₀ : S → ℝ} {agg : MarkovAggregation S m} (hex : IsExact P p₀ agg)
    (k : ℕ) : approxTransDistr agg k = transientDistr p₀ P k := by
  induction k with
  | zero => simpa [approxTransDistr, aggrTransDistr, transientDistr] using hex.2
  | succ k ih =>
    rw [approxTransDistr, aggrTransDistr_succ, Matrix.vecMul_vecMul, hex.1,
      ← Matrix.vecMul_vecMul, ← approxTransDistr, ih, transientDistr_succ]

/-- `prop:exact-aggr-implies-k-exact`: any exact aggregation reproduces every `k`-step transient
distribution (`π₀ᵀ Π^k A = p₀ᵀ P^k`), and any `π` with `πᵀ Π = πᵀ` induces an invariant
`p̃ᵀ P = p̃ᵀ`. -/
theorem exact_aggr_implies_k_exact {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} {p₀ : S → ℝ} {agg : MarkovAggregation S m} (hex : IsExact P p₀ agg)
    {π : Fin m → ℝ} (hπ : π ᵥ* agg.stepMatrix = π) :
    (∀ k : ℕ, approxTransDistr agg k = transientDistr p₀ P k) ∧
      approxStatDistr agg π ᵥ* P = approxStatDistr agg π := by
  refine ⟨hex.approxTransDistr_eq, ?_⟩
  rw [approxStatDistr, Matrix.vecMul_vecMul, ← hex.1, ← Matrix.vecMul_vecMul, hπ]

/-- Variant of `prop:exact-aggr-implies-k-exact` assuming `IsAggrStatDistr agg π`. -/
theorem exact_aggr_implies_k_exact_of_isAggrStatDistr {S : Type*} [Fintype S] [DecidableEq S]
    {m : ℕ} {P : Matrix S S ℝ} {p₀ : S → ℝ} {agg : MarkovAggregation S m}
    (hex : IsExact P p₀ agg) {π : Fin m → ℝ} (hπ : IsAggrStatDistr agg π) :
    (∀ k : ℕ, approxTransDistr agg k = transientDistr p₀ P k) ∧
      approxStatDistr agg π ᵥ* P = approxStatDistr agg π :=
  exact_aggr_implies_k_exact hex hπ.1

/-- `prop:k-exact-aggr-almost-implies-exact`: if `π₀ᵀ Π^k A = p₀ᵀ P^k` for all `k` and there are
`m` indices `i₀, ..., i_{m-1}` whose aggregated vectors `π_{i_r}` are linearly independent, then
the aggregation is exact. -/
theorem k_exact_aggr_almost_implies_exact {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} {p₀ : S → ℝ} {agg : MarkovAggregation S m}
    (hall : ∀ k : ℕ, approxTransDistr agg k = transientDistr p₀ P k)
    (idx : Fin m → ℕ)
    (hlin : LinearIndependent ℝ (fun r : Fin m ↦ aggrTransDistr agg (idx r))) :
    IsExact P p₀ agg := by
  have hzero_vec : ∀ k : ℕ,
      aggrTransDistr agg k ᵥ* (agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P) = 0 := by
    intro k
    have hk := hall k
    have hk1 := hall (k + 1)
    rw [Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, ← aggrTransDistr_succ, ← approxTransDistr, hk1,
      ← Matrix.vecMul_vecMul, ← approxTransDistr, hk, ← transientDistr_succ, sub_self]
  refine ⟨?_, by simpa [approxTransDistr, aggrTransDistr, transientDistr] using hall 0⟩
  let D : Matrix (Fin m) S ℝ := agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P
  apply sub_eq_zero.mp
  change D = 0
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · ext i; exact Fin.elim0 i
  · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have hspan : Submodule.span ℝ (Set.range fun r : Fin m ↦ aggrTransDistr agg (idx r)) = ⊤ :=
      hlin.span_eq_top_of_card_eq_finrank (by simp)
    ext i j
    have hi_mem : (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈
        Submodule.span ℝ (Set.range fun r : Fin m ↦ aggrTransDistr agg (idx r)) := by
      rw [hspan]; exact Submodule.mem_top
    have hmul : ∀ v ∈ Submodule.span ℝ (Set.range fun r : Fin m ↦ aggrTransDistr agg (idx r)),
        v ᵥ* D = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [Matrix.add_vecMul, hx, hy, add_zero]) (fun c _ _ hx ↦ by
        rw [Matrix.smul_vecMul, hx, smul_zero]) hv
      rintro _ ⟨r, rfl⟩
      exact hzero_vec (idx r)
    have hrow := congr_fun (hmul (Pi.single i 1) hi_mem) j
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hrow

end Aggregation

/-! ### 3. Maximum Absolute Row Sum Norm and Error Bounds (§2.2) -/

section NormsAndBounds

open scoped Matrix.Norms.Operator

/-- `prop:inf-norm-is-norm`: Mathlib's `Matrix.linfty_opNorm` (`‖M‖` under `Matrix.Norms.Operator`,
matching `def:max-row-sum-norm`) satisfies the norm axioms and is submultiplicative. -/
theorem prop_inf_norm_is_norm {S T U : Type*} [Fintype S] [Fintype T] [Fintype U]
    (M₁ : Matrix S T ℝ) (M₂ : Matrix T U ℝ) :
    0 ≤ ‖M₁‖ ∧ (‖M₁‖ = 0 ↔ M₁ = 0) ∧
      (∀ c : ℝ, ‖c • M₁‖ = |c| * ‖M₁‖) ∧
      (∀ M₃ : Matrix S T ℝ, ‖M₁ + M₃‖ ≤ ‖M₁‖ + ‖M₃‖) ∧
      ‖M₁ * M₂‖ ≤ ‖M₁‖ * ‖M₂‖ :=
  ⟨norm_nonneg M₁, norm_eq_zero, fun c ↦ by rw [norm_smul, Real.norm_eq_abs],
    fun M₃ ↦ norm_add_le M₁ M₃, Matrix.linfty_opNorm_mul M₁ M₂⟩

/-- Entrywise absolute value of a matrix. -/
def absMatrix {S T : Type*} (M : Matrix S T ℝ) : Matrix S T ℝ := Matrix.of fun i j ↦ |M i j|

@[simp]
theorem absMatrix_apply {S T : Type*} (M : Matrix S T ℝ) (i : S) (j : T) :
    absMatrix M i j = |M i j| := rfl

/-- `prop:1-norm-inequ`: `‖vᵀ M‖₁ ≤ ⟨|v|, |M| · 1_m⟩ ≤ ‖v‖₁ · ‖M‖_∞`. -/
theorem prop_one_norm_inequ {S T : Type*} [Fintype S] [Fintype T]
    (v : S → ℝ) (M : Matrix S T ℝ) :
    Matrix.vecL1Norm (v ᵥ* M) ≤ dotProduct (fun i ↦ |v i|) ((absMatrix M) *ᵥ (fun _ ↦ (1 : ℝ))) ∧
      dotProduct (fun i ↦ |v i|) ((absMatrix M) *ᵥ (fun _ ↦ (1 : ℝ))) ≤
        Matrix.vecL1Norm v * ‖M‖ := by
  have h1 : Matrix.vecL1Norm (v ᵥ* M) ≤
      dotProduct (fun i ↦ |v i|) ((absMatrix M) *ᵥ (fun _ ↦ (1 : ℝ))) := by
    calc
      Matrix.vecL1Norm (v ᵥ* M) = ∑ j : T, |(v ᵥ* M) j| := Matrix.vecL1Norm_def _
      _ = ∑ j : T, |∑ i : S, v i * M i j| := by simp [Matrix.vecMul, dotProduct]
      _ ≤ ∑ j : T, ∑ i : S, |v i * M i j| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : S, |v i| * ∑ j : T, |M i j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul (v i) (M i j)
      _ = dotProduct (fun i ↦ |v i|) ((absMatrix M) *ᵥ (fun _ ↦ (1 : ℝ))) := by
        simp [dotProduct, Matrix.mulVec]
  refine ⟨h1, ?_⟩
  have hrow : ∀ i : S, ∑ j : T, |M i j| ≤ ‖M‖ := fun i ↦ by
    rw [Matrix.linfty_opNorm_def]
    have hnn : (∑ j : T, ‖M i j‖₊) ≤
        Finset.univ.sup (fun k : S ↦ ∑ j : T, ‖M k j‖₊ : S → ℝ≥0) :=
      Finset.le_sup (f := fun k : S ↦ ∑ j : T, ‖M k j‖₊) (Finset.mem_univ i)
    have hcoe : ((∑ j : T, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
        ((Finset.univ.sup (fun k : S ↦ ∑ j : T, ‖M k j‖₊ : S → ℝ≥0) : ℝ≥0) : ℝ) := hnn
    simpa [Real.norm_eq_abs] using hcoe
  calc
    dotProduct (fun i ↦ |v i|) ((absMatrix M) *ᵥ (fun _ ↦ (1 : ℝ)))
        = ∑ i : S, |v i| * ∑ j : T, |M i j| := by simp [dotProduct, Matrix.mulVec]
    _ ≤ ∑ i : S, |v i| * ‖M‖ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
    _ = Matrix.vecL1Norm v * ‖M‖ := by rw [← Finset.sum_mul, Matrix.vecL1Norm_def]

/-- Error vector `e_k = p̃_k - p_k` after `k` steps (`def:error-k-vec`). -/
def errorVec {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (agg : MarkovAggregation S m) (k : ℕ) : S → ℝ :=
  approxTransDistr agg k - transientDistr p₀ P k

/-- Error norm `‖e_k‖₁` after `k` steps (`def:error-k-vec`). -/
noncomputable def errorNorm₁ {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (agg : MarkovAggregation S m) (k : ℕ) : ℝ :=
  Matrix.vecL1Norm (errorVec P p₀ agg k)

theorem errorNorm₁_def {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (P : Matrix S S ℝ) (p₀ : S → ℝ) (agg : MarkovAggregation S m) (k : ℕ) :
    errorNorm₁ P p₀ agg k = ∑ i : S, |approxTransDistr agg k i - transientDistr p₀ P k i| :=
  rfl

/-- `prop:bounds-support`: one-step recursive upper bounds on `‖e_{k+1}‖₁`. -/
theorem prop_bounds_support {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (p₀ : S → ℝ)
    (agg : MarkovAggregation S m) (k : ℕ) :
    errorNorm₁ P p₀ agg (k + 1) ≤
      errorNorm₁ P p₀ agg k +
        dotProduct (fun i ↦ |aggrTransDistr agg k i|)
          ((absMatrix (agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P)) *ᵥ
            (fun _ ↦ (1 : ℝ))) ∧
      errorNorm₁ P p₀ agg (k + 1) ≤
        errorNorm₁ P p₀ agg k +
          Matrix.vecL1Norm (aggrTransDistr agg k) *
            ‖agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P‖ := by
  set D : Matrix (Fin m) S ℝ := agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P
  have hsplit : errorVec P p₀ agg (k + 1) =
      errorVec P p₀ agg k ᵥ* P + aggrTransDistr agg k ᵥ* D := by
    simp only [errorVec, approxTransDistr, transientDistr, aggrTransDistr_succ, pow_succ,
      Matrix.sub_vecMul, Matrix.vecMul_sub, Matrix.vecMul_vecMul, D]
    abel
  have hstep : errorNorm₁ P p₀ agg (k + 1) ≤
      Matrix.vecL1Norm (errorVec P p₀ agg k ᵥ* P) +
        Matrix.vecL1Norm (aggrTransDistr agg k ᵥ* D) := by
    rw [errorNorm₁, hsplit]
    exact Matrix.vecL1Norm_add_le _ _
  have heP : Matrix.vecL1Norm (errorVec P p₀ agg k ᵥ* P) ≤ errorNorm₁ P p₀ agg k := by
    have h1 := (prop_one_norm_inequ (errorVec P p₀ agg k) P).1.trans
      (prop_one_norm_inequ (errorVec P p₀ agg k) P).2
    exact h1.trans (mul_le_of_le_one_right (Matrix.vecL1Norm_nonneg _)
      (Matrix.linfty_opNorm_le_one_of_isStochasticMatrix hP))
  have hD := prop_one_norm_inequ (aggrTransDistr agg k) D
  exact ⟨hstep.trans (add_le_add heP hD.1),
    hstep.trans (add_le_add heP (hD.1.trans hD.2))⟩

/-- `prop:specific-error-bound`: cumulative dot-product error bound after `k` steps. -/
theorem prop_specific_error_bound {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (p₀ : S → ℝ)
    (agg : MarkovAggregation S m) (k : ℕ) :
    errorNorm₁ P p₀ agg k ≤
      errorNorm₁ P p₀ agg 0 +
        ∑ j ∈ Finset.range k,
          dotProduct (fun i ↦ |aggrTransDistr agg j i|)
            ((absMatrix (agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P)) *ᵥ
              (fun _ ↦ (1 : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (prop_bounds_support hP p₀ agg k).1.trans (add_le_add ih le_rfl)

/-- `prop:general-error-bound`: closed-form geometric error bound using `‖Π‖_∞`. -/
theorem prop_general_error_bound {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (p₀ : S → ℝ)
    (agg : MarkovAggregation S m) (k : ℕ) :
    errorNorm₁ P p₀ agg k ≤
      errorNorm₁ P p₀ agg 0 +
        Matrix.vecL1Norm agg.initVec *
          ‖agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P‖ *
          (if ‖agg.stepMatrix‖ ≠ 1 then
            (‖agg.stepMatrix‖ ^ k - 1) / (‖agg.stepMatrix‖ - 1)
          else (k : ℝ)) := by
  set nStep := ‖agg.stepMatrix‖
  set eD := ‖agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P‖
  have hpi : ∀ j : ℕ,
      Matrix.vecL1Norm (aggrTransDistr agg j) ≤ Matrix.vecL1Norm agg.initVec * nStep ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [aggrTransDistr_succ, pow_succ, ← mul_assoc]
      have h1 := (prop_one_norm_inequ (aggrTransDistr agg j) agg.stepMatrix).1.trans
        (prop_one_norm_inequ (aggrTransDistr agg j) agg.stepMatrix).2
      exact h1.trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  induction k with
  | zero => simp [nStep]
  | succ k ih =>
    have hstep := (prop_bounds_support hP p₀ agg k).2
    have hterm : Matrix.vecL1Norm (aggrTransDistr agg k) * eD ≤
        Matrix.vecL1Norm agg.initVec * eD * nStep ^ k := by
      have h' := mul_le_mul_of_nonneg_right (hpi k)
        (norm_nonneg (agg.stepMatrix * agg.disaggMatrix - agg.disaggMatrix * P))
      linarith
    have hgeom : (if nStep ≠ 1 then (nStep ^ k - 1) / (nStep - 1) else (k : ℝ)) + nStep ^ k =
        if nStep ≠ 1 then (nStep ^ (k + 1) - 1) / (nStep - 1) else ((k + 1 : ℕ) : ℝ) := by
      split_ifs with hne
      · have hsub : nStep - 1 ≠ 0 := sub_ne_zero.mpr hne
        field_simp [hsub]
        ring
      · push Not at hne
        simp [hne]
    calc
      errorNorm₁ P p₀ agg (k + 1) ≤
          errorNorm₁ P p₀ agg k + Matrix.vecL1Norm (aggrTransDistr agg k) * eD := hstep
      _ ≤ (errorNorm₁ P p₀ agg 0 + Matrix.vecL1Norm agg.initVec * eD *
            (if nStep ≠ 1 then (nStep ^ k - 1) / (nStep - 1) else (k : ℝ))) +
            Matrix.vecL1Norm agg.initVec * eD * nStep ^ k := add_le_add ih hterm
      _ = errorNorm₁ P p₀ agg 0 + Matrix.vecL1Norm agg.initVec * eD *
            ((if nStep ≠ 1 then (nStep ^ k - 1) / (nStep - 1) else (k : ℝ)) + nStep ^ k) := by
          ring
      _ = errorNorm₁ P p₀ agg 0 + Matrix.vecL1Norm agg.initVec * eD *
            (if nStep ≠ 1 then (nStep ^ (k + 1) - 1) / (nStep - 1) else ((k + 1 : ℕ) : ℝ)) := by
          rw [hgeom]

end NormsAndBounds

/-! ### 4. CTMC Uniformization Bridge (§4.2) and Illustrative 4-State Chain -/

section UniformizationAndExamples

/-- Uniformization of a CTMC generator matrix `Q` (`§4.2`, eq. `P = I_n + (1/γ) Q`):
for any rate `γ > 0` with `γ ≥ max_i |Q i i|`, `Matrix.uniformizedChain Q γ` is row-stochastic. -/
theorem uniformized_ctmc_isStochasticMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {γ : ℝ} (hγ : 0 < γ) (hbound : ∀ i : S, |Q i i| ≤ γ) :
    IsStochasticMatrix (Matrix.uniformizedChain Q γ) := by
  refine Matrix.isStochasticMatrix_uniformizedChain hQ hγ fun i ↦ ?_
  rw [hQ.departureRate_eq_neg_diag i]
  have hneg : Q i i ≤ 0 := hQ.diag_nonpos i
  simpa [abs_of_nonpos hneg] using hbound i

/-- Stationary distributions of a uniformized chain `Matrix.uniformizedChain Q γ` coincide with
stationary vectors `π ᵥ* Q = 0` of the CTMC generator `Q` (`§4.2`). -/
theorem uniformized_ctmc_isStationaryMeasure_iff {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) {γ : ℝ} (hγ : γ ≠ 0) (π : S → ℝ) :
    IsStationaryMeasure (Matrix.uniformizedChain Q γ) π ↔ π ᵥ* Q = 0 :=
  Matrix.isStationaryMeasure_uniformizedChain_iff Q hγ π

/-- The 4-state Markov chain depicted in Figure `fig:ex-markov-chain` (`0=a, 1=b, 2=c, 3=d`). -/
noncomputable def exampleChainFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 1 / 3, 0, 2 / 3],
      ![0, 0, 1, 0],
      ![1 / 2, 0, 0, 1 / 2],
      ![3 / 4, 0, 0, 1 / 4]]

/-- The 4-state Markov chain transition matrix `exampleChainFour` is row-stochastic. -/
theorem isStochasticMatrix_exampleChainFour : IsStochasticMatrix exampleChainFour := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [exampleChainFour]
  · fin_cases i <;> norm_num [exampleChainFour, Fin.sum_univ_four]

/-- In `exampleChainFour`, state `0` (`a`) has zero one-step transition probability to state `2`
(`c`). -/
theorem exampleChainFour_apply_zero_two : exampleChainFour 0 2 = 0 := rfl

end UniformizationAndExamples

end Papers.arxiv_2507_11157
