module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.ConvexDominance

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Finite-Dimensional Convex Conic Formulation for Discrete Marginals

This module formalizes the finite-dimensional convex conic optimization reformulation of `(M²OT)`
and optimal convex dominance for discrete marginals and power cost `f(z) = \|z\|^p` (`1 < p`) in
Subsection `\label{ssec:conic}` (Section `\label{sec:examples}`) of Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_27451.discreteMarginal`, `Papers.arxiv_2510_27451.discretePlan`,
  `Papers.arxiv_2510_27451.discreteVecPlan`, `Papers.arxiv_2510_27451.discreteDomMeasure`:
  discrete atomic measures, scalar/vector couplings, and reconstructed convex dominants.
* `Papers.arxiv_2510_27451.IsConicFeasible`, `Papers.arxiv_2510_27451.isConicFeasible_def`,
  `Papers.arxiv_2510_27451.isConicFeasible_iff`: finite-dimensional power-cone and linear
  marginal feasibility system.
* `Papers.arxiv_2510_27451.pair_discretePlan_mem_bimartingalePairs`,
  `Papers.arxiv_2510_27451.m2otPairCost_rpow_discretePlan_le`,
  `Papers.arxiv_2510_27451.discretePlan_vecRnDeriv_and_cost_eq`,
  `Papers.arxiv_2510_27451.exists_conicFeasible_of_mem_bimartingalePairs`: forward and converse
  bridges between `bimartingalePairs` and `IsConicFeasible`.
* `Papers.arxiv_2510_27451.convexDominanceInf_rpow_eq_conicInf`,
  `Papers.arxiv_2510_27451.sInf_conic_eq_convexDominanceInf`: exact equivalence and attainment
  between optimal convex dominance and the finite-dimensional convex conic program.

## Source correspondence

* Section `\label{sec:examples}`, Subsection `\label{ssec:conic}`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Finite-sum Dirac measure and vector-measure helpers -/

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_smul_dirac {α G ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup G] (s : Finset ι)
    {w : ι → ℝ≥0∞} (hw : ∀ i ∈ s, w i ≠ ⊤) (x : ι → α) (f : α → G) :
    Integrable f (∑ i ∈ s, w i • Measure.dirac (x i)) :=
  integrable_finsetSum_measure.mpr fun i hi ↦ (integrable_dirac eNorm_lt_top).smul_measure (hw i hi)

private lemma integral_finset_sum_smul_dirac {α G ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (s : Finset ι) {w : ι → ℝ≥0∞} (hw : ∀ i ∈ s, w i ≠ ⊤) (x : ι → α) (f : α → G) :
    ∫ z, f z ∂(∑ i ∈ s, w i • Measure.dirac (x i)) = ∑ i ∈ s, (w i).toReal • f (x i) := by
  rw [integral_finsetSum_measure fun i hi ↦ (integrable_dirac eNorm_lt_top).smul_measure (hw i hi)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_measure, integral_dirac]

private lemma map_finset_sum_smul_dirac {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (w : ι → ℝ≥0∞) (x : ι → α) {T : α → β} (hT : Measurable T) :
    (∑ i ∈ s, w i • Measure.dirac (x i)).map T = ∑ i ∈ s, w i • Measure.dirac (T (x i)) := by
  rw [Measure.map_finset_sum hT.aemeasurable]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul, Measure.map_dirac' hT]; exact hT.aemeasurable

private lemma vectorMeasure_finset_sum_apply {α M ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup M] (s : Finset ι) (q : ι → VectorMeasure α M)
    (t : Set α) : (∑ i ∈ s, q i) t = ∑ i ∈ s, q i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma map_finset_sum_vectorMeasure {α β M ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup M] (s : Finset ι) (q : ι → VectorMeasure α M)
    {f : α → β} (hf : Measurable f) : (∑ i ∈ s, q i).map f = ∑ i ∈ s, (q i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => ext t ht; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext t ht; simp [VectorMeasure.map_apply _ hf ht]

private lemma map_vectorMeasure_dirac {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup M] (a : α) (v : M) {f : α → β} (hf : Measurable f) :
    (VectorMeasure.dirac a v).map f = VectorMeasure.dirac (f a) v := by
  ext s hs; rw [VectorMeasure.map_apply _ hf hs]
  by_cases hfa : f a ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (hf hs) hfa, VectorMeasure.dirac_apply_of_mem hs hfa]
  · have ha : a ∉ f ⁻¹' s := hfa
    rw [VectorMeasure.dirac_apply_of_notMem ha, VectorMeasure.dirac_apply_of_notMem hfa]

private lemma finset_sum_vectorMeasure_dirac {α M ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup M] (s : Finset ι) (a : α) (v : ι → M) :
    ∑ i ∈ s, VectorMeasure.dirac a (v i) = VectorMeasure.dirac a (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ih]; ext t ht
      by_cases hat : a ∈ t <;>
        simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, ht, hat]

private lemma withDensityᵥ_finset_sum_measure {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    (∑ i ∈ s, μ i).withDensityᵥ f = ∑ i ∈ s, (μ i).withDensityᵥ f := by
  classical
  induction s using Finset.induction_on with
  | empty => ext t ht; simp [withDensityᵥ_apply integrable_zero_measure ht]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_int := hf a (Finset.mem_insert_self a s)
      have hs_int : ∀ i ∈ s, Integrable f (μ i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum_int : Integrable f (∑ i ∈ s, μ i) := integrable_finsetSum_measure.mpr hs_int
      ext t ht
      rw [withDensityᵥ_apply (ha_int.add_measure hsum_int) ht, FunLike.coe_add, Pi.add_apply,
        withDensityᵥ_apply ha_int ht, ← ih hs_int, withDensityᵥ_apply hsum_int ht,
        Measure.restrict_add, integral_add_measure ha_int.integrableOn hsum_int.integrableOn]

private lemma withDensityᵥ_smul_dirac {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ≥0∞} (hw : w ≠ ⊤) (a : α)
    (f : α → E) :
    (w • Measure.dirac a).withDensityᵥ f = VectorMeasure.dirac a (w.toReal • f a) := by
  classical
  have hint : Integrable f (w • Measure.dirac a) := (integrable_dirac eNorm_lt_top).smul_measure hw
  ext s hs; rw [withDensityᵥ_apply hint hs, Measure.restrict_smul, integral_smul_measure,
    setIntegral_dirac f a]
  by_cases ha : a ∈ s <;>
    simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, hs, ha]

/-! ### Conic formulation for discrete marginals -/

section DiscreteConicFormulation

/-- Discrete atomic measure `\sum_i w_i \delta_{x_i}` from points `x` and weights `w`. -/
noncomputable def discreteMarginal {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (x : ι → E) (w : ι → ℝ) : Measure E :=
  ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)

/-- Definitional unfolding of `discreteMarginal`. -/
lemma discreteMarginal_def {E ι : Type*} [MeasurableSpace E] [Fintype ι] (x : ι → E) (w : ι → ℝ) :
    discreteMarginal x w = ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i) := by rfl

/-- Discrete coupling `\gamma = \sum_{i,j} \gamma_{ij} \delta_{(x_i, y_j)}`. -/
noncomputable def discretePlan {E : Type*} [MeasurableSpace E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) (γw : Fin m → Fin n → ℝ) : Measure (E × E) :=
  ∑ i : Fin m, ∑ j : Fin n, ENNReal.ofReal (γw i j) • Measure.dirac (x i, y j)

/-- Discrete vector coupling `q = \sum_{i,j} q_{ij} \delta_{(x_i, y_j)}`. -/
noncomputable def discreteVecPlan {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) (qv : Fin m → Fin n → E) : VectorMeasure (E × E) E :=
  ∑ i : Fin m, ∑ j : Fin n, VectorMeasure.dirac (x i, y j) (qv i j)

/-- Reconstructed discrete dominant
`\hat{\rho} = \sum_{i,j} \gamma_{ij} \delta_{q_{ij} / \gamma_{ij}}`. -/
noncomputable def discreteDomMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {m n : ℕ} (γw : Fin m → Fin n → ℝ) (qv : Fin m → Fin n → E) :
    Measure E :=
  ∑ i : Fin m, ∑ j : Fin n, ENNReal.ofReal (γw i j) • Measure.dirac ((γw i j)⁻¹ • qv i j)

/-- Convex conic feasibility predicate for power cost `f(z) = \|z\|^p` (`1 < p`) and discrete
marginals `(x, w_\mu)` and `(y, w_\nu)`. -/
@[expose] def IsConicFeasible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) (wμ : Fin m → ℝ) (wν : Fin n → ℝ) (p : ℝ)
    (γw : Fin m → Fin n → ℝ) (qv : Fin m → Fin n → E) (r : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ γw i j ∧ 0 ≤ r i j ∧ ‖qv i j‖ ≤ r i j ^ (1 / p) * γw i j ^ (1 - 1 / p)) ∧
    (∀ i, ∑ j : Fin n, γw i j = wμ i) ∧ (∀ j, ∑ i : Fin m, γw i j = wν j) ∧
    (∀ i, ∑ j : Fin n, qv i j = wμ i • x i) ∧ (∀ j, ∑ i : Fin m, qv i j = wν j • y j)

/-- Definitional unfolding of `IsConicFeasible`. -/
lemma isConicFeasible_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) (wμ : Fin m → ℝ) (wν : Fin n → ℝ) (p : ℝ)
    (γw : Fin m → Fin n → ℝ) (qv : Fin m → Fin n → E) (r : Fin m → Fin n → ℝ) :
    IsConicFeasible x y wμ wν p γw qv r =
      ((∀ i j, 0 ≤ γw i j ∧ 0 ≤ r i j ∧ ‖qv i j‖ ≤ r i j ^ (1 / p) * γw i j ^ (1 - 1 / p)) ∧
        (∀ i, ∑ j : Fin n, γw i j = wμ i) ∧ (∀ j, ∑ i : Fin m, γw i j = wν j) ∧
        (∀ i, ∑ j : Fin n, qv i j = wμ i • x i) ∧ (∀ j, ∑ i : Fin m, qv i j = wν j • y j)) := rfl

/-- Logical characterization of `IsConicFeasible`. -/
@[simp, grind =] lemma isConicFeasible_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (x : Fin m → E) (y : Fin n → E) (wμ : Fin m → ℝ) (wν : Fin n → ℝ) (p : ℝ)
    (γw : Fin m → Fin n → ℝ) (qv : Fin m → Fin n → E) (r : Fin m → Fin n → ℝ) :
    IsConicFeasible x y wμ wν p γw qv r ↔
      (∀ i j, 0 ≤ γw i j ∧ 0 ≤ r i j ∧ ‖qv i j‖ ≤ r i j ^ (1 / p) * γw i j ^ (1 - 1 / p)) ∧
        (∀ i, ∑ j : Fin n, γw i j = wμ i) ∧ (∀ j, ∑ i : Fin m, γw i j = wν j) ∧
        (∀ i, ∑ j : Fin n, qv i j = wμ i • x i) ∧ (∀ j, ∑ i : Fin m, qv i j = wν j • y j) :=
  Iff.rfl

/-- `discreteMarginal x w` is a probability measure when `w` is nonnegative and sums to `1`. -/
lemma isProbabilityMeasure_discreteMarginal {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (x : ι → E) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1) :
    IsProbabilityMeasure (discreteMarginal x w) :=
  ⟨by rw [discreteMarginal, measure_finset_sum_apply]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), hw_sum, ENNReal.ofReal_one]⟩

/-- Every function into a normed group is integrable against `discreteMarginal x w`. -/
lemma integrable_discreteMarginal {E G ι : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup G] [Fintype ι] (x : ι → E) (w : ι → ℝ) (f : E → G) :
    Integrable f (discreteMarginal x w) :=
  integrable_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) x f

/-- Bochner integral against `discreteMarginal x w` with nonnegative weights `w`. -/
lemma integral_discreteMarginal {E G ι : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Fintype ι]
    (x : ι → E) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (f : E → G) :
    ∫ z, f z ∂(discreteMarginal x w) = ∑ i : ι, w i • f (x i) := by
  rw [discreteMarginal,
    integral_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) x f]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.toReal_ofReal (hw_nn i)]

/-- Mean `measureMean (discreteMarginal x w) = ∑ i, w i • x i` for nonnegative weights `w`. -/
lemma measureMean_discreteMarginal {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (x : ι → E) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) :
    measureMean (discreteMarginal x w) = ∑ i : ι, w i • x i := by
  rw [measureMean_def, integral_discreteMarginal x hw_nn (fun z ↦ z)]

private lemma discretePlan_isFiniteMeasure {E : Type*} [MeasurableSpace E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) (γw : Fin m → Fin n → ℝ) :
    IsFiniteMeasure (discretePlan x y γw) := ⟨by simp [discretePlan]⟩

private lemma qv_eq_zero_of_cone {E : Type*} [NormedAddCommGroup E] {v : E} {a b p : ℝ}
    (hp : 1 < p) (hcone : ‖v‖ ≤ b ^ (1 / p) * a ^ (1 - 1 / p)) (ha0 : a = 0) : v = 0 := by
  have h1p : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  rw [ha0, Real.zero_rpow h1p.ne', mul_zero] at hcone
  exact norm_eq_zero.mp (le_antisymm hcone (norm_nonneg v))

private lemma mul_inv_smul_norm_rpow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {a p : ℝ} (ha : 0 < a) : a * ‖a⁻¹ • v‖ ^ p = ‖v‖ ^ p / a ^ (p - 1) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    Real.mul_rpow (inv_nonneg.mpr ha.le) (norm_nonneg v), Real.inv_rpow ha.le,
    ← mul_assoc, div_eq_mul_inv, mul_comm (‖v‖ ^ p)]
  congr 1; rw [mul_comm, ← Real.rpow_neg ha.le]
  conv_lhs => rhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha, show -p + 1 = -(p - 1) by ring, Real.rpow_neg ha.le]

private lemma mul_inv_smul_norm_rpow_le_of_cone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} {a b p : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 ≤ b)
    (hcone : ‖v‖ ≤ b ^ (1 / p) * a ^ (1 - 1 / p)) : a * ‖a⁻¹ • v‖ ^ p ≤ b := by
  have hpne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpow : ‖v‖ ^ p ≤ (b ^ (1 / p) * a ^ (1 - 1 / p)) ^ p :=
    Real.rpow_le_rpow (norm_nonneg v) hcone (zero_lt_one.trans hp).le
  rw [Real.mul_rpow (Real.rpow_nonneg hb _) (Real.rpow_nonneg ha.le _),
    ← Real.rpow_mul hb, ← Real.rpow_mul ha.le,
    show (1 / p) * p = 1 by field_simp [hpne], Real.rpow_one,
    show (1 - 1 / p) * p = p - 1 by field_simp [hpne]] at hpow
  rwa [mul_inv_smul_norm_rpow_eq ha, div_le_iff₀ (Real.rpow_pos_of_pos ha _)]

private lemma norm_le_cone_of_div {E : Type*} [NormedAddCommGroup E] {v : E} {a p : ℝ}
    (hp : 1 < p) (ha : 0 < a) :
    ‖v‖ = (‖v‖ ^ p / a ^ (p - 1)) ^ (1 / p) * a ^ (1 - 1 / p) := by
  have hpne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hap_pos : 0 < a ^ (1 - 1 / p) := Real.rpow_pos_of_pos ha _
  rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg v) p) (Real.rpow_nonneg ha.le _),
    ← Real.rpow_mul (norm_nonneg v), ← Real.rpow_mul ha.le,
    show p * (1 / p) = 1 by field_simp [hpne], Real.rpow_one,
    show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hpne], div_mul_cancel₀ _ hap_pos.ne']

private lemma discreteMarginal_hasFiniteFirstMoment {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (x : ι → E) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1) :
    HasFiniteFirstMoment (discreteMarginal x w) :=
  hasFiniteFirstMoment_iff.mpr
    ⟨isProbabilityMeasure_discreteMarginal x hw_nn hw_sum, integrable_discreteMarginal x w id⟩

/-- Every conic-feasible triple `(γw, qv, r)` defines an admissible bi-martingale pair
`(discretePlan x y γw, discreteVecPlan x y qv)`. -/
theorem pair_discretePlan_mem_bimartingalePairs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) {wμ : Fin m → ℝ} {wν : Fin n → ℝ} {p : ℝ} (hp : 1 < p)
    {γw : Fin m → Fin n → ℝ} {qv : Fin m → Fin n → E} {r : Fin m → Fin n → ℝ}
    (hfeas : IsConicFeasible x y wμ wν p γw qv r) :
    (discretePlan x y γw, discreteVecPlan x y qv) ∈
      bimartingalePairs (discreteMarginal x wμ) (discreteMarginal y wν) := by
  rw [isConicFeasible_iff] at hfeas; obtain ⟨hcone, hm1, hm2, hq1, hq2⟩ := hfeas
  have hwμ_nn : ∀ i, 0 ≤ wμ i := fun i ↦ hm1 i ▸ Finset.sum_nonneg fun j _ ↦ (hcone i j).1
  have hwν_nn : ∀ j, 0 ≤ wν j := fun j ↦ hm2 j ▸ Finset.sum_nonneg fun i _ ↦ (hcone i j).1
  rw [mem_bimartingalePairs_iff, mem_couplingSpaceQ_iff]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, discretePlan, Measure.map_finset_sum measurable_fst.aemeasurable,
      discreteMarginal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_finset_sum_smul_dirac Finset.univ _ _ measurable_fst]; simp only [← Finset.sum_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hcone i j).1), hm1 i]
  · rw [Measure.snd, discretePlan, Finset.sum_comm,
      Measure.map_finset_sum measurable_snd.aemeasurable, discreteMarginal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_finset_sum_smul_dirac Finset.univ _ _ measurable_snd]; simp only [← Finset.sum_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hcone i j).1), hm2 j]
  · rw [discreteVecPlan, map_finset_sum_vectorMeasure _ _ measurable_fst, discreteMarginal,
      withDensityᵥ_finset_sum_measure Finset.univ _ fun _ _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_finset_sum_vectorMeasure _ _ measurable_fst]
    simp_rw [map_vectorMeasure_dirac _ _ measurable_fst, finset_sum_vectorMeasure_dirac, hq1 i,
      withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hwμ_nn i), id_eq]
  · rw [discreteVecPlan, Finset.sum_comm, map_finset_sum_vectorMeasure _ _ measurable_snd,
      discreteMarginal, withDensityᵥ_finset_sum_measure Finset.univ _ fun _ _ ↦
        (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_finset_sum_vectorMeasure _ _ measurable_snd]
    simp_rw [map_vectorMeasure_dirac _ _ measurable_snd, finset_sum_vectorMeasure_dirac, hq2 j,
      withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hwν_nn j), id_eq]
  · refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hγs ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs, discretePlan,
      measure_finset_sum_apply, Finset.sum_eq_zero_iff] at hγs
    rw [discreteVecPlan, vectorMeasure_finset_sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [vectorMeasure_finset_sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (x i, y j) ∈ s
    · have h0 := hγs i (Finset.mem_univ i)
      rw [measure_finset_sum_apply, Finset.sum_eq_zero_iff] at h0
      have h0j := h0 j (Finset.mem_univ j)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_of_mem hij,
        Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h0j
      simp [qv_eq_zero_of_cone hp (hcone i j).2.2 (le_antisymm h0j (hcone i j).1)]
    · exact VectorMeasure.dirac_apply_of_notMem hij

/-- For every conic-feasible triple `(γw, qv, r)`, the `(M²OT)` power cost is bounded above by
`\sum_{i,j} r_{ij}`. -/
theorem m2otPairCost_rpow_discretePlan_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    (x : Fin m → E) (y : Fin n → E) {wμ : Fin m → ℝ} {wν : Fin n → ℝ} {p : ℝ} (hp : 1 < p)
    {γw : Fin m → Fin n → ℝ} {qv : Fin m → Fin n → E} {r : Fin m → Fin n → ℝ}
    (hfeas : IsConicFeasible x y wμ wν p γw qv r) :
    m2otPairCost (fun t : E × E × E ↦ ((‖t.2.2‖ ^ p : ℝ) : EReal))
        (discretePlan x y γw, discreteVecPlan x y qv) ≤
      ((∑ i : Fin m, ∑ j : Fin n, r i j : ℝ) : EReal) := by
  classical
  rw [isConicFeasible_iff] at hfeas; obtain ⟨hcone, _, _, _, _⟩ := hfeas
  have _ := discretePlan_isFiniteMeasure x y γw
  let idxFin : Finset (Fin m × Fin n) := Finset.univ
  let S : Finset (E × E) := idxFin.image fun ij ↦ (x ij.1, y ij.2)
  let F : E × E → Finset (Fin m × Fin n) := fun z ↦ idxFin.filter fun ij ↦ (x ij.1, y ij.2) = z
  let Γ : E × E → ℝ := fun z ↦ ∑ ij ∈ F z, γw ij.1 ij.2
  let Q : E × E → E := fun z ↦ ∑ ij ∈ F z, qv ij.1 ij.2
  let ζ : E × E → E := fun z ↦
    ∑ w ∈ S, ({w} : Set (E × E)).indicator (fun _ ↦ if Γ w = 0 then 0 else (Γ w)⁻¹ • Q w) z
  have hS_plan : discretePlan x y γw = ∑ z ∈ S, ENNReal.ofReal (Γ z) • Measure.dirac z := by
    rw [discretePlan, ← Fintype.sum_prod_type']
    change ∑ ij ∈ idxFin, ENNReal.ofReal (γw ij.1 ij.2) • Measure.dirac (x ij.1, y ij.2) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ij : Fin m × Fin n ↦ (x ij.1, y ij.2))
      (fun ij hij ↦ Finset.mem_image_of_mem _ hij)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hcongr : ∑ ij ∈ F z, ENNReal.ofReal (γw ij.1 ij.2) • Measure.dirac (x ij.1, y ij.2) =
        ∑ ij ∈ F z, ENNReal.ofReal (γw ij.1 ij.2) • Measure.dirac z :=
      Finset.sum_congr rfl fun ij hij ↦ by rw [(Finset.mem_filter.mp hij).2]
    rw [hcongr, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun ij _ ↦ (hcone ij.1 ij.2).1]
  have hS_vec : discreteVecPlan x y qv = ∑ z ∈ S, VectorMeasure.dirac z (Q z) := by
    rw [discreteVecPlan, ← Fintype.sum_prod_type']
    change ∑ ij ∈ idxFin, VectorMeasure.dirac (x ij.1, y ij.2) (qv ij.1 ij.2) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ij : Fin m × Fin n ↦ (x ij.1, y ij.2))
      (fun ij hij ↦ Finset.mem_image_of_mem _ hij)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hcongr : ∑ ij ∈ F z, VectorMeasure.dirac (x ij.1, y ij.2) (qv ij.1 ij.2) =
        ∑ ij ∈ F z, VectorMeasure.dirac z (qv ij.1 ij.2) :=
      Finset.sum_congr rfl fun ij hij ↦ by rw [(Finset.mem_filter.mp hij).2]
    rw [hcongr, finset_sum_vectorMeasure_dirac]
  have hζ_val : ∀ z ∈ S, ζ z = if Γ z = 0 then 0 else (Γ z)⁻¹ • Q z := fun z hz ↦ by
    dsimp only [ζ]; rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hwz; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hwz.symm)]
    · intro hnot; exact absurd hz hnot
  have hζ_int : Integrable ζ (discretePlan x y γw) := by
    rw [hS_plan]
    exact integrable_finset_sum_smul_dirac S (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun z ↦ z) ζ
  have hwd : (discretePlan x y γw).withDensityᵥ ζ = discreteVecPlan x y qv := by
    rw [hS_plan, hS_vec, withDensityᵥ_finset_sum_measure S _ fun _ _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hΓ_nn : 0 ≤ Γ z := Finset.sum_nonneg fun ij _ ↦ (hcone ij.1 ij.2).1
    rw [withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hΓ_nn, hζ_val z hz]
    by_cases hΓ0 : Γ z = 0
    · have hsum0 : ∑ ij ∈ F z, γw ij.1 ij.2 = 0 := hΓ0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun ij _ ↦ (hcone ij.1 ij.2).1)] at hsum0
      have hQ0 : Q z = 0 := Finset.sum_eq_zero fun ij hij ↦
        qv_eq_zero_of_cone hp (hcone ij.1 ij.2).2.2 (hsum0 ij hij)
      simp [hΓ0, hQ0]
    · simp only [hΓ0, ite_false, smul_smul, mul_inv_cancel₀ hΓ0, one_smul]
  rw [← hwd, m2otPairCost_withDensityᵥ _ hζ_int]
  have hpow_int : Integrable (fun p' : E × E ↦ ‖ζ p'‖ ^ p) (discretePlan x y γw) := by
    rw [hS_plan]
    exact integrable_finset_sum_smul_dirac S (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun z ↦ z) _
  rw [erealIntegral_coe_of_integrable hpow_int, hS_plan,
    integral_finset_sum_smul_dirac S (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun z ↦ z)
      (fun a ↦ ‖ζ a‖ ^ p), EReal.coe_le_coe_iff]
  have hpt : ∀ z ∈ S, (ENNReal.ofReal (Γ z)).toReal • ‖ζ z‖ ^ p ≤ ∑ ij ∈ F z, r ij.1 ij.2 :=
    fun z hz ↦ by
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun ij _ ↦ (hcone ij.1 ij.2).1),
        smul_eq_mul, hζ_val z hz]
      by_cases hΓ0 : Γ z = 0
      · simp only [hΓ0, ite_true, norm_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero]
        exact Finset.sum_nonneg fun ij _ ↦ (hcone ij.1 ij.2).2.1
      · have hΓ_pos : 0 < Γ z :=
          lt_of_le_of_ne (Finset.sum_nonneg fun ij _ ↦ (hcone ij.1 ij.2).1) (Ne.symm hΓ0)
        simp only [hΓ0, ite_false]
        let Fpos : Finset (Fin m × Fin n) := (F z).filter fun ij ↦ 0 < γw ij.1 ij.2
        have hΓ_pos_sum : ∑ ij ∈ Fpos, γw ij.1 ij.2 = Γ z := by
          dsimp only [Γ, Fpos]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
          by_cases hpos : 0 < γw ij.1 ij.2
          · simp [hpos]
          · have h0 := le_antisymm (not_lt.mp hpos) (hcone ij.1 ij.2).1; simp [h0]
        have hQ_pos_sum : ∑ ij ∈ Fpos, qv ij.1 ij.2 = Q z := by
          dsimp only [Q, Fpos]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
          by_cases hpos : 0 < γw ij.1 ij.2
          · simp [hpos]
          · have h0 := le_antisymm (not_lt.mp hpos) (hcone ij.1 ij.2).1
            simp [h0, qv_eq_zero_of_cone hp (hcone ij.1 ij.2).2.2 h0]
        have hconv_pt : (Γ z)⁻¹ • Q z =
            ∑ ij ∈ Fpos, (γw ij.1 ij.2 / Γ z) • ((γw ij.1 ij.2)⁻¹ • qv ij.1 ij.2) := by
          rw [← hQ_pos_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hpos : 0 < γw ij.1 ij.2 := (Finset.mem_filter.mp hij).2
          rw [smul_smul]; congr 1; field_simp [hpos.ne', hΓ_pos.ne']
        have hjensen := (TauCeti.convexOn_norm_rpow (E := E) hp.le).map_sum_le
          (t := Fpos) (w := fun ij ↦ γw ij.1 ij.2 / Γ z)
          (p := fun ij ↦ (γw ij.1 ij.2)⁻¹ • qv ij.1 ij.2)
          (fun ij _ ↦ div_nonneg (hcone ij.1 ij.2).1 hΓ_pos.le)
          (by rw [← Finset.sum_div, hΓ_pos_sum, div_self hΓ_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
        rw [← hconv_pt] at hjensen
        calc Γ z * ‖(Γ z)⁻¹ • Q z‖ ^ p
            ≤ Γ z * ∑ ij ∈ Fpos, (γw ij.1 ij.2 / Γ z) * ‖(γw ij.1 ij.2)⁻¹ • qv ij.1 ij.2‖ ^ p :=
              mul_le_mul_of_nonneg_left hjensen hΓ_pos.le
          _ = ∑ ij ∈ Fpos, γw ij.1 ij.2 * ‖(γw ij.1 ij.2)⁻¹ • qv ij.1 ij.2‖ ^ p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
              field_simp [hΓ_pos.ne']
          _ ≤ ∑ ij ∈ Fpos, r ij.1 ij.2 := Finset.sum_le_sum fun ij hij ↦
              mul_inv_smul_norm_rpow_le_of_cone hp (Finset.mem_filter.mp hij).2
                (hcone ij.1 ij.2).2.1 (hcone ij.1 ij.2).2.2
          _ ≤ ∑ ij ∈ F z, r ij.1 ij.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun ij _ _ ↦ (hcone ij.1 ij.2).2.1
  calc ∑ z ∈ S, (ENNReal.ofReal (Γ z)).toReal • ‖ζ z‖ ^ p
      ≤ ∑ z ∈ S, ∑ ij ∈ F z, r ij.1 ij.2 := Finset.sum_le_sum hpt
    _ = ∑ ij ∈ idxFin, r ij.1 ij.2 :=
        Finset.sum_fiberwise_of_maps_to (g := fun ij : Fin m × Fin n ↦ (x ij.1, y ij.2))
          (fun ij hij ↦ Finset.mem_image_of_mem _ hij) _
    _ = ∑ i : Fin m, ∑ j : Fin n, r i j := Fintype.sum_prod_type _

/-- Under distinct support points `x` and `y`, `discretePlan.map (vecRnDeriv discreteVecPlan
discretePlan) = discreteDomMeasure` and `m2otPairCost` attains `\sum_{i,j} \|q_{ij}\|^p /
\gamma_{ij}^{p-1}` exactly. -/
theorem discretePlan_vecRnDeriv_and_cost_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    {x : Fin m → E} {y : Fin n → E} (hx : Function.Injective x) (hy : Function.Injective y)
    {wμ : Fin m → ℝ} {wν : Fin n → ℝ} {p : ℝ} (hp : 1 < p)
    {γw : Fin m → Fin n → ℝ} {qv : Fin m → Fin n → E} {r : Fin m → Fin n → ℝ}
    (hfeas : IsConicFeasible x y wμ wν p γw qv r) :
    (discretePlan x y γw).map (vecRnDeriv (discreteVecPlan x y qv) (discretePlan x y γw)) =
        discreteDomMeasure γw qv ∧
      m2otPairCost (fun t : E × E × E ↦ ((‖t.2.2‖ ^ p : ℝ) : EReal))
          (discretePlan x y γw, discreteVecPlan x y qv) =
        ((∑ i : Fin m, ∑ j : Fin n,
          (if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)) : ℝ) : EReal) := by
  classical
  rw [isConicFeasible_iff] at hfeas; obtain ⟨hcone, _, _, _, _⟩ := hfeas
  have _ := discretePlan_isFiniteMeasure x y γw
  let γ := discretePlan x y γw
  let q := discreteVecPlan x y qv
  let ζ : E × E → E := fun z ↦
    ∑ i : Fin m, ∑ j : Fin n,
      ({(x i, y j)} : Set (E × E)).indicator (fun _ ↦ (γw i j)⁻¹ • qv i j) z
  have hζ_val : ∀ i₀ j₀, ζ (x i₀, y j₀) = (γw i₀ j₀)⁻¹ • qv i₀ j₀ := fun i₀ j₀ ↦ by
    dsimp only [ζ]; rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Set.mem_singleton_iff, hy.eq_iff, hj.symm]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Set.mem_singleton_iff, hx.eq_iff, hi.symm]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hζ_int : Integrable ζ γ := by
    dsimp only [γ, discretePlan]
    rw [← Fintype.sum_prod_type' (fun i j ↦ ENNReal.ofReal (γw i j) • Measure.dirac (x i, y j))]
    exact integrable_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) _ ζ
  have hwd : γ.withDensityᵥ ζ = q := by
    dsimp only [γ, q, discretePlan, discreteVecPlan]
    rw [withDensityᵥ_finset_sum_measure Finset.univ _ fun i _ ↦
      integrable_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [withDensityᵥ_finset_sum_measure Finset.univ _ fun _ _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hcone i j).1, hζ_val]
    by_cases h0 : γw i j = 0
    · simp [h0, qv_eq_zero_of_cone hp (hcone i j).2.2 h0]
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hae : ζ =ᵐ[γ] vecRnDeriv q γ := ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ_int hwd
  have hmap : γ.map (vecRnDeriv q γ) = discreteDomMeasure γw qv := by
    rw [Measure.map_congr hae.symm]
    change (discretePlan x y γw).map ζ = discreteDomMeasure γw qv
    dsimp only [discretePlan, discreteDomMeasure]
    rw [Measure.map_finset_sum ((measurable_vecRnDeriv q γ).aemeasurable.congr hae.symm)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_finset_sum_smul_dirac Finset.univ _ _
      (Finset.measurable_fun_sum Finset.univ fun _ _ ↦ Finset.measurable_fun_sum Finset.univ
        fun _ _ ↦ measurable_const.indicator (measurableSet_singleton _))]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; exact hζ_val i j
  have hpow_int : Integrable (fun z : E × E ↦ ‖ζ z‖ ^ p) γ := by
    dsimp only [γ, discretePlan]
    rw [← Fintype.sum_prod_type' (fun i j ↦ ENNReal.ofReal (γw i j) • Measure.dirac (x i, y j))]
    exact integrable_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) _ _
  have hcost : m2otPairCost (fun t : E × E × E ↦ ((‖t.2.2‖ ^ p : ℝ) : EReal)) (γ, q) =
      ((∑ i : Fin m, ∑ j : Fin n,
        (if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)) : ℝ) : EReal) := by
    rw [← hwd, m2otPairCost_withDensityᵥ _ hζ_int, erealIntegral_coe_of_integrable hpow_int]
    congr 1; dsimp only [γ, discretePlan]
    rw [integral_finsetSum_measure fun i _ ↦
      integrable_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top) _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hcone i j).1, smul_eq_mul, hζ_val i j]
    by_cases h0 : γw i j = 0
    · simp [h0]
    · simp only [h0, ite_false,
        mul_inv_smul_norm_rpow_eq (lt_of_le_of_ne (hcone i j).1 (Ne.symm h0))]
  exact ⟨hmap, hcost⟩

private lemma discretePlan_and_vecPlan_eq_of_isCoupling {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    {x : Fin m → E} {y : Fin n → E} (hx : Function.Injective x) (hy : Function.Injective y)
    {wμ : Fin m → ℝ} {wν : Fin n → ℝ} [IsProbabilityMeasure (discreteMarginal x wμ)]
    {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    (hcoup : TauCeti.IsCoupling γ (discreteMarginal x wμ) (discreteMarginal y wν))
    (hqγ : q ≪ᵥ γ.toENNRealVectorMeasure) :
    discretePlan x y (fun i j ↦ γ.real {(x i, y j)}) = γ ∧
      discreteVecPlan x y (fun i j ↦ q {(x i, y j)}) = q := by
  classical
  have _ : IsProbabilityMeasure γ := hcoup.isProbabilityMeasure
  let Xset : Set E := ↑(Finset.univ.image x)
  let Yset : Set E := ↑(Finset.univ.image y)
  have hX_closed : IsClosed Xset := (Finset.finite_toSet _).isClosed
  have hY_closed : IsClosed Yset := (Finset.finite_toSet _).isClosed
  have hXY_meas : MeasurableSet (Xset ×ˢ Yset) := (hX_closed.prod hY_closed).measurableSet
  have hμX : discreteMarginal x wμ Xsetᶜ = 0 := by
    rw [discreteMarginal, measure_finset_sum_apply, Finset.sum_eq_zero_iff]; intro i _
    have hi : x i ∈ Xset := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [Measure.dirac_apply' _ hX_closed.isOpen_compl.measurableSet, hi]
  have hνY : discreteMarginal y wν Ysetᶜ = 0 := by
    rw [discreteMarginal, measure_finset_sum_apply, Finset.sum_eq_zero_iff]; intro j _
    have hj : y j ∈ Yset := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [Measure.dirac_apply' _ hY_closed.isOpen_compl.measurableSet, hj]
  have hsupp : γ (Xset ×ˢ Yset)ᶜ = 0 :=
    isCoupling_measure_prod_compl_eq_zero hcoup hX_closed hY_closed hμX hνY
  have hxy_inj : Function.Injective (fun ij : Fin m × Fin n ↦ (x ij.1, y ij.2)) :=
    fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ Prod.ext (hx (Prod.ext_iff.mp h).1) (hy (Prod.ext_iff.mp h).2)
  have hset_eq : ∀ s : Set (E × E), s ∩ (Xset ×ˢ Yset) =
      ⋃ ij : Fin m × Fin n, if (x ij.1, y ij.2) ∈ s then {(x ij.1, y ij.2)} else ∅ := fun s ↦ by
    ext ⟨u, v⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_iUnion, Prod.exists, Xset, Yset]
    constructor
    · rintro ⟨huv, ⟨i, rfl⟩, ⟨j, rfl⟩⟩; exact ⟨i, j, by simp [huv]⟩
    · rintro ⟨i, j, hij⟩
      by_cases hm : (x i, y j) ∈ s
      · simp only [hm, ite_true, Set.mem_singleton_iff] at hij
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij; exact ⟨hm, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
      · simp [hm] at hij
  have hdisj : ∀ s : Set (E × E), Pairwise (Function.onFun Disjoint fun ij : Fin m × Fin n ↦
      if (x ij.1, y ij.2) ∈ s then {(x ij.1, y ij.2)} else ∅) := fun s a b hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro (z : E × E) hza hzb
    split_ifs at hza hzb
    · rw [Set.mem_singleton_iff] at hza hzb; exact hab (hxy_inj (hza.symm.trans hzb))
    all_goals simp at hza hzb
  have hatom_meas : ∀ (s : Set (E × E)) (ij : Fin m × Fin n),
      MeasurableSet (if (x ij.1, y ij.2) ∈ s then {(x ij.1, y ij.2)} else (∅ : Set (E × E))) :=
    fun _ _ ↦ by split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · ext s hs; rw [discretePlan, measure_finset_sum_apply]
    have hsplit : γ s = γ (s ∩ (Xset ×ˢ Yset)) := by
      have hm := MeasureTheory.measure_inter_add_sdiff s hXY_meas (μ := γ)
      rw [measure_mono_null (Set.sdiff_subset_compl _ _) hsupp, add_zero] at hm; exact hm.symm
    rw [hsplit, hset_eq s, measure_iUnion (hdisj s) (hatom_meas s), tsum_fintype,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [measure_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top γ _)]
    by_cases hij : (x i, y j) ∈ s <;> simp [hij]
  · ext s hs; rw [discreteVecPlan, vectorMeasure_finset_sum_apply]
    have hsplit : q s = q (s ∩ (Xset ×ˢ Yset)) := by
      have hq0 : q (s \ (Xset ×ˢ Yset)) = 0 := hqγ (by
        rw [Measure.toENNRealVectorMeasure_apply_measurable (hs.diff hXY_meas)]
        exact measure_mono_null (Set.sdiff_subset_compl _ _) hsupp)
      have hdisj_st : Disjoint (s ∩ (Xset ×ˢ Yset)) (s \ (Xset ×ˢ Yset)) :=
        Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
      have hadd := q.of_union hdisj_st (hs.inter hXY_meas) (hs.diff hXY_meas)
      rwa [Set.inter_union_sdiff, hq0, add_zero] at hadd
    have hq_iUnion : q (⋃ ij : Fin m × Fin n,
        if (x ij.1, y ij.2) ∈ s then {(x ij.1, y ij.2)} else ∅) =
        ∑ ij : Fin m × Fin n, q (if (x ij.1, y ij.2) ∈ s then {(x ij.1, y ij.2)} else ∅) :=
      (q.of_disjoint_iUnion (hatom_meas s) (hdisj s)).trans (tsum_fintype _)
    rw [hsplit, hset_eq s, hq_iUnion, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [vectorMeasure_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : (x i, y j) ∈ s
    · simp only [hij, ite_true, VectorMeasure.dirac_apply_of_mem hs hij]
    · simp only [hij, ite_false, q.empty, VectorMeasure.dirac_apply_of_notMem hij]

/-- Under distinct support points `x` and `y`, every bi-martingale pair `(γ, q) ∈ ΓQ(μ, ν)`
arises from a conic-feasible triple `(γw, qv, r)`. -/
theorem exists_conicFeasible_of_mem_bimartingalePairs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    {x : Fin m → E} {y : Fin n → E} (hx : Function.Injective x) (hy : Function.Injective y)
    {wμ : Fin m → ℝ} {wν : Fin n → ℝ} (hwμ_nn : ∀ i, 0 ≤ wμ i) (hwν_nn : ∀ j, 0 ≤ wν j)
    (hwμ_sum : ∑ i : Fin m, wμ i = 1)
    {p : ℝ} (hp : 1 < p) {γ : Measure (E × E)} {q : VectorMeasure (E × E) E}
    (hp_mem : (γ, q) ∈ bimartingalePairs (discreteMarginal x wμ) (discreteMarginal y wν)) :
    ∃ (γw : Fin m → Fin n → ℝ) (qv : Fin m → Fin n → E) (r : Fin m → Fin n → ℝ),
      IsConicFeasible x y wμ wν p γw qv r ∧
        discretePlan x y γw = γ ∧ discreteVecPlan x y qv = q ∧
        m2otPairCost (fun t : E × E × E ↦ ((‖t.2.2‖ ^ p : ℝ) : EReal)) (γ, q) =
          ((∑ i : Fin m, ∑ j : Fin n, r i j : ℝ) : EReal) := by
  classical
  have _ := isProbabilityMeasure_discreteMarginal x hwμ_nn hwμ_sum
  rw [mem_bimartingalePairs_iff, mem_couplingSpaceQ_iff] at hp_mem
  obtain ⟨hcoup, ⟨hq1, hq2⟩, hqγ⟩ := hp_mem
  have _ : IsProbabilityMeasure γ := hcoup.isProbabilityMeasure
  let γw : Fin m → Fin n → ℝ := fun i j ↦ γ.real {(x i, y j)}
  let qv : Fin m → Fin n → E := fun i j ↦ q {(x i, y j)}
  let r : Fin m → Fin n → ℝ := fun i j ↦
    if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)
  have hγw_nn : ∀ i j, 0 ≤ γw i j := fun _ _ ↦ ENNReal.toReal_nonneg
  obtain ⟨hγ_eq, hq_eq⟩ := discretePlan_and_vecPlan_eq_of_isCoupling hx hy hcoup hqγ
  have hm1_eq : ∀ i, ∑ j : Fin n, γw i j = wμ i := fun i ↦ by
    have hfst_i := congrArg (fun η : Measure E ↦ η {x i}) hcoup.fst_eq
    rw [Measure.fst_apply (measurableSet_singleton _), ← hγ_eq, discretePlan,
      measure_finset_sum_apply, Finset.sum_eq_single i] at hfst_i
    · rw [measure_finset_sum_apply, discreteMarginal, measure_finset_sum_apply,
        Finset.sum_eq_single i] at hfst_i
      · have hfst_i' : ∑ j : Fin n, γ {(x i, y j)} = ENNReal.ofReal (wμ i) := by
          simpa [smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton _)),
            Measure.dirac_apply' _ (measurableSet_singleton _)] using hfst_i
        have htoReal := congrArg ENNReal.toReal hfst_i'
        rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top γ _),
          ENNReal.toReal_ofReal (hwμ_nn i)] at htoReal
      · intro i' _ hi'; simp [hx.eq_iff, hi']
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · intro i' _ hi'; rw [measure_finset_sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (x i', y j) ∉ Prod.fst ⁻¹' ({x i} : Set E) := fun h ↦
        hi' (hx (Set.mem_singleton_iff.mp h))
      simp [Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton _)), hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hm2_eq : ∀ j, ∑ i : Fin m, γw i j = wν j := fun j ↦ by
    have hsnd_j := congrArg (fun η : Measure E ↦ η {y j}) hcoup.snd_eq
    rw [Measure.snd_apply (measurableSet_singleton _), ← hγ_eq, discretePlan, Finset.sum_comm,
      measure_finset_sum_apply, Finset.sum_eq_single j] at hsnd_j
    · rw [measure_finset_sum_apply, discreteMarginal, measure_finset_sum_apply,
        Finset.sum_eq_single j] at hsnd_j
      · have hsnd_j' : ∑ i : Fin m, γ {(x i, y j)} = ENNReal.ofReal (wν j) := by
          simpa [smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton _)),
            Measure.dirac_apply' _ (measurableSet_singleton _)] using hsnd_j
        have htoReal := congrArg ENNReal.toReal hsnd_j'
        rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top γ _),
          ENNReal.toReal_ofReal (hwν_nn j)] at htoReal
      · intro j' _ hj'; simp [hy.eq_iff, hj']
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro j' _ hj'; rw [measure_finset_sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (x i, y j') ∉ Prod.snd ⁻¹' ({y j} : Set E) := fun h ↦
        hj' (hy (Set.mem_singleton_iff.mp h))
      simp [Measure.dirac_apply' _ (measurable_snd (measurableSet_singleton _)), hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hq1_eq : ∀ i, ∑ j : Fin n, qv i j = wμ i • x i := fun i ↦ by
    have hev := congrArg (fun vm : VectorMeasure E E ↦ vm {x i}) hq1
    rw [← hq_eq, discreteVecPlan, map_finset_sum_vectorMeasure _ _ measurable_fst,
      vectorMeasure_finset_sum_apply, Finset.sum_eq_single i] at hev
    · rw [map_finset_sum_vectorMeasure _ _ measurable_fst, vectorMeasure_finset_sum_apply,
        discreteMarginal, withDensityᵥ_finset_sum_measure Finset.univ _ fun _ _ ↦
          (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
        vectorMeasure_finset_sum_apply, Finset.sum_eq_single i] at hev
      · simp_rw [map_vectorMeasure_dirac _ _ measurable_fst] at hev
        rw [withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hwμ_nn i),
          VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) rfl, id_eq] at hev
        simpa [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) rfl] using hev
      · intro i' _ hi'; rw [withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top]
        exact VectorMeasure.dirac_apply_of_notMem fun h ↦ hi' (hx (Set.mem_singleton_iff.mp h))
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · intro i' _ hi'
      rw [map_finset_sum_vectorMeasure _ _ measurable_fst, vectorMeasure_finset_sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_vectorMeasure_dirac _ _ measurable_fst]
      exact VectorMeasure.dirac_apply_of_notMem fun h ↦ hi' (hx (Set.mem_singleton_iff.mp h))
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hq2_eq : ∀ j, ∑ i : Fin m, qv i j = wν j • y j := fun j ↦ by
    have hev := congrArg (fun vm : VectorMeasure E E ↦ vm {y j}) hq2
    rw [← hq_eq, discreteVecPlan, Finset.sum_comm, map_finset_sum_vectorMeasure _ _ measurable_snd,
      vectorMeasure_finset_sum_apply, Finset.sum_eq_single j] at hev
    · rw [map_finset_sum_vectorMeasure _ _ measurable_snd, vectorMeasure_finset_sum_apply,
        discreteMarginal, withDensityᵥ_finset_sum_measure Finset.univ _ fun _ _ ↦
          (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
        vectorMeasure_finset_sum_apply, Finset.sum_eq_single j] at hev
      · simp_rw [map_vectorMeasure_dirac _ _ measurable_snd] at hev
        rw [withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hwν_nn j),
          VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) rfl, id_eq] at hev
        simpa [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) rfl] using hev
      · intro j' _ hj'; rw [withDensityᵥ_smul_dirac ENNReal.ofReal_ne_top]
        exact VectorMeasure.dirac_apply_of_notMem fun h ↦ hj' (hy (Set.mem_singleton_iff.mp h))
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · intro j' _ hj'
      rw [map_finset_sum_vectorMeasure _ _ measurable_snd, vectorMeasure_finset_sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [map_vectorMeasure_dirac _ _ measurable_snd]
      exact VectorMeasure.dirac_apply_of_notMem fun h ↦ hj' (hy (Set.mem_singleton_iff.mp h))
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hcone : ∀ i j, 0 ≤ γw i j ∧ 0 ≤ r i j ∧
      ‖qv i j‖ ≤ r i j ^ (1 / p) * γw i j ^ (1 - 1 / p) := fun i j ↦ by
    refine ⟨hγw_nn i j, ?_, ?_⟩
    · dsimp only [r]; split_ifs
      · exact le_rfl
      · exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (hγw_nn i j) _)
    · dsimp only [r]; by_cases h0 : γw i j = 0
      · have hγ0 : γ {(x i, y j)} = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top γ _)
        have hqv0 : qv i j = 0 := hqγ (by
          rwa [Measure.toENNRealVectorMeasure_apply_measurable (measurableSet_singleton _)])
        have h1p : 1 - p⁻¹ ≠ 0 := by
          simpa using (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)).ne'
        simp [h0, hqv0, Real.zero_rpow h1p]
      · simp only [h0, ite_false]
        exact (norm_le_cone_of_div hp (lt_of_le_of_ne (hγw_nn i j) (Ne.symm h0))).le
  have hfeas : IsConicFeasible x y wμ wν p γw qv r := ⟨hcone, hm1_eq, hm2_eq, hq1_eq, hq2_eq⟩
  have hcost := (discretePlan_vecRnDeriv_and_cost_eq hx hy hp hfeas).2
  rw [hγ_eq, hq_eq] at hcost; exact ⟨γw, qv, r, hfeas, hγ_eq, hq_eq, hcost⟩

private lemma rpow_admissible_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 < p) :
    let f : E → EReal := fun z ↦ ((‖z‖ ^ p : ℝ) : EReal)
    Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous f ∧ (∀ z : E, f z ≠ ⊥) ∧ IsSuperlinear f := by
  intro f
  have hf_cont : Continuous (fun z : E ↦ ‖z‖ ^ p) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp.le)
  refine ⟨?_, (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous,
    fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  · simpa only [f, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
      (TauCeti.convexOn_norm_rpow (E := E) hp.le).convex_epigraph
  · rw [isSuperlinear_def]; intro M
    obtain ⟨R₀, hR₀⟩ := ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
      (Filter.eventually_ge_atTop (max M 1))).exists_forall_of_atTop
    refine ⟨max 1 R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_right
      ((le_max_left M 1).trans (hR₀ ‖z‖ ((le_max_right _ _).trans hz))) (norm_nonneg z)
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
    have hrpow : ‖z‖ ^ (p - 1) * ‖z‖ = ‖z‖ ^ p := by
      conv_lhs => rhs; rw [← Real.rpow_one ‖z‖]
      rw [← Real.rpow_add hz_pos, sub_add_cancel]
    exact EReal.coe_le_coe_iff.mpr (hmul.trans_eq hrpow)

/-- For discrete marginals `\mu, \nu` with distinct support points `x, y` and power cost
`f(z) = \|z\|^p` (`1 < p`), the optimal convex-dominance `EReal` infimum equals the
finite-dimensional conic infimum. -/
theorem convexDominanceInf_rpow_eq_conicInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    {x : Fin m → E} {y : Fin n → E} (hx : Function.Injective x) (hy : Function.Injective y)
    {wμ : Fin m → ℝ} {wν : Fin n → ℝ} (hwμ_nn : ∀ i, 0 ≤ wμ i) (hwν_nn : ∀ j, 0 ≤ wν j)
    (hwμ_sum : ∑ i : Fin m, wμ i = 1) (hwν_sum : ∑ j : Fin n, wν j = 1)
    {p : ℝ} (hp : 1 < p) :
    convexDominanceInf (fun z : E ↦ ((‖z‖ ^ p : ℝ) : EReal))
        (discreteMarginal x wμ) (discreteMarginal y wν) =
      ⨅ (γw : Fin m → Fin n → ℝ) (qv : Fin m → Fin n → E) (r : Fin m → Fin n → ℝ)
        (_ : IsConicFeasible x y wμ wν p γw qv r),
        ((∑ i : Fin m, ∑ j : Fin n, r i j : ℝ) : EReal) := by
  obtain ⟨hf_conv, hf_lsc, hf_bot, hf_sup⟩ := rpow_admissible_props (E := E) hp
  have hμ_ffm := discreteMarginal_hasFiniteFirstMoment x hwμ_nn hwμ_sum
  have hν_ffm := discreteMarginal_hasFiniteFirstMoment y hwν_nn hwν_sum
  have _ := hμ_ffm.isProbabilityMeasure
  rw [convexDominanceInf_eq_m2otInf hμ_ffm hν_ffm hf_conv hf_lsc hf_bot hf_sup,
    m2otInf_eq_iInf_bimartingalePairs isClosed_univ isClosed_univ (by simp) (by simp) _]
  refine le_antisymm
    (le_iInf fun γw ↦ le_iInf fun qv ↦ le_iInf fun r ↦ le_iInf fun hfeas ↦
      (iInf₂_le _ (pair_discretePlan_mem_bimartingalePairs x y hp hfeas)).trans
        (m2otPairCost_rpow_discretePlan_le x y hp hfeas))
    (le_iInf fun ⟨γ, q⟩ ↦ le_iInf fun hp_mem ↦ ?_)
  obtain ⟨γw, qv, r, hfeas, _, _, hcost⟩ :=
    exists_conicFeasible_of_mem_bimartingalePairs hx hy hwμ_nn hwν_nn hwμ_sum hp hp_mem
  rw [hcost]; exact (iInf₂_le γw qv).trans (iInf₂_le r hfeas)

/-- For equal-mean discrete marginals with distinct support points `x, y` and `1 < p`, the real
conic infimum equals `convexDominanceInf`, is attained, and conic minimizers correspond directly to
optimal convex dominants `discreteDomMeasure γw qv`. -/
theorem sInf_conic_eq_convexDominanceInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    {x : Fin m → E} {y : Fin n → E} (hx : Function.Injective x) (hy : Function.Injective y)
    {wμ : Fin m → ℝ} {wν : Fin n → ℝ} (hwμ_nn : ∀ i, 0 ≤ wμ i) (hwν_nn : ∀ j, 0 ≤ wν j)
    (hwμ_sum : ∑ i : Fin m, wμ i = 1) (hwν_sum : ∑ j : Fin n, wν j = 1)
    (hmean : ∑ i : Fin m, wμ i • x i = ∑ j : Fin n, wν j • y j) {p : ℝ} (hp : 1 < p) :
    let conicSet := {d : (Fin m → Fin n → ℝ) × (Fin m → Fin n → E) × (Fin m → Fin n → ℝ) |
      IsConicFeasible x y wμ wν p d.1 d.2.1 d.2.2}
    let conicObj := fun d : (Fin m → Fin n → ℝ) × (Fin m → Fin n → E) × (Fin m → Fin n → ℝ) ↦
      ∑ i : Fin m, ∑ j : Fin n, d.2.2 i j
    let domObj := fun ρ : Measure E ↦ erealIntegral ρ (fun z : E ↦ ((‖z‖ ^ p : ℝ) : EReal))
    let domSet :=
      {ρ : Measure E | isCommonConvexDominant (discreteMarginal x wμ) (discreteMarginal y wν) ρ}
    ((sInf (conicObj '' conicSet) : ℝ) : EReal) =
        convexDominanceInf (fun z : E ↦ ((‖z‖ ^ p : ℝ) : EReal))
          (discreteMarginal x wμ) (discreteMarginal y wν) ∧
      (∃ d ∈ conicSet,
        IsMinOn conicObj conicSet d ∧ IsMinOn domObj domSet (discreteDomMeasure d.1 d.2.1)) ∧
      (∀ γw qv r, IsConicFeasible x y wμ wν p γw qv r → IsMinOn conicObj conicSet (γw, qv, r) →
        (∑ i : Fin m, ∑ j : Fin n, r i j =
            ∑ i : Fin m, ∑ j : Fin n,
              (if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1))) ∧
          IsMinOn domObj domSet (discreteDomMeasure γw qv)) ∧
      (∀ γw qv r, IsConicFeasible x y wμ wν p γw qv r →
        IsMinOn domObj domSet (discreteDomMeasure γw qv) →
        IsMinOn conicObj conicSet (γw, qv, fun i j ↦
          if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1))) := by
  intro conicSet conicObj domObj domSet
  let f : E → EReal := fun z ↦ ((‖z‖ ^ p : ℝ) : EReal)
  let μ := discreteMarginal x wμ
  let ν := discreteMarginal y wν
  obtain ⟨hf_conv, hf_lsc, hf_bot, hf_sup⟩ := rpow_admissible_props (E := E) hp
  have hμ_ffm := discreteMarginal_hasFiniteFirstMoment x hwμ_nn hwμ_sum
  have hν_ffm := discreteMarginal_hasFiniteFirstMoment y hwν_nn hwν_sum
  have hmean_meas : measureMean μ = measureMean ν := by
    rw [measureMean_discreteMarginal x hwμ_nn, measureMean_discreteMarginal y hwν_nn, hmean]
  have hbdd : BddBelow (conicObj '' conicSet) := by
    refine ⟨0, ?_⟩; rintro _ ⟨⟨γw, qv, r⟩, hfeas, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hfeas.1 i j).2.1
  have hr_ge : ∀ γw qv r, IsConicFeasible x y wμ wν p γw qv r →
      (∑ i : Fin m, ∑ j : Fin n,
        (if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1))) ≤
      ∑ i : Fin m, ∑ j : Fin n, r i j := fun γw qv r hfeas ↦ by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h0 : γw i j = 0
    · simp [h0, (hfeas.1 i j).2.1]
    · have hpos : 0 < γw i j := lt_of_le_of_ne (hfeas.1 i j).1 (Ne.symm h0)
      simp only [h0, ite_false]
      have h1 := mul_inv_smul_norm_rpow_le_of_cone hp hpos (hfeas.1 i j).2.1 (hfeas.1 i j).2.2
      rwa [mul_inv_smul_norm_rpow_eq hpos] at h1
  have htight_feas : ∀ γw qv r, IsConicFeasible x y wμ wν p γw qv r →
      IsConicFeasible x y wμ wν p γw qv (fun i j ↦
        if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)) := fun γw qv _ hfeas ↦ by
    refine ⟨fun i j ↦ ⟨(hfeas.1 i j).1, ?_, ?_⟩,
      hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
    · dsimp only; split_ifs
      · exact le_rfl
      · exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (hfeas.1 i j).1 _)
    · dsimp only
      by_cases h0 : γw i j = 0
      · have hp_inv : p⁻¹ ≠ 0 := inv_ne_zero (zero_lt_one.trans hp).ne'
        have h1p : 1 - p⁻¹ ≠ 0 := by
          simpa using (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)).ne'
        simp [h0, qv_eq_zero_of_cone hp (hfeas.1 i j).2.2 h0,
          Real.zero_rpow hp_inv, Real.zero_rpow h1p]
      · simp only [h0, ite_false]
        exact (norm_le_cone_of_div hp (lt_of_le_of_ne (hfeas.1 i j).1 (Ne.symm h0))).le
  have hforward : ∀ γw qv r, IsConicFeasible x y wμ wν p γw qv r →
      IsMinOn conicObj conicSet (γw, qv, r) →
      (∑ i : Fin m, ∑ j : Fin n, r i j =
          ∑ i : Fin m, ∑ j : Fin n,
            (if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1))) ∧
        IsMinOn domObj domSet (discreteDomMeasure γw qv) := fun γw qv r hfeas hmin_c ↦ by
    have hle_min : conicObj (γw, qv, r) ≤ conicObj (γw, qv, fun i j ↦
        if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)) :=
      hmin_c (htight_feas γw qv r hfeas)
    dsimp only [conicObj] at hle_min
    have hr_eq := le_antisymm hle_min (hr_ge γw qv r hfeas)
    have hmap_cost := discretePlan_vecRnDeriv_and_cost_eq hx hy hp hfeas
    have hmin_iff := isMinOn_m2otPairCost_iff_isMinOn_convexDominance hμ_ffm hν_ffm
      hf_conv hf_lsc hf_bot hf_sup (pair_discretePlan_mem_bimartingalePairs x y hp hfeas)
    rw [hmap_cost.1] at hmin_iff
    refine ⟨hr_eq, hmin_iff.mp fun p' hp' ↦ ?_⟩
    obtain ⟨γw', qv', r', hfeas', _, _, hcost'⟩ :=
      exists_conicFeasible_of_mem_bimartingalePairs hx hy hwμ_nn hwν_nn hwμ_sum hp hp'
    have hle' : conicObj (γw, qv, r) ≤ conicObj (γw', qv', r') := hmin_c hfeas'
    dsimp only [conicObj] at hle'
    dsimp only [Set.mem_ofPred_eq]; rw [hmap_cost.2, ← hr_eq, hcost', EReal.coe_le_coe_iff]
    exact hle'
  have hbackward : ∀ γw qv r, IsConicFeasible x y wμ wν p γw qv r →
      IsMinOn domObj domSet (discreteDomMeasure γw qv) →
      IsMinOn conicObj conicSet (γw, qv, fun i j ↦
        if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)) :=
    fun γw qv _ hfeas hmin_d ⟨γw', qv', r'⟩ hfeas' ↦ by
      have hmap_cost := discretePlan_vecRnDeriv_and_cost_eq hx hy hp hfeas
      have hmin_iff := isMinOn_m2otPairCost_iff_isMinOn_convexDominance hμ_ffm hν_ffm
        hf_conv hf_lsc hf_bot hf_sup (pair_discretePlan_mem_bimartingalePairs x y hp hfeas)
      rw [hmap_cost.1] at hmin_iff
      have hle_ereal := ((hmin_iff.mpr hmin_d)
        (pair_discretePlan_mem_bimartingalePairs x y hp hfeas')).trans
        (m2otPairCost_rpow_discretePlan_le x y hp hfeas')
      rwa [hmap_cost.2, EReal.coe_le_coe_iff] at hle_ereal
  have hex_att : ∃ d ∈ conicSet,
      IsMinOn conicObj conicSet d ∧ IsMinOn domObj domSet (discreteDomMeasure d.1 d.2.1) := by
    obtain ⟨_, _, _, hfin⟩ :=
      (convexDominanceInf_rpow_lt_top_iff hμ_ffm hν_ffm hmean_meas hp).mpr
        ⟨integrable_discreteMarginal x wμ _, integrable_discreteMarginal y wν _⟩
    have hm2ot_fin : m2otInf Set.univ Set.univ (fun q : E × E × E ↦ f q.2.2) μ ν < ⊤ :=
      (convexDominanceInf_eq_m2otInf hμ_ffm hν_ffm hf_conv hf_lsc hf_bot hf_sup).symm ▸ hfin
    obtain ⟨⟨γ_opt, q_opt⟩, hp_mem, _, hp_min⟩ :=
      exists_isMinOn_bimartingalePairs isClosed_univ isClosed_univ hμ_ffm hν_ffm
        (by simp) (by simp)
        (isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear hf_conv hf_lsc hf_bot hf_sup)
        hm2ot_fin
    obtain ⟨γw, qv, r, hfeas, hγ_eq, hq_eq, _⟩ :=
      exists_conicFeasible_of_mem_bimartingalePairs hx hy hwμ_nn hwν_nn hwμ_sum hp hp_mem
    have hdom_min : IsMinOn domObj domSet (discreteDomMeasure γw qv) := by
      have hmin_iff := isMinOn_m2otPairCost_iff_isMinOn_convexDominance hμ_ffm hν_ffm
        hf_conv hf_lsc hf_bot hf_sup hp_mem
      have hmap_cost := discretePlan_vecRnDeriv_and_cost_eq hx hy hp hfeas
      rw [hγ_eq, hq_eq] at hmap_cost; rw [← hmap_cost.1]; exact hmin_iff.mp hp_min
    exact ⟨(γw, qv, fun i j ↦ if γw i j = 0 then 0 else ‖qv i j‖ ^ p / γw i j ^ (p - 1)),
      htight_feas γw qv r hfeas, hbackward γw qv r hfeas hdom_min, hdom_min⟩
  have hsInf_eq : ((sInf (conicObj '' conicSet) : ℝ) : EReal) = convexDominanceInf f μ ν := by
    obtain ⟨d₀, hd₀_mem, hd₀_min, _⟩ := hex_att
    have hsInf_val : sInf (conicObj '' conicSet) = conicObj d₀ :=
      le_antisymm (csInf_le hbdd ⟨d₀, hd₀_mem, rfl⟩)
        (le_csInf ⟨conicObj d₀, d₀, hd₀_mem, rfl⟩ fun _ ⟨d, hd, hdeq⟩ ↦ hdeq ▸ hd₀_min hd)
    rw [hsInf_val, convexDominanceInf_rpow_eq_conicInf hx hy hwμ_nn hwν_nn hwμ_sum hwν_sum hp]
    refine le_antisymm
      (le_iInf fun γw ↦ le_iInf fun qv ↦ le_iInf fun r ↦ le_iInf fun hfeas ↦ by
        have hle : conicObj d₀ ≤ conicObj (γw, qv, r) := hd₀_min hfeas
        exact EReal.coe_le_coe_iff.mpr hle)
      ((iInf₂_le d₀.1 d₀.2.1).trans (iInf₂_le d₀.2.2 hd₀_mem))
  exact ⟨hsInf_eq, hex_att, hforward, hbackward⟩

end DiscreteConicFormulation

end Papers.arxiv_2510_27451
