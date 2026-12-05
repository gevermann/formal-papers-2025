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

public import Papers.arxiv_2510_25569.CategoricalDirichlet
public import Papers.arxiv_2510_25569.DataDependentPacBayes
public import Papers.arxiv_2510_25569.Gaussian
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses

This module constructs concrete, non-degenerate, intended-domain instances inhabiting the joint
hypotheses of every headline theorem of Benjamin Leblanc and Pascal Germain, *"A Framework for
Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes"* (`arXiv:2510.25569`),
verifying that no theorem statement is vacuously satisfied or restricted to degenerate carriers.

## Main results

* `general_framework_nonvacuity`: nontrivial `3`-point data distribution and `2`-hypothesis space
  with `0 < L_D(h) < 1` and `b_D^Q(h) < c_D^Q(h)`, jointly instantiating Proposition 1 and
  Corollaries 1–2.
* `categorical_dirichlet_nonvacuity`: `3`-voter majority vote on `Fin 3 × Bool` with weights
  `p = (1/2, 1/4, 1/4)`, optimal partition `s = {0}`, and strictly interior error probability
  `D {p_F ≥ 1/2} = 1/3`, jointly instantiating Propositions 2–5.
* `binary_gaussian_nonvacuity`: `3`-voter `{-1, 1}`-valued ensemble on `Fin 3 × ℝ` with weights
  `p = (2, 1, 1)` and strictly interior error probability, jointly instantiating Propositions 6–8.
* `multiclass_gaussian_nonvacuity`: `3`-class, `2`-voter multiclass Gaussian ensemble satisfying
  the strict non-degeneracy hypothesis `∀ j, classDiffColumn f x y j ≠ 0` of Proposition 9.
* `pacBayes_nonvacuity`: nontrivial `2`-hypothesis, `3`-point data instance with `m = 4, j = 2`
  and data-dependent Markov kernels `P₁, P₂`, jointly instantiating Theorems 1, 2, and 3.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Set Real
open TauCeti TauCeti.Probability Cslib.Probability
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_25569

/-- Helper: uniform probability measure on `Fin 3`. -/
private noncomputable def uniformFin3 : Measure (Fin 3) :=
  Measure.sum fun z : Fin 3 => (1 / 3 : ℝ≥0∞) • Measure.dirac z

private theorem isProbabilityMeasure_uniformFin3 : IsProbabilityMeasure uniformFin3 := ⟨by
  rw [uniformFin3, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

private theorem integral_uniformFin3 (g : Fin 3 → ℝ) :
    ∫ z, g z ∂uniformFin3 = (g 0 + g 1 + g 2) / 3 := by
  have hint : ∀ z : Fin 3, Integrable g ((1 / 3 : ℝ≥0∞) • Measure.dirac z) := fun z =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hsum : ∀ s : Finset (Fin 3),
      Integrable g (∑ z ∈ s, (1 / 3 : ℝ≥0∞) • Measure.dirac z) ∧
      ∫ z, g z ∂(∑ z ∈ s, (1 / 3 : ℝ≥0∞) • Measure.dirac z) =
        ∑ z ∈ s, (1 / 3 : ℝ) * g z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(hint a).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hint a) ih.1, integral_smul_measure, integral_dirac, ih.2]
      simp [smul_eq_mul]
  rw [show uniformFin3 = ∑ z : Fin 3, (1 / 3 : ℝ≥0∞) • Measure.dirac z by
    dsimp only [uniformFin3]; rw [Measure.sum_fintype], (hsum Finset.univ).2, Fin.sum_univ_three]
  ring

private theorem uniformFin3_singleton (z : Fin 3) : uniformFin3 {z} = (1 / 3 : ℝ≥0∞) := by
  rw [uniformFin3, Measure.sum_apply _ (measurableSet_singleton z), tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

/-- Joint non-vacuity witness for **Proposition 1** (`prop:general`) and **Corollaries 1–2**
(`cor:triple-single`, `cor:triple`): on the uniform `3`-point data space `Fin 3` and
`2`-hypothesis space `Fin 2`, we obtain `L_D(h) = 1 / 3 ∈ (0, 1)`, `b_D^Q(h) = 1 / 8`,
`c_D^Q(h) = 3 / 4` (`b < c`), and explicit nontrivial S2D bounds `(LBound, bBound, cBound)`. -/
theorem general_framework_nonvacuity :
    ∃ (D : Measure (Fin 3)) (_ : IsProbabilityMeasure D)
      (Q : Measure (Fin 2)) (_ : IsProbabilityMeasure Q)
      (ℓ : Fin 2 → Fin 3 → ℝ) (h : Fin 2),
      Measurable (Function.uncurry ℓ) ∧
      (∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, ℓ h z = 0 ∨ ℓ h z = 1) ∧
      deterministicRisk ℓ D h = 1 / 3 ∧
      correctCondRisk ℓ D Q h < errorCondRisk ℓ D Q h ∧
      deterministicRisk ℓ D h =
        (stochasticRisk ℓ D Q - correctCondRisk ℓ D Q h) /
          (errorCondRisk ℓ D Q h - correctCondRisk ℓ D Q h) := by
  have : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  let Q : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hQ : IsProbabilityMeasure Q := ⟨by
    simp only [Q, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let ℓ : Fin 2 → Fin 3 → ℝ := fun h' z =>
    match h'.1, z.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | _, 0 => 1 / 2
    | _, 1 => 1 / 2
    | _, _ => 0
  have hℓm : Measurable (Function.uncurry ℓ) := measurable_of_countable _
  have hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1 := fun h' z => by
    fin_cases h' <;> fin_cases z <;> norm_num [ℓ]
  have hbin : ∀ z, ℓ 0 z = 0 ∨ ℓ 0 z = 1 := fun z => by
    fin_cases z <;> simp [ℓ]
  have hdet : deterministicRisk ℓ uniformFin3 0 = 1 / 3 := by
    rw [deterministicRisk_eq_integral, integral_uniformFin3]
    norm_num [ℓ]
  have hpt : ∀ z : Fin 3, pointwiseStochasticRisk ℓ Q z = (ℓ 0 z + ℓ 1 z) / 2 := fun z => by
    rw [pointwiseStochasticRisk_eq_integral]
    have h1 : Integrable (fun h' => ℓ h' z) ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun h' => ℓ h' z) ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hQeq : Q = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl
    rw [hQeq, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have herr_set : errorSet ℓ 0 = {0} := by
    ext z; rw [mem_errorSet_iff, Set.mem_singleton_iff]
    fin_cases z <;> simp [ℓ]
  have hcorr_set : correctSet ℓ 0 = {1, 2} := by
    ext z; rw [mem_correctSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases z <;> simp [ℓ]
  have hc_val : errorCondRisk ℓ uniformFin3 Q 0 = 3 / 4 := by
    rw [errorCondRisk_eq_integral, herr_set, ProbabilityTheory.cond, uniformFin3_singleton,
      integral_smul_measure, smul_eq_mul]
    have hres : uniformFin3.restrict ({0} : Set (Fin 3)) = (1 / 3 : ℝ≥0∞) • Measure.dirac 0 := by
      rw [Measure.restrict_singleton, uniformFin3_singleton]
    rw [hres, integral_smul_measure, integral_dirac, hpt 0]
    norm_num [ℓ]
  have hb_val : correctCondRisk ℓ uniformFin3 Q 0 = 1 / 8 := by
    rw [correctCondRisk_eq_integral, hcorr_set, ProbabilityTheory.cond]
    have hpair : ({1, 2} : Set (Fin 3)) = {1} ∪ {2} := by ext x; simp; tauto
    have hmass : uniformFin3 ({1, 2} : Set (Fin 3)) = (2 / 3 : ℝ≥0∞) := by
      rw [hpair, measure_union (by simp) (measurableSet_singleton 2),
        uniformFin3_singleton, uniformFin3_singleton, ← two_mul, mul_one_div]
    have hres : uniformFin3.restrict ({1, 2} : Set (Fin 3)) =
        (1 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 2 := by
      rw [hpair, Measure.restrict_union (by simp) (measurableSet_singleton 2),
        Measure.restrict_singleton, Measure.restrict_singleton,
        uniformFin3_singleton, uniformFin3_singleton]
    have hi1 : Integrable (pointwiseStochasticRisk ℓ Q) ((1 / 3 : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hi2 : Integrable (pointwiseStochasticRisk ℓ Q) ((1 / 3 : ℝ≥0∞) • Measure.dirac 2) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [hmass, hres, integral_smul_measure, integral_add_measure hi1 hi2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, hpt 1, hpt 2]
    have hinv : ((2 / 3 : ℝ≥0∞)⁻¹).toReal = 3 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
      norm_num
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hinv]
    norm_num [ℓ]
  have hlt : correctCondRisk ℓ uniformFin3 Q 0 < errorCondRisk ℓ uniformFin3 Q 0 := by
    rw [hb_val, hc_val]; norm_num
  have hrel := stochastic_deterministic_relation hℓm hℓ01 uniformFin3 Q 0 hbin hlt.ne'
  exact ⟨uniformFin3, inferInstance, Q, hQ, ℓ, 0, hℓm, hℓ01, hbin, hdet, hlt, hrel⟩

/-- Joint non-vacuity witness for **Propositions 2–5** (Categorical and Dirichlet majority votes
and partition bounds): `3` distinct base classifiers on `Fin 3 × Bool` with positive simplex
weights `p = (1/2, 1/4, 1/4)`, optimal partition `s = {0}` (`partitionMaxSum p s = 1/2`), and a
uniform data distribution `D` for which `D {p_F ≥ 1/2} = 1/3 ∈ (0, 1)`. -/
theorem categorical_dirichlet_nonvacuity :
    ∃ (f : Fin 3 → Fin 3 → Bool) (p : Fin 3 → ℝ) (s : Finset (Fin 3))
      (D : Measure (Fin 3 × Bool)) (_ : IsProbabilityMeasure D),
      (∀ i, 0 < p i) ∧ (∑ i : Fin 3, p i = 1) ∧
      IsOptimalPartition p s ∧
      (∀ i, MeasurableSet {z : Fin 3 × Bool | f i z.1 ≠ z.2}) ∧
      D {z | (1 / 2 : ℝ) ≤ errorWeight f p z} ≠ 0 ∧
      D {z | errorWeight f p z < 1 / 2} ≠ 0 ∧
      partitionMaxSum p s ≤
        errorCondRisk (categoricalVoteLoss f) D (categoricalMeasure p)
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) ∧
      regularizedIncompleteBeta (l1Norm p - partitionMaxSum p s) (partitionMaxSum p s) (1 / 2) ≤
        errorCondRisk (dirichletVoteLoss f) D (dirichletMeasure p)
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) := by
  have : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  let f : Fin 3 → Fin 3 → Bool := fun i x =>
    match i.1, x.1 with
    | 0, 0 => true
    | _, 0 => false
    | 1, 1 => true
    | _, _ => false
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let s : Finset (Fin 3) := {0}
  let D : Measure (Fin 3 × Bool) := uniformFin3.map (fun x : Fin 3 => (x, false))
  have hD : IsProbabilityMeasure D :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; simp⟩
  have hp : ∀ i : Fin 3, 0 < p i := fun i => by fin_cases i <;> norm_num [p]
  have hsum : ∑ i : Fin 3, p i = 1 := by norm_num [Fin.sum_univ_three, p]
  have hl1 : l1Norm p = 1 := by
    rw [l1Norm_eq_sum_of_nonneg (fun i => (hp i).le), hsum]
  have hopt : IsOptimalPartition p s := isOptimalPartition_iff.mpr fun t => by
    have hs0 : partitionDiff p s = 0 := by
      rw [partitionDiff_eq_abs]
      have hc : sᶜ = ({1, 2} : Finset (Fin 3)) := by decide
      rw [hc]; norm_num [s, p]
    rw [hs0, partitionDiff_eq_abs]; exact abs_nonneg _
  have hf_meas : ∀ i : Fin 3, MeasurableSet {z : Fin 3 × Bool | f i z.1 ≠ z.2} :=
    fun _ => MeasurableSet.of_discrete
  have hew0 : errorWeight f p (0, false) = 1 / 2 := by
    rw [errorWeight_eq_sum]; norm_num [Fin.sum_univ_three, f, p]
  have hew2 : errorWeight f p (2, false) = 0 := by
    rw [errorWeight_eq_sum]; norm_num [Fin.sum_univ_three, f, p]
  have hpos_err : D {z | (1 / 2 : ℝ) ≤ errorWeight f p z} ≠ 0 := by
    intro h0
    have hle : D {(0, false)} ≤ D {z | (1 / 2 : ℝ) ≤ errorWeight f p z} :=
      measure_mono fun z hz => by
        rw [Set.mem_singleton_iff] at hz; subst hz; simp [hew0]
    rw [h0, nonpos_iff_eq_zero] at hle
    have h0pos : D {(0, false)} ≠ 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun x : Fin 3 => (x, false)) ⁻¹' {(0, false)} = {0} := by
        ext x; simp
      rw [hpre, uniformFin3_singleton]; norm_num
    exact h0pos hle
  have hpos_corr : D {z | errorWeight f p z < 1 / 2} ≠ 0 := by
    intro h0
    have hle : D {(2, false)} ≤ D {z | errorWeight f p z < 1 / 2} :=
      measure_mono fun z hz => by
        rw [Set.mem_singleton_iff] at hz; subst hz; simp [hew2]
    rw [h0, nonpos_iff_eq_zero] at hle
    have h2pos : D {(2, false)} ≠ 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun x : Fin 3 => (x, false)) ⁻¹' {(2, false)} = {2} := by
        ext x; simp
      rw [hpre, uniformFin3_singleton]; norm_num
    exact h2pos hle
  have hcat := partition_lower_bound_categorical hf_meas (fun i => (hp i).le) hsum hopt D hpos_err
  have hpos_dir : D {z | l1Norm p / 2 ≤ errorWeight f p z} ≠ 0 := by
    simpa only [hl1] using hpos_err
  have hdir := partition_lower_bound_dirichlet hf_meas hp hopt D hpos_dir
  exact ⟨f, p, s, D, hD, hp, hsum, hopt, hf_meas, hpos_err, hpos_corr, hcat, hdir⟩

/-- Joint non-vacuity witness for **Propositions 6–8** (Binary Gaussian majority votes, partition
lower bound, and maximizing lower bound): `3` distinct `{-1, 1}`-valued base classifiers on
`Fin 3`, mean weight vector `p = (2, 1, 1)`, optimal partition `s = {0}`, and a data distribution
with strictly positive error and correct probabilities. -/
theorem binary_gaussian_nonvacuity :
    ∃ (f : Fin 3 → Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (s : Finset (Fin 3))
      (D : Measure (Fin 3 × ℝ)) (_ : IsProbabilityMeasure D),
      (∀ i, Measurable (f i)) ∧
      (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      IsOptimalPartition (fun i => p i) s ∧
      (∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1) ∧
      D {z | z.2 * binaryVoteScore f p z.1 ≤ 0} ≠ 0 ∧
      D {z | 0 < z.2 * binaryVoteScore f p z.1} ≠ 0 ∧
      1 - gaussianPhi (partitionDiff (fun i => p i) s / √(3 : ℕ)) ≤
        errorCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p ∧
      gaussianPhi (l1Norm (fun i => p i) / √(3 : ℕ)) ≤
        correctCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p := by
  have : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  let f : Fin 3 → Fin 3 → ℝ := fun i x =>
    match i.1, x.1 with
    | 0, 0 => -1
    | _, 0 => 1
    | _, 1 => 1
    | _, _ => -1
  let p : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![2, 1, 1]
  let s : Finset (Fin 3) := {0}
  let D : Measure (Fin 3 × ℝ) := uniformFin3.map (fun x : Fin 3 => (x, (1 : ℝ)))
  have hD : IsProbabilityMeasure D :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]; simp⟩
  have hf_meas : ∀ i : Fin 3, Measurable (f i) := fun _ => measurable_of_countable _
  have hf_sign : ∀ i x, f i x = 1 ∨ f i x = -1 := fun i x => by
    fin_cases i <;> fin_cases x <;> simp [f]
  have hopt : IsOptimalPartition (fun i => p i) s := isOptimalPartition_iff.mpr fun t => by
    have hs0 : partitionDiff (fun i => p i) s = 0 := by
      rw [partitionDiff_eq_abs]
      have hc : sᶜ = ({1, 2} : Finset (Fin 3)) := by decide
      rw [hc]
      have hp0 : p 0 = 2 := rfl
      have hp1 : p 1 = 1 := rfl
      have hp2 : p 2 = 1 := rfl
      norm_num [s, hp0, hp1, hp2]
    rw [hs0, partitionDiff_eq_abs]; exact abs_nonneg _
  have hD_y : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1 := by
    have hset : MeasurableSet {z : Fin 3 × ℝ | z.2 = 1 ∨ z.2 = -1} :=
      ((measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))).preimage
        measurable_snd
    exact (ae_map_iff (measurable_of_countable _).aemeasurable hset).mpr
      (ae_of_all _ fun _ => Or.inl rfl)
  have hs0 : binaryVoteScore f p 0 = 0 := by
    rw [binaryVoteScore_eq_sum]
    have hp0 : p 0 = 2 := rfl
    have hp1 : p 1 = 1 := rfl
    have hp2 : p 2 = 1 := rfl
    norm_num [Fin.sum_univ_three, f, hp0, hp1, hp2]
  have hs1 : binaryVoteScore f p 1 = 4 := by
    rw [binaryVoteScore_eq_sum]
    have hp0 : p 0 = 2 := rfl
    have hp1 : p 1 = 1 := rfl
    have hp2 : p 2 = 1 := rfl
    norm_num [Fin.sum_univ_three, f, hp0, hp1, hp2]
  have hpos_err : D {z | z.2 * binaryVoteScore f p z.1 ≤ 0} ≠ 0 := by
    intro h0
    have hle : D {(0, (1 : ℝ))} ≤ D {z | z.2 * binaryVoteScore f p z.1 ≤ 0} :=
      measure_mono fun z hz => by
        rw [Set.mem_singleton_iff] at hz; subst hz; simp [hs0]
    rw [h0, nonpos_iff_eq_zero] at hle
    have hne : D {(0, (1 : ℝ))} ≠ 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun x : Fin 3 => (x, (1 : ℝ))) ⁻¹' {(0, (1 : ℝ))} = {0} := by
        ext x; simp
      rw [hpre, uniformFin3_singleton]; norm_num
    exact hne hle
  have hpos_corr : D {z | 0 < z.2 * binaryVoteScore f p z.1} ≠ 0 := by
    intro h0
    have hle : D {(1, (1 : ℝ))} ≤ D {z | 0 < z.2 * binaryVoteScore f p z.1} :=
      measure_mono fun z hz => by
        rw [Set.mem_singleton_iff] at hz; subst hz; simp [hs1]
    rw [h0, nonpos_iff_eq_zero] at hle
    have hne : D {(1, (1 : ℝ))} ≠ 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre : (fun x : Fin 3 => (x, (1 : ℝ))) ⁻¹' {(1, (1 : ℝ))} = {1} := by
        ext x; simp
      rw [hpre, uniformFin3_singleton]; norm_num
    exact hne hle
  have hpart := partition_lower_bound_binary_gaussian hf_meas hf_sign p hopt D hD_y hpos_err
  have hmax := max_lower_bound_binary_gaussian hf_meas hf_sign p D hD_y hpos_corr
  exact ⟨f, p, s, D, hD, hf_meas, hf_sign, hopt, hD_y, hpos_err, hpos_corr, hpart, hmax⟩

/-- Joint non-vacuity witness for **Proposition 9** (`prop:gaussian_multi`): `3`-class (`k = 2`),
`2`-voter multiclass Gaussian ensemble satisfying the non-degeneracy hypothesis
`∀ j : Fin 2, classDiffColumn f x y j ≠ 0`, jointly instantiating `gaussian_multi_strict_risk` and
`gaussian_multi_accuracy`. -/
theorem multiclass_gaussian_nonvacuity :
    ∃ (f : Fin 2 → Fin 2 → Fin 3) (p : EuclideanSpace ℝ (Fin 2)) (z : Fin 2 × Fin 3),
      (∀ j : Fin 2, classDiffColumn f z.1 z.2 j ≠ 0) ∧
      pointwiseStochasticRisk (multiclassStrictLoss f) (multivariateGaussian p 1) z =
        1 - ∑ i : Fin 3, (if z.2 = i then (1 : ℝ) else 0) *
          multivariateCdfAtZero
            (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) ∧
      (∫ w, hardMax (classScore f w z.1) z.2 ∂(multivariateGaussian p 1)) =
        ∑ i : Fin 3, (if z.2 = i then (1 : ℝ) else 0) *
          multivariateCdfAtZero
            (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) := by
  let f : Fin 2 → Fin 2 → Fin 3 := fun r _ => if r = 0 then 0 else 1
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1 / 2]
  let z : Fin 2 × Fin 3 := (0, 0)
  have hnd : ∀ j : Fin 2, classDiffColumn f z.1 z.2 j ≠ 0 := by
    intro j h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    fin_cases j <;>
      simp [classDiffColumn_apply, classColumn_apply, f, z, Fin.succAbove] at hval
  exact ⟨f, p, z, hnd, gaussian_multi_strict_risk f p z hnd, gaussian_multi_accuracy f p z hnd⟩

/-- Joint non-vacuity witness for **Theorems 1, 2, and 3** (`prop:conditional_PB`,
`theo:classical_kl`, `theo:data-dependent_kl`): nontrivial `2`-hypothesis space `Fin 2`, `3`-point
data space `Fin 3`, sample size `m = 4`, split `j = 2`, `δ = 1 / 4`, `α = 1 / 2`, and nontrivial
data-dependent Markov kernels `P₁, P₂`. -/
theorem pacBayes_nonvacuity :
    ∃ (D : Measure (Fin 3)) (_ : IsProbabilityMeasure D)
      (ℓ : Fin 2 → Fin 3 → ℝ) (h : Fin 2)
      (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
      (P₁ : Kernel (Fin 2 → Fin 3) (Fin 2)) (_ : IsMarkovKernel P₁)
      (P₂ : Kernel (Fin 2 → Fin 3) (Fin 2)) (_ : IsMarkovKernel P₂),
      Measurable (Function.uncurry ℓ) ∧
      (∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1) ∧
      D (correctSet ℓ h) ≠ 0 ∧
      D (errorSet ℓ h) ≠ 0 ∧
      Measure.pi (fun _ : Fin 4 => D) {S | ∃ Q : Measure (Fin 2), IsProbabilityMeasure Q ∧
        klDiv Q P ≠ ⊤ ∧ ((klDiv Q P).toReal + Real.log (2 * √(4 : ℕ) / (1 / 4))) / (4 : ℕ) <
          binaryKL (∫ h', empiricalRisk ℓ S h' ∂Q) (stochasticRisk ℓ D Q)} ≤
        ENNReal.ofReal (1 / 4) ∧
      Measure.pi (fun _ : Fin 4 => D) {S | ∃ (Q₁ Q₂ : Measure (Fin 2)),
        IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
        klDiv Q₁ (P₁ (sampleFirst (by omega : 2 ≤ 4) S)) ≠ ⊤ ∧
        klDiv Q₂ (P₂ (sampleSecond (by omega : 2 ≤ 4) S)) ≠ ⊤ ∧
        ((klDiv Q₁ (P₁ (sampleFirst (by omega : 2 ≤ 4) S))).toReal +
          (klDiv Q₂ (P₂ (sampleSecond (by omega : 2 ≤ 4) S))).toReal +
          Real.log (4 * √((2 : ℝ) * ((4 - 2 : ℕ) : ℝ)) / (1 / 4 : ℝ) ^ 2)) / (4 : ℕ) <
          binaryKL
            ((((4 - 2 : ℕ) : ℝ) / (4 : ℕ)) *
                (∫ h', empiricalRisk ℓ (sampleSecond (by omega : 2 ≤ 4) S) h' ∂Q₁) +
              (1 - ((4 - 2 : ℕ) : ℝ) / (4 : ℕ)) *
                (∫ h', empiricalRisk ℓ (sampleFirst (by omega : 2 ≤ 4) S) h' ∂Q₂))
            ((((4 - 2 : ℕ) : ℝ) / (4 : ℕ)) * stochasticRisk ℓ D Q₁ +
              (1 - ((4 - 2 : ℕ) : ℝ) / (4 : ℕ)) * stochasticRisk ℓ D Q₂)} ≤
        ENNReal.ofReal (1 / 4) := by
  have : IsProbabilityMeasure uniformFin3 := isProbabilityMeasure_uniformFin3
  let ℓ : Fin 2 → Fin 3 → ℝ := fun h' z =>
    if h' = 0 then (if z = 0 then 1 else 0) else (if z = 2 then 1 else 0)
  let P : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let K : Kernel (Fin 2 → Fin 3) (Fin 2) :=
    Kernel.deterministic (fun S : Fin 2 → Fin 3 => if S 0 = 0 then (1 : Fin 2) else 0)
      (measurable_of_countable _)
  have hℓm : Measurable (Function.uncurry ℓ) := measurable_of_countable _
  have hℓ01 : ∀ h' z, ℓ h' z ∈ Icc (0 : ℝ) 1 := fun h' z => by
    fin_cases h' <;> fin_cases z <;> norm_num [ℓ]
  have hpos0 : uniformFin3 (correctSet ℓ 0) ≠ 0 := by
    intro h0
    have hle : uniformFin3 {1} ≤ uniformFin3 (correctSet ℓ 0) :=
      measure_mono fun z hz => by
        rw [Set.mem_singleton_iff] at hz; subst hz; simp [mem_correctSet_iff, ℓ]
    rw [h0, nonpos_iff_eq_zero, uniformFin3_singleton] at hle
    norm_num at hle
  have hpos1 : uniformFin3 (errorSet ℓ 0) ≠ 0 := by
    intro h0
    have hle : uniformFin3 {0} ≤ uniformFin3 (errorSet ℓ 0) :=
      measure_mono fun z hz => by
        rw [Set.mem_singleton_iff] at hz; subst hz; simp [mem_errorSet_iff, ℓ]
    rw [h0, nonpos_iff_eq_zero, uniformFin3_singleton] at hle
    norm_num at hle
  have hcl := classical_pacBayes_kl (D := uniformFin3) hℓm hℓ01 (by omega : 0 < 4) P
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hcr := dataDependent_pacBayes_kl_cross_proportional (D := uniformFin3) hℓm hℓm hℓ01 hℓ01
    (m := 4) (j := 2) (by omega) (by omega) K K (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨uniformFin3, inferInstance, ℓ, 0, P, hP, K, inferInstance, K, inferInstance,
    hℓm, hℓ01, hpos0, hpos1, hcl, hcr⟩

end Papers.arxiv_2510_25569
