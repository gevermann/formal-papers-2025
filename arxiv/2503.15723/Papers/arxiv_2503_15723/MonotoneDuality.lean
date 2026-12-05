module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.MMSEPoly
public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Minimax Duality and Bayes Risk Concavity for Planted Subsets (`arxiv-2503.15723`)

Formalizes the planted subset Bayes risk, randomized Bayes risk, Sion minimax equality
(`eq:minimax`, `non-sparse_iz.tex:379-382`), existence of a least-favorable prior, and
concavity of the MMSE in the prior (`non-sparse_iz.tex:376-386`).

## Main declarations

- `Papers.«arxiv-2503.15723».simplexSet`, `priorOfWeight`
- `Papers.«arxiv-2503.15723».subsetBayesRisk`, `randomizedSubsetBayesRisk`
- `Papers.«arxiv-2503.15723».minimaxRate_eq_inf_sup`, `exists_leastFavorablePrior`
- `Papers.«arxiv-2503.15723».plantedSubsetMMSE_concaveOn`
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Matrix ProbabilityTheory

/-! ### 0. Finite-Space Measure and Conditional Expectation Helpers -/

lemma measFinset (X : Type*) [Finite X] : MeasurableSingletonClass (Finset X) :=
  ⟨measurableSet_singleton_finset⟩

private lemma sum_measureReal_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

private lemma integral_indicator_eq_measureReal {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (S : Set α) :
    ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real S := by
  rw [integral_indicator (Set.toFinite S).measurableSet, setIntegral_const, smul_eq_mul, mul_one]

lemma measure_eq_of_real_singleton_eq' {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  ext A _; rw [← (Set.toFinite A).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; have hx := h x; simp only [measureReal_def] at hx
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top ν {x}), hx]

lemma ae_of_real_compl_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : Set α} (h : μ.real Sᶜ = 0) : ∀ᵐ a ∂μ, a ∈ S := by
  rw [ae_iff, show {a | a ∉ S} = Sᶜ from rfl]
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h

lemma measureReal_eq_sum_ite {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (P : α → Prop)
    [DecidablePred P] : μ.real {a | P a} = ∑ a : α, if P a then μ.real {a} else 0 := by
  rw [← integral_indicator_eq_measureReal, integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp

private lemma condExp_comap_snd_eq_fst' {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (α × β)) (g : α × β → E)
    (a₀ : α) (ω : α × β) : μ[g | MeasurableSpace.comap Prod.snd inferInstance] (a₀, ω.2) =
      μ[g | MeasurableSpace.comap Prod.snd inferInstance] ω := by
  let m : MeasurableSpace (α × β) := MeasurableSpace.comap Prod.snd inferInstance
  have hsm : StronglyMeasurable[m] (μ[g | m]) := stronglyMeasurable_condExp
  have happ : ∀ j : ℕ, hsm.approx j (a₀, ω.2) = hsm.approx j ω := fun j ↦ by
    obtain ⟨t, _, ht⟩ := @MeasureTheory.SimpleFunc.measurableSet_fiber (α × β) E m
      (hsm.approx j) (hsm.approx j ω)
    have hm : (a₀, ω.2) ∈ Prod.snd ⁻¹' t := by change ω ∈ Prod.snd ⁻¹' t; rw [ht]; rfl
    rwa [ht] at hm
  exact tendsto_nhds_unique
    (by simpa [← happ] using hsm.tendsto_approx (a₀, ω.2)) (hsm.tendsto_approx ω)

lemma uniformOn_singleton_real' {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Set α) (a : α) [Decidable (a ∈ S)] :
    (uniformOn S).real {a} = if a ∈ S then (S.ncard : ℝ)⁻¹ else 0 := by
  classical
  have hS := Set.toFinite S; have hSU := hS.inter_of_left {a}; rw [measureReal_def]
  conv_lhs => rw [← hS.coe_toFinset, ← (Set.finite_singleton a).coe_toFinset]
  rw [ProbabilityTheory.uniformOn_apply_finset, show #(hS.toFinset ∩ (Set.finite_singleton
      a).toFinset) = (S ∩ {a}).ncard by rw [← Set.Finite.toFinset_inter hS _ (h := hSU),
      Set.ncard_eq_toFinset_card _ hSU], Set.ncard_eq_toFinset_card _ hS]
  by_cases ha : a ∈ S <;> [rw [show S ∩ {a} = {a} by ext; simp [ha]];
    rw [show S ∩ {a} = ∅ by ext; simp [ha]]] <;> simp [ha, one_div]

lemma uniformOn_ae_mem' {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Set α) : ∀ᵐ a ∂(uniformOn S), a ∈ S := by
  classical
  let _ := Fintype.ofFinite α; refine ae_of_real_compl_eq_zero ?_; rw [measureReal_eq_sum_ite]
  exact Finset.sum_eq_zero fun a _ ↦ by by_cases h : a ∈ S <;> simp [uniformOn_singleton_real', h]

lemma ae_mem_of_prior_support {X : Type*} {P : Finset X → Prop} {π : Measure (Finset X)}
    (hsupp : ∀ᵐ A ∂π, P A) {A : Finset X} (hA : π.real {A} ≠ 0) : P A :=
  by_contra fun _ ↦ hA (by simp [measureReal_def, measure_mono_null
    (fun B hB ↦ by rwa [Set.mem_singleton_iff.mp hB]) (ae_iff.mp hsupp)])

lemma ae_card_of_uniform_prior {X : Type*} {k : ℕ} {𝒜 : Set (Finset X)}
    (hunif : ∀ A ∈ 𝒜, A.card = k) {π : Measure (Finset X)} (hsupp : ∀ᵐ A ∂π, A ∈ 𝒜) :
    ∀ᵐ A ∂π, A.card = k := by filter_upwards [hsupp] with A hA using hunif A hA

lemma integral_plantedSubsetJoint_eq_sum {X : Type*} [Fintype X] [DecidableEq X]
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval)
    (f : Finset X × Finset X → ℝ) : ∫ ω, f ω ∂(plantedSubsetJoint X π p) =
      ∑ A : Finset X, π.real {A} * ∫ B, f (A, A ∪ B) ∂(bernoulliFinsetMeasure X p) := by
  classical
  let _ := measFinset X
  rw [plantedSubsetJoint_def, integral_map (measurable_of_finite_finset_prod _).aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_prod _ Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]

private lemma bernoulliFinsetMeasure_principalUpper_real {X : Type*} [Fintype X]
    (p : unitInterval) (T : Finset X) :
    (bernoulliFinsetMeasure X p).real {B : Finset X | T ⊆ B} = (p : ℝ) ^ T.card := by
  classical
  let _ := measFinset X
  rw [measureReal_eq_sum_ite, ← BooleanFunction.pBiasedMeasure_principalUpper (p : ℝ) T,
    BooleanFunction.pBiasedMeasure_def]
  exact Finset.sum_congr rfl fun B _ ↦ by
    by_cases h : T ⊆ B <;> simp [h, bernoulliFinsetMeasure_real_singleton]

lemma integral_bernoulli_ite_subset {X : Type*} [Fintype X] [DecidableEq X]
    (p : unitInterval) (U : Finset X) (c : ℝ) :
    ∫ B, (if U ⊆ B then c else 0) ∂(bernoulliFinsetMeasure X p) = c * (p : ℝ) ^ U.card := by
  classical
  rw [show (fun B : Finset X ↦ if U ⊆ B then c else 0) = ({B : Finset X | U ⊆ B}).indicator
      (fun _ ↦ c) by ext B; by_cases h : U ⊆ B <;> simp [h],
    integral_indicator (measurableSet_of_finite_finset _), setIntegral_const, smul_eq_mul,
    mul_comm, bernoulliFinsetMeasure_principalUpper_real]

lemma plantedSubsetJoint_real_event {X : Type*} [Fintype X] [DecidableEq X]
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval)
    (E : Set (Finset X × Finset X)) : (plantedSubsetJoint X π p).real E =
      ∑ A : Finset X, π.real {A} * (bernoulliFinsetMeasure X p).real {B | (A, A ∪ B) ∈ E} := by
  classical
  let _ := measFinset X
  rw [← integral_indicator_eq_measureReal (plantedSubsetJoint X π p) E,
    integral_plantedSubsetJoint_eq_sum]
  refine Finset.sum_congr rfl fun A _ ↦ congrArg (π.real {A} * ·) <|
    (integral_congr_ae (ae_of_all _ fun B ↦ by by_cases h : (A, A ∪ B) ∈ E <;> simp [h])).trans
      (integral_indicator_eq_measureReal (bernoulliFinsetMeasure X p) {B | (A, A ∪ B) ∈ E})

lemma plantedSubsetJoint_ae_of_prior {X : Type*} [Fintype X] [DecidableEq X]
    {π : Measure (Finset X)} [IsProbabilityMeasure π] {p : unitInterval}
    {P : Finset X × Finset X → Prop} (h : ∀ A, π.real {A} ≠ 0 → ∀ B, P (A, A ∪ B)) :
    ∀ᵐ ω ∂(plantedSubsetJoint X π p), P ω := by
  classical
  let _ := measFinset X; refine ae_of_real_compl_eq_zero (μ := plantedSubsetJoint X π p) ?_
  rw [plantedSubsetJoint_real_event]; refine Finset.sum_eq_zero fun A _ ↦ ?_
  by_cases hpi : π.real {A} = 0; · simp [hpi]
  · rw [show {B : Finset X | (A, A ∪ B) ∈ {ω | P ω}ᶜ} = ∅ by ext B; simp [h A hpi B],
      measureReal_empty, mul_zero]

lemma ae_pos_subsetPosteriorNorm {X : Type*} [Fintype X]
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval) :
    ∀ᵐ ω ∂(plantedSubsetJoint X π p), 0 < subsetPosteriorNorm π ω.2 := by
  classical
  exact plantedSubsetJoint_ae_of_prior fun A hpi B ↦
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm hpi)).trans_le <|
      subsetPosteriorNorm_def π (A ∪ B) ▸ Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.subset_union_left⟩)

lemma minimaxRate_nonneg {X : Type*} [Fintype X] (k : ℕ) (𝒜 : Set (Finset X)) (p : unitInterval) :
    0 ≤ minimaxRate k 𝒜 p :=
  minimaxRate_def k 𝒜 p ▸ Real.sSup_nonneg fun _ ⟨π, _, _, h⟩ ↦ h ▸ plantedSubsetMMSE_nonneg X k π p

lemma minimaxRate_le_one {X : Type*} [Fintype X] (k : ℕ) {𝒜 : Set (Finset X)}
    (hunif : ∀ A ∈ 𝒜, A.card = k) (p : unitInterval) : minimaxRate k 𝒜 p ≤ 1 :=
  minimaxRate_def k 𝒜 p ▸ Real.sSup_le (fun _ ⟨_, _, hπ, h⟩ ↦
    h ▸ plantedSubsetMMSE_le_one X (ae_card_of_uniform_prior hunif hπ) p) zero_le_one

/-! ### 1. Bayes Risk, Sion Minimax Equality (`eq:minimax`), and Prior Concavity -/

section MinimaxDuality

/-- The standard probability simplex of weight vectors supported on `𝒜 : Set (Finset X)`. -/
def simplexSet {X : Type*} [Fintype X] (𝒜 : Set (Finset X)) : Set (Finset X → ℝ) :=
  {w | (∀ A, 0 ≤ w A) ∧ (∀ A ∉ 𝒜, w A = 0) ∧ ∑ A : Finset X, w A = 1}

lemma simplexSet_def {X : Type*} [Fintype X] (𝒜 : Set (Finset X)) :
    simplexSet 𝒜 = {w | (∀ A, 0 ≤ w A) ∧ (∀ A ∉ 𝒜, w A = 0) ∧ ∑ A : Finset X, w A = 1} := rfl

lemma simplexSet_nonempty {X : Type*} [Fintype X] {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) :
    (simplexSet 𝒜).Nonempty := by
  classical
  obtain ⟨A₀, hA₀⟩ := hAne
  exact ⟨fun A ↦ if A = A₀ then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    fun A hA ↦ by simp [show A ≠ A₀ from fun h ↦ hA (h ▸ hA₀)], by simp⟩

lemma convex_simplexSet {X : Type*} [Fintype X] (𝒜 : Set (Finset X)) :
    Convex ℝ (simplexSet 𝒜) := by
  rintro w₁ ⟨h1a, h1b, h1c⟩ w₂ ⟨h2a, h2b, h2c⟩ u v hu hv huv
  refine ⟨fun A ↦ add_nonneg (mul_nonneg hu (h1a A)) (mul_nonneg hv (h2a A)),
    fun A hA ↦ by simp [h1b A hA, h2b A hA], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h1c, h2c, mul_one, huv]

lemma isCompact_simplexSet {X : Type*} [Fintype X] (𝒜 : Set (Finset X)) :
    IsCompact (simplexSet 𝒜) := by
  have heq : simplexSet 𝒜 = (⋂ A : Finset X, {w : Finset X → ℝ | 0 ≤ w A}) ∩
      (⋂ A : Finset X, {w : Finset X → ℝ | A ∉ 𝒜 → w A = 0}) ∩
      {w : Finset X → ℝ | ∑ A : Finset X, w A = 1} := by
    ext w; simp only [simplexSet_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) (heq ▸
    ((isClosed_iInter fun A ↦ isClosed_le continuous_const (continuous_apply A)).inter
    (isClosed_iInter fun A ↦ by by_cases hA : A ∉ 𝒜 <;>
      simp [hA, isClosed_eq (continuous_apply A) continuous_const])).inter
    (isClosed_eq (continuous_finsetSum Finset.univ fun A _ ↦ continuous_apply A) continuous_const))
    fun w ⟨hw0, _, hwsum⟩ A _ ↦ ⟨hw0 A, hwsum ▸ Finset.single_le_sum (fun B _ ↦ hw0 B)
      (Finset.mem_univ A)⟩

/-- Probability measure on `Finset X` associated to a weight vector `w : Finset X → ℝ`. -/
noncomputable def priorOfWeight {X : Type*} [Fintype X] (w : Finset X → ℝ) : Measure (Finset X) :=
  by classical exact ∑ A : Finset X, ENNReal.ofReal (w A) • Measure.dirac A

lemma priorOfWeight_def {X : Type*} [Fintype X] (w : Finset X → ℝ) : priorOfWeight w =
    by classical exact ∑ A : Finset X, ENNReal.ofReal (w A) • Measure.dirac A := rfl

private lemma priorOfWeight_singleton {X : Type*} [Fintype X] (w : Finset X → ℝ) (A : Finset X) :
    priorOfWeight w {A} = ENNReal.ofReal (w A) := by
  classical
  rw [priorOfWeight_def, show (∑ B : Finset X, ENNReal.ofReal (w B) • Measure.dirac B) {A} =
      ∑ B : Finset X, (ENNReal.ofReal (w B) • Measure.dirac B) {A} by
    induction (Finset.univ : Finset (Finset X)) using Finset.induction_on with
    | empty => simp | insert B s hB ih => simp [Finset.sum_insert hB, ih]]
  rw [Finset.sum_eq_single A (fun B _ hBA ↦ by
      simp [Measure.dirac_apply' _ (measurableSet_singleton_finset A), hBA])
    (fun h ↦ absurd (Finset.mem_univ A) h)]
  simp [Measure.dirac_apply' _ (measurableSet_singleton_finset A)]

lemma priorOfWeight_singleton_real {X : Type*} [Fintype X] {w : Finset X → ℝ}
    (hw : ∀ A, 0 ≤ w A) (A : Finset X) : (priorOfWeight w).real {A} = w A := by
  rw [measureReal_def, priorOfWeight_singleton, ENNReal.toReal_ofReal (hw A)]

lemma isProbabilityMeasure_priorOfWeight {X : Type*} [Fintype X] {w : Finset X → ℝ}
    (hw0 : ∀ A, 0 ≤ w A) (hw1 : ∑ A : Finset X, w A = 1) :
    IsProbabilityMeasure (priorOfWeight w) := by
  classical
  let _ := measFinset X; refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]; simp_rw [priorOfWeight_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ hw0 A), hw1, ENNReal.ofReal_one]

lemma priorOfWeight_ae_mem {X : Type*} [Fintype X] {𝒜 : Set (Finset X)} {w : Finset X → ℝ}
    (hsupp : ∀ A ∉ 𝒜, w A = 0) : ∀ᵐ A ∂(priorOfWeight w), A ∈ 𝒜 := by
  classical
  let _ := measFinset X
  rw [ae_iff, show {a : Finset X | a ∉ 𝒜} = 𝒜ᶜ from rfl, ← (Set.toFinite 𝒜ᶜ).coe_toFinset,
    ← sum_measure_singleton]
  exact Finset.sum_eq_zero fun A hA ↦ by
    rw [priorOfWeight_singleton, hsupp A ((Set.Finite.mem_toFinset _).mp hA), ENNReal.ofReal_zero]

private lemma weight_mem_simplexSet_of_prior {X : Type*} [Fintype X] {𝒜 : Set (Finset X)}
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (hsupp : ∀ᵐ A ∂π, A ∈ 𝒜) :
    (fun A ↦ π.real {A}) ∈ simplexSet 𝒜 :=
  let _ := measFinset X
  ⟨fun _ ↦ measureReal_nonneg,
    fun _ hA ↦ by_contra fun hne ↦ hA (ae_mem_of_prior_support hsupp hne), sum_measureReal_univ π⟩

private lemma priorOfWeight_real_singleton_eq {X : Type*} [Fintype X]
    (π : Measure (Finset X)) [IsFiniteMeasure π] : priorOfWeight (fun A ↦ π.real {A}) = π := by
  let _ := measFinset X
  let _ : IsFiniteMeasure (priorOfWeight (fun A ↦ π.real {A})) := ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton]; exact ENNReal.sum_lt_top.mpr fun A _ ↦ by
      rw [priorOfWeight_singleton]; exact ENNReal.ofReal_lt_top⟩
  exact measure_eq_of_real_singleton_eq' fun A ↦
    priorOfWeight_singleton_real (fun _ ↦ measureReal_nonneg) A

private lemma sum_mixture_weight_eq_one {X ι : Type*} [Fintype X] (s : Finset ι) {c : ι → ℝ}
    (hc1 : ∑ i ∈ s, c i = 1) {w : ι → Finset X → ℝ} (hw1 : ∀ i ∈ s, ∑ A : Finset X, w i A = 1) :
    ∑ A : Finset X, (∑ i ∈ s, c i • w i) A = 1 := by
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_congr rfl fun i hi ↦ by rw [hw1 i hi, mul_one], hc1]

/-- Deterministic normalized Bayes risk of `Ahat` under prior `π` (`non-sparse_iz.tex:376`). -/
noncomputable def subsetBayesRisk (X : Type*) [Fintype X] (k : ℕ) (π : Measure (Finset X))
    (p : unitInterval) (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) : ℝ :=
  (1 / (k : ℝ)) * ∫ ω, ‖Ahat ω.2 - indicatorVec X ω.1‖ ^ 2 ∂(plantedSubsetJoint X π p)

lemma subsetBayesRisk_def (X : Type*) [Fintype X] (k : ℕ) (π : Measure (Finset X))
    (p : unitInterval) (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) :
    subsetBayesRisk X k π p Ahat =
      (1 / (k : ℝ)) * ∫ ω, ‖Ahat ω.2 - indicatorVec X ω.1‖ ^ 2 ∂(plantedSubsetJoint X π p) := rfl

lemma subsetBayesRisk_nonneg (X : Type*) [Fintype X] (k : ℕ) (π : Measure (Finset X))
    (p : unitInterval) (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) :
    0 ≤ subsetBayesRisk X k π p Ahat :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Conditional expectation optimality: `plantedSubsetMMSE X k π p ≤ subsetBayesRisk X k π p Ahat`.
-/
theorem plantedSubsetMMSE_le_subsetBayesRisk {X : Type*} [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) :
    plantedSubsetMMSE X k π p ≤ subsetBayesRisk X k π p Ahat := by
  classical
  rw [plantedSubsetMMSE_def, subsetBayesRisk_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity); simp_rw [norm_sub_rev (Ahat _)]
  obtain ⟨C, _, hC⟩ := Finset.univ.exists_max_image (fun A ↦ ‖indicatorVec X A‖)
    ⟨∅, Finset.mem_univ _⟩
  obtain ⟨D, _, hD⟩ := Finset.univ.exists_max_image (fun Y ↦ ‖Ahat Y‖) ⟨∅, Finset.mem_univ _⟩
  exact ProbabilityTheory.integral_norm_sub_condExp_sq_le
    (measurable_of_finite_finset_prod _).comap_le
    (MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖indicatorVec X C‖
      (ae_of_all _ fun ω ↦ hC ω.1 (Finset.mem_univ _)))
    ((StronglyMeasurable.of_discrete (f := Ahat)).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl :
        Measurable[MeasurableSpace.comap Prod.snd inferInstance] Prod.snd)).aestronglyMeasurable
    (MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖Ahat D‖
      (ae_of_all _ fun ω ↦ hD ω.2 (Finset.mem_univ _)))

/-- Variational identity `plantedSubsetMMSE X k π p = ⨅ Ahat, subsetBayesRisk X k π p Ahat`. -/
theorem plantedSubsetMMSE_eq_iInf_subsetBayesRisk {X : Type*} [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval) :
    plantedSubsetMMSE X k π p = ⨅ Ahat, subsetBayesRisk X k π p Ahat := by
  let Aopt : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X)) := fun Y ↦
    (plantedSubsetJoint X π p)[fun ω' ↦ indicatorVec X ω'.1 |
      MeasurableSpace.comap Prod.snd inferInstance] (∅, Y)
  have hopt : subsetBayesRisk X k π p Aopt = plantedSubsetMMSE X k π p := by
    rw [subsetBayesRisk_def, plantedSubsetMMSE_def]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [Aopt]
    rw [condExp_comap_snd_eq_fst' (plantedSubsetJoint X π p) (fun ω' ↦ indicatorVec X ω'.1) ∅ ω,
      norm_sub_rev]
  exact le_antisymm (le_ciInf fun Ahat ↦ plantedSubsetMMSE_le_subsetBayesRisk k π p Ahat)
    (hopt ▸ ciInf_le ⟨0, by rintro _ ⟨Ahat, rfl⟩; exact subsetBayesRisk_nonneg X k π p Ahat⟩ Aopt)

/-- Randomized Bayes risk of a Markov-kernel estimator `κ` (`non-sparse_iz.tex:376, 381`). -/
noncomputable def randomizedSubsetBayesRisk (X : Type*) [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) (p : unitInterval)
    (κ : Finset X → Measure (EuclideanSpace ℝ (Fin (Fintype.card X)))) : ℝ :=
  (1 / (k : ℝ)) * ∫ ω, (∫ v, ‖v - indicatorVec X ω.1‖ ^ 2 ∂(κ ω.2)) ∂(plantedSubsetJoint X π p)

lemma randomizedSubsetBayesRisk_def (X : Type*) [Fintype X] (k : ℕ) (π : Measure (Finset X))
    (p : unitInterval) (κ : Finset X → Measure (EuclideanSpace ℝ (Fin (Fintype.card X)))) :
    randomizedSubsetBayesRisk X k π p κ = (1 / (k : ℝ)) *
      ∫ ω, (∫ v, ‖v - indicatorVec X ω.1‖ ^ 2 ∂(κ ω.2)) ∂(plantedSubsetJoint X π p) := rfl

private lemma inner_expectation_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (v₀ : E) : ‖(∫ v, v ∂ν) - v₀‖ ^ 2 ≤ ∫ v, ‖v - v₀‖ ^ 2 ∂ν := by
  let m : E := ∫ v, v ∂ν
  have hint1 : Integrable (fun v : E ↦ v) ν := hν.integrable one_le_two
  have hint_sq : Integrable (fun v ↦ ‖v - m‖ ^ 2) ν :=
    (hν.sub (memLp_const m)).integrable_norm_pow two_ne_zero
  have hint_sub : Integrable (fun v ↦ v - m) ν := hint1.sub (integrable_const m)
  have hlin : (fun v ↦ inner ℝ (v - m) (m - v₀)) = fun v ↦ (innerSL ℝ (m - v₀)) (v - m) :=
    funext fun _ ↦ real_inner_comm _ _
  have h0_inner : ∫ v, inner ℝ (v - m) (m - v₀) ∂ν = 0 := by
    rw [hlin, (innerSL ℝ (m - v₀)).integral_comp_comm hint_sub, integral_sub hint1
      (integrable_const m), integral_const, probReal_univ, one_smul, sub_self, map_zero]
  rw [show (fun v : E ↦ ‖v - v₀‖ ^ 2) = fun v ↦ (‖v - m‖ ^ 2 + ‖m - v₀‖ ^ 2) +
      2 * inner ℝ (v - m) (m - v₀) from funext fun v ↦ by
      rw [show v - v₀ = (v - m) + (m - v₀) by abel, norm_add_sq_real]; ring,
    integral_add (f := fun v ↦ ‖v - m‖ ^ 2 + ‖m - v₀‖ ^ 2) (hint_sq.add (integrable_const _))
      ((hlin ▸ (innerSL ℝ (m - v₀)).integrable_comp hint_sub).const_mul 2),
    integral_add (f := fun v ↦ ‖v - m‖ ^ 2) hint_sq (integrable_const _), integral_const_mul,
    h0_inner, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  linarith [integral_nonneg (μ := ν) fun v ↦ sq_nonneg ‖v - m‖]

/-- Randomized estimators cannot beat the Bayes MMSE. -/
theorem plantedSubsetMMSE_le_randomizedSubsetBayesRisk {X : Type*} [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval)
    (κ : Finset X → Measure (EuclideanSpace ℝ (Fin (Fintype.card X))))
    [∀ Y, IsProbabilityMeasure (κ Y)] (hκ : ∀ Y, MemLp id 2 (κ Y)) :
    plantedSubsetMMSE X k π p ≤ randomizedSubsetBayesRisk X k π p κ :=
  (plantedSubsetMMSE_le_subsetBayesRisk k π p fun Y ↦ ∫ v, v ∂(κ Y)).trans <|
    subsetBayesRisk_def X k π p _ ▸ randomizedSubsetBayesRisk_def X k π p κ ▸
      mul_le_mul_of_nonneg_left (integral_mono_ae Integrable.of_finite Integrable.of_finite
        (ae_of_all _ fun ω ↦ inner_expectation_sq_le (κ ω.2) (hκ ω.2) (indicatorVec X ω.1)))
        (by positivity)

private noncomputable def subsetRiskWeight (X : Type*) [Fintype X] (k : ℕ) (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) (A : Finset X) : ℝ :=
  (by classical exact (1 / (k : ℝ)) * ∑ Y : Finset X,
    (if A ⊆ Y then (p : ℝ) ^ (Y \ A).card * (1 - (p : ℝ)) ^ (Fintype.card X - Y.card) else 0) *
      (‖Ahat Y - indicatorVec X A‖) ^ 2)

private lemma subsetRiskWeight_nonneg {X : Type*} [Fintype X] (k : ℕ) (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) (A : Finset X) :
    0 ≤ subsetRiskWeight X k p Ahat A := by
  classical
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun Y _ ↦ mul_nonneg ?_ (sq_nonneg _))
  split_ifs; exacts [mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _), le_rfl]

private noncomputable def subsetMinimaxKernel (X : Type*) [Fintype X] (k : ℕ) (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) (w : Finset X → ℝ) : ℝ :=
  ∑ A : Finset X, w A * subsetRiskWeight X k p Ahat A

private lemma subsetBayesRisk_eq_sum {X : Type*} [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) :
    subsetBayesRisk X k π p Ahat = subsetMinimaxKernel X k p Ahat (fun A ↦ π.real {A}) := by
  classical
  rw [subsetBayesRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp_rw [smul_eq_mul, plantedSubsetJoint_real_singleton, subsetMinimaxKernel, subsetRiskWeight]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum, mul_comm (π.real {A}) _, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun Y _ ↦ by split_ifs <;> ring

private lemma subsetMinimaxKernel_prior {X : Type*} [Fintype X] (k : ℕ) (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) {w : Finset X → ℝ}
    (hw0 : ∀ A, 0 ≤ w A) (hw1 : ∑ A : Finset X, w A = 1) :
    subsetMinimaxKernel X k p Ahat w = subsetBayesRisk X k (priorOfWeight w) p Ahat := by
  let _ := isProbabilityMeasure_priorOfWeight hw0 hw1; rw [subsetBayesRisk_eq_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by dsimp only; rw [priorOfWeight_singleton_real hw0 A]

private lemma norm_sq_sub_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₀ x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • x + b • y) - u₀‖ ^ 2 ≤ a * ‖x - u₀‖ ^ 2 + b * ‖y - u₀‖ ^ 2 := by
  have hnorm : a * ‖x - u₀‖ ^ 2 + b * ‖y - u₀‖ ^ 2 - ‖a • (x - u₀) + b • (y - u₀)‖ ^ 2 =
      a * b * ‖(x - u₀) - (y - u₀)‖ ^ 2 := by
    rw [norm_add_sq_real (a • _) (b • _), norm_sub_sq_real (x - _) (y - _), norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have ha' : a * (1 - a) = a * b := by rw [← hab]; ring
    have hb' : b * (1 - b) = a * b := by rw [← hab]; ring
    linear_combination ‖x - u₀‖ ^ 2 * ha' + ‖y - u₀‖ ^ 2 * hb'
  rw [show a • x + b • y - u₀ = a • (x - u₀) + b • (y - u₀) by
    calc _ = a • x + b • y - (a + b) • u₀ := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel]
  exact sub_nonneg.mp (hnorm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

private lemma subsetMinimaxKernel_convexOn {X : Type*} [Fintype X] (k : ℕ) (p : unitInterval)
    {w : Finset X → ℝ} (hw0 : ∀ A, 0 ≤ w A) :
    ConvexOn ℝ Set.univ (fun Ahat ↦ subsetMinimaxKernel X k p Ahat w) := by
  classical
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [subsetMinimaxKernel, subsetRiskWeight, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun Y _ ↦ ?_
  let cAY : ℝ := if A ⊆ Y then
    (p : ℝ) ^ (Y \ A).card * (1 - (p : ℝ)) ^ (Fintype.card X - Y.card) else 0
  have hc0 : 0 ≤ w A * ((1 / (k : ℝ)) * cAY) := by
    refine mul_nonneg (hw0 A) (mul_nonneg (by positivity) ?_); dsimp only [cAY]; split_ifs
    exacts [mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _), le_rfl]
  exact (by ring : w A * (1 / (k : ℝ) * (cAY * ‖(a • x + b • y) Y - indicatorVec X A‖ ^ 2)) =
    (w A * (1 / (k : ℝ) * cAY)) * ‖(a • x + b • y) Y - indicatorVec X A‖ ^ 2).symm ▸
    (mul_le_mul_of_nonneg_left (norm_sq_sub_convex (indicatorVec X A) (x Y) (y Y) ha hb hab)
      hc0).trans_eq (by ring)

private lemma iSup_risk_eq_sSup_image {X : Type*} [Fintype X] (k : ℕ) {𝒜 : Set (Finset X)}
    (hAne : 𝒜.Nonempty) (p : unitInterval)
    (Ahat : Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))) :
    (⨆ (π : Measure (Finset X)) (_ : IsProbabilityMeasure π) (_ : ∀ᵐ A ∂π, A ∈ 𝒜),
        subsetBayesRisk X k π p Ahat) =
      sSup ((fun w ↦ subsetMinimaxKernel X k p Ahat w) '' simplexSet 𝒜) := by
  have hcont : Continuous (fun w ↦ subsetMinimaxKernel X k p Ahat w) :=
    continuous_finsetSum Finset.univ fun A _ ↦ (continuous_apply A).mul continuous_const
  have hYb := (isCompact_simplexSet 𝒜).bddAbove_image hcont.continuousOn
  have hpb : BddAbove (Set.range fun π : Measure (Finset X) ↦
      ⨆ (_ : IsProbabilityMeasure π), ⨆ (_ : ∀ᵐ A ∂π, A ∈ 𝒜), subsetBayesRisk X k π p Ahat) := by
    obtain ⟨B, hB⟩ := hYb; refine ⟨max B 0, ?_⟩; rintro _ ⟨π, rfl⟩
    by_cases h1 : IsProbabilityMeasure π <;> [simp only [ciSup_pos h1]; simp [h1]]
    by_cases h2 : ∀ᵐ A ∂π, A ∈ 𝒜 <;> [simp only [ciSup_pos h2]; simp [h2]]
    rw [subsetBayesRisk_eq_sum]
    exact (hB ⟨_, weight_mem_simplexSet_of_prior π h2, rfl⟩).trans (le_max_left B 0)
  have h0_le : 0 ≤ sSup ((fun w ↦ subsetMinimaxKernel X k p Ahat w) '' simplexSet 𝒜) :=
    Real.sSup_nonneg fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸
      Finset.sum_nonneg fun A _ ↦ mul_nonneg (hw.1 A) (subsetRiskWeight_nonneg k p Ahat A)
  refine le_antisymm (ciSup_le fun π ↦ ?_) (csSup_le ((simplexSet_nonempty hAne).image _) ?_)
  · by_cases h1 : IsProbabilityMeasure π <;> [simp only [ciSup_pos h1]; simpa [h1] using h0_le]
    by_cases h2 : ∀ᵐ A ∂π, A ∈ 𝒜 <;> [simp only [ciSup_pos h2]; simpa [h2] using h0_le]
    rw [subsetBayesRisk_eq_sum]; exact le_csSup hYb ⟨_, weight_mem_simplexSet_of_prior π h2, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [subsetMinimaxKernel_prior k p Ahat hw.1 hw.2.2]
    have hprob := isProbabilityMeasure_priorOfWeight hw.1 hw.2.2
    have hsupp := priorOfWeight_ae_mem hw.2.1
    exact (show subsetBayesRisk X k (priorOfWeight w) p Ahat ≤ _ by simp [hsupp, hprob]).trans
      (le_ciSup hpb (priorOfWeight w))

/-- **Minimax equality** (`eq:minimax`, `non-sparse_iz.tex:379-382`) via Sion's minimax theorem. -/
theorem minimaxRate_eq_inf_sup_and_exists_prior {X : Type*} [Fintype X] (k : ℕ)
    {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (p : unitInterval) :
    minimaxRate k 𝒜 p =
        (⨅ Ahat, ⨆ (π : Measure (Finset X)) (_ : IsProbabilityMeasure π) (_ : ∀ᵐ A ∂π, A ∈ 𝒜),
          subsetBayesRisk X k π p Ahat) ∧
      ∃ π : Measure (Finset X), IsProbabilityMeasure π ∧ (∀ᵐ A ∂π, A ∈ 𝒜) ∧
        plantedSubsetMMSE X k π p = minimaxRate k 𝒜 p := by
  have hcont_x : ∀ w ∈ simplexSet 𝒜,
      Continuous (fun Ahat ↦ subsetMinimaxKernel X k p Ahat w) := fun w _ ↦ by
    classical
    simp only [subsetMinimaxKernel, subsetRiskWeight]
    exact continuous_finsetSum Finset.univ fun A _ ↦ continuous_const.mul <|
      continuous_const.mul <| continuous_finsetSum Finset.univ fun Y _ ↦ continuous_const.mul <|
        ((continuous_apply Y).sub continuous_const).norm.pow 2
  have hcont_y : ∀ Ahat, Continuous (fun w ↦ subsetMinimaxKernel X k p Ahat w) := fun Ahat ↦
    continuous_finsetSum Finset.univ fun A _ ↦ (continuous_apply A).mul continuous_const
  have hconc_y : ∀ Ahat, ConcaveOn ℝ (simplexSet 𝒜) (fun w ↦ subsetMinimaxKernel X k p Ahat w) :=
    fun Ahat ↦ ⟨convex_simplexSet 𝒜, fun x _ y _ a b _ _ _ ↦ by
      simp only [subsetMinimaxKernel, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun A _ ↦ by ring)⟩
  have hbdd : ∀ w ∈ simplexSet 𝒜,
      BddBelow ((fun Ahat ↦ subsetMinimaxKernel X k p Ahat w) '' Set.univ) := fun w hw ↦
    ⟨0, by rintro _ ⟨Ahat, -, rfl⟩; exact
      Finset.sum_nonneg fun A _ ↦ mul_nonneg (hw.1 A) (subsetRiskWeight_nonneg k p Ahat A)⟩
  obtain ⟨wStar, hwStar, hstar_eq, hmaximin_eq⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      Set.univ_nonempty (simplexSet_nonempty hAne) (isCompact_simplexSet 𝒜) hbdd
      (fun w hw ↦ (hcont_x w hw).continuousOn.lowerSemicontinuousOn)
      (fun w hw ↦ (subsetMinimaxKernel_convexOn k p hw.1).quasiconvexOn)
      (fun Ahat _ ↦ (hcont_y Ahat).continuousOn.upperSemicontinuousOn)
      (fun Ahat _ ↦ (hconc_y Ahat).quasiconcaveOn)
  have hslice : ∀ w ∈ simplexSet 𝒜,
      sInf ((fun Ahat ↦ subsetMinimaxKernel X k p Ahat w) '' Set.univ) =
        plantedSubsetMMSE X k (priorOfWeight w) p := fun w hw ↦ by
    let _ := isProbabilityMeasure_priorOfWeight hw.1 hw.2.2
    rw [plantedSubsetMMSE_eq_iInf_subsetBayesRisk, Set.image_univ, sInf_range]
    exact iInf_congr fun Ahat ↦ subsetMinimaxKernel_prior k p Ahat hw.1 hw.2.2
  have hmaximin_rate :
      GameTheory.maximinValue Set.univ (simplexSet 𝒜) (subsetMinimaxKernel X k p) =
        minimaxRate k 𝒜 p := by
    rw [GameTheory.maximinValue_def, minimaxRate_def]; congr 1; ext r
    refine ⟨fun ⟨w, hw, hr⟩ ↦ ⟨priorOfWeight w, isProbabilityMeasure_priorOfWeight hw.1 hw.2.2,
      priorOfWeight_ae_mem hw.2.1, (hslice w hw).symm.trans hr⟩, fun ⟨π, _, hsupp, hr⟩ ↦ ?_⟩
    refine ⟨fun A ↦ π.real {A}, weight_mem_simplexSet_of_prior π hsupp, ?_⟩
    dsimp only; rw [hslice _ (weight_mem_simplexSet_of_prior π hsupp),
      priorOfWeight_real_singleton_eq π, hr]
  have hminimax_sup :
      GameTheory.minimaxValue Set.univ (simplexSet 𝒜) (subsetMinimaxKernel X k p) =
        ⨅ Ahat, ⨆ (π : Measure (Finset X)) (_ : IsProbabilityMeasure π) (_ : ∀ᵐ A ∂π, A ∈ 𝒜),
          subsetBayesRisk X k π p Ahat := by
    rw [GameTheory.minimaxValue_def, Set.image_univ]
    exact iInf_congr fun Ahat ↦ (iSup_risk_eq_sSup_image k hAne p Ahat).symm
  exact ⟨hmaximin_rate.symm.trans (hmaximin_eq.trans hminimax_sup), priorOfWeight wStar,
    isProbabilityMeasure_priorOfWeight hwStar.1 hwStar.2.2, priorOfWeight_ae_mem hwStar.2.1,
    by rw [← hslice wStar hwStar, hstar_eq, ← hmaximin_eq, hmaximin_rate]⟩

/-- **Minimax equality** (`eq:minimax`, `non-sparse_iz.tex:379-382`). -/
theorem minimaxRate_eq_inf_sup {X : Type*} [Fintype X] (k : ℕ) {𝒜 : Set (Finset X)}
    (hAne : 𝒜.Nonempty) (p : unitInterval) :
    minimaxRate k 𝒜 p =
      ⨅ Ahat, ⨆ (π : Measure (Finset X)) (_ : IsProbabilityMeasure π) (_ : ∀ᵐ A ∂π, A ∈ 𝒜),
        subsetBayesRisk X k π p Ahat := (minimaxRate_eq_inf_sup_and_exists_prior k hAne p).1

/-- Existence of a least-favorable prior attaining `minimaxRate k 𝒜 p` (`non-sparse_iz.tex:386`). -/
theorem exists_leastFavorablePrior {X : Type*} [Fintype X] (k : ℕ) {𝒜 : Set (Finset X)}
    (hAne : 𝒜.Nonempty) (p : unitInterval) :
    ∃ π : Measure (Finset X), IsProbabilityMeasure π ∧ (∀ᵐ A ∂π, A ∈ 𝒜) ∧
      plantedSubsetMMSE X k π p = minimaxRate k 𝒜 p :=
  (minimaxRate_eq_inf_sup_and_exists_prior k hAne p).2

/-- Finite-mixture concavity of `w ↦ plantedSubsetMMSE X k (priorOfWeight w) p`. -/
theorem plantedSubsetMMSE_concave_sum {X : Type*} [Fintype X] (k : ℕ) (p : unitInterval)
    {ι : Type*} (s : Finset ι) {c : ι → ℝ} (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1)
    {w : ι → Finset X → ℝ} (hw0 : ∀ i ∈ s, ∀ A, 0 ≤ w i A)
    (hw1 : ∀ i ∈ s, ∑ A : Finset X, w i A = 1) :
    ∑ i ∈ s, c i * plantedSubsetMMSE X k (priorOfWeight (w i)) p ≤
      plantedSubsetMMSE X k (priorOfWeight (∑ i ∈ s, c i • w i)) p := by
  have hwsum0 : ∀ A, 0 ≤ (∑ i ∈ s, c i • w i) A := fun A ↦ by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc0 i hi) (hw0 i hi A)
  have hwsum1 := sum_mixture_weight_eq_one s hc1 hw1
  let _ := isProbabilityMeasure_priorOfWeight hwsum0 hwsum1
  rw [plantedSubsetMMSE_eq_iInf_subsetBayesRisk]; refine le_ciInf fun Ahat ↦ ?_
  rw [← subsetMinimaxKernel_prior k p Ahat hwsum0 hwsum1]
  refine (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by
    let _ := isProbabilityMeasure_priorOfWeight (hw0 i hi) (hw1 i hi)
    exact (plantedSubsetMMSE_le_subsetBayesRisk k (priorOfWeight (w i)) p Ahat).trans_eq
      (subsetMinimaxKernel_prior k p Ahat (hw0 i hi) (hw1 i hi)).symm)
    (hc0 i hi)).trans_eq ?_
  simp only [subsetMinimaxKernel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Concavity of `w ↦ plantedSubsetMMSE X k (priorOfWeight w) p` on `simplexSet 𝒜`. -/
theorem plantedSubsetMMSE_concaveOn {X : Type*} [Fintype X] (k : ℕ) (𝒜 : Set (Finset X))
    (p : unitInterval) :
    ConcaveOn ℝ (simplexSet 𝒜) (fun w ↦ plantedSubsetMMSE X k (priorOfWeight w) p) := by
  refine ⟨convex_simplexSet 𝒜, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  simpa [Fin.sum_univ_two, smul_eq_mul] using plantedSubsetMMSE_concave_sum k p
    (Finset.univ : Finset (Fin 2)) (c := ![a, b]) (fun i _ ↦ by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_two] using hab) (w := ![w₁, w₂])
    (fun i _ ↦ by fin_cases i; exacts [hw₁.1, hw₂.1])
    (fun i _ ↦ by fin_cases i; exacts [hw₁.2.2, hw₂.2.2])

end MinimaxDuality

end Papers.arxiv_2503_15723
