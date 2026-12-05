module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.AsymptoticNormality
public import Papers.arxiv_2510_07500.TransitionError

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Lifted Edge-Chain Martingale CLT and Strict Positivity of Variances

Formalization of the lifted edge-chain martingale central limit theorem, resolvent variance
collapse for conditional-mean-zero edge observables, and strict positivity of `markovGJS`,
`markovGJSUnnorm`, and the left/right GJS information-density edge martingale variances for
`arXiv:2510.07500v1` under standard Lean axioms.

## Main declarations

* **Distribution helpers**: `measurable_of_finite_dom`, `tendstoInDistribution_of_hasLaw_map`,
  `tendstoInDistribution_comp_nat`, `tendstoInDistribution_congr_law`.
* **Edge-chain CLT**: `edgeMartingaleVar`, `liftedEdgeMatrix`, `liftedEdgeStationary`,
  `liftedEdgeInit`, `liftedEdgeTraj`, `hasLaw_liftedEdgeTraj`,
  `edge_martingale_asymptoticVariance`, `edge_martingale_clt`.
* **Strict positivity**: `stationary_pos_of_pos`, `markovGJS_pos_of_ne`,
  `markovGJSUnnorm_pos_of_ne`, `edgeMartingaleVar_pos_gjsInfoDensityLeft`,
  `edgeMartingaleVar_pos_gjsInfoDensityRight`.

## Source correspondence

* `example_paper.tex`: Appendix D.3.3 (edge lifting and variance
  computations in the proof of `\label{thm:asymptotic-normality}`, L2009–2050).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Lifted Edge-Chain CLT and Resolvent Variance Collapse -/

section EdgeMartingaleCLT

/-- Every function from a finite measurable space with measurable singletons is measurable. -/
theorem measurable_of_finite_dom {S β : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace β] (f : S → β) : Measurable f :=
  fun B _ ↦ (Set.toFinite (f ⁻¹' B)).countable.measurableSet

/-- Pulling back a sequence converging in distribution along a measure-preserving map preserves
convergence in distribution. -/
theorem tendstoInDistribution_of_hasLaw_map {ι E Ω₀ Ω₁ Ω' : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {φ : Ω₀ → Ω₁} (hφ : HasLaw φ P₁ P₀)
    {X : ι → Ω₁ → E} {l : Filter ι} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z (fun _ ↦ P₁) P') :
    TendstoInDistribution (fun i ω ↦ X i (φ ω)) l Z (fun _ ↦ P₀) P' where
  forall_aemeasurable i :=
    (hφ.map_eq ▸ hX.forall_aemeasurable i).comp_aemeasurable hφ.aemeasurable
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := hX.tendsto.congr fun i ↦ ProbabilityMeasure.toMeasure_injective <| by
    simp only [ProbabilityMeasure.coe_mk]
    change P₁.map (X i) = P₀.map (X i ∘ φ)
    rw [← hφ.map_eq, AEMeasurable.map_map_of_aemeasurable
      (hφ.map_eq ▸ hX.forall_aemeasurable i) hφ.aemeasurable]

/-- Composing a sequence converging in distribution along `atTop` with a diverging index sequence
preserves convergence in distribution. -/
theorem tendstoInDistribution_comp_nat {E Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → E} {Z : Ω' → E} (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    TendstoInDistribution (fun m ω ↦ X (N m) ω) atTop Z (fun _ ↦ P) P' :=
  ⟨fun m ↦ hX.forall_aemeasurable (N m), hX.aemeasurable_limit, hX.tendsto.comp hN⟩

/-- Replacing the limit random variable in `TendstoInDistribution` by one with the same law
preserves convergence in distribution. -/
theorem tendstoInDistribution_congr_law {ι E Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : (i : ι) → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : ι → Ω → E} {l : Filter ι} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E}
    (hX : TendstoInDistribution X l Z₁ P P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (heq : P₁.map Z₁ = P₂.map Z₂) : TendstoInDistribution X l Z₂ P P₂ :=
  ⟨hX.forall_aemeasurable, hZ₂, (ProbabilityMeasure.toMeasure_injective heq :
    (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) =
      ⟨P₂.map Z₂, inferInstance⟩) ▸ hX.tendsto⟩

/-- Martingale conditional variance `∑_s π(s) ∑_a M(s, a) (f(s, a) - E_M[f(s, ·)])²`. -/
noncomputable def edgeMartingaleVar {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (f : Fin k → Fin k → ℝ) : ℝ :=
  ∑ s : Fin k, π s * ∑ a : Fin k, M s a * (f s a - ∑ a' : Fin k, M s a' * f s a') ^ 2

theorem edgeMartingaleVar_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (f : Fin k → Fin k → ℝ) : edgeMartingaleVar M π f =
      ∑ s : Fin k, π s * ∑ a : Fin k, M s a * (f s a - ∑ a' : Fin k, M s a' * f s a') ^ 2 := by
  rfl

@[simp] theorem edgeMartingaleVar_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (f : Fin k → Fin k → ℝ) : edgeMartingaleVar M π f =
      ∑ s : Fin k, π s * ∑ a : Fin k, M s a * (f s a - ∑ a' : Fin k, M s a' * f s a') ^ 2 := by
  rfl

theorem edgeMartingaleVar_nonneg {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hM : ∀ s a, 0 ≤ M s a) (f : Fin k → Fin k → ℝ) :
    0 ≤ edgeMartingaleVar M π f :=
  Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hπ s) (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hM s a) (sq_nonneg _))

/-- Transition matrix of the lifted edge chain `(ω_t, ω_{t+1})` on `Fin k × Fin k`. -/
def liftedEdgeMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.1 then M q.1 q.2 else 0

theorem liftedEdgeMatrix_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    liftedEdgeMatrix M = Matrix.of fun p q ↦ if p.2 = q.1 then M q.1 q.2 else 0 := by rfl

@[simp] theorem liftedEdgeMatrix_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (p q : Fin k × Fin k) :
    liftedEdgeMatrix M p q = if p.2 = q.1 then M q.1 q.2 else 0 := by rfl

/-- Stationary edge distribution `π'(s, a) = π(s) * M(s, a)` on `Fin k × Fin k`. -/
def liftedEdgeStationary {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ) :
    Fin k × Fin k → ℝ := fun p ↦ π p.1 * M p.1 p.2

theorem liftedEdgeStationary_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ) :
    liftedEdgeStationary M π = fun p ↦ π p.1 * M p.1 p.2 := by rfl

@[simp] theorem liftedEdgeStationary_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (p : Fin k × Fin k) : liftedEdgeStationary M π p = π p.1 * M p.1 p.2 := by rfl

/-- Initial edge distribution `φ'(s, a) = φ(s) * M(s, a)` on `Fin k × Fin k`. -/
def liftedEdgeInit {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (φ : Fin k → ℝ) :
    Fin k × Fin k → ℝ := fun p ↦ φ p.1 * M p.1 p.2

theorem liftedEdgeInit_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (φ : Fin k → ℝ) :
    liftedEdgeInit M φ = fun p ↦ φ p.1 * M p.1 p.2 := by rfl

@[simp] theorem liftedEdgeInit_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (φ : Fin k → ℝ)
    (p : Fin k × Fin k) : liftedEdgeInit M φ p = φ p.1 * M p.1 p.2 := by rfl

/-- Canonical edge trajectory map `ω ↦ (t ↦ (ω t, ω (t + 1)))`. -/
def liftedEdgeTraj {S : Type*} (ω : ℕ → S) (t : ℕ) : S × S := (ω t, ω (t + 1))

theorem liftedEdgeTraj_def {S : Type*} (ω : ℕ → S) :
    liftedEdgeTraj ω = fun t ↦ (ω t, ω (t + 1)) := by rfl

@[simp] theorem liftedEdgeTraj_apply {S : Type*} (ω : ℕ → S) (t : ℕ) :
    liftedEdgeTraj ω t = (ω t, ω (t + 1)) := by rfl

theorem isStochasticMatrix_liftedEdgeMatrix {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) : IsStochasticMatrix (liftedEdgeMatrix M) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun p q ↦ by
    simp only [liftedEdgeMatrix_apply]; split_ifs <;> [exact hM.nonneg _ _; rfl], fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow (s' : Fin k) :
      (∑ a' : Fin k, liftedEdgeMatrix M p (s', a')) = if p.2 = s' then 1 else 0 := by
    simp_rw [liftedEdgeMatrix_apply]; split_ifs <;> [exact hM.row_sum s'; simp]
  simp_rw [hrow]; simp

theorem isProbDist_liftedEdgeStationary {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) : IsProbDist (liftedEdgeStationary M π) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hπ.nonneg p.1) (hM.nonneg p.1 p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [liftedEdgeStationary_apply, ← Finset.mul_sum, hM.row_sum, mul_one, hπ.sum_eq_one]

theorem isProbDist_liftedEdgeInit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hφ : IsProbDist φ) : IsProbDist (liftedEdgeInit M φ) :=
  isProbDist_liftedEdgeStationary hM hφ

theorem isStationaryMeasure_liftedEdgeStationary {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} (hstat : IsStationaryMeasure M π) :
    IsStationaryMeasure (liftedEdgeMatrix M) (liftedEdgeStationary M π) := by
  rw [isStationaryMeasure_iff]; ext q; rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  simp_rw [liftedEdgeStationary_apply, liftedEdgeMatrix_apply]
  have hcol : (∑ s : Fin k, ∑ a : Fin k, (π s * M s a) * (if a = q.1 then M q.1 q.2 else 0)) =
      (∑ s : Fin k, π s * M s q.1) * M q.1 q.2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_ite]
  have hst := congrFun ((isStationaryMeasure_iff M π).mp hstat) q.1
  simp only [Matrix.vecMul, dotProduct] at hst; rw [hcol, hst]

theorem liftedEdgeMatrix_sq_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM_pos : ∀ s a : Fin k, 0 < M s a) (p q : Fin k × Fin k) :
    0 < (liftedEdgeMatrix M ^ 2) p q := by
  rw [pow_two, Matrix.mul_apply]
  refine (show 0 < liftedEdgeMatrix M p (p.2, q.1) * liftedEdgeMatrix M (p.2, q.1) q by
    simp [mul_pos (hM_pos p.2 q.1) (hM_pos q.1 q.2)]).trans_le (Finset.single_le_sum
    (f := fun r ↦ liftedEdgeMatrix M p r * liftedEdgeMatrix M r q) (fun r _ ↦ mul_nonneg
      (by simp only [liftedEdgeMatrix_apply]; split_ifs <;> [exact (hM_pos _ _).le; rfl])
      (by simp only [liftedEdgeMatrix_apply]; split_ifs <;> [exact (hM_pos _ _).le; rfl]))
    (Finset.mem_univ (p.2, q.1)))

/-- Under `markovPathLaw hφ hM`, `ω ↦ (t ↦ (ω t, ω (t + 1)))` has the Markov chain law of
`liftedEdgeMatrix M` started from `liftedEdgeInit M φ`. -/
theorem hasLaw_liftedEdgeTraj {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hφ : IsProbDist φ) :
    HasLaw (fun (ω : ℕ → Fin k) t ↦ liftedEdgeTraj ω t)
      (markovPathLaw (isProbDist_liftedEdgeInit hM hφ) (isStochasticMatrix_liftedEdgeMatrix hM))
      (markovPathLaw hφ hM) := by
  have hX : ∀ t : ℕ, AEMeasurable (fun ω : ℕ → Fin k ↦ liftedEdgeTraj ω t)
      (markovPathLaw hφ hM) :=
    fun t ↦ ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
  rw [markovPathLaw_def (hφ := isProbDist_liftedEdgeInit hM hφ),
    TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hX]
  intro n w
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hX w,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w 0)), IsProbDist.toPMF_apply]
  simp only [stochasticKernel_apply_singleton, liftedEdgeInit_apply, liftedEdgeMatrix_apply]
  by_cases hchain : ∀ i : Fin n, (w i.castSucc).2 = (w i.succ).1
  · let u : Fin (n + 2) → Fin k := Fin.cases (w 0).1 (fun i : Fin (n + 1) ↦ (w i).2)
    have hset : {ω : ℕ → Fin k | ∀ i : Fin (n + 1), liftedEdgeTraj ω i.1 = w i} =
        {ω : ℕ → Fin k | ∀ j : Fin (n + 2), ω j.1 = u j} := by
      ext ω; simp only [Set.mem_ofPred_eq, liftedEdgeTraj_apply, Prod.ext_iff]
      refine ⟨fun h ↦ Fin.cases (by simpa [u] using (h 0).1) (fun i ↦ by simpa [u] using (h i).2),
        fun h i ↦ ⟨?_, by simpa [u] using h i.succ⟩⟩
      refine Fin.cases (by simpa [u] using h 0) (fun j ↦ ?_) i
      have h1 := h j.succ.castSucc
      rwa [show u j.succ.castSucc = (w j.castSucc).2 by simp [u, Fin.castSucc_succ],
        hchain j] at h1
    rw [hset, (TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun j ↦ (measurable_pi_apply j).aemeasurable) u).symm, markovPathLaw_def,
      MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (u 0)), IsProbDist.toPMF_apply]
    simp only [stochasticKernel_apply_singleton]
    have hprod_eq : (∏ j : Fin (n + 1), ENNReal.ofReal (M (u j.castSucc) (u j.succ))) =
        ENNReal.ofReal (M (w 0).1 (w 0).2) * ∏ i : Fin n,
          ENNReal.ofReal (if (w i.castSucc).2 = (w i.succ).1 then M (w i.succ).1 (w i.succ).2
            else 0) := by
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·)
        (by simp only [Fin.castSucc_zero, u, Fin.cases_zero, Fin.cases_succ])
        (Finset.prod_congr rfl fun i _ ↦ ?_)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hchain i) h,
        show u i.succ.castSucc = (w i.castSucc).2 by simp [u, Fin.castSucc_succ],
        show u i.succ.succ = (w i.succ).2 by simp [u], hchain i]
    rw [hprod_eq, show u 0 = (w 0).1 by simp [u], ENNReal.ofReal_mul (hφ.nonneg _), mul_assoc]
  · push Not at hchain; obtain ⟨i₀, hi₀⟩ := hchain
    have hemp : {ω : ℕ → Fin k | ∀ i : Fin (n + 1), liftedEdgeTraj ω i.1 = w i} = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq,
        liftedEdgeTraj_apply]
      exact fun h ↦ hi₀
        ((congrArg Prod.snd (h i₀.castSucc)).symm.trans (congrArg Prod.fst (h i₀.succ)))
    have hprod0 : (∏ i : Fin n, ENNReal.ofReal
        (if (w i.castSucc).2 = (w i.succ).1 then M (w i.succ).1 (w i.succ).2 else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi₀, ENNReal.ofReal_zero]
    rw [hemp, measure_empty, hprod0, mul_zero]

private lemma liftedEdge_condMeanZero_props {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} (hM : IsStochasticMatrix M) (f : Fin k → Fin k → ℝ) :
    let h : Fin k × Fin k → ℝ := fun p ↦ f p.1 p.2 - ∑ a' : Fin k, M p.1 a' * f p.1 a'
    (∀ s : Fin k, ∑ a : Fin k, M s a * h (s, a) = 0) ∧
      ∑ p : Fin k × Fin k, liftedEdgeStationary M π p * h p = 0 := by
  intro h
  have hh : ∀ s : Fin k, ∑ a : Fin k, M s a * h (s, a) = 0 := fun s ↦ by
    simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.row_sum s, one_mul,
      sub_self]
  refine ⟨hh, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [liftedEdgeStationary_apply, mul_assoc, ← Finset.mul_sum, hh, mul_zero,
    Finset.sum_const_zero]

private lemma markovResolvent_liftedEdge_condMeanZero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) {h : Fin k × Fin k → ℝ}
    (hh : ∀ s : Fin k, ∑ a : Fin k, M s a * h (s, a) = 0) {ε : ℝ} (hε : 0 < ε)
    (p : Fin k × Fin k) :
    markovResolvent (liftedEdgeMatrix M) ε h p = (1 + ε)⁻¹ * h p := by
  have hmul0 : (liftedEdgeMatrix M).mulVec h = 0 := by
    ext q; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hrow (s' : Fin k) : (∑ a' : Fin k, liftedEdgeMatrix M q (s', a') * h (s', a')) =
        if q.2 = s' then ∑ a' : Fin k, M s' a' * h (s', a') else 0 := by
      simp only [liftedEdgeMatrix_apply]; split_ifs <;> simp
    simp_rw [hrow, hh]; simp
  have hterm_succ (m : ℕ) :
      (1 + ε)⁻¹ ^ (m + 1 + 1) * (liftedEdgeMatrix M ^ (m + 1)).mulVec h p = 0 := by
    rw [pow_succ (liftedEdgeMatrix M) m, ← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero,
      Pi.zero_apply, mul_zero]
  have hs : Summable fun m : ℕ ↦ (1 + ε)⁻¹ ^ (m + 1) * (liftedEdgeMatrix M ^ m).mulVec h p :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.mp hm)
      exact hterm_succ d
  rw [markovResolvent_apply_eq_tsum (isStochasticMatrix_liftedEdgeMatrix hM) hε h p,
    hs.tsum_eq_zero_add, tsum_congr hterm_succ, tsum_zero, add_zero]
  simp

/-- Resolvent variance collapse for conditional-mean-zero edge observables: the lifted-chain
asymptotic variance equals `edgeMartingaleVar M π f`. -/
theorem edge_martingale_asymptoticVariance {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} (hM : IsStochasticMatrix M) (hM_pos : ∀ s a : Fin k, 0 < M s a)
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π) (f : Fin k → Fin k → ℝ) :
    let h : Fin k × Fin k → ℝ := fun p ↦ f p.1 p.2 - ∑ a' : Fin k, M p.1 a' * f p.1 a'
    (stochasticKernel (isStochasticMatrix_liftedEdgeMatrix hM)).asymptoticVariance
        (isProbDist_liftedEdgeStationary hM hπ).toPMF.toMeasure h =
      edgeMartingaleVar M π f := by
  intro h
  obtain ⟨hh, hmean⟩ := liftedEdge_condMeanZero_props (π := π) hM f
  have hlim1 := asymptoticVariance_eq_two_lim_resolvent_sub_norm_sq
    (isStochasticMatrix_liftedEdgeMatrix hM) (isProbDist_liftedEdgeStationary hM hπ)
    (isStationaryMeasure_liftedEdgeStationary hstat)
    ⟨2, zero_lt_two, liftedEdgeMatrix_sq_pos hM_pos⟩ hmean
  let normSq : ℝ := ∑ p : Fin k × Fin k, liftedEdgeStationary M π p * (h p) ^ 2
  have hnormSq_eq : normSq = edgeMartingaleVar M π f := by
    dsimp only [normSq]; rw [Fintype.sum_prod_type, edgeMartingaleVar_def]
    simp only [liftedEdgeStationary_apply, h, mul_assoc, Finset.mul_sum]
  have hres_lim : Tendsto
      (fun ε : ℝ ↦ 2 * (∑ p : Fin k × Fin k,
          liftedEdgeStationary M π p * markovResolvent (liftedEdgeMatrix M) ε h p * h p) - normSq)
      (𝓝[>] 0) (𝓝 normSq) := by
    have ht : Tendsto (fun ε : ℝ ↦ (2 * (1 + ε)⁻¹ - 1) * normSq) (𝓝 (0 : ℝ))
        (𝓝 ((2 * (1 + (0 : ℝ))⁻¹ - 1) * normSq)) :=
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.add tendsto_id).inv₀
        (by norm_num))).sub tendsto_const_nhds).mul_const normSq
    have hcoeff : Tendsto (fun ε : ℝ ↦ (2 * (1 + ε)⁻¹ - 1) * normSq) (𝓝[>] 0) (𝓝 normSq) := by
      simpa only [add_zero, inv_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
        ht.mono_left nhdsWithin_le_nhds
    refine hcoeff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Set.mem_Ioi] at hε
    simp_rw [show ∀ p, markovResolvent (liftedEdgeMatrix M) ε h p = (1 + ε)⁻¹ * h p from
      fun p ↦ markovResolvent_liftedEdge_condMeanZero hM hh hε p]
    have hsum_eq : (∑ p : Fin k × Fin k, liftedEdgeStationary M π p * ((1 + ε)⁻¹ * h p) * h p) =
        (1 + ε)⁻¹ * normSq := by
      dsimp only [normSq]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_eq]; ring
  exact (tendsto_nhds_unique hlim1 hres_lim).trans hnormSq_eq

/-- Edge-chain martingale CLT under `markovPathLaw hφ hM` for conditional-mean-zero edge sums. -/
theorem edge_martingale_clt {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hM_pos : ∀ s a : Fin k, 0 < M s a)
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π) (hφ : IsProbDist φ)
    (f : Fin k → Fin k → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk (edgeMartingaleVar M π f)
      (edgeMartingaleVar_nonneg hπ.nonneg (fun s a ↦ (hM_pos s a).le) f))) P') :
    TendstoInDistribution
      (fun (m : ℕ) (ω : ℕ → Fin k) ↦ (1 / Real.sqrt (m : ℝ)) * ∑ t ∈ Finset.range m,
        (f (ω t) (ω (t + 1)) - ∑ a' : Fin k, M (ω t) a' * f (ω t) a'))
      atTop Z (fun _ ↦ markovPathLaw hφ hM) P' := by
  let h : Fin k × Fin k → ℝ := fun p ↦ f p.1 p.2 - ∑ a' : Fin k, M p.1 a' * f p.1 a'
  obtain ⟨-, hmean⟩ := liftedEdge_condMeanZero_props (π := π) hM f
  have hnn : NNReal.mk
      ((stochasticKernel (isStochasticMatrix_liftedEdgeMatrix hM)).asymptoticVariance
        (isProbDist_liftedEdgeStationary hM hπ).toPMF.toMeasure h)
      ((stochasticKernel (isStochasticMatrix_liftedEdgeMatrix hM)).asymptoticVariance_nonneg
        (isProbDist_liftedEdgeStationary hM hπ).toPMF.toMeasure h) =
      NNReal.mk (edgeMartingaleVar M π f)
        (edgeMartingaleVar_nonneg hπ.nonneg (fun s a ↦ (hM_pos s a).le) f) :=
    NNReal.eq (edge_martingale_asymptoticVariance hM hM_pos hπ hstat f)
  have hclt_edge := markov_additive_functional_clt
    (isStochasticMatrix_liftedEdgeMatrix hM) (isProbDist_liftedEdgeStationary hM hπ)
    (isStationaryMeasure_liftedEdgeStationary hstat)
    ⟨2, zero_lt_two, liftedEdgeMatrix_sq_pos hM_pos⟩ (isProbDist_liftedEdgeInit hM hφ)
    hmean (hnn ▸ hZ)
  exact tendstoInDistribution_of_hasLaw_map (hasLaw_liftedEdgeTraj hM hφ) hclt_edge

end EdgeMartingaleCLT

/-! ### 2. Strict Positivity of `markovGJS` and Edge Martingale Variances -/

section StrictPositivity

theorem stationary_pos_of_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    (hM_pos : ∀ s a : Fin k, 0 < M s a) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (s : Fin k) : 0 < π s := by
  obtain ⟨x₀, hx₀⟩ := hπ.exists_pos
  have hstat_s : π s = ∑ x : Fin k, π x * M x s :=
    (congrFun ((isStationaryMeasure_iff M π).mp hstat) s).symm
  exact (mul_pos hx₀ (hM_pos x₀ s)).trans_le <| (Finset.single_le_sum
    (fun x _ ↦ mul_nonneg (hπ.nonneg x) (hM_pos x s).le)
    (Finset.mem_univ x₀)).trans_eq hstat_s.symm

theorem markovGJS_pos_of_ne {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ} {α : ℝ}
    (hα : 0 < α) (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (hπ : IsProbDist π) (hπ_pos : ∀ s, 0 < π s) (hne : M₁ ≠ M₂) :
    0 < markovGJS M₁ M₂ α π := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin k, (fun a ↦ M₁ s₀ a) ≠ (fun a ↦ M₂ s₀ a) := by
    by_contra! hall; exact hne (Matrix.ext fun s a ↦ congrFun (hall s) a)
  have hdiv_nn (s : Fin k) : 0 ≤ gjsDiv (fun a ↦ M₁ s a) (fun a ↦ M₂ s a) α :=
    gjsDiv_nonneg hα.le (hM₁.nonneg s) (hM₂.nonneg s)
  have hdiv_pos : 0 < gjsDiv (fun a ↦ M₁ s₀ a) (fun a ↦ M₂ s₀ a) α :=
    lt_of_le_of_ne (hdiv_nn s₀) fun h0 ↦ hs₀
      ((gjsDiv_eq_zero_iff hα ⟨hM₁.nonneg s₀, hM₁.row_sum s₀⟩
        ⟨hM₂.nonneg s₀, hM₂.row_sum s₀⟩).mp h0.symm)
  rw [markovGJS_def]
  exact (mul_pos (hπ_pos s₀) hdiv_pos).trans_le (Finset.single_le_sum
    (fun s _ ↦ mul_nonneg (hπ.nonneg s) (hdiv_nn s)) (Finset.mem_univ s₀))

theorem markovGJSUnnorm_pos_of_ne {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {α : ℝ} (hα : 0 < α) (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (hπ : IsProbDist π) (hπ_pos : ∀ s, 0 < π s) (hne : M₁ ≠ M₂) :
    0 < markovGJSUnnorm M₁ M₂ α π := by
  have h1α : 0 < 1 + α := by linarith
  rw [markovGJSUnnorm_eq_one_add_mul_markovGJS M₁ M₂ h1α.ne' π]
  exact mul_pos h1α (markovGJS_pos_of_ne hα hM₁ hM₂ hπ hπ_pos hne)

private lemma edgeMartingaleVar_pos_of_row_nonconst {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} (hπ : ∀ s, 0 ≤ π s) (hM : ∀ s a, 0 ≤ M s a)
    {s₀ a₁ a₂ : Fin k} (hπ₀ : 0 < π s₀) (hMa₁ : 0 < M s₀ a₁) (hMa₂ : 0 < M s₀ a₂)
    {f : Fin k → Fin k → ℝ} (hf_ne : f s₀ a₁ ≠ f s₀ a₂) : 0 < edgeMartingaleVar M π f := by
  set μ₀ := ∑ a' : Fin k, M s₀ a' * f s₀ a'
  obtain ⟨a, hMa, hfa⟩ : ∃ a : Fin k, 0 < M s₀ a ∧ f s₀ a ≠ μ₀ :=
    if h1 : f s₀ a₁ = μ₀ then ⟨a₂, hMa₂, fun h2 ↦ hf_ne (h1.trans h2.symm)⟩ else ⟨a₁, hMa₁, h1⟩
  have hinner : M s₀ a * (f s₀ a - μ₀) ^ 2 ≤ ∑ b : Fin k, M s₀ b * (f s₀ b - μ₀) ^ 2 :=
    Finset.single_le_sum (f := fun b : Fin k ↦ M s₀ b * (f s₀ b - μ₀) ^ 2)
      (fun b _ ↦ mul_nonneg (hM s₀ b) (sq_nonneg _)) (Finset.mem_univ a)
  have houter : π s₀ * ∑ b : Fin k, M s₀ b * (f s₀ b - μ₀) ^ 2 ≤ edgeMartingaleVar M π f := by
    rw [edgeMartingaleVar_def]
    exact Finset.single_le_sum
      (f := fun s : Fin k ↦ π s * ∑ b : Fin k, M s b * (f s b - ∑ a' : Fin k, M s a' * f s a') ^ 2)
      (fun s _ ↦ mul_nonneg (hπ s)
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hM s b) (sq_nonneg _))) (Finset.mem_univ s₀)
  exact (mul_pos hπ₀ (mul_pos hMa (sq_pos_of_ne_zero (sub_ne_zero.mpr hfa)))).trans_le
    ((mul_le_mul_of_nonneg_left hinner hπ₀.le).trans houter)

private lemma exists_row_ratio_ne {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ}
    (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂) (hne : M₁ ≠ M₂) :
    ∃ s₀ a₁ a₂ : Fin k, M₁ s₀ a₁ * M₂ s₀ a₂ ≠ M₁ s₀ a₂ * M₂ s₀ a₁ := by
  by_contra! hall; apply hne; ext s a
  have hsum := Finset.sum_congr rfl fun a' (_ : a' ∈ (Finset.univ : Finset (Fin k))) ↦ hall s a a'
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hM₂.row_sum s, hM₁.row_sum s, mul_one, one_mul]
    at hsum
  exact hsum

private lemma log_gjsRatio_ne_of_cross_ne {p₁ p₂ q₁ q₂ α : ℝ} (hα : 0 < α)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hrat : p₁ * q₂ ≠ p₂ * q₁) :
    Real.log ((1 + α) * p₁ / (α * p₁ + q₁)) ≠ Real.log ((1 + α) * p₂ / (α * p₂ + q₂)) := by
  intro heq
  have h1α : 0 < 1 + α := by linarith
  have hd1 : 0 < α * p₁ + q₁ := add_pos (mul_pos hα hp₁) hq₁
  have hd2 : 0 < α * p₂ + q₂ := add_pos (mul_pos hα hp₂) hq₂
  have hdiv := Real.log_injOn_pos (div_pos (mul_pos h1α hp₁) hd1)
    (div_pos (mul_pos h1α hp₂) hd2) heq
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at hdiv
  exact hrat (sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : (1 + α) * (p₁ * q₂ - p₂ * q₁) = 0)).resolve_left h1α.ne'))

/-- Strict positivity of the left-reference edge martingale variance when `M₁ ≠ M₂`. -/
theorem edgeMartingaleVar_pos_gjsInfoDensityLeft {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} {α : ℝ} (hα : 0 < α)
    (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (hM₁_pos : ∀ s a : Fin k, 0 < M₁ s a) (hM₂_pos : ∀ s a : Fin k, 0 < M₂ s a)
    (hne : M₁ ≠ M₂) (hπ : IsProbDist π) (hπ_pos : ∀ s, 0 < π s) :
    0 < edgeMartingaleVar M₁ π
      (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a) := by
  obtain ⟨s₀, a₁, a₂, hrat⟩ := exists_row_ratio_ne hM₁ hM₂ hne
  refine edgeMartingaleVar_pos_of_row_nonconst hπ.nonneg (fun s a ↦ (hM₁_pos s a).le)
    (hπ_pos s₀) (hM₁_pos s₀ a₁) (hM₁_pos s₀ a₂) fun heq ↦ ?_
  simp only [gjsInfoDensityLeft_apply] at heq
  exact log_gjsRatio_ne_of_cross_ne hα (hM₁_pos s₀ a₁) (hM₁_pos s₀ a₂)
    (hM₂_pos s₀ a₁) (hM₂_pos s₀ a₂) hrat heq

/-- Strict positivity of the weighted right-test edge martingale variance when `M₁ ≠ M₂`. -/
theorem edgeMartingaleVar_pos_gjsInfoDensityRight {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ}
    {π₂ w : Fin k → ℝ} {α : ℝ} (hα : 0 < α)
    (hM₁ : IsStochasticMatrix M₁) (hM₂ : IsStochasticMatrix M₂)
    (hM₁_pos : ∀ s a : Fin k, 0 < M₁ s a) (hM₂_pos : ∀ s a : Fin k, 0 < M₂ s a)
    (hne : M₁ ≠ M₂) (hπ₂ : IsProbDist π₂) (hπ₂_pos : ∀ s, 0 < π₂ s) (hw_pos : ∀ s, 0 < w s) :
    0 < edgeMartingaleVar M₂ π₂
      (fun s a ↦ w s * gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a) := by
  obtain ⟨s₀, a₁, a₂, hrat⟩ := exists_row_ratio_ne hM₁ hM₂ hne
  refine edgeMartingaleVar_pos_of_row_nonconst hπ₂.nonneg (fun s a ↦ (hM₂_pos s a).le)
    (hπ₂_pos s₀) (hM₂_pos s₀ a₁) (hM₂_pos s₀ a₂) fun heq ↦ ?_
  have heq_log := mul_left_cancel₀ (hw_pos s₀).ne' heq
  simp only [gjsInfoDensityRight_apply] at heq_log
  refine log_gjsRatio_ne_of_cross_ne (inv_pos.mpr hα) (hM₂_pos s₀ a₁) (hM₂_pos s₀ a₂)
    (hM₁_pos s₀ a₁) (hM₁_pos s₀ a₂) (fun h ↦ hrat (by linarith)) ?_
  have h1 (a : Fin k) : (1 + α⁻¹) * M₂ s₀ a / (α⁻¹ * M₂ s₀ a + M₁ s₀ a) =
      (1 + α) * M₂ s₀ a / (α * M₁ s₀ a + M₂ s₀ a) := by
    field_simp [hα.ne']; ring
  simpa only [h1] using heq_log

end StrictPositivity

end Papers.arxiv_2510_07500
