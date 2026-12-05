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

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import Papers.arxiv_2510_07500.LikelihoodRatio
public import Papers.arxiv_2510_07500.RowConcentration

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Additive-Functional CLT, Resolvent Variance, and Typical Transition Sets

Formalization of Lemma D.12 (`lemma:clt-AF`), Lemma D.13 (`lemma:var-markov-chain`), and the
typical transition set concentration bound (`example_paper.tex:L1914–1933`) for `arXiv:2510.07500v1`
under standard Lean axioms. See `Papers/arxiv-2510.07500/DecisionAsymptotics.lean` for the lifted
edge-chain CLT, Theorem D.14 (`thm:asymptotic-normality`), errata counterexamples, and the
joint intended-domain witness.

## Main declarations

* **Lemma D.12 (`lemma:clt-AF`)**: `invariant_stochasticKernel`,
  `isDoeblinMinorized_stochasticKernel_pow`, and `markov_additive_functional_clt`.
* **Lemma D.13 (`lemma:var-markov-chain`)**: `isUnit_one_add_smul_sub_stochastic`,
  `markovResolvent`, `markovResolvent_apply_eq_tsum`, and
  `asymptoticVariance_eq_two_lim_resolvent_sub_norm_sq`.
* **Typical transition set concentration**: `typicalTransitionSet`,
  `prob_not_mem_typicalTransitionSet_le`, and `tendsto_prob_not_mem_typicalTransitionSet_zero`.

## Source correspondence

* `example_paper.tex`:
  - Appendix D.3.1, Lemma D.12 (`\label{lemma:clt-AF}`, L1806–1812) and Lemma D.13
    (`\label{lemma:var-markov-chain}`, L1815–1822).
  - Appendix D.3.3, typical transition set concentration (`example_paper.tex:L1914–1933`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Additive Functional CLT for Finite Ergodic Chains (Lemma D.12) -/

section AdditiveFunctionalCLT

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Fintype S] [DecidableEq S] in
private lemma measurable_of_finite [Finite S] {β : Type*} [MeasurableSpace β] (f : S → β) :
    Measurable f := fun B _ ↦ (Set.toFinite (f ⁻¹' B)).countable.measurableSet

omit [DecidableEq S] in
private lemma measure_eq_sum_singleton (μ : Measure S) (B : Set S) :
    μ B = ∑ y : S, B.indicator (fun z ↦ μ {z}) y := by
  classical
  let F : Finset S := Finset.univ.filter (· ∈ B)
  have hBF : B = ⋃ y ∈ F, ({y} : Set S) := by
    ext y
    simp [F]
  have hdisj : (F : Set S).PairwiseDisjoint (fun y : S ↦ ({y} : Set S)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hrhs : (∑ y : S, B.indicator (fun z ↦ μ {z}) y) = ∑ y ∈ F, μ {y} := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
    have h1 : (∑ x ∈ F, B.indicator (fun z ↦ μ {z}) x) = ∑ x ∈ F, μ {x} :=
      Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_filter.mp hx).2 _
    have h2 : (∑ x ∈ Finset.univ.filter (fun y ↦ y ∉ B), B.indicator (fun z ↦ μ {z}) x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 _
    change (∑ x ∈ F, B.indicator (fun z ↦ μ {z}) x) + _ = _
    rw [h1, h2, add_zero]
  rw [hrhs, hBF, measure_biUnion_finset hdisj fun y _ ↦ measurableSet_singleton y]

omit [DecidableEq S] in
private lemma integral_toMeasure_isProbDist {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    ∫ x, f x ∂hπ.toPMF.toMeasure = ∑ x : S, π x * f x := by
  have : DiscreteMeasurableSpace S := ⟨fun B ↦ (Set.toFinite B).countable.measurableSet⟩
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x), smul_eq_mul]

private def toRowStochasticNNReal {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun u v ↦ (⟨M u v, hM.nonneg u v⟩ : ℝ≥0),
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun u v ↦ NNReal.coe_le_coe.mp (hM.nonneg u v), fun u ↦
        NNReal.coe_injective (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hM.row_sum u)⟩⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma coe_toRowStochasticNNReal_pow {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    ∀ (n : ℕ) (x y : S), (((toRowStochasticNNReal hM ^ n).val x y : ℝ≥0) : ℝ) = (M ^ n) x y
  | 0, x, y => by
    change (((1 : Matrix S S ℝ≥0) x y : ℝ≥0) : ℝ) = (1 : Matrix S S ℝ) x y
    by_cases hxy : x = y
    · subst hxy; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hxy]
  | n + 1, x, y => by
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, NNReal.coe_sum]
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [NNReal.coe_mul, coe_toRowStochasticNNReal_pow hM n x z]
    rfl

private lemma stochasticKernel_pow_apply_singleton {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (n : ℕ) (x y : S) :
    ((stochasticKernel hM) ^ n) x {y} = ENNReal.ofReal ((M ^ n) x y) := by
  have hker : stochasticKernel hM = Matrix.rowStochastic.toKernel (toRowStochasticNNReal hM) :=
    stochasticKernel_def hM
  rw [hker, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton,
    ← coe_toRowStochasticNNReal_pow hM n x y, ENNReal.ofReal_coe_nnreal]

private lemma integralOp_stochasticKernel_pow {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (n : ℕ) (f : S → ℝ) (x : S) :
    ((stochasticKernel hM) ^ n).integralOp f x = ((M ^ n).mulVec f) x := by
  have : DiscreteMeasurableSpace S := ⟨fun B ↦ (Set.toFinite B).countable.measurableSet⟩
  rw [Kernel.integralOp_apply, integral_fintype Integrable.of_finite, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, stochasticKernel_pow_apply_singleton hM n x y,
    ENNReal.toReal_ofReal ((hM.pow n).nonneg x y), smul_eq_mul]

private lemma tendstoInDistribution_congr_const_measure
    {ι E Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ι → Ω → E} {l : Filter ι} {Z : Ω' → E}
    {μ₁ μ₂ : Measure Ω} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (h : TendstoInDistribution X l Z (fun _ ↦ μ₁) P') (hμ : μ₂ = μ₁) :
    TendstoInDistribution X l Z (fun _ ↦ μ₂) P' :=
  ⟨fun i ↦ hμ ▸ h.forall_aemeasurable i, h.aemeasurable_limit,
    h.tendsto.congr fun i ↦ ProbabilityMeasure.toMeasure_injective (by simp [hμ])⟩

/-- If `π` is a stationary probability distribution of a stochastic matrix `M`, then
`hπ.toPMF.toMeasure` is invariant for `stochasticKernel hM`. -/
theorem invariant_stochasticKernel {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π) :
    (stochasticKernel hM).Invariant hπ.toPMF.toMeasure := by
  have hker : stochasticKernel hM = Matrix.rowStochastic.toKernel (toRowStochasticNNReal hM) :=
    stochasticKernel_def hM
  rw [hker, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext y
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, IsProbDist.toPMF_apply,
    ENNReal.ofReal, ENNReal.toNNReal_coe, Real.coe_toNNReal _ (hπ.nonneg _)]
  have hterm : ∀ i : S, ((toRowStochasticNNReal hM).val i y : ℝ) = M i y := fun _ ↦ rfl
  simp_rw [hterm]
  exact congrFun ((isStationaryMeasure_iff M π).mp hstat) y

/-- **Multi-step Doeblin minorization for finite primitive stochastic matrices** (Lemma D.12
step 1): if `(M ^ n₀)` has strictly positive entries (`∀ x y : S, 0 < (M ^ n₀) x y`), then
`(stochasticKernel hM) ^ n₀` satisfies global Doeblin minorization with respect to the stationary
measure `hπ.toPMF.toMeasure` at explicit weight `ε = min_{x, y} (M ^ n₀) x y > 0`. -/
theorem isDoeblinMinorized_stochasticKernel_pow [Nonempty S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {π : S → ℝ} (hπ : IsProbDist π) {n₀ : ℕ}
    (hpos : ∀ x y : S, 0 < (M ^ n₀) x y) :
    let ε := Finset.univ.inf' Finset.univ_nonempty (fun p : S × S ↦ (M ^ n₀) p.1 p.2)
    0 < ε ∧ IsDoeblinMinorized ((stochasticKernel hM) ^ n₀) ε hπ.toPMF.toMeasure := by
  intro ε
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hpos p.1 p.2
  refine ⟨hε_pos, isDoeblinMinorized_iff.mpr ⟨hε_pos.le, inferInstance, fun x B _ ↦ ?_⟩⟩
  rw [measure_eq_sum_singleton hπ.toPMF.toMeasure B,
    measure_eq_sum_singleton (((stochasticKernel hM) ^ n₀) x) B, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ B
  · simp only [Set.indicator_of_mem hy,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      IsProbDist.toPMF_apply, stochasticKernel_pow_apply_singleton hM n₀ x y]
    have hπ_le : π y ≤ 1 :=
      (Finset.single_le_sum (fun z _ ↦ hπ.nonneg z) (Finset.mem_univ y)).trans_eq hπ.sum_eq_one
    have hε_le : ε ≤ (M ^ n₀) x y :=
      Finset.inf'_le (f := fun p : S × S ↦ (M ^ n₀) p.1 p.2) (Finset.mem_univ (x, y))
    rw [← ENNReal.ofReal_mul hε_pos.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · simp [Set.indicator_of_notMem hy]

/-- **Lemma D.12 (`lemma:clt-AF`, Central Limit Theorem for Additive Functionals)**:
for any finite-state irreducible aperiodic Markov chain `M` (`∃ n₀ > 0, ∀ x y, 0 < (M ^ n₀) x y`)
with stationary distribution `π`, any observable `f : S → ℝ` with stationary mean zero
(`∑ x, π x * f x = 0`), and any initial distribution `φ`, the normalized partial sums
`(1 / √N) * ∑ i ∈ Finset.range N, f (ω i)` converge in distribution under `markovPathLaw hφ hM`
to `𝒩(0, σ²(f))`, where
`σ²(f) = (stochasticKernel hM).asymptoticVariance hπ.toPMF.toMeasure f`. -/
theorem markov_additive_functional_clt {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {π φ : S → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hprim : ∃ n₀ > 0, ∀ x y : S, 0 < (M ^ n₀) x y) (hφ : IsProbDist φ)
    {f : S → ℝ} (hf_mean : ∑ x : S, π x * f x = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨(stochasticKernel hM).asymptoticVariance hπ.toPMF.toMeasure f,
          (stochasticKernel hM).asymptoticVariance_nonneg hπ.toPMF.toMeasure f⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → S) ↦ (1 / Real.sqrt (N : ℝ)) * ∑ i ∈ Finset.range N, f (ω i))
      atTop Z (fun _ ↦ markovPathLaw hφ hM) P' := by
  have : Nonempty S := hπ.nonempty
  obtain ⟨n₀, hn₀, hpos⟩ := hprim
  obtain ⟨hε_pos, hD⟩ := isDoeblinMinorized_stochasticKernel_pow hM hπ hpos
  have hinv := invariant_stochasticKernel hM hπ hstat
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : S ↦ |f y|)
  have hf_bdd (y : S) : |f y| ≤ B :=
    Finset.le_sup' (f := fun z : S ↦ |f z|) (Finset.mem_univ y)
  have hclt := tendstoInDistribution_congr_const_measure (μ₂ := markovPathLaw hφ hM)
    ((stochasticKernel hM).tendstoInDistribution_cesaro_of_isDoeblinMinorized
      (μ₀ := hφ.toPMF.toMeasure) hD hn₀ hε_pos hinv (measurable_of_finite f) hf_bdd hZ)
    (markovPathLaw_def hφ hM)
  have hint0 : ∫ y, f y ∂hπ.toPMF.toMeasure = 0 :=
    (integral_toMeasure_isProbDist hπ f).trans hf_mean
  refine hclt.congr (fun N ↦ .of_forall fun ω ↦ ?_) .rfl
  simp [hint0, Real.sqrt_inv, one_div]

end AdditiveFunctionalCLT

/-! ### 2. Resolvent Representation of Asymptotic Variance (Lemma D.13) -/

section AsymptoticVarianceResolvent

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma summable_resolvent_entry {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {ε : ℝ} (hε : 0 < ε) (x y : S) :
    Summable fun m : ℕ ↦ (1 + ε)⁻¹ ^ (m + 1) * (M ^ m) x y := by
  have hr0 : 0 ≤ (1 + ε)⁻¹ := by positivity
  have hr1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (pow_nonneg hr0 _) ((hM.pow m).nonneg x y))
    (fun m ↦ ?_) (((summable_geometric_of_lt_one hr0 hr1).mul_left (1 + ε)⁻¹).congr
      fun m ↦ (pow_succ' _ m).symm)
  have hle1 : (M ^ m) x y ≤ 1 :=
    (Finset.single_le_sum (fun z _ ↦ (hM.pow m).nonneg x z) (Finset.mem_univ y)).trans_eq
      ((hM.pow m).row_sum x)
  exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr0 _)).trans_eq (mul_one _)

private noncomputable def neumannResolventMatrix (M : Matrix S S ℝ) (ε : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ ∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1) * (M ^ m) x y

private lemma mul_neumannResolventMatrix {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {ε : ℝ} (hε : 0 < ε) :
    (((1 + ε) • (1 : Matrix S S ℝ)) - M) * neumannResolventMatrix M ε = 1 := by
  have h1ε : (1 + ε) ≠ 0 := by linarith
  have hr0 : 0 ≤ (1 + ε)⁻¹ := by positivity
  have hr1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  ext x y
  have hM_mul : (M * neumannResolventMatrix M ε) x y =
      ∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1) * (M ^ (m + 1)) x y := by
    rw [Matrix.mul_apply]
    simp only [neumannResolventMatrix, Matrix.of_apply]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun z _ ↦ (summable_resolvent_entry hM hε z y).mul_left (M x z)]
    refine tsum_congr fun m ↦ ?_
    have hpow_entry : (M ^ (m + 1)) x y = ∑ z : S, M x z * (M ^ m) z y := by
      rw [pow_succ', Matrix.mul_apply]
    rw [hpow_entry, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, hM_mul,
    Matrix.smul_apply, smul_eq_mul, neumannResolventMatrix, Matrix.of_apply, ← tsum_mul_left]
  have hcancel (m : ℕ) : (1 + ε) * ((1 + ε)⁻¹ ^ (m + 1) * (M ^ m) x y) =
      (1 + ε)⁻¹ ^ m * (M ^ m) x y := by
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1ε, one_mul]
  simp_rw [hcancel]
  have hsum0 : Summable fun m : ℕ ↦ (1 + ε)⁻¹ ^ m * (M ^ m) x y := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (pow_nonneg hr0 _) ((hM.pow m).nonneg x y))
      (fun m ↦ ?_) (summable_geometric_of_lt_one hr0 hr1)
    have hle1 : (M ^ m) x y ≤ 1 :=
      (Finset.single_le_sum (fun z _ ↦ (hM.pow m).nonneg x z) (Finset.mem_univ y)).trans_eq
        ((hM.pow m).row_sum x)
    exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr0 _)).trans_eq (mul_one _)
  rw [hsum0.tsum_eq_zero_add, pow_zero, pow_zero, one_mul]
  ring

/-- For any finite-state stochastic matrix `M` and `ε > 0`, `(1 + ε) I - M` is invertible. -/
theorem isUnit_one_add_smul_sub_stochastic {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {ε : ℝ} (hε : 0 < ε) :
    IsUnit (((1 + ε) • (1 : Matrix S S ℝ)) - M) :=
  isUnit_iff_exists_inv.mpr ⟨neumannResolventMatrix M ε, mul_neumannResolventMatrix hM hε⟩

/-- Discrete Markov resolvent `g_ε = ((1 + ε) I - M)⁻¹ f` (Lemma D.13, `example_paper.tex:L1820`).
-/
noncomputable def markovResolvent (M : Matrix S S ℝ) (ε : ℝ) (f : S → ℝ) : S → ℝ :=
  ((((1 + ε) • (1 : Matrix S S ℝ)) - M)⁻¹).mulVec f

theorem markovResolvent_def (M : Matrix S S ℝ) (ε : ℝ) (f : S → ℝ) :
    markovResolvent M ε f = ((((1 + ε) • (1 : Matrix S S ℝ)) - M)⁻¹).mulVec f := by rfl

@[simp]
theorem markovResolvent_apply (M : Matrix S S ℝ) (ε : ℝ) (f : S → ℝ) (x : S) :
    markovResolvent M ε f x = ((((1 + ε) • (1 : Matrix S S ℝ)) - M)⁻¹).mulVec f x := by rfl

/-- Neumann series expansion of `markovResolvent M ε f` for `ε > 0`:
`(((1 + ε) I - M)⁻¹ f)(x) = ∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1) * (M ^ m *ᵥ f)(x)`. -/
theorem markovResolvent_apply_eq_tsum {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {ε : ℝ} (hε : 0 < ε) (f : S → ℝ) (x : S) :
    markovResolvent M ε f x = ∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1) * (M ^ m).mulVec f x := by
  have hinv : (((1 + ε) • (1 : Matrix S S ℝ)) - M)⁻¹ = neumannResolventMatrix M ε :=
    Matrix.inv_eq_right_inv (mul_neumannResolventMatrix hM hε)
  rw [markovResolvent_apply, hinv, Matrix.mulVec, dotProduct]
  simp only [neumannResolventMatrix, Matrix.of_apply]
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun y _ ↦ (summable_resolvent_entry hM hε x y).mul_right (f y)]
  refine tsum_congr fun m ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Lemma D.13 (`lemma:var-markov-chain`, Resolvent Representation of Asymptotic Variance)**:
for any finite irreducible aperiodic stochastic matrix `M` with stationary distribution `π` and
any centered observable `f : S → ℝ` (`∑ x, π x * f x = 0`),
`2 * ⟨markovResolvent M ε f, f⟩_π - ‖f‖²_π → σ²(f)` as `ε → 0⁺`. -/
theorem asymptoticVariance_eq_two_lim_resolvent_sub_norm_sq [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hprim : ∃ n₀ > 0, ∀ x y : S, 0 < (M ^ n₀) x y)
    {f : S → ℝ} (hf_mean : ∑ x : S, π x * f x = 0) :
    Tendsto
      (fun ε : ℝ ↦ 2 * (∑ x : S, π x * markovResolvent M ε f x * f x) -
        ∑ x : S, π x * (f x) ^ 2)
      (𝓝[>] 0)
      (𝓝 ((stochasticKernel hM).asymptoticVariance hπ.toPMF.toMeasure f)) := by
  have : Nonempty S := hπ.nonempty
  obtain ⟨n₀, hn₀, hpos⟩ := hprim
  obtain ⟨hδ_pos, hD⟩ := isDoeblinMinorized_stochasticKernel_pow hM hπ hpos
  have hinv := invariant_stochasticKernel hM hπ hstat
  set κ := stochasticKernel hM
  set π_meas := hπ.toPMF.toMeasure
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : S ↦ |f y|)
  have hf_bdd (y : S) : |f y| ≤ B := Finset.le_sup' (f := fun z : S ↦ |f z|) (Finset.mem_univ y)
  have hf_meas : Measurable f := measurable_of_finite f
  set g := κ.poissonSolution π_meas f
  have hg_meas : Measurable g :=
    Kernel.measurable_poissonSolution hD hn₀ hδ_pos hinv hf_meas hf_bdd
  obtain ⟨Bg, _, hg_bdd⟩ := Kernel.exists_abs_poissonSolution_le hD hn₀ hδ_pos hinv hf_meas hf_bdd
  have hint_f : ∫ y, f y ∂π_meas = 0 := (integral_toMeasure_isProbDist hπ f).trans hf_mean
  have hint_g : ∫ y, g y ∂π_meas = 0 :=
    Kernel.integral_poissonSolution_eq_zero hD hn₀ hδ_pos hinv hf_meas hf_bdd
  have hop1 (x : S) : κ.integralOp g x = (M.mulVec g) x := by
    have h1 := integralOp_stochasticKernel_pow hM 1 g x
    rwa [pow_one, pow_one] at h1
  have hpoiss (x : S) : g x - (M.mulVec g) x = f x := by
    have hp := Kernel.poissonSolution_sub_integralOp hD hn₀ hδ_pos hinv hf_meas hf_bdd x
    change g x - κ.integralOp g x = f x - ∫ y, f y ∂π_meas at hp
    rw [hop1 x, hint_f, sub_zero] at hp
    exact hp
  have hvar_eq : κ.asymptoticVariance π_meas f =
      2 * (∑ x : S, π x * g x * f x) - ∑ x : S, π x * (f x) ^ 2 := by
    rw [Kernel.asymptoticVariance_eq_sub hD hn₀ hδ_pos hinv hf_meas hf_bdd,
      integral_toMeasure_isProbDist hπ, integral_toMeasure_isProbDist hπ,
      ← Finset.sum_sub_distrib]
    change ∑ x : S, (π x * g x ^ 2 - π x * (κ.integralOp g x) ^ 2) =
      2 * (∑ x : S, π x * g x * f x) - ∑ x : S, π x * (f x) ^ 2
    have hpt (x : S) : π x * g x ^ 2 - π x * (κ.integralOp g x) ^ 2 =
        2 * (π x * g x * f x) - π x * (f x) ^ 2 := by
      have hop : κ.integralOp g x = g x - f x := by linarith [hop1 x, hpoiss x]
      rw [hop]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hres_tendsto (x : S) : Tendsto (fun ε : ℝ ↦ markovResolvent M ε f x) (𝓝[>] 0) (𝓝 (g x)) := by
    obtain ⟨C, _, ρ, hρ0, hρ1, hgeom⟩ :=
      Kernel.exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hδ_pos hinv hg_meas hg_bdd
    have hsum_abs : Summable fun m : ℕ ↦ |(M ^ m).mulVec g x| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C)
      have h1 := hgeom m x
      simp only [hint_g, sub_zero] at h1
      rwa [integralOp_stochasticKernel_pow hM m g x] at h1
    set Kx := ∑' m : ℕ, |(M ^ m).mulVec g x|
    have hdiff_le : ∀ᶠ ε : ℝ in 𝓝[>] 0, |markovResolvent M ε f x - g x| ≤ Kx * ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Set.mem_Ioi] at hε
      set A := ((1 + ε) • (1 : Matrix S S ℝ)) - M
      have hInvA : A⁻¹ * A = 1 :=
        mul_eq_one_comm.mp (by
          rw [Matrix.inv_eq_right_inv (mul_neumannResolventMatrix hM hε)]
          exact mul_neumannResolventMatrix hM hε)
      have hAg : A.mulVec g = f + ε • g := by
        ext y
        simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hpoiss y]
      have hg_eq : g = markovResolvent M ε f + ε • markovResolvent M ε g := by
        calc
          g = (A⁻¹ * A).mulVec g := by rw [hInvA, Matrix.one_mulVec]
          _ = A⁻¹.mulVec (A.mulVec g) := (Matrix.mulVec_mulVec g A⁻¹ A).symm
          _ = A⁻¹.mulVec (f + ε • g) := by rw [hAg]
          _ = markovResolvent M ε f + ε • markovResolvent M ε g := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
      have hsub : markovResolvent M ε f x - g x = -ε * markovResolvent M ε g x := by
        have hx := congrFun hg_eq x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
        linarith
      have hres_g_le : |markovResolvent M ε g x| ≤ Kx := by
        rw [markovResolvent_apply_eq_tsum hM hε g x]
        have hr0 : 0 ≤ (1 + ε)⁻¹ := by positivity
        have hr1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hterm (m : ℕ) :
            |(1 + ε)⁻¹ ^ (m + 1) * (M ^ m).mulVec g x| ≤ |(M ^ m).mulVec g x| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
          exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) (abs_nonneg _)).trans_eq
            (one_mul _)
        have hs1 : Summable fun m : ℕ ↦ |(1 + ε)⁻¹ ^ (m + 1) * (M ^ m).mulVec g x| :=
          Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hsum_abs
        have hs1_norm : Summable fun m : ℕ ↦
            ‖(1 + ε)⁻¹ ^ (m + 1) * (M ^ m).mulVec g x‖ := by
          simp_rw [Real.norm_eq_abs]
          exact hs1
        have hnorm : |∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1) * (M ^ m).mulVec g x| ≤
            ∑' m : ℕ, |(1 + ε)⁻¹ ^ (m + 1) * (M ^ m).mulVec g x| := by
          have hnt := norm_tsum_le_tsum_norm hs1_norm
          simpa only [Real.norm_eq_abs] using hnt
        exact hnorm.trans (Summable.tsum_le_tsum hterm hs1 hsum_abs)
      rw [hsub, abs_mul, abs_neg, abs_of_pos hε, mul_comm]
      exact mul_le_mul_of_nonneg_right hres_g_le hε.le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Tendsto (fun ε : ℝ ↦ Kx * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul Kx
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hdiff_le.mono fun ε hε ↦ by rwa [Real.norm_eq_abs]) ht0
  rw [hvar_eq]
  refine ((tendsto_finsetSum Finset.univ fun x _ ↦
    ((hres_tendsto x).const_mul (π x)).mul_const (f x)).const_mul 2).sub tendsto_const_nhds

end AsymptoticVarianceResolvent

/-! ### 3. Typical Transition Set Concentration (Appendix D.3.3, `example_paper.tex:L1914–1933`) -/

section TypicalTransitionSet

/-- Typical transition trajectory set `𝒞_n(M)` (`example_paper.tex:L1914`): trajectories of `n`
transitions whose empirical transition matrix deviates from `M` by at most `√(log n / n)` in every
entry. -/
def typicalTransitionSet {k n : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Set (Fin (n + 1) → Fin k) :=
  {a | ∀ s a' : Fin k, |empTransitionMatrix a s a' - M s a'| ≤
    Real.sqrt (Real.log (n : ℝ) / (n : ℝ))}

theorem typicalTransitionSet_def {k n : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    typicalTransitionSet (n := n) M =
      {a | ∀ s a' : Fin k, |empTransitionMatrix a s a' - M s a'| ≤
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ))} := by rfl

@[simp]
theorem mem_typicalTransitionSet_iff {k n : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin (n + 1) → Fin k) :
    a ∈ typicalTransitionSet M ↔
      ∀ s a' : Fin k, |empTransitionMatrix a s a' - M s a'| ≤
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := Iff.rfl

private lemma mixingTime_pos_of_two_le_card {k : ℕ} (hk : 2 ≤ k)
    {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ} (hπ : IsProbDist π) {ε : ℝ}
    (hε : ε < 1 / 2) (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ ε) :
    0 < M.mixingTime π ε := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_contra h0
  have hT0 : M.mixingTime π ε = 0 := Nat.eq_zero_of_not_pos h0
  have hle : M.maxTvDist π 0 ≤ ε := hT0 ▸ Matrix.maxTvDist_mixingTime_le hmix_ex
  have hex_le : ∃ x : Fin k, π x ≤ 1 / 2 := by
    by_contra! hall
    have hsum : (k : ℝ) * (1 / 2 : ℝ) < ∑ x : Fin k, π x := by
      simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hall x
    rw [hπ.sum_eq_one] at hsum
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_le
  have htv_ge : 1 - π x₀ ≤ tvDistVec ((M ^ 0) x₀) π := by
    have hsum_eq : ∑ y : Fin k, (M ^ 0) x₀ y = ∑ y : Fin k, π y := by
      rw [hπ.sum_eq_one, pow_zero]
      simp [Matrix.one_apply]
    have hsing := abs_sum_sub_le_tvDistVec hsum_eq {x₀}
    rw [Finset.sum_singleton, pow_zero, Matrix.one_apply_eq] at hsing
    exact (le_abs_self _).trans hsing
  have hmax_ge : tvDistVec ((M ^ 0) x₀) π ≤ M.maxTvDist π 0 := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (f := fun x : Fin k ↦ tvDistVec ((M ^ 0) x) π) (Finset.mem_univ x₀)
  linarith

/-- **Finite-sample atypical transition probability bound** (`example_paper.tex:L1919–1925`):
for any `n ≥ 1`, ergodic chain `M` on `Fin k` with stationary distribution `π > 0` and finite
`1/8`-mixing witness,
`P(a_{0:n} ∉ 𝒞_n(M)) ≤ ∑_s (‖φ‖_π exp(-π(s) n / (2176 T)) + 2 k n^{-π(s)})`,
where `T = max 1 (M.mixingTime π (1 / 8))`. -/
theorem prob_not_mem_typicalTransitionSet_le {k n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hpos : ∀ s, 0 < π s) (hφ : IsProbDist φ)
    (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ 1 / 8) :
    let T := max 1 (M.mixingTime π (1 / 8))
    (markovPathLaw hφ hM).real
        {ω | (fun i : Fin (n + 1) ↦ ω i.1) ∉ typicalTransitionSet M} ≤
      ∑ s : Fin k,
        (piNorm π φ * Real.exp (-π s * (n : ℝ) / (2176 * (T : ℝ))) +
          2 * (k : ℝ) * (n : ℝ) ^ (-π s)) := by
  intro T
  let P := markovPathLaw hφ hM
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hk2 : 2 ≤ k
  · have hT_pos : 0 < M.mixingTime π (1 / 8) :=
      mixingTime_pos_of_two_le_card hk2 hπ (by norm_num) hmix_ex
    have hT_eq : T = M.mixingTime π (1 / 8) := max_eq_right hT_pos
    set ε_n := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hε_nn : 0 ≤ ε_n := Real.sqrt_nonneg _
    have hsub : {ω : ℕ → Fin k | (fun i : Fin (n + 1) ↦ ω i.1) ∉ typicalTransitionSet M} ⊆
        ⋃ s : Fin k,
          ({ω | (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) ≤
              (1 - 1 / 2) * π s * (n : ℝ)} ∪
            ⋃ a' : Fin k,
              {ω | (n : ℝ) * π s / 2 ≤
                  (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) ∧
                ε_n ≤ |empTransitionMatrix (fun i : Fin (n + 1) ↦ ω i.1) s a' - M s a'|}) := by
      intro ω hω
      rw [Set.mem_ofPred, mem_typicalTransitionSet_iff] at hω
      push Not at hω
      obtain ⟨s, a', hsa'⟩ := hω
      rw [Set.mem_iUnion]
      refine ⟨s, ?_⟩
      by_cases hvis : (n : ℝ) * π s / 2 ≤
          (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a', ⟨hvis, hsa'.le⟩⟩)
      · refine Or.inl ?_
        change (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) ≤
          (1 - 1 / 2) * π s * (n : ℝ)
        linarith
    calc
      P.real {ω | (fun i : Fin (n + 1) ↦ ω i.1) ∉ typicalTransitionSet M}
          ≤ ∑ s : Fin k, P.real
              ({ω | (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) ≤
                  (1 - 1 / 2) * π s * (n : ℝ)} ∪
                ⋃ a' : Fin k,
                  {ω | (n : ℝ) * π s / 2 ≤
                      (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) ∧
                    ε_n ≤ |empTransitionMatrix (fun i : Fin (n + 1) ↦ ω i.1) s a' - M s a'|}) :=
            (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ s : Fin k,
            (piNorm π φ * Real.exp (-π s * (n : ℝ) / (2176 * (T : ℝ))) +
              2 * (k : ℝ) * (n : ℝ) ^ (-π s)) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · let f_s : Fin k → ℝ := fun x ↦ if x = s then 1 else 0
          have hfs_Icc (x : Fin k) : f_s x ∈ Set.Icc (0 : ℝ) 1 := by
            dsimp only [f_s]; split_ifs <;> norm_num
          have hμ_eq : ∑ x : Fin k, π x * f_s x = π s := by simp [f_s]
          have hcnt_eq (ω : ℕ → Fin k) :
              (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) =
                ∑ i : Fin n, f_s (ω i.1) := by
            simp [f_s, transitionVisitCount_def]
          simp_rw [hcnt_eq]
          have hch := markov_state_visit_chernoff_lower (N := n) hM hπ hstat hpos hφ le_rfl
            hmix_ex hT_pos hfs_Icc (δ := 1 / 2) (by norm_num) (by norm_num)
          dsimp only at hch
          rw [hμ_eq, ← hT_eq] at hch
          refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (piNorm_nonneg π φ))
          have hnn : 0 ≤ π s * (n : ℝ) := mul_nonneg (hpos s).le hn_real.le
          have hT_r : (0 : ℝ) < (T : ℝ) := by rw [hT_eq]; exact Nat.cast_pos.mpr hT_pos
          rw [show -(1 / 2 : ℝ) ^ 2 * π s * (n : ℝ) / (72 * (T : ℝ)) =
              -(π s * (n : ℝ) / (288 * (T : ℝ))) by ring,
            show -π s * (n : ℝ) / (2176 * (T : ℝ)) =
              -(π s * (n : ℝ) / (2176 * (T : ℝ))) by ring, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
        · refine (measureReal_iUnion_fintype_le _).trans ?_
          have hm₀_pos : 0 < (n : ℝ) * π s / 2 :=
            div_pos (mul_pos hn_real (hpos s)) zero_lt_two
          have hexp_eq : 2 * Real.exp (-2 * ((n : ℝ) * π s / 2) * ε_n ^ 2) =
              2 * (n : ℝ) ^ (-π s) := by
            rw [Real.sq_sqrt (div_nonneg hlog_nn hn_real.le),
              show -2 * ((n : ℝ) * π s / 2) * (Real.log (n : ℝ) / (n : ℝ)) =
                Real.log (n : ℝ) * (-π s) by field_simp [hn_real.ne'],
              ← Real.rpow_def_of_pos hn_real]
          calc
            (∑ a' : Fin k, P.real
                {ω | (n : ℝ) * π s / 2 ≤
                    (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) ∧
                  ε_n ≤ |empTransitionMatrix (fun i : Fin (n + 1) ↦ ω i.1) s a' - M s a'|})
                ≤ ∑ _a' : Fin k, 2 * (n : ℝ) ^ (-π s) :=
                  Finset.sum_le_sum fun a' _ ↦
                    (prob_row_entry_dev_of_min_visit hφ hM s a' hm₀_pos hε_nn).trans_eq hexp_eq
            _ = 2 * (k : ℝ) * (n : ℝ) ^ (-π s) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
  · have hk1 : k = 1 := by
      by_contra hne1
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 := hπ.sum_eq_one
      simp at h0
    subst hk1
    have hemp : {ω : ℕ → Fin 1 | (fun i : Fin (n + 1) ↦ ω i.1) ∉ typicalTransitionSet M} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred, not_not,
        mem_typicalTransitionSet_iff]
      intro s a'
      have hs0 : s = 0 := Subsingleton.elim s 0
      have ha0 : a' = 0 := Subsingleton.elim a' 0
      subst hs0 ha0
      have hM00 : M 0 0 = 1 := by simpa using hM.row_sum 0
      have hv0 : transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) 0 = n := by
        simpa using sum_transitionVisitCount_eq (fun i : Fin (n + 1) ↦ ω i.1)
      have hp0 : transitionPairCount (fun i : Fin (n + 1) ↦ ω i.1) 0 0 = n := by
        have h1 := sum_transitionPairCount_eq_transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) 0
        simpa [hv0] using h1
      rw [empTransitionMatrix_apply, hp0, hv0, div_self hn_real.ne', hM00, sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    rw [hemp, measureReal_empty]
    exact Finset.sum_nonneg fun s _ ↦ add_nonneg
      (mul_nonneg (piNorm_nonneg π φ) (Real.exp_pos _).le)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hn_real.le _))

/-- Asymptotic typicality of empirical transition matrices (`example_paper.tex:L1933`):
`P(a_{0:n} ∉ 𝒞_n(M)) → 0` as `n → ∞`. -/
theorem tendsto_prob_not_mem_typicalTransitionSet_zero {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hpos : ∀ s, 0 < π s) (hφ : IsProbDist φ)
    (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ 1 / 8) :
    Tendsto
      (fun n : ℕ ↦ (markovPathLaw hφ hM).real
        {ω | (fun i : Fin (n + 1) ↦ ω i.1) ∉ typicalTransitionSet M})
      atTop (𝓝 0) := by
  let T := max 1 (M.mixingTime π (1 / 8))
  have hT_pos : (0 : ℝ) < 2176 * (T : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  have hrhs : Tendsto
      (fun n : ℕ ↦ ∑ s : Fin k,
        (piNorm π φ * Real.exp (-π s * (n : ℝ) / (2176 * (T : ℝ))) +
          2 * (k : ℝ) * (n : ℝ) ^ (-π s)))
      atTop (𝓝 0) := by
    have hlim := tendsto_finsetSum Finset.univ fun s (_ : s ∈ (Finset.univ : Finset (Fin k))) ↦ by
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-π s * (n : ℝ) / (2176 * (T : ℝ))))
          atTop (𝓝 0) := by
        have hlin : Tendsto (fun n : ℕ ↦ (-π s / (2176 * (T : ℝ))) * (n : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr (hpos s)) hT_pos)
            tendsto_natCast_atTop_atTop
        exact Real.tendsto_exp_atBot.comp (hlin.congr fun n ↦ by ring)
      have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-π s)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (hpos s)).comp tendsto_natCast_atTop_atTop
      simpa using (hexp.const_mul (piNorm π φ)).add (hrpow.const_mul (2 * (k : ℝ)))
    have hlim' : Tendsto
        (fun n : ℕ ↦ ∑ s : Fin k,
          (piNorm π φ * Real.exp (-π s * (n : ℝ) / (2176 * (T : ℝ))) +
            2 * (k : ℝ) * (n : ℝ) ^ (-π s)))
        atTop (𝓝 (∑ _s : Fin k, (0 : ℝ))) :=
      hlim.congr fun n ↦ Finset.sum_congr rfl fun s _ ↦ by rw [neg_mul]
    simpa only [Finset.sum_const, nsmul_zero] using hlim'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact prob_not_mem_typicalTransitionSet_le hn hM hπ hstat hpos hφ hmix_ex

end TypicalTransitionSet

end Papers.arxiv_2510_07500
