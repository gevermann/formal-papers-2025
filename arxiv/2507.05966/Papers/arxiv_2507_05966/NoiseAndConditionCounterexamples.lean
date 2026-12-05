module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.BorelCantelli
import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Counterexamples for Expected Condition 1 and Effective Noise $\hat{\sigma}$ (`arXiv:2507.05966v1`)

Concrete, compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` and finite product probability
spaces demonstrating why Condition 1 in expectation (`HasExpectedGradNormRatioBound`) and the
`σ₁` factor in `effectiveNoise σ₀ σ₁ p` are mathematically required in Appendix B.3 and Section 3
(`README.md#formalization-notes` §§2–3):

1. **`not_momentum_error_avg_le_of_pathwise_condition1`** (`README.md#formalization-notes` §2):
   Section 2.3 (line 342) states Condition 1 without expectations (`HasPathwiseGradNormRatioBound`),
   whereas Appendix B.3, Eqs. (944)–(945) and Eq. (S.15) (line 970) apply Condition 1 to expected
   squared gradients (`HasExpectedGradNormRatioBound`). On a `2`-step stochastic trajectory with
   `p = 2` and `σ₀ = 1/1000`, `HasPathwiseGradNormRatioBound 2 2` holds identically while Eq. (S.15)
   fails (`LHS ≥ 450 > 130 ≥ RHS`).
2. **`not_hasExpectedGradNormRatioBound_of_pathwise`** (`README.md#formalization-notes` §2):
   Directly refutes Appendix B.3, Eq. (943) → Eq. (944) step `(x)`
   (`HasPathwiseGradNormRatioBound → HasExpectedGradNormRatioBound`) on a `2`-step stochastic Adam
   trajectory with `σ₀ = 1/30`, `σ₁ = 1/1000`, `p = 2` (noiseless for all `t ≥ 1`, noisy only at
   deterministic `x₀`), satisfying both bounded variance (`HasBoundedVariance`) and `p`-affine
   variance (`HasPAffineVariance`): `HasPathwiseGradNormRatioBound 2 2` holds identically while
   `HasExpectedGradNormRatioBound 2 2` fails.
3. **`not_adam_convergence_general_paperEffectiveNoise`** (`README.md#formalization-notes` §3):
   Theorem 3.1 (line 441), Corollary 3.3 (line 475), and Section 4 Proof Sketch (line 580) write
   `σ₀ + √((2 - p) / 2)` (`paperEffectiveNoise σ₀ p`), omitting `σ₁` from
   `effectiveNoise σ₀ σ₁ p = σ₀ + √((2 - p) / 2) * σ₁` (which is retained in Eq. (564), Eq. (S.15)
   line 970, and Eq. (S.17) line 981). On a `10`-step stochastic trajectory with `p = 0` and
   `σ₀ = 1/1000`, all hypotheses of Theorem 3.1 hold while the LHS strictly exceeds the RHS
   evaluated at `paperEffectiveNoise (1/1000) 0 = 1001/1000`.

## Main declarations

- `Papers.arxiv_2507_05966.not_momentum_error_avg_le_of_pathwise_condition1`
- `Papers.arxiv_2507_05966.not_hasExpectedGradNormRatioBound_of_pathwise`
- `Papers.arxiv_2507_05966.not_adam_convergence_general_paperEffectiveNoise`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- **Section 2.3, Condition 1 & Appendix B.3, Eqs. (943)–(945), Eq. (S.15)**
  (lines 342, 943–945, 970):
  `not_momentum_error_avg_le_of_pathwise_condition1`,
  `not_hasExpectedGradNormRatioBound_of_pathwise`.
- **Section 3, Theorem 3.1, Corollary 3.3 & Section 4 Proof Sketch** (lines 441, 475, and 580):
  `not_adam_convergence_general_paperEffectiveNoise`.

## Formalization Notes

See `README.md#formalization-notes` (Items 2 and 3).
-/

@[expose] public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Shared shifted-product-noise infrastructure on `EuclideanSpace ℝ (Fin 1)` -/

section SharedInfrastructure

private noncomputable def nccVec (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ c)

@[simp]
private lemma nccVec_apply (c : ℝ) (i : Fin 1) : (nccVec c).ofLp i = c := rfl

private lemma norm_nccVec (c : ℝ) : ‖nccVec c‖ = |c| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_sq_nccVec (c : ℝ) : ‖nccVec c‖ ^ 2 = c ^ 2 := by
  rw [norm_nccVec, sq_abs]

private lemma gradient_half_norm_sq_fin1 (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) z = z := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) =
      fun y ↦ ((1 : ℝ) / 2) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul ((1 : ℝ) / 2)
  have hclm : ((1 : ℝ) / 2) • (fderivInnerCLM ℝ (id z, id z) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) z := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v z]
    ring
  rw [hclm] at h1; dsimp only [id_eq] at h1; rw [← heq] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

private lemma isGeneralizedPowerSmooth_half_norm_sq_fin1 :
    IsGeneralizedPowerSmooth 1 0 0
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) := by
  refine ⟨zero_le_one, le_refl 0, le_refl 0, zero_le_one, ?_, fun x y ↦ ?_⟩
  · have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) =
        fun y ↦ ((1 : ℝ) / 2) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
  · rw [gradient_half_norm_sq_fin1 y, gradient_half_norm_sq_fin1 x, zero_mul, add_zero, one_mul,
      norm_sub_rev]

private lemma isGeneralizedPowerSmooth_half_norm_sq_fin1_one {L₁ : ℝ} (hL₁ : 0 ≤ L₁) :
    IsGeneralizedPowerSmooth 1 L₁ 1
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) := by
  refine ⟨zero_le_one, hL₁, zero_le_one, le_rfl,
    isGeneralizedPowerSmooth_half_norm_sq_fin1.differentiable, fun x y ↦ ?_⟩
  have hnn : 0 ≤ L₁ * ‖gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2) x‖ ^
      (1 : ℝ) :=
    mul_nonneg hL₁ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [gradient_half_norm_sq_fin1 x] at hnn
  rw [gradient_half_norm_sq_fin1 y, gradient_half_norm_sq_fin1 x, norm_sub_rev]
  calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
    _ ≤ (1 + L₁ * ‖x‖ ^ (1 : ℝ)) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)

private noncomputable def biasedBoolMeasure (pFalse pTrue : ℝ≥0∞) : Measure Bool :=
  pFalse • Measure.dirac false + pTrue • Measure.dirac true

private lemma isProbabilityMeasure_biasedBoolMeasure {pFalse pTrue : ℝ≥0∞}
    (hsum : pFalse + pTrue = 1) : IsProbabilityMeasure (biasedBoolMeasure pFalse pTrue) where
  measure_univ := by
    simp only [biasedBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, hsum]

private lemma integral_biasedBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {pFalse pTrue : ℝ≥0∞} (hfF : pFalse ≠ ⊤) (hfT : pTrue ≠ ⊤) (f : Bool → E) :
    ∫ b, f b ∂(biasedBoolMeasure pFalse pTrue) =
      pFalse.toReal • f false + pTrue.toReal • f true := by
  rw [biasedBoolMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite hfF)
      (Integrable.smul_measure Integrable.of_finite hfT),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]

private noncomputable def shiftedRaw (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    ℕ → (Fin (N + 1) → Bool) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | k + 1, ω => if h : k < N then stepFn ⟨k, h⟩ (ω ⟨k + 1, by omega⟩) else 0

private lemma stronglyMeasurable_shiftedRaw (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (m : ℕ) :
    StronglyMeasurable (shiftedRaw N stepFn m) := by
  cases m with
  | zero => exact stronglyMeasurable_const
  | succ k =>
    by_cases h : k < N
    · have hm : Measurable (shiftedRaw N stepFn (k + 1)) := by
        have heq : shiftedRaw N stepFn (k + 1) =
            stepFn ⟨k, h⟩ ∘ Function.eval ⟨k + 1, by omega⟩ := funext fun ω ↦ by
          simp [shiftedRaw, h]
        rw [heq]
        exact Measurable.of_discrete.comp (measurable_pi_apply _)
      exact hm.stronglyMeasurable
    · have heq : shiftedRaw N stepFn (k + 1) = fun _ ↦ 0 := funext fun ω ↦ by
        simp [shiftedRaw, h]
      rw [heq]; exact stronglyMeasurable_const

private noncomputable def shiftedFiltration (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (N + 1) → Bool)) :=
  Filtration.natural (shiftedRaw N stepFn) (stronglyMeasurable_shiftedRaw N stepFn)

private lemma iIndepFun_shiftedRaw (N : ℕ) (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    iIndepFun (shiftedRaw N stepFn) (Measure.pi μ) := by
  have hpi : iIndepFun (fun (i : Fin (N + 1)) (ω : Fin (N + 1) → Bool) ↦ ω i) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  classical
  let active : ℕ → Prop := fun m ↦ 0 < m ∧ m ≤ N
  let S_act := S.filter active
  let S_const := S.filter (¬ active ·)
  have hpart : S = S_act ∪ S_const := by
    ext m; simp only [S_act, S_const, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_act S_const :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hconst_eq : ∀ m ∈ S_const, shiftedRaw N stepFn m ⁻¹' sets m =
      if (0 : EuclideanSpace ℝ (Fin 1)) ∈ sets m then Set.univ else ∅ := by
    intro m hm
    have hm_not : ¬ (0 < m ∧ m ≤ N) := (Finset.mem_filter.mp hm).2
    cases m with
    | zero => ext ω; simp [shiftedRaw]
    | succ k =>
      have hk : ¬ k < N := by omega
      ext ω; simp [shiftedRaw, hk]
  by_cases hzero : ∃ m ∈ S_const, (0 : EuclideanSpace ℝ (Fin 1)) ∉ sets m
  · obtain ⟨m₀, hm₀, hnot⟩ := hzero
    have hm₀S : m₀ ∈ S := Finset.mem_of_mem_filter m₀ hm₀
    have hempty : ⋂ m ∈ S, shiftedRaw N stepFn m ⁻¹' sets m = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      simp only [Set.mem_iInter] at hω
      have hωm := hω m₀ hm₀S
      rw [hconst_eq m₀ hm₀] at hωm
      simp [hnot] at hωm
    have hmul_zero : ∏ m ∈ S, (Measure.pi μ) (shiftedRaw N stepFn m ⁻¹' sets m) = 0 :=
      Finset.prod_eq_zero hm₀S (by rw [hconst_eq m₀ hm₀]; simp [hnot])
    rw [hempty, measure_empty, hmul_zero]
  · push Not at hzero
    have huniv : ∀ m ∈ S_const, shiftedRaw N stepFn m ⁻¹' sets m = Set.univ := fun m hm ↦ by
      rw [hconst_eq m hm]; simp [hzero m hm]
    have hinter_eq : (⋂ m ∈ S, shiftedRaw N stepFn m ⁻¹' sets m) =
        ⋂ m ∈ S_act, shiftedRaw N stepFn m ⁻¹' sets m := by
      ext ω; simp only [Set.mem_iInter]
      refine ⟨fun h m hm ↦ h m (Finset.mem_of_mem_filter m hm), fun h m hm ↦ ?_⟩
      by_cases ha : active m
      · exact h m (Finset.mem_filter.mpr ⟨hm, ha⟩)
      · rw [huniv m (Finset.mem_filter.mpr ⟨hm, ha⟩)]; trivial
    have hprod_const : ∏ m ∈ S_const, (Measure.pi μ) (shiftedRaw N stepFn m ⁻¹' sets m) = 1 :=
      Finset.prod_eq_one fun m hm ↦ by rw [huniv m hm, measure_univ]
    rw [hinter_eq, hpart, Finset.prod_union hdisj, hprod_const, mul_one]
    let emb : ℕ → Fin (N + 1) := fun m ↦ if hm : m ≤ N then ⟨m, by omega⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn emb S_act := by
      intro a ha b hb hab
      have ha' : a ≤ N := ((Finset.mem_filter.mp ha).2).2
      have hb' : b ≤ N := ((Finset.mem_filter.mp hb).2).2
      simp only [emb, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
      exact hab
    let pullSet : ℕ → Set Bool := fun m ↦
      if hm : 0 < m ∧ m ≤ N then stepFn ⟨m - 1, by omega⟩ ⁻¹' sets m else Set.univ
    have hpre : ∀ m ∈ S_act, shiftedRaw N stepFn m ⁻¹' sets m =
        (fun ω : Fin (N + 1) → Bool ↦ ω (emb m)) ⁻¹' pullSet m := by
      intro m hm
      have ha : 0 < m ∧ m ≤ N := (Finset.mem_filter.mp hm).2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.1.ne'
      have hk : k < N := by omega
      ext ω; simp [shiftedRaw, hk, emb, ha, pullSet]
    have hinter_act : (⋂ m ∈ S_act, shiftedRaw N stepFn m ⁻¹' sets m) =
        ⋂ j ∈ S_act.image emb, (fun ω : Fin (N + 1) → Bool ↦ ω j) ⁻¹'
          (⋃ (m ∈ S_act) (_ : emb m = j), pullSet m) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      refine ⟨fun h m hm ↦ ⟨m, hm, rfl, ?_⟩, fun h m hm ↦ ?_⟩
      · change ω ∈ (fun ω' : Fin (N + 1) → Bool ↦ ω' (emb m)) ⁻¹' pullSet m
        rw [← hpre m hm]
        exact h m hm
      · obtain ⟨m', hm', hemb, hmem⟩ := h m hm
        have heq := hinj hm' hm hemb; subst heq
        change ω ∈ shiftedRaw N stepFn m' ⁻¹' sets m'
        rw [hpre m' hm']
        exact hmem
    have hset_im : ∀ m ∈ S_act,
        (⋃ (m' ∈ S_act) (_ : emb m' = emb m), pullSet m') = pullSet m := by
      intro m hm; ext b; simp only [Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨m', hm', heq, hb⟩ ↦ ?_, fun hb ↦ ⟨m, hm, rfl, hb⟩⟩
      have := hinj hm' hm heq; subst this; exact hb
    have hpi_eq := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi (S_act.image emb)
      (sets := fun j ↦ ⋃ (m ∈ S_act) (_ : emb m = j), pullSet m)
      (fun _ _ ↦ MeasurableSet.of_discrete)
    rw [hinter_act, hpi_eq, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [hset_im m hm, hpre m hm]

private lemma integral_shiftedRaw_succ {N : ℕ} (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ∫ ω, shiftedRaw N stepFn (t + 1) ω ∂(Measure.pi μ) =
      if ht : t < N then ∫ b, stepFn ⟨t, ht⟩ b ∂(μ ⟨t + 1, by omega⟩) else 0 := by
  by_cases ht : t < N
  · simp only [ht, ↓reduceDIte]
    have hmp := MeasureTheory.measurePreserving_eval μ ⟨t + 1, by omega⟩
    have hev : Measurable (Function.eval ⟨t + 1, by omega⟩ : (Fin (N + 1) → Bool) → Bool) :=
      measurable_pi_apply _
    have heq : shiftedRaw N stepFn (t + 1) = stepFn ⟨t, ht⟩ ∘ Function.eval ⟨t + 1, by omega⟩ :=
      funext fun ω ↦ by simp [shiftedRaw, ht]
    rw [heq]
    change ∫ ω, stepFn ⟨t, ht⟩ (Function.eval ⟨t + 1, by omega⟩ ω) ∂(Measure.pi μ) = _
    rw [← MeasureTheory.integral_map hev.aemeasurable
      (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable), hmp.map_eq]
  · simp only [ht, ↓reduceDIte]
    have heq : shiftedRaw N stepFn (t + 1) = fun _ ↦ 0 := funext fun ω ↦ by simp [shiftedRaw, ht]
    rw [heq, integral_zero]

private lemma integral_norm_sq_shiftedRaw_succ {N : ℕ} (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ∫ ω, ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2 ∂(Measure.pi μ) =
      if ht : t < N then ∫ b, ‖stepFn ⟨t, ht⟩ b‖ ^ 2 ∂(μ ⟨t + 1, by omega⟩) else 0 := by
  by_cases ht : t < N
  · simp only [ht, ↓reduceDIte]
    let idx : Fin (N + 1) := ⟨t + 1, by omega⟩
    let fn : Bool → ℝ := fun b ↦ ‖stepFn ⟨t, ht⟩ b‖ ^ 2
    have hmp := MeasureTheory.measurePreserving_eval μ idx
    have hev : Measurable (Function.eval idx : (Fin (N + 1) → Bool) → Bool) :=
      measurable_pi_apply idx
    have hmeas_fn : AEStronglyMeasurable fn (Measure.map (Function.eval idx) (Measure.pi μ)) := by
      rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable
    have hmap := (MeasureTheory.integral_map (μ := Measure.pi μ) (f := fn)
      hev.aemeasurable hmeas_fn).symm
    rw [hmp.map_eq] at hmap
    refine Eq.trans ?_ hmap
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [fn, Function.eval, idx]
    rw [shiftedRaw]; simp only [ht, ↓reduceDIte]
  · simp only [ht, ↓reduceDIte]
    have heq : (fun ω ↦ ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2) = fun _ ↦ 0 := funext fun ω ↦ by
      have h0 : shiftedRaw N stepFn (t + 1) ω = 0 := by simp [shiftedRaw, ht]
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [heq, integral_zero]

private noncomputable def shiftedState (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    ℕ → (Fin (N + 1) → Bool) → AdamState (Fin 1)
  | 0, _ => AdamState.init x₀.ofLp
  | t + 1, ω =>
      let st := shiftedState cfg x₀ N stepFn t ω
      adamUncorrectedStep cfg st (WithLp.toLp 2 st.params + shiftedRaw N stepFn (t + 1) ω)

private noncomputable def shiftedGrad (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (ω : Fin (N + 1) → Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params + shiftedRaw N stepFn (t + 1) ω

private lemma adamStateSeq_shifted (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (ω : Fin (N + 1) → Bool) :
    adamStateSeq cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω =
      shiftedState cfg x₀ N stepFn t ω := by
  induction t with
  | zero => rfl
  | succ k ih => rw [adamStateSeq_succ, ih]; rfl

private lemma shiftedGrad_eq (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (ω : Fin (N + 1) → Bool) :
    shiftedGrad cfg x₀ N stepFn t ω =
      adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω + shiftedRaw N stepFn (t + 1) ω := by
  rw [adamIterate_def, adamStateSeq_shifted]; rfl

private lemma stronglyMeasurable_shiftedRaw_filtration (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (m : ℕ) :
    StronglyMeasurable[shiftedFiltration N stepFn m] (shiftedRaw N stepFn m) := by
  have hm : Measurable[shiftedFiltration N stepFn m] (shiftedRaw N stepFn m) := by
    rw [shiftedFiltration, Filtration.natural_eq_comap]
    have heval : Measurable (fun f : Set.Iic m → EuclideanSpace ℝ (Fin 1) ↦
        f ⟨m, Set.mem_Iic.mpr le_rfl⟩) := measurable_pi_apply _
    exact heval.comp (comap_measurable (fun ω (j : Set.Iic m) ↦ shiftedRaw N stepFn j.1 ω))
  exact hm.stronglyMeasurable

private lemma stronglyMeasurable_shiftedState (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) : ∀ t : ℕ,
    StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).params 0) ∧
    StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).firstMoment 0) ∧
    StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).secondMoment 0) := by
  intro t; induction t with
  | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ k ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    have hp' := hp.mono ((shiftedFiltration N stepFn).mono k.le_succ)
    have hm' := hm.mono ((shiftedFiltration N stepFn).mono k.le_succ)
    have hv' := hv.mono ((shiftedFiltration N stepFn).mono k.le_succ)
    have hξ : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedRaw N stepFn (k + 1) ω).ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_shiftedRaw_filtration N stepFn (k + 1))
    have hg0 : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn k ω).params 0 +
          (shiftedRaw N stepFn (k + 1) ω).ofLp 0) := hp'.add hξ
    have hm_next : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn (k + 1) ω).firstMoment 0) :=
      (hm'.const_mul cfg.beta1).add (hg0.const_mul (1 - cfg.beta1))
    have hv_next : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn (k + 1) ω).secondMoment 0) :=
      (hv'.const_mul cfg.beta2).add ((hg0.pow 2).const_mul (1 - cfg.beta2))
    have hp_next : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn (k + 1) ω).params 0) :=
      hp'.sub ((hm_next.div ((Real.continuous_sqrt.comp_stronglyMeasurable hv_next).add_const
        cfg.eps)).const_mul cfg.lr)
    exact ⟨hp_next, hm_next, hv_next⟩

private lemma isStochasticGradient_shifted (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (μ : Fin (N + 1) → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (hmean : ∀ i : Fin N, ∫ b, stepFn i b ∂(μ ⟨i.1 + 1, by omega⟩) = 0) :
    let ms : MeasureSpace (Fin (N + 1) → Bool) := ⟨Measure.pi μ⟩
    @IsStochasticGradient 1 (Fin (N + 1) → Bool) ms
      (fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
      (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn))
      (shiftedGrad cfg x₀ N stepFn)
      (shiftedFiltration N stepFn) := by
  let ms : MeasureSpace (Fin (N + 1) → Bool) := ⟨Measure.pi μ⟩
  let _ : MeasureSpace (Fin (N + 1) → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin (N + 1) → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi μ); infer_instance
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  have hp_lp_of : ∀ (t : ℕ) (m : MeasurableSpace (Fin (N + 1) → Bool)),
      StronglyMeasurable[m] (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).params 0) →
      StronglyMeasurable[m]
        (fun ω ↦ (WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params :
          EuclideanSpace ℝ (Fin 1))) := fun t m hp0 ↦ by
    have heq : (fun ω ↦ (WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params :
          EuclideanSpace ℝ (Fin 1))) =
        fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).params 0 •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext ω i; fin_cases i; simp [smul_eq_mul]
    rw [heq]; exact hp0.smul_const _
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[shiftedFiltration N stepFn (t + 1)]
      (shiftedGrad cfg x₀ N stepFn t) := fun t ↦ by
    have hp := (stronglyMeasurable_shiftedState cfg x₀ N stepFn t).1.mono
      ((shiftedFiltration N stepFn).mono t.le_succ)
    exact (hp_lp_of t _ hp).add (stronglyMeasurable_shiftedRaw_filtration N stepFn (t + 1))
  refine ⟨stronglyAdapted_adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn)
      (shiftedFiltration N stepFn) hsg_meas, hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
  have hgx_sm : StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ gradient F (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)) := by
    have heq : (fun ω ↦ gradient F (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)) =
        fun ω ↦ WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params :=
      funext fun ω ↦ by rw [gradient_half_norm_sq_fin1, adamIterate_def, adamStateSeq_shifted]
    rw [heq]; exact hp_lp_of t _ (stronglyMeasurable_shiftedState cfg x₀ N stepFn t).1
  have heq_g : shiftedGrad cfg x₀ N stepFn t =
      (fun ω ↦ gradient F (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)) +
        shiftedRaw N stepFn (t + 1) := by
    ext ω i; rw [Pi.add_apply, gradient_half_norm_sq_fin1, shiftedGrad_eq]
  rw [heq_g]
  refine (condExp_add (μ := Measure.pi μ) Integrable.of_finite Integrable.of_finite
    (shiftedFiltration N stepFn t)).trans ?_
  have h1 := condExp_of_stronglyMeasurable (μ := Measure.pi μ) ((shiftedFiltration N stepFn).le t)
    hgx_sm Integrable.of_finite
  have h2_raw := (iIndepFun_shiftedRaw N μ stepFn).condExp_natural_ae_eq_of_lt
    (stronglyMeasurable_shiftedRaw N stepFn) (Nat.lt_succ_self t)
  have hint0 : ∫ ω, shiftedRaw N stepFn (t + 1) ω ∂(Measure.pi μ) = 0 := by
    rw [integral_shiftedRaw_succ]
    split_ifs with ht
    · exact hmean ⟨t, ht⟩
    · rfl
  rw [hint0] at h2_raw
  filter_upwards [h2_raw] with ω hω
  change (Measure.pi μ)[shiftedRaw N stepFn (t + 1) | (shiftedFiltration N stepFn) t] ω = 0 at hω
  rw [Pi.add_apply, h1, hω, add_zero]

end SharedInfrastructure

/-! ### Counterexample 1: Pathwise vs. Expected Condition 1 in Eq. (S.15) -/

section CexCondition1

private noncomputable def cexCond1Measures : Fin 3 → Measure Bool
  | 0 => biasedBoolMeasure (2⁻¹) (2⁻¹)
  | 1 => biasedBoolMeasure (1023 / 1024) (1 / 1024)
  | 2 => biasedBoolMeasure (2⁻¹) (2⁻¹)

private lemma isProbabilityMeasure_cexCond1Measures (i : Fin 3) :
    IsProbabilityMeasure (cexCond1Measures i) := by
  fin_cases i
  · exact isProbabilityMeasure_biasedBoolMeasure ENNReal.inv_two_add_inv_two
  · refine isProbabilityMeasure_biasedBoolMeasure ?_
    rw [← ENNReal.add_div, show (1023 : ℝ≥0∞) + 1 = 1024 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  · exact isProbabilityMeasure_biasedBoolMeasure ENNReal.inv_two_add_inv_two

private noncomputable def cexCond1StepFn : Fin 2 → Bool → EuclideanSpace ℝ (Fin 1)
  | 0, b => if b then nccVec (1023 / 1024) else nccVec (-(1 / 1024))
  | 1, b => if b then nccVec 900 else nccVec (-900)

private noncomputable def cexCond1Cfg : AdamParams where
  lr := 1000
  beta1 := 0
  beta2 := 19 / 100
  eps := 1 / 10

private lemma cexCond1RatioBound_eq : adamRatioBound cexCond1Cfg = 10 / 9 := by
  rw [adamRatioBound_apply]
  have h1 : 1 - cexCond1Cfg.beta2 = (9 / 10 : ℝ) ^ 2 := by norm_num [cexCond1Cfg]
  have h2 : 1 - cexCond1Cfg.beta1 ^ 2 / cexCond1Cfg.beta2 = 1 := by norm_num [cexCond1Cfg]
  rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_one]
  norm_num [cexCond1Cfg]

/-- **Counterexample to Pathwise Condition 1 in Appendix B.3, Eq. (S.15)**
(`README.md#formalization-notes` §2):
replacing `HasExpectedGradNormRatioBound` by literal pathwise Condition 1
(`HasPathwiseGradNormRatioBound`, Section 2.3, line 342) violates the average momentum tracking
bound Eq. (S.15) (`momentum_error_avg_le`) on `EuclideanSpace ℝ (Fin 1)` at `T = 2`. -/
theorem not_momentum_error_avg_le_of_pathwise_condition1 :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (L₀ L₁ q σ₀ σ₁ p C₀ : ℝ) (F : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Ω ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖
              ∂(@volume Ω ms) ≤
          ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
            Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
            C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms)) +
            (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt (1 : ℕ) *
              effectiveSmoothness L₀ L₁ q) / (1 - cfg.beta1) +
            (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt (1 : ℕ) * q * L₁) /
              (1 - cfg.beta1) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms))) := by
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (cexCond1Measures i) :=
    isProbabilityMeasure_cexCond1Measures
  let ms : MeasureSpace (Fin 3 → Bool) := ⟨Measure.pi cexCond1Measures⟩
  let _ : MeasureSpace (Fin 3 → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin 3 → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi cexCond1Measures); infer_instance
  let x₀ : EuclideanSpace ℝ (Fin 1) := nccVec (1 / 1024)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  let g : ℕ → (Fin 3 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    shiftedGrad cexCond1Cfg x₀ 2 cexCond1StepFn
  let ℱ := shiftedFiltration 2 cexCond1StepFn
  have hmean : ∀ i : Fin 2,
      ∫ b, cexCond1StepFn i b ∂(cexCond1Measures ⟨i.1 + 1, by omega⟩) = 0 := by
    intro i; fin_cases i
    · change ∫ b, cexCond1StepFn 0 b ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) = 0
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      ext j; fin_cases j
      simp only [cexCond1StepFn, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, nccVec_apply, PiLp.zero_apply, ENNReal.toReal_div]
      norm_num
    · change ∫ b, cexCond1StepFn 1 b ∂(biasedBoolMeasure (2⁻¹) (2⁻¹)) = 0
      rw [integral_biasedBoolMeasure (by simp) (by simp)]
      ext j; fin_cases j
      simp only [cexCond1StepFn, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, nccVec_apply, PiLp.zero_apply, ENNReal.toReal_inv]
      norm_num
  have hsg := isStochasticGradient_shifted cexCond1Cfg x₀ 2 cexCond1Measures cexCond1StepFn hmean
  have hx1_eval : ∀ ω : Fin 3 → Bool,
      adamIterate cexCond1Cfg x₀ g 1 ω =
        if ω 1 then nccVec (-1023999 / 1024) else nccVec (1 / 1024) := fun ω ↦ by
    ext j; rw [Subsingleton.elim j 0]
    have hs := adamIterate_sub_eq cexCond1Cfg x₀ g 0 ω 0
    rw [adamIterate_zero] at hs
    have hg0 : (g 0 ω).ofLp 0 = if ω 1 then 1 else 0 := by
      dsimp only [g]; rw [shiftedGrad_eq, PiLp.add_apply, adamIterate_zero]
      change (x₀).ofLp 0 + (shiftedRaw 2 cexCond1StepFn 1 ω).ofLp 0 = _
      simp only [x₀, shiftedRaw, Nat.zero_lt_two, ↓reduceDIte, cexCond1StepFn, nccVec_apply]
      cases hb : ω 1 <;> simp [hb]; norm_num
    have hu0 : adamIterateRatio cexCond1Cfg x₀ g 0 ω 0 = if ω 1 then 1 else 0 := by
      rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
        PiLp.smul_apply, smul_eq_mul, hg0]
      cases ω 1
      · norm_num [cexCond1Cfg]
      · simp only [↓reduceIte]
        rw [show (1 - cexCond1Cfg.beta2) * (1 : ℝ) ^ 2 = (9 / 10 : ℝ) ^ 2 by
          norm_num [cexCond1Cfg], Real.sqrt_sq (by norm_num)]
        norm_num [cexCond1Cfg]
    have hmsgn : Real.sign (((1 - cexCond1Cfg.beta1) • g 0 ω) 0) = if ω 1 then 1 else 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, hg0]
      cases ω 1
      · simp
      · simp only [↓reduceIte]; exact Real.sign_of_pos (by norm_num [cexCond1Cfg])
    rw [adamFirstMoment_zero, hu0, hmsgn] at hs
    have hlr : cexCond1Cfg.lr = 1000 := rfl
    have hx00 : x₀ 0 = 1 / 1024 := rfl
    rw [hlr, hx00] at hs
    change adamIterate cexCond1Cfg x₀ g 1 ω 0 - 1 / 1024 = _ at hs
    change adamIterate cexCond1Cfg x₀ g 1 ω 0 = _
    cases hω1 : ω 1
    · rw [hω1] at hs; simp only [Bool.false_eq_true, ↓reduceIte, nccVec_apply] at hs ⊢; linarith
    · rw [hω1] at hs; simp only [↓reduceIte, nccVec_apply] at hs ⊢; linarith
  have hint_x1_sq : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2 ∂ℙ =
      (1023 / 1024 : ℝ) * (1 / 1024) ^ 2 + (1 / 1024 : ℝ) * (1023999 / 1024) ^ 2 := by
    let stepSq : Bool → ℝ := fun b ↦
      ‖if b then nccVec (-1023999 / 1024) else nccVec (1 / 1024)‖ ^ 2
    have hmp := MeasureTheory.measurePreserving_eval cexCond1Measures 1
    have hev : Measurable (Function.eval (1 : Fin 3) : (Fin 3 → Bool) → Bool) :=
      measurable_pi_apply 1
    have heq : (fun ω ↦ ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2) =
        stepSq ∘ Function.eval 1 := funext fun ω ↦ by
      simp only [Function.comp_apply, F, gradient_half_norm_sq_fin1, hx1_eval, stepSq]
    rw [heq]
    change ∫ ω, stepSq (Function.eval 1 ω) ∂(Measure.pi cexCond1Measures) = _
    rw [← MeasureTheory.integral_map hev.aemeasurable
      (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable), hmp.map_eq]
    change ∫ b, stepSq b ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) = _
    rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.div_ne_top (by simp) (by norm_num))]
    simp only [stepSq, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec, smul_eq_mul,
      ENNReal.toReal_div]
    norm_num
  have hint_x1_norm : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ∂ℙ =
      (1023 / 1024 : ℝ) * (1 / 1024) + (1 / 1024 : ℝ) * (1023999 / 1024) := by
    let stepN : Bool → ℝ := fun b ↦ ‖if b then nccVec (-1023999 / 1024) else nccVec (1 / 1024)‖
    have hmp := MeasureTheory.measurePreserving_eval cexCond1Measures 1
    have hev : Measurable (Function.eval (1 : Fin 3) : (Fin 3 → Bool) → Bool) :=
      measurable_pi_apply 1
    have heq : (fun ω ↦ ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖) =
        stepN ∘ Function.eval 1 := funext fun ω ↦ by
      simp only [Function.comp_apply, F, gradient_half_norm_sq_fin1, hx1_eval, stepN]
    rw [heq]
    change ∫ ω, stepN (Function.eval 1 ω) ∂(Measure.pi cexCond1Measures) = _
    rw [← MeasureTheory.integral_map hev.aemeasurable
      (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable), hmp.map_eq]
    change ∫ b, stepN b ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) = _
    rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.div_ne_top (by simp) (by norm_num))]
    simp only [stepN, Bool.false_eq_true, ↓reduceIte, norm_nccVec, smul_eq_mul,
      ENNReal.toReal_div]
    norm_num
  have hF_pos : IsGeneralizedPowerSmooth 1 (1 / 1000000) 1 F := by
    refine ⟨zero_le_one, by norm_num, zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
    · have heq : F = fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * inner ℝ y y :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
    · have hnn : 0 ≤ (1 / 1000000 : ℝ) * ‖gradient F x‖ ^ (1 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [gradient_half_norm_sq_fin1 x] at hnn
      rw [gradient_half_norm_sq_fin1 y, gradient_half_norm_sq_fin1 x, norm_sub_rev]
      calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
        _ ≤ (1 + (1 / 1000000 : ℝ) * ‖x‖ ^ (1 : ℝ)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)
  have hpaff : HasPAffineVariance (1 / 1000) 32 2 F (adamIterate cexCond1Cfg x₀ g) g := by
    refine ⟨by norm_num, by norm_num, zero_le_two, le_refl 2, fun t ↦ ?_⟩
    have hdiff_eq : (fun ω ↦ ‖g t ω - gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2) =
        fun ω ↦ ‖shiftedRaw 2 cexCond1StepFn (t + 1) ω‖ ^ 2 := funext fun ω ↦ by
      rw [gradient_half_norm_sq_fin1]; dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
    rw [hdiff_eq]
    change ∫ ω, ‖shiftedRaw 2 cexCond1StepFn (t + 1) ω‖ ^ 2 ∂(Measure.pi cexCond1Measures) ≤ _
    rw [integral_norm_sq_shiftedRaw_succ]
    simp_rw [Real.rpow_two]
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.zero_lt_two, ↓reduceDIte]
      change ∫ b, ‖cexCond1StepFn 0 b‖ ^ 2 ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) ≤ _
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      have hx0_sq : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ^ 2 ∂ℙ =
          (1 / 1024 : ℝ) ^ 2 := by
        have hpt0 : ∀ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ^ 2 =
            (1 / 1024 : ℝ) ^ 2 := fun ω ↦ by
          rw [adamIterate_zero, gradient_half_norm_sq_fin1, norm_sq_nccVec]
        simp_rw [hpt0]
        rw [integral_const, probReal_univ, one_smul]
      rw [hx0_sq]
      simp only [cexCond1StepFn, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec, smul_eq_mul,
        ENNReal.toReal_div]
      norm_num
    · by_cases ht1 : t = 1
      · subst ht1; simp only [Nat.one_lt_two, ↓reduceDIte]
        change ∫ b, ‖cexCond1StepFn 1 b‖ ^ 2 ∂(biasedBoolMeasure (2⁻¹) (2⁻¹)) ≤ _
        rw [integral_biasedBoolMeasure (by simp) (by simp), hint_x1_sq]
        simp only [cexCond1StepFn, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec, smul_eq_mul,
          ENNReal.toReal_inv]
        norm_num
      · have hnot : ¬ t < 2 := by omega
        simp only [hnot, ↓reduceDIte]
        have hnn : 0 ≤ ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ :=
          integral_nonneg fun _ ↦ sq_nonneg _
        positivity
  have hC0_path : HasPathwiseGradNormRatioBound 2 2 F (adamIterate cexCond1Cfg x₀ g) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    set a₀ := ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖
    set a₁ := ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖
    have ha₀ : 0 ≤ a₀ := norm_nonneg _
    have ha₁ : 0 ≤ a₁ := norm_nonneg _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [show (2 : ℝ) * (a₀ + a₁) / 2 = a₀ + a₁ by ring, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (a₀ - a₁)]
  refine ⟨Fin 3 → Bool, ms, ℱ, cexCond1Cfg, x₀, g, 1, 1 / 1000000, 1, 1 / 1000, 32, 2, 2, F, 2,
    inferInstance, by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, le_rfl,
    fun z ↦ by dsimp [F]; positivity,
    hF_pos, hsg, hpaff, hC0_path, by norm_num,
    fun hcontra ↦ ?_⟩
  have hm1_err : ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g 1 ω -
      gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ∂ℙ = 900 := by
    have hpt : ∀ ω, ‖adamFirstMoment cexCond1Cfg x₀ g 1 ω -
        gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ = 900 := fun ω ↦ by
      have hm1 : adamFirstMoment cexCond1Cfg x₀ g 1 ω = g 1 ω := by
        rw [adamFirstMoment_succ]
        have hb1 : cexCond1Cfg.beta1 = 0 := rfl
        rw [hb1, zero_smul, sub_zero, one_smul, zero_add]
      rw [hm1, gradient_half_norm_sq_fin1]
      dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
      simp only [shiftedRaw, Nat.one_lt_two, ↓reduceDIte, cexCond1StepFn]
      cases hb : ω 2 <;> simp [hb, norm_nccVec]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  have hm0_nn : 0 ≤ ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g 0 ω -
      gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ∂ℙ := integral_nonneg fun _ ↦ norm_nonneg _
  have hlhs_ge : 450 ≤ ((1 : ℝ) / (2 : ℕ)) * ∑ t ∈ Finset.range 2,
      ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g t ω -
        gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hm1_err]
    push_cast; linarith
  have hx0_norm : ‖gradient F x₀‖ = 1 / 1024 := by
    rw [gradient_half_norm_sq_fin1, norm_nccVec]; norm_num
  have hint_x0_norm : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ∂ℙ = 1 / 1024 := by
    simp_rw [adamIterate_zero, hx0_norm]
    rw [integral_const, probReal_univ, one_smul]
  have hsum_norm : ∑ t ∈ Finset.range 2,
      ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ =
      (1 / 1024 : ℝ) + ((1023 / 1024 : ℝ) * (1 / 1024) + (1 / 1024 : ℝ) * (1023999 / 1024)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hint_x0_norm, hint_x1_norm]
  have hShat0 : effectiveNoise (1 / 1000) 32 2 = 1 / 1000 := by
    rw [effectiveNoise_apply]; norm_num
  have hb1_zero : cexCond1Cfg.beta1 = 0 := rfl
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hsum_norm, hx0_norm, hShat0, hb1_zero] at hcontra
  change ((1 : ℝ) / (2 : ℕ)) * ∑ t ∈ Finset.range 2,
      ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g t ω -
        gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ ≤ _ at hcontra
  push_cast at hcontra
  simp only [sub_zero, mul_one, zero_mul, zero_div, add_zero] at hcontra
  have hrhs_le : (1 / 1024 : ℝ) / 2 + Real.sqrt 1 * (1 / 1000) +
      2 * 32 * Real.sqrt 2 * (1 / 2 * (1 / 1024 + (1023 / 1024 * (1 / 1024) +
        1 / 1024 * (1023999 / 1024)))) ≤ 130 := by
    rw [Real.sqrt_one]
    nlinarith [hsqrt2_le]
  linarith

private noncomputable def cexCond1StepFnNoiseless : Fin 2 → Bool → EuclideanSpace ℝ (Fin 1)
  | 0, b => if b then nccVec (1023 / 1024) else nccVec (-(1 / 1024))
  | 1, _ => 0

/-- **Direct counterexample to Appendix B.3, Eq. (943) → Eq. (944) step `(x)`**
(`README.md#formalization-notes` §2):
pathwise Condition 1 (`HasPathwiseGradNormRatioBound`) does not imply expected Condition 1
(`HasExpectedGradNormRatioBound`), even along a `2`-step stochastic Adam trajectory on
`EuclideanSpace ℝ (Fin 1)` that is noiseless for all `t ≥ 1` (noisy only at deterministic `x₀`)
and satisfies both bounded variance (`HasBoundedVariance`) and `p`-affine variance
(`HasPAffineVariance`). -/
theorem not_hasExpectedGradNormRatioBound_of_pathwise :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (L₀ L₁ q σ₀ σ₁ p C₀ : ℝ) (F : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Ω ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      (∀ t ≥ 1, ∀ ω : Ω, g t ω = gradient F (adamIterate cfg x₀ g t ω)) ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ¬ HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) := by
  let _ : ∀ i : Fin 3, IsProbabilityMeasure (cexCond1Measures i) :=
    isProbabilityMeasure_cexCond1Measures
  let ms : MeasureSpace (Fin 3 → Bool) := ⟨Measure.pi cexCond1Measures⟩
  let _ : MeasureSpace (Fin 3 → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin 3 → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi cexCond1Measures); infer_instance
  let x₀ : EuclideanSpace ℝ (Fin 1) := nccVec (1 / 1024)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  let g : ℕ → (Fin 3 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    shiftedGrad cexCond1Cfg x₀ 2 cexCond1StepFnNoiseless
  let ℱ := shiftedFiltration 2 cexCond1StepFnNoiseless
  have hmean : ∀ i : Fin 2,
      ∫ b, cexCond1StepFnNoiseless i b ∂(cexCond1Measures ⟨i.1 + 1, by omega⟩) = 0 := by
    intro i; fin_cases i
    · change ∫ b, cexCond1StepFnNoiseless 0 b ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) = 0
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      ext j; fin_cases j
      simp only [cexCond1StepFnNoiseless, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, nccVec_apply, PiLp.zero_apply, ENNReal.toReal_div]
      norm_num
    · simp [cexCond1StepFnNoiseless]
  have hsg := isStochasticGradient_shifted cexCond1Cfg x₀ 2 cexCond1Measures
    cexCond1StepFnNoiseless hmean
  have hnoiseless : ∀ t ≥ 1, ∀ ω : Fin 3 → Bool,
      g t ω = gradient F (adamIterate cexCond1Cfg x₀ g t ω) := by
    intro t ht ω
    rw [gradient_half_norm_sq_fin1]
    dsimp only [g]
    rw [shiftedGrad_eq]
    have hraw0 : shiftedRaw 2 cexCond1StepFnNoiseless (t + 1) ω = 0 := by
      dsimp only [shiftedRaw]
      split_ifs with hlt
      · have ht1 : t = 1 := by omega
        subst ht1; rfl
      · rfl
    rw [hraw0, add_zero]
  have hx1_eval : ∀ ω : Fin 3 → Bool,
      adamIterate cexCond1Cfg x₀ g 1 ω =
        if ω 1 then nccVec (-1023999 / 1024) else nccVec (1 / 1024) := fun ω ↦ by
    ext j; rw [Subsingleton.elim j 0]
    have hs := adamIterate_sub_eq cexCond1Cfg x₀ g 0 ω 0
    rw [adamIterate_zero] at hs
    have hg0 : (g 0 ω).ofLp 0 = if ω 1 then 1 else 0 := by
      dsimp only [g]; rw [shiftedGrad_eq, PiLp.add_apply, adamIterate_zero]
      change (x₀).ofLp 0 + (shiftedRaw 2 cexCond1StepFnNoiseless 1 ω).ofLp 0 = _
      simp only [x₀, shiftedRaw, Nat.zero_lt_two, ↓reduceDIte, cexCond1StepFnNoiseless,
        nccVec_apply]
      cases hb : ω 1 <;> simp [hb]; norm_num
    have hu0 : adamIterateRatio cexCond1Cfg x₀ g 0 ω 0 = if ω 1 then 1 else 0 := by
      rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
        PiLp.smul_apply, smul_eq_mul, hg0]
      cases ω 1
      · norm_num [cexCond1Cfg]
      · simp only [↓reduceIte]
        rw [show (1 - cexCond1Cfg.beta2) * (1 : ℝ) ^ 2 = (9 / 10 : ℝ) ^ 2 by
          norm_num [cexCond1Cfg], Real.sqrt_sq (by norm_num)]
        norm_num [cexCond1Cfg]
    have hmsgn : Real.sign (((1 - cexCond1Cfg.beta1) • g 0 ω) 0) = if ω 1 then 1 else 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul, hg0]
      cases ω 1
      · simp
      · simp only [↓reduceIte]; exact Real.sign_of_pos (by norm_num [cexCond1Cfg])
    rw [adamFirstMoment_zero, hu0, hmsgn] at hs
    have hlr : cexCond1Cfg.lr = 1000 := rfl
    have hx00 : x₀ 0 = 1 / 1024 := rfl
    rw [hlr, hx00] at hs
    change adamIterate cexCond1Cfg x₀ g 1 ω 0 - 1 / 1024 = _ at hs
    change adamIterate cexCond1Cfg x₀ g 1 ω 0 = _
    cases hω1 : ω 1
    · rw [hω1] at hs; simp only [Bool.false_eq_true, ↓reduceIte, nccVec_apply] at hs ⊢; linarith
    · rw [hω1] at hs; simp only [↓reduceIte, nccVec_apply] at hs ⊢; linarith
  have hint_x1_sq : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2 ∂ℙ =
      (1023 / 1024 : ℝ) * (1 / 1024) ^ 2 + (1 / 1024 : ℝ) * (1023999 / 1024) ^ 2 := by
    let stepSq : Bool → ℝ := fun b ↦
      ‖if b then nccVec (-1023999 / 1024) else nccVec (1 / 1024)‖ ^ 2
    have hmp := MeasureTheory.measurePreserving_eval cexCond1Measures 1
    have hev : Measurable (Function.eval (1 : Fin 3) : (Fin 3 → Bool) → Bool) :=
      measurable_pi_apply 1
    have heq : (fun ω ↦ ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2) =
        stepSq ∘ Function.eval 1 := funext fun ω ↦ by
      simp only [Function.comp_apply, F, gradient_half_norm_sq_fin1, hx1_eval, stepSq]
    rw [heq]
    change ∫ ω, stepSq (Function.eval 1 ω) ∂(Measure.pi cexCond1Measures) = _
    rw [← MeasureTheory.integral_map hev.aemeasurable
      (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable), hmp.map_eq]
    change ∫ b, stepSq b ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) = _
    rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.div_ne_top (by simp) (by norm_num))]
    simp only [stepSq, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec, smul_eq_mul,
      ENNReal.toReal_div]
    norm_num
  have hint_x1_norm : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ∂ℙ =
      (1023 / 1024 : ℝ) * (1 / 1024) + (1 / 1024 : ℝ) * (1023999 / 1024) := by
    let stepN : Bool → ℝ := fun b ↦ ‖if b then nccVec (-1023999 / 1024) else nccVec (1 / 1024)‖
    have hmp := MeasureTheory.measurePreserving_eval cexCond1Measures 1
    have hev : Measurable (Function.eval (1 : Fin 3) : (Fin 3 → Bool) → Bool) :=
      measurable_pi_apply 1
    have heq : (fun ω ↦ ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖) =
        stepN ∘ Function.eval 1 := funext fun ω ↦ by
      simp only [Function.comp_apply, F, gradient_half_norm_sq_fin1, hx1_eval, stepN]
    rw [heq]
    change ∫ ω, stepN (Function.eval 1 ω) ∂(Measure.pi cexCond1Measures) = _
    rw [← MeasureTheory.integral_map hev.aemeasurable
      (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable), hmp.map_eq]
    change ∫ b, stepN b ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) = _
    rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.div_ne_top (by simp) (by norm_num))]
    simp only [stepN, Bool.false_eq_true, ↓reduceIte, norm_nccVec, smul_eq_mul,
      ENNReal.toReal_div]
    norm_num
  have hF_pos : IsGeneralizedPowerSmooth 1 (1 / 1000000) 1 F := by
    refine ⟨zero_le_one, by norm_num, zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
    · have heq : F = fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * inner ℝ y y :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
    · have hnn : 0 ≤ (1 / 1000000 : ℝ) * ‖gradient F x‖ ^ (1 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [gradient_half_norm_sq_fin1 x] at hnn
      rw [gradient_half_norm_sq_fin1 y, gradient_half_norm_sq_fin1 x, norm_sub_rev]
      calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
        _ ≤ (1 + (1 / 1000000 : ℝ) * ‖x‖ ^ (1 : ℝ)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)
  have hbv : HasBoundedVariance (1 / 30) F (adamIterate cexCond1Cfg x₀ g) g := by
    refine ⟨by norm_num, fun t ↦ ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      have hdiff_eq : (fun ω ↦ ‖g 0 ω - gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ^ 2) =
          fun ω ↦ ‖shiftedRaw 2 cexCond1StepFnNoiseless 1 ω‖ ^ 2 := funext fun ω ↦ by
        rw [gradient_half_norm_sq_fin1]; dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
      rw [hdiff_eq]
      change ∫ ω, ‖shiftedRaw 2 cexCond1StepFnNoiseless 1 ω‖ ^ 2 ∂(Measure.pi cexCond1Measures) ≤ _
      rw [integral_norm_sq_shiftedRaw_succ]
      simp only [Nat.zero_lt_two, ↓reduceDIte]
      change ∫ b, ‖cexCond1StepFnNoiseless 0 b‖ ^ 2
        ∂(biasedBoolMeasure (1023 / 1024) (1 / 1024)) ≤ _
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      simp only [cexCond1StepFnNoiseless, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec,
        smul_eq_mul, ENNReal.toReal_div]
      norm_num
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hzero : (fun ω ↦ ‖g t ω - gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2) =
          fun _ ↦ 0 := funext fun ω ↦ by
        rw [hnoiseless t ht1 ω, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [hzero, integral_zero]
      positivity
  have hpaff : HasPAffineVariance (1 / 30) (1 / 1000) 2 F (adamIterate cexCond1Cfg x₀ g) g := by
    refine ⟨by norm_num, by norm_num, zero_le_two, le_refl 2, fun t ↦ ?_⟩
    have hnn : 0 ≤ (1 / 1000 : ℝ) ^ 2 *
        ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ (2 : ℝ) ∂ℙ :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    exact (hbv.integral_sq_le t).trans (le_add_of_nonneg_right hnn)
  have hC0_path : HasPathwiseGradNormRatioBound 2 2 F (adamIterate cexCond1Cfg x₀ g) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    set a₀ := ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖
    set a₁ := ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖
    have ha₀ : 0 ≤ a₀ := norm_nonneg _
    have ha₁ : 0 ≤ a₁ := norm_nonneg _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    rw [show (2 : ℝ) * (a₀ + a₁) / 2 = a₀ + a₁ by ring, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (a₀ - a₁)]
  refine ⟨Fin 3 → Bool, ms, ℱ, cexCond1Cfg, x₀, g, 1, 1 / 1000000, 1, 1 / 30, 1 / 1000, 2, 2, F, 2,
    inferInstance, by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, le_rfl,
    fun z ↦ by dsimp [F]; positivity,
    hF_pos, hsg, hnoiseless, hbv, hpaff, hC0_path, by norm_num,
    fun hcontra ↦ ?_⟩
  have hbd := hcontra.bound
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    at hbd
  have hx0_sq : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ^ 2 ∂ℙ =
      (1 / 1024 : ℝ) ^ 2 := by
    have hpt0 : ∀ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ^ 2 = (1 / 1024 : ℝ) ^ 2 :=
      fun ω ↦ by rw [adamIterate_zero, gradient_half_norm_sq_fin1, norm_sq_nccVec]
    simp_rw [hpt0]
    rw [integral_const, probReal_univ, one_smul]
  have hx0_norm : ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ∂ℙ = 1 / 1024 := by
    have hpt0 : ∀ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ = 1 / 1024 := fun ω ↦ by
      rw [adamIterate_zero, gradient_half_norm_sq_fin1, norm_nccVec]; norm_num
    simp_rw [hpt0]
    rw [integral_const, probReal_univ, one_smul]
  change Real.sqrt ((∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ^ 2 ∂ℙ +
      ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2 ∂ℙ) / (2 : ℕ)) ≤
    2 * (∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 0 ω)‖ ∂ℙ +
      ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ∂ℙ) / (2 : ℕ) at hbd
  rw [hx0_sq, hint_x1_sq, hx0_norm, hint_x1_norm] at hbd
  push_cast at hbd
  have hsq := (Real.sqrt_le_left (by norm_num)).mp hbd
  norm_num at hsq

end CexCondition1

/-! ### Counterexample 2: Omitted `σ₁` in `paperEffectiveNoise` (Theorem 3.1 / Corollary 3.3) -/

section CexEffectiveNoise

private noncomputable def cex1Measures : Fin 11 → Measure Bool :=
  fun _ ↦ biasedBoolMeasure (63 / 64) (1 / 64)

private lemma isProbabilityMeasure_cex1Measures (i : Fin 11) :
    IsProbabilityMeasure (cex1Measures i) := by
  dsimp [cex1Measures]
  refine isProbabilityMeasure_biasedBoolMeasure ?_
  rw [← ENNReal.add_div, show (63 : ℝ≥0∞) + 1 = 64 by norm_num,
    ENNReal.div_self (by norm_num) (by simp)]

private noncomputable def cex1StepFn : Fin 10 → Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ b ↦ if b then nccVec (63 * 11900) else nccVec (-11900)

private noncomputable def cex1Cfg : AdamParams where
  lr := 100
  beta1 := 0
  beta2 := 19 / 100
  eps := 100

private lemma cex1RatioBound_eq : adamRatioBound cex1Cfg = 10 / 9 := by
  rw [adamRatioBound_apply]
  have h1 : 1 - cex1Cfg.beta2 = (9 / 10 : ℝ) ^ 2 := by norm_num [cex1Cfg]
  have h2 : 1 - cex1Cfg.beta1 ^ 2 / cex1Cfg.beta2 = 1 := by norm_num [cex1Cfg]
  rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_one]
  norm_num [cex1Cfg]

/-- **Counterexample to omitted `σ₁` in `paperEffectiveNoise`** (`README.md#formalization-notes` §3,
Theorem 3.1,
Corollary 3.3, and Section 4 Proof Sketch): replacing `effectiveNoise σ₀ σ₁ p`
(`σ₀ + √((2 - p) / 2) * σ₁`, retained in Eq. (564), Eq. (S.15), and Eq. (S.17)) by
`paperEffectiveNoise σ₀ p` (`σ₀ + √((2 - p) / 2)`) violates Theorem 3.1 on a `10`-step stochastic
trajectory on `EuclideanSpace ℝ (Fin 1)` with `p = 0`, `σ₀ = 1/1000`, and `σ₁ = 64 * 11900`. -/
theorem not_adam_convergence_general_paperEffectiveNoise :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (L₀ L₁ q σ₀ σ₁ p C₀ F_star : ℝ) (F : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Ω ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ¬ (((1 : ℝ) / T) *
          ((∑ t ∈ Finset.range T,
              ∫ ω, (∑ j : Fin 1, adamIterateRatio cfg x₀ g t ω j *
                |gradient F (adamIterate cfg x₀ g t ω) j|) ∂(@volume Ω ms)) -
            ((cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * q * L₁) / 2 +
              2 * C₀ * adamRatioBound cfg * Real.sqrt (1 : ℕ) * σ₁ *
                Real.sqrt (p * (1 - cfg.beta1)) +
              (2 * cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * q * L₁) / (1 - cfg.beta1)) *
              ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms)) ≤
        (F x₀ - F_star) / (cfg.lr * T) +
          (2 * adamRatioBound cfg * Real.sqrt (1 : ℕ) * ‖gradient F x₀‖) /
            (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * adamRatioBound cfg * Real.sqrt (1 : ℕ) *
            paperEffectiveNoise σ₀ p +
          (2 * cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * effectiveSmoothness L₀ L₁ q) /
            (1 - cfg.beta1) +
          (cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * effectiveSmoothness L₀ L₁ q) /
            (2 * T)) := by
  let _ : ∀ i : Fin 11, IsProbabilityMeasure (cex1Measures i) := isProbabilityMeasure_cex1Measures
  let ms : MeasureSpace (Fin 11 → Bool) := ⟨Measure.pi cex1Measures⟩
  let _ : MeasureSpace (Fin 11 → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin 11 → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi cex1Measures); infer_instance
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  let g : ℕ → (Fin 11 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    shiftedGrad cex1Cfg x₀ 10 cex1StepFn
  let ℱ := shiftedFiltration 10 cex1StepFn
  have hmean : ∀ i : Fin 10, ∫ b, cex1StepFn i b ∂(cex1Measures ⟨i.1 + 1, by omega⟩) = 0 := by
    intro i
    change ∫ b, cex1StepFn i b ∂(biasedBoolMeasure (63 / 64) (1 / 64)) = 0
    rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.div_ne_top (by simp) (by norm_num))]
    ext j; fin_cases j
    simp only [cex1StepFn, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, nccVec_apply, PiLp.zero_apply, ENNReal.toReal_div]
    norm_num
  have hsg := isStochasticGradient_shifted cex1Cfg x₀ 10 cex1Measures cex1StepFn hmean
  have hF_pos : IsGeneralizedPowerSmooth 1 (1 / 1000000000) 1 F :=
    isGeneralizedPowerSmooth_half_norm_sq_fin1_one (by norm_num)
  have hpaff : HasPAffineVariance (1 / 1000) (64 * 11900) 0 F (adamIterate cex1Cfg x₀ g) g := by
    refine ⟨by norm_num, by norm_num, le_refl 0, zero_le_two, fun t ↦ ?_⟩
    have hdiff_eq : (fun ω ↦ ‖g t ω - gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2) =
        fun ω ↦ ‖shiftedRaw 10 cex1StepFn (t + 1) ω‖ ^ 2 := funext fun ω ↦ by
      rw [gradient_half_norm_sq_fin1]; dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
    rw [hdiff_eq]
    simp_rw [Real.rpow_zero]
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    change ∫ ω, ‖shiftedRaw 10 cex1StepFn (t + 1) ω‖ ^ 2 ∂(Measure.pi cex1Measures) ≤ _
    rw [integral_norm_sq_shiftedRaw_succ]
    split_ifs with ht
    · change ∫ b, ‖cex1StepFn ⟨t, ht⟩ b‖ ^ 2 ∂(biasedBoolMeasure (63 / 64) (1 / 64)) ≤ _
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      simp only [cex1StepFn, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec, smul_eq_mul,
        ENNReal.toReal_div]
      norm_num
    · positivity
  let ω₀ : Fin 11 → Bool := fun _ ↦ false
  have hprob_ω₀ : (4 / 5 : ℝ) ≤ ((ℙ : Measure (Fin 11 → Bool)) {ω₀}).toReal := by
    have hset : ({ω₀} : Set (Fin 11 → Bool)) = Set.univ.pi (fun _ : Fin 11 ↦ {false}) := by
      ext ω; simp [ω₀, funext_iff]
    change (4 / 5 : ℝ) ≤ (Measure.pi cex1Measures {ω₀}).toReal
    rw [hset, Measure.pi_pi]
    have hsingle : ∀ i : Fin 11, cex1Measures i {false} = 63 / 64 := fun i ↦ by
      simp [cex1Measures, biasedBoolMeasure]
    simp_rw [hsingle]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have htr : ((63 / 64 : ℝ≥0∞)).toReal = 63 / 64 := by rw [ENNReal.toReal_div]; norm_num
    rw [htr]; norm_num
  have hupper_x : ∀ t : ℕ, (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 ≤ (1000 / 9 : ℝ) * (t : ℝ) := by
    intro t; induction t with
    | zero => simp [x₀]
    | succ k ih =>
      have hs := adamIterate_sub_norm_le cex1Cfg x₀ g k ω₀ (by norm_num [cex1Cfg])
        (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg])
        (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg])
      rw [cex1RatioBound_eq, Nat.cast_one, Real.sqrt_one, mul_one] at hs
      have hcoord := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le (adamIterate cex1Cfg x₀ g (k + 1) ω₀ -
          adamIterate cex1Cfg x₀ g k ω₀) 0).trans hs))
      rw [PiLp.sub_apply] at hcoord
      have hlr : cex1Cfg.lr = 100 := rfl
      rw [hlr] at hcoord
      push_cast; linarith
  have hm_eq_g : ∀ (t : ℕ) (ω : Fin 11 → Bool), adamFirstMoment cex1Cfg x₀ g t ω = g t ω := by
    intro t ω; cases t with
    | zero =>
      rw [adamFirstMoment_zero]
      have hb1 : cex1Cfg.beta1 = 0 := rfl
      rw [hb1, sub_zero, one_smul]
    | succ k =>
      rw [adamFirstMoment_succ]
      have hb1 : cex1Cfg.beta1 = 0 := rfl
      rw [hb1, zero_smul, sub_zero, one_smul, zero_add]
  have hg_ω₀ : ∀ t : ℕ, t < 10 →
      (g t ω₀).ofLp 0 = (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 - 11900 := fun t ht ↦ by
    dsimp only [g]; rw [shiftedGrad_eq, PiLp.add_apply]
    simp [ω₀, shiftedRaw, ht, cex1StepFn]; ring
  have hu_of_bounds : ∀ t : ℕ, t < 10 →
      0 ≤ (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 →
      0 ≤ (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 →
      (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 ≤ 11900 ^ 2 →
      9 / 10 ≤ adamIterateRatio cex1Cfg x₀ g t ω₀ 0 ∧
      Real.sign (adamFirstMoment cex1Cfg x₀ g t ω₀ 0) = -1 := by
    intro t ht hx_lo hv_lo hv_hi
    have hx_hi : (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 ≤ 1000 := by
      have hk := hupper_x t
      have hle9 : (t : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ ht
      linarith
    have hgt := hg_ω₀ t ht
    have hmt : adamFirstMoment cex1Cfg x₀ g t ω₀ 0 = (g t ω₀).ofLp 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hm_eq_g t ω₀)
    have hm_neg : adamFirstMoment cex1Cfg x₀ g t ω₀ 0 ≤ -10900 := by linarith
    have hsgn : Real.sign (adamFirstMoment cex1Cfg x₀ g t ω₀ 0) = -1 :=
      Real.sign_of_neg (by linarith)
    have habs : 10900 ≤ |adamFirstMoment cex1Cfg x₀ g t ω₀ 0| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hsqrt_le : Real.sqrt ((adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0) ≤ 11900 :=
      (Real.sqrt_le_left (by norm_num)).mpr hv_hi
    have hsqrt_nn : 0 ≤ Real.sqrt ((adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0) :=
      Real.sqrt_nonneg _
    have heps : cex1Cfg.eps = 100 := rfl
    refine ⟨?_, hsgn⟩
    rw [adamIterateRatio_apply]
    change 9 / 10 ≤ |adamFirstMoment cex1Cfg x₀ g t ω₀ 0| /
      (Real.sqrt ((adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0) + cex1Cfg.eps)
    rw [heps, le_div_iff₀ (by linarith)]
    linarith
  have htraj : ∀ t : ℕ, t ≤ 10 →
      (90 : ℝ) * (t : ℝ) ≤ (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 ∧
      (∀ _ : t < 10,
        0 ≤ (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 ∧
        (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 ≤ 11900 ^ 2) := by
    intro t ht; induction t with
    | zero =>
      refine ⟨by simp [x₀], fun h0 ↦ ?_⟩
      rw [adamSecondMoment_zero_apply]
      have hg0 := hg_ω₀ 0 h0
      rw [adamIterate_zero] at hg0
      have hx00 : x₀.ofLp 0 = 0 := rfl
      rw [hx00] at hg0
      change 0 ≤ (1 - cex1Cfg.beta2) * ((g 0 ω₀).ofLp 0) ^ 2 ∧
        (1 - cex1Cfg.beta2) * ((g 0 ω₀).ofLp 0) ^ 2 ≤ 11900 ^ 2
      rw [hg0]; constructor <;> norm_num [cex1Cfg]
    | succ k ih =>
      have hk10 : k < 10 := by omega
      obtain ⟨hxk_lo, hvk_fn⟩ := ih (by omega)
      obtain ⟨hvk_lo, hvk_hi⟩ := hvk_fn hk10
      have hk_nn : 0 ≤ (adamIterate cex1Cfg x₀ g k ω₀).ofLp 0 := by
        have := Nat.cast_nonneg (α := ℝ) k; linarith
      obtain ⟨huk_ge, hsgn_k⟩ := hu_of_bounds k hk10 hk_nn hvk_lo hvk_hi
      have hstep := adamIterate_sub_eq cex1Cfg x₀ g k ω₀ 0
      rw [hsgn_k] at hstep
      have hlr : cex1Cfg.lr = 100 := rfl
      rw [hlr] at hstep
      have hx_succ_lo : (90 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
          (adamIterate cex1Cfg x₀ g (k + 1) ω₀).ofLp 0 := by
        have hxk_lo' : (90 : ℝ) * (k : ℝ) ≤ adamIterate cex1Cfg x₀ g k ω₀ 0 := hxk_lo
        push_cast; linarith
      refine ⟨hx_succ_lo, fun ht' ↦ ?_⟩
      have hx_succ_hi : (adamIterate cex1Cfg x₀ g (k + 1) ω₀).ofLp 0 ≤ 1000 := by
        have hk := hupper_x (k + 1)
        have hle9 : ((k + 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ ht'
        linarith
      have hgk1 := hg_ω₀ (k + 1) ht'
      have hgk1_sq : ((g (k + 1) ω₀).ofLp 0) ^ 2 ≤ 11900 ^ 2 := by
        have hcast : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hnn : 0 ≤ (adamIterate cex1Cfg x₀ g (k + 1) ω₀).ofLp 0 := by linarith
        nlinarith
      rw [adamSecondMoment_succ_apply]
      change 0 ≤ cex1Cfg.beta2 * (adamSecondMoment cex1Cfg x₀ g k ω₀).ofLp 0 +
          (1 - cex1Cfg.beta2) * ((g (k + 1) ω₀).ofLp 0) ^ 2 ∧
        cex1Cfg.beta2 * (adamSecondMoment cex1Cfg x₀ g k ω₀).ofLp 0 +
          (1 - cex1Cfg.beta2) * ((g (k + 1) ω₀).ofLp 0) ^ 2 ≤ 11900 ^ 2
      have hb2_val : cex1Cfg.beta2 = 19 / 100 := rfl
      rw [hb2_val]
      constructor <;> nlinarith [sq_nonneg ((g (k + 1) ω₀).ofLp 0)]
  have hint_ge_ω₀ : ∀ (f : (Fin 11 → Bool) → ℝ), (∀ ω, 0 ≤ f ω) →
      (4 / 5 : ℝ) * f ω₀ ≤ ∫ ω, f ω ∂ℙ := fun f hf ↦ by
    have hle : ∀ ω, ({ω₀} : Set (Fin 11 → Bool)).indicator (fun _ ↦ f ω₀) ω ≤ f ω := fun ω ↦ by
      by_cases h : ω = ω₀ <;> simp [Set.indicator, h, hf ω]
    have hint_le := integral_mono (μ := Measure.pi cex1Measures) Integrable.of_finite
      Integrable.of_finite hle
    rw [integral_indicator_const (f ω₀) MeasurableSet.of_discrete, Measure.real_def,
      smul_eq_mul] at hint_le
    exact (mul_le_mul_of_nonneg_right hprob_ω₀ (hf ω₀)).trans hint_le
  let S₁ : ℝ := ∑ t ∈ Finset.range 10, ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂ℙ
  let S₂ : ℝ := ∑ t ∈ Finset.range 10, ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ
  let C₀ : ℝ := max 1 ((10 : ℝ) * Real.sqrt (S₂ / (10 : ℕ)) / S₁)
  have hS₁_pos : 0 < S₁ := by
    have hx1_lo : 90 ≤ ‖gradient F (adamIterate cex1Cfg x₀ g 1 ω₀)‖ := by
      have h1 := (htraj 1 (by omega)).1
      push_cast at h1
      rw [gradient_half_norm_sq_fin1, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq_eq_abs]
      exact (by linarith : (90 : ℝ) ≤ (adamIterate cex1Cfg x₀ g 1 ω₀).ofLp 0).trans (le_abs_self _)
    have hint1 : 72 ≤ ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g 1 ω)‖ ∂ℙ := by
      have h := hint_ge_ω₀ (fun ω ↦ ‖gradient F (adamIterate cex1Cfg x₀ g 1 ω)‖)
        (fun _ ↦ norm_nonneg _)
      linarith
    have hsub : ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g 1 ω)‖ ∂ℙ ≤ S₁ :=
      Finset.single_le_sum (f := fun t ↦ ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂ℙ)
        (fun t _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by decide)
    linarith
  have hS₁_le : S₁ ≤ 10 ^ 5 := by
    have hgnorm : ∀ (t : ℕ) (ω : Fin 11 → Bool), t < 10 →
        ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ≤ 10000 := fun t ω ht ↦ by
      have hball : ‖adamIterate cex1Cfg x₀ g t ω - x₀‖ ≤ (1000 / 9 : ℝ) * (t : ℝ) := by
        clear hS₁_pos
        induction t with
        | zero => simp
        | succ k ih =>
          have hs := adamIterate_sub_norm_le cex1Cfg x₀ g k ω (by norm_num [cex1Cfg])
            (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg])
            (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg])
          rw [cex1RatioBound_eq, Nat.cast_one, Real.sqrt_one, mul_one] at hs
          have hlr : cex1Cfg.lr = 100 := rfl
          rw [hlr] at hs
          have hs' : ‖adamIterate cex1Cfg x₀ g (k + 1) ω - adamIterate cex1Cfg x₀ g k ω‖ ≤
              1000 / 9 := by linarith
          calc ‖adamIterate cex1Cfg x₀ g (k + 1) ω - x₀‖
              = ‖(adamIterate cex1Cfg x₀ g (k + 1) ω - adamIterate cex1Cfg x₀ g k ω) +
                  (adamIterate cex1Cfg x₀ g k ω - x₀)‖ := by congr 1; abel
            _ ≤ 1000 / 9 + (1000 / 9 : ℝ) * (k : ℝ) :=
                (norm_add_le _ _).trans (add_le_add hs' (ih (by omega)))
            _ = (1000 / 9 : ℝ) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [gradient_half_norm_sq_fin1]
      have hx00 : x₀ = 0 := rfl
      rw [hx00, sub_zero] at hball
      have ht9 : (t : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ ht
      nlinarith
    have hint_le : ∀ t ∈ Finset.range 10,
        ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂(Measure.pi cex1Measures) ≤ 10000 :=
      fun t ht ↦ by
        calc _ ≤ ∫ _ : Fin 11 → Bool, (10000 : ℝ) ∂(Measure.pi cex1Measures) :=
              integral_mono Integrable.of_finite Integrable.of_finite
                (fun ω ↦ hgnorm t ω (Finset.mem_range.mp ht))
          _ = 10000 := by rw [integral_const, probReal_univ, one_smul]
    calc S₁ ≤ ∑ _ ∈ Finset.range 10, (10000 : ℝ) := Finset.sum_le_sum hint_le
      _ ≤ 10 ^ 5 := by norm_num
  have hC₀_exp : HasExpectedGradNormRatioBound C₀ 10 F (adamIterate cex1Cfg x₀ g) := by
    refine ⟨le_max_left _ _, ?_⟩
    change Real.sqrt (S₂ / (10 : ℕ)) ≤ C₀ * S₁ / (10 : ℕ)
    have hmax : (10 : ℝ) * Real.sqrt (S₂ / (10 : ℕ)) / S₁ ≤ C₀ := le_max_right _ _
    have hmul := (div_le_iff₀ hS₁_pos).mp hmax
    push_cast; linarith
  refine ⟨Fin 11 → Bool, ms, ℱ, cex1Cfg, x₀, g, 1, 1 / 1000000000, 1, 1 / 1000, 64 * 11900,
    0, C₀, 0, F, 10,
    inferInstance, by norm_num [cex1Cfg], by norm_num [cex1Cfg], by norm_num [cex1Cfg],
    by norm_num [cex1Cfg], by norm_num [cex1Cfg], by norm_num [cex1Cfg],
    by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, le_rfl, by norm_num,
    fun z ↦ by dsimp [F]; positivity, hF_pos, hsg, hpaff,
    hC₀_exp, by norm_num, fun hcontra ↦ ?_⟩
  have hterm_ge : ∀ t ∈ Finset.range 10,
      (324 / 5 : ℝ) * (t : ℝ) ≤
        ∫ ω, (∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
          |gradient F (adamIterate cex1Cfg x₀ g t ω) j|) ∂ℙ := by
    intro t ht_mem
    have ht : t < 10 := Finset.mem_range.mp ht_mem
    obtain ⟨hxt_lo, hvt_fn⟩ := htraj t ht.le
    obtain ⟨hvt_lo, hvt_hi⟩ := hvt_fn ht
    have hxt_nn : 0 ≤ (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 := by
      have := Nat.cast_nonneg (α := ℝ) t; linarith
    have hut_ge := (hu_of_bounds t ht hxt_nn hvt_lo hvt_hi).1
    have hfn_nn : ∀ ω, 0 ≤ ∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω) j| := fun ω ↦
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (adamIterateRatio_nonneg _ _ _ _ _ _ (by norm_num [cex1Cfg])) (abs_nonneg _)
    have hω₀_val : (81 : ℝ) * (t : ℝ) ≤ ∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω₀ j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω₀) j| := by
      rw [Fin.sum_univ_one, gradient_half_norm_sq_fin1]
      have habs_x : |(adamIterate cex1Cfg x₀ g t ω₀) 0| =
          (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 := abs_of_nonneg hxt_nn
      rw [habs_x]
      nlinarith
    have hint := hint_ge_ω₀ _ hfn_nn
    linarith
  have hsum_ge : (2916 : ℝ) ≤ ∑ t ∈ Finset.range 10,
      ∫ ω, (∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω) j|) ∂ℙ := by
    have h1 := Finset.sum_le_sum hterm_ge
    have h2 : ∑ t ∈ Finset.range 10, (324 / 5 : ℝ) * (t : ℝ) = 2916 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hFx₀ : F x₀ = 0 := by simp [F, x₀]
  have hgx₀ : ‖gradient F x₀‖ = 0 := by rw [gradient_half_norm_sq_fin1]; simp [x₀]
  have hpen : paperEffectiveNoise (1 / 1000) 0 = 1001 / 1000 := by
    rw [paperEffectiveNoise_apply]; norm_num
  have hes : effectiveSmoothness 1 (1 / 1000000000) 1 = 1 := by
    rw [effectiveSmoothness_apply]; ring
  have hlr : cex1Cfg.lr = 100 := rfl
  have hb1 : cex1Cfg.beta1 = 0 := rfl
  rw [hFx₀, hgx₀, hpen, hes, cex1RatioBound_eq, hlr, hb1] at hcontra
  change _ ≤ _ at hcontra
  push_cast at hcontra
  simp only [zero_mul, mul_zero, zero_div, add_zero, zero_add, sub_zero, Real.sqrt_zero,
    Real.sqrt_one] at hcontra
  have hS1_nn : 0 ≤ S₁ := by linarith
  have hL1_term : (100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000) / 2 +
      2 * 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000) / 1) * S₁ ≤ 1 := by
    have hcoef : 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 2 +
        2 * 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 1 ≤ 1 / 10 ^ 6 := by
      norm_num
    nlinarith
  change ((1 : ℝ) / 10) * ((∑ t ∈ Finset.range 10,
      ∫ ω, (∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω) j|) ∂ℙ) -
      (100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 2 +
        2 * 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 1) * S₁) ≤ _ at hcontra
  linarith
end CexEffectiveNoise

end Papers.arxiv_2507_05966
