module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Baheri, Marzieh Amiri Shahbazi,
   "Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees",
   arXiv:2502.05565, https://arxiv.org/abs/2502.05565. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05565.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Conformal Prediction: Optimal Miscoverage Allocation

This module formalizes Section 4 (Theorem 3, lines 424–567) of Baheri and Shahbazi
(`arXiv:2502.05565`), establishing the expected prediction-set cardinality decomposition under
scale independence, the uniform-inclusion surrogate objective, and the Lagrangian first-order
and log-convex global optimality conditions for miscoverage allocation across scales.

## Main declarations

- `Papers.«arxiv-2502.05565».expected_multiScaleCard_eq_sum_prod`: Exact expected cardinality of the
  multi-scale conformal prediction set under mutual independence of scale-inclusion indicators:
  $$\mathbb{E}\left[\left|C_n(X_{n+1})\right|\right] =
    \sum_{y \in \mathcal{Y}} \prod_{k \in \iota} \mathbb{P}\left(y \in C_n^{(k)}(X_{n+1})\right).$$
- `Papers.«arxiv-2502.05565».uniformSurrogate_expectedCard_eq`: Product formula for the expected
  intersection size under the uniform-inclusion surrogate $P_k(y) = f_k(\alpha_k) / |\mathcal{Y}|$:
  $$\sum_{y \in \mathcal{Y}} \prod_{k \in \iota} P_k(y) =
    \frac{\prod_{k \in \iota} f_k(\alpha_k)}{|\mathcal{Y}|^{|\iota| - 1}}.$$
- `Papers.«arxiv-2502.05565».negElasticity`, `Papers.«arxiv-2502.05565».negElasticity_def`,
  `Papers.«arxiv-2502.05565».deriv_log_comp_eq_negElasticity`,
  `Papers.«arxiv-2502.05565».negElasticity_neg`: Negative elasticity
  $\psi_k(\alpha_k) = f_k'(\alpha_k) / f_k(\alpha_k) = \frac{d}{d\alpha_k}\ln f_k(\alpha_k)$ and
  its sign under strictly decreasing positive size curves.
- `Papers.«arxiv-2502.05565».allocationLagrangian`,
  `Papers.«arxiv-2502.05565».allocationLagrangian_def`: Lagrangian
  $\mathcal{L}(\alpha, \lambda) = \sum_{k \in \iota} \ln f_k(\alpha_k) +
    \lambda\left(\sum_{k \in \iota} \alpha_k - \alpha_{\mathrm{tot}}\right)$.
- `Papers.«arxiv-2502.05565».equal_negElasticity_of_isLocalMin`: First-order optimality condition
  showing that any interior local minimizer of $\sum_{k \in \iota} \ln f_k(\alpha_k)$ over valid
  miscoverage splits equalizes negative elasticities $\psi_k(\alpha_k^*) = \psi_j(\alpha_j^*)$
  across all scales.
- `Papers.«arxiv-2502.05565».global_min_of_convexOn_log`: Global optimality of any stationary valid
  miscoverage split when each $\ln f_k$ is convex on $(0, 1)$, minimizing both
  $\sum_{k \in \iota} \ln f_k(\alpha_k)$ and $\prod_{k \in \iota} f_k(\alpha_k)$.
- `Papers.«arxiv-2502.05565».allocation_lt_of_strictAntiOn_negElasticity`,
  `Papers.«arxiv-2502.05565».allocation_gt_of_strictMonoOn_negElasticity`: Monotonicity of
  elasticity-equalizing allocations across scales of differing informativeness under strict
  log-concavity and strict log-convexity respectively.
- `Papers.«arxiv-2502.05565».exists_twoScale_logQuadratic_optimal_allocation`: Explicit two-scale
  log-quadratic witness certifying joint satisfiability of the log-convex allocation conditions.

## Source correspondence

From `main.tex` (`arXiv:2502.05565`, Section 4):
- Lines 456–476 (Step 1): `expected_multiScaleCard_eq_sum_prod`.
- Lines 477–497 (Step 2): `uniformSurrogate_expectedCard_eq`.
- Lines 498–565 (Step 3, Eq. 526–565): `negElasticity`, `allocationLagrangian`,
  `equal_negElasticity_of_isLocalMin`, `global_min_of_convexOn_log`,
  `allocation_lt_of_strictAntiOn_negElasticity`, `allocation_gt_of_strictMonoOn_negElasticity`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2502_05565

section ExpectedCardinality

variable {Ω ι 𝒳 𝒴 : Type*}

private lemma indicator_multiScale_eq_prod_indicator [Fintype ι] {n : ℕ}
    (A : ι → 𝒳 → 𝒴 → ℝ) (X : Ω → Fin n → 𝒳) (Y : Ω → Fin n → 𝒴)
    (α : ι → ℝ) (X_test : Ω → 𝒳) (y : 𝒴) (ω : Ω) :
    @ite _ (y ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
        (Classical.propDecidable _) (1 : ℝ) 0 =
      ∏ k : ι,
        Set.indicator {ω' : Ω | y ∈ scalePredSet A (X ω') (Y ω') α k (X_test ω')}
          (1 : Ω → ℝ) ω := by
  classical
  by_cases hy : y ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω)
  · have hlhs :
        @ite _ (y ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
            (Classical.propDecidable _) (1 : ℝ) 0 = 1 :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)
    rw [hlhs]
    have hall : ∀ k : ι, y ∈ scalePredSet A (X ω) (Y ω) α k (X_test ω) :=
      (mem_multiScalePredSet_iff A (X ω) (Y ω) α (X_test ω) y).mp hy
    symm
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with hmem
    · rfl
    · exact absurd (hall k) hmem
  · have hlhs :
        @ite _ (y ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
            (Classical.propDecidable _) (1 : ℝ) 0 = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)
    rw [hlhs]
    have hnot : ¬ ∀ k : ι, y ∈ scalePredSet A (X ω) (Y ω) α k (X_test ω) := by
      rwa [mem_multiScalePredSet_iff] at hy
    push Not at hnot
    rcases hnot with ⟨k₀, hk₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rw [Set.indicator_apply]
    split_ifs with hmem
    · exact absurd hmem hk₀
    · rfl

private lemma integrable_and_integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    rcases ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) with ⟨hs_int, hs_eq⟩
    have hadd_int : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) μ := ha_int.add hs_int
    refine ⟨?_, ?_⟩
    · simpa only [Finset.sum_insert ha] using hadd_int
    · simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int hs_int, hs_eq]

private lemma finset_prod_unit_le_one {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) :
    ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, g i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    calc
      g a * ∏ i ∈ s, g i ≤ 1 * ∏ i ∈ s, g i :=
        mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s)) hprod_nonneg
      _ = ∏ i ∈ s, g i := one_mul _
      _ ≤ 1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))

/-- Exact expected cardinality of the multi-scale conformal prediction set under mutual
independence of scale-inclusion indicators across scales:
$$\mathbb{E}\left[\left|C_n(X_{n+1})\right|\right] =
  \sum_{y \in \mathcal{Y}} \prod_{k \in \iota} \mathbb{P}\left(y \in C_n^{(k)}(X_{n+1})\right).$$ -/
theorem expected_multiScaleCard_eq_sum_prod [MeasurableSpace Ω] [Fintype ι] [Fintype 𝒴]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (A : ι → 𝒳 → 𝒴 → ℝ)
    (X : Ω → Fin n → 𝒳) (Y : Ω → Fin n → 𝒴) (α : ι → ℝ) (X_test : Ω → 𝒳)
    (hmeas : ∀ (k : ι) (y : 𝒴),
      MeasurableSet {ω : Ω | y ∈ scalePredSet A (X ω) (Y ω) α k (X_test ω)})
    (hindep : ∀ y : 𝒴, ProbabilityTheory.iIndepFun
      (fun (k : ι) (ω : Ω) ↦
        Set.indicator {ω' : Ω | y ∈ scalePredSet A (X ω') (Y ω') α k (X_test ω')}
          (1 : Ω → ℝ) ω) μ) :
    ∫ ω, ((@Finset.filter _ (· ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) ∂μ =
      ∑ y : 𝒴, ∏ k : ι, μ.real {ω : Ω | y ∈ scalePredSet A (X ω) (Y ω) α k (X_test ω)} := by
  classical
  let Z : 𝒴 → ι → Ω → ℝ := fun y k ω ↦
    Set.indicator {ω' : Ω | y ∈ scalePredSet A (X ω') (Y ω') α k (X_test ω')} (1 : Ω → ℝ) ω
  have hZ_meas : ∀ (y : 𝒴) (k : ι), Measurable (Z y k) := fun y k ↦
    measurable_const.indicator (hmeas k y)
  have hZ_int : ∀ y : 𝒴, Integrable (fun ω ↦ ∏ k : ι, Z y k ω) μ := by
    intro y
    refine Integrable.of_bound
      (Finset.measurable_prod Finset.univ fun k _ ↦ hZ_meas y k).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine finset_prod_unit_le_one Finset.univ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
    dsimp only [Z]
    rw [Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hcard_eq : ∀ ω : Ω,
      ((@Finset.filter _ (· ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) =
        ∑ y : 𝒴, ∏ k : ι, Z y k ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hboole :
        ((@ite _ (y ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) =
          @ite _ (y ∈ multiScalePredSet A (X ω) (Y ω) α (X_test ω))
            (Classical.propDecidable _) (1 : ℝ) 0 := by
      split_ifs <;> simp
    rw [hboole]
    exact indicator_multiScale_eq_prod_indicator A X Y α X_test y ω
  simp_rw [hcard_eq]
  rw [(integrable_and_integral_finset_sum_real Finset.univ fun y _ ↦ hZ_int y).2]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [(hindep y).integral_fun_prod_eq_prod_integral fun k ↦
    (hZ_meas y k).aestronglyMeasurable]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact MeasureTheory.integral_indicator_one (hmeas k y)

/-- Under the uniform label-inclusion approximation $P_k(y) = f_k(\alpha_k) / |\mathcal{Y}|$, the
expected multi-scale prediction-set cardinality simplifies to
$$\sum_{y \in \mathcal{Y}} \prod_{k \in \iota} P_k(y) =
  \frac{\prod_{k \in \iota} f_k(\alpha_k)}{|\mathcal{Y}|^{|\iota| - 1}}.$$ -/
theorem uniformSurrogate_expectedCard_eq [Fintype ι] [Nonempty ι] [Fintype 𝒴] [Nonempty 𝒴]
    (P : ι → 𝒴 → ℝ) (f : ι → ℝ → ℝ) (α : ι → ℝ)
    (hP : ∀ (k : ι) (y : 𝒴), P k y = f k (α k) / (Fintype.card 𝒴 : ℝ)) :
    ∑ y : 𝒴, ∏ k : ι, P k y =
      (∏ k : ι, f k (α k)) / (Fintype.card 𝒴 : ℝ) ^ (Fintype.card ι - 1) := by
  have hcY : (Fintype.card 𝒴 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ y : 𝒴, ∏ k : ι, P k y =
      (∏ k : ι, f k (α k)) / (Fintype.card 𝒴 : ℝ) ^ Fintype.card ι := by
    intro y
    simp_rw [hP]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
    div_eq_div_iff (pow_ne_zero _ hcY) (pow_ne_zero _ hcY)]
  calc
    (Fintype.card 𝒴 : ℝ) * (∏ k : ι, f k (α k)) * (Fintype.card 𝒴 : ℝ) ^ (Fintype.card ι - 1) =
        (∏ k : ι, f k (α k)) *
          ((Fintype.card 𝒴 : ℝ) ^ (Fintype.card ι - 1) * (Fintype.card 𝒴 : ℝ)) := by ring
    _ = (∏ k : ι, f k (α k)) * (Fintype.card 𝒴 : ℝ) ^ ((Fintype.card ι - 1) + 1) := by
        rw [← pow_succ]
    _ = (∏ k : ι, f k (α k)) * (Fintype.card 𝒴 : ℝ) ^ Fintype.card ι := by
        rw [Nat.sub_add_cancel Fintype.card_pos]

end ExpectedCardinality

section NegativeElasticityAndOptimality

/-- Negative elasticity of a scale size curve `f : ℝ → ℝ` at miscoverage level `t`:
$$\psi(t) = \frac{f'(t)}{f(t)}.$$ -/
noncomputable def negElasticity (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f t / f t

/-- Definitional unfolding of `negElasticity`. -/
theorem negElasticity_def (f : ℝ → ℝ) (t : ℝ) :
    negElasticity f t = deriv f t / f t :=
  rfl

/-- Whenever `f` is differentiable at `t` with `f t ≠ 0`, `fun s ↦ Real.log (f s)` has derivative
`negElasticity f t` at `t`. -/
theorem hasDerivAt_log_comp_negElasticity {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hne : f t ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (f s)) (negElasticity f t) t := by
  rw [negElasticity_def]
  exact hf.hasDerivAt.log hne

/-- The derivative of `t ↦ Real.log (f t)` equals `negElasticity f t` whenever `f` is
differentiable at `t` with `f t ≠ 0`. -/
theorem deriv_log_comp_eq_negElasticity {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hne : f t ≠ 0) :
    deriv (fun s ↦ Real.log (f s)) t = negElasticity f t := by
  rw [deriv.log hf hne, negElasticity_def]

/-- When `f` has strictly negative derivative and strictly positive value at `t`, its negative
elasticity `negElasticity f t` is strictly negative. -/
theorem negElasticity_neg {f : ℝ → ℝ} {t : ℝ}
    (hderiv : deriv f t < 0) (hpos : 0 < f t) :
    negElasticity f t < 0 := by
  rw [negElasticity_def]
  exact div_neg_of_neg_of_pos hderiv hpos

/-- If `s ↦ Real.log (f s)` is strictly convex on `S` and `f` is strictly positive and
differentiable on `S`, then `negElasticity f` is strictly increasing on `S`. -/
theorem negElasticity_strictMonoOn_of_strictConvexOn_log {f : ℝ → ℝ} {S : Set ℝ}
    (hconv : StrictConvexOn ℝ S (fun s ↦ Real.log (f s)))
    (hpos : ∀ t ∈ S, 0 < f t) (hdiff : ∀ t ∈ S, DifferentiableAt ℝ f t) :
    StrictMonoOn (negElasticity f) S := by
  intro x hx y hy hxy
  rw [← deriv_log_comp_eq_negElasticity (hdiff x hx) (ne_of_gt (hpos x hx)),
    ← deriv_log_comp_eq_negElasticity (hdiff y hy) (ne_of_gt (hpos y hy))]
  exact hconv.strictMonoOn_deriv hdiff_log hx hy hxy
where
  hdiff_log : ∀ t ∈ S, DifferentiableAt ℝ (fun s ↦ Real.log (f s)) t :=
    fun t ht ↦ (hdiff t ht).log (ne_of_gt (hpos t ht))

/-- If `s ↦ Real.log (f s)` is strictly concave on `S` and `f` is strictly positive and
differentiable on `S`, then `negElasticity f` is strictly decreasing on `S`. -/
theorem negElasticity_strictAntiOn_of_strictConcaveOn_log {f : ℝ → ℝ} {S : Set ℝ}
    (hconc : StrictConcaveOn ℝ S (fun s ↦ Real.log (f s)))
    (hpos : ∀ t ∈ S, 0 < f t) (hdiff : ∀ t ∈ S, DifferentiableAt ℝ f t) :
    StrictAntiOn (negElasticity f) S := by
  intro x hx y hy hxy
  rw [← deriv_log_comp_eq_negElasticity (hdiff x hx) (ne_of_gt (hpos x hx)),
    ← deriv_log_comp_eq_negElasticity (hdiff y hy) (ne_of_gt (hpos y hy))]
  exact hconc.strictAntiOn_deriv (fun t ht ↦ (hdiff t ht).log (ne_of_gt (hpos t ht))) hx hy hxy

/-- Lagrangian for the log-transformed expected-cardinality minimization problem under total
miscoverage budget `α_tot`:
$$\mathcal{L}(\alpha, \lambda) =
  \sum_{k \in \iota} \ln f_k(\alpha_k) +
    \lambda\left(\sum_{k \in \iota} \alpha_k - \alpha_{\mathrm{tot}}\right).$$ -/
noncomputable def allocationLagrangian {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (α_tot : ℝ) (α : ι → ℝ) (lam : ℝ) : ℝ :=
  (∑ k : ι, Real.log (f k (α k))) + lam * (∑ k : ι, α k - α_tot)

/-- Definitional unfolding of `allocationLagrangian`. -/
theorem allocationLagrangian_def {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (α_tot : ℝ) (α : ι → ℝ) (lam : ℝ) :
    allocationLagrangian f α_tot α lam =
      (∑ k : ι, Real.log (f k (α k))) + lam * (∑ k : ι, α k - α_tot) :=
  rfl

/-- Partial derivative of `allocationLagrangian` with respect to the `k`-th scale miscoverage
level `α k` equals `negElasticity (f k) (α k) + lam`. -/
theorem hasDerivAt_allocationLagrangian_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ → ℝ) (α_tot : ℝ) (α : ι → ℝ) (lam : ℝ) (k : ι)
    (hdiff : DifferentiableAt ℝ (f k) (α k)) (hne : f k (α k) ≠ 0) :
    HasDerivAt (fun t ↦ allocationLagrangian f α_tot (Function.update α k t) lam)
      (negElasticity (f k) (α k) + lam) (α k) := by
  simp only [allocationLagrangian_def]
  have hsum_log :
      HasDerivAt (fun t ↦ ∑ j : ι, Real.log (f j (Function.update α k t j)))
        (negElasticity (f k) (α k)) (α k) := by
    have hcongr :
        (fun t ↦ ∑ j : ι, Real.log (f j (Function.update α k t j))) =
          fun t ↦ (∑ j ∈ Finset.univ.erase k, Real.log (f j (α j))) + Real.log (f k t) := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr]
    simpa using (hasDerivAt_log_comp_negElasticity hdiff hne).const_add
      (∑ j ∈ Finset.univ.erase k, Real.log (f j (α j)))
  have hsum_lin :
      HasDerivAt (fun t ↦ lam * (∑ j : ι, Function.update α k t j - α_tot)) lam (α k) := by
    have hcongr :
        (fun t ↦ lam * (∑ j : ι, Function.update α k t j - α_tot)) =
          fun t ↦ lam * ((∑ j ∈ Finset.univ.erase k, α j) + t - α_tot) := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, add_comm]
      congr 3
      exact Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) t α
    rw [hcongr]
    have h1 : HasDerivAt (fun t : ℝ ↦ (∑ j ∈ Finset.univ.erase k, α j) + t - α_tot) 1 (α k) := by
      simpa using ((hasDerivAt_id (α k)).const_add (∑ j ∈ Finset.univ.erase k, α j)).sub_const α_tot
    simpa using h1.const_mul lam
  exact hsum_log.add hsum_lin

private lemma pairwiseTransfer_eventually_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α_star : ι → ℝ} {α_tot : ℝ} (hsplit : IsValidMiscoverageSplit α_star α_tot)
    {k j : ι} (hkj : k ≠ j) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      IsValidMiscoverageSplit
        (Function.update (Function.update α_star k (α_star k + t)) j (α_star j - t)) α_tot := by
  rcases isValidMiscoverageSplit_iff.mp hsplit with ⟨htot_pos, htot_lt, hpos, hsum⟩
  let δ : ℝ := min (α_star k) (α_star j)
  have hδ : 0 < δ := lt_min (hpos k) (hpos j)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at ht
  have hδk : δ ≤ α_star k := min_le_left _ _
  have hδj : δ ≤ α_star j := min_le_right _ _
  rw [isValidMiscoverageSplit_iff]
  refine ⟨htot_pos, htot_lt, ?_, ?_⟩
  · intro m
    by_cases hmj : m = j
    · subst hmj
      rw [Function.update_self]
      linarith
    · rw [Function.update_of_ne hmj]
      by_cases hmk : m = k
      · subst hmk
        rw [Function.update_self]
        linarith
      · rw [Function.update_of_ne hmk]
        exact hpos m
  · have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_update_of_notMem (Finset.notMem_erase j Finset.univ),
      Finset.sum_update_of_mem hk_mem,
      Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hk_mem),
      Finset.sum_singleton]
    have hsum_j : α_star j + ∑ m ∈ Finset.univ.erase j, α_star m = α_tot := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      exact hsum
    linarith

private lemma hasDerivAt_pairwiseTransfer_sum_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ → ℝ) (α_star : ι → ℝ) (hdiff : ∀ m : ι, DifferentiableAt ℝ (f m) (α_star m))
    (hpos : ∀ m : ι, 0 < f m (α_star m)) {k j : ι} (hkj : k ≠ j) :
    HasDerivAt
      (fun t ↦ ∑ m : ι, Real.log (f m
        (Function.update (Function.update α_star k (α_star k + t)) j (α_star j - t) m)))
      (negElasticity (f k) (α_star k) - negElasticity (f j) (α_star j)) 0 := by
  have hterm : ∀ m ∈ (Finset.univ : Finset ι),
      HasDerivAt
        (fun t ↦ Real.log (f m
          (Function.update (Function.update α_star k (α_star k + t)) j (α_star j - t) m)))
        (if m = k then negElasticity (f k) (α_star k)
         else if m = j then -negElasticity (f j) (α_star j) else 0) 0 := by
    intro m _
    split_ifs with hmk hmj
    · subst hmk
      have hcongr :
          (fun t ↦ Real.log (f m
            (Function.update (Function.update α_star m (α_star m + t)) j (α_star j - t) m))) =
            fun t ↦ Real.log (f m (α_star m + t)) := by
        ext t
        rw [Function.update_of_ne hkj, Function.update_self]
      rw [hcongr]
      have hlog : HasDerivAt (fun s ↦ Real.log (f m s)) (negElasticity (f m) (α_star m))
          (α_star m + 0) := by
        simpa using hasDerivAt_log_comp_negElasticity (hdiff m) (ne_of_gt (hpos m))
      have hlin : HasDerivAt (fun t : ℝ ↦ α_star m + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (α_star m)
      have hcomp :
          HasDerivAt (fun t : ℝ ↦ Real.log (f m (α_star m + t)))
            ((1 : ℝ) • negElasticity (f m) (α_star m)) 0 :=
        hlog.scomp (0 : ℝ) hlin
      simpa using hcomp
    · subst hmj
      have hcongr :
          (fun t ↦ Real.log (f m
            (Function.update (Function.update α_star k (α_star k + t)) m (α_star m - t) m))) =
            fun t ↦ Real.log (f m (α_star m - t)) := by
        ext t
        rw [Function.update_self]
      rw [hcongr]
      have hlog : HasDerivAt (fun s ↦ Real.log (f m s)) (negElasticity (f m) (α_star m))
          (α_star m - 0) := by
        simpa using hasDerivAt_log_comp_negElasticity (hdiff m) (ne_of_gt (hpos m))
      have hlin : HasDerivAt (fun t : ℝ ↦ α_star m - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (α_star m)
      have hcomp :
          HasDerivAt (fun t : ℝ ↦ Real.log (f m (α_star m - t)))
            ((-1 : ℝ) • negElasticity (f m) (α_star m)) 0 :=
        hlog.scomp (0 : ℝ) hlin
      simpa using hcomp
    · have hcongr :
          (fun t ↦ Real.log (f m
            (Function.update (Function.update α_star k (α_star k + t)) j (α_star j - t) m))) =
            fun _ ↦ Real.log (f m (α_star m)) := by
        ext t
        rw [Function.update_of_ne hmj, Function.update_of_ne hmk]
      rw [hcongr]
      exact hasDerivAt_const (0 : ℝ) _
  have hsum := HasDerivAt.fun_sum hterm
  have hval :
      (∑ m : ι,
        if m = k then negElasticity (f k) (α_star k)
        else if m = j then -negElasticity (f j) (α_star j) else 0) =
        negElasticity (f k) (α_star k) - negElasticity (f j) (α_star j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase k) _ hj_mem]
    have hrest : ∑ m ∈ (Finset.univ.erase k).erase j,
        (if m = k then negElasticity (f k) (α_star k)
         else if m = j then -negElasticity (f j) (α_star j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj' : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmk' : m ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [hmk', hmj']
    simp [hkj.symm, hrest, sub_eq_add_neg]
  rwa [hval] at hsum

/-- **Lagrangian first-order stationarity**: If `α_star` is a valid miscoverage split and a local
minimizer of `β ↦ ∑ k : ι, Real.log (f k (β k))` on `{β | IsValidMiscoverageSplit β α_tot}`, and
each `f k` is differentiable and strictly positive at `α_star k`, then the negative elasticities
are equal across all scales: `negElasticity (f k) (α_star k) = negElasticity (f j) (α_star j)`. -/
theorem equal_negElasticity_of_isLocalMin {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (α_tot : ℝ) (α_star : ι → ℝ)
    (hsplit : IsValidMiscoverageSplit α_star α_tot)
    (hdiff : ∀ k : ι, DifferentiableAt ℝ (f k) (α_star k))
    (hpos : ∀ k : ι, 0 < f k (α_star k))
    (hmin : IsLocalMinOn (fun β : ι → ℝ ↦ ∑ k : ι, Real.log (f k (β k)))
      {β : ι → ℝ | IsValidMiscoverageSplit β α_tot} α_star) :
    ∀ k j : ι, negElasticity (f k) (α_star k) = negElasticity (f j) (α_star j) := by
  classical
  intro k j
  by_cases hkj : k = j
  · subst hkj
    rfl
  · let γ : ℝ → (ι → ℝ) := fun t ↦
      Function.update (Function.update α_star k (α_star k + t)) j (α_star j - t)
    have hγ0 : γ 0 = α_star := by
      simp [γ]
    have hcont : Continuous γ := by
      refine continuous_pi fun m ↦ ?_
      by_cases hmj : m = j
      · subst hmj
        have hfn : (fun t ↦ γ t m) = fun t ↦ α_star m - t := by
          ext t
          simp [γ]
        rw [hfn]
        fun_prop
      · by_cases hmk : m = k
        · subst hmk
          have hfn : (fun t ↦ γ t m) = fun t ↦ α_star m + t := by
            ext t
            simp [γ, hmj]
          rw [hfn]
          fun_prop
        · have hfn : (fun t ↦ γ t m) = fun _ ↦ α_star m := by
            ext t
            simp [γ, hmj, hmk]
          rw [hfn]
          exact continuous_const
    have htend : Filter.Tendsto γ (𝓝 (0 : ℝ))
        (𝓝[{β : ι → ℝ | IsValidMiscoverageSplit β α_tot}] α_star) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, pairwiseTransfer_eventually_valid hsplit hkj⟩
      have h0 : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (γ 0)) := hcont.tendsto 0
      rwa [hγ0] at h0
    have hloc : IsLocalMin
        (fun t ↦ ∑ m : ι, Real.log (f m (γ t m))) 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ),
        (∑ m : ι, Real.log (f m (γ 0 m))) ≤ ∑ m : ι, Real.log (f m (γ t m))
      rw [hγ0]
      exact htend.eventually hmin
    have hd := hasDerivAt_pairwiseTransfer_sum_log f α_star hdiff hpos hkj
    have hzero : negElasticity (f k) (α_star k) - negElasticity (f j) (α_star j) = 0 :=
      hd.deriv ▸ hloc.deriv_eq_zero
    exact sub_eq_zero.mp hzero

/-- Existence of a common Lagrange multiplier `lam` such that
`negElasticity (f k) (α_star k) = -lam` for all `k : ι` at any local minimizer `α_star`. -/
theorem exists_multiplier_of_isLocalMin {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (α_tot : ℝ) (α_star : ι → ℝ)
    (hsplit : IsValidMiscoverageSplit α_star α_tot)
    (hdiff : ∀ k : ι, DifferentiableAt ℝ (f k) (α_star k))
    (hpos : ∀ k : ι, 0 < f k (α_star k))
    (hmin : IsLocalMinOn (fun β : ι → ℝ ↦ ∑ k : ι, Real.log (f k (β k)))
      {β : ι → ℝ | IsValidMiscoverageSplit β α_tot} α_star) :
    ∃ lam : ℝ, ∀ k : ι, negElasticity (f k) (α_star k) = -lam := by
  by_cases hne : Nonempty ι
  · rcases hne with ⟨k₀⟩
    refine ⟨-negElasticity (f k₀) (α_star k₀), fun k ↦ ?_⟩
    rw [neg_neg]
    exact equal_negElasticity_of_isLocalMin f α_tot α_star hsplit hdiff hpos hmin k k₀
  · refine ⟨0, fun k ↦ False.elim (hne ⟨k⟩)⟩

private lemma convexOn_le_add_deriv_mul {g : ℝ → ℝ} {S : Set ℝ} {x y : ℝ}
    (hg : ConvexOn ℝ S g) (hx : x ∈ S) (hy : y ∈ S) (hd : DifferentiableAt ℝ g x) :
    g x + deriv g x * (y - x) ≤ g y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl : deriv g x ≤ slope g x y := hg.deriv_le_slope hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hsl
    linarith
  · simp
  · have hsl : slope g y x ≤ deriv g x := hg.slope_le_deriv hy hx hyx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

/-- **Global optimality under log-convexity**: When each `f k` is strictly positive and
differentiable on `(0, 1)`, `t ↦ Real.log (f k t)` is convex on `(0, 1)`, and `α_star` is a
valid miscoverage split satisfying the stationarity condition
`negElasticity (f k) (α_star k) = -lam` for all `k : ι`, then `α_star` globally minimizes both
`∑ k : ι, Real.log (f k (α k))` and `∏ k : ι, f k (α k)` over all valid splits `α`. -/
theorem global_min_of_convexOn_log {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (α_tot : ℝ) (α_star : ι → ℝ) (lam : ℝ)
    (hpos : ∀ (k : ι) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → 0 < f k t)
    (hdiff : ∀ (k : ι) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (f k) t)
    (hconv : ∀ k : ι, ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (f k t)))
    (hsplit_star : IsValidMiscoverageSplit α_star α_tot)
    (hstat : ∀ k : ι, negElasticity (f k) (α_star k) = -lam) :
    ∀ α : ι → ℝ, IsValidMiscoverageSplit α α_tot →
      (∑ k : ι, Real.log (f k (α_star k)) ≤ ∑ k : ι, Real.log (f k (α k))) ∧
      (∏ k : ι, f k (α_star k) ≤ ∏ k : ι, f k (α k)) := by
  intro α hsplit
  have hmem_star : ∀ k : ι, α_star k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
    ⟨(isValidMiscoverageSplit_iff.mp hsplit_star).2.2.1 k, hsplit_star.lt_one k⟩
  have hmem : ∀ k : ι, α k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
    ⟨(isValidMiscoverageSplit_iff.mp hsplit).2.2.1 k, hsplit.lt_one k⟩
  have hterm : ∀ k : ι,
      Real.log (f k (α_star k)) + (-lam) * (α k - α_star k) ≤ Real.log (f k (α k)) := by
    intro k
    have hd_log : DifferentiableAt ℝ (fun t ↦ Real.log (f k t)) (α_star k) :=
      (hdiff k (α_star k) (hmem_star k)).log (ne_of_gt (hpos k (α_star k) (hmem_star k)))
    have htangent := convexOn_le_add_deriv_mul (hconv k) (hmem_star k) (hmem k) hd_log
    rw [deriv_log_comp_eq_negElasticity (hdiff k (α_star k) (hmem_star k))
      (ne_of_gt (hpos k (α_star k) (hmem_star k))), hstat k] at htangent
    exact htangent
  have hsum_le : ∑ k : ι, Real.log (f k (α_star k)) ≤ ∑ k : ι, Real.log (f k (α k)) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      (isValidMiscoverageSplit_iff.mp hsplit).2.2.2,
      (isValidMiscoverageSplit_iff.mp hsplit_star).2.2.2] at hsum
    linarith
  refine ⟨hsum_le, ?_⟩
  have hexp := Real.exp_le_exp.mpr hsum_le
  rw [Real.exp_sum, Real.exp_sum] at hexp
  have hprod_star :
      (∏ k : ι, Real.exp (Real.log (f k (α_star k)))) = ∏ k : ι, f k (α_star k) :=
    Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hpos k (α_star k) (hmem_star k))
  have hprod :
      (∏ k : ι, Real.exp (Real.log (f k (α k)))) = ∏ k : ι, f k (α k) :=
    Finset.prod_congr rfl fun k _ ↦ Real.exp_log (hpos k (α k) (hmem k))
  rwa [hprod_star, hprod] at hexp

/-- **Elasticity-equalization allocation monotonicity (strictly decreasing negative elasticity)**:
If `negElasticity (f k)` is strictly decreasing on `(0, 1)` (i.e. `|ψ_k|` is strictly increasing),
`negElasticity (f k) (α_star k) = negElasticity (f j) (α_star j)`, and scale `k` has strictly
more negative elasticity than scale `j` at budget `α_star j`, then `α_star k < α_star j`. -/
theorem allocation_lt_of_strictAntiOn_negElasticity {ι : Type*}
    (f : ι → ℝ → ℝ) (α_star : ι → ℝ) {k j : ι}
    (hk_mem : α_star k ∈ Set.Ioo (0 : ℝ) 1)
    (hj_mem : α_star j ∈ Set.Ioo (0 : ℝ) 1)
    (heq : negElasticity (f k) (α_star k) = negElasticity (f j) (α_star j))
    (hanti : StrictAntiOn (negElasticity (f k)) (Set.Ioo (0 : ℝ) 1))
    (hmore : negElasticity (f k) (α_star j) < negElasticity (f j) (α_star j)) :
    α_star k < α_star j := by
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with h_eq | hlt
  · rw [h_eq] at heq hmore
    exact lt_irrefl _ (heq.symm.trans_lt hmore)
  · have hstep := hanti hj_mem hk_mem hlt
    linarith

/-- **Elasticity-equalization allocation monotonicity (strictly increasing negative elasticity)**:
If `negElasticity (f k)` is strictly increasing on `(0, 1)` (the strict log-convex regime, where
`|ψ_k|` is strictly decreasing), `negElasticity (f k) (α_star k) = negElasticity (f j) (α_star j)`,
and scale `k` has strictly more negative elasticity than scale `j` at budget `α_star j`, then
`α_star j < α_star k`. -/
theorem allocation_gt_of_strictMonoOn_negElasticity {ι : Type*}
    (f : ι → ℝ → ℝ) (α_star : ι → ℝ) {k j : ι}
    (hk_mem : α_star k ∈ Set.Ioo (0 : ℝ) 1)
    (hj_mem : α_star j ∈ Set.Ioo (0 : ℝ) 1)
    (heq : negElasticity (f k) (α_star k) = negElasticity (f j) (α_star j))
    (hmono : StrictMonoOn (negElasticity (f k)) (Set.Ioo (0 : ℝ) 1))
    (hmore : negElasticity (f k) (α_star j) < negElasticity (f j) (α_star j)) :
    α_star j < α_star k := by
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with h_eq | hlt
  · rw [← h_eq] at heq hmore
    exact lt_irrefl _ (heq.symm.trans_lt hmore)
  · have hstep := hmono hk_mem hj_mem hlt
    linarith

/-- Concrete non-vacuity witness for optimal miscoverage allocation: for two scales with
log-quadratic expected size curves $f_k(t) = \exp(-p_k t + t^2)$ ($p_0 = 3$, $p_1 = 2$) and total
miscoverage budget $\alpha_{\mathrm{tot}} = 3/4$, the allocation $\alpha_0^* = 5/8$,
$\alpha_1^* = 1/8$ is valid, equalizes negative elasticities at $-7/4$, and globally minimizes both
$\sum_{k=0}^1 \ln f_k(\alpha_k)$ and $\prod_{k=0}^1 f_k(\alpha_k)$ over all valid splits. -/
theorem exists_twoScale_logQuadratic_optimal_allocation :
    ∃ (f : Fin 2 → ℝ → ℝ) (α_star : Fin 2 → ℝ) (lam : ℝ),
      (∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → 0 < f k t) ∧
      (∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (f k) t) ∧
      (∀ k : Fin 2, ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (f k t))) ∧
      IsValidMiscoverageSplit α_star (3 / 4) ∧
      (∀ k : Fin 2, negElasticity (f k) (α_star k) = -lam) ∧
      ∀ α : Fin 2 → ℝ, IsValidMiscoverageSplit α (3 / 4) →
        (∑ k : Fin 2, Real.log (f k (α_star k)) ≤ ∑ k : Fin 2, Real.log (f k (α k))) ∧
        (∏ k : Fin 2, f k (α_star k) ≤ ∏ k : Fin 2, f k (α k)) := by
  let p : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 2
  let f : Fin 2 → ℝ → ℝ := fun k t ↦ Real.exp (-p k * t + t ^ 2)
  let α_star : Fin 2 → ℝ := fun k ↦ if k = 0 then 5 / 8 else 1 / 8
  let lam : ℝ := 7 / 4
  have hpos : ∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → 0 < f k t := fun k t _ ↦
    Real.exp_pos _
  have hdiff : ∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ (f k) t := by
    intro k t _
    fun_prop
  have hconv : ∀ k : Fin 2, ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t ↦ Real.log (f k t)) := by
    intro k
    have hlog_eq : (fun t ↦ Real.log (f k t)) = fun t ↦ (-p k) • t + t ^ 2 := by
      ext t
      simp [f, Real.log_exp, smul_eq_mul]
    rw [hlog_eq]
    have hp_nonneg : 0 ≤ p k := by
      fin_cases k <;> simp [p]
    have hlin : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t : ℝ ↦ (-p k) • t) := by
      have hid : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t : ℝ ↦ -t) :=
        (concaveOn_id (convex_Ioo 0 1)).neg
      have hsmul := hid.smul hp_nonneg
      refine hsmul.congr fun t _ ↦ ?_
      simp [smul_eq_mul]
    exact hlin.add (even_two.convexOn_pow.subset (Set.subset_univ _) (convex_Ioo 0 1))
  have hsplit_star : IsValidMiscoverageSplit α_star (3 / 4) := by
    rw [isValidMiscoverageSplit_iff]
    refine ⟨by norm_num, by norm_num, fun k ↦ ?_, ?_⟩
    · fin_cases k <;> simp [α_star]
    · rw [Fin.sum_univ_two]
      simp [α_star]
      norm_num
  have hstat : ∀ k : Fin 2, negElasticity (f k) (α_star k) = -lam := by
    intro k
    have hk_mem : α_star k ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(isValidMiscoverageSplit_iff.mp hsplit_star).2.2.1 k, hsplit_star.lt_one k⟩
    rw [← deriv_log_comp_eq_negElasticity (hdiff k (α_star k) hk_mem)
      (ne_of_gt (hpos k (α_star k) hk_mem))]
    have hlog_eq : (fun t ↦ Real.log (f k t)) = fun t ↦ -p k * t + t ^ 2 := by
      ext t
      simp [f, Real.log_exp]
    rw [hlog_eq]
    have hd1 : HasDerivAt (fun t : ℝ ↦ -p k * t) (-p k) (α_star k) := by
      simpa using (hasDerivAt_id (α_star k)).const_mul (-p k)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * α_star k) (α_star k) := by
      simpa using hasDerivAt_pow 2 (α_star k)
    have hd : HasDerivAt (fun t : ℝ ↦ -p k * t + t ^ 2) (-p k + 2 * α_star k) (α_star k) :=
      hd1.add hd2
    rw [hd.deriv]
    fin_cases k <;> simp [p, α_star, lam] <;> norm_num
  exact ⟨f, α_star, lam, hpos, hdiff, hconv, hsplit_star, hstat,
    global_min_of_convexOn_log f (3 / 4) α_star lam hpos hdiff hconv hsplit_star hstat⟩

end NegativeElasticityAndOptimality

end Papers.arxiv_2502_05565
