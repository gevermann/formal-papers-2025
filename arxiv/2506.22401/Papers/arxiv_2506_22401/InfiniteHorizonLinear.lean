module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2506_22401.InfiniteHorizonDefs
public import Papers.arxiv_2506_22401.TechnicalLemmas

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite-Horizon Discounted Linear MDPs, Completeness, Boltzmann Gap, and Value-Difference
  Bounds

This module formalizes the infinite-horizon discounted linear MDP model, linear action-value
function class, log-linear policy class, Bellman completeness and realizability, Boltzmann model
suboptimality bounds (with the `ρ`-argmax pointwise counterexample outside `supp(ρ)`), and the
elliptical-potential cumulative value-difference bound from `arXiv:2506.22401v1` under standard
Lean axioms.

## Source correspondence

- `onlineRL_infinite.tex` §4 (`sec:onlineRL_infinite`, lines 106–126): `asmp:linear_MDP`
  (`IsDiscountedLinearMDP`, `discountedSignedMeasureVec`, `discountedSignedMeasureTVNorm`,
  `IsDiscountedLinearMDP.integral_P_eq_inner`), `asmp:linear_Q_infinite` (`discountedLinearQFunc`,
  `discountedLinearQParamSet`, `discountedLinearQClass`), `asmp:log_linear_policy_infinite`
  (`discountedLogLinearPolicy`, `discountedLogLinearParamSet`, `discountedLogLinearPolicyClass`).
- `appendix_proof_RL_infinite.tex` (`eq:Theta+Omega`, `lm:bellman_completeness_infinite`,
  `lm:V_opt_diff`, `eq:d_lambda_infinite`, `lm:V_diff_infinite`, lines 15–39, 80–92, 127–204,
  535–685): realizability and Bellman completeness (`discountedOptQWeight`,
  `IsDiscountedLinearMDP.discountedOptQVal_mem_linearQClass`,
  `IsDiscountedLinearMDP.discountedBellmanOp_mem_linearQClass`), Boltzmann policy suboptimality
  and `ρ`-argmax counterexample (`discountedBoltzmannOptPolicy`,
  `discounted_boltzmann_opt_value_gap`, `discounted_sSup_opt_value_gap`,
  `discounted_rho_argmax_opt_value_gap`, `exists_discounted_rho_argmax_pointwise_counterexample`),
  and cumulative value-difference bound (`discountedLinearInfoDim`,
  `discountedPolicyFeatureVec`, `discounted_linear_value_diff_bound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2506_22401

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### 1. Infinite-Horizon Linear MDP Model and Signed-Measure Integration -/

section SignedMeasureIntegration
variable {S : Type*} [MeasurableSpace S] {d : ℕ}

/-- Stationary signed-measure vector integral `∫ v(s') dμ(s') ∈ ℝ^d` evaluated via the Jordan
decomposition `μ_j = μ_j⁺ - μ_j⁻` of each coordinate signed measure. -/
def discountedSignedMeasureVec (μ_vec : Fin d → MeasureTheory.SignedMeasure S) (v : S → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.posPart -
    ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.negPart

theorem discountedSignedMeasureVec_def (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    discountedSignedMeasureVec μ_vec = fun v ↦ WithLp.toLp 2 fun j ↦
      ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.posPart -
        ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.negPart := by rfl

@[simp, grind =]
theorem discountedSignedMeasureVec_apply (μ_vec : Fin d → MeasureTheory.SignedMeasure S)
    (v : S → ℝ) : discountedSignedMeasureVec μ_vec v = WithLp.toLp 2 fun j ↦
      ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.posPart -
        ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.negPart := by rfl

theorem discountedSignedMeasureVec_ofLp (μ_vec : Fin d → MeasureTheory.SignedMeasure S)
    (v : S → ℝ) (j : Fin d) : (discountedSignedMeasureVec μ_vec v).ofLp j =
      ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.posPart -
        ∫ s', v s' ∂(μ_vec j).toJordanDecomposition.negPart := by rfl

/-- Euclidean norm `√(∑_{j=1}^d |μ_j|(S)^2)` of the coordinatewise total-variation masses. -/
def discountedSignedMeasureTVNorm (μ_vec : Fin d → MeasureTheory.SignedMeasure S) : ℝ :=
  Real.sqrt (∑ j : Fin d, ((μ_vec j).totalVariation Set.univ).toReal ^ 2)

theorem discountedSignedMeasureTVNorm_def (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    discountedSignedMeasureTVNorm μ_vec =
      Real.sqrt (∑ j : Fin d, ((μ_vec j).totalVariation Set.univ).toReal ^ 2) := by rfl

@[simp, grind =]
theorem discountedSignedMeasureTVNorm_apply (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    discountedSignedMeasureTVNorm μ_vec =
      Real.sqrt (∑ j : Fin d, ((μ_vec j).totalVariation Set.univ).toReal ^ 2) := by rfl

theorem discountedSignedMeasureTVNorm_nonneg (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    0 ≤ discountedSignedMeasureTVNorm μ_vec := Real.sqrt_nonneg _

private theorem integrable_of_meas_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Euclidean norm bound `‖∫ v dμ‖_2 ≤ C * ‖|μ|(S)‖_2` for bounded measurable `v : S → ℝ`. -/
theorem norm_discountedSignedMeasureVec_le (μ_vec : Fin d → MeasureTheory.SignedMeasure S)
    {v : S → ℝ} (hv_meas : Measurable v) {C : ℝ} (hC0 : 0 ≤ C) (hv_bdd : ∀ s, |v s| ≤ C) :
    ‖discountedSignedMeasureVec μ_vec v‖ ≤ C * discountedSignedMeasureTVNorm μ_vec := by
  have hcoord : ∀ j : Fin d, |(discountedSignedMeasureVec μ_vec v).ofLp j| ≤
      C * ((μ_vec j).totalVariation Set.univ).toReal := fun j ↦ by
    let μp := (μ_vec j).toJordanDecomposition.posPart
    let μn := (μ_vec j).toJordanDecomposition.negPart
    have hp_le : |∫ s', v s' ∂μp| ≤ C * (μp Set.univ).toReal :=
      abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_of_meas_bdd μp hv_meas hv_bdd).abs (integrable_const C) hv_bdd).trans_eq
        (by rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]))
    have hn_le : |∫ s', v s' ∂μn| ≤ C * (μn Set.univ).toReal :=
      abs_integral_le_integral_abs.trans ((integral_mono
        (integrable_of_meas_bdd μn hv_meas hv_bdd).abs (integrable_const C) hv_bdd).trans_eq
        (by rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]))
    have htv_eq : ((μ_vec j).totalVariation Set.univ).toReal =
        (μp Set.univ).toReal + (μn Set.univ).toReal := by
      have htv : (μ_vec j).totalVariation = μp + μn := rfl
      rw [htv, FunLike.coe_add, Pi.add_apply,
        ENNReal.toReal_add (measure_ne_top μp Set.univ) (measure_ne_top μn Set.univ)]
    rw [discountedSignedMeasureVec_ofLp, htv_eq, mul_add]
    exact (abs_sub _ _).trans (add_le_add hp_le hn_le)
  have hrhs_nn : 0 ≤ C * discountedSignedMeasureTVNorm μ_vec :=
    mul_nonneg hC0 (discountedSignedMeasureTVNorm_nonneg μ_vec)
  have hsq : ‖discountedSignedMeasureVec μ_vec v‖ ^ 2 ≤
      (C * discountedSignedMeasureTVNorm μ_vec) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin d, ‖(discountedSignedMeasureVec μ_vec v).ofLp j‖ ^ 2
        ≤ ∑ j : Fin d, (C * ((μ_vec j).totalVariation Set.univ).toReal) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by
              rw [abs_abs, abs_of_nonneg (mul_nonneg hC0 ENNReal.toReal_nonneg)]; exact hcoord j)
      _ = C ^ 2 * ∑ j : Fin d, ((μ_vec j).totalVariation Set.univ).toReal ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (C * discountedSignedMeasureTVNorm μ_vec) ^ 2 := by
          rw [discountedSignedMeasureTVNorm_apply, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  nlinarith [norm_nonneg (discountedSignedMeasureVec μ_vec v)]

end SignedMeasureIntegration

/-- Infinite-horizon `d`-dimensional linear MDP assumption (`r(s, a) = ⟨φ(s, a), ζ⟩` and
`P(E | s, a) = ⟨φ(s, a), μ(E)⟩` with `‖φ(s, a)‖_2 ≤ 1`, `‖ζ‖_2 ≤ √d`, and `‖μ(S)‖_2 ≤ √d`). -/
structure IsDiscountedLinearMDP {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : DiscountedMDP S A) (d : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d))
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S) : Prop where
  /-- Feature map `φ : S × A → ℝ^d` is measurable. -/
  measurable_φ : Measurable φ
  /-- Feature vectors have Euclidean norm at most `1`. -/
  norm_φ_le : ∀ sa, ‖φ sa‖ ≤ 1
  /-- Reward weight vector `ζ` has Euclidean norm at most `√d`. -/
  norm_ζ_le : ‖ζ‖ ≤ Real.sqrt d
  /-- Coordinate signed-measure total-variation vector has Euclidean norm at most `√d`. -/
  norm_μ_le : discountedSignedMeasureTVNorm μ_vec ≤ Real.sqrt d
  /-- Rewards are linear in the feature map: `r(s, a) = ⟨φ(s, a), ζ⟩`. -/
  r_linear : ∀ sa, M.r sa = inner ℝ (φ sa) ζ
  /-- Transition probabilities of measurable sets are linear in `φ(s, a)` and `μ_vec`. -/
  P_linear : ∀ sa ⦃E : Set S⦄, MeasurableSet E →
    (M.P sa E).toReal = ∑ j : Fin d, (φ sa).ofLp j * μ_vec j E

section LinearMDPIntegral
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  {M : DiscountedMDP S A} {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
  {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}

private theorem tendsto_sum_fin {F : Fin d → ℕ → ℝ} {L : Fin d → ℝ}
    (h : ∀ j, Filter.Tendsto (F j) Filter.atTop (nhds (L j))) :
    Filter.Tendsto (fun n ↦ ∑ j : Fin d, F j n) Filter.atTop (nhds (∑ j : Fin d, L j)) := by
  classical
  exact Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ by
    simp only [Finset.sum_insert hj]; exact (h j).add ih

private theorem integral_P_simpleFunc_eq_sum
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) (sa : S × A) (g : SimpleFunc S ℝ) :
    ∫ s', g s' ∂(M.P sa) = ∑ j : Fin d, (φ sa).ofLp j *
      (∫ s', g s' ∂(μ_vec j).toJordanDecomposition.posPart -
        ∫ s', g s' ∂(μ_vec j).toJordanDecomposition.negPart) := by
  rw [SimpleFunc.integral_eq_sum g (SimpleFunc.integrable_of_isFiniteMeasure g)]
  have hfibre : ∀ y ∈ g.range, (M.P sa).real (g ⁻¹' {y}) • y = ∑ j : Fin d, (φ sa).ofLp j *
      (((μ_vec j).toJordanDecomposition.posPart).real (g ⁻¹' {y}) * y -
        ((μ_vec j).toJordanDecomposition.negPart).real (g ⁻¹' {y}) * y) := fun y _ ↦ by
    have hm : MeasurableSet (g ⁻¹' {y}) := g.measurableSet_fiber y
    rw [Measure.real_def, hlin.P_linear sa hm, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real (μ_vec j) hm]; ring
  rw [Finset.sum_congr rfl hfibre, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SimpleFunc.integral_eq_sum g (SimpleFunc.integrable_of_isFiniteMeasure g),
    SimpleFunc.integral_eq_sum g (SimpleFunc.integrable_of_isFiniteMeasure g),
    ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [smul_eq_mul]

/-- Linear expectation representation for transition kernels in a discounted linear MDP:
for any bounded measurable `v : S → ℝ`, `∫ s', v s' ∂(M.P sa) = ⟨φ sa, ∫ v dμ⟩`. -/
theorem IsDiscountedLinearMDP.integral_P_eq_inner (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    (sa : S × A) {v : S → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C, ∀ s, |v s| ≤ C) :
    ∫ s', v s' ∂(M.P sa) = inner ℝ (φ sa) (discountedSignedMeasureVec μ_vec v) := by
  rcases hv_bdd with ⟨C, hC⟩
  let K : ℝ := max C 0
  have hv_mem : ∀ s, v s ∈ Set.Icc (-K) K := fun s ↦ abs_le.mp ((hC s).trans (le_max_left C 0))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-K) K := ⟨by linarith [le_max_right C 0], le_max_right C 0⟩
  let g : ℕ → SimpleFunc S ℝ := fun n ↦ SimpleFunc.approxOn v hv_meas (Set.Icc (-K) K) 0 h0_mem n
  have hg_norm : ∀ n s, ‖g n s‖ ≤ K := fun n s ↦ by
    rw [Real.norm_eq_abs]; exact abs_le.mpr (SimpleFunc.approxOn_mem hv_meas h0_mem n s)
  have hdom : ∀ (μ : Measure S) [IsFiniteMeasure μ],
      Filter.Tendsto (fun n ↦ ∫ s', g n s' ∂μ) Filter.atTop (nhds (∫ s', v s' ∂μ)) :=
    fun μ _ ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ (g n).measurable.aestronglyMeasurable) (integrable_const K)
      (fun n ↦ Filter.Eventually.of_forall (hg_norm n))
      (Filter.Eventually.of_forall fun s ↦
        SimpleFunc.tendsto_approxOn hv_meas h0_mem (subset_closure (hv_mem s)))
  have hlhs := hdom (M.P sa)
  have hrhs := tendsto_sum_fin fun j ↦
    ((hdom (μ_vec j).toJordanDecomposition.posPart).sub
      (hdom (μ_vec j).toJordanDecomposition.negPart)).const_mul ((φ sa).ofLp j)
  have heq : (fun n ↦ ∫ s', g n s' ∂(M.P sa)) = fun n ↦ ∑ j : Fin d, (φ sa).ofLp j *
      (∫ s', g n s' ∂(μ_vec j).toJordanDecomposition.posPart -
        ∫ s', g n s' ∂(μ_vec j).toJordanDecomposition.negPart) :=
    funext fun n ↦ integral_P_simpleFunc_eq_sum hlin sa (g n)
  rw [heq] at hlhs
  rw [tendsto_nhds_unique hlhs hrhs, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm, discountedSignedMeasureVec_ofLp]

end LinearMDPIntegral

/-! ### 2. Linear `Q`-Function Class and Log-Linear Policy Class -/

section FunctionAndPolicyClasses

/-- Linear action-value function `f_θ(s, a) = ⟨φ(s, a), θ⟩`. -/
def discountedLinearQFunc {S A : Type*} {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) (sa : S × A) : ℝ :=
  inner ℝ (φ sa) θ

theorem discountedLinearQFunc_def {S A : Type*} {d : ℕ} (φ : S × A → EuclideanSpace ℝ (Fin d)) :
    discountedLinearQFunc φ = fun θ sa ↦ inner ℝ (φ sa) θ := by rfl

@[simp, grind =]
theorem discountedLinearQFunc_apply {S A : Type*} {d : ℕ} (φ : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    discountedLinearQFunc φ θ sa = inner ℝ (φ sa) θ := by rfl

@[simp, grind =]
theorem discountedLinearQFunc_zero {S A : Type*} {d : ℕ} (φ : S × A → EuclideanSpace ℝ (Fin d)) :
    discountedLinearQFunc φ 0 = 0 := by ext sa; simp [discountedLinearQFunc_apply]

theorem measurable_discountedLinearQFunc {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    (θ : EuclideanSpace ℝ (Fin d)) : Measurable (discountedLinearQFunc φ θ) :=
  (continuous_id.inner continuous_const).measurable.comp hφ

theorem abs_discountedLinearQFunc_sub_le {S A : Type*} {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} (hφ : ∀ sa, ‖φ sa‖ ≤ 1)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    |discountedLinearQFunc φ θ₁ sa - discountedLinearQFunc φ θ₂ sa| ≤ ‖θ₁ - θ₂‖ := by
  rw [discountedLinearQFunc_apply, discountedLinearQFunc_apply, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (hφ sa) (norm_nonneg _)).trans_eq (one_mul _))

/-- Log-linear stationary policy `π_w(s, a) = softmax_{a'}(⟨φ(s, a'), w⟩)(a)`. -/
def discountedLogLinearPolicy {S A : Type*} [Fintype A] {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) : ℝ :=
  (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ (s, a')) w) a

theorem discountedLogLinearPolicy_def {S A : Type*} [Fintype A] {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : discountedLogLinearPolicy φ = fun w s a ↦
      (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ (s, a')) w) a := by rfl

@[simp, grind =]
theorem discountedLogLinearPolicy_apply {S A : Type*} [Fintype A] {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) :
    discountedLogLinearPolicy φ w s a =
      (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ (s, a')) w) a := by rfl

/-- `ℓ_1` Lipschitz smoothness of `discountedLogLinearPolicy φ w` in `w` when `‖φ(s, a)‖ ≤ 1`. -/
theorem discountedLogLinearPolicy_l1_sub_le {S A : Type*} [Fintype A] {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} (hφ : ∀ sa, ‖φ sa‖ ≤ 1)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) (s : S) :
    ∑ a : A, |discountedLogLinearPolicy φ w₁ s a - discountedLogLinearPolicy φ w₂ s a| ≤
      2 * ‖w₁ - w₂‖ := by
  rcases isEmpty_or_nonempty A with hEmpty | hNonempty
  · simp [norm_nonneg]
  · refine (softmax_l1_sub_le_two_linf _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hφ (s, a)) (norm_nonneg _)).trans_eq (one_mul _))

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Parameter set `Θ = {θ ∈ ℝ^d : ‖θ‖_2 ≤ √d / (1 - γ) ∧ ‖f_θ‖_∞ ≤ 1 / (1 - γ)}`. -/
def discountedLinearQParamSet (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ‖θ‖ ≤ Real.sqrt d / (1 - M.γ) ∧ ∀ sa, |discountedLinearQFunc φ θ sa| ≤ 1 / (1 - M.γ)}

theorem discountedLinearQParamSet_def (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : discountedLinearQParamSet M φ =
      {θ | ‖θ‖ ≤ Real.sqrt d / (1 - M.γ) ∧
        ∀ sa, |discountedLinearQFunc φ θ sa| ≤ 1 / (1 - M.γ)} := by rfl

@[simp, grind =]
theorem mem_discountedLinearQParamSet_iff {M : DiscountedMDP S A} {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ discountedLinearQParamSet M φ ↔
      ‖θ‖ ≤ Real.sqrt d / (1 - M.γ) ∧ ∀ sa, |discountedLinearQFunc φ θ sa| ≤ 1 / (1 - M.γ) := by
  rfl

theorem zero_mem_discountedLinearQParamSet (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ discountedLinearQParamSet M φ :=
  ⟨by simpa using div_nonneg (Real.sqrt_nonneg _) M.one_sub_γ_pos.le,
    fun _ ↦ by simp [M.one_sub_γ_pos.le]⟩

theorem discountedLinearQParamSet_subset_closedBall (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) :
    discountedLinearQParamSet M φ ⊆ Metric.closedBall 0 (Real.sqrt d / (1 - M.γ)) := by
  intro θ hθ; rw [Metric.mem_closedBall, dist_zero_right]; exact hθ.1

/-- Infinite-horizon linear action-value function class `Qcal = {f_θ : θ ∈ Θ}`. -/
def discountedLinearQClass (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : Set (S × A → ℝ) :=
  discountedLinearQFunc φ '' discountedLinearQParamSet M φ

theorem discountedLinearQClass_def (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : discountedLinearQClass M φ =
      discountedLinearQFunc φ '' discountedLinearQParamSet M φ := by rfl

@[simp, grind =]
theorem mem_discountedLinearQClass_iff {M : DiscountedMDP S A} {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {f : S × A → ℝ} :
    f ∈ discountedLinearQClass M φ ↔
      ∃ θ ∈ discountedLinearQParamSet M φ, discountedLinearQFunc φ θ = f := by rfl

theorem zero_mem_discountedLinearQClass (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : (0 : S × A → ℝ) ∈ discountedLinearQClass M φ :=
  ⟨0, zero_mem_discountedLinearQParamSet M φ, discountedLinearQFunc_zero φ⟩

theorem discountedLinearQClass_nonempty (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) : (discountedLinearQClass M φ).Nonempty :=
  ⟨0, zero_mem_discountedLinearQClass M φ⟩

theorem measurable_of_mem_discountedLinearQClass {M : DiscountedMDP S A} {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    {f : S × A → ℝ} (hf : f ∈ discountedLinearQClass M φ) : Measurable f := by
  rcases mem_discountedLinearQClass_iff.mp hf with ⟨θ, _, rfl⟩
  exact measurable_discountedLinearQFunc hφ θ

theorem abs_le_of_mem_discountedLinearQClass {M : DiscountedMDP S A} {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {f : S × A → ℝ}
    (hf : f ∈ discountedLinearQClass M φ) (sa : S × A) : |f sa| ≤ 1 / (1 - M.γ) := by
  rcases mem_discountedLinearQClass_iff.mp hf with ⟨θ, hθ, rfl⟩
  exact (mem_discountedLinearQParamSet_iff.mp hθ).2 sa

theorem isStationaryPolicy_discountedLogLinearPolicy [Fintype A] [Nonempty A]
    {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    (w : EuclideanSpace ℝ (Fin d)) : IsStationaryPolicy (discountedLogLinearPolicy φ w) := by
  rw [isStationaryPolicy_iff]
  have hscore : ∀ b : A, Measurable (fun s : S ↦ inner ℝ (φ (s, b)) w) := fun b ↦
    (continuous_id.inner continuous_const).measurable.comp
      (hφ.comp (measurable_id.prodMk measurable_const))
  refine ⟨fun a ↦ ?_, fun _ ↦ (Finset.univ : Finset A).isSimplexWeightOn_softmax univ_nonempty _⟩
  have hfn : (fun s : S ↦ discountedLogLinearPolicy φ w s a) = fun s ↦
      Real.exp (inner ℝ (φ (s, a)) w) / ∑ b : A, Real.exp (inner ℝ (φ (s, b)) w) := by
    ext s; simp [discountedLogLinearPolicy_apply, Finset.softmax_apply]
  rw [hfn]
  exact (Real.measurable_exp.comp (hscore a)).div
    (Finset.measurable_sum Finset.univ fun b _ ↦ Real.measurable_exp.comp (hscore b))

/-- Parameter ball `Ω = {w ∈ ℝ^d : ‖w‖_2 ≤ B √d / (1 - γ)}` for log-linear policies. -/
def discountedLogLinearParamSet (M : DiscountedMDP S A) (d : ℕ) (B : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (B * Real.sqrt d / (1 - M.γ))

theorem discountedLogLinearParamSet_def (M : DiscountedMDP S A) (d : ℕ) (B : ℝ) :
    discountedLogLinearParamSet M d B =
      Metric.closedBall 0 (B * Real.sqrt d / (1 - M.γ)) := by rfl

@[simp, grind =]
theorem mem_discountedLogLinearParamSet_iff {M : DiscountedMDP S A} {d : ℕ} {B : ℝ}
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ discountedLogLinearParamSet M d B ↔ ‖w‖ ≤ B * Real.sqrt d / (1 - M.γ) := by
  simp [discountedLogLinearParamSet_def]

theorem zero_mem_discountedLogLinearParamSet (M : DiscountedMDP S A) (d : ℕ) {B : ℝ}
    (hB : 0 ≤ B) : (0 : EuclideanSpace ℝ (Fin d)) ∈ discountedLogLinearParamSet M d B := by
  rw [mem_discountedLogLinearParamSet_iff, norm_zero]
  exact div_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) M.one_sub_γ_pos.le

/-- Infinite-horizon log-linear policy class `Pcal = {π_w : w ∈ Ω}`. -/
def discountedLogLinearPolicyClass [Fintype A] (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (B : ℝ) : Set (S → A → ℝ) :=
  discountedLogLinearPolicy φ '' discountedLogLinearParamSet M d B

theorem discountedLogLinearPolicyClass_def [Fintype A] (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (B : ℝ) : discountedLogLinearPolicyClass M φ B =
      discountedLogLinearPolicy φ '' discountedLogLinearParamSet M d B := by rfl

@[simp, grind =]
theorem mem_discountedLogLinearPolicyClass_iff [Fintype A] {M : DiscountedMDP S A} {d : ℕ}
    {φ : S × A → EuclideanSpace ℝ (Fin d)} {B : ℝ} {π : S → A → ℝ} :
    π ∈ discountedLogLinearPolicyClass M φ B ↔
      ∃ w ∈ discountedLogLinearParamSet M d B, discountedLogLinearPolicy φ w = π := by rfl

theorem discountedLogLinearPolicyClass_subset_stationaryPolicySpace [Fintype A] [Nonempty A]
    (M : DiscountedMDP S A) {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
    (hφ : Measurable φ) (B : ℝ) :
    discountedLogLinearPolicyClass M φ B ⊆ stationaryPolicySpace S A := by
  rintro _ ⟨w, _, rfl⟩
  exact isStationaryPolicy_discountedLogLinearPolicy hφ w

end FunctionAndPolicyClasses

/-! ### 3. Realizability and Bellman Completeness in Infinite-Horizon Linear MDPs -/

section Completeness
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]

/-- Optimal linear weight vector `ν^⋆ = ζ + γ ∫ V^⋆(s') dμ(s') ∈ ℝ^d` representing `Q^⋆`. -/
def discountedOptQWeight [Nonempty A] (M : DiscountedMDP S A) {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    EuclideanSpace ℝ (Fin d) :=
  ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedOptVVal M)

theorem discountedOptQWeight_def [Nonempty A] (M : DiscountedMDP S A) {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    discountedOptQWeight M ζ μ_vec =
      ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedOptVVal M) := by rfl

@[simp, grind =]
theorem discountedOptQWeight_apply [Nonempty A] (M : DiscountedMDP S A) {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    discountedOptQWeight M ζ μ_vec =
      ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedOptVVal M) := by rfl

/-- Bellman backup weight vector `ζ + γ ∫ V^π_f(s') dμ(s') ∈ ℝ^d` representing `ℙ^π f`. -/
def discountedBellmanWeight (M : DiscountedMDP S A) {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S)
    (π : S → A → ℝ) (f : S × A → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedProxyV f π)

theorem discountedBellmanWeight_def (M : DiscountedMDP S A) {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S) :
    discountedBellmanWeight M ζ μ_vec =
      fun π f ↦ ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedProxyV f π) := by rfl

@[simp, grind =]
theorem discountedBellmanWeight_apply (M : DiscountedMDP S A) {d : ℕ}
    (ζ : EuclideanSpace ℝ (Fin d)) (μ_vec : Fin d → MeasureTheory.SignedMeasure S)
    (π : S → A → ℝ) (f : S × A → ℝ) : discountedBellmanWeight M ζ μ_vec π f =
      ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedProxyV f π) := by rfl

variable {M : DiscountedMDP S A} {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
  {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}

/-- Linear representation `Q^⋆(s, a) = ⟨φ(s, a), ν^⋆⟩` under `IsDiscountedLinearMDP`. -/
theorem IsDiscountedLinearMDP.discountedOptQVal_eq_linearQFunc [Nonempty A]
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) (sa : S × A) :
    discountedOptQVal M sa = discountedLinearQFunc φ (discountedOptQWeight M ζ μ_vec) sa := by
  have hv_bdd : ∀ s, |discountedOptVVal M s| ≤ 1 / (1 - M.γ) := fun s ↦ by
    rw [abs_of_nonneg (discountedOptVVal_nonneg M s)]; exact discountedOptVVal_le M s
  rw [discountedOptQVal_eq_bellmanOpt M sa, hlin.r_linear sa,
    hlin.integral_P_eq_inner sa (measurable_discountedOptVVal M) ⟨1 / (1 - M.γ), hv_bdd⟩,
    discountedLinearQFunc_apply, discountedOptQWeight_apply, inner_add_right, inner_smul_right]

/-- Norm bound `‖ν^⋆‖_2 ≤ √d / (1 - γ)` for the optimal `Q`-weight vector. -/
theorem IsDiscountedLinearMDP.norm_discountedOptQWeight_le [Nonempty A]
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) :
    ‖discountedOptQWeight M ζ μ_vec‖ ≤ Real.sqrt d / (1 - M.γ) := by
  have hv_bdd : ∀ s, |discountedOptVVal M s| ≤ 1 / (1 - M.γ) := fun s ↦ by
    rw [abs_of_nonneg (discountedOptVVal_nonneg M s)]; exact discountedOptVVal_le M s
  have hvec_le : ‖discountedSignedMeasureVec μ_vec (discountedOptVVal M)‖ ≤
      (1 / (1 - M.γ)) * Real.sqrt d :=
    (norm_discountedSignedMeasureVec_le μ_vec (measurable_discountedOptVVal M)
      (one_div_nonneg.mpr M.one_sub_γ_pos.le) hv_bdd).trans
      (mul_le_mul_of_nonneg_left hlin.norm_μ_le (one_div_nonneg.mpr M.one_sub_γ_pos.le))
  rw [discountedOptQWeight_apply]
  calc ‖ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedOptVVal M)‖
      ≤ ‖ζ‖ + M.γ * ‖discountedSignedMeasureVec μ_vec (discountedOptVVal M)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.γ_nonneg]
    _ ≤ Real.sqrt d + M.γ * ((1 / (1 - M.γ)) * Real.sqrt d) :=
        add_le_add hlin.norm_ζ_le (mul_le_mul_of_nonneg_left hvec_le M.γ_nonneg)
    _ = Real.sqrt d / (1 - M.γ) := by have := M.one_sub_γ_ne_zero; field_simp; ring

/-- Membership `ν^⋆ ∈ Θ` (`discountedOptQWeight M ζ μ_vec ∈ discountedLinearQParamSet M φ`). -/
theorem IsDiscountedLinearMDP.discountedOptQWeight_mem_linearQParamSet [Nonempty A]
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) :
    discountedOptQWeight M ζ μ_vec ∈ discountedLinearQParamSet M φ :=
  ⟨hlin.norm_discountedOptQWeight_le, fun sa ↦ by
    rw [← hlin.discountedOptQVal_eq_linearQFunc sa]; exact abs_discountedOptQVal_le M sa⟩

/-- **Realizability of `Q^⋆`** in infinite-horizon linear MDPs: `Q^⋆ ∈ Qcal`. -/
theorem IsDiscountedLinearMDP.discountedOptQVal_mem_linearQClass [Nonempty A]
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) :
    discountedOptQVal M ∈ discountedLinearQClass M φ :=
  ⟨discountedOptQWeight M ζ μ_vec, hlin.discountedOptQWeight_mem_linearQParamSet,
    funext fun sa ↦ (hlin.discountedOptQVal_eq_linearQFunc sa).symm⟩

/-- **Bellman completeness** in infinite-horizon linear MDPs: for any stationary policy `π` and
any `f ∈ Qcal`, the Bellman backup `ℙ^π f` belongs to `Qcal`. -/
theorem IsDiscountedLinearMDP.discountedBellmanOp_mem_linearQClass
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {f : S × A → ℝ} (hf : f ∈ discountedLinearQClass M φ) :
    discountedBellmanOp M π f ∈ discountedLinearQClass M φ := by
  have hf_meas : Measurable f := measurable_of_mem_discountedLinearQClass hlin.measurable_φ hf
  have hf_bdd : ∀ sa, |f sa| ≤ 1 / (1 - M.γ) := abs_le_of_mem_discountedLinearQClass hf
  have hv_meas : Measurable (discountedProxyV f π) :=
    measurable_discountedProxyV hf_meas hπ.measurable
  have hv_bdd : ∀ s, |discountedProxyV f π s| ≤ 1 / (1 - M.γ) :=
    fun s ↦ abs_discountedProxyV_le hπ fun a ↦ hf_bdd (s, a)
  have hrep : ∀ sa, discountedBellmanOp M π f sa =
      discountedLinearQFunc φ (discountedBellmanWeight M ζ μ_vec π f) sa := fun sa ↦ by
    rw [discountedBellmanOp_apply, hlin.r_linear sa,
      hlin.integral_P_eq_inner sa hv_meas ⟨1 / (1 - M.γ), hv_bdd⟩,
      discountedLinearQFunc_apply, discountedBellmanWeight_apply,
      inner_add_right, inner_smul_right]
  refine ⟨discountedBellmanWeight M ζ μ_vec π f, ?_, funext fun sa ↦ (hrep sa).symm⟩
  rw [mem_discountedLinearQParamSet_iff]
  refine ⟨?_, fun sa ↦ ?_⟩
  · have hvec_le : ‖discountedSignedMeasureVec μ_vec (discountedProxyV f π)‖ ≤
        (1 / (1 - M.γ)) * Real.sqrt d :=
      (norm_discountedSignedMeasureVec_le μ_vec hv_meas
        (one_div_nonneg.mpr M.one_sub_γ_pos.le) hv_bdd).trans
        (mul_le_mul_of_nonneg_left hlin.norm_μ_le (one_div_nonneg.mpr M.one_sub_γ_pos.le))
    rw [discountedBellmanWeight_apply]
    calc ‖ζ + M.γ • discountedSignedMeasureVec μ_vec (discountedProxyV f π)‖
        ≤ ‖ζ‖ + M.γ * ‖discountedSignedMeasureVec μ_vec (discountedProxyV f π)‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.γ_nonneg]
      _ ≤ Real.sqrt d + M.γ * ((1 / (1 - M.γ)) * Real.sqrt d) :=
          add_le_add hlin.norm_ζ_le (mul_le_mul_of_nonneg_left hvec_le M.γ_nonneg)
      _ = Real.sqrt d / (1 - M.γ) := by have := M.one_sub_γ_ne_zero; field_simp; ring
  · rw [← hrep sa, discountedBellmanOp_apply]
    have hint_le : |∫ s', discountedProxyV f π s' ∂(M.P sa)| ≤ 1 / (1 - M.γ) :=
      abs_integral_le_integral_abs.trans
        ((integral_mono (integrable_of_meas_bdd (M.P sa) hv_meas hv_bdd).abs
          (integrable_const _) hv_bdd).trans_eq (by simp))
    calc |M.r sa + M.γ * ∫ s', discountedProxyV f π s' ∂(M.P sa)|
        ≤ |M.r sa| + M.γ * |∫ s', discountedProxyV f π s' ∂(M.P sa)| := by
          refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg M.γ_nonneg]
      _ ≤ 1 + M.γ * (1 / (1 - M.γ)) :=
          add_le_add (M.abs_r_le_one sa) (mul_le_mul_of_nonneg_left hint_le M.γ_nonneg)
      _ = 1 / (1 - M.γ) := by have := M.one_sub_γ_ne_zero; field_simp; ring

end Completeness

/-! ### 4. Boltzmann Policy Suboptimality and `ρ`-Argmax Pointwise Counterexample -/

section BoltzmannGap
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A]

/-- Boltzmann log-linear comparator policy
`π_{B ν^⋆}(s, a) = softmax_{a'}(B ⟨φ(s, a'), ν^⋆⟩)(a)`. -/
def discountedBoltzmannOptPolicy (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d))
    (μ_vec : Fin d → MeasureTheory.SignedMeasure S) (B : ℝ) : S → A → ℝ :=
  discountedLogLinearPolicy φ (B • discountedOptQWeight M ζ μ_vec)

theorem discountedBoltzmannOptPolicy_def (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d))
    (μ_vec : Fin d → MeasureTheory.SignedMeasure S) (B : ℝ) :
    discountedBoltzmannOptPolicy M φ ζ μ_vec B =
      discountedLogLinearPolicy φ (B • discountedOptQWeight M ζ μ_vec) := by rfl

@[simp, grind =]
theorem discountedBoltzmannOptPolicy_apply (M : DiscountedMDP S A) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d))
    (μ_vec : Fin d → MeasureTheory.SignedMeasure S) (B : ℝ) (s : S) (a : A) :
    discountedBoltzmannOptPolicy M φ ζ μ_vec B s a =
      discountedLogLinearPolicy φ (B • discountedOptQWeight M ζ μ_vec) s a := by rfl

variable {M : DiscountedMDP S A} {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
  {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}

theorem IsDiscountedLinearMDP.discountedBoltzmannOptPolicy_eq_softmax_optQVal
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) (B : ℝ) (s : S) (a : A) :
    discountedBoltzmannOptPolicy M φ ζ μ_vec B s a =
      (Finset.univ : Finset A).softmax (fun a' ↦ B * discountedOptQVal M (s, a')) a := by
  rw [discountedBoltzmannOptPolicy_apply, discountedLogLinearPolicy_apply]
  congr 2; ext a'
  rw [inner_smul_right, hlin.discountedOptQVal_eq_linearQFunc (s, a'),
    discountedLinearQFunc_apply]

theorem IsDiscountedLinearMDP.discountedBoltzmannOptPolicy_mem_logLinearPolicyClass
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) {B : ℝ} (hB : 0 ≤ B) :
    discountedBoltzmannOptPolicy M φ ζ μ_vec B ∈ discountedLogLinearPolicyClass M φ B := by
  refine ⟨B • discountedOptQWeight M ζ μ_vec, ?_, rfl⟩
  rw [mem_discountedLogLinearParamSet_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB]
  exact (mul_le_mul_of_nonneg_left hlin.norm_discountedOptQWeight_le hB).trans_eq
    (mul_div_assoc B _ _).symm

/-- **Uniform pointwise suboptimality bound for the Boltzmann policy**: for `0 < B` and every
state `s : S`, `0 ≤ V^⋆(s) - V^{π_{Boltz}}_{Q^⋆}(s) ≤ log|A| / B`. -/
theorem discounted_boltzmann_opt_value_gap
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) {B : ℝ} (hB : 0 < B) (s : S) :
    0 ≤ discountedOptVVal M s -
        discountedProxyV (discountedOptQVal M) (discountedBoltzmannOptPolicy M φ ζ μ_vec B) s ∧
      discountedOptVVal M s -
        discountedProxyV (discountedOptQVal M) (discountedBoltzmannOptPolicy M φ ζ μ_vec B) s ≤
        Real.log (Fintype.card A) / B := by
  have hsum : discountedProxyV (discountedOptQVal M)
      (discountedBoltzmannOptPolicy M φ ζ μ_vec B) s =
      ∑ a : A, (Finset.univ : Finset A).softmax
        (fun a' ↦ B * discountedOptQVal M (s, a')) a * discountedOptQVal M (s, a) := by
    rw [discountedProxyV_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [hlin.discountedBoltzmannOptPolicy_eq_softmax_optQVal B s a]
  rw [discountedOptVVal_apply, hsum]
  exact boltzmann_softmax_gap_bounds (fun a ↦ discountedOptQVal M (s, a)) hB

private theorem discountedProxyV_optQVal_le_optVVal
    (M : DiscountedMDP S A) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (s : S) :
    discountedProxyV (discountedOptQVal M) π s ≤ discountedOptVVal M s := by
  rw [discountedProxyV_apply]
  calc ∑ a : A, π s a * discountedOptQVal M (s, a)
      ≤ ∑ a : A, π s a * discountedOptVVal M s :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (by
            rw [discountedOptVVal_apply]
            exact Finset.le_sup' (fun a' ↦ discountedOptQVal M (s, a')) (Finset.mem_univ a))
          (hπ.nonneg s a)
    _ = discountedOptVVal M s := by rw [← Finset.sum_mul, hπ.sum_eq_one s, one_mul]

theorem bddAbove_image_discountedProxyV_logLinearPolicyClass
    (M : DiscountedMDP S A) {φ : S × A → EuclideanSpace ℝ (Fin d)}
    (hφ : Measurable φ) (B : ℝ) (s : S) :
    BddAbove ((fun π ↦ discountedProxyV (discountedOptQVal M) π s) ''
      discountedLogLinearPolicyClass M φ B) :=
  ⟨discountedOptVVal M s, by
    rintro _ ⟨π, hπ_mem, rfl⟩
    exact discountedProxyV_optQVal_le_optVVal M
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hφ B hπ_mem) s⟩

/-- **Pointwise supremum suboptimality bound over `Pcal`**: for `0 < B` and all `s : S`,
`0 ≤ V^⋆(s) - sup_{π ∈ Pcal} V^π_{Q^⋆}(s) ≤ log|A| / B`. -/
theorem discounted_sSup_opt_value_gap
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) {B : ℝ} (hB : 0 < B) (s : S) :
    0 ≤ discountedOptVVal M s -
        sSup ((fun π ↦ discountedProxyV (discountedOptQVal M) π s) ''
          discountedLogLinearPolicyClass M φ B) ∧
      discountedOptVVal M s -
        sSup ((fun π ↦ discountedProxyV (discountedOptQVal M) π s) ''
          discountedLogLinearPolicyClass M φ B) ≤
        Real.log (Fintype.card A) / B := by
  let S_val : Set ℝ := (fun π ↦ discountedProxyV (discountedOptQVal M) π s) ''
    discountedLogLinearPolicyClass M φ B
  have hboltz_mem := hlin.discountedBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le
  have hne : S_val.Nonempty := ⟨_, ⟨_, hboltz_mem, rfl⟩⟩
  have hbdd := bddAbove_image_discountedProxyV_logLinearPolicyClass M hlin.measurable_φ B s
  have hgap := discounted_boltzmann_opt_value_gap hlin hB s
  refine ⟨?_, ?_⟩
  · have hsup_le : sSup S_val ≤ discountedOptVVal M s := csSup_le hne <| by
      rintro _ ⟨π, hπ_mem, rfl⟩
      exact discountedProxyV_optQVal_le_optVVal M
        (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M
          hlin.measurable_φ B hπ_mem) s
    change 0 ≤ discountedOptVVal M s - sSup S_val; linarith
  · have hle_sup : discountedProxyV (discountedOptQVal M)
        (discountedBoltzmannOptPolicy M φ ζ μ_vec B) s ≤ sSup S_val :=
      le_csSup hbdd ⟨_, hboltz_mem, rfl⟩
    change discountedOptVVal M s - sSup S_val ≤ _; linarith [hgap.2]

/-- **`ρ`-integrated suboptimality bound for the Boltzmann policy**: for `0 < B` and any
probability distribution `ρ` on `S`, `0 ≤ V^⋆(ρ) - V^{π_{Boltz}}_{Q^⋆}(ρ) ≤ log|A| / B`. -/
theorem discounted_boltzmann_opt_vInit_gap (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B) :
    0 ≤ discountedOptVInit M ρ -
        discountedProxyVInit ρ (discountedOptQVal M)
          (discountedBoltzmannOptPolicy M φ ζ μ_vec B) ∧
      discountedOptVInit M ρ -
        discountedProxyVInit ρ (discountedOptQVal M)
          (discountedBoltzmannOptPolicy M φ ζ μ_vec B) ≤
        Real.log (Fintype.card A) / B := by
  let πB := discountedBoltzmannOptPolicy M φ ζ μ_vec B
  have hπB : IsStationaryPolicy πB :=
    discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
      (hlin.discountedBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le)
  have hint_opt : Integrable (discountedOptVVal M) ρ :=
    integrable_of_meas_bdd ρ (measurable_discountedOptVVal M) fun s ↦ by
      rw [abs_of_nonneg (discountedOptVVal_nonneg M s)]; exact discountedOptVVal_le M s
  have hint_boltz : Integrable (discountedProxyV (discountedOptQVal M) πB) ρ :=
    integrable_of_meas_bdd ρ
      (measurable_discountedProxyV (measurable_discountedOptQVal M) hπB.measurable)
      fun s ↦ abs_discountedProxyV_le hπB fun a ↦ abs_discountedOptQVal_le M (s, a)
  rw [discountedOptVInit_def, discountedProxyVInit_def, ← integral_sub hint_opt hint_boltz]
  refine ⟨integral_nonneg fun s ↦ (discounted_boltzmann_opt_value_gap hlin hB s).1, ?_⟩
  exact (integral_mono (hint_opt.sub hint_boltz) (integrable_const _)
    fun s ↦ (discounted_boltzmann_opt_value_gap hlin hB s).2).trans_eq (by simp)

/-- **`ρ`-integrated suboptimality bound for any `ρ`-argmax policy**: if `π_tilde ∈ Pcal`
maximizes `V^π_{Q^⋆}(ρ)` over `Pcal` and `0 < B`, then
`0 ≤ V^⋆(ρ) - V^{π_tilde}_{Q^⋆}(ρ) ≤ log|A| / B`. -/
theorem discounted_rho_argmax_opt_value_gap (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B)
    {π_tilde : S → A → ℝ} (hπ_mem : π_tilde ∈ discountedLogLinearPolicyClass M φ B)
    (hmax : ∀ π ∈ discountedLogLinearPolicyClass M φ B,
      discountedProxyVInit ρ (discountedOptQVal M) π ≤
        discountedProxyVInit ρ (discountedOptQVal M) π_tilde) :
    0 ≤ discountedOptVInit M ρ - discountedProxyVInit ρ (discountedOptQVal M) π_tilde ∧
      discountedOptVInit M ρ - discountedProxyVInit ρ (discountedOptQVal M) π_tilde ≤
        Real.log (Fintype.card A) / B := by
  have hπ_stat : IsStationaryPolicy π_tilde :=
    discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B hπ_mem
  have hint_opt : Integrable (discountedOptVVal M) ρ :=
    integrable_of_meas_bdd ρ (measurable_discountedOptVVal M) fun s ↦ by
      rw [abs_of_nonneg (discountedOptVVal_nonneg M s)]; exact discountedOptVVal_le M s
  have hint_tilde : Integrable (discountedProxyV (discountedOptQVal M) π_tilde) ρ :=
    integrable_of_meas_bdd ρ
      (measurable_discountedProxyV (measurable_discountedOptQVal M) hπ_stat.measurable)
      fun s ↦ abs_discountedProxyV_le hπ_stat fun a ↦ abs_discountedOptQVal_le M (s, a)
  have hle_opt :
      discountedProxyVInit ρ (discountedOptQVal M) π_tilde ≤ discountedOptVInit M ρ := by
    rw [discountedProxyVInit_def, discountedOptVInit_def]
    exact integral_mono hint_tilde hint_opt
      fun s ↦ discountedProxyV_optQVal_le_optVVal M hπ_stat s
  have hboltz := discounted_boltzmann_opt_vInit_gap hlin ρ hB
  have hboltz_le := hmax (discountedBoltzmannOptPolicy M φ ζ μ_vec B)
    (hlin.discountedBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le)
  exact ⟨by linarith, by linarith [hboltz.2]⟩

end BoltzmannGap

private def ceMDP : DiscountedMDP Bool Bool where
  P := Kernel.const (Bool × Bool) (Measure.dirac false)
  isMarkov := inferInstance
  r sa := if sa.2 == false then (1 / 2 : ℝ) else 0
  measurable_r := Measurable.of_discrete
  r_nonneg sa := by cases sa.2 <;> norm_num
  r_le_one sa := by cases sa.2 <;> norm_num
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private def cePhi : Bool × Bool → EuclideanSpace ℝ (Fin 3)
  | (false, false) => WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
  | (false, true) => WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
  | (true, false) => WithLp.toLp 2 ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]
  | (true, true) => WithLp.toLp 2 ![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)]

private def ceZeta : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / (2 * Real.sqrt 2), 1 / (2 * Real.sqrt 2), 1 / (2 * Real.sqrt 2)]

private def ceMuVec : Fin 3 → MeasureTheory.SignedMeasure Bool :=
  ![Real.sqrt 2 • (Measure.dirac false).toSignedMeasure, 0, 0]

private theorem isDiscountedLinearMDP_ce :
    IsDiscountedLinearMDP ceMDP 3 cePhi ceZeta ceMuVec := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine
    { measurable_φ := Measurable.of_discrete
      norm_φ_le := fun sa ↦ ?_
      norm_ζ_le := ?_
      norm_μ_le := ?_
      r_linear := fun sa ↦ ?_
      P_linear := fun sa E hE ↦ ?_ }
  · have hnsq : ‖cePhi sa‖ ^ 2 = 1 := by
      rcases sa with ⟨_ | _, _ | _⟩ <;>
        · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp [cePhi, Real.norm_eq_abs, hsq2_sq]; norm_num
    nlinarith [norm_nonneg (cePhi sa)]
  · have hnsq : ‖ceZeta‖ ^ 2 ≤ (Real.sqrt (3 : ℕ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.sq_sqrt (Nat.cast_nonneg 3)]
      simp [ceZeta, Real.norm_eq_abs, mul_pow, hsq2_sq]; norm_num
    nlinarith [norm_nonneg ceZeta, Real.sqrt_nonneg (3 : ℕ)]
  · let jDirac : JordanDecomposition Bool :=
      ⟨Measure.dirac false, 0, Measure.MutuallySingular.zero_right⟩
    have hj_eq : (Measure.dirac false).toSignedMeasure.toJordanDecomposition = jDirac :=
      SignedMeasure.toJordanDecomposition_eq
        (by simp [jDirac, JordanDecomposition.toSignedMeasure])
    have htv0 : ((ceMuVec 0).totalVariation Set.univ).toReal = Real.sqrt 2 := by
      have hsmul : (ceMuVec 0).toJordanDecomposition = Real.sqrt 2 • jDirac := by
        simp [ceMuVec, SignedMeasure.toJordanDecomposition_smul_real, hj_eq]
      have htv_def : (ceMuVec 0).totalVariation =
          (ceMuVec 0).toJordanDecomposition.posPart +
            (ceMuVec 0).toJordanDecomposition.negPart := rfl
      rw [htv_def, hsmul, JordanDecomposition.real_smul_posPart_nonneg jDirac _ hsq2_pos.le,
        JordanDecomposition.real_smul_negPart_nonneg jDirac _ hsq2_pos.le]
      simp [jDirac, Real.coe_toNNReal _ hsq2_pos.le]
    have htv1 : ((ceMuVec 1).totalVariation Set.univ).toReal = 0 := by
      simp [ceMuVec, SignedMeasure.totalVariation_zero]
    have htv2 : ((ceMuVec 2).totalVariation Set.univ).toReal = 0 := by
      simp [ceMuVec, SignedMeasure.totalVariation_zero]
    rw [discountedSignedMeasureTVNorm_apply, Fin.sum_univ_three, htv0, htv1, htv2]
    have hsum : Real.sqrt 2 ^ 2 + 0 ^ 2 + 0 ^ 2 = (2 : ℝ) := by linarith [hsq2_sq]
    rw [hsum]; exact Real.sqrt_le_sqrt (by norm_num)
  · rcases sa with ⟨_ | _, _ | _⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [ceMDP, cePhi, ceZeta, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        RCLike.inner_apply, conj_trivial, mul_zero, add_zero, beq_self_eq_true, ↓reduceIte]
      field_simp [hsq2_pos.ne']; rw [hsq2_sq]; norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ceMDP, cePhi, ceZeta, RCLike.inner_apply]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [ceMDP, cePhi, ceZeta, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        RCLike.inner_apply, conj_trivial, mul_zero, add_zero, beq_self_eq_true, ↓reduceIte]
      field_simp [hsq2_pos.ne']; rw [hsq2_sq]; norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ceMDP, cePhi, ceZeta, RCLike.inner_apply]
  · rcases sa with ⟨_ | _, _ | _⟩ <;>
      · rw [Fin.sum_univ_three]
        simp only [ceMDP, Kernel.const_apply, cePhi, ceMuVec, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero,
          Measure.toSignedMeasure_apply_measurable hE, Measure.real_def]
        rw [← mul_assoc, div_mul_cancel₀ 1 hsq2_pos.ne', one_mul]

private theorem ceMDP_optVals :
    discountedOptVVal ceMDP false = 1 ∧ discountedOptQVal ceMDP (false, false) = 1 ∧
      discountedOptQVal ceMDP (false, true) = 1 / 2 ∧ discountedOptQVal ceMDP (true, false) = 1 ∧
      discountedOptQVal ceMDP (true, true) = 1 / 2 ∧ discountedOptVVal ceMDP true = 1 := by
  have hbell : ∀ sa, discountedOptQVal ceMDP sa =
      ceMDP.r sa + (1 / 2) * discountedOptVVal ceMDP false := fun sa ↦ by
    rw [discountedOptQVal_eq_bellmanOpt ceMDP sa]
    have hP : ceMDP.P sa = Measure.dirac false := rfl
    have hγ : ceMDP.γ = 1 / 2 := rfl
    rw [hP, hγ, integral_dirac]
  have hff : discountedOptQVal ceMDP (false, false) =
      1 / 2 + (1 / 2) * discountedOptVVal ceMDP false := by
    have hr : ceMDP.r (false, false) = 1 / 2 := rfl; simpa [hr] using hbell (false, false)
  have hft : discountedOptQVal ceMDP (false, true) =
      (1 / 2) * discountedOptVVal ceMDP false := by
    have hr : ceMDP.r (false, true) = 0 := rfl; simpa [hr] using hbell (false, true)
  have hvf_eq : discountedOptVVal ceMDP false =
      max (discountedOptQVal ceMDP (false, false)) (discountedOptQVal ceMDP (false, true)) := by
    rw [discountedOptVVal_apply]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) (max_le
      (Finset.le_sup' (fun a ↦ discountedOptQVal ceMDP (false, a)) (Finset.mem_univ false))
      (Finset.le_sup' (fun a ↦ discountedOptQVal ceMDP (false, a)) (Finset.mem_univ true)))
    cases a; exacts [le_max_left _ _, le_max_right _ _]
  have hvf : discountedOptVVal ceMDP false = 1 := by
    rw [hff, hft, max_eq_left (by linarith)] at hvf_eq; linarith
  have htf : discountedOptQVal ceMDP (true, false) = 1 := by
    have hr : ceMDP.r (true, false) = 1 / 2 := rfl
    have h := hbell (true, false); rw [hr, hvf] at h; linarith
  have htt : discountedOptQVal ceMDP (true, true) = 1 / 2 := by
    have hr : ceMDP.r (true, true) = 0 := rfl
    have h := hbell (true, true); rw [hr, hvf] at h; linarith
  have hvt : discountedOptVVal ceMDP true = 1 := by
    rw [discountedOptVVal_apply]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
    · cases a
      · simp [htf]
      · simp [htt]; norm_num
    · linarith [Finset.le_sup' (fun a ↦ discountedOptQVal ceMDP (true, a))
        (Finset.mem_univ false)]
  exact ⟨hvf, by linarith, by linarith, htf, htt, hvt⟩

/-- **Counterexample to the pointwise `ρ`-argmax bound outside `supp(ρ)`**: on `S = Bool`,
`A = Bool` with `d = 3`, `γ = 1 / 2`, `B = 10`, and `ρ = Measure.dirac false`, there exists a
valid `3`-dimensional discounted linear MDP in which a `ρ`-argmax policy `π_tilde ∈ Pcal` violates
the pointwise `log|A| / B` bound at `s = true`. -/
theorem exists_discounted_rho_argmax_pointwise_counterexample :
    ∃ (M : DiscountedMDP Bool Bool) (φ : Bool × Bool → EuclideanSpace ℝ (Fin 3))
      (ζ : EuclideanSpace ℝ (Fin 3)) (μ_vec : Fin 3 → MeasureTheory.SignedMeasure Bool)
      (π_tilde : Bool → Bool → ℝ),
      M.γ = 1 / 2 ∧ IsDiscountedLinearMDP M 3 φ ζ μ_vec ∧
      π_tilde ∈ discountedLogLinearPolicyClass M φ 10 ∧
      (∀ π ∈ discountedLogLinearPolicyClass M φ 10,
        discountedProxyVInit (Measure.dirac false) (discountedOptQVal M) π ≤
          discountedProxyVInit (Measure.dirac false) (discountedOptQVal M) π_tilde) ∧
      Real.log (Fintype.card Bool) / 10 <
        discountedOptVVal M true - discountedProxyV (discountedOptQVal M) π_tilde true := by
  obtain ⟨_, hqff, hqft, hqtf, hqtt, hvt⟩ := ceMDP_optVals
  let R : ℝ := 10 * Real.sqrt 3 / (1 - ceMDP.γ)
  have hR_eq : R = 20 * Real.sqrt 3 := by simp only [R, ceMDP]; ring
  have hR_nn : 0 ≤ R := by rw [hR_eq]; positivity
  let wStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, R, 0]
  have hwStar_mem : wStar ∈ discountedLogLinearParamSet ceMDP 3 10 := by
    rw [mem_discountedLogLinearParamSet_iff]
    have hnsq : ‖wStar‖ ^ 2 = R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [wStar]
    nlinarith [norm_nonneg wStar]
  let πStar : Bool → Bool → ℝ := discountedLogLinearPolicy cePhi wStar
  refine ⟨ceMDP, cePhi, ceZeta, ceMuVec, πStar, rfl, isDiscountedLinearMDP_ce,
    ⟨wStar, hwStar_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw_mem, rfl⟩
    rw [mem_discountedLogLinearParamSet_iff] at hw_mem
    have hw1_le : w.ofLp 1 ≤ R := by
      have h1 : ‖w.ofLp 1‖ ^ 2 = w.ofLp 1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have hsq : w.ofLp 1 ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        linarith [sq_nonneg ‖w.ofLp 0‖, sq_nonneg ‖w.ofLp 2‖, h1]
      have hle : w.ofLp 1 ^ 2 ≤ R ^ 2 := hsq.trans (by nlinarith [norm_nonneg w, hw_mem])
      have habs : |w.ofLp 1| ≤ R := by nlinarith [abs_nonneg (w.ofLp 1), sq_abs (w.ofLp 1)]
      exact (le_abs_self _).trans habs
    have hval_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
        discountedProxyVInit (Measure.dirac false) (discountedOptQVal ceMDP)
          (discountedLogLinearPolicy cePhi u) =
          1 / 2 + (1 / 2) * (1 / (1 + Real.exp (-(Real.sqrt 2 * u.ofLp 1)))) := fun u ↦ by
      rw [discountedProxyVInit_def, integral_dirac, discountedProxyV_apply, Fintype.sum_bool,
        hqff, hqft]
      have hstat := isStationaryPolicy_discountedLogLinearPolicy (S := Bool) (A := Bool)
        isDiscountedLinearMDP_ce.measurable_φ u
      have hsum := hstat.sum_eq_one false
      rw [Fintype.sum_bool] at hsum
      have hp_eq : discountedLogLinearPolicy cePhi u false false =
          1 / (1 + Real.exp (-(Real.sqrt 2 * u.ofLp 1))) := by
        rw [discountedLogLinearPolicy_apply, Finset.softmax_apply]
        simp only [Fintype.sum_bool]
        have hin_ff : inner ℝ (cePhi (false, false)) u =
            (u.ofLp 0 + u.ofLp 1) / Real.sqrt 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [cePhi, RCLike.inner_apply]; ring
        have hin_ft : inner ℝ (cePhi (false, true)) u =
            (u.ofLp 0 - u.ofLp 1) / Real.sqrt 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [cePhi, RCLike.inner_apply]; ring
        rw [hin_ff, hin_ft]
        have hexp_diff : (u.ofLp 0 - u.ofLp 1) / Real.sqrt 2 =
            (u.ofLp 0 + u.ofLp 1) / Real.sqrt 2 + (-(Real.sqrt 2 * u.ofLp 1)) := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hne]; rw [hsq2]; ring
        rw [hexp_diff, Real.exp_add]
        have hexp_pos : 0 < Real.exp ((u.ofLp 0 + u.ofLp 1) / Real.sqrt 2) := Real.exp_pos _
        field_simp [hexp_pos.ne', (by positivity :
          0 < 1 + Real.exp (-(Real.sqrt 2 * u.ofLp 1))).ne']
        ring
      linarith
    rw [hval_eq w, hval_eq wStar]
    have hwStar1 : wStar.ofLp 1 = R := rfl
    rw [hwStar1]
    have hexp_le : Real.exp (-(Real.sqrt 2 * R)) ≤ Real.exp (-(Real.sqrt 2 * w.ofLp 1)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hw1_le (Real.sqrt_nonneg 2)])
    have hdiv_le : 1 / (1 + Real.exp (-(Real.sqrt 2 * w.ofLp 1))) ≤
        1 / (1 + Real.exp (-(Real.sqrt 2 * R))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  · have hin_tf : inner ℝ (cePhi (true, false)) wStar = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [cePhi, wStar]
    have hin_tt : inner ℝ (cePhi (true, true)) wStar = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [cePhi, wStar]
    have hp_tf : πStar true false = 1 / 2 := by
      simp only [πStar, discountedLogLinearPolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
        hin_tf, hin_tt, Real.exp_zero]; norm_num
    have hp_tt : πStar true true = 1 / 2 := by
      simp only [πStar, discountedLogLinearPolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
        hin_tf, hin_tt, Real.exp_zero]; norm_num
    have hproxy_true : discountedProxyV (discountedOptQVal ceMDP) πStar true = 3 / 4 := by
      rw [discountedProxyV_apply, Fintype.sum_bool, hp_tf, hp_tt, hqtf, hqtt]; norm_num
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    rw [Fintype.card_bool, Nat.cast_ofNat, hvt, hproxy_true]; linarith

/-! ### 5. Elliptical-Potential Value-Difference Bound -/

section ValueDiffBound
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Infinite-horizon linear information-gain dimension
`d_γ(reg) = d * log(1 + T / (d * reg * (1 - γ)^2))`. -/
def discountedLinearInfoDim (M : DiscountedMDP S A) (d T : ℕ) (reg : ℝ) : ℝ :=
  (d : ℝ) * Real.log (1 + (T : ℝ) / ((d : ℝ) * reg * (1 - M.γ) ^ 2))

theorem discountedLinearInfoDim_def (M : DiscountedMDP S A) (d T : ℕ) (reg : ℝ) :
    discountedLinearInfoDim M d T reg =
      (d : ℝ) * Real.log (1 + (T : ℝ) / ((d : ℝ) * reg * (1 - M.γ) ^ 2)) := by rfl

@[simp, grind =]
theorem discountedLinearInfoDim_apply (M : DiscountedMDP S A) (d T : ℕ) (reg : ℝ) :
    discountedLinearInfoDim M d T reg =
      (d : ℝ) * Real.log (1 + (T : ℝ) / ((d : ℝ) * reg * (1 - M.γ) ^ 2)) := by rfl

theorem discountedLinearInfoDim_nonneg (M : DiscountedMDP S A) (d T : ℕ) {reg : ℝ}
    (hreg : 0 ≤ reg) : 0 ≤ discountedLinearInfoDim M d T reg := by
  rw [discountedLinearInfoDim_apply]
  exact mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

variable [Fintype A]

/-- Discounted visitation feature vector `x(π) = (1 / (1 - γ)) • ∫ φ(sa) ∂d^π_ρ ∈ ℝ^d`. -/
def discountedPolicyFeatureVec (M : DiscountedMDP S A) (ρ : Measure S) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (1 - M.γ)) • ∫ sa, φ sa ∂(discountedVisitationMeasure M ρ π hπ)

theorem discountedPolicyFeatureVec_def (M : DiscountedMDP S A) (ρ : Measure S) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    discountedPolicyFeatureVec M ρ φ π hπ =
      (1 / (1 - M.γ)) • ∫ sa, φ sa ∂(discountedVisitationMeasure M ρ π hπ) := by rfl

@[simp, grind =]
theorem discountedPolicyFeatureVec_apply (M : DiscountedMDP S A) (ρ : Measure S) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    discountedPolicyFeatureVec M ρ φ π hπ =
      (1 / (1 - M.γ)) • ∫ sa, φ sa ∂(discountedVisitationMeasure M ρ π hπ) := by rfl

theorem norm_discountedPolicyFeatureVec_le (M : DiscountedMDP S A) (ρ : Measure S)
    [IsProbabilityMeasure ρ] {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
    (hφ_meas : Measurable φ) (hφ_norm : ∀ sa, ‖φ sa‖ ≤ 1) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : ‖discountedPolicyFeatureVec M ρ φ π hπ‖ ≤ 1 / (1 - M.γ) := by
  let ν := discountedVisitationMeasure M ρ π hπ
  have hφ_int : Integrable φ ν :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hφ_norm)
  have hint_le : ‖∫ sa, φ sa ∂ν‖ ≤ 1 :=
    (norm_integral_le_integral_norm φ).trans
      ((integral_mono hφ_int.norm (integrable_const 1) hφ_norm).trans_eq (by simp [ν]))
  rw [discountedPolicyFeatureVec_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr M.one_sub_γ_pos.le)]
  exact mul_le_of_le_one_right (one_div_nonneg.mpr M.one_sub_γ_pos.le) hint_le

end ValueDiffBound

private theorem abs_inner_le_sqrt_mahalanobisSq_mul {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (x w : EuclideanSpace ℝ (Fin d)) :
    |inner ℝ x w| ≤ Real.sqrt (mahalanobisSq A w) * Real.sqrt (mahalanobisSq A⁻¹ x) := by
  have hunit : IsUnit A.det := hA.det_pos.ne'.isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hsymm : Aᵀ = A := hA.isHermitian
  have hquad : ∀ s : ℝ,
      0 ≤ mahalanobisSq A w - 2 * s * inner ℝ x w + s ^ 2 * mahalanobisSq A⁻¹ x := fun s ↦ by
    let v : Fin d → ℝ := w.ofLp - s • (A⁻¹ *ᵥ x.ofLp)
    have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := hA.posSemidef.dotProduct_mulVec_nonneg v
    have hAv : A *ᵥ v = A *ᵥ w.ofLp - s • x.ofLp := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul,
        Matrix.one_mulVec]
    have hcross1 : w.ofLp ⬝ᵥ x.ofLp = inner ℝ x w := by
      rw [PiLp.inner_apply]; simp [dotProduct, RCLike.inner_apply, mul_comm]
    have hcross2 : (A⁻¹ *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ w.ofLp) = inner ℝ x w := by
      calc (A⁻¹ *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ w.ofLp)
          = (A *ᵥ w.ofLp) ⬝ᵥ (A⁻¹ *ᵥ x.ofLp) := dotProduct_comm _ _
        _ = (w.ofLp ᵥ* A) ⬝ᵥ (A⁻¹ *ᵥ x.ofLp) := by
            nth_rw 1 [← hsymm]; rw [Matrix.mulVec_transpose]
        _ = ((w.ofLp ᵥ* A) ᵥ* A⁻¹) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = inner ℝ x w := by rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one, hcross1]
    have hcross3 : (A⁻¹ *ᵥ x.ofLp) ⬝ᵥ x.ofLp = mahalanobisSq A⁻¹ x := by
      rw [mahalanobisSq_apply, dotProduct_comm]
    have hexp : v ⬝ᵥ (A *ᵥ v) =
        mahalanobisSq A w - 2 * s * inner ℝ x w + s ^ 2 * mahalanobisSq A⁻¹ x := by
      rw [hAv]
      simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, mahalanobisSq_apply, hcross1, hcross2, hcross3]; ring
    linarith
  have ha_nn : 0 ≤ mahalanobisSq A w := mahalanobisSq_nonneg hA.posSemidef w
  have hb_nn : 0 ≤ mahalanobisSq A⁻¹ x := mahalanobisSq_nonneg hA.inv.posSemidef x
  have hsq : (inner ℝ x w) ^ 2 ≤ mahalanobisSq A w * mahalanobisSq A⁻¹ x := by
    rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · rw [← hb0, mul_zero]; by_contra hne
      have hc_ne : inner ℝ x w ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hq := hquad ((mahalanobisSq A w + 1) / (2 * inner ℝ x w))
      rw [← hb0, mul_zero, add_zero] at hq
      have hsimp : 2 * ((mahalanobisSq A w + 1) / (2 * inner ℝ x w)) * inner ℝ x w =
          mahalanobisSq A w + 1 := by field_simp [hc_ne]
      linarith
    · have hmul_b := mul_le_mul_of_nonneg_right (hquad (inner ℝ x w / mahalanobisSq A⁻¹ x))
        hb_pos.le
      have hsimp : (mahalanobisSq A w -
          2 * (inner ℝ x w / mahalanobisSq A⁻¹ x) * inner ℝ x w +
          (inner ℝ x w / mahalanobisSq A⁻¹ x) ^ 2 * mahalanobisSq A⁻¹ x) *
            mahalanobisSq A⁻¹ x =
          mahalanobisSq A w * mahalanobisSq A⁻¹ x - (inner ℝ x w) ^ 2 := by
        field_simp [hb_pos.ne']; ring
      linarith
  calc |inner ℝ x w|
      = Real.sqrt ((inner ℝ x w) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (mahalanobisSq A w * mahalanobisSq A⁻¹ x) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (mahalanobisSq A w) * Real.sqrt (mahalanobisSq A⁻¹ x) := Real.sqrt_mul ha_nn _

private theorem mahalanobisSq_seqGramMatrix_eq {d : ℕ} (reg : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (seqGramMatrix (reg • 1) x t) w =
      reg * ‖w‖ ^ 2 + ∑ i ∈ Finset.range t, (inner ℝ (x i) w) ^ 2 := by
  rw [mahalanobisSq_apply, seqGramMatrix_eq, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  · rw [PiLp.norm_sq_eq_of_L2]; congr 1
    simp only [dotProduct, Real.norm_eq_abs]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq_abs, sq]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : Matrix.vecMulVec (x i).ofLp (x i).ofLp *ᵥ w.ofLp =
        ((x i).ofLp ⬝ᵥ w.ofLp) • (x i).ofLp := by
      ext j
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hin : (x i).ofLp ⬝ᵥ w.ofLp = inner ℝ (x i) w := by
      rw [PiLp.inner_apply]; simp [dotProduct, RCLike.inner_apply, mul_comm]
    rw [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm w.ofLp (x i).ofLp, hin, sq]

private theorem sq_integral_le_integral_sq_of_prob {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
  let m : ℝ := ∫ x, g x ∂μ
  have hg_int : Integrable g μ := integrable_of_meas_bdd μ hg_meas hC
  have hg2_int : Integrable (fun x ↦ (g x) ^ 2) μ := by
    refine integrable_of_meas_bdd μ (hg_meas.pow_const 2) (C := C ^ 2) fun x ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have hCx : |g x| ≤ |C| := (hC x).trans (le_abs_self C)
    nlinarith [sq_abs (g x), sq_abs C, abs_nonneg (g x)]
  have hvar_nn : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : Integrable (fun x ↦ 2 * m * g x) μ := hg_int.const_mul (2 * m)
  have h2 : Integrable (fun _ : X ↦ m ^ 2) μ := integrable_const (m ^ 2)
  have hsub : ∀ x, (g x - m) ^ 2 = (g x ^ 2 - 2 * m * g x) + m ^ 2 := fun _ ↦ by ring
  simp_rw [hsub] at hvar_nn
  have hlin1 : ∫ x, ((g x ^ 2 - 2 * m * g x) + m ^ 2) ∂μ =
      (∫ x, (g x ^ 2 - 2 * m * g x) ∂μ) + ∫ _ : X, m ^ 2 ∂μ :=
    integral_add (hg2_int.sub h1) h2
  have hlin2 : ∫ x, (g x ^ 2 - 2 * m * g x) ∂μ =
      (∫ x, g x ^ 2 ∂μ) - ∫ x, 2 * m * g x ∂μ :=
    integral_sub hg2_int h1
  rw [hlin1, hlin2, integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
  change m ^ 2 ≤ _; linarith

/-- **Cumulative value-difference bound for infinite-horizon linear MDPs**:
for any probability distribution `ρ`, sequence `f_seq` in `discountedLinearQClass M φ`,
stationary policies `π_seq`, and `0 < η`, `0 < reg`, the cumulative gap
`∑_{t < T} |V^{π_t}_{f_t}(ρ) - V^{π_t}(ρ)|` is bounded by the weighted squared Bellman errors
under past visitation measures plus the elliptical information-gain terms. -/
theorem discounted_linear_value_diff_bound
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]
    {M : DiscountedMDP S A} {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
    {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (T : ℕ) (f_seq : ℕ → S × A → ℝ) (hf : ∀ t < T, f_seq t ∈ discountedLinearQClass M φ)
    (π_seq : ℕ → S → A → ℝ) (hπ : ∀ t < T, IsStationaryPolicy (π_seq t))
    {η reg : ℝ} (hη : 0 < η) (hreg : 0 < reg) :
    ∑ t : Fin T,
        |discountedProxyVInit ρ (f_seq t.1) (π_seq t.1) -
          discountedVInit M ρ (π_seq t.1) (hπ t.1 t.2)| ≤
      (η / (1 - M.γ)) *
          ∑ t : Fin T, ∑ i : Fin t.1,
            (∫ sa, discountedSqBellmanErr M (f_seq t.1) sa (π_seq t.1)
              ∂(discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 (i.2.trans t.2)))) +
        (7 / (1 - M.γ) + 1 / (η * (1 - M.γ))) * discountedLinearInfoDim M d T reg +
        3 * (T : ℝ) * (d : ℝ) * reg / (2 * (1 - M.γ)) := by
  classical
  have h1mγ : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hf_meas : ∀ t : Fin T, Measurable (f_seq t.1) :=
    fun t ↦ measurable_of_mem_discountedLinearQClass hlin.measurable_φ (hf t.1 t.2)
  have hf_bdd : ∀ (t : Fin T) (sa : S × A), |f_seq t.1 sa| ≤ 1 / (1 - M.γ) :=
    fun t ↦ abs_le_of_mem_discountedLinearQClass (hf t.1 t.2)
  have hv_meas : ∀ t : Fin T, Measurable (discountedProxyV (f_seq t.1) (π_seq t.1)) :=
    fun t ↦ measurable_discountedProxyV (hf_meas t) (hπ t.1 t.2).measurable
  have hv_bdd : ∀ (t : Fin T) (s : S),
      |discountedProxyV (f_seq t.1) (π_seq t.1) s| ≤ 1 / (1 - M.γ) :=
    fun t s ↦ abs_discountedProxyV_le (hπ t.1 t.2) fun a ↦ hf_bdd t (s, a)
  let θ_choose : ∀ t : Fin T, EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (mem_discountedLinearQClass_iff.mp (hf t.1 t.2)).choose
  have hθ_mem : ∀ t : Fin T, θ_choose t ∈ discountedLinearQParamSet M φ :=
    fun t ↦ (mem_discountedLinearQClass_iff.mp (hf t.1 t.2)).choose_spec.1
  have hθ_eq : ∀ t : Fin T, discountedLinearQFunc φ (θ_choose t) = f_seq t.1 :=
    fun t ↦ (mem_discountedLinearQClass_iff.mp (hf t.1 t.2)).choose_spec.2
  let W_fin : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦
    θ_choose t - ζ -
      M.γ • discountedSignedMeasureVec μ_vec (discountedProxyV (f_seq t.1) (π_seq t.1))
  have hW_norm : ∀ t : Fin T, ‖W_fin t‖ ≤ 3 * Real.sqrt d / (1 - M.γ) := fun t ↦ by
    have hvec_le : ‖discountedSignedMeasureVec μ_vec
        (discountedProxyV (f_seq t.1) (π_seq t.1))‖ ≤ (1 / (1 - M.γ)) * Real.sqrt d :=
      (norm_discountedSignedMeasureVec_le μ_vec (hv_meas t) (one_div_nonneg.mpr h1mγ.le)
        (hv_bdd t)).trans
        (mul_le_mul_of_nonneg_left hlin.norm_μ_le (one_div_nonneg.mpr h1mγ.le))
    calc ‖W_fin t‖
        ≤ ‖θ_choose t‖ + ‖ζ‖ +
            M.γ * ‖discountedSignedMeasureVec μ_vec
              (discountedProxyV (f_seq t.1) (π_seq t.1))‖ := by
          have h1 := norm_sub_le (θ_choose t - ζ)
            (M.γ • discountedSignedMeasureVec μ_vec (discountedProxyV (f_seq t.1) (π_seq t.1)))
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.γ_nonneg] at h1
          linarith [norm_sub_le (θ_choose t) ζ]
      _ ≤ Real.sqrt d / (1 - M.γ) + Real.sqrt d + M.γ * ((1 / (1 - M.γ)) * Real.sqrt d) :=
          add_le_add (add_le_add
            (mem_discountedLinearQParamSet_iff.mp (hθ_mem t)).1 hlin.norm_ζ_le)
            (mul_le_mul_of_nonneg_left hvec_le M.γ_nonneg)
      _ = 2 * Real.sqrt d / (1 - M.γ) := by have := M.one_sub_γ_ne_zero; field_simp; ring
      _ ≤ 3 * Real.sqrt d / (1 - M.γ) :=
          div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg d]) h1mγ.le
  let x_seq : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦
    if hs : s < T then discountedPolicyFeatureVec M ρ φ (π_seq s) (hπ s hs) else 0
  have hx_norm : ∀ s < T, ‖x_seq s‖ ≤ 1 / (1 - M.γ) := fun s hs ↦ by
    simp only [x_seq, hs, ↓reduceDIte]
    exact norm_discountedPolicyFeatureVec_le M ρ hlin.measurable_φ hlin.norm_φ_le
      (π_seq s) (hπ s hs)
  have hbell_inner : ∀ (t : Fin T) (sa : S × A),
      f_seq t.1 sa - discountedBellmanOp M (π_seq t.1) (f_seq t.1) sa =
        inner ℝ (φ sa) (W_fin t) := fun t sa ↦ by
    have hft : f_seq t.1 sa = inner ℝ (φ sa) (θ_choose t) := by
      rw [← hθ_eq t, discountedLinearQFunc_apply]
    rw [hft, discountedBellmanOp_apply, hlin.r_linear sa,
      hlin.integral_P_eq_inner sa (hv_meas t) ⟨1 / (1 - M.γ), hv_bdd t⟩]
    simp only [W_fin, inner_sub_right, inner_smul_right]; ring
  have hinner_vis : ∀ (i t : Fin T),
      inner ℝ (x_seq i.1) (W_fin t) = (1 / (1 - M.γ)) *
        ∫ sa, (f_seq t.1 sa - discountedBellmanOp M (π_seq t.1) (f_seq t.1) sa)
          ∂(discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 i.2)) := fun i t ↦ by
    let ν := discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 i.2)
    have hφ_int : Integrable φ ν :=
      Integrable.of_bound hlin.measurable_φ.aestronglyMeasurable 1
        (Filter.Eventually.of_forall hlin.norm_φ_le)
    have hcomm := (innerSL ℝ (W_fin t)).integral_comp_comm hφ_int
    simp only [x_seq, i.2, ↓reduceDIte, discountedPolicyFeatureVec_apply, inner_smul_left,
      conj_trivial]
    rw [real_inner_comm (W_fin t) _]
    change (1 / (1 - M.γ)) * innerSL ℝ (W_fin t) (∫ sa, φ sa ∂ν) = _
    rw [← hcomm]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ ?_)
    change inner ℝ (W_fin t) (φ sa) =
      f_seq t.1 sa - discountedBellmanOp M (π_seq t.1) (f_seq t.1) sa
    rw [real_inner_comm, hbell_inner t sa]
  have hdiff_eq : ∀ t : Fin T,
      discountedProxyVInit ρ (f_seq t.1) (π_seq t.1) -
        discountedVInit M ρ (π_seq t.1) (hπ t.1 t.2) = inner ℝ (x_seq t.1) (W_fin t) := fun t ↦ by
    rw [discountedProxyVInit_sub_discountedVInit M ρ (π_seq t.1) (hπ t.1 t.2)
      (hf_meas t) ⟨1 / (1 - M.γ), hf_bdd t⟩, hinner_vis t t]
  have hdiff_abs_le : ∀ t : Fin T, |inner ℝ (x_seq t.1) (W_fin t)| ≤ 2 / (1 - M.γ) := fun t ↦ by
    rw [← hdiff_eq t]
    have hpv_int : Integrable (discountedProxyV (f_seq t.1) (π_seq t.1)) ρ :=
      integrable_of_meas_bdd ρ (hv_meas t) (hv_bdd t)
    have hpv_le : |discountedProxyVInit ρ (f_seq t.1) (π_seq t.1)| ≤ 1 / (1 - M.γ) := by
      rw [discountedProxyVInit_def]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono hpv_int.abs (integrable_const _) (hv_bdd t)).trans_eq (by simp))
    have hv_int : Integrable (discountedVVal M (π_seq t.1) (hπ t.1 t.2)) ρ :=
      integrable_of_meas_bdd ρ (measurable_discountedVVal M (π_seq t.1) (hπ t.1 t.2)) fun s ↦ by
        rw [abs_of_nonneg (discountedVVal_nonneg M (π_seq t.1) (hπ t.1 t.2) s)]
        exact discountedVVal_le M (π_seq t.1) (hπ t.1 t.2) s
    have hv_abs : |discountedVInit M ρ (π_seq t.1) (hπ t.1 t.2)| ≤ 1 / (1 - M.γ) := by
      rw [abs_of_nonneg (by
        rw [discountedVInit_def]
        exact integral_nonneg (discountedVVal_nonneg M (π_seq t.1) (hπ t.1 t.2))),
        discountedVInit_def]
      exact (integral_mono hv_int (integrable_const _)
        (discountedVVal_le M (π_seq t.1) (hπ t.1 t.2))).trans_eq (by simp)
    exact (abs_sub _ _).trans ((add_le_add hpv_le hv_abs).trans_eq (by ring))
  have hinner_sq_le : ∀ (t : Fin T) (i : Fin t.1),
      (inner ℝ (x_seq i.1) (W_fin t)) ^ 2 ≤ (1 / (1 - M.γ)) ^ 2 *
        ∫ sa, discountedSqBellmanErr M (f_seq t.1) sa (π_seq t.1)
          ∂(discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 (i.2.trans t.2))) := fun t i ↦ by
    let iT : Fin T := ⟨i.1, i.2.trans t.2⟩
    let ν := discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 iT.2)
    let g : S × A → ℝ := fun sa ↦ f_seq t.1 sa - discountedBellmanOp M (π_seq t.1) (f_seq t.1) sa
    have hg_meas : Measurable g :=
      (hf_meas t).sub (measurable_discountedBellmanOp M (hπ t.1 t.2) (hf_meas t))
    have hg_bdd : ∀ sa, |g sa| ≤ 2 / (1 - M.γ) := fun sa ↦ by
      have hbell_mem := hlin.discountedBellmanOp_mem_linearQClass (hπ t.1 t.2) (hf t.1 t.2)
      exact (abs_sub _ _).trans ((add_le_add (hf_bdd t sa)
        (abs_le_of_mem_discountedLinearQClass hbell_mem sa)).trans_eq (by ring))
    have hsq_eq : (fun sa ↦ (g sa) ^ 2) =
        fun sa ↦ discountedSqBellmanErr M (f_seq t.1) sa (π_seq t.1) := funext fun sa ↦ by
      rw [discountedSqBellmanErr_apply]; dsimp only [g]; ring
    change (inner ℝ (x_seq iT.1) (W_fin t)) ^ 2 ≤ _
    rw [hinner_vis iT t, mul_pow, ← hsq_eq]
    exact mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq_of_prob ν hg_meas hg_bdd)
      (sq_nonneg _)
  let Λ : ℕ → Matrix (Fin d) (Fin d) ℝ := seqGramMatrix (reg • 1) x_seq
  have hΛ_posDef : ∀ s : ℕ, (Λ s).PosDef :=
    seqGramMatrix_posDef (Matrix.PosDef.one.smul hreg) x_seq
  let u : Fin T → ℝ := fun t ↦ mahalanobisSq (Λ t.1)⁻¹ (x_seq t.1)
  have hu_nn : ∀ t : Fin T, 0 ≤ u t :=
    fun t ↦ mahalanobisSq_nonneg (hΛ_posDef t.1).inv.posSemidef (x_seq t.1)
  have hpot_sum : ∑ t : Fin T, min 1 (u t) ≤ 2 * discountedLinearInfoDim M d T reg := by
    have hsum_eq : (∑ t : Fin T, min 1 (u t)) =
        ∑ s ∈ Finset.range T, min 1 (mahalanobisSq (Λ s)⁻¹ (x_seq s)) :=
      Fin.sum_univ_eq_sum_range (fun s ↦ min 1 (mahalanobisSq (Λ s)⁻¹ (x_seq s))) T
    rw [hsum_eq]
    have hridge := sum_min_one_mahalanobisSq_ridge_le hreg hx_norm
    have harg : (T : ℝ) * (1 / (1 - M.γ)) ^ 2 / ((d : ℝ) * reg) =
        (T : ℝ) / ((d : ℝ) * reg * (1 - M.γ) ^ 2) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, mul_comm ((1 - M.γ) ^ 2)]
    rw [harg] at hridge
    simpa only [discountedLinearInfoDim_apply, mul_assoc] using hridge
  let A_t : Fin T → ℝ := fun t ↦
    Real.sqrt reg * (3 * Real.sqrt d / (1 - M.γ)) +
      Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2)
  have hterm_split : ∀ t : Fin T, |inner ℝ (x_seq t.1) (W_fin t)| ≤
      A_t t * Real.sqrt (min 1 (u t)) +
        (if 1 < u t then (2 / (1 - M.γ)) * min 1 (u t) else 0) := fun t ↦ by
    by_cases hle : u t ≤ 1
    · simp only [not_lt.mpr hle, ↓reduceIte, add_zero, min_eq_right hle]
      refine (abs_inner_le_sqrt_mahalanobisSq_mul (hΛ_posDef t.1) (x_seq t.1) (W_fin t)).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have hsum_fin : (∑ i ∈ Finset.range t.1, (inner ℝ (x_seq i) (W_fin t)) ^ 2) =
          ∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2 :=
        (Fin.sum_univ_eq_sum_range (fun i ↦ (inner ℝ (x_seq i) (W_fin t)) ^ 2) t.1).symm
      rw [mahalanobisSq_seqGramMatrix_eq reg x_seq t.1 (W_fin t), hsum_fin]
      have ha1 : reg * ‖W_fin t‖ ^ 2 ≤ reg * (3 * Real.sqrt d / (1 - M.γ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hW_norm t, norm_nonneg (W_fin t)]) hreg.le
      let S_t : ℝ := ∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2
      have hSt_nn : 0 ≤ S_t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc Real.sqrt (reg * ‖W_fin t‖ ^ 2 + S_t)
          ≤ Real.sqrt (reg * (3 * Real.sqrt d / (1 - M.γ)) ^ 2 + S_t) :=
            Real.sqrt_le_sqrt (by linarith)
        _ ≤ Real.sqrt (reg * (3 * Real.sqrt d / (1 - M.γ)) ^ 2) + Real.sqrt S_t := by
            have h1nn : 0 ≤ reg * (3 * Real.sqrt d / (1 - M.γ)) ^ 2 := by positivity
            have hrhs_nn : 0 ≤ Real.sqrt (reg * (3 * Real.sqrt d / (1 - M.γ)) ^ 2) +
                Real.sqrt S_t := by positivity
            rw [← Real.sqrt_sq hrhs_nn]
            refine Real.sqrt_le_sqrt ?_
            have hprod : 0 ≤ Real.sqrt (reg * (3 * Real.sqrt d / (1 - M.γ)) ^ 2) *
                Real.sqrt S_t := by positivity
            nlinarith [Real.sq_sqrt h1nn, Real.sq_sqrt hSt_nn]
        _ = A_t t := by
            dsimp only [A_t, S_t]
            rw [Real.sqrt_mul hreg.le, Real.sqrt_sq (div_nonneg (by positivity) h1mγ.le)]
    · have hgt : 1 < u t := lt_of_not_ge hle
      have hA_nn : 0 ≤ A_t t * Real.sqrt 1 := by dsimp only [A_t]; positivity
      simp only [hgt, ↓reduceIte, min_eq_left hgt.le, mul_one]
      linarith [hdiff_abs_le t]
  let S_bell : ℝ := ∑ t : Fin T, ∑ i : Fin t.1,
    ∫ sa, discountedSqBellmanErr M (f_seq t.1) sa (π_seq t.1)
      ∂(discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 (i.2.trans t.2)))
  have hS_bell_nn : 0 ≤ S_bell := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun sa ↦ discountedSqBellmanErr_nonneg M (f_seq t.1) sa (π_seq t.1)
  let d_info : ℝ := discountedLinearInfoDim M d T reg
  have hd_info_nn : 0 ≤ d_info := discountedLinearInfoDim_nonneg M d T hreg.le
  have hpart_b : (∑ t : Fin T, if 1 < u t then (2 / (1 - M.γ)) * min 1 (u t) else 0) ≤
      (4 / (1 - M.γ)) * d_info := by
    calc (∑ t : Fin T, if 1 < u t then (2 / (1 - M.γ)) * min 1 (u t) else 0)
        ≤ ∑ t : Fin T, (2 / (1 - M.γ)) * min 1 (u t) := Finset.sum_le_sum fun t _ ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (le_min zero_le_one (hu_nn t))
      _ ≤ (2 / (1 - M.γ)) * (2 * d_info) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hpot_sum (by positivity)
      _ = (4 / (1 - M.γ)) * d_info := by ring
  have hpart_a : (∑ t : Fin T, A_t t * Real.sqrt (min 1 (u t))) ≤
      3 * (T : ℝ) * (d : ℝ) * reg / (2 * (1 - M.γ)) +
        (3 / (1 - M.γ) + 1 / (η * (1 - M.γ))) * d_info + (η / (1 - M.γ)) * S_bell := by
    have hsplit_a : (∑ t : Fin T, A_t t * Real.sqrt (min 1 (u t))) =
        (∑ t : Fin T, (Real.sqrt reg * (3 * Real.sqrt d / (1 - M.γ))) *
            Real.sqrt (min 1 (u t))) +
          ∑ t : Fin T, Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2) *
            Real.sqrt (min 1 (u t)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [A_t]; ring
    have hmin_sq : ∑ t : Fin T, (Real.sqrt (min 1 (u t))) ^ 2 = ∑ t : Fin T, min 1 (u t) :=
      Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (le_min zero_le_one (hu_nn t))
    have ha1 : (∑ t : Fin T, (Real.sqrt reg * (3 * Real.sqrt d / (1 - M.γ))) *
          Real.sqrt (min 1 (u t))) ≤
        3 * (T : ℝ) * (d : ℝ) * reg / (2 * (1 - M.γ)) + (3 / (1 - M.γ)) * d_info := by
      have hcs1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin T ↦ Real.sqrt reg * (3 * Real.sqrt d / (1 - M.γ)))
        (fun t : Fin T ↦ Real.sqrt (min 1 (u t)))
      have hc_sq : (∑ _ : Fin T, (Real.sqrt reg * (3 * Real.sqrt d / (1 - M.γ))) ^ 2) =
          (3 / (1 - M.γ)) ^ 2 * ((T : ℝ) * (d : ℝ) * reg) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, Real.sq_sqrt hreg.le, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        have := M.one_sub_γ_ne_zero; field_simp
      rw [hc_sq, hmin_sq] at hcs1
      have h1_le : Real.sqrt ((3 / (1 - M.γ)) ^ 2 * ((T : ℝ) * (d : ℝ) * reg)) *
          Real.sqrt (∑ t : Fin T, min 1 (u t)) ≤
          (3 / (1 - M.γ)) * Real.sqrt (((T : ℝ) * (d : ℝ) * reg) * (2 * d_info)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_assoc,
          ← Real.sqrt_mul (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpot_sum (by positivity))) (by positivity)
      have hamgm1 : Real.sqrt (((T : ℝ) * (d : ℝ) * reg) * (2 * d_info)) ≤
          ((T : ℝ) * (d : ℝ) * reg + 2 * d_info) / 2 := by
        have hmean_nn : 0 ≤ ((T : ℝ) * (d : ℝ) * reg + 2 * d_info) / 2 := by positivity
        rw [← Real.sqrt_sq hmean_nn]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((T : ℝ) * (d : ℝ) * reg - 2 * d_info)])
      calc (∑ t : Fin T, (Real.sqrt reg * (3 * Real.sqrt d / (1 - M.γ))) *
              Real.sqrt (min 1 (u t)))
          ≤ (3 / (1 - M.γ)) * (((T : ℝ) * (d : ℝ) * reg + 2 * d_info) / 2) :=
            (hcs1.trans h1_le).trans (mul_le_mul_of_nonneg_left hamgm1 (by positivity))
        _ = 3 * (T : ℝ) * (d : ℝ) * reg / (2 * (1 - M.γ)) + (3 / (1 - M.γ)) * d_info := by
            have := M.one_sub_γ_ne_zero; field_simp
    have ha2 : (∑ t : Fin T, Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2) *
          Real.sqrt (min 1 (u t))) ≤
        (1 / (η * (1 - M.γ))) * d_info + (η / (1 - M.γ)) * S_bell := by
      have hcs2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun t : Fin T ↦ Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2))
        (fun t : Fin T ↦ Real.sqrt (min 1 (u t)))
      have hinner_tot : (∑ t : Fin T,
          (Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2)) ^ 2) ≤
          (1 / (1 - M.γ)) ^ 2 * S_bell := by
        calc (∑ t : Fin T,
              (Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2)) ^ 2)
            = ∑ t : Fin T, ∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ ∑ t : Fin T, ∑ i : Fin t.1, (1 / (1 - M.γ)) ^ 2 *
                ∫ sa, discountedSqBellmanErr M (f_seq t.1) sa (π_seq t.1)
                  ∂(discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1 (i.2.trans t.2))) :=
              Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hinner_sq_le t i
          _ = (1 / (1 - M.γ)) ^ 2 * S_bell := by
              dsimp only [S_bell]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hmin_sq] at hcs2
      have h2_le : Real.sqrt (∑ t : Fin T,
            (Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2)) ^ 2) *
          Real.sqrt (∑ t : Fin T, min 1 (u t)) ≤
          (1 / (1 - M.γ)) * Real.sqrt (S_bell * (2 * d_info)) :=
        (mul_le_mul (Real.sqrt_le_sqrt hinner_tot) (Real.sqrt_le_sqrt hpot_sum)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_assoc,
                ← Real.sqrt_mul hS_bell_nn])
      have hamgm2 : Real.sqrt (S_bell * (2 * d_info)) ≤ d_info / η + η * S_bell := by
        have hrhs_nn : 0 ≤ d_info / η + η * S_bell := by positivity
        rw [← Real.sqrt_sq hrhs_nn]; refine Real.sqrt_le_sqrt ?_
        have hcancel : 2 * (d_info / η) * (η * S_bell) = S_bell * (2 * d_info) := by
          have := hη.ne'; field_simp
        nlinarith [sq_nonneg (d_info / η), sq_nonneg (η * S_bell), hcancel]
      calc (∑ t : Fin T, Real.sqrt (∑ i : Fin t.1, (inner ℝ (x_seq i.1) (W_fin t)) ^ 2) *
              Real.sqrt (min 1 (u t)))
          ≤ (1 / (1 - M.γ)) * (d_info / η + η * S_bell) :=
            (hcs2.trans h2_le).trans (mul_le_mul_of_nonneg_left hamgm2 (by positivity))
        _ = (1 / (η * (1 - M.γ))) * d_info + (η / (1 - M.γ)) * S_bell := by
            have := hη.ne'; have := M.one_sub_γ_ne_zero; field_simp
    rw [hsplit_a]; linarith
  calc ∑ t : Fin T,
        |discountedProxyVInit ρ (f_seq t.1) (π_seq t.1) -
          discountedVInit M ρ (π_seq t.1) (hπ t.1 t.2)|
      = ∑ t : Fin T, |inner ℝ (x_seq t.1) (W_fin t)| :=
        Finset.sum_congr rfl fun t _ ↦ by rw [hdiff_eq t]
    _ ≤ (∑ t : Fin T, A_t t * Real.sqrt (min 1 (u t))) +
          ∑ t : Fin T, if 1 < u t then (2 / (1 - M.γ)) * min 1 (u t) else 0 :=
        (Finset.sum_le_sum fun t _ ↦ hterm_split t).trans_eq Finset.sum_add_distrib
    _ ≤ (η / (1 - M.γ)) * S_bell +
          (7 / (1 - M.γ) + 1 / (η * (1 - M.γ))) * d_info +
          3 * (T : ℝ) * (d : ℝ) * reg / (2 * (1 - M.γ)) := by
        have hcoef : (3 / (1 - M.γ) + 1 / (η * (1 - M.γ))) * d_info +
            (4 / (1 - M.γ)) * d_info =
            (7 / (1 - M.γ) + 1 / (η * (1 - M.γ))) * d_info := by ring
        linarith [hpart_a, hpart_b, hcoef]

/-- `Finset.range` form of `discounted_linear_value_diff_bound` when `π_seq t` is stationary for
all `t : ℕ`. -/
theorem discounted_linear_value_diff_bound_range
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]
    {M : DiscountedMDP S A} {d : ℕ} {φ : S × A → EuclideanSpace ℝ (Fin d)}
    {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (T : ℕ) (f_seq : ℕ → S × A → ℝ) (hf : ∀ t < T, f_seq t ∈ discountedLinearQClass M φ)
    (π_seq : ℕ → S → A → ℝ) (hπ : ∀ t, IsStationaryPolicy (π_seq t))
    {η reg : ℝ} (hη : 0 < η) (hreg : 0 < reg) :
    ∑ t ∈ Finset.range T,
        |discountedProxyVInit ρ (f_seq t) (π_seq t) -
          discountedVInit M ρ (π_seq t) (hπ t)| ≤
      (η / (1 - M.γ)) *
          ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t,
            (∫ sa, discountedSqBellmanErr M (f_seq t) sa (π_seq t)
              ∂(discountedVisitationMeasure M ρ (π_seq i) (hπ i))) +
        (7 / (1 - M.γ) + 1 / (η * (1 - M.γ))) * discountedLinearInfoDim M d T reg +
        3 * (T : ℝ) * (d : ℝ) * reg / (2 * (1 - M.γ)) := by
  have hfin := discounted_linear_value_diff_bound hlin ρ T f_seq hf π_seq (fun t _ ↦ hπ t) hη hreg
  have hlhs : (∑ t ∈ Finset.range T,
        |discountedProxyVInit ρ (f_seq t) (π_seq t) - discountedVInit M ρ (π_seq t) (hπ t)|) =
      ∑ t : Fin T, |discountedProxyVInit ρ (f_seq t.1) (π_seq t.1) -
        discountedVInit M ρ (π_seq t.1) (hπ t.1)| := (Fin.sum_univ_eq_sum_range _ T).symm
  have hrhs : (∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t,
        (∫ sa, discountedSqBellmanErr M (f_seq t) sa (π_seq t)
          ∂(discountedVisitationMeasure M ρ (π_seq i) (hπ i)))) =
      ∑ t : Fin T, ∑ i : Fin t.1,
        (∫ sa, discountedSqBellmanErr M (f_seq t.1) sa (π_seq t.1)
          ∂(discountedVisitationMeasure M ρ (π_seq i.1) (hπ i.1))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ (Fin.sum_univ_eq_sum_range _ t.1).symm
  rw [hlhs, hrhs]; exact hfin

end Papers.arxiv_2506_22401
