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
public import Papers.arxiv_2506_22401.EpisodicDefs
public import Papers.arxiv_2506_22401.TechnicalLemmas
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Probability.Kernel.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Episodic Linear MDPs, Completeness, Log-Linear Approximation, and Value-Difference Bounds

This module formalizes Section 3.2 (Assumptions 1–3) and the deterministic structural and
elliptical-potential lemmas in Appendix A (`lm:bellman_completeness_finite`,
`lm:V_opt_diff_finite`, and `lm:V_diff_finite`) of Tong Yang, Bo Dai, Lin Xiao, and Yuejie Chi,
*"Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
Sample-Efficient Online RL"* (`arXiv:2506.22401v1`), under standard Lean axioms.

## Source correspondence

- `onlineRL.tex` §3.2 (`asmp:linear_MDP_finite`, `asmp:linear_Q_finite`,
  `asmp:log_linear_policy_finite`): `signedMeasureIntegralVec`, `signedMeasureTVNorm`,
  `IsEpisodicLinearMDP`, `linearQFunc`, `linearQParamSet`, `linearQClass`,
  `logLinearStagePolicy`, `logLinearParamSet`, and `logLinearPolicyClass`.
- `appendix_proof_RL_finite.tex` (`lm:bellman_completeness_finite`, lines 29–35 and 155–190):
  `optQWeight`, `IsEpisodicLinearMDP.episodicOptQVal_mem_linearQClass`,
  `bellmanBackupWeight`, and `IsEpisodicLinearMDP.episodicBellmanOp_mem_linearQClass`.
- `appendix_proof_RL_finite.tex` (`lm:V_opt_diff_finite`, lines 39–48 and 194–229):
  `episodicBoltzmannOptPolicy`, `episodic_boltzmann_opt_value_gap`,
  `episodic_sSup_logLinear_opt_value_gap`, `episodic_rho_argmax_stage_value_gap`,
  `episodic_rho_argmax_init_value_gap`, and `exists_episodic_rho_argmax_pointwise_counterexample`.
- `appendix_proof_RL_finite.tex` (`eq:d_lambda_finite`, `lm:V_diff_finite`, lines 106–116 and
  563–709): `episodicLinearInfoDim` and `episodic_linear_value_diff_bound`.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal

/-! ### 1. Signed-Measure Vector Integration and Episodic Linear MDPs -/

section SignedMeasureIntegration
variable {S : Type*} [MeasurableSpace S] {d : ℕ}

private theorem integrable_of_abs_le' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private theorem abs_integral_le_mul_univ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C * (μ Set.univ).toReal := by
  calc |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := by simpa using norm_integral_le_integral_norm g
    _ ≤ ∫ _x, C ∂μ := integral_mono
        (integrable_of_abs_le' hg.norm C fun x ↦ by simpa using hC x) (integrable_const C) hC
    _ = C * (μ Set.univ).toReal := by rw [integral_const, Measure.real, smul_eq_mul, mul_comm]

private theorem signedMeasure_totalVariation_eq_add (σ : SignedMeasure S) :
    σ.totalVariation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := rfl

/-- Coordinatewise Jordan-decomposition integral `\int_{\mathcal{S}} v(s')\,\mathrm{d}\mu_h(s')`
valued in `EuclideanSpace ℝ (Fin d)`. -/
def signedMeasureIntegralVec (μ_h : Fin d → MeasureTheory.SignedMeasure S) (v : S → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ∫ s', v s' ∂(μ_h j).toJordanDecomposition.posPart -
    ∫ s', v s' ∂(μ_h j).toJordanDecomposition.negPart
theorem signedMeasureIntegralVec_def (μ_h : Fin d → MeasureTheory.SignedMeasure S) :
    signedMeasureIntegralVec μ_h = fun v ↦ WithLp.toLp 2 fun j ↦
      ∫ s', v s' ∂(μ_h j).toJordanDecomposition.posPart -
        ∫ s', v s' ∂(μ_h j).toJordanDecomposition.negPart := by rfl
@[simp, grind =] theorem ofLp_signedMeasureIntegralVec_apply
    (μ_h : Fin d → MeasureTheory.SignedMeasure S) (v : S → ℝ) (j : Fin d) :
    (signedMeasureIntegralVec μ_h v).ofLp j =
      ∫ s', v s' ∂(μ_h j).toJordanDecomposition.posPart -
        ∫ s', v s' ∂(μ_h j).toJordanDecomposition.negPart := by rfl
@[simp, grind =] theorem signedMeasureIntegralVec_zero
    (μ_h : Fin d → MeasureTheory.SignedMeasure S) : signedMeasureIntegralVec μ_h 0 = 0 := by
  ext j; simp

/-- Each coordinate of `signedMeasureIntegralVec` coincides with the vector-measure scalar
integral `∫ᵛ s', v s' ∂[ContinuousLinearMap.mul ℝ ℝ; μ_h j]` when `v` is `(μ_h j)`-integrable. -/
theorem ofLp_signedMeasureIntegralVec_eq_vectorIntegral
    (μ_h : Fin d → MeasureTheory.SignedMeasure S) {v : S → ℝ} (j : Fin d)
    (hv : (μ_h j).Integrable v) :
    (signedMeasureIntegralVec μ_h v).ofLp j =
      ∫ᵛ s', v s' ∂[ContinuousLinearMap.mul ℝ ℝ; μ_h j] :=
  (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart (μ_h j) hv).symm

/-- Euclidean norm `\|\mu_h(\mathcal{S})\|_2` of total-variation masses of signed measures. -/
def signedMeasureTVNorm (μ_h : Fin d → MeasureTheory.SignedMeasure S) : ℝ :=
  Real.sqrt (∑ j : Fin d, (((μ_h j).totalVariation Set.univ).toReal) ^ 2)
theorem signedMeasureTVNorm_def : signedMeasureTVNorm (S := S) (d := d) =
    fun μ_h ↦ Real.sqrt (∑ j : Fin d, (((μ_h j).totalVariation Set.univ).toReal) ^ 2) := by rfl
@[simp, grind =] theorem signedMeasureTVNorm_apply (μ_h : Fin d → MeasureTheory.SignedMeasure S) :
    signedMeasureTVNorm μ_h =
      Real.sqrt (∑ j : Fin d, (((μ_h j).totalVariation Set.univ).toReal) ^ 2) := by rfl
theorem signedMeasureTVNorm_nonneg (μ_h : Fin d → MeasureTheory.SignedMeasure S) :
    0 ≤ signedMeasureTVNorm μ_h := Real.sqrt_nonneg _

/-- Norm bound `‖signedMeasureIntegralVec μ_h v‖ ≤ C * signedMeasureTVNorm μ_h` for measurable
functions `v : S → ℝ` uniformly bounded by `C ≥ 0`. -/
theorem norm_signedMeasureIntegralVec_le (μ_h : Fin d → MeasureTheory.SignedMeasure S)
    {v : S → ℝ} {C : ℝ} (hv_meas : Measurable v) (hC0 : 0 ≤ C) (hv_bdd : ∀ s, |v s| ≤ C) :
    ‖signedMeasureIntegralVec μ_h v‖ ≤ C * signedMeasureTVNorm μ_h := by
  have hcoord (j : Fin d) : |(signedMeasureIntegralVec μ_h v).ofLp j| ≤
      C * ((μ_h j).totalVariation Set.univ).toReal := by
    let p := (μ_h j).toJordanDecomposition.posPart
    let n := (μ_h j).toJordanDecomposition.negPart
    have htv : ((μ_h j).totalVariation Set.univ).toReal =
        (p Set.univ).toReal + (n Set.univ).toReal := by
      rw [signedMeasure_totalVariation_eq_add, FunLike.coe_add, Pi.add_apply,
        ENNReal.toReal_add (measure_ne_top p Set.univ) (measure_ne_top n Set.univ)]
    rw [ofLp_signedMeasureIntegralVec_apply, htv, mul_add]
    exact (abs_sub _ _).trans (add_le_add (abs_integral_le_mul_univ p hv_meas hv_bdd)
      (abs_integral_le_mul_univ n hv_meas hv_bdd))
  rw [EuclideanSpace.norm_eq, signedMeasureTVNorm_apply,
    ← Real.sqrt_sq hC0, ← Real.sqrt_mul (sq_nonneg C), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.norm_eq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2

end SignedMeasureIntegration

/-- Linear MDP structural hypothesis on an inhomogeneous episodic MDP `M` with feature dimension
`d`, known measurable feature maps `φ_h : S × A → ℝ^d`, reward weights `ζ_h ∈ ℝ^d`, and signed
transition measures `μ_h : Fin d → SignedMeasure S`. -/
structure IsEpisodicLinearMDP {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : EpisodicMDP S A H) (d : ℕ)
    (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d))
    (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S) : Prop where
  /-- Each stage feature map `φ_h` is measurable. -/
  measurable_φ : ∀ h, Measurable (φ h)
  /-- Feature vectors have Euclidean norm at most `1`. -/
  norm_φ_le : ∀ h sa, ‖φ h sa‖ ≤ 1
  /-- Unknown reward parameter vectors satisfy `‖ζ_h‖_2 ≤ √d`. -/
  norm_ζ_le : ∀ h, ‖ζ h‖ ≤ Real.sqrt d
  /-- Unknown signed transition measures satisfy `‖μ_h(S)‖_2 ≤ √d`. -/
  norm_μ_le : ∀ h, signedMeasureTVNorm (μ h) ≤ Real.sqrt d
  /-- Rewards are linear in `φ_h(s, a)`: `r_h(s, a) = ⟨φ_h(s, a), ζ_h⟩`. -/
  r_linear : ∀ h sa, M.r h sa = inner ℝ (φ h sa) (ζ h)
  /-- Transition kernels are linear in `φ_h(s, a)` on every measurable set `E ⊆ S`. -/
  P_linear : ∀ h sa ⦃E : Set S⦄, MeasurableSet E →
    (M.P h sa E).toReal = ∑ j : Fin d, (φ h sa).ofLp j * (μ h j E)

section LinearKernelIntegral

private theorem weighted_measure_sum_props {X ι : Type*} [MeasurableSpace X] (t : Finset ι)
    (c : ι → ℝ) (hc : ∀ j ∈ t, 0 ≤ c j) (ν : ι → Measure X) (hν : ∀ j ∈ t, IsFiniteMeasure (ν j))
    {v : X → ℝ} (hv_meas : Measurable v) {C : ℝ} (hv_bdd : ∀ x, |v x| ≤ C) :
    IsFiniteMeasure (∑ j ∈ t, ENNReal.ofReal (c j) • ν j) ∧
      (∀ E, ((∑ j ∈ t, ENNReal.ofReal (c j) • ν j) E).toReal = ∑ j ∈ t, c j * (ν j E).toReal) ∧
      ∫ x, v x ∂(∑ j ∈ t, ENNReal.ofReal (c j) • ν j) = ∑ j ∈ t, c j * ∫ x, v x ∂(ν j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; infer_instance, fun _ ↦ by simp, by simp⟩
  | @insert j₀ s hj₀ ih =>
    have hν0 := hν j₀ (Finset.mem_insert_self j₀ s)
    have hc0 := hc j₀ (Finset.mem_insert_self j₀ s)
    have hfin0 : IsFiniteMeasure (ENNReal.ofReal (c j₀) • ν j₀) :=
      ⟨by rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    rcases ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hν j (Finset.mem_insert_of_mem hj)) with ⟨_, htr_s, hint_s⟩
    rw [Finset.sum_insert hj₀]; refine ⟨inferInstance, fun E ↦ ?_, ?_⟩
    · rw [FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add (measure_ne_top _ E)
        (measure_ne_top _ E), htr_s E, Finset.sum_insert hj₀, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]
    · rw [Finset.sum_insert hj₀, integral_add_measure (integrable_of_abs_le' hv_meas C hv_bdd)
        (integrable_of_abs_le' hv_meas C hv_bdd), integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal hc0, hint_s]

/-- **Linear transition integration identity**: for any measurable bounded function `v : S → ℝ`
in an episodic linear MDP, `∫ s', v s' ∂(M.P h sa)` equals the Euclidean inner product
`⟨φ h sa, signedMeasureIntegralVec (μ h) v⟩`. -/
theorem IsEpisodicLinearMDP.integral_P_eq_inner {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {H d : ℕ} {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (h : Fin H) (sa : S × A)
    {v : S → ℝ} (hv_meas : Measurable v) (hv_bdd : ∃ C, ∀ s, |v s| ≤ C) :
    ∫ s', v s' ∂(M.P h sa) = inner ℝ (φ h sa) (signedMeasureIntegralVec (μ h) v) := by
  obtain ⟨C, hC⟩ := hv_bdd
  let w := (φ h sa).ofLp; let wP (j) := max (w j) 0; let wN (j) := max (-w j) 0
  have hw (j) : wP j - wN j = w j := by
    rcases le_total 0 (w j) with h0 | h0 <;> simp [wP, wN, h0]
  let p (j) := (μ h j).toJordanDecomposition.posPart
  let n (j) := (μ h j).toJordanDecomposition.negPart
  obtain ⟨_, htp, hip⟩ := weighted_measure_sum_props Finset.univ wP
    (fun _ _ ↦ le_max_right _ _) p (fun _ _ ↦ inferInstance) hv_meas hC
  obtain ⟨_, htn, hin⟩ := weighted_measure_sum_props Finset.univ wN
    (fun _ _ ↦ le_max_right _ _) n (fun _ _ ↦ inferInstance) hv_meas hC
  obtain ⟨_, htnp, hinp⟩ := weighted_measure_sum_props Finset.univ wN
    (fun _ _ ↦ le_max_right _ _) p (fun _ _ ↦ inferInstance) hv_meas hC
  obtain ⟨_, htpn, hipn⟩ := weighted_measure_sum_props Finset.univ wP
    (fun _ _ ↦ le_max_right _ _) n (fun _ _ ↦ inferInstance) hv_meas hC
  let μL := (∑ j, ENNReal.ofReal (wN j) • p j) + ∑ j, ENNReal.ofReal (wP j) • n j
  let μR := (∑ j, ENNReal.ofReal (wP j) • p j) + ∑ j, ENNReal.ofReal (wN j) • n j
  have hmeas_eq : M.P h sa + μL = μR := by
    ext E hE; rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ E) (measure_ne_top _ E)]
    have hL : ((M.P h sa + μL) E).toReal = (M.P h sa E).toReal +
        (∑ j, wN j * (p j E).toReal) + ∑ j, wP j * (n j E).toReal := by
      dsimp [μL]; rw [FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add (measure_ne_top _ E)
        (measure_ne_top _ E), FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add
        (measure_ne_top _ E) (measure_ne_top _ E), htnp E, htpn E, add_assoc]
    have hR : (μR E).toReal = (∑ j, wP j * (p j E).toReal) + ∑ j, wN j * (n j E).toReal := by
      dsimp [μR]; rw [FunLike.coe_add, Pi.add_apply,
        ENNReal.toReal_add (measure_ne_top _ E) (measure_ne_top _ E), htp E, htn E]
    have hP : ∑ j : Fin d, w j * (μ h j E) =
        (∑ j, wP j * (p j E).toReal + ∑ j, wN j * (n j E).toReal) -
          (∑ j, wN j * (p j E).toReal + ∑ j, wP j * (n j E).toReal) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real (μ h j) hE,
        Measure.real, Measure.real, ← hw j]; ring
    rw [hL, hR, hlin.P_linear h sa hE, hP]; ring
  have hint_eq : ∫ s', v s' ∂(M.P h sa + μL) = ∫ s', v s' ∂μR := by rw [hmeas_eq]
  have hi {ν : Measure S} [IsFiniteMeasure ν] := integrable_of_abs_le' hv_meas C hC (μ := ν)
  dsimp [μL, μR] at hint_eq
  rw [integral_add_measure hi (hi.add_measure hi), integral_add_measure hi hi,
    integral_add_measure hi hi, hinp, hipn, hip, hin] at hint_eq
  have hinner : inner ℝ (φ h sa) (signedMeasureIntegralVec (μ h) v) =
      (∑ j, wP j * ∫ s', v s' ∂(p j) + ∑ j, wN j * ∫ s', v s' ∂(n j)) -
        (∑ j, wN j * ∫ s', v s' ∂(p j) + ∑ j, wP j * ∫ s', v s' ∂(n j)) := by
    rw [PiLp.inner_apply]; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, ofLp_signedMeasureIntegralVec_apply]
    change (∫ s', v s' ∂(p j) - ∫ s', v s' ∂(n j)) * w j = _; rw [← hw j]; ring
  linarith

end LinearKernelIntegral

/-! ### 2. Linear `Q`-Function Class and Log-Linear Policy Class -/

section LinearQ
variable {S A : Type*} {d H : ℕ}

/-- Linear action-value function `f_{\theta, h}(s, a) = \langle \phi_h(s, a), \theta \rangle`. -/
def linearQFunc (φ_h : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d))
    (sa : S × A) : ℝ := inner ℝ (φ_h sa) θ
theorem linearQFunc_def (φ_h : S × A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    linearQFunc φ_h θ = fun sa ↦ inner ℝ (φ_h sa) θ := by rfl
@[simp, grind =] theorem linearQFunc_apply (φ_h : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    linearQFunc φ_h θ sa = inner ℝ (φ_h sa) θ := by rfl
theorem measurable_linearQFunc [MeasurableSpace S] [MeasurableSpace A]
    {φ_h : S × A → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ_h)
    (θ : EuclideanSpace ℝ (Fin d)) : Measurable (linearQFunc φ_h θ) :=
  (continuous_id.inner continuous_const).measurable.comp hφ
theorem abs_linearQFunc_le (φ_h : S × A → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    |linearQFunc φ_h θ sa| ≤ ‖φ_h sa‖ * ‖θ‖ := abs_real_inner_le_norm (φ_h sa) θ
theorem abs_linearQFunc_sub_le (φ_h : S × A → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    |linearQFunc φ_h θ₁ sa - linearQFunc φ_h θ₂ sa| ≤ ‖φ_h sa‖ * ‖θ₁ - θ₂‖ := by
  rw [linearQFunc_apply, linearQFunc_apply, ← inner_sub_right]
  exact abs_real_inner_le_norm (φ_h sa) (θ₁ - θ₂)

/-- Stage-`h` parameter set `\Theta_h` of bounded linear `Q`-weights. -/
def linearQParamSet (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ‖θ‖ ≤ ((H - h.1 : ℕ) : ℝ) * Real.sqrt d ∧
    ∀ sa, |linearQFunc (φ h) θ sa| ≤ ((H - h.1 : ℕ) : ℝ)}
theorem linearQParamSet_def (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    linearQParamSet φ h = {θ | ‖θ‖ ≤ ((H - h.1 : ℕ) : ℝ) * Real.sqrt d ∧
      ∀ sa, |linearQFunc (φ h) θ sa| ≤ ((H - h.1 : ℕ) : ℝ)} := by rfl
@[simp, grind =] theorem mem_linearQParamSet_iff
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {h : Fin H} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ linearQParamSet φ h ↔ ‖θ‖ ≤ ((H - h.1 : ℕ) : ℝ) * Real.sqrt d ∧
      ∀ sa, |linearQFunc (φ h) θ sa| ≤ ((H - h.1 : ℕ) : ℝ) := by rfl

/-- Stage-`h` linear critic class `\mathcal{Q}_h = \{f_{\theta, h} : \theta \in \Theta_h\}`. -/
def linearQClass (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) : Set (S × A → ℝ) :=
  linearQFunc (φ h) '' linearQParamSet φ h
theorem linearQClass_def (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    linearQClass φ h = linearQFunc (φ h) '' linearQParamSet φ h := by rfl
@[simp, grind =] theorem mem_linearQClass_iff
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {h : Fin H} {f_h : S × A → ℝ} :
    f_h ∈ linearQClass φ h ↔ ∃ θ ∈ linearQParamSet φ h, linearQFunc (φ h) θ = f_h := by rfl
theorem zero_mem_linearQParamSet (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ linearQParamSet φ h := by
  rw [mem_linearQParamSet_iff, norm_zero]; exact ⟨by positivity, fun sa ↦ by simp⟩
theorem zero_mem_linearQClass (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    (0 : S × A → ℝ) ∈ linearQClass φ h := ⟨0, zero_mem_linearQParamSet φ h, by ext sa; simp⟩
theorem norm_le_horizon_of_mem_linearQParamSet {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    {h : Fin H} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ linearQParamSet φ h) :
    ‖θ‖ ≤ (H : ℝ) * Real.sqrt d :=
  hθ.1.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H h.1) (Real.sqrt_nonneg d))
theorem linearQParamSet_subset_closedBall (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d))
    (h : Fin H) : linearQParamSet φ h ⊆ Metric.closedBall 0 ((H : ℝ) * Real.sqrt d) :=
  fun _ hθ ↦ mem_closedBall_zero_iff.mpr (norm_le_horizon_of_mem_linearQParamSet hθ)
theorem isClosed_linearQParamSet (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    IsClosed (linearQParamSet φ h) := by
  rw [show linearQParamSet φ h = {θ | ‖θ‖ ≤ ((H - h.1 : ℕ) : ℝ) * Real.sqrt d} ∩
      ⋂ sa : S × A, {θ | |inner ℝ (φ h sa) θ| ≤ ((H - h.1 : ℕ) : ℝ)} by
    ext θ; simp [mem_linearQParamSet_iff]]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.inner continuous_id).abs continuous_const)
theorem isCompact_linearQParamSet (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    IsCompact (linearQParamSet φ h) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((H : ℝ) * Real.sqrt d)).of_isClosed_subset
    (isClosed_linearQParamSet φ h) (linearQParamSet_subset_closedBall φ h)
theorem abs_le_of_mem_linearQClass {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {h : Fin H}
    {f_h : S × A → ℝ} (hf : f_h ∈ linearQClass φ h) (sa : S × A) :
    |f_h sa| ≤ ((H - h.1 : ℕ) : ℝ) := by rcases hf with ⟨θ, hθ, rfl⟩; exact hθ.2 sa
theorem abs_le_horizon_of_mem_linearQClass {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    {h : Fin H} {f_h : S × A → ℝ} (hf : f_h ∈ linearQClass φ h) (sa : S × A) :
    |f_h sa| ≤ (H : ℝ) :=
  (abs_le_of_mem_linearQClass hf sa).trans (by exact_mod_cast Nat.sub_le H h.1)
theorem measurable_of_mem_linearQClass [MeasurableSpace S] [MeasurableSpace A]
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {h : Fin H} (hφ : Measurable (φ h))
    {f_h : S × A → ℝ} (hf : f_h ∈ linearQClass φ h) : Measurable f_h := by
  rcases hf with ⟨θ, _, rfl⟩; exact measurable_linearQFunc hφ θ
theorem measurable_of_mem_pi_linearQClass [MeasurableSpace S] [MeasurableSpace A]
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} (hφ : ∀ h, Measurable (φ h))
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ (linearQClass φ)) (h : Fin H) :
    Measurable (f h) := measurable_of_mem_linearQClass (hφ h) (hf h (Set.mem_univ h))
theorem abs_le_of_mem_pi_linearQClass {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ (linearQClass φ))
    (h : Fin H) (sa : S × A) : |f h sa| ≤ ((H - h.1 : ℕ) : ℝ) :=
  abs_le_of_mem_linearQClass (hf h (Set.mem_univ h)) sa
theorem abs_le_horizon_of_mem_pi_linearQClass {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ (linearQClass φ))
    (h : Fin H) (sa : S × A) : |f h sa| ≤ (H : ℝ) :=
  abs_le_horizon_of_mem_linearQClass (hf h (Set.mem_univ h)) sa

end LinearQ

section LogLinearPolicy
variable {S A : Type*} [Fintype A] {d H : ℕ}

/-- Log-linear single-stage policy `\pi_{\omega, h}(a \mid s) =
\mathrm{softmax}_{a' \in \mathcal{A}}(\langle \phi_h(s, a'), \omega \rangle)(a)`. -/
def logLinearStagePolicy (φ_h : S × A → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (s : S) (a : A) : ℝ :=
  (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ_h (s, a')) w) a
theorem logLinearStagePolicy_def (φ_h : S × A → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : logLinearStagePolicy φ_h w =
      fun s a ↦ (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ_h (s, a')) w) a := by rfl
@[simp, grind =] theorem logLinearStagePolicy_apply (φ_h : S × A → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (s : S) (a : A) : logLinearStagePolicy φ_h w s a =
      (Finset.univ : Finset A).softmax (fun a' ↦ inner ℝ (φ_h (s, a')) w) a := by rfl

omit [Fintype A] in
/-- Parameter ball `\Omega = \{w \in \mathbb{R}^d : \|w\|_2 \le B H \sqrt{d}\}`. -/
def logLinearParamSet (d H : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (B * (H : ℝ) * Real.sqrt d)
omit [Fintype A] in
theorem logLinearParamSet_def (d H : ℕ) (B : ℝ) :
    logLinearParamSet d H B = Metric.closedBall 0 (B * (H : ℝ) * Real.sqrt d) := by rfl
omit [Fintype A] in
@[simp, grind =] theorem mem_logLinearParamSet_iff {B : ℝ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ logLinearParamSet d H B ↔ ‖w‖ ≤ B * (H : ℝ) * Real.sqrt d := mem_closedBall_zero_iff
omit [Fintype A] in
theorem zero_mem_logLinearParamSet {B : ℝ} (hB : 0 ≤ B) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ logLinearParamSet d H B := by
  rw [mem_logLinearParamSet_iff, norm_zero]; positivity
omit [Fintype A] in
theorem isCompact_logLinearParamSet (d H : ℕ) (B : ℝ) : IsCompact (logLinearParamSet d H B) :=
  isCompact_closedBall 0 (B * (H : ℝ) * Real.sqrt d)

/-- Stage-`h` log-linear policy class
`\mathcal{P}_h = \{\pi_{\omega, h} : \omega \in \Omega\}`. -/
def logLinearPolicyClass (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (B : ℝ) (h : Fin H) :
    Set (S → A → ℝ) := logLinearStagePolicy (φ h) '' logLinearParamSet d H B
theorem logLinearPolicyClass_def (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d))
    (B : ℝ) (h : Fin H) : logLinearPolicyClass φ B h =
      logLinearStagePolicy (φ h) '' logLinearParamSet d H B := by rfl
@[simp, grind =] theorem mem_logLinearPolicyClass_iff
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {B : ℝ} {h : Fin H} {π_h : S → A → ℝ} :
    π_h ∈ logLinearPolicyClass φ B h ↔
      ∃ w ∈ logLinearParamSet d H B, logLinearStagePolicy (φ h) w = π_h := by rfl

theorem isStagePolicy_logLinearStagePolicy [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    {φ_h : S × A → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ_h)
    (w : EuclideanSpace ℝ (Fin d)) : IsStagePolicy (logLinearStagePolicy φ_h w) := by
  rw [isStagePolicy_iff]
  refine ⟨fun a ↦ ?_, fun s ↦ Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _⟩
  have hexp (a' : A) : Measurable (fun s ↦ Real.exp (inner ℝ (φ_h (s, a')) w)) :=
    Real.continuous_exp.measurable.comp ((continuous_id.inner continuous_const).measurable.comp
      (hφ.comp (measurable_id.prodMk measurable_const)))
  simp_rw [logLinearStagePolicy_apply, Finset.softmax_apply]
  exact (hexp a).div (Finset.measurable_sum Finset.univ fun a' _ ↦ hexp a')
theorem logLinearPolicyClass_subset_stagePolicySpace [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} (B : ℝ) {h : Fin H}
    (hφ : Measurable (φ h)) : logLinearPolicyClass φ B h ⊆ stagePolicySpace S A := by
  rintro _ ⟨w, _, rfl⟩
  exact mem_stagePolicySpace_iff.mpr (isStagePolicy_logLinearStagePolicy hφ w)
theorem isEpisodicPolicy_of_mem_logLinearPolicyClass [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hφ : ∀ h, Measurable (φ h)) {π : Fin H → S → A → ℝ}
    (hπ : π ∈ Set.pi Set.univ (logLinearPolicyClass φ B)) : IsEpisodicPolicy π :=
  isEpisodicPolicy_of_mem_pi (fun h ↦ logLinearPolicyClass_subset_stagePolicySpace B (hφ h)) hπ
/-- **`ℓ_1`–`ℓ_2` Lipschitz continuity of `logLinearStagePolicy`**: when `‖φ h sa‖ ≤ 1`,
`∑_a |π_{w₁, h}(a | s) - π_{w₂, h}(a | s)| ≤ 2 * ‖w₁ - w₂‖`. -/
theorem logLinearStagePolicy_l1_sub_le {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {h : Fin H}
    (hφ : ∀ sa, ‖φ h sa‖ ≤ 1) (w₁ w₂ : EuclideanSpace ℝ (Fin d)) (s : S) :
    ∑ a : A, |logLinearStagePolicy (φ h) w₁ s a - logLinearStagePolicy (φ h) w₂ s a| ≤
      2 * ‖w₁ - w₂‖ := by
  simpa only [logLinearStagePolicy_apply, mul_one] using
    softmax_inner_l1_sub_le zero_le_one (fun a ↦ hφ (s, a)) w₁ w₂

end LogLinearPolicy

/-! ### 3. Realizability and Bellman Completeness in Episodic Linear MDPs -/

section Completeness
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H d : ℕ}

omit [MeasurableSpace S] [MeasurableSpace A] [Fintype A] in
private theorem cast_horizon_sub_succ (h : Fin H) :
    1 + ((H - h.succ.1 : ℕ) : ℝ) = ((H - h.1 : ℕ) : ℝ) := by
  have h2 : H - (h.1 + 1) + 1 = H - h.1 := by omega
  simpa only [Nat.cast_add, Nat.cast_one, Fin.val_succ, add_comm _ 1] using
    congrArg (Nat.cast (R := ℝ)) h2

omit [Fintype A] in
private theorem backupWeight_eq_and_mem {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (h : Fin H) {v : S → ℝ}
    (hv_meas : Measurable v) (hv_bdd : ∀ s', |v s'| ≤ ((H - h.succ.1 : ℕ) : ℝ)) :
    (fun sa ↦ M.r h sa + ∫ s', v s' ∂(M.P h sa)) =
        linearQFunc (φ h) (ζ h + signedMeasureIntegralVec (μ h) v) ∧
      ζ h + signedMeasureIntegralVec (μ h) v ∈ linearQParamSet φ h := by
  have heq : (fun sa ↦ M.r h sa + ∫ s', v s' ∂(M.P h sa)) =
      linearQFunc (φ h) (ζ h + signedMeasureIntegralVec (μ h) v) := by
    ext sa; rw [hlin.r_linear h sa, hlin.integral_P_eq_inner h sa hv_meas ⟨_, hv_bdd⟩,
      linearQFunc_apply, inner_add_right]
  refine ⟨heq, mem_linearQParamSet_iff.mpr ⟨?_, fun sa ↦ ?_⟩⟩
  · have hi := norm_signedMeasureIntegralVec_le (μ h) hv_meas (Nat.cast_nonneg _) hv_bdd
    calc ‖ζ h + signedMeasureIntegralVec (μ h) v‖
        ≤ ‖ζ h‖ + ‖signedMeasureIntegralVec (μ h) v‖ := norm_add_le _ _
      _ ≤ Real.sqrt d + ((H - h.succ.1 : ℕ) : ℝ) * Real.sqrt d := add_le_add (hlin.norm_ζ_le h)
          (hi.trans (mul_le_mul_of_nonneg_left (hlin.norm_μ_le h) (Nat.cast_nonneg _)))
      _ = ((H - h.1 : ℕ) : ℝ) * Real.sqrt d := by rw [← cast_horizon_sub_succ h]; ring
  · rw [← congr_fun heq sa]
    have hl : |∫ s', v s' ∂(M.P h sa)| ≤ ((H - h.succ.1 : ℕ) : ℝ) := by
      simpa using abs_integral_le_mul_univ (M.P h sa) hv_meas hv_bdd
    exact ((abs_add_le _ _).trans (add_le_add (M.abs_r_le_one h sa) hl)).trans_eq
      (cast_horizon_sub_succ h)

/-- Optimal linear `Q`-weight `\nu^\star_h = \zeta_h + \int V^\star_{h+1}\,\mathrm{d}\mu_h`. -/
def optQWeight [Nonempty A] (M : EpisodicMDP S A H) (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S) (h : Fin H) :
    EuclideanSpace ℝ (Fin d) := ζ h + signedMeasureIntegralVec (μ h) (episodicOptVVal M h.succ)
theorem optQWeight_def [Nonempty A] (M : EpisodicMDP S A H)
    (ζ : Fin H → EuclideanSpace ℝ (Fin d)) (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S) :
    optQWeight M ζ μ =
      fun h ↦ ζ h + signedMeasureIntegralVec (μ h) (episodicOptVVal M h.succ) := by rfl
@[simp, grind =] theorem optQWeight_apply [Nonempty A] (M : EpisodicMDP S A H)
    (ζ : Fin H → EuclideanSpace ℝ (Fin d)) (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S)
    (h : Fin H) : optQWeight M ζ μ h =
      ζ h + signedMeasureIntegralVec (μ h) (episodicOptVVal M h.succ) := by rfl

private theorem abs_episodicOptVVal_succ_le [Nonempty A] (M : EpisodicMDP S A H) (h : Fin H)
    (s' : S) : |episodicOptVVal M h.succ s'| ≤ ((H - h.succ.1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (episodicOptVVal_nonneg M h.succ s'), Nat.cast_sub h.succ.is_le]
  exact episodicOptVVal_le M h.succ s'

theorem IsEpisodicLinearMDP.episodicOptQVal_eq_linearQFunc [Nonempty A] {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (h : Fin H) :
    episodicOptQVal M h = linearQFunc (φ h) (optQWeight M ζ μ h) := by
  rw [show episodicOptQVal M h = _ by ext sa; exact episodicOptQVal_apply M h sa,
    optQWeight_apply]
  exact (backupWeight_eq_and_mem hlin h (measurable_episodicOptVVal M h.succ)
    (abs_episodicOptVVal_succ_le M h)).1
theorem IsEpisodicLinearMDP.optQWeight_mem_linearQParamSet [Nonempty A] {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (h : Fin H) :
    optQWeight M ζ μ h ∈ linearQParamSet φ h := by
  rw [optQWeight_apply]
  exact (backupWeight_eq_and_mem hlin h (measurable_episodicOptVVal M h.succ)
    (abs_episodicOptVVal_succ_le M h)).2
/-- **Realizability of `Q^\star` in episodic linear MDPs**: `episodicOptQVal M` belongs to
`Set.pi Set.univ (linearQClass φ)`. -/
theorem IsEpisodicLinearMDP.episodicOptQVal_mem_linearQClass [Nonempty A] {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) :
    episodicOptQVal M ∈ Set.pi Set.univ (linearQClass φ) :=
  fun h _ ↦ ⟨optQWeight M ζ μ h, hlin.optQWeight_mem_linearQParamSet h,
    (hlin.episodicOptQVal_eq_linearQFunc h).symm⟩

omit [MeasurableSpace A] in
/-- Bellman backup weight `\zeta_h + \int V^\pi_{f, h+1}\,\mathrm{d}\mu_h`. -/
def bellmanBackupWeight (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S)
    (π : Fin H → S → A → ℝ) (f : Fin H → S × A → ℝ) (h : Fin H) : EuclideanSpace ℝ (Fin d) :=
  ζ h + signedMeasureIntegralVec (μ h) (nextStageVal f π h)
omit [MeasurableSpace A] in
theorem bellmanBackupWeight_def (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S)
    (π : Fin H → S → A → ℝ) (f : Fin H → S × A → ℝ) : bellmanBackupWeight ζ μ π f =
      fun h ↦ ζ h + signedMeasureIntegralVec (μ h) (nextStageVal f π h) := by rfl
omit [MeasurableSpace A] in
@[simp, grind =] theorem bellmanBackupWeight_apply (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S)
    (π : Fin H → S → A → ℝ) (f : Fin H → S × A → ℝ) (h : Fin H) :
    bellmanBackupWeight ζ μ π f h =
      ζ h + signedMeasureIntegralVec (μ h) (nextStageVal f π h) := by rfl

omit [MeasurableSpace A] in
private theorem abs_nextStageVal_le_of_mem_linearQClass
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) {f : Fin H → S × A → ℝ}
    (hf : f ∈ Set.pi Set.univ (linearQClass φ)) (h : Fin H) (s' : S) :
    |nextStageVal f π h s'| ≤ ((H - h.succ.1 : ℕ) : ℝ) := by
  rw [nextStageVal_apply]; split_ifs with hlt
  · rw [proxyVStage_apply]
    simpa only [Fin.val_succ] using (hπ.stage ⟨h.1 + 1, hlt⟩).abs_sum_mul_le fun a ↦
      abs_le_of_mem_pi_linearQClass hf ⟨h.1 + 1, hlt⟩ (s', a)
  · rw [abs_zero]; exact Nat.cast_nonneg _

theorem IsEpisodicLinearMDP.episodicBellmanOp_eq_linearQFunc {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ (linearQClass φ)) (h : Fin H) :
    episodicBellmanOp M π f h = linearQFunc (φ h) (bellmanBackupWeight ζ μ π f h) := by
  rw [show episodicBellmanOp M π f h = _ by ext sa; exact episodicBellmanOp_apply M π f h sa,
    bellmanBackupWeight_apply]
  exact (backupWeight_eq_and_mem hlin h
    (measurable_nextStageVal (measurable_of_mem_pi_linearQClass hlin.measurable_φ hf) hπ h)
    (abs_nextStageVal_le_of_mem_linearQClass hπ hf h)).1
theorem IsEpisodicLinearMDP.bellmanBackupWeight_mem_linearQParamSet {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ (linearQClass φ)) (h : Fin H) :
    bellmanBackupWeight ζ μ π f h ∈ linearQParamSet φ h := by
  rw [bellmanBackupWeight_apply]
  exact (backupWeight_eq_and_mem hlin h
    (measurable_nextStageVal (measurable_of_mem_pi_linearQClass hlin.measurable_φ hf) hπ h)
    (abs_nextStageVal_le_of_mem_linearQClass hπ hf h)).2
/-- **Bellman completeness of `linearQClass` in episodic linear MDPs**: for every episodic
policy `π` and `f ∈ Set.pi Set.univ (linearQClass φ)`, `episodicBellmanOp M π f` belongs to
`Set.pi Set.univ (linearQClass φ)`. -/
theorem IsEpisodicLinearMDP.episodicBellmanOp_mem_linearQClass {M : EpisodicMDP S A H}
    {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
    {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ (linearQClass φ)) :
    episodicBellmanOp M π f ∈ Set.pi Set.univ (linearQClass φ) :=
  fun h _ ↦ ⟨bellmanBackupWeight ζ μ π f h,
    hlin.bellmanBackupWeight_mem_linearQParamSet hπ hf h,
    (hlin.episodicBellmanOp_eq_linearQFunc hπ hf h).symm⟩

end Completeness

/-! ### 4. Boltzmann Log-Linear Comparator, `ρ`-Argmax Bounds, and Pointwise Counterexample -/

section BoltzmannApproximation
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H d : ℕ}

/-- Boltzmann log-linear comparator policy `\pi_{B \nu^\star_h, h}` with inverse temperature
`B`. -/
def episodicBoltzmannOptPolicy (M : EpisodicMDP S A H)
    (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S) (B : ℝ) (h : Fin H) : S → A → ℝ :=
  logLinearStagePolicy (φ h) (B • optQWeight M ζ μ h)
theorem episodicBoltzmannOptPolicy_def (M : EpisodicMDP S A H)
    (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S) (B : ℝ) :
    episodicBoltzmannOptPolicy M φ ζ μ B =
      fun h ↦ logLinearStagePolicy (φ h) (B • optQWeight M ζ μ h) := by rfl
@[simp, grind =] theorem episodicBoltzmannOptPolicy_apply (M : EpisodicMDP S A H)
    (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (ζ : Fin H → EuclideanSpace ℝ (Fin d))
    (μ : Fin H → Fin d → MeasureTheory.SignedMeasure S) (B : ℝ) (h : Fin H) (s : S) (a : A) :
    episodicBoltzmannOptPolicy M φ ζ μ B h s a =
      logLinearStagePolicy (φ h) (B • optQWeight M ζ μ h) s a := by rfl

variable {M : EpisodicMDP S A H} {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
  {ζ : Fin H → EuclideanSpace ℝ (Fin d)} {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}

theorem IsEpisodicLinearMDP.isEpisodicPolicy_episodicBoltzmannOptPolicy
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (B : ℝ) :
    IsEpisodicPolicy (episodicBoltzmannOptPolicy M φ ζ μ B) :=
  isEpisodicPolicy_iff.mpr fun h ↦
    isStagePolicy_logLinearStagePolicy (hlin.measurable_φ h) (B • optQWeight M ζ μ h)
theorem IsEpisodicLinearMDP.episodicBoltzmannOptPolicy_mem_logLinearPolicyClass
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) {B : ℝ} (hB : 0 ≤ B) :
    episodicBoltzmannOptPolicy M φ ζ μ B ∈ Set.pi Set.univ (logLinearPolicyClass φ B) := by
  refine fun h _ ↦ ⟨B • optQWeight M ζ μ h, ?_, rfl⟩
  rw [mem_logLinearParamSet_iff, norm_smul, Real.norm_of_nonneg hB, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_le_horizon_of_mem_linearQParamSet (hlin.optQWeight_mem_linearQParamSet h)) hB

private theorem sum_stagePolicy_mul_optQVal_le (M : EpisodicMDP S A H)
    {π_h : S → A → ℝ} (hπ_h : IsStagePolicy π_h) (h : Fin H) (s : S) :
    ∑ a : A, π_h s a * episodicOptQVal M h (s, a) ≤ episodicOptVVal M h.castSucc s := by
  calc ∑ a : A, π_h s a * episodicOptQVal M h (s, a)
      ≤ ∑ a : A, π_h s a *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ episodicOptQVal M h (s, a')) :=
        Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun a' ↦ episodicOptQVal M h (s, a')) ha) (hπ_h.nonneg s a)
    _ = episodicOptVVal M h.castSucc s := by
        rw [← Finset.sum_mul, hπ_h.sum_eq_one s, one_mul, episodicOptVVal_castSucc]
private theorem abs_episodicOptQVal_le_horizon (M : EpisodicMDP S A H) (h : Fin H) (sa : S × A) :
    |episodicOptQVal M h sa| ≤ (H : ℝ) := by
  have h0 : (0 : ℝ) ≤ (h.1 : ℝ) := Nat.cast_nonneg h.1
  rw [abs_of_nonneg (episodicOptQVal_nonneg M h sa)]; linarith [episodicOptQVal_le M h sa]
private theorem integrable_episodicOptVVal_castSucc (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] (h : Fin H) : Integrable (episodicOptVVal M h.castSucc) ρ :=
  integrable_of_abs_le' (measurable_episodicOptVVal M h.castSucc) (H : ℝ) fun s ↦ by
    have h0 : (0 : ℝ) ≤ (h.castSucc.1 : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (episodicOptVVal_nonneg M h.castSucc s)]
    linarith [episodicOptVVal_le M h.castSucc s]
private theorem integrable_proxyVStage_optQVal (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsFiniteMeasure ρ] {π : Fin H → S → A → ℝ} (h : Fin H) (hπ_h : IsStagePolicy (π h)) :
    Integrable (proxyVStage (episodicOptQVal M) π h) ρ := by
  rw [show proxyVStage (episodicOptQVal M) π h = fun s ↦
      ∑ a : A, π h s a * episodicOptQVal M h (s, a) by ext s; exact proxyVStage_apply _ _ _ _]
  exact integrable_of_abs_le' (hπ_h.measurable_sum_mul (measurable_episodicOptQVal M h))
    (H : ℝ) fun s ↦ hπ_h.abs_sum_mul_le fun a ↦ abs_episodicOptQVal_le_horizon M h (s, a)

/-- **Uniform pointwise Boltzmann suboptimality bound**: for `0 < B`, at every stage `h : Fin H`
and state `s : S`, `0 ≤ V^\star_h(s) - V^{\pi^{\mathrm{Boltz}}}_{f^\star, h}(s) ≤ \log|A| / B`. -/
theorem episodic_boltzmann_opt_value_gap (hlin : IsEpisodicLinearMDP M d φ ζ μ)
    {B : ℝ} (hB : 0 < B) (h : Fin H) (s : S) :
    0 ≤ episodicOptVVal M h.castSucc s -
        proxyVStage (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) h s ∧
      episodicOptVVal M h.castSucc s -
        proxyVStage (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) h s ≤
        Real.log (Fintype.card A) / B := by
  let q : A → ℝ := fun a ↦ episodicOptQVal M h (s, a)
  have hinner (a' : A) : inner ℝ (φ h (s, a')) (B • optQWeight M ζ μ h) = B * q a' := by
    have hq := congr_fun (hlin.episodicOptQVal_eq_linearQFunc h) (s, a')
    rw [inner_smul_right, ← linearQFunc_apply, ← hq]
  have hproxy : proxyVStage (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) h s =
      ∑ a : A, (Finset.univ : Finset A).softmax (fun a' ↦ B * q a') a * q a := by
    rw [proxyVStage_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [episodicBoltzmannOptPolicy_apply, logLinearStagePolicy_apply, hinner, q]
  rw [episodicOptVVal_castSucc, hproxy]; exact boltzmann_softmax_gap_bounds q hB

/-- **Supremum pointwise log-linear approximation bound** over `logLinearPolicyClass φ B h`. -/
theorem episodic_sSup_logLinear_opt_value_gap (hlin : IsEpisodicLinearMDP M d φ ζ μ)
    {B : ℝ} (hB : 0 < B) (h : Fin H) (s : S) :
    0 ≤ episodicOptVVal M h.castSucc s -
        sSup ((fun π_h : S → A → ℝ ↦ ∑ a : A, π_h s a * episodicOptQVal M h (s, a)) ''
          logLinearPolicyClass φ B h) ∧
      episodicOptVVal M h.castSucc s -
        sSup ((fun π_h : S → A → ℝ ↦ ∑ a : A, π_h s a * episodicOptQVal M h (s, a)) ''
          logLinearPolicyClass φ B h) ≤
        Real.log (Fintype.card A) / B := by
  let evalAt : (S → A → ℝ) → ℝ := fun π_h ↦ ∑ a : A, π_h s a * episodicOptQVal M h (s, a)
  let vals : Set ℝ := evalAt '' logLinearPolicyClass φ B h
  have hbm := hlin.episodicBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le h (Set.mem_univ h)
  have hub : ∀ v ∈ vals, v ≤ episodicOptVVal M h.castSucc s := by
    rintro _ ⟨π_h, hπ_h, rfl⟩
    exact sum_stagePolicy_mul_optQVal_le M (mem_stagePolicySpace_iff.mp
      (logLinearPolicyClass_subset_stagePolicySpace B (hlin.measurable_φ h) hπ_h)) h s
  have hsup_le : sSup vals ≤ episodicOptVVal M h.castSucc s := csSup_le ⟨_, _, hbm, rfl⟩ hub
  have hb_sup : evalAt (episodicBoltzmannOptPolicy M φ ζ μ B h) ≤ sSup vals :=
    le_csSup ⟨episodicOptVVal M h.castSucc s, hub⟩ ⟨_, hbm, rfl⟩
  have hgap := (episodic_boltzmann_opt_value_gap hlin hB h s).2
  change 0 ≤ episodicOptVVal M h.castSucc s - sSup vals ∧
    episodicOptVVal M h.castSucc s - sSup vals ≤ Real.log (Fintype.card A) / B
  rw [proxyVStage_apply] at hgap; exact ⟨sub_nonneg.mpr hsup_le, by linarith⟩

private theorem boltzmann_stage_init_gap (hlin : IsEpisodicLinearMDP M d φ ζ μ) (ρ : Measure S)
    [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B) (h : Fin H) :
    0 ≤ (∫ s, episodicOptVVal M h.castSucc s ∂ρ) -
        proxyVStageInit ρ (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) h ∧
      (∫ s, episodicOptVVal M h.castSucc s ∂ρ) -
        proxyVStageInit ρ (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) h ≤
        Real.log (Fintype.card A) / B := by
  have ho := integrable_episodicOptVVal_castSucc M ρ h
  have hb := integrable_proxyVStage_optQVal M ρ h
    ((hlin.isEpisodicPolicy_episodicBoltzmannOptPolicy B).stage h)
  rw [proxyVStageInit_apply, ← integral_sub ho hb]
  exact ⟨integral_nonneg fun s ↦ (episodic_boltzmann_opt_value_gap hlin hB h s).1,
    (integral_mono (ho.sub hb) (integrable_const _)
      fun s ↦ (episodic_boltzmann_opt_value_gap hlin hB h s).2).trans_eq (by simp)⟩

/-- **`ρ`-integrated stage approximation bound** for any `ρ`-argmax policy in
`logLinearPolicyClass`. -/
theorem episodic_rho_argmax_stage_value_gap (hlin : IsEpisodicLinearMDP M d φ ζ μ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B) {π_tilde : Fin H → S → A → ℝ}
    (hπ_tilde : π_tilde ∈ Set.pi Set.univ (logLinearPolicyClass φ B)) (h : Fin H)
    (hmax : ∀ π' ∈ Set.pi Set.univ (logLinearPolicyClass φ B),
      proxyVStageInit ρ (episodicOptQVal M) π' h ≤
        proxyVStageInit ρ (episodicOptQVal M) π_tilde h) :
    0 ≤ (∫ s, episodicOptVVal M h.castSucc s ∂ρ) -
        proxyVStageInit ρ (episodicOptQVal M) π_tilde h ∧
      (∫ s, episodicOptVVal M h.castSucc s ∂ρ) -
        proxyVStageInit ρ (episodicOptQVal M) π_tilde h ≤
        Real.log (Fintype.card A) / B := by
  have hpt := (isEpisodicPolicy_of_mem_logLinearPolicyClass hlin.measurable_φ hπ_tilde).stage h
  have hle : proxyVStageInit ρ (episodicOptQVal M) π_tilde h ≤
      ∫ s, episodicOptVVal M h.castSucc s ∂ρ := by
    rw [proxyVStageInit_apply]
    exact integral_mono (integrable_proxyVStage_optQVal M ρ h hpt)
      (integrable_episodicOptVVal_castSucc M ρ h) fun s ↦ by
        rw [proxyVStage_apply]; exact sum_stagePolicy_mul_optQVal_le M hpt h s
  have hbm := hmax (episodicBoltzmannOptPolicy M φ ζ μ B)
    (hlin.episodicBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le)
  have hbg := (boltzmann_stage_init_gap hlin ρ hB h).2
  exact ⟨sub_nonneg.mpr hle, by linarith⟩

private theorem init_gap_of_stage0 (M : EpisodicMDP S A H) (ρ : Measure S)
    {B : ℝ} (hB : 0 < B) {π : Fin H → S → A → ℝ}
    (hstep : ∀ hH : 0 < H,
      0 ≤ (∫ s, episodicOptVVal M (⟨0, hH⟩ : Fin H).castSucc s ∂ρ) -
          proxyVStageInit ρ (episodicOptQVal M) π ⟨0, hH⟩ ∧
        (∫ s, episodicOptVVal M (⟨0, hH⟩ : Fin H).castSucc s ∂ρ) -
          proxyVStageInit ρ (episodicOptQVal M) π ⟨0, hH⟩ ≤ Real.log (Fintype.card A) / B) :
    0 ≤ episodicOptVInit M ρ - proxyVInit H ρ (episodicOptQVal M) π ∧
      episodicOptVInit M ρ - proxyVInit H ρ (episodicOptQVal M) π ≤
        Real.log (Fintype.card A) / B := by
  by_cases hH : 0 < H
  · have hcast : (0 : Fin (H + 1)) = (⟨0, hH⟩ : Fin H).castSucc := by ext; rfl
    simpa only [episodicOptVInit_apply, hcast, proxyVInit_of_pos hH] using hstep hH
  · obtain rfl : H = 0 := by omega
    rw [episodicOptVInit_apply, proxyVInit_zero, show (0 : Fin 1) = Fin.last 0 from rfl]
    simp only [episodicOptVVal_last, integral_zero, sub_self, le_refl, true_and]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))) hB.le

/-- **`ρ`-integrated episode initial approximation bound** for any `ρ`-argmax policy. -/
theorem episodic_rho_argmax_init_value_gap (hlin : IsEpisodicLinearMDP M d φ ζ μ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B) {π_tilde : Fin H → S → A → ℝ}
    (hπ_tilde : π_tilde ∈ Set.pi Set.univ (logLinearPolicyClass φ B))
    (hmax : ∀ π' ∈ Set.pi Set.univ (logLinearPolicyClass φ B),
      proxyVInit H ρ (episodicOptQVal M) π' ≤ proxyVInit H ρ (episodicOptQVal M) π_tilde) :
    0 ≤ episodicOptVInit M ρ - proxyVInit H ρ (episodicOptQVal M) π_tilde ∧
      episodicOptVInit M ρ - proxyVInit H ρ (episodicOptQVal M) π_tilde ≤
        Real.log (Fintype.card A) / B :=
  init_gap_of_stage0 M ρ hB fun hH ↦
    episodic_rho_argmax_stage_value_gap hlin ρ hB hπ_tilde ⟨0, hH⟩ fun π' hπ' ↦ by
      simpa only [proxyVInit_of_pos hH] using hmax π' hπ'

/-- Initial-distribution expectation gap for `episodicBoltzmannOptPolicy`. -/
theorem episodic_boltzmann_init_value_gap (hlin : IsEpisodicLinearMDP M d φ ζ μ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 < B) :
    0 ≤ episodicOptVInit M ρ -
        proxyVInit H ρ (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) ∧
      episodicOptVInit M ρ -
        proxyVInit H ρ (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ B) ≤
        Real.log (Fintype.card A) / B :=
  init_gap_of_stage0 M ρ hB fun hH ↦ boltzmann_stage_init_gap hlin ρ hB ⟨0, hH⟩

/-- Existence of a `ρ`-argmax policy profile `\widetilde{\pi}^\star \in \prod_h \mathcal{P}_h`
maximizing `proxyVStageInit ρ (episodicOptQVal M) · h` at every stage `h : Fin H`. -/
theorem exists_episodic_rho_argmax_logLinearPolicy (hlin : IsEpisodicLinearMDP M d φ ζ μ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {B : ℝ} (hB : 0 ≤ B) :
    ∃ π_tilde ∈ Set.pi Set.univ (logLinearPolicyClass φ B),
      ∀ (h : Fin H), ∀ π' ∈ Set.pi Set.univ (logLinearPolicyClass φ B),
        proxyVStageInit ρ (episodicOptQVal M) π' h ≤
          proxyVStageInit ρ (episodicOptQVal M) π_tilde h := by
  have hstage (h : Fin H) : ∃ w_star ∈ logLinearParamSet d H B, ∀ w ∈ logLinearParamSet d H B,
      (∫ s, ∑ a : A, logLinearStagePolicy (φ h) w s a * episodicOptQVal M h (s, a) ∂ρ) ≤
        ∫ s, ∑ a : A, logLinearStagePolicy (φ h) w_star s a * episodicOptQVal M h (s, a) ∂ρ := by
    let F (w : EuclideanSpace ℝ (Fin d)) (s : S) :=
      ∑ a : A, logLinearStagePolicy (φ h) w s a * episodicOptQVal M h (s, a)
    have hp (w) := isStagePolicy_logLinearStagePolicy (hlin.measurable_φ h) w
    have hmeas (w) := (hp w).measurable_sum_mul (measurable_episodicOptQVal M h)
    have hint (w) : Integrable (F w) ρ := integrable_of_abs_le' (hmeas w) (H : ℝ)
      fun s ↦ (hp w).abs_sum_mul_le fun a ↦ abs_episodicOptQVal_le_horizon M h (s, a)
    have hlip : LipschitzWith (2 * (H : ℝ≥0)) (fun w ↦ ∫ s, F w s ∂ρ) := by
      refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
      rw [show ((2 * (H : ℝ≥0) : ℝ≥0) : ℝ) = 2 * (H : ℝ) from by push_cast; rfl, Real.dist_eq,
        ← integral_sub (hint w₁) (hint w₂)]
      have hpt (s : S) : |F w₁ s - F w₂ s| ≤ 2 * (H : ℝ) * dist w₁ w₂ := by
        dsimp only [F]; rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : A, |logLinearStagePolicy (φ h) w₁ s a * episodicOptQVal M h (s, a) -
                logLinearStagePolicy (φ h) w₂ s a * episodicOptQVal M h (s, a)|
            ≤ ∑ a : A, |logLinearStagePolicy (φ h) w₁ s a -
                logLinearStagePolicy (φ h) w₂ s a| * (H : ℝ) := Finset.sum_le_sum fun a _ ↦ by
              rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left
                (abs_episodicOptQVal_le_horizon M h (s, a)) (abs_nonneg _)
          _ ≤ 2 * (H : ℝ) * dist w₁ w₂ := by
              rw [← Finset.sum_mul, dist_eq_norm]
              exact (mul_le_mul_of_nonneg_right
                (logLinearStagePolicy_l1_sub_le (hlin.norm_φ_le h) w₁ w₂ s)
                (Nat.cast_nonneg H)).trans_eq (by ring)
      have hb := abs_integral_le_mul_univ ρ ((hmeas w₁).sub (hmeas w₂)) hpt
      rw [measure_univ, ENNReal.toReal_one, mul_one] at hb; exact hb
    obtain ⟨w_star, hw_mem, hw_max⟩ := (isCompact_logLinearParamSet d H B).exists_isMaxOn
      ⟨0, zero_mem_logLinearParamSet hB⟩ hlip.continuous.continuousOn
    exact ⟨w_star, hw_mem, fun w hw ↦ hw_max hw⟩
  choose w_star hw_mem hw_max using hstage
  refine ⟨fun h ↦ logLinearStagePolicy (φ h) (w_star h),
    fun h _ ↦ ⟨w_star h, hw_mem h, rfl⟩, fun h π' hπ' ↦ ?_⟩
  rcases hπ' h (Set.mem_univ h) with ⟨w', hw', hw'_eq⟩
  simp only [proxyVStageInit_apply, proxyVStage_apply, ← hw'_eq]; exact hw_max h w' hw'

end BoltzmannApproximation

section RhoArgmaxCounterexample

private theorem totalVariation_toSignedMeasure_eq {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] : ν.toSignedMeasure.totalVariation = ν := by
  let j : JordanDecomposition S := ⟨ν, 0, Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = ν.toSignedMeasure := by
    ext1 E _; rw [JordanDecomposition.toSignedMeasure, sub_apply]; simp [j]
  rw [signedMeasure_totalVariation_eq_add, show ν.toSignedMeasure.toJordanDecomposition = j by
    rw [← hj, JordanDecomposition.toJordanDecomposition_toSignedMeasure]]
  simp [j]

/-- **Counterexample to uniform pointwise suboptimality of a `ρ`-argmax log-linear policy**:
there exist a 2-state (`Bool`), 2-action (`Bool`), horizon-`1`, dimension-`3` linear MDP `M`
satisfying `IsEpisodicLinearMDP M 3 φ ζ μ`, parameter `B = 10 > 0`, initial probability
distribution `ρ = Measure.dirac false`, and
`π_tilde ∈ Set.pi Set.univ (logLinearPolicyClass φ 10)` maximizing
`proxyVStageInit ρ (episodicOptQVal M) · 0` over `logLinearPolicyClass φ 10`, yet at `s = true`,
`Real.log (Fintype.card Bool) / 10 < episodicOptVVal M 0 true -
proxyVStage (episodicOptQVal M) π_tilde 0 true`. -/
theorem exists_episodic_rho_argmax_pointwise_counterexample :
    ∃ (M : EpisodicMDP Bool Bool 1)
      (φ : Fin 1 → Bool × Bool → EuclideanSpace ℝ (Fin 3))
      (ζ : Fin 1 → EuclideanSpace ℝ (Fin 3))
      (μ : Fin 1 → Fin 3 → MeasureTheory.SignedMeasure Bool)
      (π_tilde : Fin 1 → Bool → Bool → ℝ),
      IsEpisodicLinearMDP M 3 φ ζ μ ∧
      π_tilde ∈ Set.pi Set.univ (logLinearPolicyClass φ 10) ∧
      (∀ π' ∈ Set.pi Set.univ (logLinearPolicyClass φ 10),
        proxyVStageInit (Measure.dirac false) (episodicOptQVal M) π' 0 ≤
          proxyVStageInit (Measure.dirac false) (episodicOptQVal M) π_tilde 0) ∧
      Real.log (Fintype.card Bool) / 10 <
        episodicOptVVal M 0 true - proxyVStage (episodicOptQVal M) π_tilde 0 true := by
  let r₀ : Bool × Bool → ℝ := fun sa ↦ if sa.1 && sa.2 then (4 / 5 : ℝ) else 0
  let M : EpisodicMDP Bool Bool 1 :=
    { P := fun _ ↦ Kernel.const (Bool × Bool) (Measure.dirac false)
      isMarkov := fun _ ↦ inferInstance, r := fun _ ↦ r₀
      measurable_r := fun _ ↦ Measurable.of_discrete
      r_nonneg := fun _ ⟨s, a⟩ ↦ by cases s <;> cases a <;> norm_num [r₀]
      r_le_one := fun _ ⟨s, a⟩ ↦ by cases s <;> cases a <;> norm_num [r₀] }
  let φ : Fin 1 → Bool × Bool → EuclideanSpace ℝ (Fin 3) :=
    fun _ sa ↦ WithLp.toLp 2 ![(3 / 5 : ℝ), r₀ sa, 0]
  let ζ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![0, 1, 0]
  let ν₀ : Measure Bool := (5 / 3 : ℝ≥0) • Measure.dirac false
  let μ : Fin 1 → Fin 3 → MeasureTheory.SignedMeasure Bool := fun _ ↦ ![ν₀.toSignedMeasure, 0, 0]
  let π_tilde : Fin 1 → Bool → Bool → ℝ := fun h ↦ logLinearStagePolicy (φ h) 0
  have hlin : IsEpisodicLinearMDP M 3 φ ζ μ := by
    refine ⟨fun _ ↦ Measurable.of_discrete, ?_, ?_, ?_, ?_, ?_⟩
    · intro h ⟨s, a⟩; fin_cases h; rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      cases s <;> cases a <;> simp [φ, r₀] <;> norm_num
    · intro h; fin_cases h; rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact Real.sqrt_le_sqrt (by simp [ζ])
    · intro h; fin_cases h; rw [signedMeasureTVNorm_apply, Fin.sum_univ_three]
      have h0 : (μ 0 0).totalVariation Set.univ = (5 / 3 : ℝ≥0) := by
        change ν₀.toSignedMeasure.totalVariation Set.univ = _
        rw [totalVariation_toSignedMeasure_eq]; simp [ν₀]
      have h1 : (μ 0 1).totalVariation Set.univ = 0 := by
        change (0 : SignedMeasure Bool).totalVariation Set.univ = 0
        rw [SignedMeasure.totalVariation_zero]; simp
      rw [h0, h1, show (μ 0 2).totalVariation Set.univ = 0 from h1]
      exact Real.sqrt_le_sqrt (by norm_num)
    · intro h ⟨s, a⟩; fin_cases h; rw [PiLp.inner_apply, Fin.sum_univ_three]
      cases s <;> cases a <;> simp [M, φ, ζ, r₀]
    · intro h _ E hE; fin_cases h; rw [Fin.sum_univ_three]
      have hμ0 : μ 0 0 E = (5 / 3 : ℝ) * (Measure.dirac false E).toReal := by
        change ν₀.toSignedMeasure E = _
        rw [Measure.toSignedMeasure_apply_measurable hE, Measure.real]
        simp only [ν₀, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_ofNat]
      rw [hμ0, show μ 0 1 E = 0 from rfl, show μ 0 2 E = 0 from rfl]; simp [M, φ]; ring
  have hQ (sa : Bool × Bool) : episodicOptQVal M 0 sa = r₀ sa := by
    rw [episodicOptQVal_apply, show (0 : Fin 1).succ = Fin.last 1 from rfl]
    simp only [episodicOptVVal_last, integral_zero, add_zero, M]
  have hzero (π₀) : proxyVStageInit (Measure.dirac false) (episodicOptQVal M) π₀ 0 = 0 := by
    rw [proxyVStageInit_apply, integral_dirac, proxyVStage_apply, Fintype.sum_bool,
      hQ (false, true), hQ (false, false)]; simp [r₀]
  have hV_true : episodicOptVVal M 0 true = (4 / 5 : ℝ) := by
    rw [show (0 : Fin (1 + 1)) = (0 : Fin 1).castSucc from rfl, episodicOptVVal_castSucc]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun a : Bool ↦ episodicOptQVal M 0 (true, a)) =
        max (episodicOptQVal M 0 (true, true)) (episodicOptQVal M 0 (true, false)) :=
      le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by cases a <;> simp) (max_le
        (Finset.le_sup' (fun a : Bool ↦ episodicOptQVal M 0 (true, a)) (Finset.mem_univ true))
        (Finset.le_sup' (fun a : Bool ↦ episodicOptQVal M 0 (true, a)) (Finset.mem_univ false)))
    rw [hsup, hQ (true, true), hQ (true, false)]; norm_num [r₀]
  have hproxy_true : proxyVStage (episodicOptQVal M) π_tilde 0 true = (2 / 5 : ℝ) := by
    rw [proxyVStage_apply, Fintype.sum_bool, hQ (true, true), hQ (true, false)]
    simp only [π_tilde, logLinearStagePolicy_apply, Finset.softmax_apply, inner_zero_right,
      Real.exp_zero, Fintype.sum_bool, r₀]; norm_num
  refine ⟨M, φ, ζ, μ, π_tilde, hlin,
    fun _ _ ↦ ⟨0, zero_mem_logLinearParamSet (by norm_num), rfl⟩,
    fun π' _ ↦ by rw [hzero π', hzero π_tilde], ?_⟩
  rw [hV_true, hproxy_true, Fintype.card_bool]
  linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]

end RhoArgmaxCounterexample

/-! ### 5. Elliptical-Potential Cumulative Value-Difference Bound -/

/-- Effective linear information dimension `d(\lambda) = d \log(1 + T / (d \lambda))`. -/
def episodicLinearInfoDim (d T : ℕ) (reg : ℝ) : ℝ :=
  (d : ℝ) * Real.log (1 + (T : ℝ) / ((d : ℝ) * reg))
theorem episodicLinearInfoDim_def (d T : ℕ) : episodicLinearInfoDim d T =
    fun reg ↦ (d : ℝ) * Real.log (1 + (T : ℝ) / ((d : ℝ) * reg)) := by rfl
@[simp, grind =] theorem episodicLinearInfoDim_apply (d T : ℕ) (reg : ℝ) :
    episodicLinearInfoDim d T reg = (d : ℝ) * Real.log (1 + (T : ℝ) / ((d : ℝ) * reg)) := by rfl
theorem episodicLinearInfoDim_nonneg {d : ℕ} (hd : 0 < d) (T : ℕ) {reg : ℝ} (hreg : 0 < reg) :
    0 ≤ episodicLinearInfoDim d T reg := by
  rw [episodicLinearInfoDim_apply]
  have : 0 ≤ (T : ℝ) / ((d : ℝ) * reg) :=
    div_nonneg (Nat.cast_nonneg T) (mul_pos (Nat.cast_pos.mpr hd) hreg).le
  exact mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))

section EllipticalAlgebra
variable {d : ℕ}

private theorem abs_inner_le_sqrt_mahalanobisSq_mul
    {A_mat : Matrix (Fin d) (Fin d) ℝ} (hA : A_mat.PosDef) (x w : EuclideanSpace ℝ (Fin d)) :
    |inner ℝ x w| ≤ Real.sqrt (mahalanobisSq A_mat w) * Real.sqrt (mahalanobisSq A_mat⁻¹ x) := by
  have hAAinv : A_mat * A_mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A_mat ((Matrix.isUnit_iff_isUnit_det A_mat).mp hA.isUnit)
  have hP : 0 ≤ mahalanobisSq A_mat w := mahalanobisSq_nonneg hA.posSemidef w
  have hquad (c : ℝ) :
      0 ≤ mahalanobisSq A_mat w * c ^ 2 - 2 * inner ℝ x w * c + mahalanobisSq A_mat⁻¹ x := by
    let u : Fin d → ℝ := c • w.ofLp - A_mat⁻¹ *ᵥ x.ofLp
    have hu_nn : 0 ≤ u ⬝ᵥ (A_mat *ᵥ u) := hA.posSemidef.dotProduct_mulVec_nonneg u
    have hAu : A_mat *ᵥ u = c • (A_mat *ᵥ w.ofLp) - x.ofLp := by
      simp [u, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAAinv]
    have hc1 : (A_mat⁻¹ *ᵥ x.ofLp) ⬝ᵥ (A_mat *ᵥ w.ofLp) = inner ℝ x w := by
      have hAt : A_matᵀ = A_mat := hA.isHermitian
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt,
        Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hc2 : w.ofLp ⬝ᵥ x.ofLp = inner ℝ x w := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial]
    rw [hAu] at hu_nn
    simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hc1, hc2, dotProduct_comm (A_mat⁻¹ *ᵥ x.ofLp)] at hu_nn
    rw [mahalanobisSq_apply, mahalanobisSq_apply]; linarith
  have hsq : (inner ℝ x w) ^ 2 ≤ mahalanobisSq A_mat w * mahalanobisSq A_mat⁻¹ x := by
    rcases eq_or_lt_of_le hP with h0 | hpos
    · rw [← h0, zero_mul]; by_contra! hR
      have hq := hquad ((mahalanobisSq A_mat⁻¹ x + 1) / (2 * inner ℝ x w))
      rw [← h0, zero_mul, zero_sub] at hq
      have hne : inner ℝ x w ≠ 0 := fun e ↦ by simp [e] at hR
      linarith [hq, mul_div_cancel₀ (mahalanobisSq A_mat⁻¹ x + 1) (mul_ne_zero two_ne_zero hne)]
    · have := mul_le_mul_of_nonneg_left (hquad (inner ℝ x w / mahalanobisSq A_mat w)) hpos.le
      have hr : mahalanobisSq A_mat w * (mahalanobisSq A_mat w *
            (inner ℝ x w / mahalanobisSq A_mat w) ^ 2 -
          2 * inner ℝ x w * (inner ℝ x w / mahalanobisSq A_mat w) + mahalanobisSq A_mat⁻¹ x) =
          mahalanobisSq A_mat w * mahalanobisSq A_mat⁻¹ x - (inner ℝ x w) ^ 2 := by
        field_simp [hpos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hP, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

private theorem sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) :=
  (le_abs_self _).trans <| by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s a b)

private theorem two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

private theorem mahalanobisSq_seqGramMatrix (reg : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq (seqGramMatrix (reg • 1) x t) w =
      reg * ‖w‖ ^ 2 + ∑ i ∈ Finset.range t, (inner ℝ (x i) w) ^ 2 := by
  rw [mahalanobisSq_apply, seqGramMatrix_eq, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum]
  congr 1
  · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      dotProduct]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq])
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (Matrix.vecMulVec (x i).ofLp (x i).ofLp) *ᵥ w.ofLp =
        ((x i).ofLp ⬝ᵥ w.ofLp) • (x i).ofLp := by
      ext k; simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
        mul_left_comm, mul_comm]
    have hdot : (x i).ofLp ⬝ᵥ w.ofLp = inner ℝ (x i) w := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm w.ofLp _, hdot, sq]

private theorem sum_inner_le_elliptical_bound {H T : ℕ}
    (x_seq : Fin H → ℕ → EuclideanSpace ℝ (Fin d)) (hx_norm : ∀ h, ∀ i < T, ‖x_seq h i‖ ≤ 1)
    (W_t : {t // t ∈ Finset.range T} → Fin H → EuclideanSpace ℝ (Fin d))
    (hW_norm : ∀ t h, ‖W_t t h‖ ≤ 2 * (H : ℝ) * Real.sqrt d)
    (h_abs : ∀ t h, |inner ℝ (x_seq h t.1) (W_t t h)| ≤ 2 * (H : ℝ))
    {η reg S_bell : ℝ} (hη : 0 < η) (hreg : 0 < reg) (hS_nn : 0 ≤ S_bell)
    (hD_nn : 0 ≤ episodicLinearInfoDim d T reg)
    (hS_bound : ∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
      (inner ℝ (x_seq h i.1) (W_t t h)) ^ 2 ≤ S_bell) :
    ∑ t ∈ (Finset.range T).attach, ∑ h : Fin H, |inner ℝ (x_seq h t.1) (W_t t h)| ≤
      η * S_bell + (6 * (H : ℝ) ^ 2 + (H : ℝ) / η) * episodicLinearInfoDim d T reg +
        (H : ℝ) ^ 2 * reg * (d : ℝ) * (T : ℝ) := by
  classical
  let I_T := episodicLinearInfoDim d T reg
  let C := 4 * (H : ℝ) ^ 2 * reg * (d : ℝ)
  let Λ (h : Fin H) (t : ℕ) := seqGramMatrix (reg • 1) (x_seq h) t
  have hΛ_pd (h t) : (Λ h t).PosDef := seqGramMatrix_posDef (Matrix.PosDef.one.smul hreg) _ t
  let u (t : ℕ) (h : Fin H) := mahalanobisSq (Λ h t)⁻¹ (x_seq h t)
  have hu_nn (t h) : 0 ≤ u t h := mahalanobisSq_nonneg (hΛ_pd h t).inv.posSemidef _
  let idx := (Finset.range T).attach ×ˢ (Finset.univ : Finset (Fin H))
  let m (p : {t // t ∈ Finset.range T} × Fin H) := min 1 (u p.1.1 p.2)
  let s_th (p : {t // t ∈ Finset.range T} × Fin H) :=
    ∑ i ∈ (Finset.range p.1.1).attach, (inner ℝ (x_seq p.2 i.1) (W_t p.1 p.2)) ^ 2
  have hpot : ∑ p ∈ idx, m p ≤ 2 * (H : ℝ) * I_T := by
    rw [Finset.sum_product, Finset.sum_attach (Finset.range T)
      (fun t ↦ ∑ h : Fin H, min 1 (u t h)), Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 * I_T) fun h _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    simpa only [one_pow, mul_one, mul_assoc, ← episodicLinearInfoDim_apply] using
      sum_min_one_mahalanobisSq_ridge_le (B_X := 1) hreg (hx_norm h)
  have hm_nn (p) : 0 ≤ m p := le_min zero_le_one (hu_nn p.1.1 p.2)
  have hsq_min : (∑ p ∈ idx, (Real.sqrt (m p)) ^ 2) = ∑ p ∈ idx, m p :=
    Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (hm_nn p)
  have ha1 : (∑ p ∈ idx, Real.sqrt C * Real.sqrt (m p)) ≤
      2 * (H : ℝ) ^ 2 * Real.sqrt (2 * reg * (d : ℝ) * (T : ℝ) * I_T) := by
    have hcs := sum_mul_le_sqrt_mul_sqrt idx (fun _ ↦ Real.sqrt C) (fun p ↦ Real.sqrt (m p))
    rw [show (∑ _p ∈ idx, (Real.sqrt C) ^ 2) = (T : ℝ) * (H : ℝ) * C by
        rw [Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_product,
          Finset.card_attach, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul], hsq_min] at hcs
    refine hcs.trans ?_
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * (H : ℝ) ^ 2),
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_left hpot (by positivity)).trans_eq
      (by dsimp [C]; ring)
  have ha2 : (∑ p ∈ idx, Real.sqrt (s_th p) * Real.sqrt (m p)) ≤
      Real.sqrt (2 * (H : ℝ) * I_T * S_bell) := by
    have hcs := sum_mul_le_sqrt_mul_sqrt idx (fun p ↦ Real.sqrt (s_th p))
      (fun p ↦ Real.sqrt (m p))
    have hsq1 : (∑ p ∈ idx, (Real.sqrt (s_th p)) ^ 2) ≤ S_bell := by
      rw [Finset.sum_product]
      have hsq_s (t : {t // t ∈ Finset.range T}) (h : Fin H) :
          Real.sqrt (s_th (t, h)) ^ 2 = s_th (t, h) :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp_rw [hsq_s]; dsimp only [s_th]
      rwa [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)]
    rw [hsq_min] at hcs; refine hcs.trans ?_
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt <| (mul_le_mul hsq1 hpot (Finset.sum_nonneg fun p _ ↦ hm_nn p)
      hS_nn).trans_eq (mul_comm _ _)
  have hW_mahal (p : {t // t ∈ Finset.range T} × Fin H) :
      Real.sqrt (mahalanobisSq (Λ p.2 p.1.1) (W_t p.1 p.2)) ≤
        Real.sqrt C + Real.sqrt (s_th p) := by
    have hreg_le : reg * ‖W_t p.1 p.2‖ ^ 2 ≤ C :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW_norm p.1 p.2) 2)
        hreg.le).trans_eq (by
          dsimp [C]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
    have hm_le : mahalanobisSq (Λ p.2 p.1.1) (W_t p.1 p.2) ≤ C + s_th p := by
      rw [mahalanobisSq_seqGramMatrix, ← Finset.sum_attach (Finset.range p.1.1)
        (fun i ↦ (inner ℝ (x_seq p.2 i) (W_t p.1 p.2)) ^ 2)]
      exact add_le_add_left hreg_le _
    refine Real.sqrt_le_left (by positivity) |>.mpr (hm_le.trans ?_)
    have hS0 : 0 ≤ s_th p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt (show 0 ≤ C by positivity), Real.sq_sqrt hS0,
      mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg (s_th p))]
  have hsplit : ∑ t ∈ (Finset.range T).attach, ∑ h : Fin H, |inner ℝ (x_seq h t.1) (W_t t h)| =
      (∑ p ∈ idx, if u p.1.1 p.2 ≤ 1 then |inner ℝ (x_seq p.2 p.1.1) (W_t p.1 p.2)| else 0) +
      (∑ p ∈ idx, if u p.1.1 p.2 ≤ 1 then 0 else
        |inner ℝ (x_seq p.2 p.1.1) (W_t p.1 p.2)|) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨t, h⟩ _ ↦ ?_; split_ifs <;> simp
  have hterm_a : (∑ p ∈ idx, if u p.1.1 p.2 ≤ 1 then
        |inner ℝ (x_seq p.2 p.1.1) (W_t p.1 p.2)| else 0) ≤
      2 * (H : ℝ) ^ 2 * Real.sqrt (2 * reg * (d : ℝ) * (T : ℝ) * I_T) +
        Real.sqrt (2 * (H : ℝ) * I_T * S_bell) := by
    refine le_trans ?_ (add_le_add ha1 ha2)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with hle
    · refine ((abs_inner_le_sqrt_mahalanobisSq_mul (hΛ_pd p.2 p.1.1) _ _).trans ?_).trans_eq
        (add_mul _ _ _)
      exact mul_le_mul (hW_mahal p) (by dsimp [m]; rw [min_eq_right hle])
        (Real.sqrt_nonneg _) (by positivity)
    · positivity
  have hterm_b : (∑ p ∈ idx, if u p.1.1 p.2 ≤ 1 then 0 else
        |inner ℝ (x_seq p.2 p.1.1) (W_t p.1 p.2)|) ≤ 4 * (H : ℝ) ^ 2 * I_T := by
    have hpt : (∑ p ∈ idx, if u p.1.1 p.2 ≤ 1 then 0 else
          |inner ℝ (x_seq p.2 p.1.1) (W_t p.1 p.2)|) ≤ 2 * (H : ℝ) * ∑ p ∈ idx, m p := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      split_ifs with hle
      · exact mul_nonneg (by positivity) (hm_nn p)
      · simpa only [m, min_eq_left (not_le.mp hle).le, mul_one] using h_abs p.1 p.2
    exact (hpt.trans (mul_le_mul_of_nonneg_left hpot (by positivity))).trans_eq (by ring)
  have ham1 : 2 * (H : ℝ) ^ 2 * Real.sqrt (2 * reg * (d : ℝ) * (T : ℝ) * I_T) ≤
      (H : ℝ) ^ 2 * (reg * (d : ℝ) * (T : ℝ) + 2 * I_T) := by
    have h2 := two_mul_sqrt_mul_le_add (by positivity : 0 ≤ reg * (d : ℝ) * (T : ℝ))
      (by positivity : 0 ≤ 2 * I_T)
    rw [show reg * (d : ℝ) * (T : ℝ) * (2 * I_T) = 2 * reg * (d : ℝ) * (T : ℝ) * I_T by ring]
      at h2
    nlinarith [sq_nonneg (H : ℝ)]
  have ham2 : Real.sqrt (2 * (H : ℝ) * I_T * S_bell) ≤ (H : ℝ) * I_T / η + η * S_bell := by
    let X := (H : ℝ) * I_T / η; let Y := η * S_bell
    have hxy : 2 * (H : ℝ) * I_T * S_bell ≤ 2 ^ 2 * (X * Y) := by
      have : 2 ^ 2 * (X * Y) = 4 * ((H : ℝ) * I_T * S_bell) := by
        dsimp [X, Y]; field_simp [hη.ne']; ring
      have : 0 ≤ (H : ℝ) * I_T * S_bell := by positivity
      linarith
    have h2 := two_mul_sqrt_mul_le_add (by positivity : 0 ≤ X) (mul_nonneg hη.le hS_nn)
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2)] at h2
    exact (Real.sqrt_le_sqrt hxy).trans h2
  have hrew : (H : ℝ) * I_T / η = ((H : ℝ) / η) * I_T := by ring
  linarith

end EllipticalAlgebra

section ValueDiffBound
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] {H d : ℕ}

omit [MeasurableSpace S] [MeasurableSpace A] [Fintype A] in
private theorem sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {g : X → ℝ}
    (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂ν) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂ν := by
  let μ_g : ℝ := ∫ x, g x ∂ν
  have hg : Integrable g ν := integrable_of_abs_le' (μ := ν) hg_meas C hg_bdd
  have hsq : Integrable (fun x ↦ (g x) ^ 2) ν :=
    integrable_of_abs_le' (hg_meas.pow_const 2) (max C 0 ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hg_bdd x).trans (le_max_left C 0)) 2
  have hlin : Integrable (fun x ↦ 2 * μ_g * g x - μ_g ^ 2) ν :=
    (hg.const_mul (2 * μ_g)).sub (integrable_const (μ_g ^ 2))
  have hnn : 0 ≤ ∫ x, ((g x) ^ 2 - (2 * μ_g * g x - μ_g ^ 2)) ∂ν := by
    rw [show (fun x ↦ (g x) ^ 2 - (2 * μ_g * g x - μ_g ^ 2)) = fun x ↦ (g x - μ_g) ^ 2 by
      ext x; ring]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub hsq hlin, integral_sub (hg.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hnn
  nlinarith

private def expectedFeatureVec (M : EpisodicMDP S A H) (ρ : Measure S)
    (φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (π : Fin H → S → A → ℝ)
    (hπ : IsEpisodicPolicy π) (h : Fin H) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ∫ sa, (φ h sa).ofLp j ∂(episodicVisitationMeasure M ρ π hπ h)

variable {M : EpisodicMDP S A H} {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
  {ζ : Fin H → EuclideanSpace ℝ (Fin d)} {μ : Fin H → Fin d → MeasureTheory.SignedMeasure S}

private theorem inner_expectedFeatureVec_eq_integral
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H)
    (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (expectedFeatureVec M ρ φ π hπ h) w =
      ∫ sa, inner ℝ (φ h sa) w ∂(episodicVisitationMeasure M ρ π hπ h) := by
  let ν := episodicVisitationMeasure M ρ π hπ h
  have hci (j : Fin d) : Integrable (fun sa ↦ w.ofLp j * (φ h sa).ofLp j) ν :=
    (integrable_of_abs_le' (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp
      (hlin.measurable_φ h)) 1 fun sa ↦ ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (φ h sa) j)).trans (hlin.norm_φ_le h sa)).const_mul (w.ofLp j)
  rw [show (fun sa ↦ inner ℝ (φ h sa) w) = fun sa ↦ ∑ j : Fin d, w.ofLp j * (φ h sa).ofLp j by
      ext sa; simp [PiLp.inner_apply],
    integral_finsetSum _ fun j _ ↦ hci j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [expectedFeatureVec, WithLp.ofLp_toLp]
  rw [RCLike.inner_apply, conj_trivial, integral_const_mul, mul_comm]

private theorem norm_expectedFeatureVec_le_one
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H) :
    ‖expectedFeatureVec M ρ φ π hπ h‖ ≤ 1 := by
  let x := expectedFeatureVec M ρ φ π hπ h
  have hsq : ‖x‖ ^ 2 ≤ ‖x‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_expectedFeatureVec_eq_integral hlin ρ hπ h x]
    refine (le_abs_self _).trans ?_
    simpa using abs_integral_le_mul_univ (episodicVisitationMeasure M ρ π hπ h)
      (measurable_linearQFunc (hlin.measurable_φ h) x) fun sa ↦ (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (hlin.norm_φ_le h sa) (norm_nonneg x)).trans_eq (one_mul _))
  change ‖x‖ ≤ 1; rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos <;> nlinarith

/-- **Cumulative value-difference bound for episodic linear MDPs**: under `IsEpisodicLinearMDP`
with `0 < d`, `0 < η`, and `0 < reg`, the sum of `|V^{\pi_t}_{f_t}(\rho) - V^{\pi_t}(\rho)|`
over `t < T` is bounded by `\eta` times the historical squared Bellman error plus
`(6 H^2 + H / \eta) d(\mathrm{reg}) + H^2 \mathrm{reg} \, d T`. -/
theorem episodic_linear_value_diff_bound
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (hd : 0 < d) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (T : ℕ) (f_seq : ℕ → Fin H → S × A → ℝ)
    (hf : ∀ t < T, f_seq t ∈ Set.pi Set.univ (linearQClass φ))
    (π_seq : ℕ → Fin H → S → A → ℝ) (hπ : ∀ t < T, IsEpisodicPolicy (π_seq t))
    {η reg : ℝ} (hη : 0 < η) (hreg : 0 < reg) :
    ∑ t ∈ Finset.range T, |proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)| ≤
      η * ∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
        (∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
          ∂(episodicVisitationMeasure M ρ (π_seq i.1)
            (hπ i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))) h)) +
      (6 * (H : ℝ) ^ 2 + (H : ℝ) / η) * episodicLinearInfoDim d T reg +
      (H : ℝ) ^ 2 * reg * (d : ℝ) * (T : ℝ) := by
  classical
  let x_seq (h : Fin H) (i : ℕ) : EuclideanSpace ℝ (Fin d) :=
    if hi : i < T then expectedFeatureVec M ρ φ (π_seq i) (hπ i hi) h else 0
  have hx_norm (h) (i : ℕ) (hi : i < T) : ‖x_seq h i‖ ≤ 1 := by
    simp only [x_seq, hi, ↓reduceDIte]; exact norm_expectedFeatureVec_le_one hlin ρ (hπ i hi) h
  choose θ_t hθ_mem hθ_eq using fun (t : {t // t ∈ Finset.range T}) (h : Fin H) ↦
    mem_linearQClass_iff.mp (hf t.1 (Finset.mem_range.mp t.2) h (Set.mem_univ h))
  let W_t (t : {t // t ∈ Finset.range T}) (h : Fin H) :=
    θ_t t h - bellmanBackupWeight ζ μ (π_seq t.1) (f_seq t.1) h
  have hW_norm (t h) : ‖W_t t h‖ ≤ 2 * (H : ℝ) * Real.sqrt d := by
    have ht := Finset.mem_range.mp t.2
    exact (norm_sub_le _ _).trans (by
      linarith [norm_le_horizon_of_mem_linearQParamSet (hθ_mem t h),
        norm_le_horizon_of_mem_linearQParamSet
          (hlin.bellmanBackupWeight_mem_linearQParamSet (hπ t.1 ht) (hf t.1 ht) h)])
  have hE (t : {t // t ∈ Finset.range T}) (h : Fin H) :
      (∀ sa, f_seq t.1 h sa - episodicBellmanOp M (π_seq t.1) (f_seq t.1) h sa =
        inner ℝ (φ h sa) (W_t t h)) ∧
      (∀ sa, |f_seq t.1 h sa - episodicBellmanOp M (π_seq t.1) (f_seq t.1) h sa| ≤ 2 * (H : ℝ)) ∧
      Measurable
        (fun sa ↦ f_seq t.1 h sa - episodicBellmanOp M (π_seq t.1) (f_seq t.1) h sa) := by
    have ht := Finset.mem_range.mp t.2
    refine ⟨fun sa ↦ ?_, fun sa ↦ (abs_sub _ _).trans ?_, ?_⟩
    · rw [← congr_fun (hθ_eq t h) sa,
        congr_fun (hlin.episodicBellmanOp_eq_linearQFunc (hπ t.1 ht) (hf t.1 ht) h) sa,
        linearQFunc_apply, linearQFunc_apply, ← inner_sub_right]
    · linarith [abs_le_horizon_of_mem_pi_linearQClass (hf t.1 ht) h sa,
        abs_le_horizon_of_mem_pi_linearQClass
          (hlin.episodicBellmanOp_mem_linearQClass (hπ t.1 ht) (hf t.1 ht)) h sa]
    · exact (measurable_of_mem_pi_linearQClass hlin.measurable_φ (hf t.1 ht) h).sub
        (measurable_episodicBellmanOp M (hπ t.1 ht)
          (measurable_of_mem_pi_linearQClass hlin.measurable_φ (hf t.1 ht)) h)
  have h_int (t : {t // t ∈ Finset.range T}) (i : ℕ) (hi : i < T) (h : Fin H) :
      inner ℝ (x_seq h i) (W_t t h) =
        ∫ sa, (f_seq t.1 h sa - episodicBellmanOp M (π_seq t.1) (f_seq t.1) h sa)
          ∂(episodicVisitationMeasure M ρ (π_seq i) (hπ i hi) h) := by
    simp only [x_seq, hi, ↓reduceDIte]
    rw [inner_expectedFeatureVec_eq_integral hlin ρ (hπ i hi) h (W_t t h)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ ((hE t h).1 sa).symm)
  have h_abs (t h) : |inner ℝ (x_seq h t.1) (W_t t h)| ≤ 2 * (H : ℝ) := by
    have ht := Finset.mem_range.mp t.2; rw [h_int t t.1 ht h]
    simpa using abs_integral_le_mul_univ
      (episodicVisitationMeasure M ρ (π_seq t.1) (hπ t.1 ht) h) (hE t h).2.2 (hE t h).2.1
  let S_bell : ℝ := ∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
    ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
      ∂(episodicVisitationMeasure M ρ (π_seq i.1)
        (hπ i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))) h)
  have hS_nn : 0 ≤ S_bell := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ episodicSqBellmanErr_nonneg _ _ _ _ _
  have hS_bound : ∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
      (inner ℝ (x_seq h i.1) (W_t t h)) ^ 2 ≤ S_bell :=
    Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ by
      have hi := (Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2); rw [h_int t i.1 hi h]
      exact (sq_integral_le_integral_sq (episodicVisitationMeasure M ρ (π_seq i.1)
        (hπ i.1 hi) h) (hE t h).2.2 (hE t h).2.1).trans_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun sa ↦ by dsimp; rw [episodicSqBellmanErr_apply]; ring))
  have hlhs : ∑ t ∈ Finset.range T,
        |proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)| ≤
      ∑ t ∈ (Finset.range T).attach, ∑ h : Fin H, |inner ℝ (x_seq h t.1) (W_t t h)| := by
    rw [← Finset.sum_attach (Finset.range T)
      (fun t ↦ |proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)|)]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have ht := Finset.mem_range.mp t.2
    rw [proxyVInit_sub_episodicVInit M ρ (hπ t.1 ht)
      (measurable_of_mem_pi_linearQClass hlin.measurable_φ (hf t.1 ht))
      ⟨(H : ℝ), abs_le_horizon_of_mem_pi_linearQClass (hf t.1 ht)⟩]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun h _ ↦ by rw [h_int t t.1 ht h])
  exact hlhs.trans (sum_inner_le_elliptical_bound x_seq hx_norm W_t hW_norm h_abs hη hreg
    hS_nn (episodicLinearInfoDim_nonneg hd T hreg) hS_bound)

/-- Specialization of `episodic_linear_value_diff_bound` when every `π_seq t` (`t : ℕ`) is an
episodic policy, written with plain `Finset.range` sums. -/
theorem episodic_linear_value_diff_bound_of_forall
    (hlin : IsEpisodicLinearMDP M d φ ζ μ) (hd : 0 < d) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (T : ℕ) (f_seq : ℕ → Fin H → S × A → ℝ)
    (hf : ∀ t < T, f_seq t ∈ Set.pi Set.univ (linearQClass φ))
    (π_seq : ℕ → Fin H → S → A → ℝ) (hπ : ∀ t, IsEpisodicPolicy (π_seq t))
    {η reg : ℝ} (hη : 0 < η) (hreg : 0 < reg) :
    ∑ t ∈ Finset.range T, |proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)| ≤
      η * ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, ∑ h : Fin H,
        (∫ sa, episodicSqBellmanErr M (f_seq t) h sa (π_seq t)
          ∂(episodicVisitationMeasure M ρ (π_seq i) (hπ i) h)) +
      (6 * (H : ℝ) ^ 2 + (H : ℝ) / η) * episodicLinearInfoDim d T reg +
      (H : ℝ) ^ 2 * reg * (d : ℝ) * (T : ℝ) := by
  have hsum_eq : (∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
        ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
          ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hπ i.1) h)) =
      ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range t, ∑ h : Fin H,
        ∫ sa, episodicSqBellmanErr M (f_seq t) h sa (π_seq t)
          ∂(episodicVisitationMeasure M ρ (π_seq i) (hπ i) h) := by
    rw [← Finset.sum_attach (Finset.range T) (fun t ↦ ∑ i ∈ Finset.range t, ∑ h : Fin H,
      ∫ sa, episodicSqBellmanErr M (f_seq t) h sa (π_seq t)
        ∂(episodicVisitationMeasure M ρ (π_seq i) (hπ i) h))]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_attach (Finset.range t.1) (fun i ↦
      ∑ h : Fin H, ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
        ∂(episodicVisitationMeasure M ρ (π_seq i) (hπ i) h))
  simpa only [hsum_eq] using
    episodic_linear_value_diff_bound hlin hd ρ T f_seq hf π_seq (fun t _ ↦ hπ t) hη hreg

end ValueDiffBound

end Papers.arxiv_2506_22401
