module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2507_17697.AuxFoundations

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# General Asymptotic Properties of Variational Laplace

This module formalizes Section `sec:resultsgeneral` and its appendix proof from Janis Keck,
*Frequentist Asymptotics of Variational Laplace* (`arXiv:2507.17697`), establishing Proposition
`prop4`, the Variational Laplace remainder `vlRemainder` and first-order fixed-point identity,
Theorem `varlaptheorem` Part 1 (unconditional consistency), repaired Theorem `varlaptheorem` Part 2
(asymptotic efficiency via `tendstoInDistribution_information_equality_multivariateGaussian`),
asymptotic covariance Eq. `asymptoticvariance`, and a coupled 2D Gaussian witness.

## Main declarations

* `Papers.arxiv_2507_17697.eq_of_isLocalMin_update_convex_differentiable`,
  `Papers.arxiv_2507_17697.vlModifiedEnergy`,
  `Papers.arxiv_2507_17697.prop4_varlap_limit_eq_true`: Proposition `prop4` (L972–1002).
* `Papers.arxiv_2507_17697.blockUpdate`, `Papers.arxiv_2507_17697.vlFixedPointEnergy`,
  `Papers.arxiv_2507_17697.vlRemainder`,
  `Papers.arxiv_2507_17697.grad_logLik_eq_vlRemainder_of_isLocalMax`,
  `Papers.arxiv_2507_17697.neg_gradient_klDiv_eq_integral_score`: fixed-point identity
  (Eq. `varlapnearzero`, L1009, L1921–1975) and Condition 5 KL–score interchange (L1022).
* `Papers.arxiv_2507_17697.varlaptheorem_consistency`,
  `Papers.arxiv_2507_17697.varlaptheorem_consistency_of_envelope`: Theorem `varlaptheorem` Part 1
  (L1015–1026, L1910–1979).
* `Papers.arxiv_2507_17697.stochastic_equicontinuity_of_shift_invariant`,
  `Papers.arxiv_2507_17697.tendstoInDistribution_score_clt_iid`,
  `Papers.arxiv_2507_17697.varlaptheorem_asymptotic_efficiency_of_eventually_interior`,
  `Papers.arxiv_2507_17697.varlaptheorem_asymptotic_efficiency`: repaired Theorem
  `varlaptheorem` Part 2 (L1028–1033, L1981–1999).
* `Papers.arxiv_2507_17697.asymptotic_covariance_of_det_ne_zero`,
  `Papers.arxiv_2507_17697.asymptotic_covariance_posDef`,
  `Papers.arxiv_2507_17697.exists_general_vl_coupled_gaussian_witness`: asymptotic covariance
  (Eq. `asymptoticvariance`, L1042–1065) and coupled 2D Gaussian witness.

## Source notes

* In `\label{varlaptheorem}` Part 2 (L1028–1033, L1981–1999), Part 1's hypotheses plus
  `\eqref{fisherconditions}` do not imply `DΨ(θ₀) = -I(θ₀)` or shrinking-neighborhood stochastic
  equicontinuity (van der Vaart Theorem 5.21); `varlaptheorem_asymptotic_efficiency` states both
  explicitly.
* L987 writes a ratio of logarithms where the log-likelihood difference
  `\ln p(y_i|\cdot) - \ln p(y_i|\theta_0)` is intended (cf. L989, L2073); L1915 and L1921 write
  `+` instead of `-` before `(1/2) ∑ tr(H⁻¹ H)` from `Σ_k = -H_k⁻¹` (L409, L420), which is
  restored in L1930, L1009, L1969, and L1975.
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Convex Coordinate Optimality and Proposition 4 (`prop4`, L972–1002) -/

section Proposition4

/-- A Fréchet critical point `θ'` of a convex function `f` on a convex set `S` is a global
minimizer of `f` on `S`. -/
theorem convexOn_le_of_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {θ' θ : E} (hf_conv : ConvexOn ℝ S f) (hθ' : θ' ∈ S) (hθ : θ ∈ S)
    (hderiv : HasFDerivAt f (0 : E →L[ℝ] ℝ) θ') : f θ' ≤ f θ := by
  let γ : ℝ → E := fun t ↦ θ' + t • (θ - θ')
  have hcomp : HasDerivAt (f ∘ γ) 0 0 := by
    have hγ : HasDerivAt γ (θ - θ') 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (θ - θ')).const_add θ'
    simpa using ((show γ 0 = θ' by simp [γ]).symm ▸ hderiv :
      HasFDerivAt f (0 : E →L[ℝ] ℝ) (γ 0)).comp_hasDerivAt 0 hγ
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (γ t) - f θ')) (𝓝[>] 0) (𝓝 0) := by
    simpa [γ, Function.comp_def, smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (γ t) - f θ') ≤ f θ - f θ' := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv_t : f (γ t) ≤ (1 - t) * f θ' + t * f θ := by
      rw [show γ t = (1 - t) • θ' + t • θ by dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
      simpa [smul_eq_mul] using hf_conv.2 hθ' hθ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    calc t⁻¹ * (f (γ t) - f θ') ≤ t⁻¹ * (t * (f θ - f θ')) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
      _ = f θ - f θ' := by field_simp [ht.1.ne']
  linarith [le_of_tendsto hslope hev]

/-- **Coordinatewise optimality implies global optimality for convex differentiable functions**
(Rockafellar 1970, used in `prop4`, L997–998). -/
theorem eq_of_isLocalMin_update_convex_differentiable {J : Type*} [Finite J] [DecidableEq J]
    {E : J → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {S : Set ((j : J) → E j)} {f : ((j : J) → E j) → ℝ} {θ₀ θ' : (j : J) → E j}
    (hf_conv : ConvexOn ℝ S f) (hθ₀ : θ₀ ∈ S) (hθ' : θ' ∈ S) (hf_diff : DifferentiableAt ℝ f θ')
    (huniq : ∀ θ ∈ S, θ ≠ θ₀ → f θ₀ < f θ)
    (hcoord : ∀ j : J, IsLocalMin (fun μ_j : E j ↦ f (Function.update θ' j μ_j)) (θ' j)) :
    θ' = θ₀ := by
  let _ : Fintype J := Fintype.ofFinite J
  have hsingle (j : J) (v : E j) : fderiv ℝ f θ' (Pi.single j v) = 0 := by
    let g : E j → (k : J) → E k := fun μ_j ↦ Function.update θ' j μ_j
    have hg_deriv : HasFDerivAt g (ContinuousLinearMap.single ℝ E j) (θ' j) := by
      rw [show g = fun μ_j ↦ θ' + ContinuousLinearMap.single ℝ E j (μ_j - θ' j) by
        ext μ_j k; rcases eq_or_ne k j with rfl | hk <;> simp [g, *]]
      simpa using ((ContinuousLinearMap.single ℝ E j).hasFDerivAt.comp (θ' j)
        ((hasFDerivAt_id (θ' j)).sub_const (θ' j))).const_add θ'
    have hg0 : g (θ' j) = θ' := Function.update_eq_self j θ'
    have hf' : HasFDerivAt f (fderiv ℝ f θ') (g (θ' j)) := hg0.symm ▸ hf_diff.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (fun L ↦ L v) ((hcoord j).hasFDerivAt_eq_zero (hf'.comp (θ' j) hg_deriv))
  have hfderiv_zero : fderiv ℝ f θ' = 0 := by
    ext w
    conv_lhs => rw [show w = ∑ j : J, Pi.single j (w j) by ext k; simp [Finset.sum_apply]]
    rw [map_sum]; simp [hsingle]
  have hle := convexOn_le_of_hasFDerivAt_zero hf_conv hθ' hθ₀ (hfderiv_zero ▸ hf_diff.hasFDerivAt)
  by_contra hne; exact not_lt_of_ge hle (huniq θ' hθ' hne)

/-- Uniqueness of constant limits in probability (`IsLittleOP`) on a probability space. -/
theorem eq_of_isLittleOP_sub_left_right {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {X : ℕ → Ω → E} {a b : E}
    (ha : IsLittleOP P (fun n ω ↦ X n ω - a)) (hb : IsLittleOP P (fun n ω ↦ X n ω - b)) :
    a = b := by
  have hdiff : IsLittleOP P (fun _ _ ↦ a - b) :=
    (hb.sub ha).congr' (Eventually.of_forall fun _ ↦ by funext ω; abel_nf)
  by_contra hne
  have htend := hdiff ‖a - b‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  dsimp only at htend
  simp_rw [show {ω : Ω | ‖a - b‖ ≤ ‖a - b‖} = Set.univ by ext; simp, probReal_univ] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

section ModifiedEnergy

variable {J Ω 𝓨 : Type*} [Fintype J] [DecidableEq J] {E : J → Type*} {κ : J → Type*}
  [∀ k, Fintype (κ k)] (logLik : 𝓨 → ((k : J) → E k) → ℝ) (logPrior : ((k : J) → E k) → ℝ)
  (hessBlock : (n : ℕ) → Ω → (k : J) → ((m : J) → E m) → Matrix (κ k) (κ k) ℝ)
  (Y : ℕ → Ω → 𝓨) (μ : ℕ → Ω → (k : J) → E k) (S_cov : (n : ℕ) → Ω → (k : J) → Matrix (κ k) (κ k) ℝ)

/-- Modified Variational Laplace block energy `I_j^{(n)}(μ_j)` (Eq. L987). -/
noncomputable def vlModifiedEnergy (θ₀ : (k : J) → E k) (n : ℕ) (ω : Ω) (j : J) (μ_j : E j) : ℝ :=
  let θ := Function.update (μ n ω) j μ_j
  (∑ i ∈ Finset.range n, (logLik (Y i ω) θ - logLik (Y i ω) θ₀)) + logPrior θ +
    2⁻¹ * ∑ k ∈ Finset.univ.erase j, (S_cov n ω k * hessBlock n ω k θ).trace

/-- Unfolding lemma for `vlModifiedEnergy`. -/
theorem vlModifiedEnergy_def (θ₀ : (k : J) → E k) (n : ℕ) (ω : Ω) (j : J) (μ_j : E j) :
    vlModifiedEnergy logLik logPrior hessBlock Y μ S_cov θ₀ n ω j μ_j =
      (∑ i ∈ Finset.range n, (logLik (Y i ω) (Function.update (μ n ω) j μ_j) -
        logLik (Y i ω) θ₀)) + logPrior (Function.update (μ n ω) j μ_j) + 2⁻¹ *
        ∑ k ∈ Finset.univ.erase j,
          (S_cov n ω k * hessBlock n ω k (Function.update (μ n ω) j μ_j)).trace := by rfl

end ModifiedEnergy

/-- **Proposition `prop4`** (Section `sec:resultsgeneral`, L991–998): for an identifiable model
`P_model` with finite, convex, differentiable KL divergence on open `S`, if `μ^{(n)} →_P θ'`
(`θ' ∈ S`) and each block `μ_j^{(n)}` converges in probability to a slice maximizer of
`μ_j ↦ -(klDiv (P_model θ₀) (P_model (Function.update θ' j μ_j))).toReal`, then `θ' = θ₀`. -/
theorem prop4_varlap_limit_eq_true {J Ω 𝓨 : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace 𝓨] {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs]
    {P_model : ((j : J) → E j) → Measure 𝓨} [∀ θ, IsProbabilityMeasure (P_model θ)]
    {S : Set ((j : J) → E j)} {θ₀ θ' : (j : J) → E j} {μ : ℕ → Ω → (j : J) → E j}
    (hS_open : IsOpen S) (hθ₀ : θ₀ ∈ S) (hθ' : θ' ∈ S)
    (hident : ∀ θ ∈ S, θ ≠ θ₀ → P_model θ ≠ P_model θ₀)
    (hfin : ∀ θ ∈ S, klDiv (P_model θ₀) (P_model θ) ≠ ⊤)
    (hKL_conv : ConvexOn ℝ S (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal))
    (hKL_diff : DifferentiableAt ℝ (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) θ')
    (hμ_conv : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ'))
    (hslice_conv : ∀ j : J, ∃ μ_star : E j,
      IsMaxOn (fun μ_j ↦ -(klDiv (P_model θ₀) (P_model (Function.update θ' j μ_j))).toReal)
        {μ_j | Function.update θ' j μ_j ∈ S} μ_star ∧
      IsLittleOP P_obs (fun n ω ↦ μ n ω j - μ_star)) :
    θ' = θ₀ := by
  have huniq : ∀ θ ∈ S, θ ≠ θ₀ →
      (klDiv (P_model θ₀) (P_model θ₀)).toReal < (klDiv (P_model θ₀) (P_model θ)).toReal := by
    intro θ hθ hne; rw [klDiv_self, ENNReal.toReal_zero]
    exact ENNReal.toReal_pos (fun h0 ↦ hident θ hθ hne (klDiv_eq_zero_iff.mp h0).symm) (hfin θ hθ)
  refine eq_of_isLocalMin_update_convex_differentiable hKL_conv hθ₀ hθ' hKL_diff huniq fun j ↦ ?_
  obtain ⟨μ_star, hmax, hμj_star⟩ := hslice_conv j
  have hstar_eq : θ' j = μ_star := eq_of_isLittleOP_sub_left_right
    (isLittleOP_of_norm_le hμ_conv (Eventually.of_forall fun n ω ↦ norm_le_pi_norm (μ n ω - θ') j))
    hμj_star
  have hupd_cont : Continuous (fun μ_j : E j ↦ Function.update θ' j μ_j) :=
    continuous_pi fun k ↦ by
      rcases eq_or_ne k j with rfl | hk
      · simpa [Function.update_self] using continuous_id'
      · simp [Function.update_of_ne hk, continuous_const]
  filter_upwards [(hS_open.preimage hupd_cont).mem_nhds (by simpa using hθ')] with μ_j hμ_j
  have hle : -(klDiv (P_model θ₀) (P_model (Function.update θ' j μ_j))).toReal ≤
      -(klDiv (P_model θ₀) (P_model (Function.update θ' j μ_star))).toReal := hmax hμ_j
  rw [← hstar_eq] at hle; linarith

end Proposition4

/-! ### 2. Block Updates, `vlRemainder`, Fixed-Point Identity & KL–Score Bridge -/

section BlockStructureAndRemainder

section BlockUpdate

variable {ι J : Type*} [DecidableEq J] (block : ι → J)

/-- Replaces the coordinates of `μ : EuclideanSpace ℝ ι` belonging to block `j : J` with `θ`. -/
def blockUpdate (μ : EuclideanSpace ℝ ι) (j : J) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun a ↦ if block a = j then θ a else μ a

/-- Unfolding lemma for `blockUpdate`. -/
theorem blockUpdate_def (μ : EuclideanSpace ℝ ι) (j : J) (θ : EuclideanSpace ℝ ι) :
    blockUpdate block μ j θ = WithLp.toLp 2 fun a ↦ if block a = j then θ a else μ a := by rfl

/-- Coordinate evaluation of `blockUpdate`. -/
@[simp]
theorem blockUpdate_apply (μ : EuclideanSpace ℝ ι) (j : J) (θ : EuclideanSpace ℝ ι) (a : ι) :
    blockUpdate block μ j θ a = if block a = j then θ a else μ a := by rfl

/-- Updating block `j` of `μ` with `μ` itself leaves `μ` unchanged. -/
@[simp]
theorem blockUpdate_self (μ : EuclideanSpace ℝ ι) (j : J) : blockUpdate block μ j μ = μ := by
  ext a; simp

variable [Fintype ι]

/-- Continuous linear projection onto block `j : J` in `EuclideanSpace ℝ ι`. -/
noncomputable def blockProjCLM (j : J) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a ↦ if block a = j then v a else 0
      map_add' := fun _ _ ↦ by ext a; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext a; simp only [PiLp.smul_apply]; split_ifs <;> simp }

/-- Coordinate evaluation of `blockProjCLM`. -/
@[simp]
theorem blockProjCLM_apply_apply (j : J) (v : EuclideanSpace ℝ ι) (a : ι) :
    blockProjCLM block j v a = if block a = j then v a else 0 := by rfl

/-- Action of `blockProjCLM` on a standard basis vector `EuclideanSpace.single a 1`. -/
theorem blockProjCLM_single_of_eq [DecidableEq ι] {a : ι} {j : J} (h : block a = j) :
    blockProjCLM block j (EuclideanSpace.single a (1 : ℝ)) = EuclideanSpace.single a (1 : ℝ) := by
  ext b; rcases eq_or_ne b a with rfl | hba <;> simp [EuclideanSpace.single, *]

/-- Fréchet derivative of `θ ↦ blockUpdate block μ j θ` at `θ` is `blockProjCLM block j`. -/
theorem hasFDerivAt_blockUpdate (μ : EuclideanSpace ℝ ι) (j : J) (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (blockUpdate block μ j) (blockProjCLM block j) θ := by
  rw [show blockUpdate block μ j = fun x ↦ blockUpdate block μ j 0 + blockProjCLM block j x by
    ext x a; by_cases h : block a = j <;> simp [h]]
  exact (blockProjCLM block j).hasFDerivAt.const_add _

end BlockUpdate

private lemma gradient_apply_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) (a : ι) :
    gradient f θ a = fderiv ℝ f θ (EuclideanSpace.single a (1 : ℝ)) := by
  rw [← (by rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), gradient,
    LinearIsometryEquiv.apply_symm_apply] :
    ⟪gradient f θ, EuclideanSpace.single a (1 : ℝ)⟫ =
      fderiv ℝ f θ (EuclideanSpace.single a (1 : ℝ))), EuclideanSpace.inner_single_right]; simp

section RemainderDefs

variable {ι J : Type*} [Fintype J] [DecidableEq J] {κ : J → Type*} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] (block : ι → J) (logPrior : EuclideanSpace ℝ ι → ℝ)
  (H : (k : J) → EuclideanSpace ℝ ι → Matrix (κ k) (κ k) ℝ)

/-- Fixed-point Variational Laplace block objective (Eq. `varlap` L420 with `Σ_k = -(H_k μ)⁻¹`,
L409). -/
noncomputable def vlFixedPointEnergy (logLikSum : EuclideanSpace ℝ ι → ℝ)
    (μ : EuclideanSpace ℝ ι) (j : J) (θ : EuclideanSpace ℝ ι) : ℝ :=
  let θ' := blockUpdate block μ j θ
  logLikSum θ' + logPrior θ' - 2⁻¹ * ∑ k ∈ Finset.univ.erase j, ((H k μ)⁻¹ * H k θ').trace

/-- Unfolding lemma for `vlFixedPointEnergy`. -/
theorem vlFixedPointEnergy_def (logLikSum : EuclideanSpace ℝ ι → ℝ)
    (μ : EuclideanSpace ℝ ι) (j : J) (θ : EuclideanSpace ℝ ι) :
    vlFixedPointEnergy block logPrior H logLikSum μ j θ =
      logLikSum (blockUpdate block μ j θ) + logPrior (blockUpdate block μ j θ) -
        2⁻¹ * ∑ k ∈ Finset.univ.erase j, ((H k μ)⁻¹ * H k (blockUpdate block μ j θ)).trace := by
  rfl

variable [Fintype ι]

/-- **Variational Laplace remainder vector** `R^{(n)}(y, μ)` (Eq. L1009 & L1969). -/
noncomputable def vlRemainder (n : ℕ) (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (n : ℝ)⁻¹ • WithLp.toLp 2 fun a ↦ -(gradient logPrior μ a) +
    2⁻¹ * ∑ k ∈ Finset.univ.erase (block a), gradient (fun θ ↦ ((H k μ)⁻¹ * H k θ).trace) μ a

/-- Unfolding lemma for `vlRemainder`. -/
theorem vlRemainder_def (n : ℕ) (μ : EuclideanSpace ℝ ι) :
    vlRemainder block logPrior H n μ = (n : ℝ)⁻¹ • WithLp.toLp 2 fun a ↦
      -(gradient logPrior μ a) + 2⁻¹ * ∑ k ∈ Finset.univ.erase (block a),
        gradient (fun θ ↦ ((H k μ)⁻¹ * H k θ).trace) μ a := by rfl

/-- Coordinate evaluation of `vlRemainder`. -/
@[simp]
theorem vlRemainder_apply (n : ℕ) (μ : EuclideanSpace ℝ ι) (a : ι) :
    vlRemainder block logPrior H n μ a = (n : ℝ)⁻¹ * (-(gradient logPrior μ a) +
      2⁻¹ * ∑ k ∈ Finset.univ.erase (block a),
        gradient (fun θ ↦ ((H k μ)⁻¹ * H k θ).trace) μ a) := by rfl

/-- **First-order Variational Laplace fixed-point identity** (Eq. `varlapnearzero`, L1921–1930,
L1975): any interior coordinatewise local maximizer `μ` of `vlFixedPointEnergy` satisfies
`(n : ℝ)⁻¹ • gradient logLikSum μ = vlRemainder block logPrior H n μ`. -/
theorem grad_logLik_eq_vlRemainder_of_isLocalMax (logLikSum : EuclideanSpace ℝ ι → ℝ) (n : ℕ)
    {μ : EuclideanSpace ℝ ι} (hlik_diff : DifferentiableAt ℝ logLikSum μ)
    (hprior_diff : DifferentiableAt ℝ logPrior μ)
    (htr_diff : ∀ k : J, DifferentiableAt ℝ (fun θ ↦ ((H k μ)⁻¹ * H k θ).trace) μ)
    (hmax : ∀ j : J, IsLocalMax (vlFixedPointEnergy block logPrior H logLikSum μ j) μ) :
    (n : ℝ)⁻¹ • gradient logLikSum μ = vlRemainder block logPrior H n μ := by
  classical
  ext a; set j := block a
  have hcomp {f : EuclideanSpace ℝ ι → ℝ} (hf : DifferentiableAt ℝ f μ) :
      HasFDerivAt (fun θ ↦ f (blockUpdate block μ j θ))
        ((fderiv ℝ f μ).comp (blockProjCLM block j)) μ :=
    ((blockUpdate_self block μ j).symm ▸ hf.hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f μ) (blockUpdate block μ j μ)).comp μ
      (hasFDerivAt_blockUpdate block μ j μ)
  have h3 := (HasFDerivAt.fun_sum
    fun k (_ : k ∈ Finset.univ.erase j) ↦ hcomp (htr_diff k)).const_mul (2⁻¹ : ℝ)
  have hfun : vlFixedPointEnergy block logPrior H logLikSum μ j =
      fun θ ↦ (logLikSum (blockUpdate block μ j θ) + logPrior (blockUpdate block μ j θ)) -
        2⁻¹ * ∑ k ∈ Finset.univ.erase j, ((H k μ)⁻¹ * H k (blockUpdate block μ j θ)).trace :=
    funext fun _ ↦ vlFixedPointEnergy_def ..
  have h0 := congrArg (fun L ↦ L (EuclideanSpace.single a (1 : ℝ)))
    ((hmax j).hasFDerivAt_eq_zero
      (hfun ▸ ((hcomp hlik_diff).fun_add (hcomp hprior_diff)).fun_sub h3))
  simp only [sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    zero_apply, smul_eq_mul] at h0
  rw [blockProjCLM_single_of_eq block rfl] at h0
  simp_rw [← gradient_apply_eq_fderiv _ μ a] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, vlRemainder_apply]; congr 1; linarith

end RemainderDefs

/-- For any sigma-finite `P_model θ₀`, `θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal` attains its
global minimum `0` at `θ₀`, so its gradient vanishes at `θ₀`. -/
theorem gradient_klDiv_self_eq_zero {ι 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    (P_model : EuclideanSpace ℝ ι → Measure 𝓨) (θ₀ : EuclideanSpace ℝ ι)
    [SigmaFinite (P_model θ₀)] :
    gradient (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) θ₀ = 0 := by
  classical
  by_cases hdiff : DifferentiableAt ℝ (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) θ₀
  · have hmin : IsLocalMin (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) θ₀ :=
      Eventually.of_forall fun _ ↦ by simp [klDiv_self]
    ext a; rw [gradient_apply_eq_fderiv _ θ₀ a, hmin.hasFDerivAt_eq_zero hdiff.hasFDerivAt]; simp
  · exact gradient_eq_zero_of_not_differentiableAt hdiff

/-- **Density KL–cross-entropy decomposition**: for positive probability densities `p · θ` with
respect to a sigma-finite `ν`, `(klDiv (P θ₀) (P θ)).toReal` equals the expected log-density
difference under `P θ₀`. -/
theorem toReal_klDiv_withDensity_eq_sub_integral {Θ 𝓨 : Type*} [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [SigmaFinite ν] {p : 𝓨 → Θ → ℝ} {θ₀ θ : Θ}
    (hp_meas : ∀ θ', Measurable (fun y ↦ p y θ')) (hp_pos : ∀ θ' y, 0 < p y θ')
    (hp_prob : ∀ θ', IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (p y θ')))
    (hlog0 : Integrable (fun y ↦ Real.log (p y θ₀)) (ν.withDensity fun y ↦ ENNReal.ofReal (p y θ₀)))
    (hlog : Integrable (fun y ↦ Real.log (p y θ)) (ν.withDensity fun y ↦ ENNReal.ofReal (p y θ₀))) :
    (klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (p y θ₀))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p y θ))).toReal =
      (∫ y, Real.log (p y θ₀) ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p y θ₀))) -
        ∫ y, Real.log (p y θ) ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p y θ₀)) := by
  let P₀ := ν.withDensity fun y ↦ ENNReal.ofReal (p y θ₀)
  let P₁ := ν.withDensity fun y ↦ ENNReal.ofReal (p y θ)
  have _ := hp_prob θ₀; have _ := hp_prob θ
  have hac0 : P₀ ≪ ν := withDensity_absolutelyContinuous _ _
  have hac : P₀ ≪ P₁ := hac0.trans
    (absolutelyContinuous_withDensity_ofReal (hp_meas θ).aemeasurable (.of_forall (hp_pos θ)))
  have hllr : llr P₀ P₁ =ᵐ[P₀] fun y ↦ Real.log (p y θ₀) - Real.log (p y θ) := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div hac0 (withDensity_absolutelyContinuous _ _)),
      hac0 (Measure.rnDeriv_withDensity ν (hp_meas θ₀).ennreal_ofReal),
      hac0 (Measure.rnDeriv_withDensity ν (hp_meas θ).ennreal_ofReal)] with y hy h0 h1
    rw [show llr P₀ P₁ y = Real.log ((P₀.rnDeriv P₁ y).toReal) from rfl, hy, h0, h1,
      ENNReal.toReal_div, ENNReal.toReal_ofReal (hp_pos θ₀ y).le,
      ENNReal.toReal_ofReal (hp_pos θ y).le, Real.log_div (hp_pos θ₀ y).ne' (hp_pos θ y).ne']
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr, integral_sub hlog0 hlog]

/-- **Condition 5 KL-gradient / score-expectation identity** (L1022, L1959–1960). -/
theorem neg_gradient_klDiv_eq_integral_score {ι 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    {P_model : EuclideanSpace ℝ ι → Measure 𝓨} {logLik : 𝓨 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ θ : EuclideanSpace ℝ ι} {c : ℝ}
    (hkl_eq : (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) =ᶠ[𝓝 θ]
      fun θ' ↦ c - ∫ y, logLik y θ' ∂P_model θ₀)
    (hdiff : HasGradientAt (fun θ' ↦ ∫ y, logLik y θ' ∂P_model θ₀)
      (∫ y, gradient (logLik y) θ ∂P_model θ₀) θ) :
    -gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ =
      ∫ y, gradient (logLik y) θ ∂P_model θ₀ := by
  have hgrad_sub : HasGradientAt (fun θ' ↦ c - ∫ y, logLik y θ' ∂P_model θ₀)
      (-(∫ y, gradient (logLik y) θ ∂P_model θ₀)) θ :=
    hasGradientAt_iff_hasFDerivAt.mpr <| by
      simpa [map_neg] using (hasFDerivAt_const c θ).fun_sub (hasGradientAt_iff_hasFDerivAt.mp hdiff)
  rw [(hgrad_sub.congr_of_eventuallyEq hkl_eq).gradient, neg_neg]

end BlockStructureAndRemainder

/-! ### 3. Theorem `varlaptheorem` Part 1: Consistency (L1015–1026, L1910–1979) -/

section VarLapConsistency

variable {ι J Ω 𝓨 : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
  [MeasurableSpace Ω] [MeasurableSpace 𝓨] {κ : J → Type*} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] {P_obs : Measure Ω} [IsFiniteMeasure P_obs]
  (block : ι → J) (P_model : EuclideanSpace ℝ ι → Measure 𝓨)
  (Θ_set : Set (EuclideanSpace ℝ ι)) (θ₀ : EuclideanSpace ℝ ι)
  (logLikSum : ℕ → Ω → EuclideanSpace ℝ ι → ℝ) (logPrior : EuclideanSpace ℝ ι → ℝ)
  (H : ℕ → Ω → (k : J) → EuclideanSpace ℝ ι → Matrix (κ k) (κ k) ℝ)
  (μ : ℕ → Ω → EuclideanSpace ℝ ι)

/-- **Theorem `varlaptheorem`, Part 1 (Consistency)** (L1015–1026, L1910–1979): interior
Variational Laplace fixed points with `vlRemainder = o_P(1)`, uniform score convergence to
`-∇ D_KL`, and well-separatedness of `-∇ D_KL` on `Θ_set` satisfy `μ^{(n)} - θ₀ = o_P(1)`. -/
theorem varlaptheorem_consistency (hμ_int : ∀ n ω, μ n ω ∈ interior Θ_set)
    (hlik_diff : ∀ n ω, DifferentiableAt ℝ (logLikSum n ω) (μ n ω))
    (hprior_diff : ∀ n ω, DifferentiableAt ℝ logPrior (μ n ω))
    (htr_diff : ∀ n ω (k : J),
      DifferentiableAt ℝ (fun θ ↦ ((H n ω k (μ n ω))⁻¹ * H n ω k θ).trace) (μ n ω))
    (hmax : ∀ n ω (j : J),
      IsLocalMax (vlFixedPointEnergy block logPrior (H n ω) (logLikSum n ω) (μ n ω) j) (μ n ω))
    (hR_op : IsLittleOP P_obs (fun n ω ↦ vlRemainder block logPrior (H n ω) n (μ n ω)))
    (hunif : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ∃ θ ∈ Θ_set, δ ≤ ‖(n : ℝ)⁻¹ • gradient (logLikSum n ω) θ +
        gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ‖}) atTop (𝓝 0))
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ_set, ε ≤ ‖θ - θ₀‖ →
      δ ≤ ‖-gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ‖) :
    IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀) := by
  let Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun θ ↦ -gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ
  have hfixed (n : ℕ) (ω : Ω) := grad_logLik_eq_vlRemainder_of_isLocalMax block logPrior (H n ω)
    (logLikSum n ω) n (hlik_diff n ω) (hprior_diff n ω) (htr_diff n ω) (hmax n ω)
  intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  have hsub (n : ℕ) : {ω : Ω | ε ≤ ‖μ n ω - θ₀‖} ⊆
      {ω | ∃ θ ∈ Θ_set, δ / 2 ≤ ‖(n : ℝ)⁻¹ • gradient (logLikSum n ω) θ - Ψ θ‖} ∪
      {ω | δ / 2 ≤ ‖vlRemainder block logPrior (H n ω) n (μ n ω)‖} := by
    intro ω hω
    have hmem := interior_subset (hμ_int n ω)
    have hnorm : δ ≤ ‖Ψ (μ n ω)‖ := hδ (μ n ω) hmem hω
    have htri : ‖Ψ (μ n ω)‖ ≤ ‖(n : ℝ)⁻¹ • gradient (logLikSum n ω) (μ n ω) - Ψ (μ n ω)‖ +
        ‖vlRemainder block logPrior (H n ω) n (μ n ω)‖ := by
      rw [← hfixed, add_comm]
      simpa only [sub_sub_cancel] using norm_sub_le ((n : ℝ)⁻¹ • gradient (logLikSum n ω) (μ n ω))
        ((n : ℝ)⁻¹ • gradient (logLikSum n ω) (μ n ω) - Ψ (μ n ω))
    simp only [Set.mem_union, Set.mem_ofPred_eq]; by_contra! hlt
    linarith [hlt.1 (μ n ω) hmem, hlt.2]
  have hunif' : Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ∃ θ ∈ Θ_set, δ / 2 ≤ ‖(n : ℝ)⁻¹ • gradient (logLikSum n ω) θ - Ψ θ‖})
      atTop (𝓝 0) := by simpa only [Ψ, sub_neg_eq_add] using hunif (δ / 2) (half_pos hδ_pos)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _))
    (by simpa only [add_zero] using hunif'.add (hR_op (δ / 2) (half_pos hδ_pos)))

/-- Envelope specialization of `varlaptheorem_consistency` invoking
`ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxZEstimator` (L1035, L1979). -/
theorem varlaptheorem_consistency_of_envelope [SigmaFinite (P_model θ₀)] (U : ℕ → Ω → ℝ)
    (hθ₀ : θ₀ ∈ Θ_set) (hμ_mem : ∀ n ω, μ n ω ∈ Θ_set)
    (hfixed : ∀ (n : ℕ) ω, (n : ℝ)⁻¹ • gradient (logLikSum n ω) (μ n ω) =
      vlRemainder block logPrior (H n ω) n (μ n ω))
    (hR_meas : ∀ n, Measurable fun ω ↦ ‖vlRemainder block logPrior (H n ω) n (μ n ω)‖)
    (hR_op : IsLittleOP P_obs (fun n ω ↦ vlRemainder block logPrior (H n ω) n (μ n ω)))
    (hU_bd : ∀ (n : ℕ) ω, ∀ θ ∈ Θ_set, ‖(n : ℝ)⁻¹ • gradient (logLikSum n ω) θ +
      gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ‖ ≤ U n ω)
    (hU_op : IsLittleOP P_obs U)
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Θ_set, ε ≤ ‖θ - θ₀‖ →
      δ ≤ ‖-gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ‖) :
    IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀) := by
  let Ψ : Θ_set → EuclideanSpace ℝ ι :=
    fun θ ↦ -gradient (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) θ.1
  let Ψ_est : ℕ → Ω → Θ_set → EuclideanSpace ℝ ι :=
    fun n ω θ ↦ (n : ℝ)⁻¹ • gradient (logLikSum n ω) θ.1
  let θ_hat : ℕ → Ω → Θ_set := fun n ω ↦ ⟨μ n ω, hμ_mem n ω⟩
  have hid : HasIdentifiableZero Ψ ⟨θ₀, hθ₀⟩ := hasIdentifiableZero_iff.mpr
    ⟨by simp [Ψ, gradient_klDiv_self_eq_zero], fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
      exact ⟨δ, hδ_pos, fun θ hθ ↦ hδ θ.1 θ.2 (by simpa [Subtype.dist_eq, dist_eq_norm] using hθ)⟩⟩
  have hZ : IsApproxZEstimator atTop (fun _ : ℕ ↦ P_obs) Ψ_est θ_hat := isApproxZEstimator_iff.mpr
    ⟨fun n ω ↦ ‖vlRemainder block logPrior (H n ω) n (μ n ω)‖, hR_meas, fun _ _ ↦ norm_nonneg _,
      fun c hc ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hR_op c hc,
      fun n ω ↦ by simp [Ψ_est, θ_hat, hfixed]⟩
  intro ε hε
  exact (tendsto_measureReal_dist_ge_of_isApproxZEstimator (P := fun _ : ℕ ↦ P_obs)
    hid hZ (fun n ω θ ↦ by simpa only [Ψ_est, Ψ, sub_neg_eq_add] using hU_bd n ω θ.1 θ.2)
    (fun c hc ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω (hω : c ≤ U n ω) ↦ hω.trans (le_abs_self _))
      (hU_op c hc)) hε).congr fun n ↦ by congr 1

end VarLapConsistency

/-! ### 4. Repaired Theorem `varlaptheorem` Part 2: Asymptotic Efficiency (L1028–1033) -/

section VarLapAsymptoticEfficiency

/-- When `Ψ_n n ω θ - Ψ_n n ω θ₀ = Ψ θ - Ψ θ₀` (as in natural exponential families, L2145),
shrinking-neighborhood stochastic equicontinuity holds unconditionally. -/
theorem stochastic_equicontinuity_of_shift_invariant {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P_obs : Measure Ω} {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ₀ : EuclideanSpace ℝ ι}
    {Ψ_n : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {μ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hshift : ∀ n ω θ, Ψ_n n ω θ - Ψ_n n ω θ₀ = Ψ θ - Ψ θ₀) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
        ‖(Ψ_n n ω (μ n ω) - Ψ (μ n ω)) - (Ψ_n n ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) := by
  intro ε hε; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hemp : {ω : Ω | ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
      ‖(Ψ_n n ω (μ n ω) - Ψ (μ n ω)) - (Ψ_n n ω θ₀ - Ψ θ₀)‖} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      have h0 : (Ψ_n n ω (μ n ω) - Ψ (μ n ω)) - (Ψ_n n ω θ₀ - Ψ θ₀) = 0 := by
        rw [sub_sub_sub_comm, hshift n ω (μ n ω), sub_self]
      have hle : ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤ 0 := by simpa [h0] using hω
      linarith [mul_pos hε (add_pos_of_pos_of_nonneg
        (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) (norm_nonneg (μ n ω - θ₀)))]
  change 0 = P_obs.real _; rw [hemp, measureReal_empty]

/-- **Multivariate i.i.d. score CLT**: for i.i.d. observations `Y` with square-integrable,
zero-mean score at `θ₀`, `√n • ((n : ℝ)⁻¹ • gradient (∑_{k<n} logLik (Y k ω)) θ₀)` converges in
distribution to `multivariateGaussian 0 (TauCeti.covMatrix (P_obs.map score₀))`. -/
theorem tendstoInDistribution_score_clt_iid {ι Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace 𝓨] {P_obs : Measure Ω} [IsProbabilityMeasure P_obs]
    {logLik : 𝓨 → EuclideanSpace ℝ ι → ℝ} {Y : ℕ → Ω → 𝓨} {θ₀ : EuclideanSpace ℝ ι}
    (hY_indep : iIndepFun Y P_obs) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P_obs P_obs)
    (hscore_meas : Measurable (fun y ↦ gradient (logLik y) θ₀))
    (hscore_Lp : MemLp (fun ω ↦ gradient (logLik (Y 0 ω)) θ₀) 2 P_obs)
    (hscore_mean : ∫ ω, gradient (logLik (Y 0 ω)) θ₀ ∂P_obs = 0)
    (hlik_diff : ∀ n ω, ∀ k ∈ Finset.range n, DifferentiableAt ℝ (logLik (Y k ω)) θ₀) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ •
        gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P_obs)
      (multivariateGaussian 0
        (TauCeti.covMatrix (P_obs.map (fun ω ↦ gradient (logLik (Y 0 ω)) θ₀)))) := by
  let S : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ gradient (logLik (Y k ω)) θ₀
  have hgrad_sum (n : ℕ) (ω : Ω) :
      gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀ =
        ∑ k ∈ Finset.range n, S k ω := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun k hk ↦
      hasGradientAt_iff_hasFDerivAt.mp (hlik_diff n ω k hk).hasGradientAt
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (X := S) (P' := multivariateGaussian 0 (TauCeti.covMatrix (P_obs.map (S 0)))) (Z := id)
    (hY_indep.comp (fun _ y ↦ gradient (logLik y) θ₀) (fun _ ↦ hscore_meas))
    (fun k ↦ (hY_ident k).comp hscore_meas) hscore_Lp HasLaw.id
  have heq : (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ •
      gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀)) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, S k ω - (n : ℝ) • ∫ ω', S 0 ω' ∂P_obs) := by
    ext n ω a
    rw [hgrad_sum n ω, hscore_mean, smul_zero, sub_zero, smul_smul]
    by_cases hn : n = 0
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
          _ = (√(n : ℝ))⁻¹ := by field_simp [(Real.sqrt_pos.mpr hpos).ne']
      rw [hmul]
  rwa [heq]

/-- **Repaired Theorem `varlaptheorem`, Part 2 (Asymptotic Efficiency, eventually-interior)**
(L1028–1033, L1981–1999): wires `neg_gradient_klDiv_eq_integral_score`,
`tendstoInDistribution_score_clt_iid`, and `grad_logLik_eq_vlRemainder_of_isLocalMax` on
`interior Θ_set` into `tendstoInDistribution_information_equality_multivariateGaussian`. -/
theorem varlaptheorem_asymptotic_efficiency_of_eventually_interior {ι J Ω Ω' 𝓨 : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝓨]
    {κ : J → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (block : ι → J) (P_model : EuclideanSpace ℝ ι → Measure 𝓨)
    (Θ_set : Set (EuclideanSpace ℝ ι)) (θ₀ : EuclideanSpace ℝ ι)
    (logLik : 𝓨 → EuclideanSpace ℝ ι → ℝ) (logPrior : EuclideanSpace ℝ ι → ℝ)
    (H : ℕ → Ω → (k : J) → EuclideanSpace ℝ ι → Matrix (κ k) (κ k) ℝ)
    (Y : ℕ → Ω → 𝓨) (μ : ℕ → Ω → EuclideanSpace ℝ ι)
    {I_mat : Matrix ι ι ℝ} {W : Ω' → EuclideanSpace ℝ ι}
    (hY_indep : iIndepFun Y P_obs) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P_obs P_obs)
    (hY_law0 : HasLaw (Y 0) (P_model θ₀) P_obs)
    (hscore_meas : Measurable (fun y ↦ gradient (logLik y) θ₀))
    (hscore_Lp : MemLp (fun ω ↦ gradient (logLik (Y 0 ω)) θ₀) 2 P_obs)
    (hscore_mean : ∫ ω, gradient (logLik (Y 0 ω)) θ₀ ∂P_obs = 0)
    (hlik_diff₀ : ∀ k ω, DifferentiableAt ℝ (logLik (Y k ω)) θ₀)
    (hI_eq : I_mat = TauCeti.covMatrix (P_obs.map (fun ω ↦ gradient (logLik (Y 0 ω)) θ₀)))
    (hI : I_mat.PosDef)
    (hkl_eq : ∃ c : ℝ, (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) =ᶠ[𝓝 θ₀]
      fun θ' ↦ c - ∫ y, logLik y θ' ∂P_model θ₀)
    (hcond5 : HasGradientAt (fun θ' ↦ ∫ y, logLik y θ' ∂P_model θ₀)
      (∫ y, gradient (logLik y) θ₀ ∂P_model θ₀) θ₀)
    (hKL_deriv : HasFDerivAt
      (fun θ ↦ -gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-I_mat)) θ₀)
    (hμ_meas : ∀ n, AEMeasurable (μ n) P_obs)
    (hμ_cons : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀))
    (hμ_mem : Tendsto (fun n : ℕ ↦ P_obs.real {ω | μ n ω ∉ interior Θ_set}) atTop (𝓝 0))
    (hlik_diff : ∀ n ω, μ n ω ∈ interior Θ_set →
      DifferentiableAt ℝ (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω))
    (hprior_diff : ∀ n ω, μ n ω ∈ interior Θ_set → DifferentiableAt ℝ logPrior (μ n ω))
    (htr_diff : ∀ n ω, μ n ω ∈ interior Θ_set →
      ∀ k : J, DifferentiableAt ℝ (fun θ ↦ ((H n ω k (μ n ω))⁻¹ * H n ω k θ).trace) (μ n ω))
    (hmax : ∀ n ω, μ n ω ∈ interior Θ_set → ∀ j : J,
      IsLocalMax (vlFixedPointEnergy block logPrior (H n ω)
        (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω) j) (μ n ω))
    (hR_rate : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | μ n ω ∈ interior Θ_set ∧
        ε ≤ ‖√(n : ℝ) • vlRemainder block logPrior (H n ω) n (μ n ω)‖}) atTop (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | μ n ω ∈ interior Θ_set ∧ ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
        ‖((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω) +
            gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) (μ n ω)) -
          ((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀ +
            gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ₀)‖})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0 I_mat⁻¹) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ n ω - θ₀)) atTop W
      (fun _ ↦ P_obs) P' := by
  let Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun θ ↦ -gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ
  let Ψ_n : ℕ → Ω → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun n ω θ ↦ (n : ℝ)⁻¹ • gradient (fun θ' ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ') θ
  obtain ⟨c, hc_kl⟩ := hkl_eq
  have hΨ0 : Ψ θ₀ = 0 := by
    rw [show Ψ θ₀ = -gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ₀ from rfl,
      neg_gradient_klDiv_eq_integral_score hc_kl hcond5,
      ← hY_law0.map_eq, integral_map hY_law0.aemeasurable hscore_meas.aestronglyMeasurable,
      hscore_mean]
  have hCLT_base : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • Ψ_n n ω θ₀) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P_obs)
      (multivariateGaussian 0 I_mat) := by
    have hclt := tendstoInDistribution_score_clt_iid hY_indep hY_ident hscore_meas hscore_Lp
      hscore_mean (fun _ ω k _ ↦ hlik_diff₀ k ω)
    rwa [← hI_eq] at hclt
  have hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (-Ψ_n n ω θ₀)) atTop
      (fun ω' : EuclideanSpace ℝ ι ↦ -id ω') (fun _ ↦ P_obs)
      (multivariateGaussian 0 I_mat) := by
    simpa only [Function.comp_def, smul_neg] using hCLT_base.continuous_comp continuous_neg
  have hZ_neg_law : HasLaw (fun ω' : EuclideanSpace ℝ ι ↦ -id ω')
      (multivariateGaussian 0 I_mat) (multivariateGaussian 0 I_mat) := by
    refine ⟨aemeasurable_id.neg, ?_⟩
    have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦
        (-1 : Matrix ι ι ℝ).toEuclideanLin x + 0) := by fun_prop
    rw [show (fun ω' : EuclideanSpace ℝ ι ↦ -id ω') =
          (fun x ↦ (-1 : Matrix ι ι ℝ).toEuclideanLin x + 0) ∘ id by ext ω' k; simp,
      ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable aemeasurable_id, Measure.map_id,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hI.posSemidef (-1) 0]
    simp
  have hΦ_deriv : HasFDerivAt (fun θ ↦ -Ψ θ) (Matrix.toEuclideanCLM (𝕜 := ℝ) I_mat) θ₀ := by
    have hneg := hKL_deriv.neg; rwa [← map_neg, neg_neg] at hneg
  have hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P_obs.real {ω | ε ≤ ‖√(n : ℝ) • (-Ψ_n n ω (μ n ω))‖})
        atTop (𝓝 0) := by
    intro ε hε
    have hsub (n : ℕ) : {ω : Ω | ε ≤ ‖√(n : ℝ) • (-Ψ_n n ω (μ n ω))‖} ⊆
        {ω | μ n ω ∉ interior Θ_set} ∪
          {ω | μ n ω ∈ interior Θ_set ∧
            ε ≤ ‖√(n : ℝ) • vlRemainder block logPrior (H n ω) n (μ n ω)‖} := by
      intro ω hω
      by_cases hmem : μ n ω ∈ interior Θ_set
      · right; refine ⟨hmem, ?_⟩
        have hfp := grad_logLik_eq_vlRemainder_of_isLocalMax block logPrior (H n ω)
          (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) n
          (hlik_diff n ω hmem) (hprior_diff n ω hmem) (htr_diff n ω hmem) (hmax n ω hmem)
        simpa only [Set.mem_ofPred_eq, smul_neg, norm_neg, Ψ_n, hfp] using hω
      · exact Or.inl hmem
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)) ?_
    simpa only [add_zero] using hμ_mem.add (hR_rate ε hε)
  have heq_full : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
        ‖(-Ψ_n n ω (μ n ω) - -Ψ (μ n ω)) - (-Ψ_n n ω θ₀ - -Ψ θ₀)‖}) atTop (𝓝 0) := by
    intro ε hε
    have hsub (n : ℕ) :
        {ω : Ω | ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
          ‖(-Ψ_n n ω (μ n ω) - -Ψ (μ n ω)) - (-Ψ_n n ω θ₀ - -Ψ θ₀)‖} ⊆
        {ω | μ n ω ∉ interior Θ_set} ∪
          {ω | μ n ω ∈ interior Θ_set ∧ ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
            ‖((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω) +
                gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) (μ n ω)) -
              ((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀ +
                gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ₀)‖} := by
      intro ω hω
      by_cases hmem : μ n ω ∈ interior Θ_set
      · right; refine ⟨hmem, ?_⟩
        have hnorm :
            ‖(-Ψ_n n ω (μ n ω) - -Ψ (μ n ω)) - (-Ψ_n n ω θ₀ - -Ψ θ₀)‖ =
              ‖((n : ℝ)⁻¹ •
                    gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω) +
                  gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) (μ n ω)) -
                ((n : ℝ)⁻¹ •
                    gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀ +
                  gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ₀)‖ := by
          rw [show (-Ψ_n n ω (μ n ω) - -Ψ (μ n ω)) - (-Ψ_n n ω θ₀ - -Ψ θ₀) =
            -((Ψ_n n ω (μ n ω) - Ψ (μ n ω)) - (Ψ_n n ω θ₀ - Ψ θ₀)) by abel, norm_neg]
          simp only [Ψ_n, Ψ, sub_neg_eq_add]
        simpa only [Set.mem_ofPred_eq, hnorm] using hω
      · exact Or.inl hmem
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)) ?_
    simpa only [add_zero] using hμ_mem.add (hequicont ε hε)
  exact tendstoInDistribution_information_equality_multivariateGaussian
    (Ψ := fun θ ↦ -Ψ θ) (Ψ_est := fun n ω θ ↦ -Ψ_n n ω θ)
    hI (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (by simp [hΨ0]) hΦ_deriv
    hμ_meas hμ_cons hZ_approx heq_full hCLT hZ_neg_law hW

/-- **Repaired Theorem `varlaptheorem`, Part 2 (Asymptotic Efficiency)** (L1028–1033, L1981–1999):
for consistent interior Variational Laplace fixed points with `√n • vlRemainder = o_P(1)`,
Condition 5 score–KL interchange, i.i.d. score CLT with Fisher information `I_mat`, and
shrinking-neighborhood stochastic equicontinuity, `√n • (μ^{(n)} - θ₀) →_d N(0, I_mat⁻¹)`. -/
theorem varlaptheorem_asymptotic_efficiency {ι J Ω Ω' 𝓨 : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace 𝓨]
    {κ : J → Type*} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (block : ι → J) (P_model : EuclideanSpace ℝ ι → Measure 𝓨)
    (Θ_set : Set (EuclideanSpace ℝ ι)) (θ₀ : EuclideanSpace ℝ ι)
    (logLik : 𝓨 → EuclideanSpace ℝ ι → ℝ) (logPrior : EuclideanSpace ℝ ι → ℝ)
    (H : ℕ → Ω → (k : J) → EuclideanSpace ℝ ι → Matrix (κ k) (κ k) ℝ)
    (Y : ℕ → Ω → 𝓨) (μ : ℕ → Ω → EuclideanSpace ℝ ι)
    {I_mat : Matrix ι ι ℝ} {W : Ω' → EuclideanSpace ℝ ι}
    (hY_indep : iIndepFun Y P_obs) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P_obs P_obs)
    (hY_law0 : HasLaw (Y 0) (P_model θ₀) P_obs)
    (hscore_meas : Measurable (fun y ↦ gradient (logLik y) θ₀))
    (hscore_Lp : MemLp (fun ω ↦ gradient (logLik (Y 0 ω)) θ₀) 2 P_obs)
    (hscore_mean : ∫ ω, gradient (logLik (Y 0 ω)) θ₀ ∂P_obs = 0)
    (hlik_diff₀ : ∀ k ω, DifferentiableAt ℝ (logLik (Y k ω)) θ₀)
    (hI_eq : I_mat = TauCeti.covMatrix (P_obs.map (fun ω ↦ gradient (logLik (Y 0 ω)) θ₀)))
    (hI : I_mat.PosDef)
    (hkl_eq : ∃ c : ℝ, (fun θ' ↦ (klDiv (P_model θ₀) (P_model θ')).toReal) =ᶠ[𝓝 θ₀]
      fun θ' ↦ c - ∫ y, logLik y θ' ∂P_model θ₀)
    (hcond5 : HasGradientAt (fun θ' ↦ ∫ y, logLik y θ' ∂P_model θ₀)
      (∫ y, gradient (logLik y) θ₀ ∂P_model θ₀) θ₀)
    (hKL_deriv : HasFDerivAt
      (fun θ ↦ -gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-I_mat)) θ₀)
    (hμ_meas : ∀ n, AEMeasurable (μ n) P_obs)
    (hμ_cons : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀))
    (hμ_int : ∀ n ω, μ n ω ∈ interior Θ_set)
    (hlik_diff : ∀ n ω, DifferentiableAt ℝ (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ)
      (μ n ω))
    (hprior_diff : ∀ n ω, DifferentiableAt ℝ logPrior (μ n ω))
    (htr_diff : ∀ n ω (k : J),
      DifferentiableAt ℝ (fun θ ↦ ((H n ω k (μ n ω))⁻¹ * H n ω k θ).trace) (μ n ω))
    (hmax : ∀ n ω (j : J), IsLocalMax (vlFixedPointEnergy block logPrior (H n ω)
      (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω) j) (μ n ω))
    (hR_rate : IsLittleOP P_obs (fun (n : ℕ) ω ↦ √(n : ℝ) • vlRemainder block logPrior (H n ω) n
      (μ n ω)))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
        ‖((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) (μ n ω) +
            gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) (μ n ω)) -
          ((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, logLik (Y k ω) θ) θ₀ +
            gradient (fun τ ↦ (klDiv (P_model θ₀) (P_model τ)).toReal) θ₀)‖})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0 I_mat⁻¹) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ n ω - θ₀)) atTop W
      (fun _ ↦ P_obs) P' := by
  refine varlaptheorem_asymptotic_efficiency_of_eventually_interior block P_model Θ_set θ₀
    logLik logPrior H Y μ hY_indep hY_ident hY_law0 hscore_meas hscore_Lp hscore_mean hlik_diff₀
    hI_eq hI hkl_eq hcond5 hKL_deriv hμ_meas hμ_cons ?_ (fun n ω _ ↦ hlik_diff n ω)
    (fun n ω _ ↦ hprior_diff n ω) (fun n ω _ k ↦ htr_diff n ω k) (fun n ω _ j ↦ hmax n ω j)
    ?_ ?_ hW
  · have hemp (n : ℕ) : {ω : Ω | μ n ω ∉ interior Θ_set} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hnot ↦ hnot (hμ_int n ω)
    simp_rw [hemp, measureReal_empty]
    exact tendsto_const_nhds
  · intro ε hε
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun _ h ↦ h.2) (hR_rate ε hε)
  · intro ε hε
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun _ h ↦ h.2) (hequicont ε hε)

end VarLapAsymptoticEfficiency

/-! ### 5. Asymptotic Covariance (`asymptoticvariance`, L1042–1065) -/

section AsymptoticCovariance

open scoped Matrix.Norms.Elementwise

/-- Scaling identity `c • (-H)⁻¹ = (c⁻¹ • (-H))⁻¹` for any nonzero `c : ℝ` and square matrix `H`. -/
theorem smul_neg_inv_eq_inv_inv_smul_neg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℝ} (hc : c ≠ 0) (H : Matrix κ κ ℝ) : c • (-H)⁻¹ = (c⁻¹ • (-H))⁻¹ := by
  by_cases hdet : (-H).det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet]; exact not_isUnit_zero),
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [Matrix.det_smul, hdet, mul_zero]; exact not_isUnit_zero), smul_zero]
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv (-H) (isUnit_iff_ne_zero.mpr hdet)]

variable {ι κ Ω 𝓨 : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
  {P_obs : Measure Ω} [IsFiniteMeasure P_obs]
  {likHess : 𝓨 → EuclideanSpace ℝ ι → Matrix κ κ ℝ} {priorHess : EuclideanSpace ℝ ι → Matrix κ κ ℝ}
  {Y : ℕ → Ω → 𝓨} {μ : ℕ → Ω → EuclideanSpace ℝ ι} {cov_k : ℕ → Ω → Matrix κ κ ℝ}
  {θ₀ : EuclideanSpace ℝ ι} {B : Matrix κ κ ℝ}

/-- **Asymptotic covariance of Variational Laplace** (Eq. `asymptoticvariance`, L1046–1061):
under `Matrix.Norms.Elementwise`, `n • cov_k^{(n)} - B⁻¹ = o_P(1)` for any invertible `B`. -/
theorem asymptotic_covariance_of_det_ne_zero (hB : B.det ≠ 0)
    (hcov : ∀ n ≥ 1, ∀ ω,
      cov_k n ω = (-(∑ i ∈ Finset.range n, likHess (Y i ω) (μ n ω) + priorHess (μ n ω)))⁻¹)
    (hμ_cons : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀)) (hprior_cont : ContinuousAt priorHess θ₀)
    (hobs : IsLittleOP P_obs (fun (n : ℕ) ω ↦
      -(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, likHess (Y i ω) (μ n ω)) - B)) :
    IsLittleOP P_obs (fun (n : ℕ) ω ↦ (n : ℝ) • cov_k n ω - B⁻¹) := by
  have hnorm_big : IsBigOP P_obs (fun n ω ↦ ‖priorHess (μ n ω)‖) :=
    isBigOP_of_norm_le
      (isBigOP_of_isLittleOP_sub_const (isLittleOP_sub_of_continuousAt hprior_cont hμ_cons))
      (Eventually.of_forall fun _ _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)])
  have hprior_op : IsLittleOP P_obs (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ • priorHess (μ n ω)) :=
    isLittleOP_of_norm_le
      ((isLittleOP_const (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_isBigOP
        hnorm_big) (Eventually.of_forall fun n ω ↦ by
        dsimp only [Function.comp_def]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (norm_nonneg _))])
  let A : ℕ → Ω → Matrix κ κ ℝ := fun n ω ↦
    -(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, likHess (Y i ω) (μ n ω)) - (n : ℝ)⁻¹ • priorHess (μ n ω)
  have hA_op : IsLittleOP P_obs (fun n ω ↦ A n ω - B) :=
    (hobs.sub hprior_op).congr' (Eventually.of_forall fun _ ↦ by funext ω; dsimp [A]; abel)
  have hinv_cont : ContinuousAt (Inv.inv : Matrix κ κ ℝ → Matrix κ κ ℝ) B :=
    continuousAt_matrix_inv B (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hB)
  refine (isLittleOP_sub_of_continuousAt hinv_cont hA_op).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hA_eq : A n ω = (n : ℝ)⁻¹ •
      (-(∑ i ∈ Finset.range n, likHess (Y i ω) (μ n ω) + priorHess (μ n ω))) := by
    dsimp [A]; rw [neg_add, smul_add, smul_neg, smul_neg, neg_smul, sub_eq_add_neg]
  rw [hcov n hn ω, smul_neg_inv_eq_inv_inv_smul_neg (Nat.cast_ne_zero.mpr (by omega)), ← hA_eq]

/-- Positive-definite specialization of `asymptotic_covariance_of_det_ne_zero` (L1060). -/
theorem asymptotic_covariance_posDef (hB : B.PosDef)
    (hcov : ∀ n ≥ 1, ∀ ω,
      cov_k n ω = (-(∑ i ∈ Finset.range n, likHess (Y i ω) (μ n ω) + priorHess (μ n ω)))⁻¹)
    (hμ_cons : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀)) (hprior_cont : ContinuousAt priorHess θ₀)
    (hobs : IsLittleOP P_obs (fun (n : ℕ) ω ↦
      -(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, likHess (Y i ω) (μ n ω)) - B)) :
    IsLittleOP P_obs (fun (n : ℕ) ω ↦ (n : ℝ) • cov_k n ω - B⁻¹) :=
  asymptotic_covariance_of_det_ne_zero hB.det_pos.ne' hcov hμ_cons hprior_cont hobs

end AsymptoticCovariance

/-! ### 6. Coupled 2D Multivariate Gaussian Witness (Non-Vacuity & Underdispersion) -/

section NonVacuityWitness

private noncomputable def coupledCov2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

private lemma posDef_coupledCov2 : coupledCov2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledCov2], fun x hx ↦ ?_⟩
  have hval : star x ⬝ᵥ coupledCov2.mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp [coupledCov2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]
  rcases show x 0 ≠ 0 ∨ x 1 ≠ 0 by
      by_contra! h0; exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2]) with
    h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- **Intended-domain non-vacuity witness**: on the coupled 2D multivariate Gaussian location model
`P_model θ = multivariateGaussian θ S` with `S = !![2, 1; 1, 2]` and `θ₀ = (1, -1)`,
identifiability, global convexity and differentiability of KL divergence, and strict block
underdispersion `(S⁻¹ 0 0)⁻¹ = 3/2 < 2 = S 0 0` hold simultaneously. -/
theorem exists_general_vl_coupled_gaussian_witness :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2))
      (P_model : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2))),
      S.PosDef ∧ θ₀ ≠ 0 ∧ (∀ θ, IsProbabilityMeasure (P_model θ)) ∧
      (∀ θ, θ ≠ θ₀ → P_model θ ≠ P_model θ₀) ∧
      ConvexOn ℝ Set.univ (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) ∧
      Differentiable ℝ (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) ∧
      (S⁻¹ 0 0)⁻¹ < S 0 0 := by
  have hinv : coupledCov2⁻¹ = Matrix.of ![![(2 / 3 : ℝ), -(1 / 3)], ![-(1 / 3), (2 / 3)]] := by
    apply Matrix.inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [coupledCov2, Matrix.mul_apply, Fin.sum_univ_two]
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let P_model : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun θ ↦ multivariateGaussian θ coupledCov2
  let q : ℝ → ℝ → ℝ := fun u v ↦ (1 / 6 : ℝ) * ((u - 1) ^ 2 + (v + 1) ^ 2 + (u - v - 2) ^ 2)
  have hkl (θ : EuclideanSpace ℝ (Fin 2)) :
      (klDiv (P_model θ₀) (P_model θ)).toReal = q (θ 0) (θ 1) := by
    rw [toReal_klDiv_multivariateGaussian_same_cov θ₀ θ posDef_coupledCov2, hinv]
    simp [q, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail, θ₀]; ring
  have hconv : ConvexOn ℝ Set.univ (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [hkl, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hgap : a * q (x 0) (x 1) + b * q (y 0) (y 1) -
        q (a * x 0 + b * y 0) (a * x 1 + b * y 1) = (1 / 6 : ℝ) * (a * b) *
          ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 0 - y 0 - (x 1 - y 1)) ^ 2) := by
      dsimp [q]; rw [show b = 1 - a by linarith]; ring
    linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * (a * b) *
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 0 - y 0 - (x 1 - y 1)) ^ 2) by positivity]
  have hdiff : Differentiable ℝ (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) := by
    rw [show (fun θ ↦ (klDiv (P_model θ₀) (P_model θ)).toReal) = fun θ ↦
        q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) θ)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) θ) by
      ext θ; simpa only [EuclideanSpace.coe_proj] using hkl θ]; dsimp only [q]; fun_prop
  refine ⟨coupledCov2, θ₀, P_model, posDef_coupledCov2,
    fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h),
    fun _ ↦ inferInstance, fun θ hne heq ↦ hne ?_, hconv, hdiff,
    by rw [hinv]; norm_num [coupledCov2]⟩
  have hm := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∫ x, x ∂ν) heq
  simpa [P_model, integral_id_multivariateGaussian] using hm

end NonVacuityWitness

end Papers.arxiv_2507_17697
