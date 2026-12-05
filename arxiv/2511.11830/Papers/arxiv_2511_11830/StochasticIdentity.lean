module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2511_11830.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Diffusion Operator, Reference Policy, and Stochastic Identity (`arXiv:2511.11830v2`)

Brownian demand moments (`eq:browniandemand`), diffusion operator linearity and elliptic bridge
(`eq:qvi`), reference-policy bounds and stability (§4), generalized Itô rearrangement
(`eq:generalized_ito` to `eq:align_ito`), HJB remainder nonpositivity, `lemma:derivation` (App. A),
and concrete witnesses on `sulemOneDimCosts` (`tab:lowtestbed`) from
`minor1.tex` (`arXiv:2511.11830v2`). Main declarations:
`brownianCumulativeDemand_{apply,zero_ae,memLp,integrable,integral,covariance,covariance_of_indep}`,
`sjrpDiffusionOp_{const,zero,neg,smul,add,sub}`, `homEllipticOp_eq_neg_sjrpDiffusionOp`,
`ellipticHamiltonian_eq_neg_sjrpHJBOperatorTerm`, `sjrpRefStepPair_post_{ge,eq_max}`,
`sjrpRefOrderSizes_{ge_zeta,ge_target,mem_nonnegOrderSet}`, `sjrpRefExpectedOrderRate_eq`,
`sjrpRefStability_iff`, `sjrpRefStability_of_hasLaw_iff`, `sjrpRefPolicy_eq_finset_sum`,
`sjrpItoRemainderB_eq_finset_sum`, `generalized_ito_to_align_ito{,_of_intervalIntegrable}`,
`lemma_derivation{_part1,_part2,_part2_real,_isLUB}`,
`sjrpTargetFeasibleSet_nonempty_of_ae_nonpos`,
`sjrpHJBOperatorTerm_nonpos_of_hjb`, `sjrpHJBObstacleTerm_nonpos_of_hjb`,
`bddBelow_sjrpObstacleImage_of_nonneg`, `sjrpItoRemainder{A,B,A_add_B}_nonpos_of_hjb`,
`sulemOneDim_{stochasticIdentity,affineHJB_stochasticIdentity}_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset InnerProductSpace TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2511_11830

/-! ### Brownian Cumulative Demand Moments (`eq:browniandemand`, §3–4) -/

section BrownianDemand
variable {d d' : ℕ} {Ω : Type*} (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
  (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))

/-- Coordinate expansion of `D(t) = μ t + σ B(t)` (`eq:browniandemand`). -/
theorem brownianCumulativeDemand_apply (t : ℝ) (ω : Ω) (i : Fin d) :
    brownianCumulativeDemand μ σ B t ω i = t * μ i + ∑ j : Fin d', σ i j * B t ω j := by
  rw [brownianCumulativeDemand_def]; simp [Matrix.mulVec, dotProduct]

section
variable [MeasurableSpace Ω] {P : Measure Ω} {B}

/-- At `t = 0`, Brownian cumulative demand vanishes almost surely (`eq:browniandemand`). -/
theorem brownianCumulativeDemand_zero_ae
    (hB : ∀ j : Fin d', IsPreBrownianReal (fun s ω ↦ B s ω j) P) :
    ∀ᵐ ω ∂P, brownianCumulativeDemand μ σ B 0 ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB j).eval_zero_ae_eq_zero] with ω hω
  ext i; rw [brownianCumulativeDemand_apply]
  have h0 : ∀ j : Fin d', B 0 ω j = 0 := fun j ↦ by simpa using hω j
  simp [h0]

section
variable [IsProbabilityMeasure P]

/-- Each coordinate of `brownianCumulativeDemand μ σ B t` belongs to `L²(P)` for `0 ≤ t`. -/
theorem brownianCumulativeDemand_memLp
    (hB : ∀ j : Fin d', IsPreBrownianReal (fun s ω ↦ B s ω j) P) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) : MemLp (fun ω ↦ brownianCumulativeDemand μ σ B t ω i) 2 P := by
  have hsum : (fun ω ↦ brownianCumulativeDemand μ σ B t ω i) =
      (fun _ ↦ t * μ i) + ∑ j : Fin d', fun ω ↦ σ i j * B t ω j := by
    ext ω; rw [brownianCumulativeDemand_apply]; simp [Finset.sum_apply]
  rw [hsum]
  exact (memLp_const (t * μ i)).add <| memLp_finsetSum' Finset.univ fun j _ ↦
    ((hB j).isGaussianProcess.hasGaussianLaw_eval ⟨t, ht⟩).memLp_two.const_mul (σ i j)

/-- Each coordinate of `brownianCumulativeDemand μ σ B t` is `P`-integrable for `0 ≤ t`. -/
theorem brownianCumulativeDemand_integrable
    (hB : ∀ j : Fin d', IsPreBrownianReal (fun s ω ↦ B s ω j) P) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) : Integrable (fun ω ↦ brownianCumulativeDemand μ σ B t ω i) P :=
  (brownianCumulativeDemand_memLp μ σ hB ht i).integrable one_le_two

/-- Mean cumulative demand `E[D_i(t)] = t * μ_i` for `0 ≤ t` (`eq:browniandemand`). -/
theorem brownianCumulativeDemand_integral
    (hB : ∀ j : Fin d', IsPreBrownianReal (fun s ω ↦ B s ω j) P) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) : ∫ ω, brownianCumulativeDemand μ σ B t ω i ∂P = t * μ i := by
  simp_rw [brownianCumulativeDemand_apply]
  have hi : ∀ j : Fin d', Integrable (fun ω ↦ σ i j * B t ω j) P := fun j ↦
    ((hB j).integrable_eval ⟨t, ht⟩).const_mul (σ i j)
  have hz : ∀ j : Fin d', ∫ ω, B t ω j ∂P = 0 := fun j ↦ (hB j).integral_eval ⟨t, ht⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun j _ ↦ hi j),
    integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ fun j _ ↦ hi j]
  simp_rw [integral_const_mul, hz, mul_zero, Finset.sum_const_zero, add_zero]

/-- Cross-covariance `Cov(D_i(s), D_l(t)) = min s t * (σ * σᵀ)_{il}` for `0 ≤ s, t` under
uncorrelated coordinates (`eq:browniandemand`). -/
theorem brownianCumulativeDemand_covariance
    (hB : ∀ j : Fin d', IsPreBrownianReal (fun u ω ↦ B u ω j) P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hunc : ∀ j k : Fin d', j ≠ k → cov[fun ω ↦ B s ω j, fun ω ↦ B t ω k; P] = 0)
    (i l : Fin d) : cov[fun ω ↦ brownianCumulativeDemand μ σ B s ω i,
      fun ω ↦ brownianCumulativeDemand μ σ B t ω l; P] = min s t * (σ * σᵀ) i l := by
  simp_rw [brownianCumulativeDemand_apply]
  have hsMem : ∀ j : Fin d', MemLp (fun ω ↦ σ i j * B s ω j) 2 P := fun j ↦
    ((hB j).isGaussianProcess.hasGaussianLaw_eval ⟨s, hs⟩).memLp_two.const_mul (σ i j)
  have htMem : ∀ k : Fin d', MemLp (fun ω ↦ σ l k * B t ω k) 2 P := fun k ↦
    ((hB k).isGaussianProcess.hasGaussianLaw_eval ⟨t, ht⟩).memLp_two.const_mul (σ l k)
  rw [covariance_const_add_left (integrable_finsetSum _ fun j _ ↦ (hsMem j).integrable one_le_two),
    covariance_const_add_right (integrable_finsetSum _ fun k _ ↦ (htMem k).integrable one_le_two),
    covariance_fun_sum_fun_sum hsMem htMem]
  have hterm : ∀ j : Fin d', ∑ k : Fin d', cov[fun ω ↦ σ i j * B s ω j,
      fun ω ↦ σ l k * B t ω k; P] = min s t * (σ i j * σ l j) := fun j ↦ by
    have hsingle : ∀ k : Fin d', cov[fun ω ↦ σ i j * B s ω j, fun ω ↦ σ l k * B t ω k; P] =
        if k = j then min s t * (σ i j * σ l j) else 0 := fun k ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right]
      by_cases hkj : k = j
      · subst hkj
        have hself : cov[fun ω ↦ B s ω k, fun ω ↦ B t ω k; P] = min s t :=
          (hB k).covariance_fun_eval ⟨s, hs⟩ ⟨t, ht⟩
        rw [hself, ite_eq_left rfl]; ring
      · rw [hunc j k (Ne.symm hkj), mul_zero, mul_zero, ite_eq_right hkj]
    simp_rw [hsingle]; rw [Finset.sum_ite_eq']; simp
  simp_rw [hterm, ← Finset.mul_sum]; congr 1

/-- Cross-covariance `Cov(D_i(s), D_l(t)) = min s t * (σ * σᵀ)_{il}` for `0 ≤ s, t` under
pairwise independent coordinates (`eq:browniandemand`). -/
theorem brownianCumulativeDemand_covariance_of_indep
    (hB : ∀ j : Fin d', IsPreBrownianReal (fun u ω ↦ B u ω j) P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t)
    (hindep : Pairwise fun j k : Fin d' ↦ IndepFun (fun ω ↦ B s ω j) (fun ω ↦ B t ω k) P)
    (i l : Fin d) : cov[fun ω ↦ brownianCumulativeDemand μ σ B s ω i,
      fun ω ↦ brownianCumulativeDemand μ σ B t ω l; P] = min s t * (σ * σᵀ) i l :=
  brownianCumulativeDemand_covariance μ σ hB hs ht
    (fun j k hjk ↦ (hindep hjk).covariance_eq_zero
      ((hB j).isGaussianProcess.hasGaussianLaw_eval ⟨s, hs⟩).memLp_two
      ((hB k).isGaussianProcess.hasGaussianLaw_eval ⟨t, ht⟩).memLp_two) i l

end
end
end BrownianDemand

/-! ### Diffusion Operator Linearity and Elliptic Control Bridge (`eq:qvi`, §4) -/

section DiffusionOperator
variable {d d' : ℕ}

section
variable (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)

/-- `sjrpDiffusionOp` annihilates constant functions. -/
theorem sjrpDiffusionOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpDiffusionOp μ σ (fun _ ↦ c) x = 0 := by
  rw [sjrpDiffusionOp_def, gradient, fderiv_const_apply c, map_zero, hessianMatrix_const]; simp

/-- `sjrpDiffusionOp` vanishes on `0`. -/
theorem sjrpDiffusionOp_zero (x : EuclideanSpace ℝ (Fin d)) : sjrpDiffusionOp μ σ 0 x = 0 :=
  sjrpDiffusionOp_const μ σ 0 x

/-- Negation property of `sjrpDiffusionOp`. -/
theorem sjrpDiffusionOp_neg (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpDiffusionOp μ σ (-V) x = -sjrpDiffusionOp μ σ V x := by
  rw [sjrpDiffusionOp_def, sjrpDiffusionOp_def, TauCeti.gradient_neg, hessianMatrix_neg,
    inner_neg_right, Matrix.mul_neg, Matrix.trace_neg]; ring

/-- Scalar homogeneity of `sjrpDiffusionOp`. -/
theorem sjrpDiffusionOp_smul (c : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sjrpDiffusionOp μ σ (c • V) x = c * sjrpDiffusionOp μ σ V x := by
  rw [sjrpDiffusionOp_def, sjrpDiffusionOp_def, TauCeti.gradient_const_smul, conj_trivial,
    hessianMatrix_smul, real_inner_smul_right, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Pointwise additivity of `sjrpDiffusionOp` at `C²` points. -/
theorem sjrpDiffusionOp_add {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : ContDiffAt ℝ 2 V₁ x) (h₂ : ContDiffAt ℝ 2 V₂ x) :
    sjrpDiffusionOp μ σ (V₁ + V₂) x = sjrpDiffusionOp μ σ V₁ x + sjrpDiffusionOp μ σ V₂ x := by
  rw [sjrpDiffusionOp_def, sjrpDiffusionOp_def, sjrpDiffusionOp_def,
    TauCeti.gradient_add (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero),
    hessianMatrix_add h₁ h₂, inner_add_right, Matrix.mul_add, Matrix.trace_add]; ring

/-- Pointwise subtractivity of `sjrpDiffusionOp` at `C²` points. -/
theorem sjrpDiffusionOp_sub {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : ContDiffAt ℝ 2 V₁ x) (h₂ : ContDiffAt ℝ 2 V₂ x) :
    sjrpDiffusionOp μ σ (V₁ - V₂) x = sjrpDiffusionOp μ σ V₁ x - sjrpDiffusionOp μ σ V₂ x := by
  have hneg : ContDiffAt ℝ 2 (-V₂) x := h₂.neg
  rw [sub_eq_add_neg, sjrpDiffusionOp_add μ σ h₁ hneg, sjrpDiffusionOp_neg]; ring

end

/-- Bridge between `homEllipticOp` (drift `-μ`, dispersion `-σ`) and `-(ℒ + r) V(x)` (`eq:qvi`). -/
theorem homEllipticOp_eq_neg_sjrpDiffusionOp (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    homEllipticOp (fun _ (_ : Unit) ↦ -μ) (fun _ (_ : Unit) ↦ -σ) C.discount () V x =
      -(sjrpDiffusionOp μ σ V x + C.discount * V x) := by
  rw [homEllipticOp_apply, sjrpDiffusionOp_def, inner_neg_left, Matrix.transpose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]; ring

/-- Bridge between `ellipticHamiltonian` (`sjrpStateCost C`) and `-((ℒ + r) V - f)` (`eq:qvi`). -/
theorem ellipticHamiltonian_eq_neg_sjrpHJBOperatorTerm (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticHamiltonian (fun _ (_ : Unit) ↦ -μ) (fun _ (_ : Unit) ↦ -σ)
      (fun z _ ↦ sjrpStateCost C z) C.discount x () V = -(sjrpHJBOperatorTerm C μ σ V x) := by
  rw [ellipticHamiltonian_apply, sjrpHJBOperatorTerm_def, homEllipticOp_eq_neg_sjrpDiffusionOp]
  ring

end DiffusionOperator

/-! ### Reference Policy Bounds, Stability, and Finite-Jump Truncation (§4) -/

section ReferencePolicyAndStability

section
variable {d : ℕ} (x μ : EuclideanSpace ℝ (Fin d)) (W : ℝ → EuclideanSpace ℝ (Fin d))
  (T : ℕ → ℝ) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))

private lemma sjrpRefStepPair_snd_apply (j : ℕ) (i : Fin d) :
    (sjrpRefStepPair x μ W T Z ζ j).2 i =
      max (Z j i - (sjrpRefStepPair x μ W T Z ζ j).1 i) (ζ j i) := by
  cases j <;> simp [sjrpRefStepPair_zero, sjrpRefStepPair_succ]

/-- The post-jump state under `sjrpRefStepPair` reaches at least `Z j` componentwise. -/
theorem sjrpRefStepPair_post_ge (j : ℕ) (i : Fin d) :
    Z j i ≤ (sjrpRefStepPair x μ W T Z ζ j).1 i + (sjrpRefStepPair x μ W T Z ζ j).2 i := by
  rw [sjrpRefStepPair_snd_apply]
  linarith [le_max_left (Z j i - (sjrpRefStepPair x μ W T Z ζ j).1 i) (ζ j i)]

/-- Componentwise post-jump state `X_j^- + Y_j = max(Z_j, X_j^- + ζ_j)`. -/
theorem sjrpRefStepPair_post_eq_max (j : ℕ) (i : Fin d) :
    (sjrpRefStepPair x μ W T Z ζ j).1 i + (sjrpRefStepPair x μ W T Z ζ j).2 i =
      max (Z j i) ((sjrpRefStepPair x μ W T Z ζ j).1 i + ζ j i) := by
  rw [sjrpRefStepPair_snd_apply, add_max]; simp only [add_sub_cancel]

end

section
variable {d d' : ℕ} {Ω : Type*} (x μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
  (B : ℝ → Ω → EuclideanSpace ℝ (Fin d')) (T : ℕ → Ω → ℝ)
  (Z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d))

/-- Reference order sizes satisfy `ζ_j ≤ Y_j` componentwise (`eq:uncontrolled_control`). -/
theorem sjrpRefOrderSizes_ge_zeta (j : ℕ) (ω : Ω) (i : Fin d) :
    ζ j ω i ≤ sjrpRefOrderSizes x μ σ B T Z ζ j ω i := by
  rw [sjrpRefOrderSizes_def, sjrpRefStepPair_snd_apply]; exact le_max_right _ _

/-- Reference order sizes satisfy `Z_j - Xtilde(T_j-) ≤ Y_j` componentwise. -/
theorem sjrpRefOrderSizes_ge_target (j : ℕ) (ω : Ω) (i : Fin d) :
    Z j ω i - (sjrpRefStepPair x μ (fun t ↦ WithLp.toLp 2 (σ.mulVec (B t ω).ofLp))
        (fun k ↦ T k ω) (fun k ↦ Z k ω) (fun k ↦ ζ k ω) j).1 i ≤
      sjrpRefOrderSizes x μ σ B T Z ζ j ω i := by
  rw [sjrpRefOrderSizes_def, sjrpRefStepPair_snd_apply]; exact le_max_left _ _

/-- Reference order sizes lie in `nonnegOrderSet d` when `ζ j ω ≥ 0`. -/
theorem sjrpRefOrderSizes_mem_nonnegOrderSet {j : ℕ} {ω : Ω} (hζ : ∀ i : Fin d, 0 ≤ ζ j ω i) :
    sjrpRefOrderSizes x μ σ B T Z ζ j ω ∈ nonnegOrderSet d :=
  mem_nonnegOrderSet.mpr fun i ↦ (hζ i).trans (sjrpRefOrderSizes_ge_zeta x μ σ B T Z ζ j ω i)

/-- Finite-jump truncation of `sjrpRefPolicy` when `t < T j ω` for `j ≥ N`. -/
theorem sjrpRefPolicy_eq_finset_sum {t : ℝ} {ω : Ω} {N : ℕ} (hN : ∀ j, N ≤ j → t < T j ω) :
    sjrpRefPolicy x μ σ B T Z ζ t ω =
      ∑ j ∈ Finset.range N, if T j ω ≤ t then sjrpRefOrderSizes x μ σ B T Z ζ j ω else 0 := by
  rw [sjrpRefPolicy_def]; refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; exact ite_eq_right (not_le_of_gt (hN j hj))

end

/-- Expected order-kick rate `λ * E[ζ_{j,i}] = α * μ_i` for exponential rate `λ / (α * μ_i)`. -/
theorem sjrpRefExpectedOrderRate_eq {lam α μi : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hμ : 0 < μi) :
    lam * ∫ z, z ∂expMeasure (lam / (α * μi)) = α * μi := by
  rw [integral_id_expMeasure (div_pos hlam (mul_pos hα hμ)), inv_div]; field_simp

/-- Reference-policy stability equivalence `λ * E[ζ_{j,i}] < μ_i ↔ α < 1` (§4). -/
theorem sjrpRefStability_iff {lam α μi : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hμ : 0 < μi) :
    lam * ∫ z, z ∂expMeasure (lam / (α * μi)) < μi ↔ α < 1 := by
  rw [sjrpRefExpectedOrderRate_eq hlam hα hμ, mul_lt_iff_lt_one_left hμ]

/-- Stability equivalence for `ζji` distributed as `expMeasure (λ / (α * μ_i))` (§4). -/
theorem sjrpRefStability_of_hasLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζji : Ω → ℝ} {lam α μi : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hμ : 0 < μi)
    (hζ : HasLaw ζji (expMeasure (lam / (α * μi))) P) :
    lam * ∫ ω, ζji ω ∂P < μi ↔ α < 1 := by
  rw [hζ.integral_eq, sjrpRefStability_iff hlam hα hμ]

/-- Finite-jump truncation of `sjrpItoRemainderB` when `T < Tarr j` for `j ≥ N` (App. A). -/
theorem sjrpItoRemainderB_eq_finset_sum {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Xleft Y : ℕ → EuclideanSpace ℝ (Fin d))
    (Tarr : ℕ → ℝ) {T : ℝ} {N : ℕ} (hN : ∀ j, N ≤ j → T < Tarr j) :
    sjrpItoRemainderB C V Xleft Y Tarr T = ∑ j ∈ Finset.range N, if Tarr j ≤ T then
      Real.exp (-C.discount * Tarr j) * (V (Xleft j) - (V (Xleft j + Y j) + sjrpOrderCost C (Y j)))
    else 0 := by
  rw [sjrpItoRemainderB_def]; refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; exact ite_eq_right (not_le_of_gt (hN j hj))

end ReferencePolicyAndStability

/-! ### Generalized Itô Rearrangement (`eq:generalized_ito` to `eq:align_ito`, App. A) -/

section GeneralizedIto
variable {d d' : ℕ} (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
  (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
  (Xleft : ℝ → EuclideanSpace ℝ (Fin d)) (XT : EuclideanSpace ℝ (Fin d))
  (XleftJ Y : ℕ → EuclideanSpace ℝ (Fin d)) (Tarr : ℕ → ℝ) (stochInt T : ℝ)

/-- Rearrangement from `eq:generalized_ito` to `eq:align_ito` (App. A). -/
theorem generalized_ito_to_align_ito
    (hito : Real.exp (-C.discount * T) * V XT - V x =
      (∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) *
        (-C.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) - stochInt +
      ∑' j : ℕ, if Tarr j ≤ T then
        Real.exp (-C.discount * Tarr j) * (V (XleftJ j + Y j) - V (XleftJ j)) else 0)
    (hInt_ito : IntegrableOn (fun t ↦ Real.exp (-C.discount * t) *
      (-C.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) (Ioc (0 : ℝ) T) volume)
    (hInt_hold : IntegrableOn (fun t ↦
      Real.exp (-C.discount * t) * sjrpStateCost C (Xleft t)) (Ioc (0 : ℝ) T) volume)
    (hSum_jump : Summable fun j : ℕ ↦ if Tarr j ≤ T then
      Real.exp (-C.discount * Tarr j) * (V (XleftJ j + Y j) - V (XleftJ j)) else 0)
    (hSum_cost : Summable fun j : ℕ ↦ if Tarr j ≤ T then
      Real.exp (-C.discount * Tarr j) * sjrpOrderCost C (Y j) else 0) :
    V x = Real.exp (-C.discount * T) * V XT +
      (∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) * sjrpStateCost C (Xleft t)) +
      stochInt + (∑' j : ℕ, if Tarr j ≤ T then
        Real.exp (-C.discount * Tarr j) * sjrpOrderCost C (Y j) else 0) +
      sjrpItoRemainderA C μ σ V Xleft T + sjrpItoRemainderB C V XleftJ Y Tarr T := by
  have hA_eq : (fun t : ℝ ↦ Real.exp (-C.discount * t) * sjrpHJBOperatorTerm C μ σ V (Xleft t)) =
      fun t ↦ -(Real.exp (-C.discount * t) *
        (-C.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) -
        Real.exp (-C.discount * t) * sjrpStateCost C (Xleft t) := by
    ext t; rw [sjrpHJBOperatorTerm_def]; ring
  have hInt_remA : IntegrableOn (fun t ↦ Real.exp (-C.discount * t) *
      sjrpHJBOperatorTerm C μ σ V (Xleft t)) (Ioc (0 : ℝ) T) volume :=
    hA_eq ▸ hInt_ito.neg.sub hInt_hold
  have hInt_split : (∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) *
      sjrpStateCost C (Xleft t)) + sjrpItoRemainderA C μ σ V Xleft T =
      -(∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) *
        (-C.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) := by
    rw [sjrpItoRemainderA_def, ← integral_add hInt_hold hInt_remA, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [sjrpHJBOperatorTerm_def]; ring
  have hB_eq : (fun j : ℕ ↦ if Tarr j ≤ T then Real.exp (-C.discount * Tarr j) *
        (V (XleftJ j) - (V (XleftJ j + Y j) + sjrpOrderCost C (Y j))) else 0) =
      fun j ↦ -(if Tarr j ≤ T then Real.exp (-C.discount * Tarr j) *
          (V (XleftJ j + Y j) - V (XleftJ j)) else 0) -
        (if Tarr j ≤ T then Real.exp (-C.discount * Tarr j) * sjrpOrderCost C (Y j) else 0) := by
    ext j; split_ifs <;> ring
  have hSum_remB : Summable fun j : ℕ ↦ if Tarr j ≤ T then Real.exp (-C.discount * Tarr j) *
      (V (XleftJ j) - (V (XleftJ j + Y j) + sjrpOrderCost C (Y j))) else 0 :=
    hB_eq ▸ hSum_jump.neg.sub hSum_cost
  have hSum_split : (∑' j : ℕ, if Tarr j ≤ T then Real.exp (-C.discount * Tarr j) *
        sjrpOrderCost C (Y j) else 0) + sjrpItoRemainderB C V XleftJ Y Tarr T =
      -(∑' j : ℕ, if Tarr j ≤ T then Real.exp (-C.discount * Tarr j) *
        (V (XleftJ j + Y j) - V (XleftJ j)) else 0) := by
    rw [sjrpItoRemainderB_def, ← hSum_cost.tsum_add hSum_remB, ← tsum_neg]
    exact tsum_congr fun j ↦ by split_ifs <;> ring
  linarith

/-- `IntervalIntegrable` and finite-jump-cutoff corollary of `generalized_ito_to_align_ito`. -/
theorem generalized_ito_to_align_ito_of_intervalIntegrable
    (hT : 0 ≤ T) {N : ℕ} (hN : ∀ j, N ≤ j → T < Tarr j)
    (hito : Real.exp (-C.discount * T) * V XT - V x =
      (∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) *
        (-C.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) - stochInt +
      ∑' j : ℕ, if Tarr j ≤ T then
        Real.exp (-C.discount * Tarr j) * (V (XleftJ j + Y j) - V (XleftJ j)) else 0)
    (hInt_ito : IntervalIntegrable (fun t ↦ Real.exp (-C.discount * t) *
      (-C.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) volume 0 T)
    (hInt_hold : IntervalIntegrable (fun t ↦
      Real.exp (-C.discount * t) * sjrpStateCost C (Xleft t)) volume 0 T) :
    V x = Real.exp (-C.discount * T) * V XT +
      (∫ t in Ioc (0 : ℝ) T, Real.exp (-C.discount * t) * sjrpStateCost C (Xleft t)) +
      stochInt + (∑' j : ℕ, if Tarr j ≤ T then
        Real.exp (-C.discount * Tarr j) * sjrpOrderCost C (Y j) else 0) +
      sjrpItoRemainderA C μ σ V Xleft T + sjrpItoRemainderB C V XleftJ Y Tarr T :=
  generalized_ito_to_align_ito C μ σ V x Xleft XT XleftJ Y Tarr stochInt T hito
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hInt_ito)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hInt_hold)
    (summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦
      ite_eq_right (not_le_of_gt (hN j (not_lt.mp (Finset.mem_range.not.mp hj)))))
    (summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦
      ite_eq_right (not_le_of_gt (hN j (not_lt.mp (Finset.mem_range.not.mp hj)))))

end GeneralizedIto

/-! ### Stochastic Target Equivalence (`lemma:derivation`) and HJB Remainder Nonpositivity -/

section LemmaDerivationAndHJB

section
variable {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {stochIntT termTerm holdTerm jumpCostTerm remA remB : Ω → ℝ} {V : E → ℝ} {x : E}

private lemma sjrpTargetFeasibleSet_antitone {u v : ℝ} (huv : u ≤ v)
    (hv : v ∈ sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm) :
    u ∈ sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm := by
  rw [mem_sjrpTargetFeasibleSet] at hv ⊢; filter_upwards [hv] with ω hω; linarith

/-- First half of `lemma:derivation` (App. A): `A + B ≤ 0` a.s. iff `V(x) - ε ∈ S` (`ε > 0`). -/
theorem lemma_derivation_part1 (halign : ∀ᵐ ω ∂P,
      V x = termTerm ω + holdTerm ω + stochIntT ω + jumpCostTerm ω + remA ω + remB ω) :
    (∀ᵐ ω ∂P, remA ω + remB ω ≤ 0) ↔ ∀ ε : ℝ, 0 < ε →
      V x - ε ∈ sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm := by
  constructor
  · intro hAB ε hε; rw [mem_sjrpTargetFeasibleSet]
    filter_upwards [halign, hAB] with ω hω hnonpos; linarith
  · intro hS
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, remA ω + remB ω ≤ 1 / ((n : ℝ) + 1) := by
      rw [ae_all_iff]; intro n
      have hn := mem_sjrpTargetFeasibleSet.mp (hS (1 / ((n : ℝ) + 1)) (by positivity))
      filter_upwards [halign, hn] with ω hω hle; linarith
    filter_upwards [hall] with ω hω
    by_contra! hpos; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos; linarith [hω n]

/-- Nonemptiness of `sjrpTargetFeasibleSet` whenever `A + B ≤ 0` almost surely (App. A). -/
theorem sjrpTargetFeasibleSet_nonempty_of_ae_nonpos (halign : ∀ᵐ ω ∂P,
      V x = termTerm ω + holdTerm ω + stochIntT ω + jumpCostTerm ω + remA ω + remB ω)
    (hnonpos : ∀ᵐ ω ∂P, remA ω + remB ω ≤ 0) :
    (sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm).Nonempty :=
  ⟨V x - 1, (lemma_derivation_part1 halign).mp hnonpos 1 zero_lt_one⟩

/-- Second half of `lemma:derivation` (App. A): `P(A + B > -w) > 0` iff `V(x) + w ∉ S` (`w > 0`). -/
theorem lemma_derivation_part2 (halign : ∀ᵐ ω ∂P,
      V x = termTerm ω + holdTerm ω + stochIntT ω + jumpCostTerm ω + remA ω + remB ω) :
    (∀ w : ℝ, 0 < w → 0 < P {ω | -w < remA ω + remB ω}) ↔ ∀ w : ℝ, 0 < w →
      V x + w ∉ sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm := by
  refine forall₂_congr fun w _ ↦ ?_; rw [mem_sjrpTargetFeasibleSet]
  have hae : (∀ᵐ ω ∂P, V x + w - stochIntT ω ≤ termTerm ω + holdTerm ω + jumpCostTerm ω) ↔
      ∀ᵐ ω ∂P, ¬ (-w < remA ω + remB ω) :=
    eventually_congr (halign.mono fun ω hω ↦ by rw [not_lt]; constructor <;> intro h <;> linarith)
  rw [hae, ae_iff]; simp only [not_not, pos_iff_ne_zero]

/-- Finite-measure `P.real` corollary of `lemma_derivation_part2` (App. A). -/
theorem lemma_derivation_part2_real [IsFiniteMeasure P] (halign : ∀ᵐ ω ∂P,
      V x = termTerm ω + holdTerm ω + stochIntT ω + jumpCostTerm ω + remA ω + remB ω) :
    (∀ w : ℝ, 0 < w → 0 < P.real {ω | -w < remA ω + remB ω}) ↔ ∀ w : ℝ, 0 < w →
      V x + w ∉ sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm := by
  rw [← lemma_derivation_part2 halign]; refine forall₂_congr fun w _ ↦ ?_
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun ⟨hpos, _⟩ ↦ hpos, fun hpos ↦ ⟨hpos, measure_lt_top P _⟩⟩

/-- Order-theoretic `IsLUB` form of `lemma:derivation` (App. A). -/
theorem lemma_derivation_isLUB (halign : ∀ᵐ ω ∂P,
      V x = termTerm ω + holdTerm ω + stochIntT ω + jumpCostTerm ω + remA ω + remB ω) :
    ((∀ᵐ ω ∂P, remA ω + remB ω ≤ 0) ∧ (∀ w : ℝ, 0 < w → 0 < P {ω | -w < remA ω + remB ω})) ↔
      IsLUB (sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm) (V x) := by
  set S := sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm
  rw [lemma_derivation_part1 halign, lemma_derivation_part2 halign]
  constructor
  · rintro ⟨hmem, hnotmem⟩; refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
    · by_contra! hlt
      exact hnotmem (v - V x) (sub_pos.mpr hlt) (by simpa only [add_sub_cancel] using hv)
    · by_contra! hlt
      exact absurd (hu (hmem ((V x - u) / 2) (half_pos (sub_pos.mpr hlt)))) (by linarith)
  · rintro ⟨hub, hlb⟩; refine ⟨fun ε hε ↦ ?_, fun w _ hmem ↦ by linarith [hub hmem]⟩
    have hnotub : V x - ε ∉ upperBounds S := fun h ↦ by linarith [hlb h]
    rw [mem_upperBounds] at hnotub; push Not at hnotub
    obtain ⟨v, hvS, hlt⟩ := hnotub; exact sjrpTargetFeasibleSet_antitone hlt.le hvS

/-- `lemma:derivation` (App. A), guarded against Mathlib's totalized `sSup`. -/
theorem lemma_derivation (halign : ∀ᵐ ω ∂P,
      V x = termTerm ω + holdTerm ω + stochIntT ω + jumpCostTerm ω + remA ω + remB ω) :
    ((∀ᵐ ω ∂P, remA ω + remB ω ≤ 0) ∧ (∀ w : ℝ, 0 < w → 0 < P {ω | -w < remA ω + remB ω})) ↔
      (sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm).Nonempty ∧
      BddAbove (sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm) ∧
      sSup (sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm) = V x := by
  rw [lemma_derivation_isLUB halign]
  set S := sjrpTargetFeasibleSet P stochIntT termTerm holdTerm jumpCostTerm
  constructor
  · intro hLUB
    have hne : S.Nonempty := by
      by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      linarith [hLUB.2 (show V x - 1 ∈ upperBounds S by simp [hEmpty])]
    exact ⟨hne, ⟨V x, hLUB.1⟩, hLUB.csSup_eq hne⟩
  · rintro ⟨hne, hbdd, hsup⟩; exact hsup ▸ isLUB_csSup hne hbdd

end

section
variable {d d' : ℕ} {C : SJRPCosts d} {μ : EuclideanSpace ℝ (Fin d)}
  {σ : Matrix (Fin d) (Fin d') ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The HJB equation `eq:qvi` implies `(ℒ + r) V(x) - f(x) ≤ 0` (App. A). -/
theorem sjrpHJBOperatorTerm_nonpos_of_hjb {x : EuclideanSpace ℝ (Fin d)}
    (hhjb : sjrpHJBEquation C μ σ V x) : sjrpHJBOperatorTerm C μ σ V x ≤ 0 := by
  rw [sjrpHJBEquation_iff] at hhjb; exact (le_max_left _ _).trans_eq hhjb

/-- The HJB equation `eq:qvi` implies `V(x) - inf_{y ≥ 0} (V(x + y) + c(y)) ≤ 0` (App. A). -/
theorem sjrpHJBObstacleTerm_nonpos_of_hjb {x : EuclideanSpace ℝ (Fin d)}
    (hhjb : sjrpHJBEquation C μ σ V x) : sjrpHJBObstacleTerm C V x ≤ 0 := by
  rw [sjrpHJBEquation_iff] at hhjb; exact (le_max_right _ _).trans_eq hhjb

/-- Lower boundedness of `{V(x + y) + c(y) : y ∈ ℝ₊^d}` when `V` and ordering costs are ≥ 0. -/
theorem bddBelow_sjrpObstacleImage_of_nonneg (x : EuclideanSpace ℝ (Fin d))
    (hV : ∀ z, 0 ≤ V z) (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i, 0 ≤ C.varCost i) :
    BddBelow ((fun y ↦ V (x + y) + sjrpOrderCost C y) '' nonnegOrderSet d) := by
  refine ⟨0, ?_⟩; rintro _ ⟨y, hy, rfl⟩; dsimp only
  rw [mem_nonnegOrderSet] at hy; rw [sjrpOrderCost_def]
  refine add_nonneg (hV (x + y)) ?_
  split_ifs
  · exact add_nonneg hc₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hy i))
  · exact le_rfl

/-- Under `sjrpHJBEquation` along `Xleft` on `(0, T]`, `sjrpItoRemainderA ≤ 0` (App. A). -/
theorem sjrpItoRemainderA_nonpos_of_hjb {Xleft : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hhjb : ∀ t ∈ Ioc (0 : ℝ) T, sjrpHJBEquation C μ σ V (Xleft t)) :
    sjrpItoRemainderA C μ σ V Xleft T ≤ 0 := by
  rw [sjrpItoRemainderA_def]
  exact integral_nonpos_of_ae <| (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (sjrpHJBOperatorTerm_nonpos_of_hjb (hhjb t ht))

/-- Under `sjrpHJBEquation` at `Xleft j`, nonnegative `Y j`, and `BddBelow`, `B ≤ 0` (App. A). -/
theorem sjrpItoRemainderB_nonpos_of_hjb {Xleft Y : ℕ → EuclideanSpace ℝ (Fin d)} {Tarr : ℕ → ℝ}
    {T : ℝ} (hhjb : ∀ j : ℕ, Tarr j ≤ T → sjrpHJBEquation C μ σ V (Xleft j))
    (hY : ∀ j : ℕ, Tarr j ≤ T → Y j ∈ nonnegOrderSet d)
    (hbdd : ∀ j : ℕ, Tarr j ≤ T →
      BddBelow ((fun y ↦ V (Xleft j + y) + sjrpOrderCost C y) '' nonnegOrderSet d)) :
    sjrpItoRemainderB C V Xleft Y Tarr T ≤ 0 := by
  rw [sjrpItoRemainderB_def]; refine tsum_nonpos fun j ↦ ?_
  split_ifs with hj
  · have hinf := csInf_le (hbdd j hj) ⟨Y j, hY j hj, rfl⟩
    have hobs := sjrpHJBObstacleTerm_nonpos_of_hjb (hhjb j hj)
    rw [sjrpHJBObstacleTerm_def] at hobs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  · exact le_rfl

/-- Combined remainder nonpositivity `A + B ≤ 0` under global `sjrpHJBEquation` (App. A). -/
theorem sjrpItoRemainderA_add_B_nonpos_of_hjb {Xleft : ℝ → EuclideanSpace ℝ (Fin d)}
    {XleftJ Y : ℕ → EuclideanSpace ℝ (Fin d)} {Tarr : ℕ → ℝ} {T : ℝ}
    (hhjb : ∀ z, sjrpHJBEquation C μ σ V z)
    (hY : ∀ j : ℕ, Tarr j ≤ T → Y j ∈ nonnegOrderSet d)
    (hbdd : ∀ j : ℕ, Tarr j ≤ T →
      BddBelow ((fun y ↦ V (XleftJ j + y) + sjrpOrderCost C y) '' nonnegOrderSet d)) :
    sjrpItoRemainderA C μ σ V Xleft T + sjrpItoRemainderB C V XleftJ Y Tarr T ≤ 0 :=
  add_nonpos (sjrpItoRemainderA_nonpos_of_hjb fun t _ ↦ hhjb (Xleft t))
    (sjrpItoRemainderB_nonpos_of_hjb (fun j _ ↦ hhjb (XleftJ j)) hY hbdd)

end
end LemmaDerivationAndHJB

/-! ### Non-Vacuous Joint-Domain Concrete Witnesses (`tab:lowtestbed`, App. A) -/

section ConcreteWitnesses

private lemma sjrpStateCost_sulem_of_nonneg {z : EuclideanSpace ℝ (Fin 1)} (hz : 0 ≤ z 0) :
    sjrpStateCost sulemOneDimCosts z = 0.5 * z 0 := by
  rw [sjrpStateCost_def, Fin.sum_univ_one, sulemOneDimCosts_def]
  simp only [Fin.isValue]; rw [sjrpItemStateCost_of_nonneg hz]

private lemma sjrpStateCost_sulem_of_neg {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 < 0) :
    sjrpStateCost sulemOneDimCosts z = -2 * z 0 := by
  rw [sjrpStateCost_def, Fin.sum_univ_one, sulemOneDimCosts_def]
  simp only [Fin.isValue]; rw [sjrpItemStateCost_of_neg hz]

private lemma sjrpOrderCost_sulem_nonneg (y : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ sjrpOrderCost sulemOneDimCosts y := by
  rw [sjrpOrderCost_def, sulemOneDimCosts_def]; simp only [Fin.sum_univ_one, Fin.isValue, one_mul]
  split_ifs with hy
  · linarith
  · exact le_rfl

private lemma exp_affine_intervalIntegral (a b : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, Real.exp (-0.05 * t) * (-0.05 * (a * (1 - t) + b) - a) =
      Real.exp (-0.05 * 1) * b - (a + b) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-0.05 * s) * (a * (1 - s) + b))
        (Real.exp (-0.05 * t) * (-0.05 * (a * (1 - t) + b) - a)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -0.05 * s) (-0.05) t := by
      simpa using (hasDerivAt_id t).const_mul (-0.05)
    have h2 : HasDerivAt (fun s : ℝ ↦ a * (1 - s) + b) (-a) t := by
      simpa using (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul a).add_const b
    convert h1.exp.fun_mul h2 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦
      Real.exp (-0.05 * t) * (-0.05 * (a * (1 - t) + b) - a)) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul (continuous_const.sub continuous_id)).add
        continuous_const).const_mul (-0.05) |>.sub continuous_const)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

private lemma sulem_ito_derivation_of_zero_remainders
    (μ : EuclideanSpace ℝ (Fin 1)) (σ : Matrix (Fin 1) (Fin 1) ℝ)
    (V : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (Xleft : ℝ → EuclideanSpace ℝ (Fin 1)) (XleftJ Y : ℕ → EuclideanSpace ℝ (Fin 1))
    (Tarr : ℕ → ℝ) (hN : ∀ j : ℕ, 0 ≤ j → (1 : ℝ) < Tarr j) (a₁ b₁ a₂ b₂ : ℝ)
    (heq1 : EqOn (fun t ↦ Real.exp (-sulemOneDimCosts.discount * t) *
      (-sulemOneDimCosts.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t)))
      (fun t ↦ Real.exp (-0.05 * t) * (a₁ * (1 - t) + b₁)) (Ioc 0 1))
    (heq2 : EqOn (fun t ↦ Real.exp (-sulemOneDimCosts.discount * t) *
      sjrpStateCost sulemOneDimCosts (Xleft t))
      (fun t ↦ Real.exp (-0.05 * t) * (a₂ * (1 - t) + b₂)) (Ioc 0 1))
    (hito_rhs : Real.exp (-sulemOneDimCosts.discount * 1) * V (Xleft 1) - V x =
      ∫ t in Ioc (0 : ℝ) 1, Real.exp (-0.05 * t) * (a₁ * (1 - t) + b₁))
    (hremA0 : sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1 = 0)
    (hremB0 : sjrpItoRemainderB sulemOneDimCosts V XleftJ Y Tarr 1 = 0) :
    let termTerm : Unit → ℝ := fun _ ↦ Real.exp (-sulemOneDimCosts.discount * 1) * V (Xleft 1)
    let holdTerm : Unit → ℝ := fun _ ↦ ∫ t in Ioc (0 : ℝ) 1,
      Real.exp (-sulemOneDimCosts.discount * t) * sjrpStateCost sulemOneDimCosts (Xleft t)
    let jumpCostTerm : Unit → ℝ := fun _ ↦ ∑' j : ℕ, if Tarr j ≤ 1 then
      Real.exp (-sulemOneDimCosts.discount * Tarr j) * sjrpOrderCost sulemOneDimCosts (Y j) else 0
    let remA := sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1
    let remB := sjrpItoRemainderB sulemOneDimCosts V XleftJ Y Tarr 1
    let S := sjrpTargetFeasibleSet (Measure.dirac ()) (fun _ ↦ 0) termTerm holdTerm jumpCostTerm
    (V x = termTerm () + holdTerm () + 0 + jumpCostTerm () + remA + remB) ∧
      remA ≤ 0 ∧ remB ≤ 0 ∧ IsLUB S (V x) ∧ S.Nonempty ∧ BddAbove S ∧ sSup S = V x := by
  have mkInt : ∀ {a b : ℝ} {h : ℝ → ℝ}, EqOn h (fun t ↦ Real.exp (-0.05 * t) *
      (a * (1 - t) + b)) (Ioc 0 1) → IntervalIntegrable h volume 0 1 := fun {a b h} heq ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.mul (continuous_const.sub continuous_id)).add
            continuous_const)).intervalIntegrable 0 1)).congr_fun heq.symm measurableSet_Ioc)
  have hsum0 : (∑' j : ℕ, if Tarr j ≤ 1 then Real.exp (-sulemOneDimCosts.discount * Tarr j) *
      (V (XleftJ j + Y j) - V (XleftJ j)) else 0) = 0 :=
    (tsum_eq_sum (s := Finset.range 0) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj; exact ite_eq_right (not_le_of_gt (hN j hj))).trans
      (by simp)
  have hito : Real.exp (-sulemOneDimCosts.discount * 1) * V (Xleft 1) - V x =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-sulemOneDimCosts.discount * t) *
        (-sulemOneDimCosts.discount * V (Xleft t) - sjrpDiffusionOp μ σ V (Xleft t))) - 0 +
      ∑' j : ℕ, if Tarr j ≤ 1 then Real.exp (-sulemOneDimCosts.discount * Tarr j) *
        (V (XleftJ j + Y j) - V (XleftJ j)) else 0 := by
    rw [hsum0, sub_zero, add_zero, setIntegral_congr_fun measurableSet_Ioc heq1]; exact hito_rhs
  have halign := generalized_ito_to_align_ito_of_intervalIntegrable sulemOneDimCosts μ σ V x Xleft
    (Xleft 1) XleftJ Y Tarr 0 1 zero_le_one hN hito (mkInt heq1) (mkInt heq2)
  have hae : ∀ᵐ _ω ∂(Measure.dirac ()), id (V x) = _ + _ + 0 + _ +
      sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1 +
      sjrpItoRemainderB sulemOneDimCosts V XleftJ Y Tarr 1 := Eventually.of_forall fun _ ↦ halign
  have hcond : (∀ᵐ _ω ∂(Measure.dirac ()), sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1 +
        sjrpItoRemainderB sulemOneDimCosts V XleftJ Y Tarr 1 ≤ 0) ∧
      (∀ w : ℝ, 0 < w → 0 < (Measure.dirac ()) { _ω | -w <
        sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1 +
          sjrpItoRemainderB sulemOneDimCosts V XleftJ Y Tarr 1 }) := by
    refine ⟨Eventually.of_forall fun _ ↦ by linarith, fun w hw ↦ ?_⟩
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hmem : () ∈ { _ω : Unit | -w < sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1 +
        sjrpItoRemainderB sulemOneDimCosts V XleftJ Y Tarr 1 } := by simp [hremA0, hremB0, hw]
    simp [hmem]
  exact ⟨halign, hremA0.le, hremB0.le, (lemma_derivation_isLUB (V := id) (x := V x) hae).mp hcond,
    (lemma_derivation (V := id) (x := V x) hae).mp hcond⟩

/-- Joint-domain non-vacuity witness on `sulemOneDimCosts` (`tab:lowtestbed`):
with `P = Measure.dirac ()`, `T = 1`, `μ = ![1]`, `σ = !![0.2]`, `V = 1`, and constant state
`![0.1]`, the Itô rearrangement, remainder nonpositivity, and `lemma:derivation` hold jointly. -/
theorem sulemOneDim_stochasticIdentity_witness :
    let P : Measure Unit := Measure.dirac ()
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0.1]
    let Tarr : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
    let termTerm : Unit → ℝ := fun _ ↦ Real.exp (-sulemOneDimCosts.discount * 1) * V x
    let holdTerm : Unit → ℝ := fun _ ↦ ∫ t in Ioc (0 : ℝ) 1,
      Real.exp (-sulemOneDimCosts.discount * t) * sjrpStateCost sulemOneDimCosts x
    let jumpCostTerm : Unit → ℝ := fun _ ↦ ∑' j : ℕ, if Tarr j ≤ 1 then
      Real.exp (-sulemOneDimCosts.discount * Tarr j) * sjrpOrderCost sulemOneDimCosts 0 else 0
    let remA : Unit → ℝ := fun _ ↦ sjrpItoRemainderA sulemOneDimCosts μ σ V (fun _ ↦ x) 1
    let remB : Unit → ℝ := fun _ ↦
      sjrpItoRemainderB sulemOneDimCosts V (fun _ ↦ x) (fun _ ↦ 0) Tarr 1
    let S := sjrpTargetFeasibleSet P (fun _ ↦ 0) termTerm holdTerm jumpCostTerm
    (∀ t ∈ Ioc (0 : ℝ) 1, sjrpHJBEquation sulemOneDimCosts μ σ V x) ∧
      (V x = termTerm () + holdTerm () + 0 + jumpCostTerm () + remA () + remB ()) ∧
      remA () ≤ 0 ∧ remB () ≤ 0 ∧ IsLUB S (V x) ∧ S.Nonempty ∧ BddAbove S ∧ sSup S = V x := by
  dsimp only
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let σ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0.1]
  let Tarr : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
  have hf_x : sjrpStateCost sulemOneDimCosts x = 0.05 := by
    rw [sjrpStateCost_sulem_of_nonneg (by simp only [x]; norm_num)]
    simp only [x, Fin.isValue, Matrix.cons_val_zero]; norm_num
  have hLV : sjrpDiffusionOp μ σ V x = 0 := sjrpDiffusionOp_const μ σ 1 x
  have hhjb_x : sjrpHJBEquation sulemOneDimCosts μ σ V x := by
    rw [sjrpHJBEquation_iff, sjrpHJBOperatorTerm_def, sjrpHJBObstacleTerm_def, hLV,
      sulemOneDimCosts_discount, hf_x]
    have hlb : ∀ w ∈ (fun y ↦ V (x + y) + sjrpOrderCost sulemOneDimCosts y) ''
        nonnegOrderSet 1, (1 : ℝ) ≤ w := by
      rintro _ ⟨y, _, rfl⟩; linarith [sjrpOrderCost_sulem_nonneg y]
    have hmem : (1 : ℝ) ∈ (fun y ↦ V (x + y) + sjrpOrderCost sulemOneDimCosts y) ''
        nonnegOrderSet 1 := ⟨0, mem_nonnegOrderSet.mpr fun _ ↦ le_rfl, by simp [V]⟩
    rw [le_antisymm (csInf_le ⟨1, hlb⟩ hmem) (le_csInf ⟨1, hmem⟩ hlb)]; norm_num [V]
  have hN : ∀ j : ℕ, 0 ≤ j → (1 : ℝ) < Tarr j := fun j _ ↦ by
    dsimp only [Tarr]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hremA := sjrpItoRemainderA_nonpos_of_hjb (C := sulemOneDimCosts) (μ := μ) (σ := σ) (V := V)
    (Xleft := fun _ ↦ x) (T := 1) fun _ _ ↦ hhjb_x
  have hremB := sjrpItoRemainderB_nonpos_of_hjb (C := sulemOneDimCosts) (μ := μ) (σ := σ) (V := V)
    (Xleft := fun _ ↦ x) (Y := fun _ ↦ 0) (Tarr := Tarr) (T := 1) (fun _ _ ↦ hhjb_x)
    (fun _ _ ↦ mem_nonnegOrderSet.mpr fun _ ↦ le_rfl)
    (fun _ _ ↦ bddBelow_sjrpObstacleImage_of_nonneg _ (fun _ ↦ zero_le_one)
      (by rw [sulemOneDimCosts_fixedCost]; norm_num) (fun _ ↦ by rw [sulemOneDimCosts_def]; simp))
  have hremA0 : sjrpItoRemainderA sulemOneDimCosts μ σ V (fun _ ↦ x) 1 = 0 := by
    rw [sjrpItoRemainderA_def]; simp_rw [sjrpHJBOperatorTerm_def, hLV, sulemOneDimCosts_discount,
      hf_x]; norm_num [V]
  have hremB0 : sjrpItoRemainderB sulemOneDimCosts V (fun _ ↦ x) (fun _ ↦ 0) Tarr 1 = 0 := by
    rw [sjrpItoRemainderB_eq_finset_sum _ _ _ _ _ (N := 0) hN, Finset.range_zero, Finset.sum_empty]
  have hcore := sulem_ito_derivation_of_zero_remainders μ σ V x (fun _ ↦ x) (fun _ ↦ x)
    (fun _ ↦ 0) Tarr hN 0 (-0.05) 0 0.05
    (fun t _ ↦ by dsimp only; rw [hLV, sulemOneDimCosts_discount]; dsimp only [V]; ring)
    (fun t _ ↦ by dsimp only; rw [hf_x, sulemOneDimCosts_discount]; ring)
    (by rw [sulemOneDimCosts_discount]; simpa [V] using (exp_affine_intervalIntegral 0 1).symm)
    hremA0 hremB0
  exact ⟨fun _ _ ↦ hhjb_x, hcore.1, hremA, hremB, hcore.2.2.2⟩

private lemma sulemOneDim_affineHJB_global :
    (∀ z : EuclideanSpace ℝ (Fin 1), sjrpDiffusionOp (WithLp.toLp 2 ![1])
      (Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)) (fun z ↦ 10 * z 0 - 200) z = 10) ∧
    (∀ z : EuclideanSpace ℝ (Fin 1), 0 ≤ z 0 → sjrpHJBOperatorTerm sulemOneDimCosts
      (WithLp.toLp 2 ![1]) (Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ))
      (fun z ↦ 10 * z 0 - 200) z = 0) ∧
    (∀ z : EuclideanSpace ℝ (Fin 1), sjrpHJBEquation sulemOneDimCosts (WithLp.toLp 2 ![1])
      (Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)) (fun z ↦ 10 * z 0 - 200) z) := by
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let σ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 10 * z 0 - 200
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  have hV_eq : V = fun z ↦ ⟪c, z⟫_ℝ - 200 := by
    ext z; simp [V, c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
  have hfderiv : ∀ z, fderiv ℝ V z = (innerSL ℝ c : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun z ↦
    hV_eq ▸ ((innerSL ℝ c).hasFDerivAt.sub_const 200).fderiv
  have hgrad : ∀ z, gradient V z = c := fun z ↦ by
    apply ext_inner_left ℝ; intro w
    rw [inner_gradient_right, conj_trivial, hfderiv z]; simp [real_inner_comm]
  have hhess : ∀ z, hessianMatrix V z = 0 := fun z ↦ by
    ext i j; rw [hessianMatrix_apply, show fderiv ℝ V = fun _ ↦ (innerSL ℝ c) from
      funext hfderiv, fderiv_const_apply]; simp
  have hL : ∀ z, sjrpDiffusionOp μ σ V z = 10 := fun z ↦ by
    rw [sjrpDiffusionOp_def, hhess z, hgrad z]
    simp [μ, c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hOp : ∀ z, 0 ≤ z 0 → sjrpHJBOperatorTerm sulemOneDimCosts μ σ V z = 0 := fun z hz ↦ by
    rw [sjrpHJBOperatorTerm_def, hL z, sulemOneDimCosts_discount, sjrpStateCost_sulem_of_nonneg hz]
    dsimp only [V]; ring
  refine ⟨hL, hOp, fun z ↦ ?_⟩
  have hOp_le : sjrpHJBOperatorTerm sulemOneDimCosts μ σ V z ≤ 0 := by
    by_cases hz : 0 ≤ z 0
    · exact (hOp z hz).le
    · rw [sjrpHJBOperatorTerm_def, hL z, sulemOneDimCosts_discount,
        sjrpStateCost_sulem_of_neg (lt_of_not_ge hz)]; dsimp only [V]; linarith
  have hlb : ∀ w ∈ (fun y ↦ V (z + y) + sjrpOrderCost sulemOneDimCosts y) ''
      nonnegOrderSet 1, V z ≤ w := by
    rintro _ ⟨y, hy, rfl⟩
    have h0 : 0 ≤ y 0 := (mem_nonnegOrderSet.mp hy) 0
    have hc0 := sjrpOrderCost_sulem_nonneg y
    dsimp only [V]; simp only [PiLp.add_apply]; linarith
  have hmem : V z ∈ (fun y ↦ V (z + y) + sjrpOrderCost sulemOneDimCosts y) ''
      nonnegOrderSet 1 := ⟨0, mem_nonnegOrderSet.mpr fun _ ↦ le_rfl, by simp⟩
  have hObs : sjrpHJBObstacleTerm sulemOneDimCosts V z = 0 := by
    rw [sjrpHJBObstacleTerm_def, le_antisymm (csInf_le ⟨V z, hlb⟩ hmem)
      (le_csInf ⟨V z, hmem⟩ hlb), sub_self]
  rw [sjrpHJBEquation_iff, hObs, max_eq_right hOp_le]

/-- Non-constant affine HJB witness on `sulemOneDimCosts` (`tab:lowtestbed`) along `sjrpRefProcess`:
`V(z) = 10 z₀ - 200` solves `sjrpHJBEquation` globally, `X(t) = 1 - t` on `[0, 1]`, and
`sSup S = V(x) = -190`. -/
theorem sulemOneDim_affineHJB_stochasticIdentity_witness :
    let P : Measure Unit := Measure.dirac ()
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 10 * z 0 - 200
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Tarr : ℕ → Unit → ℝ := fun j _ ↦ (j : ℝ) + 2
    let Z0 : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let Xleft : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ sjrpRefProcess x μ σ (fun _ _ ↦ 0) Tarr Z0 Z0 t ()
    let Y : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ sjrpRefOrderSizes x μ σ (fun _ _ ↦ 0) Tarr Z0 Z0 j ()
    let termTerm : Unit → ℝ := fun _ ↦ Real.exp (-sulemOneDimCosts.discount * 1) * V (Xleft 1)
    let holdTerm : Unit → ℝ := fun _ ↦ ∫ t in Ioc (0 : ℝ) 1,
      Real.exp (-sulemOneDimCosts.discount * t) * sjrpStateCost sulemOneDimCosts (Xleft t)
    let jumpCostTerm : Unit → ℝ := fun _ ↦ ∑' j : ℕ, if Tarr j () ≤ 1 then
      Real.exp (-sulemOneDimCosts.discount * Tarr j ()) * sjrpOrderCost sulemOneDimCosts (Y j)
    else 0
    let remA : Unit → ℝ := fun _ ↦ sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1
    let remB : Unit → ℝ := fun _ ↦
      sjrpItoRemainderB sulemOneDimCosts V (fun _ ↦ x) Y (fun j ↦ Tarr j ()) 1
    let S := sjrpTargetFeasibleSet P (fun _ ↦ 0) termTerm holdTerm jumpCostTerm
    (∀ z, sjrpHJBEquation sulemOneDimCosts μ σ V z) ∧
      (V x = termTerm () + holdTerm () + 0 + jumpCostTerm () + remA () + remB ()) ∧
      remA () ≤ 0 ∧ remB () ≤ 0 ∧ IsLUB S (V x) ∧ S.Nonempty ∧ BddAbove S ∧ sSup S = V x := by
  dsimp only
  obtain ⟨hL_V, hOp_eq, hhjb⟩ := sulemOneDim_affineHJB_global
  let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let σ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun (_ _ : Fin 1) ↦ (0.2 : ℝ)
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 10 * z 0 - 200
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let Tarr : ℕ → Unit → ℝ := fun j _ ↦ (j : ℝ) + 2
  let Z0 : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Xleft : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ sjrpRefProcess x μ σ (fun _ _ ↦ 0) Tarr Z0 Z0 t ()
  let Y : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun j ↦ sjrpRefOrderSizes x μ σ (fun _ _ ↦ 0) Tarr Z0 Z0 j ()
  have hN : ∀ j : ℕ, 0 ≤ j → (1 : ℝ) < Tarr j () := fun j _ ↦ by
    dsimp only [Tarr]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hXleft : ∀ t : ℝ, t ≤ 1 → Xleft t = WithLp.toLp 2 ![1 - t] := fun t ht ↦ by
    dsimp only [Xleft]
    rw [sjrpRefProcess_def, sjrpRefPolicy_eq_finset_sum (N := 0)
      (hN := fun j hj ↦ lt_of_le_of_lt ht (hN j hj)), Finset.range_zero, Finset.sum_empty, add_zero]
    ext i; fin_cases i; rw [PiLp.sub_apply, brownianCumulativeDemand_apply]; simp [x, μ]
  have hremA0 : sjrpItoRemainderA sulemOneDimCosts μ σ V Xleft 1 = 0 := by
    rw [sjrpItoRemainderA_def]
    have hzero : EqOn (fun t ↦ Real.exp (-sulemOneDimCosts.discount * t) *
        sjrpHJBOperatorTerm sulemOneDimCosts μ σ V (Xleft t)) 0 (Ioc 0 1) := fun t ht ↦ by
      have hz0 : 0 ≤ (Xleft t) 0 := by
        rw [hXleft t ht.2]; simp only [Fin.isValue, Matrix.cons_val_zero]; linarith [ht.2]
      dsimp only; rw [hOp_eq (Xleft t) hz0, mul_zero]; rfl
    rw [setIntegral_congr_fun measurableSet_Ioc hzero]; simp
  have hremB0 : sjrpItoRemainderB sulemOneDimCosts V (fun _ ↦ x) Y (fun j ↦ Tarr j ()) 1 = 0 := by
    rw [sjrpItoRemainderB_eq_finset_sum _ _ _ _ _ (N := 0) hN, Finset.range_zero, Finset.sum_empty]
  have hito_rhs : Real.exp (-sulemOneDimCosts.discount * 1) * V (Xleft 1) - V x =
      ∫ t in Ioc (0 : ℝ) 1, Real.exp (-0.05 * t) * (-0.5 * (1 - t) + 0) := by
    have hint10 : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-0.05 * t) * (-0.5 * (1 - t) + 0) =
        Real.exp (-0.05 * 1) * (-200) - (10 + (-200)) := by
      convert exp_affine_intervalIntegral 10 (-200) using 2; ext t; ring
    rw [hint10, hXleft 1 le_rfl, sulemOneDimCosts_discount]; dsimp only [V]; simp [x]; ring
  exact ⟨hhjb, sulem_ito_derivation_of_zero_remainders μ σ V x Xleft (fun _ ↦ x) Y
    (fun j ↦ Tarr j ()) hN (-0.5) 0 0.5 0
    (fun t ht ↦ by
      dsimp only; rw [hL_V, hXleft t ht.2, sulemOneDimCosts_discount]; dsimp only [V]
      simp only [Fin.isValue, Matrix.cons_val_zero]; ring)
    (fun t ht ↦ by
      dsimp only; rw [hXleft t ht.2, sulemOneDimCosts_discount, sjrpStateCost_sulem_of_nonneg
        (by simp only [Fin.isValue, Matrix.cons_val_zero]; linarith [ht.2])]
      simp only [Fin.isValue, Matrix.cons_val_zero]; ring)
    hito_rhs hremA0 hremB0⟩

end ConcreteWitnesses

end Papers.arxiv_2511_11830

end
