module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Wei Zhao, "Comparing
   latent inequality with ordinal data", arXiv:2501.05338 (v1),
   https://arxiv.org/abs/2501.05338, DOI: https://doi.org/10.1093/ectj/utac030. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05338.WithinAsymptoticCS

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Statistical Inference on Ordinal Relationships (Section 5)

This module formalizes Section 5 of Kaplan & Zhao (2023):

- **Section 5.1**: Parameterization of ordinal CDF differences $\theta_j = F_X(j) - F_Y(j)$,
  ordinal first-order stochastic dominance $X \preceq_{\mathrm{SD}_1} Y$, ordinal non-SD1
  $X \not\preceq_{\mathrm{SD}_1} Y$, ordinal single crossing $X \ \mathrm{SC}\ Y$, and ordinal
  non-SC $X \ \mathit{non}\mathrm{SC}\ Y$, together with their De Morgan equivalences and
  connection to Theorem 2.2 (`betweenTargetSetY = ∅` under SD1) and Corollary 2.1
  (`IsOrdinalSingleCrossing`).
- **Section 5.2**: Joint asymptotic normality of the empirical CDF difference vector
  $\sqrt{n_X}(\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}) \xrightarrow{d}
  \mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_X + \delta \mathbf{\Sigma}_Y)$, Casella–Berger (2002,
  Theorem 8.3.23) size control for intersection–union tests (IUTs) applied to
  $H_0 : X \not\preceq_{\mathrm{SD}_1} Y$, and the diagonal sign-flip transformation
  $\mathbf{D}\hat{\boldsymbol{\theta}}$ and two-step IUT for $H_0 : X \ \mathrm{SC}\ Y$.
- **Section 5.3**: Parameter-space geometry explaining frequentist vs. Bayesian divergence:
  convexity of $\Theta_{\mathrm{SD}_1}$, non-convexity of $\Theta_{\mathit{non}\mathrm{SD}_1}$,
  half-space containment of $\Theta_{\mathrm{SC}}$, and non-convexity of $\Theta_{\mathrm{SC}}$.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp Complex
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2501_05338

@[expose] public section

/-! ### Section 5.1: Ordinal Relationships in Terms of $\boldsymbol{\theta} = F_X - F_Y$ -/

section OrdinalRelationships

/-- Ordinal CDF difference $\theta_j \equiv F_X(j) - F_Y(j)$ of Section 5.1. -/
def ordinalCdfDiff (FX FY : ℕ → ℝ) (j : ℕ) : ℝ :=
  FX j - FY j

/-- Empirical ordinal CDF difference $\hat{\theta}_j \equiv \hat{F}_X(j) - \hat{F}_Y(j)$ of
Section 5.2. -/
def empiricalOrdinalCdfDiff {Ω : Type*} (FhatX FhatY : ℕ → ℕ → Ω → ℝ) (k j : ℕ) (ω : Ω) : ℝ :=
  FhatX k j ω - FhatY k j ω

/-- Ordinal first-order stochastic dominance $X \preceq_{\mathrm{SD}_1} Y$ (Section 5.1):
$\theta_j \le 0$ for all $j = 1, \dots, J - 1$. -/
def OrdinalSD1 (J : ℕ) (theta : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J - 1 → theta j ≤ 0

/-- Ordinal non-first-order stochastic dominance $X \not\preceq_{\mathrm{SD}_1} Y$ (Section 5.1):
$\theta_j > 0$ for some $j \in \{1, \dots, J - 1\}$. -/
def OrdinalNonSD1 (J : ℕ) (theta : ℕ → ℝ) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ J - 1 ∧ 0 < theta j

/-- Section 5.1 negation equivalence: $X \not\preceq_{\mathrm{SD}_1} Y$ is the logical negation of
$X \preceq_{\mathrm{SD}_1} Y$. -/
theorem ordinalNonSD1_iff_not_ordinalSD1 (J : ℕ) (theta : ℕ → ℝ) :
    OrdinalNonSD1 J theta ↔ ¬ OrdinalSD1 J theta := by
  unfold OrdinalNonSD1 OrdinalSD1
  push Not
  rfl

/-- Section 5.1 consequence of Theorem 2.2: if $X \preceq_{\mathrm{SD}_1} Y$
(so $F_X(j) \le F_Y(j)$ for all $j = 1, \dots, J - 1$), then the between-group target set
$\mathcal{T}_Y$ is empty. -/
theorem ordinalSD1_betweenTargetSetY_eq_empty (M : OrdinalThresholdModel)
    (hsd : OrdinalSD1 M.J (ordinalCdfDiff M.ordinalCdfX M.ordinalCdfY)) :
    betweenTargetSetY M = ∅ := by
  ext τ
  simp only [Set.mem_empty_iff_false, iff_false, betweenTargetSetY_def, Set.mem_iUnion, not_exists]
  intro j hj hmem
  rw [Finset.mem_Icc] at hj
  have hle := hsd j hj.1 hj.2
  dsimp only [ordinalCdfDiff] at hle
  linarith [hmem.1, hmem.2]

/-- Single crossing at a fixed category $k$ (Section 5.1):
$(2 \mathbf{1}_{j \le k} - 1) \theta_j < 0$ for all $j = 1, \dots, J - 1$. -/
def OrdinalSCAt (J k : ℕ) (theta : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J - 1 → ((if j ≤ k then (2 : ℝ) else 0) - 1) * theta j < 0

/-- Characterization of `OrdinalSCAt J k theta` as strict sign conditions $\theta_j < 0$ for
$1 \le j \le \min(k, J - 1)$ and $\theta_j > 0$ for $k < j \le J - 1$. -/
theorem ordinalSCAt_iff (J k : ℕ) (theta : ℕ → ℝ) :
    OrdinalSCAt J k theta ↔
      (∀ j, 1 ≤ j → j ≤ k → j ≤ J - 1 → theta j < 0) ∧
        (∀ j, k < j → j ≤ J - 1 → 0 < theta j) := by
  constructor
  · intro h
    refine ⟨fun j hj1 hjk hjJ ↦ ?_, fun j hkj hjJ ↦ ?_⟩
    · have h1 := h j hj1 hjJ
      rw [ite_eq_left] at h1
      · linarith
      · exact hjk
    · have h1 := h j (by omega) hjJ
      rw [ite_eq_right] at h1
      · linarith
      · omega
  · rintro ⟨hlow, hhigh⟩ j hj1 hjJ
    by_cases hjk : j ≤ k
    · rw [ite_eq_left]
      · have := hlow j hj1 hjk hjJ
        linarith
      · exact hjk
    · rw [ite_eq_right]
      · have := hhigh j (by omega) hjJ
        linarith
      · exact hjk

/-- Ordinal single crossing $X \ \mathrm{SC}\ Y$ (Section 5.1): there exists a crossing
category $k \in \{1, \dots, J - 2\}$ such that $(2 \mathbf{1}_{j \le k} - 1) \theta_j < 0$ for
all $j = 1, \dots, J - 1$. -/
def OrdinalSC (J : ℕ) (theta : ℕ → ℝ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ J - 2 ∧ OrdinalSCAt J k theta

/-- Ordinal non-single-crossing $X \ \mathit{non}\mathrm{SC}\ Y$ (Section 5.1 De Morgan law): for
every $k \in \{1, \dots, J - 2\}$, there exists $j \in \{1, \dots, J - 1\}$ with
$(2 \mathbf{1}_{j \le k} - 1) \theta_j \ge 0$. -/
def OrdinalNonSC (J : ℕ) (theta : ℕ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ J - 2 →
    ∃ j, 1 ≤ j ∧ j ≤ J - 1 ∧ 0 ≤ ((if j ≤ k then (2 : ℝ) else 0) - 1) * theta j

/-- De Morgan equivalence of Section 5.1: $X \ \mathit{non}\mathrm{SC}\ Y$ holds if and only if
$X \ \mathrm{SC}\ Y$ fails. -/
theorem ordinalNonSC_iff_not_ordinalSC (J : ℕ) (theta : ℕ → ℝ) :
    OrdinalNonSC J theta ↔ ¬ OrdinalSC J theta := by
  unfold OrdinalNonSC OrdinalSC OrdinalSCAt
  push Not
  rfl

/-- Equivalence between `OrdinalSCAt` at $k \in \{1, \dots, J - 2\}$ and the Section 2.2
single-crossing predicate `IsOrdinalSingleCrossing M k` (Corollary 2.1). -/
theorem ordinalSCAt_iff_isOrdinalSingleCrossing (M : OrdinalThresholdModel)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ M.J - 2) :
    OrdinalSCAt M.J k (ordinalCdfDiff M.ordinalCdfX M.ordinalCdfY) ↔
      IsOrdinalSingleCrossing M k := by
  rw [ordinalSCAt_iff, isOrdinalSingleCrossing_iff]
  refine ⟨fun ⟨hlow, hhigh⟩ ↦ ⟨hk1, by omega, fun j hj1 hjk ↦ ?_, fun j hkj hjJ ↦ ?_⟩,
    fun ⟨_, _, hlow, hhigh⟩ ↦ ⟨fun j hj1 hjk _ ↦ ?_, fun j hkj hjJ ↦ ?_⟩⟩
  · have := hlow j hj1 hjk (by omega)
    dsimp only [ordinalCdfDiff] at this
    linarith
  · have := hhigh j hkj hjJ
    dsimp only [ordinalCdfDiff] at this
    linarith
  · dsimp only [ordinalCdfDiff]
    linarith [hlow j hj1 hjk]
  · dsimp only [ordinalCdfDiff]
    linarith [hhigh j hkj hjJ]

/-- Equivalence between `OrdinalSC` (Section 5.1) and the existence of a crossing category
$k \in \{1, \dots, J - 2\}$ satisfying `IsOrdinalSingleCrossing M k` (Corollary 2.1). -/
theorem ordinalSC_iff_exists_isOrdinalSingleCrossing (M : OrdinalThresholdModel) :
    OrdinalSC M.J (ordinalCdfDiff M.ordinalCdfX M.ordinalCdfY) ↔
      ∃ k, 1 ≤ k ∧ k ≤ M.J - 2 ∧ IsOrdinalSingleCrossing M k := by
  refine exists_congr fun k ↦ and_congr_right fun hk1 ↦ and_congr_right fun hk2 ↦ ?_
  exact ordinalSCAt_iff_isOrdinalSingleCrossing M hk1 hk2

end OrdinalRelationships

/-! ### Section 5.2: Joint Asymptotic Normality of $\hat{\boldsymbol{\theta}}$ -/

section ThetaAsymptotics

private lemma inner_multivariateGaussian_hasLaw {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x t)
      (gaussianReal 0 (ofLp t ⬝ᵥ S *ᵥ ofLp t).toNNReal) (multivariateGaussian 0 S) := by
  have heval : (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x t) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t) := by
    ext x
    simp [real_inner_comm]
  rw [heval]
  have hg := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t)
  have hmean0 :
      (multivariateGaussian 0 S)[InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t] = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have hvar0 :
      Var[InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t; multivariateGaussian 0 S] =
        ofLp t ⬝ᵥ S *ᵥ ofLp t := by
    rw [← covariance_self (by fun_prop)]
    have hdual :
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t) =
          fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ t x := by
      ext x
      rfl
    rw [hdual, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hS]
    exact IsGaussian.memLp_two_id
  rw [hmean0, hvar0] at hg
  exact ⟨by fun_prop, hg⟩

private lemma charFun_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hindep : IndepFun A B P) (t : ℝ) :
    charFun (P.map (fun ω ↦ A ω + B ω)) t =
      charFun (P.map A) t * charFun (P.map B) t := by
  have hAB : Measurable (fun ω ↦ A ω + B ω) := Measurable.add hA hB
  rw [charFun_apply_real, charFun_apply_real, charFun_apply_real,
    integral_map hAB.aemeasurable (by fun_prop),
    integral_map hA.aemeasurable (by fun_prop),
    integral_map hB.aemeasurable (by fun_prop)]
  have hexp :
      (fun ω ↦ cexp ((t : ℂ) * ((A ω + B ω : ℝ) : ℂ) * I)) =
        (fun ω ↦ cexp ((t : ℂ) * (A ω : ℂ) * I)) *
          (fun ω ↦ cexp ((t : ℂ) * (B ω : ℂ) * I)) := by
    ext ω
    simp only [Pi.mul_apply, ofReal_add, mul_add, add_mul, Complex.exp_add]
  rw [hexp]
  have hfA : AEStronglyMeasurable (fun ω ↦ cexp ((t : ℂ) * (A ω : ℂ) * I)) P := by fun_prop
  have hfB : AEStronglyMeasurable (fun ω ↦ cexp ((t : ℂ) * (B ω : ℂ) * I)) P := by fun_prop
  have hindep_exp :
      IndepFun ((fun x : ℝ ↦ cexp ((t : ℂ) * (x : ℂ) * I)) ∘ A)
        ((fun x : ℝ ↦ cexp ((t : ℂ) * (x : ℂ) * I)) ∘ B) P :=
    hindep.comp (by fun_prop) (by fun_prop)
  exact ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindep_exp hfA hfB

private lemma tendstoInDistribution_of_hasLaw
    {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace F] [TopologicalSpace F] [BorelSpace F]
    {P : Measure Ω} {X : ℕ → Ω → E} {Z : E → E} {μ : Measure E} {g : E → F} {ν : Measure F}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) μ) (hg : Continuous g)
    (hlaw : HasLaw (g ∘ Z) ν μ) :
    TendstoInDistribution (fun k ω ↦ g (X k ω)) atTop (id : F → F) (fun _ ↦ P) ν := by
  have h1 := h.continuous_comp hg
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hpm :
      (⟨μ.map (g ∘ Z), inferInstance⟩ : ProbabilityMeasure F) =
        ⟨ν.map id, inferInstance⟩ :=
    Subtype.ext (hlaw.map_eq.trans Measure.map_id.symm)
  exact hpm ▸ h1.tendsto

/-- **Joint asymptotic normality of $\hat{\boldsymbol{\theta}}$ (Section 5.2)**: under
Assumptions 3.1 and 3.2, if $n_X / n_Y \to \delta \in [0, \infty)$, then
$\sqrt{n_X}(\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}) \xrightarrow{d}
\mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_X + \delta \mathbf{\Sigma}_Y)$. -/
theorem thetaHat_tendstoInDistribution (M : OrdinalAsymptoticModel)
    (hSigmaX : M.SigmaX.PosSemidef) (hSigmaY : M.SigmaY.PosSemidef)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hratio : Tendsto (fun k ↦ (M.nX k : ℝ) / (M.nY k : ℝ)) atTop (𝓝 delta)) :
    TendstoInDistribution
      (fun k ω ↦ toLp 2 fun a : Fin (M.J - 1) ↦
        Real.sqrt (M.nX k) *
          (empiricalOrdinalCdfDiff M.FhatX M.FhatY k (a.1 + 1) ω -
            ordinalCdfDiff M.FX M.FY (a.1 + 1)))
      atTop (id : EuclideanSpace ℝ (Fin (M.J - 1)) → EuclideanSpace ℝ (Fin (M.J - 1)))
      (fun _ ↦ M.P)
      (multivariateGaussian 0 (M.SigmaX + delta • M.SigmaY)) := by
  let Sigma : Matrix (Fin (M.J - 1)) (Fin (M.J - 1)) ℝ := M.SigmaX + delta • M.SigmaY
  have hSigma : Sigma.PosSemidef := hSigmaX.add (hSigmaY.smul hdelta)
  have hmeas_theta : ∀ k, Measurable (fun ω ↦ toLp 2 fun a : Fin (M.J - 1) ↦
      Real.sqrt (M.nX k) *
        (empiricalOrdinalCdfDiff M.FhatX M.FhatY k (a.1 + 1) ω -
          ordinalCdfDiff M.FX M.FY (a.1 + 1))) := by
    intro k
    refine (WithLp.measurable_toLp 2 (Fin (M.J - 1) → ℝ)).comp (measurable_pi_iff.mpr fun a ↦ ?_)
    exact measurable_const.mul
      (((M.hFhatX_meas k (a.1 + 1)).sub (M.hFhatY_meas k (a.1 + 1))).sub measurable_const)
  refine (tendstoInDistribution_iff_tendstoInDistribution_inner
    aemeasurable_id (fun k ↦ (hmeas_theta k).aemeasurable)).mpr fun t ↦ ?_
  let vX : ℝ := ofLp t ⬝ᵥ M.SigmaX *ᵥ ofLp t
  let vY : ℝ := ofLp t ⬝ᵥ M.SigmaY *ᵥ ofLp t
  have hvX_nonneg : 0 ≤ vX := by
    simpa [vX] using hSigmaX.dotProduct_mulVec_nonneg (ofLp t)
  have hvY_nonneg : 0 ≤ vY := by
    simpa [vY] using hSigmaY.dotProduct_mulVec_nonneg (ofLp t)
  let A : ℕ → M.Ω → ℝ := fun k ω ↦
    inner ℝ (toLp 2 fun a : Fin (M.J - 1) ↦
      Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1))) t
  let Yproj : ℕ → M.Ω → ℝ := fun k ω ↦
    inner ℝ (toLp 2 fun a : Fin (M.J - 1) ↦
      Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1))) t
  let c : ℕ → ℝ := fun k ↦ -Real.sqrt ((M.nX k : ℝ) / (M.nY k : ℝ))
  let B : ℕ → M.Ω → ℝ := fun k ω ↦ c k * Yproj k ω
  have hA_meas : ∀ k, Measurable (A k) := fun k ↦ by
    dsimp only [A]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ?_
    exact measurable_const.mul ((M.hFhatX_meas k (a.1 + 1)).sub measurable_const)
  have hYproj_meas : ∀ k, Measurable (Yproj k) := fun k ↦ by
    dsimp only [Yproj]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.measurable_sum _ fun a _ ↦ measurable_const.mul ?_
    exact measurable_const.mul ((M.hFhatY_meas k (a.1 + 1)).sub measurable_const)
  have hB_meas : ∀ k, Measurable (B k) := fun k ↦ measurable_const.mul (hYproj_meas k)
  have hindep_AB : ∀ k, IndepFun (A k) (B k) M.P := by
    intro k
    let fA : (Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ) → ℝ := fun p ↦
      ∑ a : Fin (M.J - 1), ofLp t a * (Real.sqrt (M.nX k) * (p.1 a - M.FX (a.1 + 1)))
    let fB : (Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ) → ℝ := fun p ↦
      c k * ∑ a : Fin (M.J - 1), ofLp t a * (Real.sqrt (M.nY k) * (p.1 a - M.FY (a.1 + 1)))
    have hfA_meas : Measurable fA :=
      Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (measurable_const.mul
          (((measurable_pi_apply a).comp measurable_fst).sub measurable_const))
    have hfB_meas : Measurable fB :=
      measurable_const.mul (Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (measurable_const.mul
          (((measurable_pi_apply a).comp measurable_fst).sub measurable_const)))
    have hcomp := (M.hindep_XY k).comp hfA_meas hfB_meas
    have hEqA : fA ∘ (fun ω ↦ (fun a : Fin (M.J - 1) ↦ M.FhatX k (a.1 + 1) ω,
        fun a : Fin (M.J - 1) ↦ M.SigmahatX k ω a a)) = A k := by
      ext ω
      dsimp only [Function.comp_apply, fA, A]
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hEqB : fB ∘ (fun ω ↦ (fun a : Fin (M.J - 1) ↦ M.FhatY k (a.1 + 1) ω,
        fun a : Fin (M.J - 1) ↦ M.SigmahatY k ω a a)) = B k := by
      ext ω
      dsimp only [Function.comp_apply, fB, B, Yproj]
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rwa [hEqA, hEqB] at hcomp
  have hproj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (M.J - 1)) ↦ inner ℝ x t) :=
    continuous_id.inner continuous_const
  have hA_conv : TendstoInDistribution A atTop id (fun _ ↦ M.P) (gaussianReal 0 vX.toNNReal) :=
    tendstoInDistribution_of_hasLaw (E := EuclideanSpace ℝ (Fin (M.J - 1))) (F := ℝ)
      M.hnormX hproj_cont (inner_multivariateGaussian_hasLaw hSigmaX t)
  have hY_conv :
      TendstoInDistribution Yproj atTop id (fun _ ↦ M.P) (gaussianReal 0 vY.toNNReal) :=
    tendstoInDistribution_of_hasLaw (E := EuclideanSpace ℝ (Fin (M.J - 1))) (F := ℝ)
      M.hnormY hproj_cont (inner_multivariateGaussian_hasLaw hSigmaY t)
  have hc_tendsto : Tendsto c atTop (𝓝 (-Real.sqrt delta)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).neg
  have hB_conv :
      TendstoInDistribution B atTop id (fun _ ↦ M.P) (gaussianReal 0 (delta * vY).toNNReal) := by
    have hc_meas : TendstoInMeasure M.P (fun k (_ : M.Ω) ↦ c k) atTop (fun _ ↦ -Real.sqrt delta) :=
      tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (ae_of_all _ fun _ ↦ hc_tendsto)
    have hpair := hY_conv.continuous_comp_prodMk_of_tendstoInMeasure_const
      (continuous_snd.mul continuous_fst) hc_meas (fun _ ↦ aemeasurable_const)
    have hmap :
        (gaussianReal 0 vY.toNNReal).map (fun y : ℝ ↦ (-Real.sqrt delta) * y) =
          gaussianReal 0 (delta * vY).toNNReal := by
      rw [gaussianReal_map_const_mul (-Real.sqrt delta), mul_zero]
      congr 1
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hvY_nonneg,
        Real.coe_toNNReal _ (mul_nonneg hdelta hvY_nonneg), neg_sq, Real.sq_sqrt hdelta]
    refine ⟨hpair.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hmap' :
        (gaussianReal 0 vY.toNNReal).map
            (fun ω : ℝ ↦ (fun p : ℝ × ℝ ↦ p.2 * p.1) (id ω, -Real.sqrt delta)) =
          (gaussianReal 0 (delta * vY).toNNReal).map id := by
      rw [Measure.map_id, ← hmap]
      rfl
    have hpm :
        (⟨(gaussianReal 0 vY.toNNReal).map
            (fun ω : ℝ ↦ (fun p : ℝ × ℝ ↦ p.2 * p.1) (id ω, -Real.sqrt delta)),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal 0 (delta * vY).toNNReal).map id, inferInstance⟩ :=
      Subtype.ext hmap'
    exact hpm ▸ hpair.tendsto
  have hAB_conv :
      TendstoInDistribution (fun k ω ↦ A k ω + B k ω) atTop id (fun _ ↦ M.P)
        (gaussianReal 0 (ofLp t ⬝ᵥ Sigma *ᵥ ofLp t).toNNReal) := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun k ↦ ((hA_meas k).add (hB_meas k)).aemeasurable) aemeasurable_id fun s ↦ ?_
    simp_rw [Measure.map_id, charFun_map_add_of_indepFun (hA_meas _) (hB_meas _) (hindep_AB _)]
    have hlimA := hA_conv.tendsto_charFun s
    have hlimB := hB_conv.tendsto_charFun s
    simp only [Measure.map_id] at hlimA hlimB
    refine (hlimA.mul hlimB).trans_eq ?_
    rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have hquad_sigma :
        ofLp t ⬝ᵥ Sigma *ᵥ ofLp t = vX + delta * vY := by
      dsimp only [Sigma, vX, vY, dotProduct, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hv_sum_nonneg : 0 ≤ vX + delta * vY := add_nonneg hvX_nonneg (mul_nonneg hdelta hvY_nonneg)
    rw [hquad_sigma]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal _ hvX_nonneg, Real.coe_toNNReal _ (mul_nonneg hdelta hvY_nonneg),
      Real.coe_toNNReal _ hv_sum_nonneg, ofReal_add]
    ring_nf
  have hlaw_target := inner_multivariateGaussian_hasLaw hSigma t
  have hAB_target :
      TendstoInDistribution (fun k ω ↦ A k ω + B k ω) atTop
        (fun x : EuclideanSpace ℝ (Fin (M.J - 1)) ↦ inner ℝ (id x) t) (fun _ ↦ M.P)
        (multivariateGaussian 0 Sigma) := by
    refine ⟨hAB_conv.forall_aemeasurable, hproj_cont.aemeasurable, ?_⟩
    have hpm :
        (⟨(gaussianReal 0 (ofLp t ⬝ᵥ Sigma *ᵥ ofLp t).toNNReal).map id,
            inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(multivariateGaussian 0 Sigma).map (fun x ↦ inner ℝ x t), inferInstance⟩ :=
      Subtype.ext (Measure.map_id.trans hlaw_target.map_eq.symm)
    exact hpm ▸ hAB_conv.tendsto
  refine hAB_target.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [A, B, Yproj, c, empiricalOrdinalCdfDiff, ordinalCdfDiff]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hnY_pos : (0 : ℝ) < M.nY k := Nat.cast_pos.mpr (M.hnY_pos k)
  have hsqrt_ratio :
      Real.sqrt ((M.nX k : ℝ) / (M.nY k : ℝ)) * Real.sqrt (M.nY k : ℝ) =
        Real.sqrt (M.nX k : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hnY_pos)]
  calc
    ofLp t a * (Real.sqrt (M.nX k : ℝ) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1))) +
        -Real.sqrt ((M.nX k : ℝ) / (M.nY k : ℝ)) *
          (ofLp t a * (Real.sqrt (M.nY k : ℝ) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1))))
      = ofLp t a * (Real.sqrt (M.nX k : ℝ) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) -
          (Real.sqrt ((M.nX k : ℝ) / (M.nY k : ℝ)) * Real.sqrt (M.nY k : ℝ)) *
            (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1))) := by ring
    _ = ofLp t a * (Real.sqrt (M.nX k : ℝ) *
          ((M.FhatX k (a.1 + 1) ω - M.FhatY k (a.1 + 1) ω) -
            (M.FX (a.1 + 1) - M.FY (a.1 + 1)))) := by rw [hsqrt_ratio]; ring

end ThetaAsymptotics

/-! ### Sections 5.2.2–5.2.3: Intersection–Union Tests (non-SD1 and SC) -/

section IntersectionUnionTests

/-- **Casella & Berger (2002, Theorem 8.3.23)** size control for intersection–union tests (IUTs),
used in Sections 5.2.2 and 5.2.3: if a null hypothesis $H_0 = \bigcup_{i \in I} \Theta_i$ is
rejected when every component test $R_i$ rejects, and each component test has level $\alpha$ on
$\Theta_i$, then the intersection–union rejection region $\bigcap_{i \in I} R_i$ has level
$\alpha$ on $\bigcup_{i \in I} \Theta_i$. -/
theorem iut_size_control {Θ Ω : Type*} {ι : Type*} [MeasurableSpace Ω]
    (H : ι → Set Θ) (R : ι → Set Ω) (P : Θ → Measure Ω) (α : ℝ)
    (hlevel : ∀ i, ∀ θ ∈ H i, P θ (R i) ≤ ENNReal.ofReal α) :
    ∀ θ ∈ ⋃ i, H i, P θ (⋂ i, R i) ≤ ENNReal.ofReal α := by
  intro θ hθ
  rcases Set.mem_iUnion.mp hθ with ⟨i, hi⟩
  exact (measure_mono (Set.iInter_subset R i)).trans (hlevel i θ hi)

/-- **Section 5.2.2**: Intersection–union test size control for
$H_0 : X \not\preceq_{\mathrm{SD}_1} Y$. If each marginal test $R_j$ for
$H_{0j} : \theta_j > 0$ has level $\alpha$, then rejecting $H_0$ when all $R_j$
($1 \le j \le J - 1$) reject has size at most $\alpha$ on
$\{\boldsymbol{\theta} : X \not\preceq_{\mathrm{SD}_1} Y\}$. -/
theorem nonSD1_iut_size {Ω : Type*} [MeasurableSpace Ω]
    (J : ℕ) (R : ℕ → Set Ω) (P : (ℕ → ℝ) → Measure Ω) (α : ℝ)
    (hlevel : ∀ j, 1 ≤ j → j ≤ J - 1 →
      ∀ theta, 0 < theta j → P theta (R j) ≤ ENNReal.ofReal α) :
    ∀ theta, OrdinalNonSD1 J theta →
      P theta (⋂ j ∈ Finset.Icc 1 (J - 1), R j) ≤ ENNReal.ofReal α := by
  intro theta ⟨j, hj1, hjJ, hpos⟩
  have hsub : (⋂ i ∈ Finset.Icc 1 (J - 1), R i) ⊆ R j :=
    Set.biInter_subset_of_mem (Finset.mem_Icc.mpr ⟨hj1, hjJ⟩)
  exact (measure_mono hsub).trans (hlevel j hj1 hjJ theta hpos)

/-- Diagonal sign-flip matrix $\mathbf{D}$ of Section 5.2.3 with
entries $D_{aa} = 1$ for $a + 1 \le k$, $D_{aa} = -1$ for $a + 1 > k$, and $D_{ab} = 0$ for
$a \ne b$. -/
def scSignFlipMatrix (d k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun a : Fin d ↦ if a.1 + 1 ≤ k then 1 else -1

/-- Sign-flip characterization (Section 5.2.3): for
$\mathbf{D} = \mathrm{scSignFlipMatrix}(J - 1, k)$, $\boldsymbol{\theta} \in \Theta_k$
(`OrdinalSCAt J k theta`) holds if and only if $(\mathbf{D}\boldsymbol{\theta})_a < 0$ for every
coordinate $a \in \mathrm{Fin}(J - 1)$. -/
theorem scSignFlip_mulVec_neg_iff (J k : ℕ) (theta : ℕ → ℝ) :
    OrdinalSCAt J k theta ↔
      ∀ a : Fin (J - 1),
        (scSignFlipMatrix (J - 1) k *ᵥ fun b : Fin (J - 1) ↦ theta (b.1 + 1)) a < 0 := by
  constructor
  · intro h a
    simp only [scSignFlipMatrix, Matrix.mulVec_diagonal]
    have h1 := h (a.1 + 1) (by omega) (by omega)
    by_cases hak : a.1 + 1 ≤ k
    · rw [ite_eq_left] at h1 ⊢
      · linarith
      · exact hak
      · exact hak
    · rw [ite_eq_right] at h1 ⊢
      · linarith
      · exact hak
      · exact hak
  · intro h j hj1 hjJ
    let a : Fin (J - 1) := ⟨j - 1, by omega⟩
    have ha : a.1 + 1 = j := by simp [a]; omega
    have h1 := h a
    simp only [scSignFlipMatrix, Matrix.mulVec_diagonal, ha] at h1
    by_cases hjk : j ≤ k
    · rw [ite_eq_left] at h1 ⊢
      · linarith
      · exact hjk
      · exact hjk
    · rw [ite_eq_right] at h1 ⊢
      · linarith
      · exact hjk
      · exact hjk

/-- **Section 5.2.3**: Continuous mapping theorem applied to the
diagonal sign-flip matrix $\mathbf{D}$: from $\sqrt{n_X}(\hat{\boldsymbol{\theta}} -
\boldsymbol{\theta}) \xrightarrow{d} \mathrm{N}(\mathbf{0}, \mathbf{\Sigma})$, it follows that
$\sqrt{n_X}(\mathbf{D}\hat{\boldsymbol{\theta}} - \mathbf{D}\boldsymbol{\theta}) \xrightarrow{d}
\mathrm{N}(\mathbf{0}, \mathbf{D}\mathbf{\Sigma}\mathbf{D}')$. -/
theorem scSignFlip_thetaHat_tendstoInDistribution (M : OrdinalAsymptoticModel)
    (hSigmaX : M.SigmaX.PosSemidef) (hSigmaY : M.SigmaY.PosSemidef)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hratio : Tendsto (fun k ↦ (M.nX k : ℝ) / (M.nY k : ℝ)) atTop (𝓝 delta))
    (m : ℕ) :
    let D := scSignFlipMatrix (M.J - 1) m
    let Sigma := M.SigmaX + delta • M.SigmaY
    TendstoInDistribution
      (fun k ω ↦ toLp 2 fun a : Fin (M.J - 1) ↦
        Real.sqrt (M.nX k) *
          ((D *ᵥ fun b : Fin (M.J - 1) ↦
              empiricalOrdinalCdfDiff M.FhatX M.FhatY k (b.1 + 1) ω) a -
            (D *ᵥ fun b : Fin (M.J - 1) ↦ ordinalCdfDiff M.FX M.FY (b.1 + 1)) a))
      atTop (id : EuclideanSpace ℝ (Fin (M.J - 1)) → EuclideanSpace ℝ (Fin (M.J - 1)))
      (fun _ ↦ M.P)
      (multivariateGaussian 0 (D * Sigma * Dᵀ)) := by
  intro D Sigma
  have hSigma : Sigma.PosSemidef := hSigmaX.add (hSigmaY.smul hdelta)
  have hDSigmaD : (D * Sigma * Dᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma.mul_mul_conjTranspose_same D
  have hbase := thetaHat_tendstoInDistribution M hSigmaX hSigmaY delta hdelta hratio
  let L : EuclideanSpace ℝ (Fin (M.J - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (M.J - 1)) :=
    { toFun := fun x ↦ toLp 2 (D *ᵥ ofLp x)
      map_add' := fun x y ↦ by
        ext a
        simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by
        ext a
        simp [Matrix.mulVec_smul] }
  have hL_cont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hL_conv := hbase.continuous_comp hL_cont
  have hmap_eq :
      (multivariateGaussian 0 Sigma).map L = multivariateGaussian 0 (D * Sigma * Dᵀ) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hD_symm : Dᵀ = D := by
      ext a b
      dsimp only [D, scSignFlipMatrix, Matrix.transpose_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right, ite_eq_right]
        · exact hab
        · exact Ne.symm hab
    let t' : EuclideanSpace ℝ (Fin (M.J - 1)) := toLp 2 (D *ᵥ ofLp t)
    have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin (M.J - 1)), inner ℝ (L x) t = inner ℝ x t' := by
      intro x
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, t']
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hentry : D a b = D b a := by
        have := congr_fun (congr_fun hD_symm b) a
        simpa [Matrix.transpose_apply] using this
      rw [hentry]
      ring
    have hchar_left :
        charFun ((multivariateGaussian 0 Sigma).map L) t =
          charFun ((multivariateGaussian 0 Sigma).map (fun x ↦ inner ℝ x t')) 1 := by
      rw [charFun_apply, charFun_apply_real,
        integral_map hL_cont.aemeasurable (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [hinner_eq x]
    have hchar_right :
        charFun (multivariateGaussian 0 (D * Sigma * Dᵀ)) t =
          charFun ((multivariateGaussian 0 (D * Sigma * Dᵀ)).map (fun x ↦ inner ℝ x t)) 1 := by
      rw [charFun_apply, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp
    rw [hchar_left, hchar_right,
      (inner_multivariateGaussian_hasLaw hSigma t').map_eq,
      (inner_multivariateGaussian_hasLaw hDSigmaD t).map_eq,
      charFun_gaussianReal, charFun_gaussianReal]
    have hquad_eq :
        ofLp t' ⬝ᵥ Sigma *ᵥ ofLp t' = ofLp t ⬝ᵥ (D * Sigma * Dᵀ) *ᵥ ofLp t := by
      dsimp only [t']
      symm
      rw [hD_symm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD_symm]
    have hnn2 : 0 ≤ ofLp t ⬝ᵥ (D * Sigma * Dᵀ) *ᵥ ofLp t := by
      simpa using hDSigmaD.dotProduct_mulVec_nonneg (ofLp t)
    simp only [ofReal_zero, mul_zero, Real.coe_toNNReal _ hnn2, hquad_eq]
  have hL_conv' :
      TendstoInDistribution
        (fun k ω ↦ L (toLp 2 fun a : Fin (M.J - 1) ↦
          Real.sqrt (M.nX k) *
            (empiricalOrdinalCdfDiff M.FhatX M.FhatY k (a.1 + 1) ω -
              ordinalCdfDiff M.FX M.FY (a.1 + 1))))
        atTop (id : EuclideanSpace ℝ (Fin (M.J - 1)) → EuclideanSpace ℝ (Fin (M.J - 1)))
        (fun _ ↦ M.P)
        (multivariateGaussian 0 (D * Sigma * Dᵀ)) :=
    tendstoInDistribution_of_hasLaw hbase hL_cont ⟨hL_cont.aemeasurable, hmap_eq⟩
  refine hL_conv'.congr (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  ext a
  simp only [Matrix.mulVec, dotProduct]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Section 5.2.3**: Two-step intersection–union
test size control for $H_0 : X \ \mathrm{SC}\ Y$. If for each candidate crossing index
$k \in \{1, \dots, J - 2\}$, the test $R_k$ for $H_{0k} : \boldsymbol{\theta} \in \Theta_k$ has
level $\alpha$, then rejecting $H_0$ if and only if all $R_k$ reject controls the size at
$\alpha$ on $\Theta_0 = \bigcup_{k=1}^{J-2} \Theta_k$. -/
theorem sc_iut_size {Ω : Type*} [MeasurableSpace Ω]
    (J : ℕ) (R : ℕ → Set Ω) (P : (ℕ → ℝ) → Measure Ω) (α : ℝ)
    (hlevel : ∀ k, 1 ≤ k → k ≤ J - 2 →
      ∀ theta, OrdinalSCAt J k theta → P theta (R k) ≤ ENNReal.ofReal α) :
    ∀ theta, OrdinalSC J theta →
      P theta (⋂ k ∈ Finset.Icc 1 (J - 2), R k) ≤ ENNReal.ofReal α := by
  intro theta ⟨k, hk1, hk2, hsc⟩
  have hsub : (⋂ i ∈ Finset.Icc 1 (J - 2), R i) ⊆ R k :=
    Set.biInter_subset_of_mem (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  exact (measure_mono hsub).trans (hlevel k hk1 hk2 theta hsc)

end IntersectionUnionTests

/-! ### Section 5.3: Parameter-Space Convexity and Non-Convexity Geometry -/

section ParameterSpaceGeometry

/-- **Section 5.3**: The ordinal SD1 parameter set
$\Theta_{\mathrm{SD}_1} = \{\boldsymbol{\theta} : \theta_j \le 0 \text{ for } j = 1, \dots, J - 1\}$
is convex in $\mathbb{R}^{J - 1}$. -/
theorem convex_ordinalSD1Set (J : ℕ) :
    Convex ℝ {theta : Fin (J - 1) → ℝ | ∀ a : Fin (J - 1), theta a ≤ 0} := by
  intro theta₁ h₁ theta₂ h₂ u v hu hv huv a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [h₁ a, h₂ a]

/-- **Section 5.3**: For $J \ge 3$, the non-SD1 parameter set
$\Theta_{\mathit{non}\mathrm{SD}_1} = \{\boldsymbol{\theta} : \exists j,\ \theta_j > 0\}$ is
**not** convex: $(1, -2, 0, \dots)$ and $(-2, 1, 0, \dots)$ both belong to
$\Theta_{\mathit{non}\mathrm{SD}_1}$, whereas their midpoint $(-1/2, -1/2, 0, \dots)$ lies in
$\Theta_{\mathrm{SD}_1}$. -/
theorem not_convex_ordinalNonSD1Set (J : ℕ) (hJ : 3 ≤ J) :
    ¬ Convex ℝ {theta : Fin (J - 1) → ℝ | ∃ a : Fin (J - 1), 0 < theta a} := by
  intro hconv
  let a₀ : Fin (J - 1) := ⟨0, by omega⟩
  let a₁ : Fin (J - 1) := ⟨1, by omega⟩
  let theta₁ : Fin (J - 1) → ℝ := fun a ↦ if a = a₀ then 1 else if a = a₁ then -2 else 0
  let theta₂ : Fin (J - 1) → ℝ := fun a ↦ if a = a₀ then -2 else if a = a₁ then 1 else 0
  have h1 : theta₁ ∈ {theta : Fin (J - 1) → ℝ | ∃ a : Fin (J - 1), 0 < theta a} :=
    ⟨a₀, by simp [theta₁]⟩
  have h2 : theta₂ ∈ {theta : Fin (J - 1) → ℝ | ∃ a : Fin (J - 1), 0 < theta a} :=
    ⟨a₁, by
      have hne : a₁ ≠ a₀ := by simp [Fin.ext_iff, a₀, a₁]
      simp [theta₂, hne]⟩
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rcases hmid with ⟨a, ha⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta₁, theta₂] at ha
  split_ifs at ha with h_a0 h_a1 <;> linarith

/-- **Section 5.3**: For $J \ge 3$, the ordinal single-crossing set
$\Theta_{\mathrm{SC}} = \bigcup_{k=1}^{J-2} \Theta_k$ is contained in the open half-space
$\{\boldsymbol{\theta} : \theta_1 < 0\}$. -/
theorem ordinalSCSet_subset_halfspace (J : ℕ) (hJ : 3 ≤ J) :
    {theta : Fin (J - 1) → ℝ |
      OrdinalSC J (fun j ↦ if hj : 1 ≤ j ∧ j ≤ J - 1 then theta ⟨j - 1, by omega⟩ else 0)} ⊆
    {theta : Fin (J - 1) → ℝ | theta ⟨0, by omega⟩ < 0} := by
  intro theta ⟨k, hk1, hk2, hsc⟩
  rw [ordinalSCAt_iff] at hsc
  have h1 := hsc.1 1 le_rfl hk1 (by omega)
  rw [dite_eq_left] at h1
  · exact h1
  · exact ⟨le_rfl, by omega⟩

/-- **Section 5.3**: For $J \ge 4$, the ordinal single-crossing set
$\Theta_{\mathrm{SC}}$ is **not** convex: $(-1, 1, 1, \dots) \in \Theta_1$ and
$(-1, -1, 1, \dots) \in \Theta_2$ both lie in $\Theta_{\mathrm{SC}}$, whereas their midpoint
$(-1, 0, 1, \dots)$ has zero second coordinate and therefore lies outside $\Theta_{\mathrm{SC}}$. -/
theorem not_convex_ordinalSCSet (J : ℕ) (hJ : 4 ≤ J) :
    ¬ Convex ℝ {theta : Fin (J - 1) → ℝ |
      OrdinalSC J (fun j ↦ if hj : 1 ≤ j ∧ j ≤ J - 1 then theta ⟨j - 1, by omega⟩ else 0)} := by
  intro hconv
  let theta₁ : Fin (J - 1) → ℝ := fun a ↦ if a.1 = 0 then -1 else 1
  let theta₂ : Fin (J - 1) → ℝ := fun a ↦ if a.1 ≤ 1 then -1 else 1
  have h1 : OrdinalSC J
      (fun j ↦ if hj : 1 ≤ j ∧ j ≤ J - 1 then theta₁ ⟨j - 1, by omega⟩ else 0) := by
    refine ⟨1, le_rfl, by omega, (ordinalSCAt_iff _ _ _).mpr
      ⟨fun j hj1 hjk hjJ ↦ ?_, fun j hkj hjJ ↦ ?_⟩⟩
    · rw [dite_eq_left]
      · have hj_eq : j = 1 := by omega
        simp [theta₁, hj_eq]
      · exact ⟨hj1, hjJ⟩
    · rw [dite_eq_left]
      · simp only [theta₁]
        rw [ite_eq_right]
        · norm_num
        · omega
      · exact ⟨by omega, hjJ⟩
  have h2 : OrdinalSC J
      (fun j ↦ if hj : 1 ≤ j ∧ j ≤ J - 1 then theta₂ ⟨j - 1, by omega⟩ else 0) := by
    refine ⟨2, by omega, by omega, (ordinalSCAt_iff _ _ _).mpr
      ⟨fun j hj1 hjk hjJ ↦ ?_, fun j hkj hjJ ↦ ?_⟩⟩
    · rw [dite_eq_left]
      · simp only [theta₂]
        rw [ite_eq_left]
        · norm_num
        · omega
      · exact ⟨hj1, hjJ⟩
    · rw [dite_eq_left]
      · simp only [theta₂]
        rw [ite_eq_right]
        · norm_num
        · omega
      · exact ⟨by omega, hjJ⟩
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rcases hmid with ⟨k, hk1, hk2, hsc⟩
  rw [ordinalSCAt_iff] at hsc
  by_cases h2k : 2 ≤ k
  · have hneg := hsc.1 2 (by omega) h2k (by omega)
    rw [dite_eq_left] at hneg
    · simp [theta₁, theta₂] at hneg
    · exact ⟨by omega, by omega⟩
  · have hpos := hsc.2 2 (by omega) (by omega)
    rw [dite_eq_left] at hpos
    · simp [theta₁, theta₂] at hpos
    · exact ⟨by omega, by omega⟩

end ParameterSpaceGeometry

end

end Papers.arxiv_2501_05338
