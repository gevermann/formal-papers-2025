module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Duan, Dongmei Chen, "Cosine-Similarity
   Methods for Efficient Training and Sampling in High-Dimensional Latent Spaces",
   arXiv:2512.00684 (v1), https://arxiv.org/abs/2512.00684v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.FokkerPlanck
public import Papers.arxiv_2512_00684.Interpolants

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Reverse-Time SDE Drift, Fokker–Planck Bridge, and Gaussian Witnesses

Formalization of the reverse-time SDE drift and Fokker–Planck equivalence (Section 3, Eq. (5)),
the reverse-time Euler–Maruyama step (Appendix C), the linear schedule properties (Appendix B
Table 2), and the Gaussian score-velocity witnesses (Section 3, Eq. (7)) of Xu Duan and Dongmei
Chen, *Cosine-Similarity Methods for Efficient Training and Sampling in High-Dimensional Latent
Spaces* (`arXiv:2512.00684v1`).

## Main declarations

- `reverseSDEDrift`, `reverseSDEDrift_def`, `probFlowVelocity_eq_reverseSDEDrift`,
  `fokkerPlanck_and_reverseSDEDrift_of_forwardSDE`,
  `fokkerPlanck_and_reverseSDEDrift_bmGaussian2D`, `reverseEulerMaruyamaStep`,
  `reverseEulerMaruyamaStep_def`: reverse-time SDE drift
  $\mathbf{v}(\mathbf{x}, t) - \frac{1}{2} w_t \mathbf{s}(\mathbf{x}, t)$ (Eq. (5)),
  Fokker–Planck continuity equivalence via
  `InformationTheory.fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity`, a 2D Brownian motion
  non-vacuity witness on `InformationTheory.bmGaussian2D`, and the Euler–Maruyama discretization
  step (Appendix C).
- `linearAlpha_strictAnti`, `linearSigma_strictMono`, `linearAlpha_zero`, `linearAlpha_one`,
  `linearSigma_zero`, `linearSigma_one`, `interpolantState_linear_zero`,
  `interpolantState_linear_one`, `densityScore_gaussian_half_eq_condScore`,
  `eq7_sign_counterexample_indep_gaussian`: Appendix B Table 2 linear schedule properties,
  exact density score comparison at $t = 1/2$, and a non-degenerate independent-Gaussian
  counterexample on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` to the literal Eq. (7)
  denominator sign.

## Source correspondence

- `main.tex` Section 3, Eq. (5): `reverseSDEDrift`, `probFlowVelocity_eq_reverseSDEDrift`,
  `fokkerPlanck_and_reverseSDEDrift_of_forwardSDE`,
  `fokkerPlanck_and_reverseSDEDrift_bmGaussian2D`.
- `main.tex` Appendix C: `reverseEulerMaruyamaStep`.
- `main.tex` Appendix B Table 2: `linearAlpha_strictAnti`, `linearSigma_strictMono`,
  `linearAlpha_zero`, `linearAlpha_one`, `linearSigma_zero`, `linearSigma_one`,
  `interpolantState_linear_zero`, `interpolantState_linear_one`.
- `main.tex` Section 3, Eq. (7): `densityScore_gaussian_half_eq_condScore`,
  `eq7_sign_counterexample_indep_gaussian`.

## Formalization notes

In `main.tex` (`arXiv:2512.00684v1`, Section 3, Eq. (7)), the denominator of the score–velocity
formula is written $\alpha_t \dot{\sigma}_t - \dot{\alpha}_t \sigma_t$, which carries the
opposite sign to the identity implied by Eqs. (1), (3), and (6) (the true denominator is
$\dot{\alpha}_t \sigma_t - \alpha_t \dot{\sigma}_t$); see `densityScore_gaussian_half_eq_condScore`
and `eq7_sign_counterexample_indep_gaussian`.
-/

@[expose] public section

namespace Papers.arxiv_2512_00684

open MeasureTheory ProbabilityTheory Filter Set PaperLib

/-! ### Part 3: Reverse-Time SDE Drift, Fokker–Planck Bridge, and Euler–Maruyama Step (Eq. (5)) -/

section ReverseTimeSDE

variable {E : Type*}

/-- Reverse-time SDE drift field `v x t - (1 / 2 : ℝ) • (w t • s x t)` (Eq. (5)). -/
noncomputable def reverseSDEDrift [AddCommGroup E] [Module ℝ E]
    (w : ℝ → ℝ) (v s : E → ℝ → E) (x : E) (t : ℝ) : E :=
  v x t - (1 / 2 : ℝ) • (w t • s x t)

/-- Unfolding lemma for `reverseSDEDrift`. -/
theorem reverseSDEDrift_def [AddCommGroup E] [Module ℝ E]
    (w : ℝ → ℝ) (v s : E → ℝ → E) (x : E) (t : ℝ) :
    reverseSDEDrift w v s x t = v x t - (1 / 2 : ℝ) • (w t • s x t) :=
  rfl

/-- For isotropic diffusion `G _ τ = Real.sqrt (w τ) • ContinuousLinearMap.id ℝ E` with `0 ≤ w t`,
`InformationTheory.probFlowVelocity` specializes directly to `reverseSDEDrift w v s x t`. -/
theorem probFlowVelocity_eq_reverseSDEDrift
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : ℝ → ℝ) (v s : E → ℝ → E) (x : E) {t : ℝ} (hw : 0 ≤ w t) :
    InformationTheory.probFlowVelocity v
      (fun _ τ => Real.sqrt (w τ) • ContinuousLinearMap.id ℝ E) s x t =
      reverseSDEDrift w v s x t := by
  rw [InformationTheory.probFlowVelocity_def, reverseSDEDrift_def]
  congr 2
  have hadj : ContinuousLinearMap.adjoint (Real.sqrt (w t) • ContinuousLinearMap.id ℝ E) =
      Real.sqrt (w t) • ContinuousLinearMap.id ℝ E := by
    ext y
    refine ext_inner_right ℝ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right]
  rw [hadj]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, Real.mul_self_sqrt hw]

/-- Bridge between a forward SDE with drift `f` and isotropic diffusion
`G _ τ = Real.sqrt (w τ) • ContinuousLinearMap.id ℝ E` (`0 ≤ w t`), the Fokker–Planck continuity
equation `fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity` with probability flow velocity
`v y τ = f y τ - (1 / 2 : ℝ) • (w τ • s y τ)`, and the reverse-time SDE drift
`f x t - w t • s x t = reverseSDEDrift w v s x t`. -/
theorem fokkerPlanck_and_reverseSDEDrift_of_forwardSDE
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (f : E → ℝ → E) (w : ℝ → ℝ) (p : E → ℝ → ℝ) (x : E) {t : ℝ}
    (hw : 0 ≤ w t) (hp_pos : 0 < p x t)
    (hp : ContDiffAt ℝ 2 (fun y => p y t) x)
    (hf : DifferentiableAt ℝ (fun y => f y t) x) :
    let G : E → ℝ → (E →L[ℝ] E) := fun _ τ => Real.sqrt (w τ) • ContinuousLinearMap.id ℝ E
    let s : E → ℝ → E := fun y τ => InformationTheory.densityScore (fun z => p z τ) y
    let v : E → ℝ → E := fun y τ => f y τ - (1 / 2 : ℝ) • (w τ • s y τ)
    InformationTheory.fokkerPlanckRhs f G p x t =
      -InformationTheory.divVec (fun y => p y t • v y t) x ∧
    f x t - w t • s x t = reverseSDEDrift w v s x t := by
  intro G s v
  have hfp := InformationTheory.fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity
    (f := f) (G := G) (p := p) hp_pos hp contDiffAt_const hf
  have hpf_eq :
      (fun y => p y t • InformationTheory.probFlowVelocity
        (InformationTheory.driftCorrected f G) G s y t) =
      fun y => p y t • v y t := by
    funext y
    congr 1
    have hdc : InformationTheory.driftCorrected f G = f :=
      funext₂ fun z τ => InformationTheory.driftCorrected_const_diffusion f _ z τ
    rw [hdc, probFlowVelocity_eq_reverseSDEDrift w f s y hw, reverseSDEDrift_def]
  rw [hpf_eq] at hfp
  refine ⟨hfp, ?_⟩
  rw [reverseSDEDrift_def]
  change f x t - w t • s x t =
    (f x t - (1 / 2 : ℝ) • (w t • s x t)) - (1 / 2 : ℝ) • (w t • s x t)
  module

/-- Non-vacuity witness instantiating `fokkerPlanck_and_reverseSDEDrift_of_forwardSDE` on
2D standard Brownian motion `InformationTheory.bmGaussian2D` (`f = 0`, `w = 1`) for `t > -1`,
recovering the Fokker–Planck continuity identity, the reverse-time SDE drift identity, the time
derivative of `bmGaussian2D`, and the closed-form score and reverse drift fields. -/
theorem fokkerPlanck_and_reverseSDEDrift_bmGaussian2D
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : -1 < t) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let f : E2 → ℝ → E2 := fun _ _ => 0
    let w : ℝ → ℝ := fun _ => 1
    let G : E2 → ℝ → (E2 →L[ℝ] E2) :=
      fun _ τ => Real.sqrt (w τ) • ContinuousLinearMap.id ℝ E2
    let s : E2 → ℝ → E2 := fun y τ =>
      InformationTheory.densityScore (fun z => InformationTheory.bmGaussian2D z τ) y
    let v : E2 → ℝ → E2 := fun y τ => f y τ - (1 / 2 : ℝ) • (w τ • s y τ)
    InformationTheory.fokkerPlanckRhs f G InformationTheory.bmGaussian2D x t =
      -InformationTheory.divVec (fun y => InformationTheory.bmGaussian2D y t • v y t) x ∧
    f x t - w t • s x t = reverseSDEDrift w v s x t ∧
    HasDerivAt (fun τ => InformationTheory.bmGaussian2D x τ)
      (-InformationTheory.divVec (fun y => InformationTheory.bmGaussian2D y t • v y t) x) t ∧
    s x t = -((1 + t)⁻¹ • x) ∧
    reverseSDEDrift w v s x t = (1 + t)⁻¹ • x := by
  intro E2 f w G s v
  have hp_cd : ContDiffAt ℝ 2 (fun y : E2 => InformationTheory.bmGaussian2D y t) x := by
    have hfn : (fun y : E2 => InformationTheory.bmGaussian2D y t) =
        fun y => (2 * Real.pi * (1 + t))⁻¹ * Real.exp (-‖y‖ ^ 2 / (2 * (1 + t))) :=
      funext fun y => InformationTheory.bmGaussian2D_def y t
    rw [hfn]
    exact contDiffAt_const.mul
      (Real.contDiff_exp.contDiffAt.comp x
        ((contDiff_norm_sq ℝ).contDiffAt.neg.div_const (2 * (1 + t))))
  obtain ⟨hfp_eq, hdrift_eq⟩ := fokkerPlanck_and_reverseSDEDrift_of_forwardSDE
    f w InformationTheory.bmGaussian2D x zero_le_one
    (InformationTheory.bmGaussian2D_pos ht x) hp_cd (differentiableAt_const (0 : E2))
  have hG_eq : G = fun _ _ => ContinuousLinearMap.id ℝ E2 := by
    funext _ _
    simp [G, w]
  have hbm := InformationTheory.bmGaussian2D_solves_fokkerPlanck ht x
  rw [← hG_eq, hfp_eq] at hbm
  have hs_eq : s x t = -((1 + t)⁻¹ • x) :=
    InformationTheory.densityScore_bmGaussian2D ht x
  refine ⟨hfp_eq, hdrift_eq, hbm, hs_eq, ?_⟩
  rw [← hdrift_eq]
  change f x t - w t • s x t = (1 + t)⁻¹ • x
  rw [hs_eq]
  dsimp only [f, w]
  simp

/-- Reverse-time Euler–Maruyama discretization step (Appendix C) with backward step size `h` and
standard Gaussian increment `z`. -/
noncomputable def reverseEulerMaruyamaStep [AddCommGroup E] [Module ℝ E]
    (w : ℝ → ℝ) (v s : E → ℝ → E) (x z : E) (t h : ℝ) : E :=
  x - h • reverseSDEDrift w v s x t + Real.sqrt (w t * h) • z

/-- Unfolding lemma for `reverseEulerMaruyamaStep`. -/
theorem reverseEulerMaruyamaStep_def [AddCommGroup E] [Module ℝ E]
    (w : ℝ → ℝ) (v s : E → ℝ → E) (x z : E) (t h : ℝ) :
    reverseEulerMaruyamaStep w v s x z t h =
      x - h • reverseSDEDrift w v s x t + Real.sqrt (w t * h) • z :=
  rfl

end ReverseTimeSDE

/-! ### Part 4: Appendix B Linear Schedule and Independent-Gaussian Eq. (7) Witnesses -/

section LinearScheduleAndGaussianWitnesses

/-- The Appendix B Table 2 schedule `linearAlpha t = 1 - t` is strictly decreasing. -/
theorem linearAlpha_strictAnti : StrictAnti linearAlpha := by
  intro a b hab
  rw [linearAlpha_def, linearAlpha_def]
  linarith

/-- The Appendix B Table 2 schedule `linearSigma t = t` is strictly increasing. -/
theorem linearSigma_strictMono : StrictMono linearSigma := by
  intro a b hab
  rw [linearSigma_def, linearSigma_def]
  exact hab

/-- Boundary value `linearAlpha 0 = 1`. -/
@[simp]
theorem linearAlpha_zero : linearAlpha 0 = 1 := by
  rw [linearAlpha_def]
  norm_num

/-- Boundary value `linearAlpha 1 = 0`. -/
@[simp]
theorem linearAlpha_one : linearAlpha 1 = 0 := by
  rw [linearAlpha_def]
  norm_num

/-- Boundary value `linearSigma 0 = 0`. -/
@[simp]
theorem linearSigma_zero : linearSigma 0 = 0 := by
  rw [linearSigma_def]

/-- Boundary value `linearSigma 1 = 1`. -/
@[simp]
theorem linearSigma_one : linearSigma 1 = 1 := by
  rw [linearSigma_def]

/-- At `t = 0`, the linear stochastic interpolant reduces to the data sample `xStar`. -/
@[simp]
theorem interpolantState_linear_zero {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (xStar eps : Ω → E) :
    interpolantState linearAlpha linearSigma xStar eps 0 = xStar := by
  funext ω
  simp [interpolantState_def]

/-- At `t = 1`, the linear stochastic interpolant reduces to the noise sample `eps`. -/
@[simp]
theorem interpolantState_linear_one {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (xStar eps : Ω → E) :
    interpolantState linearAlpha linearSigma xStar eps 1 = eps := by
  funext ω
  simp [interpolantState_def]

/-- On `E₂ = EuclideanSpace ℝ (Fin 2)`, the marginal density
`pHalf y = (2 / Real.pi) * Real.exp (-2 * ‖y‖ ^ 2)` of `x_{1/2}` has gradient log-density
`InformationTheory.densityScore pHalf x = (-4 : ℝ) • x`, agreeing almost everywhere with
`condScore` at `t = 1/2` (`xStar = 0, eps = id`), whereas `scoreFromVelocityPaper` gives
`(+4 : ℝ) • x`. -/
theorem densityScore_gaussian_half_eq_condScore :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let P : Measure E2 := stdGaussian E2
    let pHalf : E2 → ℝ := fun y => (2 / Real.pi) * Real.exp (-2 * ‖y‖ ^ 2)
    (∀ x : E2, InformationTheory.densityScore pHalf x = (-4 : ℝ) • x) ∧
    (condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) =ᵐ[P] fun x =>
        InformationTheory.densityScore pHalf
          (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)) ∧
    ((fun x => scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
      (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
      (1 / 2)) =ᵐ[P] fun x =>
        (4 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x) := by
  intro E2 P pHalf
  have hc : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have hds : ∀ x : E2, InformationTheory.densityScore pHalf x = (-4 : ℝ) • x := by
    intro x
    have hprof := InformationTheory.densityScore_gaussian_profile (E := E2) hc (a := 4) 0 x
    have hfn : (fun y : E2 => (2 / Real.pi) * Real.exp (-4 / 2 * ‖y - 0‖ ^ 2)) = pHalf := by
      funext y
      simp only [sub_zero, pHalf]
      norm_num
    rw [hfn] at hprof
    simpa [sub_zero, neg_smul] using hprof
  obtain ⟨_, hscore_ae2, _, hpaper_ae2, _, _⟩ := eq7_sign_counterexample
  refine ⟨hds, ?_, hpaper_ae2⟩
  filter_upwards [hscore_ae2] with x hx
  rw [hx, hds]

/-- Non-degenerate independent-Gaussian counterexample on `E₂ × E₂` under
`P = (stdGaussian E₂).prod (stdGaussian E₂)` with `xStar = Prod.fst` and `eps = Prod.snd`
(both non-degenerate `stdGaussian E₂`, independent): at `t = 1/2`, `condScore` equals
`(-2 : ℝ) • x_{1/2}` almost everywhere whereas `scoreFromVelocityPaper` equals
`(+2 : ℝ) • x_{1/2}` almost everywhere and disagrees almost everywhere. -/
theorem eq7_sign_counterexample_indep_gaussian :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let P : Measure (E2 × E2) := (stdGaussian E2).prod (stdGaussian E2)
    let xStar : E2 × E2 → E2 := Prod.fst
    let eps : E2 × E2 → E2 := Prod.snd
    let xt := interpolantState linearAlpha linearSigma xStar eps (1 / 2)
    HasLaw xStar (stdGaussian E2) P ∧
    HasLaw eps (stdGaussian E2) P ∧
    IndepFun xStar eps P ∧
    (condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
      P linearSigma eps (1 / 2) =ᵐ[P] fun ω => (-2 : ℝ) • xt ω) ∧
    ((fun ω => scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
        P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2)) =ᵐ[P]
        fun ω => (2 : ℝ) • xt ω) ∧
    (∀ᵐ ω ∂P,
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
          P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2) ≠
      condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
        P linearSigma eps (1 / 2) ω) ∧
    ¬ ((fun ω => scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
        P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2)) =ᵐ[P]
      condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
        P linearSigma eps (1 / 2)) := by
  intro E2 P xStar eps xt
  have hx_law : HasLaw xStar (stdGaussian E2) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, xStar, Measure.map_fst_prod]⟩
  have he_law : HasLaw eps (stdGaussian E2) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, eps, Measure.map_snd_prod]⟩
  have hindep : IndepFun xStar eps P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    rw [hx_law.map_eq, he_law.map_eq]
    exact Measure.map_id
  have hx_int : Integrable xStar P := hx_law.integrable IsGaussian.integrable_id
  have he_int : Integrable eps P := he_law.integrable IsGaussian.integrable_id
  have hm_le : interpolantSigma linearAlpha linearSigma xStar eps (1 / 2) ≤
      (inferInstance : MeasurableSpace (E2 × E2)) :=
    interpolantSigma_le linearAlpha linearSigma
      measurable_fst.stronglyMeasurable measurable_snd.stronglyMeasurable (1 / 2)
  have hxt_swap : xt ∘ Prod.swap = xt := by
    funext ⟨u, v⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk, xt, interpolantState_def,
      linearAlpha_def, linearSigma_def, xStar, eps]
    norm_num
    exact add_comm ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • u)
  have hxt_sum : ∀ ω : E2 × E2, xStar ω + eps ω = (2 : ℝ) • xt ω := by
    intro ω
    simp only [xt, interpolantState_def, linearAlpha_def, linearSigma_def, xStar, eps]
    module
  have he_ce : P[eps | interpolantSigma linearAlpha linearSigma xStar eps (1 / 2)] =ᵐ[P] xt := by
    have hxt_sm :
        StronglyMeasurable[interpolantSigma linearAlpha linearSigma xStar eps (1 / 2)] xt :=
      (comap_measurable xt).stronglyMeasurable
    have hxt_int : Integrable xt P :=
      integrable_interpolantState linearAlpha linearSigma hx_int he_int (1 / 2)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le he_int
      (fun s _ _ => hxt_int.integrableOn) ?_ hxt_sm.aestronglyMeasurable).symm
    intro s hs _
    obtain ⟨B, _, rfl⟩ := hs
    have hswap_pre : Prod.swap ⁻¹' (xt ⁻¹' B) = xt ⁻¹' B := by
      rw [← Set.preimage_comp, hxt_swap]
    have hswap_eq : ∫ ω in xt ⁻¹' B, eps ω ∂P = ∫ ω in xt ⁻¹' B, xStar ω ∂P := by
      have hmp : MeasurePreserving Prod.swap P P := Measure.measurePreserving_swap
      calc ∫ ω in xt ⁻¹' B, eps ω ∂P
          = ∫ ω in Prod.swap ⁻¹' (xt ⁻¹' B), eps (Prod.swap ω) ∂P :=
            (hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding eps
              (xt ⁻¹' B)).symm
        _ = ∫ ω in xt ⁻¹' B, xStar ω ∂P := by
            rw [hswap_pre]
            rfl
    have hsum_int :
        ∫ ω in xt ⁻¹' B, xStar ω ∂P + ∫ ω in xt ⁻¹' B, eps ω ∂P =
          (2 : ℝ) • ∫ ω in xt ⁻¹' B, xt ω ∂P := by
      rw [← integral_add hx_int.integrableOn he_int.integrableOn]
      simp_rw [hxt_sum, integral_smul]
    have htwo : (2 : ℝ) • ∫ ω in xt ⁻¹' B, eps ω ∂P = (2 : ℝ) • ∫ ω in xt ⁻¹' B, xt ω ∂P := by
      calc (2 : ℝ) • ∫ ω in xt ⁻¹' B, eps ω ∂P
          = ∫ ω in xt ⁻¹' B, eps ω ∂P + ∫ ω in xt ⁻¹' B, eps ω ∂P := two_smul _ _
        _ = ∫ ω in xt ⁻¹' B, xStar ω ∂P + ∫ ω in xt ⁻¹' B, eps ω ∂P := by rw [hswap_eq]
        _ = (2 : ℝ) • ∫ ω in xt ⁻¹' B, xt ω ∂P := hsum_int
    change ∫ ω in xt ⁻¹' B, xt ω ∂P = ∫ ω in xt ⁻¹' B, eps ω ∂P
    exact (smul_right_injective E2 (by norm_num : (2 : ℝ) ≠ 0) htwo).symm
  have hscore_ae : condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
      P linearSigma eps (1 / 2) =ᵐ[P] fun ω => (-2 : ℝ) • xt ω := by
    filter_upwards [he_ce] with ω hω
    rw [condScore_def, hω]
    simp only [linearSigma_def, neg_smul]
    norm_num
  have hσ_ne : linearSigma (1 / 2) ≠ 0 := by rw [linearSigma_def]; norm_num
  have hrep : condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
      P linearSigma eps (1 / 2) =ᵐ[P] fun ω =>
      scoreFromVelocityRepaired linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
          P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2) :=
    condScore_ae_eq_scoreFromVelocityRepaired linearAlpha linearSigma linearAlphaDot
      linearSigmaDot hm_le hσ_ne (by rw [linear_wronskian]; norm_num) hx_int he_int
  have hpaper_ae : (fun ω =>
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
          P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2)) =ᵐ[P]
        fun ω => (2 : ℝ) • xt ω := by
    filter_upwards [hrep, hscore_ae] with ω hωrep hωsc
    rw [scoreFromVelocityPaper_eq_neg_repaired, ← hωrep, hωsc, ← neg_smul]
    norm_num
  have hxt_ne : ∀ᵐ ω ∂P, xt ω ≠ 0 := by
    have hflow_meas : Measurable
        (fun x : E2 => Real.sqrt (linearAlpha (1 / 2) ^ 2 + linearSigma (1 / 2) ^ 2) • x) :=
      measurable_const_smul _
    have hxt_meas : Measurable xt :=
      (measurable_const_smul _ |>.comp measurable_fst).add
        (measurable_const_smul _ |>.comp measurable_snd)
    have hlaw_xt : P.map xt = (stdGaussian E2).map
        (fun x : E2 => Real.sqrt (linearAlpha (1 / 2) ^ 2 + linearSigma (1 / 2) ^ 2) • x) := by
      have hx_sm : AEMeasurable (fun ω => linearAlpha (1 / 2) • xStar ω) P :=
        (measurable_const_smul (linearAlpha (1 / 2))).comp_aemeasurable hx_law.aemeasurable
      have he_sm : AEMeasurable (fun ω => linearSigma (1 / 2) • eps ω) P :=
        (measurable_const_smul (linearSigma (1 / 2))).comp_aemeasurable he_law.aemeasurable
      have hindep_smul : IndepFun (fun ω => linearAlpha (1 / 2) • xStar ω)
          (fun ω => linearSigma (1 / 2) • eps ω) P :=
        hindep.comp (measurable_const_smul (linearAlpha (1 / 2)))
          (measurable_const_smul (linearSigma (1 / 2)))
      have : IsProbabilityMeasure (P.map xt) :=
        (Measure.isProbabilityMeasure_map_iff (hx_sm.add he_sm)).mpr inferInstance
      have : IsProbabilityMeasure ((stdGaussian E2).map (fun x : E2 =>
          Real.sqrt (linearAlpha (1 / 2) ^ 2 + linearSigma (1 / 2) ^ 2) • x)) :=
        (Measure.isProbabilityMeasure_map_iff hflow_meas.aemeasurable).mpr inferInstance
      refine Measure.ext_of_charFun (funext fun ξ => ?_)
      have hsum : xt =
          (fun ω => linearAlpha (1 / 2) • xStar ω) + (fun ω => linearSigma (1 / 2) • eps ω) := rfl
      rw [hsum, hindep_smul.charFun_map_add_eq_mul hx_sm he_sm, Pi.mul_apply,
        charFun_map_smul_comp hx_law.aemeasurable, charFun_map_smul_comp he_law.aemeasurable,
        hx_law.map_eq, he_law.map_eq, charFun_map_smul]
      simp only [charFun_stdGaussian, ← Complex.exp_add, norm_smul, Real.norm_eq_abs,
        Complex.ofReal_mul, mul_pow]
      simp only [← Complex.ofReal_pow, sq_abs,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      push_cast
      ring_nf
    have h0_flow : ∀ x : E2,
        Real.sqrt (linearAlpha (1 / 2) ^ 2 + linearSigma (1 / 2) ^ 2) • x = 0 ↔ x = 0 := by
      intro x
      rw [smul_eq_zero, or_iff_right_iff_imp]
      intro hrt
      exfalso
      have hpos : 0 < linearAlpha (1 / 2) ^ 2 + linearSigma (1 / 2) ^ 2 := by
        rw [linearAlpha_def, linearSigma_def]
        norm_num
      exact (Real.sqrt_pos.mpr hpos).ne' hrt
    have hnull : P (xt ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply hxt_meas (measurableSet_singleton 0), hlaw_xt,
        Measure.map_apply hflow_meas (measurableSet_singleton 0)]
      have hpre :
          (fun x : E2 => Real.sqrt (linearAlpha (1 / 2) ^ 2 + linearSigma (1 / 2) ^ 2) • x) ⁻¹'
            {0} = {0} := by
        ext x
        exact h0_flow x
      rw [hpre]
      have hnot : ∀ x : E2, stdGaussian E2 ≠ Measure.dirac x := by
        intro x hEq
        obtain ⟨v, hv⟩ := exists_ne (0 : E2)
        let L : StrongDual ℝ E2 := innerSL ℝ v
        have hvar : Var[L; stdGaussian E2] = ‖v‖ ^ 2 := by
          rw [variance_dual_stdGaussian]
          simp [L, innerSL_apply_norm]
        have hdir : Var[L; stdGaussian E2] = 0 := by
          rw [hEq, variance_dirac x]
        exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) (hvar.symm.trans hdir)
      have : NullSingletonClass (stdGaussian E2) := IsGaussian.nullSingletonClass hnot
      exact measure_singleton 0
    exact compl_mem_ae_iff.mpr hnull
  have hne_ae : ∀ᵐ ω ∂P,
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
          P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2) ≠
      condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
        P linearSigma eps (1 / 2) ω := by
    filter_upwards [hpaper_ae, hscore_ae, hxt_ne] with ω hp hs h0 hEq
    rw [hp, hs] at hEq
    have h4 : (4 : ℝ) • xt ω = 0 := by
      have hsub : (2 : ℝ) • xt ω - (-2 : ℝ) • xt ω = 0 := sub_eq_zero.mpr hEq
      rw [← sub_smul] at hsub
      simpa [show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num] using hsub
    rcases smul_eq_zero.mp h4 with h40 | h0'
    · norm_num at h40
    · exact h0 h0'
  have hnot_ae : ¬ ((fun ω =>
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (xt ω) (condVelocity (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
          P linearAlphaDot linearSigmaDot xStar eps (1 / 2) ω) (1 / 2)) =ᵐ[P]
      condScore (interpolantSigma linearAlpha linearSigma xStar eps (1 / 2))
        P linearSigma eps (1 / 2)) := by
    intro hEq
    have hcontra : ∀ᵐ ω ∂P, False := by
      filter_upwards [hne_ae, hEq] with ω h1 h2
      exact h1 h2
    have h0 : P Set.univ = 0 := by simpa using ae_iff.mp hcontra
    simp [measure_univ] at h0
  exact ⟨hx_law, he_law, hindep, hscore_ae, hpaper_ae, hne_ae, hnot_ae⟩

end LinearScheduleAndGaussianWitnesses

end Papers.arxiv_2512_00684
