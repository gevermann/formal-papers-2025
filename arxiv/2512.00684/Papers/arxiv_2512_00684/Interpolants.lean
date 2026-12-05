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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Stochastic Interpolants, Conditional Velocity, Score, and Linear Schedule

Formalization of Section 3 (Background, Eqs. (1), (3)–(4), and (6)–(7)) and Appendix B Table 2
(linear interpolant schedule) of Xu Duan and Dongmei Chen, *Cosine-Similarity Methods for Efficient
Training and Sampling in High-Dimensional Latent Spaces* (`arXiv:2512.00684v1`).

## Main declarations

- `interpolantState`, `pathVelocity`, `hasDerivAt_interpolantState`, `interpolantSigma`,
  `interpolantSigma_le`: stochastic interpolant $\mathbf{x}_t = \alpha_t \mathbf{x}_* + \sigma_t
  \epsilon$, its pathwise time derivative $\dot{\mathbf{x}}_t$, and its generated
  $\sigma$-algebra $\sigma(\mathbf{x}_t)$.
- `condVelocity`, `condVelocity_ae_eq`, `vPredictionLoss`: conditional velocity field
  $\mathbf{v}(\mathbf{x}, t) = \mathbb{E}[\dot{\mathbf{x}}_t \mid \mathbf{x}_t]$, its
  linearity decomposition $\dot{\alpha}_t \mathbb{E}[\mathbf{x}_* \mid \mathbf{x}_t] +
  \dot{\sigma}_t \mathbb{E}[\epsilon \mid \mathbf{x}_t]$, and the $v$-prediction objective.
- `condScore`, `smul_condScore_eq_neg_condExp`, `scoreFromVelocityRepaired`,
  `condScore_ae_eq_scoreFromVelocityRepaired`, `scoreFromVelocityPaper`, `eq7_sign_counterexample`:
  the conditional score $\mathbf{s}(\mathbf{x}_t, t) = -\sigma_t^{-1}\mathbb{E}[\epsilon \mid
  \mathbf{x}_t]$, its repaired velocity conversion (under $\sigma_t \neq 0$ and nonvanishing
  Wronskian), and a `EuclideanSpace ℝ (Fin 2)` standard Gaussian counterexample to the literal
  Eq. (7) denominator sign.
- `linearAlpha`, `linearSigma`, `linearAlphaDot`, `linearSigmaDot`, `linearWeight`,
  `linear_wronskian`: Appendix B Table 2 linear schedule ($\alpha_t = 1 - t$, $\sigma_t = t$,
  $w_t = \sigma_t$).

## Source correspondence

- `main.tex` Section 3, Eq. (1): `interpolantState`, `pathVelocity`, `hasDerivAt_interpolantState`.
- `main.tex` Section 3, Eq. (3): `condVelocity`, `condVelocity_ae_eq`.
- `main.tex` Section 3, Eq. (4): `vPredictionLoss`, `vPredictionLoss_eq_zero_of_le`.
- `main.tex` Section 3, Eqs. (6)–(7): `condScore`, `smul_condScore_eq_neg_condExp`,
  `scoreFromVelocityRepaired`, `condScore_ae_eq_scoreFromVelocityRepaired`,
  `scoreFromVelocityPaper`, `eq7_sign_counterexample`.
- `main.tex` Appendix B Table 2: `linearAlpha`, `linearSigma`, `linearWeight`, `linear_wronskian`.

## Formalization notes

In `main.tex` (`arXiv:2512.00684v1`, Section 3, Eq. (7)), the denominator of the score–velocity
formula is written $\alpha_t \dot{\sigma}_t - \dot{\alpha}_t \sigma_t$, which carries the
opposite sign to the identity implied by Eqs. (1), (3), and (6) (the true denominator is
$\dot{\alpha}_t \sigma_t - \alpha_t \dot{\sigma}_t$); see `scoreFromVelocityRepaired` and
`eq7_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2512_00684

open MeasureTheory ProbabilityTheory Filter Set

section InterpolantState

variable {Ω E : Type*}

/-- Stochastic interpolant state `α t • xStar ω + σ t • eps ω` at time `t`. -/
def interpolantState [AddCommMonoid E] [Module ℝ E]
    (α σ : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) (ω : Ω) : E :=
  α t • xStar ω + σ t • eps ω

/-- Unfolding lemma for `interpolantState`. -/
theorem interpolantState_def [AddCommMonoid E] [Module ℝ E]
    (α σ : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) (ω : Ω) :
    interpolantState α σ xStar eps t ω = α t • xStar ω + σ t • eps ω :=
  rfl

/-- Pathwise velocity `αDot t • xStar ω + σDot t • eps ω` along the interpolant trajectory. -/
def pathVelocity [AddCommMonoid E] [Module ℝ E]
    (αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) (ω : Ω) : E :=
  αDot t • xStar ω + σDot t • eps ω

/-- Unfolding lemma for `pathVelocity`. -/
theorem pathVelocity_def [AddCommMonoid E] [Module ℝ E]
    (αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) (ω : Ω) :
    pathVelocity αDot σDot xStar eps t ω = αDot t • xStar ω + σDot t • eps ω :=
  rfl

/-- Time derivative of the stochastic interpolant trajectory equals `pathVelocity`. -/
theorem hasDerivAt_interpolantState [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α σ αDot σDot : ℝ → ℝ} (xStar eps : Ω → E) {t : ℝ} (ω : Ω)
    (hα : HasDerivAt α (αDot t) t) (hσ : HasDerivAt σ (σDot t) t) :
    HasDerivAt (fun s => interpolantState α σ xStar eps s ω)
      (pathVelocity αDot σDot xStar eps t ω) t :=
  (hα.smul_const (xStar ω)).fun_add (hσ.smul_const (eps ω))

/-- Sub-`σ`-algebra generated by the stochastic interpolant state at time `t`. -/
@[instance_reducible]
def interpolantSigma [MeasurableSpace E]
    (α σ : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ)
    [AddCommMonoid E] [Module ℝ E] : MeasurableSpace Ω :=
  MeasurableSpace.comap (interpolantState α σ xStar eps t) inferInstance

/-- Unfolding lemma for `interpolantSigma`. -/
theorem interpolantSigma_def [MeasurableSpace E] [AddCommMonoid E] [Module ℝ E]
    (α σ : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) :
    interpolantSigma α σ xStar eps t =
      MeasurableSpace.comap (interpolantState α σ xStar eps t) inferInstance :=
  rfl

/-- Strong measurability of the interpolant state from strong measurability of its endpoints. -/
theorem stronglyMeasurable_interpolantState [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α σ : ℝ → ℝ) {xStar eps : Ω → E}
    (hx : StronglyMeasurable xStar) (he : StronglyMeasurable eps) (t : ℝ) :
    StronglyMeasurable (interpolantState α σ xStar eps t) :=
  (hx.const_smul (α t)).add (he.const_smul (σ t))

/-- The `σ`-algebra generated by `interpolantState` is a sub-`σ`-algebra when `xStar` and `eps`
are strongly measurable into a Borel normed space. -/
theorem interpolantSigma_le [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α σ : ℝ → ℝ) {xStar eps : Ω → E}
    (hx : StronglyMeasurable xStar) (he : StronglyMeasurable eps) (t : ℝ) :
    interpolantSigma α σ xStar eps t ≤ mΩ :=
  (stronglyMeasurable_interpolantState α σ hx he t).measurable.comap_le

/-- Integrability of `interpolantState` from integrability of `xStar` and `eps`. -/
theorem integrable_interpolantState [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α σ : ℝ → ℝ) {xStar eps : Ω → E}
    (hx : Integrable xStar P) (he : Integrable eps P) (t : ℝ) :
    Integrable (interpolantState α σ xStar eps t) P :=
  (hx.smul (α t)).add (he.smul (σ t))

/-- The interpolant state at time `t` is almost everywhere strongly measurable with respect to its
own pullback `σ`-algebra `interpolantSigma`, without requiring second countability of `E`. -/
theorem aestronglyMeasurable_interpolantState_sigma [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α σ : ℝ → ℝ) {xStar eps : Ω → E}
    (hx : AEStronglyMeasurable xStar P) (he : AEStronglyMeasurable eps P) (t : ℝ) :
    AEStronglyMeasurable[interpolantSigma α σ xStar eps t]
      (interpolantState α σ xStar eps t) P := by
  have hst : AEStronglyMeasurable (interpolantState α σ xStar eps t) P :=
    (hx.const_smul (α t)).add (he.const_smul (σ t))
  exact hst.aestronglyMeasurable_id_map.comp_ae_measurable' hst.aemeasurable

end InterpolantState

section ConditionalVelocityAndLoss

variable {Ω E : Type*}

/-- Conditional velocity field `P[pathVelocity αDot σDot xStar eps t | m]` at time `t`. -/
noncomputable def condVelocity (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) : Ω → E :=
  P[pathVelocity αDot σDot xStar eps t | m]

/-- Unfolding lemma for `condVelocity`. -/
theorem condVelocity_def (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (t : ℝ) :
    condVelocity m P αDot σDot xStar eps t = P[pathVelocity αDot σDot xStar eps t | m] :=
  rfl

/-- Linearity decomposition of the conditional velocity field via conditional expectations of
`xStar` and `eps`. -/
theorem condVelocity_ae_eq (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (αDot σDot : ℝ → ℝ) {xStar eps : Ω → E}
    (hx : Integrable xStar P) (he : Integrable eps P) (t : ℝ) :
    condVelocity m P αDot σDot xStar eps t =ᵐ[P]
      fun ω => αDot t • P[xStar | m] ω + σDot t • P[eps | m] ω := by
  have h1 := condExp_add (hx.smul (αDot t)) (he.smul (σDot t)) m
  have h2 := condExp_smul (αDot t) xStar m (μ := P)
  have h3 := condExp_smul (σDot t) eps m (μ := P)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  simp only [condVelocity_def]
  change P[(αDot t • xStar + σDot t • eps) | m] ω = _
  rw [hω1]
  simp only [Pi.add_apply, hω2, hω3, Pi.smul_apply]

/-- The $v$-prediction training objective integrated over `(0, T]`. -/
noncomputable def vPredictionLoss [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (P : Measure Ω) (T : ℝ)
    (vTheta : ℝ → E → E) : ℝ :=
  ∫ t in Set.Ioc 0 T,
    ∫ ω, ‖vTheta t (interpolantState α σ xStar eps t ω) -
      pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P

/-- Unfolding lemma for `vPredictionLoss`. -/
theorem vPredictionLoss_def [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (P : Measure Ω) (T : ℝ)
    (vTheta : ℝ → E → E) :
    vPredictionLoss α σ αDot σDot xStar eps P T vTheta =
      ∫ t in Set.Ioc 0 T,
        ∫ ω, ‖vTheta t (interpolantState α σ xStar eps t ω) -
          pathVelocity αDot σDot xStar eps t ω‖ ^ 2 ∂P :=
  rfl

/-- For `T ≤ 0`, the integration domain `Set.Ioc 0 T` is empty, so `vPredictionLoss` is `0`. -/
@[simp]
theorem vPredictionLoss_eq_zero_of_le [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (xStar eps : Ω → E) (P : Measure Ω) {T : ℝ} (hT : T ≤ 0)
    (vTheta : ℝ → E → E) :
    vPredictionLoss α σ αDot σDot xStar eps P T vTheta = 0 := by
  rw [vPredictionLoss_def, Set.Ioc_eq_empty_of_le hT, setIntegral_empty]

end ConditionalVelocityAndLoss

section ScoreAndVelocityConversion

variable {Ω E : Type*}

/-- Conditional score function `-(σ t)⁻¹ • P[eps | m]` at time `t`. -/
noncomputable def condScore (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ → ℝ) (eps : Ω → E) (t : ℝ) : Ω → E :=
  fun ω => -(σ t)⁻¹ • P[eps | m] ω

/-- Unfolding lemma for `condScore`. -/
theorem condScore_def (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ → ℝ) (eps : Ω → E) (t : ℝ) (ω : Ω) :
    condScore m P σ eps t ω = -(σ t)⁻¹ • P[eps | m] ω :=
  rfl

/-- Clearing the `σ t` denominator recovers `-P[eps | m]` whenever `σ t ≠ 0`. -/
theorem smul_condScore_eq_neg_condExp (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ → ℝ) (eps : Ω → E) {t : ℝ} (hσ : σ t ≠ 0) (ω : Ω) :
    σ t • condScore m P σ eps t ω = -P[eps | m] ω := by
  rw [condScore_def, neg_smul, smul_neg, smul_inv_smul₀ hσ]

/-- Repaired score–velocity conversion formula with Wronskian denominator
`αDot t * σ t - α t * σDot t`. -/
noncomputable def scoreFromVelocityRepaired [AddCommGroup E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (x v : E) (t : ℝ) : E :=
  (σ t)⁻¹ • ((αDot t * σ t - α t * σDot t)⁻¹ • (α t • v - αDot t • x))

/-- Unfolding lemma for `scoreFromVelocityRepaired`. -/
theorem scoreFromVelocityRepaired_def [AddCommGroup E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (x v : E) (t : ℝ) :
    scoreFromVelocityRepaired α σ αDot σDot x v t =
      (σ t)⁻¹ • ((αDot t * σ t - α t * σDot t)⁻¹ • (α t • v - αDot t • x)) :=
  rfl

/-- Literal score–velocity formula printed in the source paper, using denominator
`α t * σDot t - αDot t * σ t` (which carries the opposite sign to `scoreFromVelocityRepaired`). -/
noncomputable def scoreFromVelocityPaper [AddCommGroup E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (x v : E) (t : ℝ) : E :=
  (σ t)⁻¹ • ((α t * σDot t - αDot t * σ t)⁻¹ • (α t • v - αDot t • x))

/-- Unfolding lemma for `scoreFromVelocityPaper`. -/
theorem scoreFromVelocityPaper_def [AddCommGroup E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (x v : E) (t : ℝ) :
    scoreFromVelocityPaper α σ αDot σDot x v t =
      (σ t)⁻¹ • ((α t * σDot t - αDot t * σ t)⁻¹ • (α t • v - αDot t • x)) :=
  rfl

/-- `scoreFromVelocityPaper` is the negation of `scoreFromVelocityRepaired`. -/
theorem scoreFromVelocityPaper_eq_neg_repaired [AddCommGroup E] [Module ℝ E]
    (α σ αDot σDot : ℝ → ℝ) (x v : E) (t : ℝ) :
    scoreFromVelocityPaper α σ αDot σDot x v t =
      -scoreFromVelocityRepaired α σ αDot σDot x v t := by
  rw [scoreFromVelocityPaper_def, scoreFromVelocityRepaired_def,
    show α t * σDot t - αDot t * σ t = -(αDot t * σ t - α t * σDot t) by ring,
    inv_neg, neg_smul, smul_neg]

/-- Exact score–velocity identity: under `m = interpolantSigma α σ xStar eps t` with `m ≤ mΩ`,
nonvanishing noise scale `σ t ≠ 0`, and nonvanishing Wronskian `α t * σDot t - αDot t * σ t ≠ 0`,
the conditional score agrees almost everywhere with `scoreFromVelocityRepaired` evaluated at
`(interpolantState α σ xStar eps t ω, condVelocity m P αDot σDot xStar eps t ω)`. -/
theorem condScore_ae_eq_scoreFromVelocityRepaired [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (α σ αDot σDot : ℝ → ℝ) {xStar eps : Ω → E} {t : ℝ}
    (hm : interpolantSigma α σ xStar eps t ≤ mΩ)
    (hσ : σ t ≠ 0)
    (hw : α t * σDot t - αDot t * σ t ≠ 0)
    (hx : Integrable xStar P) (he : Integrable eps P) :
    condScore (interpolantSigma α σ xStar eps t) P σ eps t =ᵐ[P] fun ω =>
      scoreFromVelocityRepaired α σ αDot σDot
        (interpolantState α σ xStar eps t ω)
        (condVelocity (interpolantSigma α σ xStar eps t) P αDot σDot xStar eps t ω) t := by
  have hxt_int : Integrable (interpolantState α σ xStar eps t) P :=
    integrable_interpolantState α σ hx he t
  have hxt_sm : AEStronglyMeasurable[interpolantSigma α σ xStar eps t]
      (interpolantState α σ xStar eps t) P :=
    aestronglyMeasurable_interpolantState_sigma α σ hx.aestronglyMeasurable
      he.aestronglyMeasurable t
  have hxt_ce : P[interpolantState α σ xStar eps t | interpolantSigma α σ xStar eps t] =ᵐ[P]
      interpolantState α σ xStar eps t :=
    condExp_of_aestronglyMeasurable' hm hxt_sm hxt_int
  have hxt_lin : P[interpolantState α σ xStar eps t | interpolantSigma α σ xStar eps t] =ᵐ[P]
      fun ω => α t • P[xStar | interpolantSigma α σ xStar eps t] ω +
        σ t • P[eps | interpolantSigma α σ xStar eps t] ω := by
    have h1 := condExp_add (hx.smul (α t)) (he.smul (σ t))
      (interpolantSigma α σ xStar eps t)
    have h2 := condExp_smul (α t) xStar (interpolantSigma α σ xStar eps t) (μ := P)
    have h3 := condExp_smul (σ t) eps (interpolantSigma α σ xStar eps t) (μ := P)
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    change P[(α t • xStar + σ t • eps) | interpolantSigma α σ xStar eps t] ω = _
    rw [hω1]
    simp only [Pi.add_apply, hω2, hω3, Pi.smul_apply]
  have hv_lin := condVelocity_ae_eq (interpolantSigma α σ xStar eps t) P αDot σDot hx he t
  have hw' : αDot t * σ t - α t * σDot t ≠ 0 := by
    intro h0
    apply hw
    linarith
  filter_upwards [hxt_ce, hxt_lin, hv_lin] with ω hce hlin hvel
  have hxt_eq : interpolantState α σ xStar eps t ω =
      α t • P[xStar | interpolantSigma α σ xStar eps t] ω +
        σ t • P[eps | interpolantSigma α σ xStar eps t] ω := hce.symm.trans hlin
  refine smul_right_injective E hσ ?_
  dsimp only
  rw [smul_condScore_eq_neg_condExp _ _ _ _ hσ ω,
    scoreFromVelocityRepaired_def, hvel, hxt_eq]
  have halg :
      α t • (αDot t • P[xStar | interpolantSigma α σ xStar eps t] ω +
          σDot t • P[eps | interpolantSigma α σ xStar eps t] ω) -
          αDot t • (α t • P[xStar | interpolantSigma α σ xStar eps t] ω +
          σ t • P[eps | interpolantSigma α σ xStar eps t] ω) =
        (αDot t * σ t - α t * σDot t) • (-P[eps | interpolantSigma α σ xStar eps t] ω) := by
    simp only [smul_add, smul_smul, smul_neg, sub_smul]
    rw [mul_comm (α t) (αDot t)]
    abel
  rw [halg, inv_smul_smul₀ hw', smul_inv_smul₀ hσ]

/-- Under `stdGaussian E` on a nontrivial finite-dimensional inner product space, vectors are
almost surely nonzero. -/
private theorem ae_ne_zero_stdGaussian {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] :
    ∀ᵐ x ∂stdGaussian F, x ≠ 0 := by
  have hnot : ∀ x : F, stdGaussian F ≠ Measure.dirac x := by
    intro x hEq
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    let L : StrongDual ℝ F := innerSL ℝ v
    have hvar : Var[L; stdGaussian F] = ‖v‖ ^ 2 := by
      rw [variance_dual_stdGaussian]
      simp [L, innerSL_apply_norm]
    have hdir : Var[L; stdGaussian F] = 0 := by
      rw [hEq, variance_dirac x]
    have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    exact hvn (hvar.symm.trans hdir)
  have : NullSingletonClass (stdGaussian F) := IsGaussian.nullSingletonClass hnot
  exact ae_iff.mpr (by simp)

end ScoreAndVelocityConversion

section LinearScheduleAndCounterexample

/-- Linear data weight `α_t = 1 - t`. -/
def linearAlpha (t : ℝ) : ℝ := 1 - t

/-- Unfolding lemma for `linearAlpha`. -/
theorem linearAlpha_def (t : ℝ) : linearAlpha t = 1 - t := rfl

/-- Linear noise scale `σ_t = t`. -/
def linearSigma (t : ℝ) : ℝ := t

/-- Unfolding lemma for `linearSigma`. -/
theorem linearSigma_def (t : ℝ) : linearSigma t = t := rfl

/-- Time derivative of `linearAlpha`, constantly `-1`. -/
def linearAlphaDot (_ : ℝ) : ℝ := -1

/-- Unfolding lemma for `linearAlphaDot`. -/
theorem linearAlphaDot_def (t : ℝ) : linearAlphaDot t = -1 := rfl

/-- Time derivative of `linearSigma`, constantly `1`. -/
def linearSigmaDot (_ : ℝ) : ℝ := 1

/-- Unfolding lemma for `linearSigmaDot`. -/
theorem linearSigmaDot_def (t : ℝ) : linearSigmaDot t = 1 := rfl

/-- Linear diffusion coefficient `w_t = σ_t`. -/
def linearWeight (t : ℝ) : ℝ := linearSigma t

/-- Unfolding lemma for `linearWeight`. -/
theorem linearWeight_def (t : ℝ) : linearWeight t = linearSigma t := rfl

/-- Derivative of `linearAlpha` at `t` is `linearAlphaDot t = -1`. -/
theorem hasDerivAt_linearAlpha (t : ℝ) : HasDerivAt linearAlpha (linearAlphaDot t) t := by
  change HasDerivAt (fun s : ℝ => 1 - s) (-1) t
  exact (hasDerivAt_id t).const_sub (1 : ℝ)

/-- Derivative of `linearSigma` at `t` is `linearSigmaDot t = 1`. -/
theorem hasDerivAt_linearSigma (t : ℝ) : HasDerivAt linearSigma (linearSigmaDot t) t := by
  change HasDerivAt (fun s : ℝ => s) 1 t
  exact hasDerivAt_id t

/-- The Wronskian `α_t σ̇_t - α̇_t σ_t` of the linear schedule is identically `1`. -/
@[simp]
theorem linear_wronskian (t : ℝ) :
    linearAlpha t * linearSigmaDot t - linearAlphaDot t * linearSigma t = 1 := by
  rw [linearAlpha_def, linearSigma_def, linearAlphaDot_def, linearSigmaDot_def]
  ring

/-- Explicit counterexample in `EuclideanSpace ℝ (Fin 2)` under `stdGaussian` showing that the
literal formula `scoreFromVelocityPaper` has the opposite sign to `condScore` and fails to agree
almost everywhere with `condScore`. -/
theorem eq7_sign_counterexample :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let P : Measure E2 := stdGaussian E2
    (condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) =ᵐ[P] fun x => (-2 : ℝ) • x) ∧
    (condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) =ᵐ[P] fun x =>
      (-4 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x) ∧
    ((fun x => scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
      (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
      (1 / 2)) =ᵐ[P] fun x => (2 : ℝ) • x) ∧
    ((fun x => scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
      (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
      (1 / 2)) =ᵐ[P] fun x =>
      (4 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x) ∧
    (∀ᵐ x ∂P, scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
      (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
      (1 / 2) ≠
      condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearSigma id (1 / 2) x) ∧
    ¬ ((fun x => scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
      (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
      (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
      (1 / 2)) =ᵐ[P]
      condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearSigma id (1 / 2)) := by
  intro E2 P
  have hxt_eq : ∀ x : E2,
      interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x = (1 / 2 : ℝ) • x := by
    intro x
    simp [interpolantState_def, linearSigma_def]
  have hid_eq : (id : E2 → E2) =
      fun x => (2 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x := by
    funext x
    rw [id_eq, hxt_eq, smul_smul]
    norm_num
  have hm : interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) ≤
      (inferInstance : MeasurableSpace E2) :=
    interpolantSigma_le linearAlpha linearSigma stronglyMeasurable_zero
      continuous_id.stronglyMeasurable (1 / 2)
  have hid_sm_m :
      StronglyMeasurable[interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2)]
        (id : E2 → E2) := by
    have hm_sm : Measurable[interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2)]
        (fun x => (2 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x) :=
      ((continuous_const_smul (2 : ℝ)).measurable).comp
        (comap_measurable (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2)))
    rw [← hid_eq] at hm_sm
    exact hm_sm.stronglyMeasurable
  have hid_ce : P[(id : E2 → E2) |
      interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2)] = (id : E2 → E2) :=
    condExp_of_stronglyMeasurable hm hid_sm_m IsGaussian.integrable_id
  have hscore_eq : condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) = fun x : E2 => (-2 : ℝ) • x := by
    funext x
    rw [condScore_def, hid_ce]
    simp only [linearSigma_def, id_eq, neg_smul]
    norm_num
  have hscore_ae1 : condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) =ᵐ[P] fun x : E2 => (-2 : ℝ) • x :=
    Eventually.of_forall (congrFun hscore_eq)
  have hscore_ae2 : condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) =ᵐ[P] fun x : E2 =>
      (-4 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x := by
    filter_upwards [hscore_ae1] with x hx
    rw [hx, hxt_eq, smul_smul]
    norm_num
  have hσ_ne : linearSigma (1 / 2) ≠ 0 := by rw [linearSigma_def]; norm_num
  have hrep : condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
      P linearSigma id (1 / 2) =ᵐ[P] fun x =>
      scoreFromVelocityRepaired linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
        (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
          P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
        (1 / 2) :=
    condScore_ae_eq_scoreFromVelocityRepaired linearAlpha linearSigma linearAlphaDot
      linearSigmaDot hm hσ_ne (by rw [linear_wronskian]; norm_num)
      (integrable_zero _ _ _) IsGaussian.integrable_id
  have hpaper_ae1 : (fun x : E2 =>
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
        (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
          P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
        (1 / 2)) =ᵐ[P] fun x : E2 => (2 : ℝ) • x := by
    filter_upwards [hrep, hscore_ae1] with x hxrep hx2
    rw [scoreFromVelocityPaper_eq_neg_repaired, ← hxrep, hx2, ← neg_smul]
    norm_num
  have hpaper_ae2 : (fun x : E2 =>
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
        (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
          P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
        (1 / 2)) =ᵐ[P] fun x : E2 =>
        (4 : ℝ) • interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x := by
    filter_upwards [hpaper_ae1] with x hx
    rw [hx, hxt_eq, smul_smul]
    norm_num
  have hne_ae : ∀ᵐ x ∂P,
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
        (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
          P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
        (1 / 2) ≠
      condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearSigma id (1 / 2) x := by
    filter_upwards [hpaper_ae1, hscore_ae1, ae_ne_zero_stdGaussian (F := E2)]
      with x hp hs hx0 hEq
    rw [hp, hs] at hEq
    have h4 : (4 : ℝ) • x = 0 := by
      have hsub : (2 : ℝ) • x - (-2 : ℝ) • x = 0 := sub_eq_zero.mpr hEq
      rw [← sub_smul] at hsub
      simpa [show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num] using hsub
    rcases smul_eq_zero.mp h4 with h40 | hx0'
    · norm_num at h40
    · exact hx0 hx0'
  have hnot_ae : ¬ ((fun x : E2 =>
      scoreFromVelocityPaper linearAlpha linearSigma linearAlphaDot linearSigmaDot
        (interpolantState linearAlpha linearSigma (0 : E2 → E2) id (1 / 2) x)
        (condVelocity (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
          P linearAlphaDot linearSigmaDot (0 : E2 → E2) id (1 / 2) x)
        (1 / 2)) =ᵐ[P]
      condScore (interpolantSigma linearAlpha linearSigma (0 : E2 → E2) id (1 / 2))
        P linearSigma id (1 / 2)) := by
    intro hEq
    have hcontra : ∀ᵐ _x ∂P, False := by
      filter_upwards [hne_ae, hEq] with x hx1 hx2
      exact hx1 hx2
    have h0 : P Set.univ = 0 := by simpa using ae_iff.mp hcontra
    simp [measure_univ] at h0
  exact ⟨hscore_ae1, hscore_ae2, hpaper_ae1, hpaper_ae2, hne_ae, hnot_ae⟩

end LinearScheduleAndCounterexample

end Papers.arxiv_2512_00684
