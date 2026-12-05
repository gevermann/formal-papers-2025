module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18367.CircleScoreDQM
public import Papers.arxiv_2510_18367.CircularMoments
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Defs

import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Score operators, Fisher information, and identifiability for von Mises and wrapped Cauchy laws

This module formalizes the differentiability-in-quadratic-mean (DQM) score operators, Fisher
information matrices, positive definiteness, and parameter identifiability for the von Mises
and wrapped Cauchy circular models in Sections 3.1–3.2 of `arXiv:2510.18367v2`.

## Main declarations

* **Section 3.1 (von Mises)**: `vonMisesFisherInfo`, `vonMisesFisherInfo_def`,
  `vonMisesFisherInfo_apply`, `integral_vonMises_score_mu_sq`,
  `integral_vonMises_score_mu_mul_kappa`, `integral_vonMises_score_kappa_sq`,
  `vonMisesScoreOp`, `hasLinearScoreOpAt_vonMises`, `fisherMatrix_vonMisesScoreOp`,
  `posSemidef_vonMisesFisherInfo`, `strictMonoOn_besselI_one_div_zero`,
  `posDef_vonMisesFisherInfo`, `injective_vonMisesMeasure`.
* **Section 3.2 (Wrapped Cauchy)**: `wrappedCauchyFisherInfo`, `wrappedCauchyFisherInfo_def`,
  `wrappedCauchyFisherInfo_apply`, `integral_wrappedCauchy_score_mu_sq`,
  `integral_wrappedCauchy_score_mu_mul_rho`, `integral_wrappedCauchy_score_rho_sq`,
  `wrappedCauchyScoreOp`, `hasLinearScoreOpAt_wrappedCauchy`,
  `fisherMatrix_wrappedCauchyScoreOp`, `posSemidef_wrappedCauchyFisherInfo`,
  `posDef_wrappedCauchyFisherInfo`, `injective_wrappedCauchyMeasure_loc`,
  `injective_wrappedCauchyMeasure`.

## Source correspondence

* Source: `arXiv:2510.18367v2` (`West_circle_arxiv_v2.tex`), Section 3, Subsections 3.1–3.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosVMWC : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Shared circle calculus, DQM bridge, and matrix helpers -/

private lemma hasDerivAt_cos_periodic_lift_sub_coe (x : AddCircle (2 * π)) (μ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos_periodic.lift (x - (t : AddCircle (2 * π))))
      (Real.sin_periodic.lift (x - (μ : AddCircle (2 * π)))) μ := by
  induction x using QuotientAddGroup.induction_on with | H x₀ =>
    have heq : (fun t : ℝ ↦
        Real.cos_periodic.lift ((x₀ : AddCircle (2 * π)) - (t : AddCircle (2 * π)))) =
        fun t : ℝ ↦ Real.cos (x₀ - t) := by
      funext t; rw [← AddCircle.coe_sub, Function.Periodic.lift_coe]
    rw [heq, ← AddCircle.coe_sub, Function.Periodic.lift_coe]
    convert ((Real.hasDerivAt_cos (x₀ - μ)).comp μ ((hasDerivAt_id μ).const_sub x₀)) using 1
    · rfl
    · ring

private lemma fourier_one_injective {m₁ m₂ : AddCircle (2 * π)}
    (h : fourier (1 : ℤ) m₁ = fourier (1 : ℤ) m₂) : m₁ = m₂ := by
  induction m₁ using QuotientAddGroup.induction_on with | H x₁ =>
    induction m₂ using QuotientAddGroup.induction_on with | H x₂ =>
      rw [fourier_apply, fourier_apply, one_zsmul, one_zsmul] at h
      exact AddCircle.injective_toCircle two_pi_pos.ne' (Subtype.ext h)

private lemma posDef_diag2 {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Matrix.PosDef (![![a, 0], ![0, d]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  change Matrix.PosDef (Matrix.of ![![a, 0], ![0, d]])
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx0 ↦ ?_⟩
  have hquad : star x ⬝ᵥ ((Matrix.of ![![a, 0], ![0, d]]) *ᵥ x) =
      a * x 0 ^ 2 + d * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx0; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1)]
  · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (x 0)]

private lemma hasLinearScoreOpAt_of_haar_density
    (P : (Fin 2 → ℝ) → Measure (AddCircle (2 * π)))
    (p : (Fin 2 → ℝ) → AddCircle (2 * π) → ℝ)
    (θ₀ : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (s_field : Fin 2 → (Fin 2 → ℝ) × AddCircle (2 * π) → ℝ)
    (hP_ball : ∀ θ ∈ Metric.ball θ₀ δ,
      P θ = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ x))
    (hp_pos : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π), 0 < p θ x)
    (hp_cont : ContinuousOn (fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦ p q.1 q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hp_int : ∀ θ ∈ Metric.closedBall θ₀ δ, ∫ x, p θ x ∂AddCircle.haarAddCircle = 1)
    (hs_cont : ∀ i : Fin 2, ContinuousOn (s_field i) (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hfderiv : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π),
      HasFDerivAt (fun θ' ↦ Real.log (p θ' x))
        (∑ i : Fin 2, (s_field i (θ, x)) • ContinuousLinearMap.proj (R := ℝ) i) θ)
    (hfin : IsFiniteMeasure (P θ₀))
    (f₀ : Fin 2 → AddCircle (2 * π) → ℝ) (hf₀ : ∀ i, Continuous (f₀ i))
    (hf₀_eq : ∀ i x, f₀ i x = s_field i (θ₀, x))
    {S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀)}
    (hS : S = continuousCircleScoreOp (P θ₀) f₀ hf₀) :
    InformationTheory.HasLinearScoreOpAt P θ₀ S := by
  have hP_nhds : ∀ᶠ θ in 𝓝 θ₀,
      P θ = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ x) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds θ₀ hδ) hP_ball
  have hP0 : P θ₀ = AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x) :=
    hP_nhds.self_of_nhds
  have : IsFiniteMeasure
      (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) :=
    isFiniteMeasure_withDensity_haarAddCircle_center hδ hp_pos hp_cont hp_int
  have hs_cont_x : ∀ i : Fin 2, Continuous fun x : AddCircle (2 * π) ↦ s_field i (θ₀, x) := by
    intro i; convert hf₀ i using 1; funext x; exact (hf₀_eq i x).symm
  have hDQM2 := hasLinearScoreOpAt_continuousCircleScoreOp p θ₀ hδ s_field hp_pos hp_cont hp_int
    hs_cont hfderiv hs_cont_x
  have hf₀_fun : f₀ = fun i x ↦ s_field i (θ₀, x) := funext fun i ↦ funext (hf₀_eq i)
  have hS_ae : ∀ v : Fin 2 → ℝ,
      (S v : AddCircle (2 * π) → ℝ) =ᵐ[P θ₀]
        (continuousCircleScoreOp
          (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
          (fun i x ↦ s_field i (θ₀, x)) hs_cont_x v : AddCircle (2 * π) → ℝ) := by
    intro v; subst hS hf₀_fun
    have hsub : ∀ {μ₁ μ₂ : Measure (AddCircle (2 * π))} [inst1 : IsFiniteMeasure μ₁]
        [inst2 : IsFiniteMeasure μ₂], μ₁ = μ₂ → ∀ h1 h2,
        ((continuousCircleScoreOp μ₁ (fun i x ↦ s_field i (θ₀, x)) h1 v : Lp ℝ 2 μ₁) :
          AddCircle (2 * π) → ℝ) =ᵐ[μ₁]
        ((continuousCircleScoreOp μ₂ (fun i x ↦ s_field i (θ₀, x)) h2 v : Lp ℝ 2 μ₂) :
          AddCircle (2 * π) → ℝ) := by
      rintro μ _ inst1 inst2 rfl h1 h2
      rw [Subsingleton.elim inst1 inst2]
    exact hsub hP0 hf₀ hs_cont_x
  exact hasLinearScoreOpAt_congr_nhds hP_nhds hS_ae hDQM2

/-! ### Section 3.1: von Mises Fisher information, DQM score operator, and identifiability -/

/-- The `2 × 2` Fisher information matrix `I(μ, κ)` of the von Mises distribution `vM(μ, κ)` for
concentration `κ > 0` (`West_circle_arxiv_v2.tex`, Section 3.1). -/
@[expose]
def vonMisesFisherInfo (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![κ * (Real.besselI 1 κ / Real.besselI 0 κ), 0],
    ![0, 1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) -
      (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2]]

/-- Definitional unfolding of `vonMisesFisherInfo`. -/
theorem vonMisesFisherInfo_def (κ : ℝ) :
    vonMisesFisherInfo κ =
      ![![κ * (Real.besselI 1 κ / Real.besselI 0 κ), 0],
        ![0, 1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) -
          (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2]] := rfl

/-- Entrywise evaluation of `vonMisesFisherInfo`. -/
@[simp]
theorem vonMisesFisherInfo_apply (κ : ℝ) (i j : Fin 2) :
    vonMisesFisherInfo κ i j =
      (![![κ * (Real.besselI 1 κ / Real.besselI 0 κ), 0],
        ![0, 1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) -
          (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2]] : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

private lemma vonMises_integral_cos_lift_sq (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ θ, Real.cos_periodic.lift (θ - m) ^ 2 ∂vonMisesMeasure m κ =
      1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ) := by
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ
  have hcont : Continuous fun θ : AddCircle (2 * π) ↦ Real.cos_periodic.lift (2 • (θ - m)) :=
    continuous_cos_periodic_lift_nsmul 2 m
  simp_rw [show ∀ θ, Real.cos_periodic.lift (θ - m) ^ 2 =
      (Real.cos_periodic.lift (2 • (θ - m)) + 1) / 2 from
    fun θ ↦ by rw [cos_periodic_lift_two_nsmul]; ring, div_eq_mul_inv]
  rw [integral_mul_const,
    integral_add (integrable_vonMisesMeasure_of_continuous hcont m hκ) (integrable_const _),
    vonMises_integral_cos_lift m hκ 2, integral_const]
  simp only [Nat.cast_ofNat, probReal_univ, one_smul]; ring

/-- The `(μ, μ)` entry of the von Mises Fisher information equals the expected squared location
score `E[(κ sin(θ - m))²]` for `κ > 0`. -/
theorem integral_vonMises_score_mu_sq (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) :
    ∫ θ, (κ * Real.sin_periodic.lift (θ - m)) ^ 2 ∂vonMisesMeasure m κ =
      (vonMisesFisherInfo κ) 0 0 := by
  simp only [vonMisesFisherInfo_apply, Matrix.cons_val_zero]
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ.le
  simp_rw [show ∀ θ, (κ * Real.sin_periodic.lift (θ - m)) ^ 2 =
      κ ^ 2 * (1 - Real.cos_periodic.lift (θ - m) ^ 2) from fun θ ↦ by
    have h1 := sin_periodic_lift_sq_add_cos_periodic_lift_sq (θ - m)
    rw [mul_pow]; congr 1; linarith]
  have hint_c2 : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - m) ^ 2) (vonMisesMeasure m κ) :=
    integrable_vonMisesMeasure_of_continuous ((continuous_cos_periodic_lift_sub m).pow 2) m hκ.le
  rw [integral_const_mul,
    integral_sub (integrable_const (1 : ℝ)) hint_c2,
    integral_const, vonMises_integral_cos_lift_sq m hκ.le]
  simp only [probReal_univ, one_smul]
  have hrec := Real.besselI_sub_besselI 1 hκ.ne'; norm_num at hrec
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  calc κ ^ 2 * (1 - (1 / 2 + Real.besselI 2 κ / (2 * Real.besselI 0 κ)))
      = κ ^ 2 * ((Real.besselI 0 κ - Real.besselI 2 κ) / (2 * Real.besselI 0 κ)) := by
        field_simp; ring
    _ = κ ^ 2 * ((2 / κ * Real.besselI 1 κ) / (2 * Real.besselI 0 κ)) := by rw [hrec]
    _ = κ * (Real.besselI 1 κ / Real.besselI 0 κ) := by field_simp

/-- The `(μ, κ)` off-diagonal entry of the von Mises Fisher information vanishes: the location and
concentration scores are uncorrelated for `κ > 0`. -/
theorem integral_vonMises_score_mu_mul_kappa (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) :
    ∫ θ, (κ * Real.sin_periodic.lift (θ - m)) *
        (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ)
      ∂vonMisesMeasure m κ = (vonMisesFisherInfo κ) 0 1 := by
  simp only [vonMisesFisherInfo_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ.le
  have hcont : Continuous fun θ : AddCircle (2 * π) ↦ Real.sin_periodic.lift (2 • (θ - m)) :=
    continuous_sin_periodic_lift_nsmul 2 m
  simp_rw [show ∀ θ, (κ * Real.sin_periodic.lift (θ - m)) *
      (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ) =
      (κ / 2) * Real.sin_periodic.lift (2 • (θ - m)) -
        (κ * (Real.besselI 1 κ / Real.besselI 0 κ)) * Real.sin_periodic.lift (θ - m) from
    fun θ ↦ by rw [sin_periodic_lift_two_nsmul]; ring]
  rw [integral_sub ((integrable_vonMisesMeasure_of_continuous hcont m hκ.le).const_mul _)
      ((integrable_vonMisesMeasure_of_continuous (continuous_sin_periodic_lift_sub m) m
        hκ.le).const_mul _),
    integral_const_mul, integral_const_mul, vonMises_integral_sin_lift m hκ.le 2]
  have hsin1 := vonMises_integral_sin_lift m hκ.le 1; simp only [one_nsmul] at hsin1
  rw [hsin1]; ring

/-- The `(κ, κ)` entry of the von Mises Fisher information equals the expected squared
concentration score `E[(cos(θ - m) - I₁(κ)/I₀(κ))²]` for `κ > 0`. -/
theorem integral_vonMises_score_kappa_sq (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) :
    ∫ θ, (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ) ^ 2
      ∂vonMisesMeasure m κ = (vonMisesFisherInfo κ) 1 1 := by
  simp only [vonMisesFisherInfo_apply, Matrix.cons_val_one]
  have : IsProbabilityMeasure (vonMisesMeasure m κ) := isProbabilityMeasure_vonMisesMeasure m hκ.le
  set a : ℝ := Real.besselI 1 κ / Real.besselI 0 κ
  have hint_sq : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - m) ^ 2) (vonMisesMeasure m κ) :=
    integrable_vonMisesMeasure_of_continuous ((continuous_cos_periodic_lift_sub m).pow 2) m hκ.le
  have hint_cos : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - m)) (vonMisesMeasure m κ) :=
    integrable_vonMisesMeasure_of_continuous (continuous_cos_periodic_lift_sub m) m hκ.le
  simp_rw [show ∀ θ, (Real.cos_periodic.lift (θ - m) - a) ^ 2 =
      Real.cos_periodic.lift (θ - m) ^ 2 - 2 * a * Real.cos_periodic.lift (θ - m) + a ^ 2 from
    fun θ ↦ by ring]
  have hint_sub : Integrable (fun θ ↦
      Real.cos_periodic.lift (θ - m) ^ 2 - 2 * a * Real.cos_periodic.lift (θ - m))
      (vonMisesMeasure m κ) := hint_sq.sub (hint_cos.const_mul (2 * a))
  rw [integral_add hint_sub (integrable_const (a ^ 2)),
    integral_sub hint_sq (hint_cos.const_mul (2 * a)),
    integral_const_mul, integral_const, vonMises_integral_cos_lift_sq m hκ.le]
  have hcos1 := vonMises_integral_cos_lift m hκ.le 1; simp only [one_nsmul, Nat.cast_one] at hcos1
  rw [hcos1]; simp only [probReal_univ, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [a]; ring

private def vonMisesScoreFun (m : AddCircle (2 * π)) (κ : ℝ) :
    Fin 2 → AddCircle (2 * π) → ℝ :=
  ![fun θ ↦ κ * Real.sin_periodic.lift (θ - m),
    fun θ ↦ Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ]

private lemma continuous_vonMisesScoreFun (m : AddCircle (2 * π)) (κ : ℝ) (i : Fin 2) :
    Continuous (vonMisesScoreFun m κ i) := by
  fin_cases i
  · exact continuous_const.mul (continuous_sin_periodic_lift_sub m)
  · exact (continuous_cos_periodic_lift_sub m).sub continuous_const

private lemma isFiniteMeasure_vonMisesMeasure (m : AddCircle (2 * π)) (κ : ℝ) :
    IsFiniteMeasure (vonMisesMeasure m κ) := by
  rcases le_or_gt 0 κ with hκ | hκ
  · have := isProbabilityMeasure_vonMisesMeasure m hκ; infer_instance
  · rw [vonMisesMeasure_of_neg hκ]; infer_instance

/-- The continuous linear score operator `(Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (vonMisesMeasure m κ)` of the
von Mises model at location `m` and concentration `κ`. -/
def vonMisesScoreOp (m : AddCircle (2 * π)) (κ : ℝ) :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (vonMisesMeasure m κ) :=
  have := isFiniteMeasure_vonMisesMeasure m κ
  continuousCircleScoreOp (vonMisesMeasure m κ) (vonMisesScoreFun m κ)
    (continuous_vonMisesScoreFun m κ)

/-- The von Mises family `(μ, κ) ↦ vonMisesMeasure (μ : AddCircle (2 * π)) κ` is differentiable
in quadratic mean at every `(μ₀, κ)` with `κ > 0`, with linear score operator
`vonMisesScoreOp (μ₀ : AddCircle (2 * π)) κ`. -/
theorem hasLinearScoreOpAt_vonMises (μ₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    InformationTheory.HasLinearScoreOpAt
      (fun θ : Fin 2 → ℝ ↦ vonMisesMeasure (θ 0 : AddCircle (2 * π)) (θ 1))
      ![μ₀, κ]
      (vonMisesScoreOp (μ₀ : AddCircle (2 * π)) κ) := by
  let θ₀ : Fin 2 → ℝ := ![μ₀, κ]
  let δ : ℝ := κ / 2
  have hδ : 0 < δ := half_pos hκ
  let p : (Fin 2 → ℝ) → AddCircle (2 * π) → ℝ :=
    fun θ x ↦ vonMisesPDFReal (θ 0 : AddCircle (2 * π)) (θ 1) x
  let s_field : Fin 2 → (Fin 2 → ℝ) × AddCircle (2 * π) → ℝ :=
    fun i q ↦ vonMisesScoreFun (q.1 0 : AddCircle (2 * π)) (q.1 1) i q.2
  have hκ_lower : ∀ θ ∈ Metric.closedBall θ₀ δ, κ / 2 ≤ θ 1 := by
    intro θ hθ; rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h1 : |θ 1 - κ| ≤ δ := by simpa [θ₀] using (norm_le_pi_norm (θ - θ₀) 1).trans hθ
    have hlo : -δ ≤ θ 1 - κ := (abs_le.mp h1).1
    dsimp only [δ] at hlo; linarith
  have hdiff : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦
      q.2 - ((q.1 0 : ℝ) : AddCircle (2 * π)) :=
    continuous_snd.sub
      (QuotientAddGroup.continuous_mk.comp ((continuous_apply 0).comp continuous_fst))
  have hs_cont : ∀ i : Fin 2, ContinuousOn (s_field i) (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
    intro i; refine Continuous.continuousOn ?_
    fin_cases i
    · exact ((continuous_apply 1).comp continuous_fst).mul
        (continuous_sin_periodic_lift.comp hdiff)
    · have hI1 : Continuous fun κ' : ℝ ↦ Real.besselI 1 κ' := by
        simpa using continuous_besselI_natCast 1
      have hI0 : Continuous fun κ' : ℝ ↦ Real.besselI 0 κ' := by
        simpa using continuous_besselI_natCast 0
      exact (continuous_cos_periodic_lift.comp hdiff).sub
        ((hI1.comp ((continuous_apply 1).comp continuous_fst)).div
          (hI0.comp ((continuous_apply 1).comp continuous_fst))
          fun q ↦ (Real.besselI_zero_left_pos _).ne')
  have hp_cont_q : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦ p q.1 q.2 := by
    have hmap : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦
        (((q.1 0 : ℝ) : AddCircle (2 * π)), q.1 1) :=
      (QuotientAddGroup.continuous_mk.comp ((continuous_apply 0).comp continuous_fst)).prodMk
        ((continuous_apply 1).comp continuous_fst)
    exact continuous_uncurry_vonMisesPDFReal.comp (hmap.prodMk continuous_snd)
  refine hasLinearScoreOpAt_of_haar_density _ p θ₀ hδ s_field
    (fun θ hθ ↦ vonMisesMeasure_eq_withDensity_ofReal _
      (le_trans (half_pos hκ).le (hκ_lower θ (Metric.ball_subset_closedBall hθ))))
    (fun θ _ x ↦ vonMisesPDFReal_pos _ _ x)
    hp_cont_q.continuousOn
    (fun θ _ ↦ integral_vonMisesPDFReal _ _) hs_cont ?_
    (isFiniteMeasure_vonMisesMeasure _ _)
    (vonMisesScoreFun (μ₀ : AddCircle (2 * π)) κ)
    (continuous_vonMisesScoreFun (μ₀ : AddCircle (2 * π)) κ)
    (fun i x ↦ by dsimp [s_field, θ₀]) rfl
  intro θ hθ x
  have hθ1_pos : 0 < θ 1 := lt_of_lt_of_le (half_pos hκ) (hκ_lower θ hθ)
  have hlog_eq : (fun θ' : Fin 2 → ℝ ↦ Real.log (p θ' x)) =
      fun θ' ↦ θ' 1 * Real.cos_periodic.lift (x - (θ' 0 : AddCircle (2 * π))) -
        Real.log (Real.besselI 0 (θ' 1)) := by
    funext θ'; dsimp only [p]
    rw [vonMisesPDFReal_def, Real.log_div (Real.exp_pos _).ne'
      (Real.besselI_zero_left_pos _).ne', Real.log_exp]
  rw [hlog_eq]
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt (x := θ)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) 1).hasFDerivAt (x := θ)
  have hb0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 (θ 1)) (θ 1) := by
    simpa using Real.hasDerivAt_besselI 0 hθ1_pos.ne'
  have hcos_fd := (hasDerivAt_cos_periodic_lift_sub_coe x (θ 0)).comp_hasFDerivAt θ hp0
  have hlogI_fd := (hb0.log (Real.besselI_zero_left_pos (θ 1)).ne').comp_hasFDerivAt θ hp1
  refine ((hp1.mul hcos_fd).sub hlogI_fd).congr_fderiv ?_
  rw [Fin.sum_univ_two]
  ext v
  simp only [s_field, vonMisesScoreFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Function.comp_apply]
  ring

/-- The Fisher information matrix of `vonMisesScoreOp m κ` equals `vonMisesFisherInfo κ` for
`κ > 0`. -/
theorem fisherMatrix_vonMisesScoreOp (m : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 < κ) :
    InformationTheory.fisherMatrix (vonMisesScoreOp m κ) = vonMisesFisherInfo κ := by
  have := isFiniteMeasure_vonMisesMeasure m κ
  have h00 : InformationTheory.fisherMatrix (vonMisesScoreOp m κ) 0 0 =
      vonMisesFisherInfo κ 0 0 := by
    rw [vonMisesScoreOp, fisherMatrix_continuousCircleScoreOp_apply]
    have hsq :
        (fun x : AddCircle (2 * π) ↦ vonMisesScoreFun m κ 0 x * vonMisesScoreFun m κ 0 x) =
        fun θ ↦ (κ * Real.sin_periodic.lift (θ - m)) ^ 2 := by
      funext θ; dsimp only [vonMisesScoreFun, Matrix.cons_val_zero]; ring
    rw [hsq, integral_vonMises_score_mu_sq m hκ]
  have h01 : InformationTheory.fisherMatrix (vonMisesScoreOp m κ) 0 1 = 0 := by
    rw [vonMisesScoreOp, fisherMatrix_continuousCircleScoreOp_apply]
    have hmul :
        (fun x : AddCircle (2 * π) ↦ vonMisesScoreFun m κ 0 x * vonMisesScoreFun m κ 1 x) =
        fun θ ↦ (κ * Real.sin_periodic.lift (θ - m)) *
          (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ) := rfl
    rw [hmul, integral_vonMises_score_mu_mul_kappa m hκ]
    simp [vonMisesFisherInfo_apply]
  have h10 : InformationTheory.fisherMatrix (vonMisesScoreOp m κ) 1 0 = 0 := by
    have ht := congrFun
      (congrFun (InformationTheory.fisherMatrix_transpose (vonMisesScoreOp m κ)) 0) 1
    rw [Matrix.transpose_apply, h01] at ht
    exact ht
  have h11 : InformationTheory.fisherMatrix (vonMisesScoreOp m κ) 1 1 =
      vonMisesFisherInfo κ 1 1 := by
    rw [vonMisesScoreOp, fisherMatrix_continuousCircleScoreOp_apply]
    have hsq :
        (fun x : AddCircle (2 * π) ↦ vonMisesScoreFun m κ 1 x * vonMisesScoreFun m κ 1 x) =
        fun θ ↦ (Real.cos_periodic.lift (θ - m) - Real.besselI 1 κ / Real.besselI 0 κ) ^ 2 := by
      funext θ; dsimp only [vonMisesScoreFun, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hsq, integral_vonMises_score_kappa_sq m hκ]
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · simpa using h01
  · simpa using h10
  · exact h11

/-- The von Mises Fisher information matrix `vonMisesFisherInfo κ` is positive semidefinite for
`κ > 0`. -/
theorem posSemidef_vonMisesFisherInfo {κ : ℝ} (hκ : 0 < κ) :
    (vonMisesFisherInfo κ).PosSemidef := by
  rw [← fisherMatrix_vonMisesScoreOp (0 : AddCircle (2 * π)) hκ]
  exact InformationTheory.posSemidef_fisherMatrix _

private lemma integral_vonMises_pos_of_continuous {κ : ℝ} (hκ : 0 < κ)
    {f : AddCircle (2 * π) → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) {x₀ : AddCircle (2 * π)}
    (hx₀ : f x₀ ≠ 0) : 0 < ∫ θ, f θ ∂vonMisesMeasure 0 κ := by
  have : IsProbabilityMeasure (vonMisesMeasure 0 κ) := isProbabilityMeasure_vonMisesMeasure 0 hκ.le
  rw [integral_pos_iff_support_of_nonneg hf0
    (integrable_vonMisesMeasure_of_continuous hf 0 hκ.le)]
  by_contra h0
  have hzero : (vonMisesMeasure 0 κ) (Function.support f) = 0 :=
    le_antisymm (not_lt.mp h0) zero_le
  have hx_mem : x₀ ∈ (vonMisesMeasure 0 κ).support := by
    rw [support_vonMisesMeasure 0 hκ.le]; exact mem_univ x₀
  have hfreq := Measure.mem_support_iff.mp hx_mem
  have hev : ∀ᶠ u in (𝓝 x₀).smallSets, ¬ (0 < (vonMisesMeasure 0 κ) u) :=
    Filter.eventually_smallSets.mpr ⟨Function.support f, hf.isOpen_support.mem_nhds hx₀,
      fun _ hu ↦ not_lt.mpr ((measure_mono hu).trans hzero.le)⟩
  exact hfreq hev

private lemma besselI_one_div_zero_lt_one {κ : ℝ} (hκ : 0 < κ) :
    Real.besselI 1 κ / Real.besselI 0 κ < 1 := by
  have : IsProbabilityMeasure (vonMisesMeasure 0 κ) := isProbabilityMeasure_vonMisesMeasure 0 hκ.le
  have hpos := integral_vonMises_pos_of_continuous hκ
    (f := fun θ : AddCircle (2 * π) ↦ 1 - Real.cos_periodic.lift θ)
    (continuous_const.sub continuous_cos_periodic_lift)
    (fun θ ↦ by
      induction θ using QuotientAddGroup.induction_on with | H x =>
        change 0 ≤ 1 - Real.cos_periodic.lift (x : AddCircle (2 * π))
        rw [Function.Periodic.lift_coe]; linarith [Real.cos_le_one x])
    (x₀ := (π : AddCircle (2 * π)))
    (by rw [Function.Periodic.lift_coe, Real.cos_pi]; norm_num)
  rw [integral_sub (integrable_const (1 : ℝ))
    (integrable_vonMisesMeasure_of_continuous continuous_cos_periodic_lift 0 hκ.le),
    integral_const] at hpos
  have hcos1 := vonMises_integral_cos_lift 0 hκ.le 1
  simp only [sub_zero, Nat.cast_one, probReal_univ, one_smul] at hcos1 hpos
  linarith

private lemma vonMisesFisherInfo_one_one_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < (vonMisesFisherInfo κ) 1 1 := by
  rw [← integral_vonMises_score_kappa_sq (0 : AddCircle (2 * π)) hκ]
  exact integral_vonMises_pos_of_continuous hκ
    (((continuous_cos_periodic_lift_sub 0).sub continuous_const).pow 2)
    (fun θ ↦ sq_nonneg _) (x₀ := 0) (by
      rw [sub_zero, ← AddCircle.coe_zero, Function.Periodic.lift_coe, Real.cos_zero]
      exact pow_ne_zero 2 (sub_ne_zero.mpr (besselI_one_div_zero_lt_one hκ).ne'))

/-- The modified Bessel ratio `κ ↦ I₁(κ) / I₀(κ)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_besselI_one_div_zero :
    StrictMonoOn (fun κ : ℝ ↦ Real.besselI 1 κ / Real.besselI 0 κ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · have hI1 : Continuous fun κ : ℝ ↦ Real.besselI 1 κ := by
      simpa using continuous_besselI_natCast 1
    have hI0 : Continuous fun κ : ℝ ↦ Real.besselI 0 κ := by
      simpa using continuous_besselI_natCast 0
    exact (hI1.div hI0 fun κ ↦ (Real.besselI_zero_left_pos κ).ne').continuousOn
  · intro κ hκ_mem
    have hκ : 0 < κ := by simpa using hκ_mem
    have hd1 : HasDerivAt (Real.besselI 1) (Real.besselI 2 κ + 1 / κ * Real.besselI 1 κ) κ := by
      simpa [one_add_one_eq_two] using Real.hasDerivAt_besselI 1 hκ.ne'
    have hd0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 κ) κ := by
      simpa using Real.hasDerivAt_besselI 0 hκ.ne'
    have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
    have hdiv : HasDerivAt (fun x : ℝ ↦ Real.besselI 1 x / Real.besselI 0 x)
        (((Real.besselI 2 κ + 1 / κ * Real.besselI 1 κ) * Real.besselI 0 κ -
          Real.besselI 1 κ * Real.besselI 1 κ) / Real.besselI 0 κ ^ 2) κ :=
      hd1.div hd0 hI0
    rw [hdiv.deriv]
    have hrec := Real.besselI_sub_besselI 1 hκ.ne'; norm_num at hrec
    have hκ0 : κ ≠ 0 := hκ.ne'
    have h1κ : 1 / κ * Real.besselI 1 κ = (Real.besselI 0 κ - Real.besselI 2 κ) / 2 := by
      linear_combination -(1 / 2 : ℝ) * hrec
    have hident :
        ((Real.besselI 2 κ + 1 / κ * Real.besselI 1 κ) * Real.besselI 0 κ -
          Real.besselI 1 κ * Real.besselI 1 κ) / Real.besselI 0 κ ^ 2 =
          (vonMisesFisherInfo κ) 1 1 := by
      rw [h1κ]
      simp only [vonMisesFisherInfo_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp; ring
    rw [hident]; exact vonMisesFisherInfo_one_one_pos hκ

/-- The von Mises Fisher information matrix `vonMisesFisherInfo κ` is strictly positive definite
for `κ > 0`. -/
theorem posDef_vonMisesFisherInfo {κ : ℝ} (hκ : 0 < κ) :
    (vonMisesFisherInfo κ).PosDef := by
  have ha : 0 < κ * (Real.besselI 1 κ / Real.besselI 0 κ) :=
    mul_pos hκ (div_pos (Real.besselI_pos (by norm_num) hκ) (Real.besselI_zero_left_pos κ))
  simpa [vonMisesFisherInfo_def] using posDef_diag2 ha (vonMisesFisherInfo_one_one_pos hκ)

/-- Joint parameter identifiability of the von Mises family on `AddCircle (2 * π) × (0, ∞)`. -/
theorem injective_vonMisesMeasure :
    Function.Injective fun p : AddCircle (2 * π) × Ioi (0 : ℝ) ↦ vonMisesMeasure p.1 p.2.1 := by
  rintro ⟨m₁, ⟨κ₁, hκ₁⟩⟩ ⟨m₂, ⟨κ₂, hκ₂⟩⟩ hmeas
  dsimp only at hmeas
  have hnorm1 := norm_integral_fourier_one_vonMisesMeasure m₁ hκ₁.le
  have hnorm2 := norm_integral_fourier_one_vonMisesMeasure m₂ hκ₂.le
  rw [hmeas] at hnorm1
  have hκ_eq : κ₁ = κ₂ :=
    strictMonoOn_besselI_one_div_zero.injOn hκ₁ hκ₂ (hnorm1.symm.trans hnorm2)
  subst hκ_eq
  have hf1 := integral_fourier_vonMisesMeasure m₁ hκ₁.le 1
  have hf2 := integral_fourier_vonMisesMeasure m₂ hκ₁.le 1
  rw [hmeas] at hf1
  have hprod : fourier (1 : ℤ) m₁ * ((Real.besselI 1 κ₁ / Real.besselI 0 κ₁ : ℝ) : ℂ) =
      fourier (1 : ℤ) m₂ * ((Real.besselI 1 κ₁ / Real.besselI 0 κ₁ : ℝ) : ℂ) := by
    simpa using hf1.symm.trans hf2
  have hr_ne : ((Real.besselI 1 κ₁ / Real.besselI 0 κ₁ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (div_pos (Real.besselI_pos (by norm_num) hκ₁) (Real.besselI_zero_left_pos κ₁)).ne'
  have hm_eq : m₁ = m₂ := fourier_one_injective (mul_right_cancel₀ hr_ne hprod)
  subst hm_eq; rfl

/-! ### Section 3.2: Wrapped Cauchy Fisher information, DQM score operator, and identifiability -/

/-- The `2 × 2` Fisher information matrix `I(μ, ρ)` of the wrapped Cauchy distribution
`WC(μ, ρ)` for concentration `ρ ∈ (0, 1)` (`West_circle_arxiv_v2.tex`, Section 3.2). -/
@[expose]
def wrappedCauchyFisherInfo (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2, 0], ![0, 2 / (1 - ρ ^ 2) ^ 2]]

/-- Definitional unfolding of `wrappedCauchyFisherInfo`. -/
theorem wrappedCauchyFisherInfo_def (ρ : ℝ) :
    wrappedCauchyFisherInfo ρ = ![![2 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2, 0], ![0, 2 / (1 - ρ ^ 2) ^ 2]] :=
  rfl

/-- Entrywise evaluation of `wrappedCauchyFisherInfo`. -/
@[simp]
theorem wrappedCauchyFisherInfo_apply (ρ : ℝ) (i j : Fin 2) :
    wrappedCauchyFisherInfo ρ i j =
      (![![2 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2, 0], ![0, 2 / (1 - ρ ^ 2) ^ 2]] :
        Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

private def wcDenom (ρ x : ℝ) : ℝ := 1 + ρ ^ 2 - 2 * ρ * Real.cos x

private lemma wcDenom_pos {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) (x : ℝ) : 0 < wcDenom ρ x := by
  dsimp only [wcDenom]
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcos' : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have hsq1 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  have hsq2 : 0 < (1 + ρ) ^ 2 := sq_pos_of_pos (by linarith)
  rcases le_or_gt 0 ρ with hρ | hρ <;> nlinarith

private lemma wcDenom_lift_pos {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1)
    (α : AddCircle (2 * π)) : 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [Function.Periodic.lift_coe]; exact wcDenom_pos hρ0 hρ1 x

private lemma integral_wrappedCauchyMeasure_sub
    (m : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) (g : AddCircle (2 * π) → ℝ) :
    let ρ := Real.exp (-(γ : ℝ))
    ∫ θ, g (θ - m) ∂wrappedCauchyMeasure m γ =
      (2 * π)⁻¹ * ∫ x in -π..π, g (x : AddCircle (2 * π)) * ((1 - ρ ^ 2) / wcDenom ρ x) := by
  intro ρ
  rw [wrappedCauchyMeasure_eq_withDensity m hγ,
    integral_withDensity_eq_integral_toReal_smul (measurable_wrappedCauchyPDF m γ)
      (ae_of_all _ fun θ ↦ by rw [wrappedCauchyPDF_apply]; exact ENNReal.ofReal_lt_top)]
  have heq :
      (fun θ : AddCircle (2 * π) ↦ (wrappedCauchyPDF m γ θ).toReal • g (θ - m)) =
        fun θ : AddCircle (2 * π) ↦
          (fun α : AddCircle (2 * π) ↦
            g α * ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α))) (θ - m) := by
    funext θ; rw [smul_eq_mul, wrappedCauchyPDF_apply,
      ENNReal.toReal_ofReal (wrappedCauchyPDFReal_nonneg m γ θ),
      wrappedCauchyPDFReal_apply, angle_cos_eq_cos_periodic_lift]; dsimp only; ring
  rw [heq, integral_haarAddCircle_shift_sub m
    (fun α : AddCircle (2 * π) ↦
      g α * ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α)))]
  refine congrArg _ (intervalIntegral.integral_congr fun x _ ↦ ?_)
  rw [Function.Periodic.lift_coe]; rfl

private lemma integral_one_div_wcDenom {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ x in -π..π, (wcDenom ρ x)⁻¹ = 2 * π / (1 - ρ ^ 2) := by
  let γ : ℝ≥0 := Real.toNNReal (-Real.log ρ)
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (neg_pos.mpr hlog_neg)
  have hρ_eq : Real.exp (-(γ : ℝ)) = ρ := by
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hlog_neg.le), neg_neg, Real.exp_log hρ0]
  have hnorm := integral_wrappedCauchyPDFReal (0 : AddCircle (2 * π)) hγ
  rw [integral_haarAddCircle_eq_intervalIntegral] at hnorm
  have hcongr :
      (∫ x in -π..π, wrappedCauchyPDFReal (0 : AddCircle (2 * π)) γ (x : AddCircle (2 * π))) =
        (1 - ρ ^ 2) * ∫ x in -π..π, (wcDenom ρ x)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [wrappedCauchyPDFReal_apply, sub_zero, angle_cos_eq_cos_periodic_lift,
      Function.Periodic.lift_coe, hρ_eq, div_eq_mul_inv]; rfl
  rw [hcongr] at hnorm
  have h2π : (2 * π)⁻¹ ≠ 0 := inv_ne_zero two_pi_pos.ne'
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have hmul : (1 - ρ ^ 2) * ∫ x in -π..π, (wcDenom ρ x)⁻¹ = 2 * π := by
    calc (1 - ρ ^ 2) * ∫ x in -π..π, (wcDenom ρ x)⁻¹
        = (2 * π) * ((2 * π)⁻¹ * ((1 - ρ ^ 2) * ∫ x in -π..π, (wcDenom ρ x)⁻¹)) := by field_simp
      _ = 2 * π := by rw [hnorm, mul_one]
  exact eq_div_of_mul_eq h1ρ (by linarith)

private lemma intervalIntegrable_wcDenom {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1)
    {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    IntervalIntegrable (fun x ↦ f x / (wcDenom ρ x) ^ k) volume (-π) π :=
  (hf.div ((by unfold wcDenom; fun_prop : Continuous (wcDenom ρ)).pow k)
    fun x ↦ pow_ne_zero k (wcDenom_pos hρ0 hρ1 x).ne').intervalIntegrable _ _

private lemma integral_one_div_and_cos_div_wcDenom_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∫ x in -π..π, ((wcDenom ρ x) ^ 2)⁻¹ = 2 * π * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 3) ∧
    (∫ x in -π..π, Real.cos x / (wcDenom ρ x) ^ 2 = 4 * π * ρ / (1 - ρ ^ 2) ^ 3) := by
  have hden_ne : ∀ x : ℝ, wcDenom ρ x ≠ 0 := fun x ↦ (wcDenom_pos (by linarith) hρ1 x).ne'
  have hftc : ∫ x in -π..π, ((1 + ρ ^ 2) * Real.cos x - 2 * ρ) / (wcDenom ρ x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by
        have hd_den : HasDerivAt (wcDenom ρ) (2 * ρ * Real.sin x) x := by
          unfold wcDenom
          convert ((Real.hasDerivAt_cos x).const_mul (2 * ρ)).const_sub (1 + ρ ^ 2) using 1; ring
        convert (Real.hasDerivAt_sin x).div hd_den (hden_ne x) using 1
        dsimp only [wcDenom]; congr 1; linear_combination 2 * ρ * (Real.cos_sq_add_sin_sq x))
      (intervalIntegrable_wcDenom (by linarith) hρ1 (by fun_prop) 2)]
    simp [Real.sin_pi]
  have hint_cos := intervalIntegrable_wcDenom (by linarith) hρ1 Real.continuous_cos 2
  have hint_inv2 : IntervalIntegrable (fun x ↦ ((wcDenom ρ x) ^ 2)⁻¹) volume (-π) π := by
    simpa [one_div] using
      intervalIntegrable_wcDenom (by linarith) hρ1 (continuous_const (y := (1 : ℝ))) 2
  have hint_inv1 : IntervalIntegrable (fun x ↦ (wcDenom ρ x)⁻¹) volume (-π) π := by
    simpa [one_div] using
      intervalIntegrable_wcDenom (by linarith) hρ1 (continuous_const (y := (1 : ℝ))) 1
  have hrel1 : (1 + ρ ^ 2) * (∫ x in -π..π, Real.cos x / (wcDenom ρ x) ^ 2) -
      2 * ρ * (∫ x in -π..π, ((wcDenom ρ x) ^ 2)⁻¹) = 0 := by
    rw [show (fun x ↦ ((1 + ρ ^ 2) * Real.cos x - 2 * ρ) / (wcDenom ρ x) ^ 2) =
        fun x ↦ (1 + ρ ^ 2) * (Real.cos x / (wcDenom ρ x) ^ 2) -
          2 * ρ * ((wcDenom ρ x) ^ 2)⁻¹ from funext fun x ↦ by ring,
      intervalIntegral.integral_sub (hint_cos.const_mul _) (hint_inv2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    exact hftc
  have hrel2 : 2 * ρ * (∫ x in -π..π, Real.cos x / (wcDenom ρ x) ^ 2) =
      (1 + ρ ^ 2) * (∫ x in -π..π, ((wcDenom ρ x) ^ 2)⁻¹) - ∫ x in -π..π, (wcDenom ρ x)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul,
      show (fun x ↦ 2 * ρ * (Real.cos x / (wcDenom ρ x) ^ 2)) =
        fun x ↦ (1 + ρ ^ 2) * ((wcDenom ρ x) ^ 2)⁻¹ - (wcDenom ρ x)⁻¹ from
        funext fun x ↦ by have hd := hden_ne x; dsimp only [wcDenom] at hd ⊢; field_simp; ring,
      intervalIntegral.integral_sub (hint_inv2.const_mul _) hint_inv1,
      intervalIntegral.integral_const_mul]
  set A := ∫ x in -π..π, ((wcDenom ρ x) ^ 2)⁻¹
  set B := ∫ x in -π..π, Real.cos x / (wcDenom ρ x) ^ 2
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
  have hA : A = 2 * π * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 3 := by
    have hcomb : (1 - ρ ^ 2) ^ 2 * A = (1 + ρ ^ 2) * (2 * π / (1 - ρ ^ 2)) := by
      rw [← integral_one_div_wcDenom hρ0 hρ1]
      linear_combination -(1 + ρ ^ 2) * hrel2 + 2 * ρ * hrel1
    calc A = ((1 - ρ ^ 2) ^ 2 * A) / (1 - ρ ^ 2) ^ 2 := by field_simp
      _ = ((1 + ρ ^ 2) * (2 * π / (1 - ρ ^ 2))) / (1 - ρ ^ 2) ^ 2 := by rw [hcomb]
      _ = 2 * π * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 3 := by field_simp
  refine ⟨hA, ?_⟩
  calc B = ((1 + ρ ^ 2) * B) / (1 + ρ ^ 2) := by field_simp
    _ = (2 * ρ * A) / (1 + ρ ^ 2) := by congr 1; linarith
    _ = (2 * ρ * (2 * π * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 3)) / (1 + ρ ^ 2) := by rw [hA]
    _ = 4 * π * ρ / (1 - ρ ^ 2) ^ 3 := by field_simp; norm_num

private lemma integral_sin_sq_div_wcDenom_cube {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ x in -π..π, Real.sin x ^ 2 / (wcDenom ρ x) ^ 3 = π / (1 - ρ ^ 2) ^ 3 := by
  have hden_ne : ∀ x : ℝ, wcDenom ρ x ≠ 0 := fun x ↦ (wcDenom_pos (by linarith) hρ1 x).ne'
  have hftc : ∫ x in -π..π,
      (Real.cos x * wcDenom ρ x - 4 * ρ * Real.sin x ^ 2) / (wcDenom ρ x) ^ 3 = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by
        have hd_den : HasDerivAt (wcDenom ρ) (2 * ρ * Real.sin x) x := by
          unfold wcDenom
          convert ((Real.hasDerivAt_cos x).const_mul (2 * ρ)).const_sub (1 + ρ ^ 2) using 1; ring
        convert (Real.hasDerivAt_sin x).div (hd_den.pow 2) (pow_ne_zero 2 (hden_ne x)) using 1
        dsimp only [Pi.pow_apply]; have hD := hden_ne x
        calc (Real.cos x * wcDenom ρ x - 4 * ρ * Real.sin x ^ 2) / (wcDenom ρ x) ^ 3
            = ((Real.cos x * wcDenom ρ x - 4 * ρ * Real.sin x ^ 2) * wcDenom ρ x) /
                ((wcDenom ρ x) ^ 3 * wcDenom ρ x) := (mul_div_mul_right _ _ hD).symm
          _ = (Real.cos x * (wcDenom ρ x) ^ 2 -
                Real.sin x * (↑2 * (wcDenom ρ x) ^ (2 - 1) * (2 * ρ * Real.sin x))) /
                ((wcDenom ρ x) ^ 2) ^ 2 := by ring)
      (intervalIntegrable_wcDenom (by linarith) hρ1 (by unfold wcDenom; fun_prop) 3)]
    simp [Real.sin_pi]
  rw [show (fun x ↦ (Real.cos x * wcDenom ρ x - 4 * ρ * Real.sin x ^ 2) / (wcDenom ρ x) ^ 3) =
      fun x ↦ Real.cos x / (wcDenom ρ x) ^ 2 - (4 * ρ) * (Real.sin x ^ 2 / (wcDenom ρ x) ^ 3) from
      funext fun x ↦ by have hd := hden_ne x; field_simp,
    intervalIntegral.integral_sub
      (intervalIntegrable_wcDenom (by linarith) hρ1 Real.continuous_cos 2)
      ((intervalIntegrable_wcDenom (by linarith) hρ1 (by fun_prop) 3).const_mul _),
    intervalIntegral.integral_const_mul,
    (integral_one_div_and_cos_div_wcDenom_sq hρ0 hρ1).2] at hftc
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have hρne : ρ ≠ 0 := hρ0.ne'
  calc ∫ x in -π..π, Real.sin x ^ 2 / (wcDenom ρ x) ^ 3
      = ((4 * ρ) * ∫ x in -π..π, Real.sin x ^ 2 / (wcDenom ρ x) ^ 3) / (4 * ρ) := by field_simp
    _ = (4 * π * ρ / (1 - ρ ^ 2) ^ 3) / (4 * ρ) := by congr 1; linarith
    _ = π / (1 - ρ ^ 2) ^ 3 := by field_simp

/-- The `(μ, μ)` entry of the wrapped Cauchy Fisher information equals the expected squared
location score for `γ > 0` (`ρ = exp (-γ)`). -/
theorem integral_wrappedCauchy_score_mu_sq (m : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) :
    let ρ := Real.exp (-(γ : ℝ))
    ∫ θ, (-(2 * ρ * Real.sin_periodic.lift (θ - m)) /
        (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m))) ^ 2
      ∂wrappedCauchyMeasure m γ = (wrappedCauchyFisherInfo ρ) 0 0 := by
  intro ρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hγ))
  rw [integral_wrappedCauchyMeasure_sub m hγ
    (fun α : AddCircle (2 * π) ↦ (-(2 * ρ * Real.sin_periodic.lift α) /
      (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α)) ^ 2)]
  have hcongr :
      (∫ x in -π..π,
          (-(2 * ρ * Real.sin_periodic.lift (x : AddCircle (2 * π))) /
              (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (x : AddCircle (2 * π)))) ^ 2 *
            ((1 - ρ ^ 2) / wcDenom ρ x)) =
        (4 * ρ ^ 2 * (1 - ρ ^ 2)) * ∫ x in -π..π, Real.sin x ^ 2 / (wcDenom ρ x) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Function.Periodic.lift_coe]
    have hd := (wcDenom_pos (by linarith) hρ1 x).ne'; dsimp only [wcDenom] at hd ⊢; field_simp; ring
  rw [hcongr, integral_sin_sq_div_wcDenom_cube hρ0 hρ1]
  simp only [wrappedCauchyFisherInfo_apply, Matrix.cons_val_zero]
  have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  field_simp; norm_num

/-- The `(μ, ρ)` off-diagonal entry of the wrapped Cauchy Fisher information vanishes: the location
and concentration scores are uncorrelated for `γ > 0` (`ρ = exp (-γ)`). -/
theorem integral_wrappedCauchy_score_mu_mul_rho (m : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) :
    let ρ := Real.exp (-(γ : ℝ))
    ∫ θ, (-(2 * ρ * Real.sin_periodic.lift (θ - m)) /
          (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m))) *
        (-(2 * ρ) / (1 - ρ ^ 2) -
          2 * (ρ - Real.cos_periodic.lift (θ - m)) /
            (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m)))
      ∂wrappedCauchyMeasure m γ = (wrappedCauchyFisherInfo ρ) 0 1 := by
  intro ρ
  rw [integral_wrappedCauchyMeasure_sub m hγ
      (fun α : AddCircle (2 * π) ↦ (-(2 * ρ * Real.sin_periodic.lift α) /
          (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α)) *
        (-(2 * ρ) / (1 - ρ ^ 2) -
          2 * (ρ - Real.cos_periodic.lift α) /
            (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α))),
    intervalIntegral_pi_eq_zero_of_odd fun x ↦ by
      dsimp only [wcDenom]
      simp only [Function.Periodic.lift_coe, Real.sin_neg, Real.cos_neg]; ring,
    mul_zero]
  simp [wrappedCauchyFisherInfo_apply]

/-- The `(ρ, ρ)` entry of the wrapped Cauchy Fisher information equals the expected squared
concentration score for `γ > 0` (`ρ = exp (-γ)`). -/
theorem integral_wrappedCauchy_score_rho_sq (m : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) :
    let ρ := Real.exp (-(γ : ℝ))
    ∫ θ, (-(2 * ρ) / (1 - ρ ^ 2) -
        2 * (ρ - Real.cos_periodic.lift (θ - m)) /
          (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m))) ^ 2
      ∂wrappedCauchyMeasure m γ = (wrappedCauchyFisherInfo ρ) 1 1 := by
  intro ρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hγ))
  rw [integral_wrappedCauchyMeasure_sub m hγ
    (fun α : AddCircle (2 * π) ↦ (-(2 * ρ) / (1 - ρ ^ 2) -
      2 * (ρ - Real.cos_periodic.lift α) /
        (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α)) ^ 2)]
  have hden_x_ne : ∀ x : ℝ, wcDenom ρ x ≠ 0 := fun x ↦ (wcDenom_pos (by linarith) hρ1 x).ne'
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)).ne'
  have hint_inv1 : IntervalIntegrable (fun x ↦ (wcDenom ρ x)⁻¹) volume (-π) π := by
    simpa [one_div] using
      intervalIntegrable_wcDenom (by linarith) hρ1 (continuous_const (y := (1 : ℝ))) 1
  rw [show (fun x : ℝ ↦
        (-(2 * ρ) / (1 - ρ ^ 2) -
            2 * (ρ - Real.cos_periodic.lift (x : AddCircle (2 * π))) /
              (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (x : AddCircle (2 * π)))) ^ 2 *
          ((1 - ρ ^ 2) / wcDenom ρ x)) =
      fun x : ℝ ↦
        (4 / (1 - ρ ^ 2)) * (wcDenom ρ x)⁻¹ -
          (4 * (1 - ρ ^ 2)) * (Real.sin x ^ 2 / (wcDenom ρ x) ^ 3) from
      funext fun x ↦ by
        simp only [Function.Periodic.lift_coe]; have hd := hden_x_ne x
        dsimp only [wcDenom] at hd ⊢; rw [Real.sin_sq x]; field_simp; ring,
    intervalIntegral.integral_sub (hint_inv1.const_mul _)
      ((intervalIntegrable_wcDenom (by linarith) hρ1 (by fun_prop) 3).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div_wcDenom hρ0 hρ1, integral_sin_sq_div_wcDenom_cube hρ0 hρ1]
  simp only [mul_inv_rev, Fin.isValue, wrappedCauchyFisherInfo_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h2π : (2 * π) ≠ 0 := two_pi_pos.ne'
  field_simp; ring

private def wrappedCauchyScoreFun (m : AddCircle (2 * π)) (ρ : ℝ) :
    Fin 2 → AddCircle (2 * π) → ℝ :=
  ![fun θ ↦ 2 * ρ * Real.sin_periodic.lift (θ - m) /
      (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m)),
    fun θ ↦ -(2 * ρ) / (1 - ρ ^ 2) -
      2 * (ρ - Real.cos_periodic.lift (θ - m)) /
        (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m))]

private lemma continuous_wrappedCauchyScoreFun (m : AddCircle (2 * π)) {ρ : ℝ}
    (hρ0 : -1 < ρ) (hρ1 : ρ < 1) (i : Fin 2) :
    Continuous (wrappedCauchyScoreFun m ρ i) := by
  have hden_cont : Continuous fun θ : AddCircle (2 * π) ↦
      1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m) :=
    continuous_const.sub (continuous_const.mul (continuous_cos_periodic_lift_sub m))
  have hden_ne : ∀ θ : AddCircle (2 * π),
      1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - m) ≠ 0 := fun θ ↦
    (wcDenom_lift_pos hρ0 hρ1 _).ne'
  fin_cases i
  · exact (continuous_const.mul (continuous_sin_periodic_lift_sub m)).div hden_cont hden_ne
  · exact continuous_const.sub
      ((continuous_const.mul (continuous_const.sub (continuous_cos_periodic_lift_sub m))).div
        hden_cont hden_ne)

/-- The continuous linear score operator `(Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (wrappedCauchyMeasure m γ)` of
the wrapped Cauchy model in the `(μ, ρ)` parameterization (`ρ = exp (-γ)`). -/
def wrappedCauchyScoreOp (m : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (wrappedCauchyMeasure m γ) :=
  let ρ := Real.exp (-(γ : ℝ))
  continuousCircleScoreOp (wrappedCauchyMeasure m γ) (wrappedCauchyScoreFun m ρ)
    (continuous_wrappedCauchyScoreFun m (by linarith [Real.exp_pos (-(γ : ℝ))])
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hγ))))

/-- The wrapped Cauchy family in the `(μ, ρ)` parameterization
`(μ, ρ) ↦ wrappedCauchyMeasure (μ : AddCircle (2 * π)) (Real.toNNReal (-Real.log ρ))` is
differentiable in quadratic mean at every `(μ₀, exp (-γ))` with `γ > 0`. -/
theorem hasLinearScoreOpAt_wrappedCauchy (μ₀ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ) :
    let θ₀ : Fin 2 → ℝ := ![μ₀, Real.exp (-(γ : ℝ))]
    have hP0 :
        wrappedCauchyMeasure (θ₀ 0 : AddCircle (2 * π)) (Real.toNNReal (-Real.log (θ₀ 1))) =
          wrappedCauchyMeasure (μ₀ : AddCircle (2 * π)) γ := by
      simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_exp, neg_neg,
        Real.toNNReal_coe]
    InformationTheory.HasLinearScoreOpAt
      (fun θ : Fin 2 → ℝ ↦
        wrappedCauchyMeasure (θ 0 : AddCircle (2 * π)) (Real.toNNReal (-Real.log (θ 1))))
      θ₀ (hP0 ▸ wrappedCauchyScoreOp (μ₀ : AddCircle (2 * π)) hγ) := by
  intro θ₀ hP0
  let ρ₀ : ℝ := Real.exp (-(γ : ℝ))
  have hρ₀_pos : 0 < ρ₀ := Real.exp_pos _
  have hρ₀_lt : ρ₀ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hγ))
  let δ : ℝ := min (ρ₀ / 2) ((1 - ρ₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hρ₀_pos) (half_pos (sub_pos.mpr hρ₀_lt))
  have hρ_bounds : ∀ θ ∈ Metric.closedBall θ₀ δ, 0 < θ 1 ∧ θ 1 < 1 := by
    intro θ hθ; rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h1 : |θ 1 - ρ₀| ≤ δ := by simpa [θ₀] using (norm_le_pi_norm (θ - θ₀) 1).trans hθ
    obtain ⟨hlo, hhi⟩ := abs_le.mp h1
    exact ⟨by linarith [min_le_left (ρ₀ / 2) ((1 - ρ₀) / 2)],
      by linarith [min_le_right (ρ₀ / 2) ((1 - ρ₀) / 2)]⟩
  have hγ_of_mem : ∀ θ ∈ Metric.closedBall θ₀ δ,
      0 < Real.toNNReal (-Real.log (θ 1)) ∧
        Real.exp (-((Real.toNNReal (-Real.log (θ 1)) : ℝ≥0) : ℝ)) = θ 1 := by
    intro θ hθ; obtain ⟨h0, h1⟩ := hρ_bounds θ hθ
    have hlog : Real.log (θ 1) < 0 := Real.log_neg h0 h1
    refine ⟨Real.toNNReal_pos.mpr (neg_pos.mpr hlog), ?_⟩
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hlog.le), neg_neg, Real.exp_log h0]
  let p : (Fin 2 → ℝ) → AddCircle (2 * π) → ℝ :=
    fun θ x ↦ (1 - (θ 1) ^ 2) /
      (1 + (θ 1) ^ 2 - 2 * (θ 1) * Real.cos_periodic.lift (x - (θ 0 : AddCircle (2 * π))))
  let s_field : Fin 2 → (Fin 2 → ℝ) × AddCircle (2 * π) → ℝ :=
    fun i q ↦ wrappedCauchyScoreFun (q.1 0 : AddCircle (2 * π)) (q.1 1) i q.2
  have hp_eq_pdf : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π),
      p θ x = wrappedCauchyPDFReal (θ 0 : AddCircle (2 * π))
        (Real.toNNReal (-Real.log (θ 1))) x := by
    intro θ hθ x; obtain ⟨_, hexp⟩ := hγ_of_mem θ hθ; dsimp only [p]
    rw [wrappedCauchyPDFReal_apply, hexp, angle_cos_eq_cos_periodic_lift]
  have hdiff_q : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦
      q.2 - ((q.1 0 : ℝ) : AddCircle (2 * π)) :=
    continuous_snd.sub
      (QuotientAddGroup.continuous_mk.comp ((continuous_apply 0).comp continuous_fst))
  have hcos_q : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦
      Real.cos_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π))) :=
    continuous_cos_periodic_lift.comp hdiff_q
  have hsin_q : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦
      Real.sin_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π))) :=
    continuous_sin_periodic_lift.comp hdiff_q
  have h1_q : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦ q.1 1 :=
    (continuous_apply 1).comp continuous_fst
  have hden_cont_q : Continuous fun q : (Fin 2 → ℝ) × AddCircle (2 * π) ↦
      1 + (q.1 1) ^ 2 - 2 * (q.1 1) * Real.cos_periodic.lift (q.2 -
        (q.1 0 : AddCircle (2 * π))) :=
    (continuous_const.add (h1_q.pow 2)).sub ((continuous_const.mul h1_q).mul hcos_q)
  have hden_ne_q : ∀ q ∈ Metric.closedBall θ₀ δ ×ˢ (Set.univ : Set (AddCircle (2 * π))),
      1 + (q.1 1) ^ 2 -
        2 * (q.1 1) * Real.cos_periodic.lift (q.2 - (q.1 0 : AddCircle (2 * π))) ≠ 0 := by
    intro q hq; obtain ⟨h0, h1⟩ := hρ_bounds q.1 hq.1
    exact (wcDenom_lift_pos (by linarith) h1 _).ne'
  have hs0 : ContinuousOn (s_field 0) (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
    dsimp only [s_field, wrappedCauchyScoreFun, Matrix.cons_val_zero]
    exact (((continuous_const (y := (2 : ℝ))).mul h1_q).mul hsin_q).continuousOn.div
      hden_cont_q.continuousOn hden_ne_q
  have hs1 : ContinuousOn (s_field 1) (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
    dsimp only [s_field, wrappedCauchyScoreFun, Matrix.cons_val_one]
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.mul h1_q).neg.continuousOn.div
        (continuous_const.sub (h1_q.pow 2)).continuousOn fun q hq ↦ by
          obtain ⟨h0, h1⟩ := hρ_bounds q.1 hq.1
          exact (sub_pos.mpr (pow_lt_one₀ h0.le h1 two_ne_zero)).ne'
    · exact (continuous_const.mul (h1_q.sub hcos_q)).continuousOn.div
        hden_cont_q.continuousOn hden_ne_q
  have hs_cont : ∀ i : Fin 2, ContinuousOn (s_field i) (Metric.closedBall θ₀ δ ×ˢ Set.univ) := by
    intro i; fin_cases i
    · exact hs0
    · exact hs1
  refine hasLinearScoreOpAt_of_haar_density
    (fun θ : Fin 2 → ℝ ↦
      wrappedCauchyMeasure (θ 0 : AddCircle (2 * π)) (Real.toNNReal (-Real.log (θ 1))))
    p θ₀ hδ s_field
    (fun θ hθ ↦ by
      have hθ_cb := Metric.ball_subset_closedBall hθ
      rw [wrappedCauchyMeasure_eq_withDensity_ofReal _ (hγ_of_mem θ hθ_cb).1]
      congr 1; ext x; exact congrArg ENNReal.ofReal (hp_eq_pdf θ hθ_cb x).symm)
    (fun θ hθ x ↦ by rw [hp_eq_pdf θ hθ x]; exact wrappedCauchyPDFReal_pos _ (hγ_of_mem θ hθ).1 x)
    ((continuous_const.sub (h1_q.pow 2)).continuousOn.div hden_cont_q.continuousOn hden_ne_q)
    (fun θ hθ ↦ by
      simp_rw [hp_eq_pdf θ hθ]
      exact integral_wrappedCauchyPDFReal _ (hγ_of_mem θ hθ).1)
    hs_cont ?_ inferInstance
    (wrappedCauchyScoreFun (θ₀ 0 : AddCircle (2 * π)) (θ₀ 1))
    (continuous_wrappedCauchyScoreFun _
      (by simp only [θ₀, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith) hρ₀_lt)
    (fun i x ↦ by dsimp [s_field]) ?_
  · intro θ hθ x; obtain ⟨h0, h1⟩ := hρ_bounds θ hθ
    let N : (Fin 2 → ℝ) → ℝ := fun θ' ↦ 1 - (θ' 1) ^ 2
    let D : (Fin 2 → ℝ) → ℝ := fun θ' ↦
      1 + (θ' 1) ^ 2 - 2 * (θ' 1) * Real.cos_periodic.lift (x - (θ' 0 : AddCircle (2 * π)))
    have hN_pos : 0 < N θ := sub_pos.mpr (pow_lt_one₀ h0.le h1 two_ne_zero)
    have hD_pos : 0 < D θ := wcDenom_lift_pos (by linarith) h1 _
    have hp0 := (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt (x := θ)
    have hp1 := (ContinuousLinearMap.proj (R := ℝ) 1).hasFDerivAt (x := θ)
    have hN_fd : HasFDerivAt N ((-2 * θ 1) • ContinuousLinearMap.proj (R := ℝ) 1) θ := by
      refine (((hasFDerivAt_const (1 : ℝ) θ).sub (hp1.mul hp1)).congr_of_eventuallyEq
        (Eventually.of_forall fun θ' ↦ by simp [N, pow_two])).congr_fderiv ?_
      ext v
      simp only [sub_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      ring
    have hD_fd : HasFDerivAt D
        ((-2 * θ 1 * Real.sin_periodic.lift (x - (θ 0 : AddCircle (2 * π)))) •
            ContinuousLinearMap.proj (R := ℝ) 0 +
          (2 * θ 1 - 2 * Real.cos_periodic.lift (x - (θ 0 : AddCircle (2 * π)))) •
            ContinuousLinearMap.proj (R := ℝ) 1) θ := by
      have hcos_fd := (hasDerivAt_cos_periodic_lift_sub_coe x (θ 0)).comp_hasFDerivAt θ hp0
      refine ((((hasFDerivAt_const (1 : ℝ) θ).add (hp1.mul hp1)).sub
        ((hp1.const_mul (2 : ℝ)).mul hcos_fd)).congr_of_eventuallyEq
        (Eventually.of_forall fun θ' ↦ by simp [D, pow_two])).congr_fderiv ?_
      ext v
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        zero_add, Function.comp_apply]
      ring
    have hlog_fd := ((hN_fd.log hN_pos.ne').sub (hD_fd.log hD_pos.ne')).congr_of_eventuallyEq (by
      filter_upwards [hN_fd.continuousAt.eventually (Ioi_mem_nhds hN_pos),
        hD_fd.continuousAt.eventually (Ioi_mem_nhds hD_pos)] with θ' hN' hD'
      change Real.log (p θ' x) = Real.log (N θ') - Real.log (D θ')
      exact Real.log_div hN'.ne' hD'.ne')
    refine hlog_fd.congr_fderiv ?_
    rw [Fin.sum_univ_two]
    ext v
    simp only [s_field, wrappedCauchyScoreFun, N, D, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  · apply eq_of_heq
    have hrec : ∀ {μ₁ μ₂ : Measure (AddCircle (2 * π))} (h : μ₁ = μ₂)
        (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ₂), HEq (h ▸ S) S := by
      rintro _ _ rfl S; rfl
    refine (hrec hP0 (wrappedCauchyScoreOp (μ₀ : AddCircle (2 * π)) hγ)).trans ?_
    simp only [wrappedCauchyScoreOp]
    have hμ₀ : θ₀ 0 = μ₀ := rfl
    have hρ₁ : θ₀ 1 = Real.exp (-(γ : ℝ)) := rfl
    have hcong : ∀ {μ₁ μ₂ : Measure (AddCircle (2 * π))} [inst1 : IsFiniteMeasure μ₁]
        [inst2 : IsFiniteMeasure μ₂], μ₁ = μ₂ →
        ∀ (f₁ f₂ : Fin 2 → AddCircle (2 * π) → ℝ) (hf₁ : ∀ i, Continuous (f₁ i))
        (hf₂ : ∀ i, Continuous (f₂ i)), f₁ = f₂ →
        HEq (continuousCircleScoreOp μ₁ f₁ hf₁) (continuousCircleScoreOp μ₂ f₂ hf₂) := by
      rintro μ _ inst1 inst2 rfl f _ hf₁ hf₂ rfl
      rw [Subsingleton.elim inst1 inst2]
    exact hcong hP0.symm _ _ _ _ (by rw [hμ₀, hρ₁])

/-- The Fisher information matrix of `wrappedCauchyScoreOp m hγ` equals
`wrappedCauchyFisherInfo (Real.exp (-(γ : ℝ)))` for `γ > 0`. -/
theorem fisherMatrix_wrappedCauchyScoreOp (m : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) :
    InformationTheory.fisherMatrix (wrappedCauchyScoreOp m hγ) =
      wrappedCauchyFisherInfo (Real.exp (-(γ : ℝ))) := by
  have h00 : InformationTheory.fisherMatrix (wrappedCauchyScoreOp m hγ) 0 0 =
      wrappedCauchyFisherInfo (Real.exp (-(γ : ℝ))) 0 0 := by
    rw [wrappedCauchyScoreOp, fisherMatrix_continuousCircleScoreOp_apply]
    have hsq :
        (fun x : AddCircle (2 * π) ↦
          wrappedCauchyScoreFun m (Real.exp (-(γ : ℝ))) 0 x *
            wrappedCauchyScoreFun m (Real.exp (-(γ : ℝ))) 0 x) =
        fun θ ↦ (-(2 * Real.exp (-(γ : ℝ)) * Real.sin_periodic.lift (θ - m)) /
            (1 + Real.exp (-(γ : ℝ)) ^ 2 -
              2 * Real.exp (-(γ : ℝ)) * Real.cos_periodic.lift (θ - m))) ^ 2 := by
      funext θ; dsimp only [wrappedCauchyScoreFun, Matrix.cons_val_zero]; ring
    rw [hsq, integral_wrappedCauchy_score_mu_sq m hγ]
  have h01 : InformationTheory.fisherMatrix (wrappedCauchyScoreOp m hγ) 0 1 = 0 := by
    rw [wrappedCauchyScoreOp, fisherMatrix_continuousCircleScoreOp_apply]
    have hmul :
        (fun x : AddCircle (2 * π) ↦
          wrappedCauchyScoreFun m (Real.exp (-(γ : ℝ))) 0 x *
            wrappedCauchyScoreFun m (Real.exp (-(γ : ℝ))) 1 x) =
        fun θ ↦ -((-(2 * Real.exp (-(γ : ℝ)) * Real.sin_periodic.lift (θ - m)) /
            (1 + Real.exp (-(γ : ℝ)) ^ 2 -
              2 * Real.exp (-(γ : ℝ)) * Real.cos_periodic.lift (θ - m))) *
          (-(2 * Real.exp (-(γ : ℝ))) / (1 - Real.exp (-(γ : ℝ)) ^ 2) -
            2 * (Real.exp (-(γ : ℝ)) - Real.cos_periodic.lift (θ - m)) /
              (1 + Real.exp (-(γ : ℝ)) ^ 2 -
                2 * Real.exp (-(γ : ℝ)) * Real.cos_periodic.lift (θ - m)))) := by
      funext θ; dsimp only [wrappedCauchyScoreFun, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hmul, integral_neg, integral_wrappedCauchy_score_mu_mul_rho m hγ]
    simp [wrappedCauchyFisherInfo_apply]
  have h10 : InformationTheory.fisherMatrix (wrappedCauchyScoreOp m hγ) 1 0 = 0 := by
    have ht := congrFun
      (congrFun (InformationTheory.fisherMatrix_transpose (wrappedCauchyScoreOp m hγ)) 0) 1
    rw [Matrix.transpose_apply, h01] at ht
    exact ht
  have h11 : InformationTheory.fisherMatrix (wrappedCauchyScoreOp m hγ) 1 1 =
      wrappedCauchyFisherInfo (Real.exp (-(γ : ℝ))) 1 1 := by
    rw [wrappedCauchyScoreOp, fisherMatrix_continuousCircleScoreOp_apply]
    have hsq :
        (fun x : AddCircle (2 * π) ↦
          wrappedCauchyScoreFun m (Real.exp (-(γ : ℝ))) 1 x *
            wrappedCauchyScoreFun m (Real.exp (-(γ : ℝ))) 1 x) =
        fun θ ↦ (-(2 * Real.exp (-(γ : ℝ))) / (1 - Real.exp (-(γ : ℝ)) ^ 2) -
            2 * (Real.exp (-(γ : ℝ)) - Real.cos_periodic.lift (θ - m)) /
              (1 + Real.exp (-(γ : ℝ)) ^ 2 -
                2 * Real.exp (-(γ : ℝ)) * Real.cos_periodic.lift (θ - m))) ^ 2 := by
      funext θ; dsimp only [wrappedCauchyScoreFun, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rw [hsq, integral_wrappedCauchy_score_rho_sq m hγ]
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · simpa using h01
  · simpa using h10
  · exact h11

/-- The wrapped Cauchy Fisher information matrix `wrappedCauchyFisherInfo ρ` is strictly positive
definite for `ρ ∈ (0, 1)`. -/
theorem posDef_wrappedCauchyFisherInfo {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (wrappedCauchyFisherInfo ρ).PosDef := by
  have h1ρ : 0 < (1 - ρ ^ 2) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 two_ne_zero))
  have ha : 0 < 2 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2 := by positivity
  have hd : 0 < 2 / (1 - ρ ^ 2) ^ 2 := by positivity
  simpa [wrappedCauchyFisherInfo_def] using posDef_diag2 ha hd

/-- The wrapped Cauchy Fisher information matrix `wrappedCauchyFisherInfo ρ` is positive
semidefinite for `ρ ∈ (0, 1)`. -/
theorem posSemidef_wrappedCauchyFisherInfo {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (wrappedCauchyFisherInfo ρ).PosSemidef :=
  (posDef_wrappedCauchyFisherInfo hρ0 hρ1).posSemidef

/-- Location identifiability of the wrapped Cauchy family at fixed scale `γ : ℝ≥0`. -/
theorem injective_wrappedCauchyMeasure_loc (γ : ℝ≥0) :
    Function.Injective fun m : AddCircle (2 * π) ↦ wrappedCauchyMeasure m γ := by
  intro m₁ m₂ hmeas
  dsimp only at hmeas
  have hf1 := integral_fourier_wrappedCauchyMeasure m₁ γ 1
  have hf2 := integral_fourier_wrappedCauchyMeasure m₂ γ 1
  rw [hmeas] at hf1
  have hprod : fourier (1 : ℤ) m₁ * (Real.exp (-((γ : ℝ) * |(1 : ℝ)|)) : ℂ) =
      fourier (1 : ℤ) m₂ * (Real.exp (-((γ : ℝ) * |(1 : ℝ)|)) : ℂ) := by
    simpa using hf1.symm.trans hf2
  have hexp_ne : (Real.exp (-((γ : ℝ) * |(1 : ℝ)|)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact fourier_one_injective (mul_right_cancel₀ hexp_ne hprod)

/-- Joint parameter identifiability of the wrapped Cauchy family on
`AddCircle (2 * π) × (0, ∞)`. -/
theorem injective_wrappedCauchyMeasure :
    Function.Injective fun p : AddCircle (2 * π) × Ioi (0 : ℝ≥0) ↦
      wrappedCauchyMeasure p.1 p.2.1 := by
  rintro ⟨m₁, ⟨γ₁, _⟩⟩ ⟨m₂, ⟨γ₂, _⟩⟩ hmeas
  dsimp only at hmeas
  have hnorm1 := norm_integral_fourier_one_wrappedCauchyMeasure m₁ γ₁
  have hnorm2 := norm_integral_fourier_one_wrappedCauchyMeasure m₂ γ₂
  rw [hmeas] at hnorm1
  have hγ_eq : γ₁ = γ₂ :=
    NNReal.coe_inj.mp (neg_inj.mp (Real.exp_injective (hnorm1.symm.trans hnorm2)))
  subst hγ_eq
  have hm_eq : m₁ = m₂ := injective_wrappedCauchyMeasure_loc γ₁ hmeas
  subst hm_eq; rfl

end Papers.arxiv_2510_18367
