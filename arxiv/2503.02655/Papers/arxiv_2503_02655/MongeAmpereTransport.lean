module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noémie C. Combe, "Quantum Geometry insights
   in Deep Learning", arXiv:2503.02655 (v1), https://arxiv.org/abs/2503.02655. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Convex.Deriv

/-!
# Optimal Transport Pushforwards and the Monge–Ampère Equation

Formalizes the optimal transport and Monge–Ampère density equations from Section 3.1 of Combe,
*Quantum Geometry insights in Deep Learning* (`arXiv:2503.02655v1`), under standard Lean axioms:

* Empirical data distributions $P_{\mathrm{data}} = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ as
  probability measures (`IsProbabilityMeasure`).
* Pushforward generative distributions $P_\theta = T_\# P_{\mathrm{latent}}$ (`Measure.map T P`).
* Jacobian change-of-variables law $\rho_0(x) = \rho_1(T(x)) |\det DT(x)|$ and its equivalence
  with pushforward of measures with densities on measurable domains.
* The real Monge–Ampère equation $\det(D^2 \phi(x)) = \rho_0(x) / \rho_1(\nabla \phi(x))$ when
  the transport map $T = \nabla \phi$ is the gradient of a $C^2$ convex potential $\phi$.

## Main declarations

* `Papers.arxiv_2503_02655.empiricalMeasure`: Empirical measure
  $\frac{1}{N} \sum_{i=1}^N \delta_{x_i}$.
* `Papers.arxiv_2503_02655.generatedMeasure`: Pushforward generative measure $T_\# P$.
* `Papers.arxiv_2503_02655.lintegral_pushforward_density_eq`: Change-of-variables pushforward
  identity under $\rho_0(x) = \rho_1(T(x)) |\det DT(x)|$.
* `Papers.arxiv_2503_02655.hessianOperator`: Hessian linear operator
  $D^2 \phi(x) = D(\nabla \phi)(x)$.
* `Papers.arxiv_2503_02655.mongeAmpere_density_eq`: Real Monge–Ampère density equation for
  $C^2$ convex potentials $\phi$.
* `Papers.arxiv_2503_02655.det_hessian_eq_density_ratio`: Ratio form
  $\det(D^2 \phi(x)) = \rho_0(x) / \rho_1(\nabla \phi(x))$.

## Source correspondence

* `main.tex`, Section 3.1 (`Monge–Ampère Equations in Deep
  Learning`, lines 182–272, Eqs. (1)–(6)) and Section 4 (line 508).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_02655

/-! ### Empirical Data Distribution and Pushforward Generative Models -/

section GenerativeMeasures

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Empirical data distribution $P_{\mathrm{data}} = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ for a
sample family `x : Fin N → X`. -/
@[expose] noncomputable def empiricalMeasure {N : ℕ} (x : Fin N → X) : Measure X :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (x i)

lemma empiricalMeasure_def {N : ℕ} (x : Fin N → X) :
    empiricalMeasure x = ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (x i) := rfl

/-- For `N ≥ 1`, the empirical measure `empiricalMeasure x` is a probability measure. -/
instance isProbabilityMeasure_empiricalMeasure {N : ℕ} [NeZero N] (x : Fin N → X) :
    IsProbabilityMeasure (empiricalMeasure x) where
  measure_univ := by
    simp [empiricalMeasure, ENNReal.inv_mul_cancel, NeZero.ne N]

/-- Pushforward generative model $P_\theta = T_\# P_{\mathrm{latent}}$ induced by a transport map
`T : Z → X` and latent measure `P : Measure Z`. -/
@[expose] noncomputable def generatedMeasure (T : Z → X) (P : Measure Z) : Measure X :=
  P.map T

lemma generatedMeasure_def (T : Z → X) (P : Measure Z) :
    generatedMeasure T P = P.map T := rfl

lemma generatedMeasure_apply {T : Z → X} (hT : Measurable T) (P : Measure Z)
    {s : Set X} (hs : MeasurableSet s) :
    generatedMeasure T P s = P (T ⁻¹' s) :=
  Measure.map_apply hT hs

/-- Pushforward of a probability measure under a measurable map is a probability measure. -/
theorem isProbabilityMeasure_generatedMeasure {T : Z → X} (hT : Measurable T)
    (P : Measure Z) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (generatedMeasure T P) where
  measure_univ := by
    rw [generatedMeasure_def, Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ,
      measure_univ]

end GenerativeMeasures

/-! ### Jacobian Change of Variables and the Monge–Ampère Equation -/

section MongeAmperePDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Jacobian pushforward density theorem**: if `T : E → E` is injective and differentiable on a
measurable set `U` with derivative `T'`, and the source density `ρ₀` and target density `ρ₁`
satisfy $\rho_0(x) = \rho_1(T(x)) |\det(T'(x))|$ on `U`, then for every measurable subset
`A ⊆ U`, the `ρ₀`-mass of `A` equals the `ρ₁`-mass of `T '' A`. -/
theorem lintegral_pushforward_density_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {T : E → E} {T' : E → E →L[ℝ] E} {U A : Set E}
    (hA_meas : MeasurableSet A) (hAU : A ⊆ U)
    (hT_diff : ∀ x ∈ U, HasFDerivWithinAt T (T' x) U x)
    (hT_inj : Set.InjOn T U)
    {ρ₀ ρ₁ : E → ℝ≥0∞}
    (hjac : ∀ x ∈ A, ρ₀ x = ρ₁ (T x) * ENNReal.ofReal |(T' x).det|) :
    ∫⁻ y in T '' A, ρ₁ y ∂μ = ∫⁻ x in A, ρ₀ x ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA_meas
    (fun x hx ↦ (hT_diff x (hAU hx)).mono hAU) (hT_inj.mono hAU)]
  refine setLIntegral_congr_fun hA_meas fun x hx ↦ ?_
  rw [hjac x hx, mul_comm]

/-- Hessian linear operator $D^2 \phi(x) = D(\nabla \phi)(x) : E \toL[\mathbb{R}] E$ of a scalar
potential `ϕ : E → ℝ` on a finite-dimensional real inner product space `E`. -/
@[expose] noncomputable def hessianOperator {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (ϕ : F → ℝ) (x : F) : F →L[ℝ] F :=
  fderiv ℝ (gradient ϕ) x

lemma hessianOperator_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (ϕ : F → ℝ) (x : F) :
    hessianOperator ϕ x = fderiv ℝ (gradient ϕ) x := rfl

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace F] [BorelSpace F] in
/-- **Real Monge–Ampère density equation**: when the transport map $T = \nabla \phi$ is the
gradient of a $C^2$ convex potential $\phi$ (so $\det(D^2 \phi(x)) \ge 0$), the Jacobian density
relation $\rho_0(x) = \rho_1(\nabla \phi(x)) |\det(D^2 \phi(x))|$ simplifies to
$\rho_0(x) = \rho_1(\nabla \phi(x)) \cdot \det(D^2 \phi(x))$. -/
theorem mongeAmpere_density_eq {ϕ : F → ℝ} {ρ₀ ρ₁ : F → ℝ} {x : F}
    (hdet_nonneg : 0 ≤ (hessianOperator ϕ x).det)
    (hjac : ρ₀ x = ρ₁ (gradient ϕ x) * |(hessianOperator ϕ x).det|) :
    ρ₀ x = ρ₁ (gradient ϕ x) * (hessianOperator ϕ x).det := by
  rwa [abs_of_nonneg hdet_nonneg] at hjac

omit [MeasurableSpace F] [BorelSpace F] in
/-- Ratio form $\det(D^2 \phi(x)) = \rho_0(x) / \rho_1(\nabla \phi(x))$ of the Monge–Ampère
equation at points where the target density $\rho_1(\nabla \phi(x)) \ne 0$. -/
theorem det_hessian_eq_density_ratio {ϕ : F → ℝ} {ρ₀ ρ₁ : F → ℝ} {x : F}
    (hdet_nonneg : 0 ≤ (hessianOperator ϕ x).det)
    (hjac : ρ₀ x = ρ₁ (gradient ϕ x) * |(hessianOperator ϕ x).det|)
    (hρ₁ : ρ₁ (gradient ϕ x) ≠ 0) :
    (hessianOperator ϕ x).det = ρ₀ x / ρ₁ (gradient ϕ x) := by
  have hma := mongeAmpere_density_eq hdet_nonneg hjac
  rw [hma, mul_div_cancel_left₀ _ hρ₁]

omit [MeasurableSpace F] [BorelSpace F] in
/-- For a differentiable convex potential `ϕ : F → ℝ` whose gradient is differentiable at `x`,
the Hessian quadratic form $\langle D^2 \phi(x) v, v \rangle$ is nonnegative for all $v \in F$. -/
theorem inner_hessianOperator_nonneg_of_convexOn {ϕ : F → ℝ}
    (hϕ_diff : Differentiable ℝ ϕ) (x : F) (hgrad_diff : DifferentiableAt ℝ (gradient ϕ) x)
    (hϕ_conv : ConvexOn ℝ Set.univ ϕ) (v : F) :
    0 ≤ @inner ℝ F _ (hessianOperator ϕ x v) v := by
  let ray : ℝ → F := fun t ↦ x + t • v
  have hray_conv : ConvexOn ℝ Set.univ (ϕ ∘ ray) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hlin : ray (a * s + b * t) = a • ray s + b • ray t := by
      simp only [ray, add_smul, smul_add, smul_smul]
      have h1 : (a + b) • x = x := by rw [hab, one_smul]
      calc x + ((a * s) • v + (b * t) • v)
          = (a + b) • x + ((a * s) • v + (b * t) • v) := by rw [h1]
        _ = a • x + (a * s) • v + (b • x + (b * t) • v) := by
              rw [add_smul]; abel
    change ϕ (ray (a * s + b * t)) ≤ a * ϕ (ray s) + b * ϕ (ray t)
    rw [hlin]
    simpa [smul_eq_mul] using hϕ_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hdiff1 : Differentiable ℝ (ϕ ∘ ray) :=
    hϕ_diff.comp ((differentiable_id.smul_const v).const_add x)
  have hmono : MonotoneOn (deriv (ϕ ∘ ray)) Set.univ :=
    hray_conv.monotoneOn_deriv fun t _ ↦ hdiff1 t
  have hderiv_eq : ∀ t : ℝ, deriv (ϕ ∘ ray) t = @inner ℝ F _ (gradient ϕ (ray t)) v := by
    intro t
    have hray_has : HasDerivAt ray v t := by
      simpa [ray] using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp1 : HasDerivAt (ϕ ∘ ray) (fderiv ℝ ϕ (ray t) v) t := by
      simpa using ((hϕ_diff (ray t)).hasFDerivAt.comp t hray_has.hasFDerivAt).hasDerivAt
    rw [hcomp1.deriv, gradient, InnerProductSpace.toDual_symm_apply]
  have hray0 : HasDerivAt ray v 0 := by
    simpa [ray] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ @inner ℝ F _ (gradient ϕ (ray t)) v)
      (@inner ℝ F _ (hessianOperator ϕ x v) v) 0 := by
    have hgrad0 : HasFDerivAt (gradient ϕ) (hessianOperator ϕ x) (ray 0) := by
      rw [hessianOperator_def]
      simpa [ray] using hgrad_diff.hasFDerivAt
    have h1 := ((innerSL ℝ v).hasFDerivAt.comp (ray 0) hgrad0).comp 0 hray0.hasFDerivAt
    convert h1.hasDerivAt using 1
    · ext t; exact real_inner_comm _ _
    · simp [real_inner_comm]
  have hslope := hcomp.tendsto_slope_zero_right
  refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hle : deriv (ϕ ∘ ray) 0 ≤ deriv (ϕ ∘ ray) t :=
    hmono (Set.mem_univ 0) (Set.mem_univ t) ht.le
  simp only [zero_add, smul_eq_mul]
  rw [← hderiv_eq 0, ← hderiv_eq t]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

end InnerProduct

end MongeAmperePDE

end Papers.arxiv_2503_02655
