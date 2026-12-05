module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Viscous Pressureless Flow with Degenerate Viscosity

Complete formalization (under standard Lean axioms) of Section 4 (Appendix: *Viscous
pressureless flow with degenerate viscosity*, lines 671–726) of Xin Liu, *Viscous pressureless
flows with free boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130v1`.

When the viscosity coefficient depends on density via the power law $\mu(\rho) = \rho^\alpha$
($\alpha > 0$), the Lagrangian momentum balance on a spatial domain $S \subseteq \mathbb{R}$,
$$\rho_0(x)\,\partial_t v(x,t)
  - \partial_x\!\left(\left(\frac{\rho_0(x)}{\partial_x \eta(x,t)}\right)^\alpha
    \frac{\partial_x v(x,t)}{\partial_x \eta(x,t)}\right) = 0,$$
admits exact separation-of-variables self-similar solutions $\eta(x,t) = \sigma(t)\,x$,
$v(x,t) = \sigma'(t)\,x$. Under the spatial profile ordinary differential equation
$x\,\rho_0(x) = -\frac{1}{\alpha}(\rho_0^\alpha)'(x)$, explicit positive profiles exist across all
three exponent regimes ($\alpha > 1$ on $(-1,1)$ with vanishing density and viscosity at the moving
boundary $x = \pm 1$, $\alpha = 1$ Gaussian on $\mathbb{R}$, and $0 < \alpha < 1$ algebraic decay
on $\mathbb{R}$), and the temporal scale $\sigma(t)$ reduces to
$\sigma''(t) - (\sigma^{-\alpha})'(t) = 0$, or equivalently $\sigma'(t) = \sigma(t)^{-\alpha} +
\Gamma$ with invariant $\Gamma = \sigma'(0) - \sigma(0)^{-\alpha}$. For every $\alpha > 0$,
$\sigma_0 > 0$, and
$\sigma_1 \in \mathbb{R}$, we establish unconditional global existence, uniqueness, and $C^\infty$
smoothness on $[0,\infty)$, together with the sharp large-energy ($\Gamma \ge 0$, where
$\sigma(t) \to \infty$ and $\sigma'(t) \to \Gamma$) vs. small-energy ($\Gamma < 0$, where
$\sigma(t) \to (-\Gamma)^{-1/\alpha} \in (0,\infty)$ and $\sigma'(t) \to 0$) asymptotic dichotomy.

## Main declarations

- **Degenerate viscosity & self-similar Lagrangian reduction**:
  `degViscosity`, `degLagrangianResidualOn`, `selfSimilarEta`, `selfSimilarVel`,
  `hasDerivWithinAt_selfSimilarEta_time`, `degLagrangianResidualOn_selfSimilar_eq`.
- **Spatial density profiles across $\alpha > 1$, $\alpha = 1$, and $0 < \alpha < 1$**:
  `SatisfiesDegViscProfileODE`, `satisfiesDegViscProfileODE_iff_deriv`,
  `degViscProfileSuper`, `degViscProfileSuper_pos`, `degViscProfileSuper_rpow_sub_one`,
  `satisfiesDegViscProfileODE_degViscProfileSuper`, `degViscProfileSuper_neg_one`,
  `degViscProfileSuper_one`, `tendsto_degViscProfileSuper_rpow_one`,
  `tendsto_degViscProfileSuper_rpow_neg_one`, `degViscProfileCrit`, `degViscProfileCrit_pos`,
  `satisfiesDegViscProfileODE_degViscProfileCrit`, `degViscProfileSub`, `degViscProfileSub_pos`,
  `degViscProfileSub_zero`, `satisfiesDegViscProfileODE_degViscProfileSub`.
- **Temporal scale ODE, conservation invariant $\Gamma$, and global well-posedness**:
  `degViscGamma`, `degLagrangianResidualOn_selfSimilar_of_profileODE`,
  `derivWithin_eq_rpow_neg_add_degViscGamma_of_second_order`, `IsGlobalDegViscScaleSolution`,
  `IsGlobalDegViscScaleSolution.contDiffOn`, `IsGlobalDegViscScaleSolution.second_order_eq_zero`,
  `IsGlobalDegViscScaleSolution.degLagrangianResidualOn_eq_zero`,
  `eq_of_isGlobalDegViscScaleSolution`, `isGlobalDegViscScaleSolution_of_degViscGamma_eq_zero`,
  `exists_isGlobalDegViscScaleSolution`.
- **Asymptotic dichotomy & initial-data sensitivity witnesses**:
  `tendsto_of_isGlobalDegViscScaleSolution_nonneg`,
  `tendsto_of_isGlobalDegViscScaleSolution_neg`,
  `degVisc_asymptotic_dichotomy_same_initial_density`,
  `benchmark_large_energy_degVisc_super`, `benchmark_small_energy_degVisc_super`.

## Source correspondence

`main.tex`, Section 4 (lines 671–726 of `arXiv:2504.05130v1`):
- Lines 673–680, `\label{dd-vis:001}`: `degViscosity`, `degLagrangianResidualOn`,
  `selfSimilarEta`, `selfSimilarVel`, `hasDerivWithinAt_selfSimilarEta_time`.
- Lines 681–684, `\label{dd-vis:002}`: `degLagrangianResidualOn_selfSimilar_eq`.
- Lines 686–695, `\label{dd-vis:003}`: `SatisfiesDegViscProfileODE`,
  `satisfiesDegViscProfileODE_iff_deriv`, `degViscProfileSuper`, `degViscProfileCrit`,
  `degViscProfileSub`, and their positivity, boundary, and ODE verification theorems.
- Lines 699–706, `\label{dd-vis:005}`:
  `degLagrangianResidualOn_selfSimilar_of_profileODE`,
  `derivWithin_eq_rpow_neg_add_degViscGamma_of_second_order`,
  `IsGlobalDegViscScaleSolution`, `eq_of_isGlobalDegViscScaleSolution`,
  `exists_isGlobalDegViscScaleSolution`.
- Lines 708–726, `\label{dd-vis:006}`: `degViscGamma`,
  `tendsto_of_isGlobalDegViscScaleSolution_nonneg`,
  `tendsto_of_isGlobalDegViscScaleSolution_neg`,
  `degVisc_asymptotic_dichotomy_same_initial_density`,
  `benchmark_large_energy_degVisc_super`, `benchmark_small_energy_degVisc_super`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2504_05130

/-! ### 1. Degenerate Viscosity and Self-Similar Lagrangian Reduction -/

/-- Power-law density-dependent viscosity coefficient $\mu(\rho) = \rho^\alpha$. -/
def degViscosity (α ρ : ℝ) : ℝ := ρ ^ α

theorem degViscosity_def (α : ℝ) : degViscosity α = fun ρ ↦ ρ ^ α := by rfl

@[simp, grind =]
theorem degViscosity_apply (α ρ : ℝ) : degViscosity α ρ = ρ ^ α := by rfl

/-- For any exponent $\alpha \in \mathbb{R}$ and strictly positive density $\rho > 0$, the
degenerate viscosity $\rho^\alpha$ is strictly positive. -/
theorem degViscosity_pos (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < degViscosity α ρ :=
  Real.rpow_pos_of_pos hρ α

/-- For $\alpha > 0$, the degenerate viscosity vanishes at vacuum $\rho = 0$. -/
theorem degViscosity_zero {α : ℝ} (hα : 0 < α) : degViscosity α 0 = 0 :=
  Real.zero_rpow hα.ne'

/-- For $\alpha > 0$, the degenerate viscosity $\mu(\rho) = \rho^\alpha$ converges to $0$ as
$\rho \to 0^+$. -/
theorem tendsto_degViscosity_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (degViscosity α) (𝓝[>] 0) (𝓝 0) := by
  rw [degViscosity_def]
  have hcont : ContinuousAt (fun ρ : ℝ ↦ ρ ^ α) 0 :=
    Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
  simpa only [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Pointwise residual of the one-dimensional Lagrangian momentum equation with degenerate viscosity
$\mu(\rho) = \rho^\alpha$ on a spatial domain $S \subseteq \mathbb{R}$ and time domain
$[0, \infty)$:
$$\rho_0(x)\,\partial_t v(x,t)
  - \partial_x\!\left(\left(\frac{\rho_0(x)}{\partial_x \eta(x,t)}\right)^\alpha
    \frac{\partial_x v(x,t)}{\partial_x \eta(x,t)}\right).$$ -/
def degLagrangianResidualOn (α : ℝ) (S : Set ℝ) (ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ρ₀ x * derivWithin (fun s ↦ v x s) (Set.Ici 0) t -
    derivWithin (fun ξ ↦
      ((ρ₀ ξ / derivWithin (fun z ↦ η z t) S ξ) ^ α) *
        (derivWithin (fun z ↦ v z t) S ξ / derivWithin (fun z ↦ η z t) S ξ)) S x

theorem degLagrangianResidualOn_def (α : ℝ) (S : Set ℝ) (ρ₀ : ℝ → ℝ) (η v : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    degLagrangianResidualOn α S ρ₀ η v x t =
      ρ₀ x * derivWithin (fun s ↦ v x s) (Set.Ici 0) t -
        derivWithin (fun ξ ↦
          ((ρ₀ ξ / derivWithin (fun z ↦ η z t) S ξ) ^ α) *
            (derivWithin (fun z ↦ v z t) S ξ / derivWithin (fun z ↦ η z t) S ξ)) S x := by rfl

/-- Self-similar Lagrangian flow map $\eta(x,t) = \sigma(t)\,x$ driven by a temporal scale factor
$\sigma : \mathbb{R} \to \mathbb{R}$. -/
def selfSimilarEta (σ : ℝ → ℝ) (x t : ℝ) : ℝ := σ t * x

theorem selfSimilarEta_def (σ : ℝ → ℝ) : selfSimilarEta σ = fun x t ↦ σ t * x := by rfl

@[simp, grind =]
theorem selfSimilarEta_apply (σ : ℝ → ℝ) (x t : ℝ) : selfSimilarEta σ x t = σ t * x := by rfl

/-- Self-similar Lagrangian velocity field $v(x,t) = \sigma'(t)\,x$ on $[0, \infty)$, where
$\sigma'(t)$ is the derivative of $\sigma$ within $[0, \infty)$. -/
def selfSimilarVel (σ : ℝ → ℝ) (x t : ℝ) : ℝ := derivWithin σ (Set.Ici 0) t * x

theorem selfSimilarVel_def (σ : ℝ → ℝ) :
    selfSimilarVel σ = fun x t ↦ derivWithin σ (Set.Ici 0) t * x := by rfl

@[simp, grind =]
theorem selfSimilarVel_apply (σ : ℝ → ℝ) (x t : ℝ) :
    selfSimilarVel σ x t = derivWithin σ (Set.Ici 0) t * x := by rfl

/-- Kinematic compatibility $\partial_t \eta(x,t) = v(x,t)$ on $[0, \infty)$ for the self-similar
ansatz $\eta(x,t) = \sigma(t)\,x$, $v(x,t) = \sigma'(t)\,x$. -/
theorem hasDerivWithinAt_selfSimilarEta_time {σ : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hσ : DifferentiableWithinAt ℝ σ (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ selfSimilarEta σ x s) (selfSimilarVel σ x t) (Set.Ici 0) t := by
  simpa only [selfSimilarEta_apply, selfSimilarVel_apply] using hσ.hasDerivWithinAt.mul_const x

private lemma derivWithin_const_mul_on_open {S : Set ℝ} (hS : IsOpen S) {ξ : ℝ} (hξ : ξ ∈ S)
    (c : ℝ) : derivWithin (fun z : ℝ ↦ c * z) S ξ = c := by
  rw [derivWithin_of_mem_nhds (hS.mem_nhds hξ)]
  simp

/-- Separation-of-variables reduction of the degenerate-viscosity Lagrangian momentum residual
for the self-similar ansatz $\eta(x,t) = \sigma(t)\,x$, $v(x,t) = \sigma'(t)\,x$ on any open
spatial domain $S \subseteq \mathbb{R}$:
$$\mathrm{Residual}(x,t) = x\,\rho_0(x)\,\sigma''(t)
  - (\rho_0^\alpha)'(x)\,\frac{\sigma'(t)}{\sigma(t)^{\alpha + 1}}.$$ -/
theorem degLagrangianResidualOn_selfSimilar_eq {α : ℝ} {S : Set ℝ} {ρ₀ σ : ℝ → ℝ} {x t : ℝ}
    (hS : IsOpen S) (hx : x ∈ S) (ht : t ∈ Set.Ici (0 : ℝ)) (hσ : 0 < σ t) (hρ₀ : 0 < ρ₀ x)
    (hρ₀_diff : DifferentiableAt ℝ ρ₀ x)
    (hσ'' : DifferentiableWithinAt ℝ (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t) :
    degLagrangianResidualOn α S ρ₀ (selfSimilarEta σ) (selfSimilarVel σ) x t =
      x * ρ₀ x * derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t -
        deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x * (derivWithin σ (Set.Ici 0) t / (σ t) ^ (α + 1)) := by
  rw [degLagrangianResidualOn_def]
  have ht_deriv : derivWithin (fun s ↦ selfSimilarVel σ x s) (Set.Ici 0) t =
      derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t * x := by
    have hd : HasDerivWithinAt (fun s ↦ derivWithin σ (Set.Ici 0) s * x)
        (derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t * x) (Set.Ici 0) t :=
      hσ''.hasDerivWithinAt.mul_const x
    simpa only [selfSimilarVel_apply] using hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hρ_ev : ∀ᶠ ξ in 𝓝 x, 0 < ρ₀ ξ :=
    hρ₀_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds hρ₀)
  have hS_ev : ∀ᶠ ξ in 𝓝 x, ξ ∈ S := hS.mem_nhds hx
  have hflux_ev :
      (fun ξ ↦ ((ρ₀ ξ / derivWithin (fun z ↦ selfSimilarEta σ z t) S ξ) ^ α) *
          (derivWithin (fun z ↦ selfSimilarVel σ z t) S ξ /
            derivWithin (fun z ↦ selfSimilarEta σ z t) S ξ)) =ᶠ[𝓝 x]
        fun ξ ↦ (ρ₀ ξ) ^ α * (derivWithin σ (Set.Ici 0) t / (σ t) ^ (α + 1)) := by
    filter_upwards [hS_ev, hρ_ev] with ξ hξS hξpos
    have hηx : derivWithin (fun z ↦ selfSimilarEta σ z t) S ξ = σ t := by
      simpa only [selfSimilarEta_apply] using derivWithin_const_mul_on_open hS hξS (σ t)
    have hvx : derivWithin (fun z ↦ selfSimilarVel σ z t) S ξ = derivWithin σ (Set.Ici 0) t := by
      simpa only [selfSimilarVel_apply] using
        derivWithin_const_mul_on_open hS hξS (derivWithin σ (Set.Ici 0) t)
    rw [hηx, hvx, Real.div_rpow hξpos.le hσ.le, Real.rpow_add_one hσ.ne']
    ring
  have hx_deriv :
      derivWithin (fun ξ ↦ ((ρ₀ ξ / derivWithin (fun z ↦ selfSimilarEta σ z t) S ξ) ^ α) *
          (derivWithin (fun z ↦ selfSimilarVel σ z t) S ξ /
            derivWithin (fun z ↦ selfSimilarEta σ z t) S ξ)) S x =
        deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x * (derivWithin σ (Set.Ici 0) t / (σ t) ^ (α + 1)) := by
    rw [derivWithin_of_mem_nhds (hS.mem_nhds hx), hflux_ev.deriv_eq, deriv_mul_const_field]
  rw [ht_deriv, hx_deriv]
  ring

/-! ### 2. Spatial Density Profiles Across All Three Exponent Regimes -/

/-- Spatial profile ordinary differential equation $(\rho_0^\alpha)'(x) = -\alpha\,x\,\rho_0(x)$
with strict positivity $\rho_0(x) > 0$ on a spatial domain $S \subseteq \mathbb{R}$. -/
def SatisfiesDegViscProfileODE (α : ℝ) (S : Set ℝ) (ρ₀ : ℝ → ℝ) : Prop :=
  (∀ x ∈ S, 0 < ρ₀ x) ∧ ∀ x ∈ S, HasDerivAt (fun ξ ↦ (ρ₀ ξ) ^ α) (-α * x * ρ₀ x) x

theorem satisfiesDegViscProfileODE_def (α : ℝ) (S : Set ℝ) (ρ₀ : ℝ → ℝ) :
    SatisfiesDegViscProfileODE α S ρ₀ ↔
      (∀ x ∈ S, 0 < ρ₀ x) ∧ ∀ x ∈ S, HasDerivAt (fun ξ ↦ (ρ₀ ξ) ^ α) (-α * x * ρ₀ x) x := by
  rfl

@[simp, grind =]
theorem satisfiesDegViscProfileODE_iff (α : ℝ) (S : Set ℝ) (ρ₀ : ℝ → ℝ) :
    SatisfiesDegViscProfileODE α S ρ₀ ↔
      (∀ x ∈ S, 0 < ρ₀ x) ∧ ∀ x ∈ S, HasDerivAt (fun ξ ↦ (ρ₀ ξ) ^ α) (-α * x * ρ₀ x) x := by
  rfl

/-- Every solution $\rho_0$ of `SatisfiesDegViscProfileODE α S ρ₀` is strictly positive on $S$. -/
theorem SatisfiesDegViscProfileODE.pos {α : ℝ} {S : Set ℝ} {ρ₀ : ℝ → ℝ}
    (h : SatisfiesDegViscProfileODE α S ρ₀) {x : ℝ} (hx : x ∈ S) : 0 < ρ₀ x :=
  h.1 x hx

/-- Pointwise derivative $(\rho_0^\alpha)'(x) = -\alpha\,x\,\rho_0(x)$ for a solution of
`SatisfiesDegViscProfileODE`. -/
theorem SatisfiesDegViscProfileODE.deriv_rpow {α : ℝ} {S : Set ℝ} {ρ₀ : ℝ → ℝ}
    (h : SatisfiesDegViscProfileODE α S ρ₀) {x : ℝ} (hx : x ∈ S) :
    deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x = -α * x * ρ₀ x :=
  (h.2 x hx).deriv

/-- For $\alpha \ne 0$, any positive solution of `SatisfiesDegViscProfileODE` on an open set $S$ is
automatically differentiable at every $x \in S$. -/
theorem SatisfiesDegViscProfileODE.differentiableAt {α : ℝ} {S : Set ℝ} {ρ₀ : ℝ → ℝ}
    (h : SatisfiesDegViscProfileODE α S ρ₀) (hS : IsOpen S) (hα : α ≠ 0) {x : ℝ} (hx : x ∈ S) :
    DifferentiableAt ℝ ρ₀ x := by
  have hpow : DifferentiableAt ℝ (fun ξ ↦ ((ρ₀ ξ) ^ α) ^ (1 / α)) x := by
    have hpos : (ρ₀ x) ^ α ≠ 0 := (Real.rpow_pos_of_pos (h.pos hx) α).ne'
    exact (h.2 x hx).differentiableAt.rpow_const (Or.inl hpos)
  have hev : (fun ξ ↦ ((ρ₀ ξ) ^ α) ^ (1 / α)) =ᶠ[𝓝 x] ρ₀ := by
    filter_upwards [hS.mem_nhds hx] with ξ hξ
    rw [← Real.rpow_mul (h.pos hξ).le, mul_one_div_cancel hα, Real.rpow_one]
  exact hev.differentiableAt_iff.mp hpow

/-- Equivalence between `SatisfiesDegViscProfileODE` and the rearranged profile equation
$x\,\rho_0(x) = -\frac{1}{\alpha}(\rho_0^\alpha)'(x)$ for $\alpha > 0$. -/
theorem satisfiesDegViscProfileODE_iff_deriv {α : ℝ} {S : Set ℝ} {ρ₀ : ℝ → ℝ} (hα : 0 < α) :
    SatisfiesDegViscProfileODE α S ρ₀ ↔
      (∀ x ∈ S, 0 < ρ₀ x) ∧
        (∀ x ∈ S, DifferentiableAt ℝ (fun ξ ↦ (ρ₀ ξ) ^ α) x) ∧
        ∀ x ∈ S, x * ρ₀ x = -(1 / α) * deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x := by
  have hα_ne : α ≠ 0 := hα.ne'
  constructor
  · rintro ⟨hpos, hderiv⟩
    refine ⟨hpos, fun x hx ↦ (hderiv x hx).differentiableAt, fun x hx ↦ ?_⟩
    rw [(hderiv x hx).deriv]
    field_simp
  · rintro ⟨hpos, hdiff, heq⟩
    refine ⟨hpos, fun x hx ↦ ?_⟩
    have hd := (hdiff x hx).hasDerivAt
    have hval : deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x = -α * x * ρ₀ x := by
      have hx_eq := heq x hx
      calc
        deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x
            = -α * (-(1 / α) * deriv (fun ξ ↦ (ρ₀ ξ) ^ α) x) := by field_simp
        _ = -α * (x * ρ₀ x) := by rw [← hx_eq]
        _ = -α * x * ρ₀ x := by ring
    rwa [hval] at hd

/-- Explicit compactly supported spatial density profile on $(-1, 1)$ for the superlinear regime
$\alpha > 1$:
$$\rho_0(x) = \left(\frac{(\alpha - 1)(1 - x^2)}{2}\right)^{1 / (\alpha - 1)}.$$ -/
def degViscProfileSuper (α x : ℝ) : ℝ := ((α - 1) * (1 - x ^ 2) / 2) ^ (1 / (α - 1))

theorem degViscProfileSuper_def (α : ℝ) :
    degViscProfileSuper α = fun x ↦ ((α - 1) * (1 - x ^ 2) / 2) ^ (1 / (α - 1)) := by rfl

@[simp, grind =]
theorem degViscProfileSuper_apply (α x : ℝ) :
    degViscProfileSuper α x = ((α - 1) * (1 - x ^ 2) / 2) ^ (1 / (α - 1)) := by rfl

/-- Specialization of `degViscProfileSuper` at $\alpha = 2$: $\rho_0(x) = (1 - x^2)/2$. -/
theorem degViscProfileSuper_two (x : ℝ) : degViscProfileSuper 2 x = (1 - x ^ 2) / 2 := by
  rw [degViscProfileSuper_apply]
  norm_num

private lemma super_inner_pos {α x : ℝ} (hα : 1 < α) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < (α - 1) * (1 - x ^ 2) / 2 := by
  have h1 : 0 < α - 1 := sub_pos.mpr hα
  have h2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  positivity

/-- For $\alpha > 1$, `degViscProfileSuper α` is strictly positive on $(-1, 1)$. -/
theorem degViscProfileSuper_pos {α : ℝ} (hα : 1 < α) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < degViscProfileSuper α x := fun _ hx ↦
  Real.rpow_pos_of_pos (super_inner_pos hα hx) _

/-- For $\alpha > 1$ and $x \in (-1, 1)$, `degViscProfileSuper` satisfies the power identity
$\rho_0(x)^{\alpha - 1} = (\alpha - 1)(1 - x^2) / 2$. -/
theorem degViscProfileSuper_rpow_sub_one {α : ℝ} (hα : 1 < α) :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (degViscProfileSuper α x) ^ (α - 1) = (α - 1) * (1 - x ^ 2) / 2 := by
  intro x hx
  have hpos := super_inner_pos hα hx
  have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [degViscProfileSuper_apply, ← Real.rpow_mul hpos.le, one_div_mul_cancel hne, Real.rpow_one]

/-- For $\alpha > 1$, `degViscProfileSuper α` satisfies the spatial profile equation
`SatisfiesDegViscProfileODE α (Set.Ioo (-1) 1) (degViscProfileSuper α)`. -/
theorem satisfiesDegViscProfileODE_degViscProfileSuper {α : ℝ} (hα : 1 < α) :
    SatisfiesDegViscProfileODE α (Set.Ioo (-1) 1) (degViscProfileSuper α) := by
  refine ⟨degViscProfileSuper_pos hα, fun x hx ↦ ?_⟩
  have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  let g : ℝ → ℝ := fun ξ ↦ (α - 1) * (1 - ξ ^ 2) / 2
  have hg_pos : 0 < g x := super_inner_pos hα hx
  have hg_deriv : HasDerivAt g (-(α - 1) * x) x := by
    have hquad : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    convert (hquad.const_mul (α - 1)).div_const 2 using 1
    ring
  have hrpow : HasDerivAt (fun ξ ↦ g ξ ^ (α / (α - 1))) (-α * x * degViscProfileSuper α x) x := by
    convert hg_deriv.rpow_const (p := α / (α - 1)) (Or.inl hg_pos.ne') using 1
    have hexp : α / (α - 1) - 1 = 1 / (α - 1) := by
      field_simp
      ring
    rw [degViscProfileSuper_apply, hexp]
    dsimp only [g]
    field_simp
  have hev : (fun ξ ↦ g ξ ^ (α / (α - 1))) =ᶠ[𝓝 x] fun ξ ↦ (degViscProfileSuper α ξ) ^ α := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with ξ hξ
    have hξpos : 0 ≤ g ξ := (super_inner_pos hα hξ).le
    rw [degViscProfileSuper_apply, ← Real.rpow_mul hξpos, one_div_mul_eq_div]
  exact hrpow.congr_of_eventuallyEq hev.symm

/-- For $\alpha > 1$, `degViscProfileSuper α` vanishes at the left boundary $x = -1$. -/
theorem degViscProfileSuper_neg_one {α : ℝ} (hα : 1 < α) : degViscProfileSuper α (-1) = 0 := by
  have hne : 1 / (α - 1) ≠ 0 := one_div_ne_zero (sub_pos.mpr hα).ne'
  rw [degViscProfileSuper_apply]
  simpa using Real.zero_rpow hne

/-- For $\alpha > 1$, `degViscProfileSuper α` vanishes at the right boundary $x = 1$. -/
theorem degViscProfileSuper_one {α : ℝ} (hα : 1 < α) : degViscProfileSuper α 1 = 0 := by
  have hne : 1 / (α - 1) ≠ 0 := one_div_ne_zero (sub_pos.mpr hα).ne'
  rw [degViscProfileSuper_apply]
  simpa using Real.zero_rpow hne

private lemma continuous_degViscProfileSuper_rpow {α : ℝ} (hα : 1 < α) :
    Continuous (fun x ↦ (degViscProfileSuper α x) ^ α) := by
  have h1 : 0 ≤ 1 / (α - 1) := by
    have hsub : 0 < α - 1 := sub_pos.mpr hα
    positivity
  have h2 : 0 ≤ α := by linarith
  have hinner : Continuous (fun x : ℝ ↦ (α - 1) * (1 - x ^ 2) / 2) := by fun_prop
  have hprof : Continuous (degViscProfileSuper α) := by
    rw [degViscProfileSuper_def]
    exact hinner.rpow_const fun _ ↦ Or.inr h1
  exact hprof.rpow_const fun _ ↦ Or.inr h2

/-- As $x \to 1^-$, the degenerate viscosity factor $\rho_0(x)^\alpha$ of `degViscProfileSuper α`
converges to $0$. -/
theorem tendsto_degViscProfileSuper_rpow_one {α : ℝ} (hα : 1 < α) :
    Tendsto (fun x ↦ (degViscProfileSuper α x) ^ α) (𝓝[<] 1) (𝓝 0) := by
  have h0 : (degViscProfileSuper α 1) ^ α = 0 := by
    rw [degViscProfileSuper_one hα, Real.zero_rpow (by linarith : α ≠ 0)]
  have ht :=
    ((continuous_degViscProfileSuper_rpow hα).continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  rwa [h0] at ht

/-- As $x \to (-1)^+$, the degenerate viscosity factor $\rho_0(x)^\alpha$ of
`degViscProfileSuper α` converges to $0$. -/
theorem tendsto_degViscProfileSuper_rpow_neg_one {α : ℝ} (hα : 1 < α) :
    Tendsto (fun x ↦ (degViscProfileSuper α x) ^ α) (𝓝[>] (-1)) (𝓝 0) := by
  have h0 : (degViscProfileSuper α (-1)) ^ α = 0 := by
    rw [degViscProfileSuper_neg_one hα, Real.zero_rpow (by linarith : α ≠ 0)]
  have ht :=
    ((continuous_degViscProfileSuper_rpow hα).continuousAt (x := -1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (-1)))
  rwa [h0] at ht

/-- Explicit Gaussian spatial density profile on $\mathbb{R}$ for the critical exponent
$\alpha = 1$:
$$\rho_0(x) = \rho_c\,e^{-x^2 / 2}.$$ -/
def degViscProfileCrit (ρ_c x : ℝ) : ℝ := ρ_c * Real.exp (-x ^ 2 / 2)

theorem degViscProfileCrit_def (ρ_c : ℝ) :
    degViscProfileCrit ρ_c = fun x ↦ ρ_c * Real.exp (-x ^ 2 / 2) := by rfl

@[simp, grind =]
theorem degViscProfileCrit_apply (ρ_c x : ℝ) :
    degViscProfileCrit ρ_c x = ρ_c * Real.exp (-x ^ 2 / 2) := by rfl

/-- For $\rho_c > 0$, the Gaussian critical profile `degViscProfileCrit ρ_c` is strictly positive
on all of $\mathbb{R}$. -/
theorem degViscProfileCrit_pos {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    ∀ x : ℝ, 0 < degViscProfileCrit ρ_c x := fun x ↦
  mul_pos hρ (Real.exp_pos (-x ^ 2 / 2))

/-- Value of the Gaussian critical profile `degViscProfileCrit ρ_c` at the origin $x = 0$. -/
theorem degViscProfileCrit_zero (ρ_c : ℝ) : degViscProfileCrit ρ_c 0 = ρ_c := by
  simp [degViscProfileCrit_apply]

/-- For $\rho_c > 0$, `degViscProfileCrit ρ_c` satisfies `SatisfiesDegViscProfileODE 1 Set.univ`
on all of $\mathbb{R}$. -/
theorem satisfiesDegViscProfileODE_degViscProfileCrit {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    SatisfiesDegViscProfileODE 1 Set.univ (degViscProfileCrit ρ_c) := by
  refine ⟨fun x _ ↦ degViscProfileCrit_pos hρ x, fun x _ ↦ ?_⟩
  have harg : HasDerivAt (fun ξ : ℝ ↦ -ξ ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1
    ring
  have hexp : HasDerivAt (degViscProfileCrit ρ_c) (-1 * x * degViscProfileCrit ρ_c x) x := by
    have hexp0 : HasDerivAt (fun ξ ↦ ρ_c * Real.exp (-ξ ^ 2 / 2))
        (-1 * x * degViscProfileCrit ρ_c x) x := by
      convert (harg.exp).const_mul ρ_c using 1
      rw [degViscProfileCrit_apply]
      ring
    rwa [← degViscProfileCrit_def] at hexp0
  simpa only [Real.rpow_one] using hexp

/-- Explicit globally supported spatial density profile on $\mathbb{R}$ for the sublinear regime
$0 < \alpha < 1$:
$$\rho_0(x) = \left(\frac{(1 - \alpha)x^2}{2} + \rho_c^{\alpha - 1}\right)^{-1 / (1 - \alpha)}.$$ -/
def degViscProfileSub (α ρ_c x : ℝ) : ℝ :=
  ((1 - α) * x ^ 2 / 2 + ρ_c ^ (α - 1)) ^ (-1 / (1 - α))

theorem degViscProfileSub_def (α ρ_c : ℝ) :
    degViscProfileSub α ρ_c =
      fun x ↦ ((1 - α) * x ^ 2 / 2 + ρ_c ^ (α - 1)) ^ (-1 / (1 - α)) := by rfl

@[simp, grind =]
theorem degViscProfileSub_apply (α ρ_c x : ℝ) :
    degViscProfileSub α ρ_c x = ((1 - α) * x ^ 2 / 2 + ρ_c ^ (α - 1)) ^ (-1 / (1 - α)) := by rfl

private lemma sub_inner_pos {α ρ_c : ℝ} (hα₁ : α < 1) (hρ : 0 < ρ_c) (x : ℝ) :
    0 < (1 - α) * x ^ 2 / 2 + ρ_c ^ (α - 1) := by
  have h1 : 0 ≤ (1 - α) * x ^ 2 / 2 := by
    have hsub : 0 < 1 - α := sub_pos.mpr hα₁
    positivity
  have h2 : 0 < ρ_c ^ (α - 1) := Real.rpow_pos_of_pos hρ (α - 1)
  linarith

/-- Equivalence of `degViscProfileSub` with the reciprocal-power form
$1 / [(1 - \alpha)x^2/2 + \rho_c^{\alpha - 1}]^{1/(1 - \alpha)}$ for $\alpha < 1$ and
$\rho_c > 0$. -/
theorem degViscProfileSub_eq_one_div {α ρ_c : ℝ} (hα₁ : α < 1) (hρ : 0 < ρ_c) (x : ℝ) :
    degViscProfileSub α ρ_c x =
      1 / (((1 - α) * x ^ 2 / 2 + ρ_c ^ (α - 1)) ^ (1 / (1 - α))) := by
  have hpos := (sub_inner_pos hα₁ hρ x).le
  rw [degViscProfileSub_apply, neg_div, Real.rpow_neg hpos, ← one_div]

/-- For $\alpha < 1$ and $\rho_c > 0$, `degViscProfileSub α ρ_c` is strictly positive on all of
$\mathbb{R}$. -/
theorem degViscProfileSub_pos {α ρ_c : ℝ} (hα₁ : α < 1) (hρ : 0 < ρ_c) :
    ∀ x : ℝ, 0 < degViscProfileSub α ρ_c x := fun x ↦
  Real.rpow_pos_of_pos (sub_inner_pos hα₁ hρ x) _

/-- For $\alpha < 1$ and $\rho_c > 0$, `degViscProfileSub α ρ_c 0 = ρ_c`. -/
theorem degViscProfileSub_zero {α ρ_c : ℝ} (hα₁ : α < 1) (hρ : 0 < ρ_c) :
    degViscProfileSub α ρ_c 0 = ρ_c := by
  have hne : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  rw [degViscProfileSub_apply]
  have h0 : (1 - α) * (0 : ℝ) ^ 2 / 2 + ρ_c ^ (α - 1) = ρ_c ^ (α - 1) := by ring
  rw [h0, ← Real.rpow_mul hρ.le]
  have hexp : (α - 1) * (-1 / (1 - α)) = 1 := by
    field_simp
    ring
  rw [hexp, Real.rpow_one]

/-- For $\alpha < 1$ and $\rho_c > 0$, `degViscProfileSub α ρ_c` satisfies
`SatisfiesDegViscProfileODE α Set.univ` on all of $\mathbb{R}$. -/
theorem satisfiesDegViscProfileODE_degViscProfileSub {α ρ_c : ℝ} (hα₁ : α < 1) (hρ : 0 < ρ_c) :
    SatisfiesDegViscProfileODE α Set.univ (degViscProfileSub α ρ_c) := by
  refine ⟨fun x _ ↦ degViscProfileSub_pos hα₁ hρ x, fun x _ ↦ ?_⟩
  have hne : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  let g : ℝ → ℝ := fun ξ ↦ (1 - α) * ξ ^ 2 / 2 + ρ_c ^ (α - 1)
  have hg_pos : 0 < g x := sub_inner_pos hα₁ hρ x
  have hg_deriv : HasDerivAt g ((1 - α) * x) x := by
    have hquad : HasDerivAt (fun ξ : ℝ ↦ (1 - α) * ξ ^ 2 / 2) ((1 - α) * x) x := by
      convert (((hasDerivAt_pow 2 x).const_mul (1 - α)).div_const 2) using 1
      ring
    exact hquad.add_const (ρ_c ^ (α - 1))
  have hrpow : HasDerivAt (fun ξ ↦ g ξ ^ (-α / (1 - α)))
      (-α * x * degViscProfileSub α ρ_c x) x := by
    convert hg_deriv.rpow_const (p := -α / (1 - α)) (Or.inl hg_pos.ne') using 1
    have hexp : -α / (1 - α) - 1 = -1 / (1 - α) := by
      field_simp
      ring
    rw [degViscProfileSub_apply, hexp]
    dsimp only [g]
    field_simp
  have hfun : (fun ξ ↦ (degViscProfileSub α ρ_c ξ) ^ α) = fun ξ ↦ g ξ ^ (-α / (1 - α)) := by
    ext ξ
    have hξpos : 0 ≤ g ξ := (sub_inner_pos hα₁ hρ ξ).le
    rw [degViscProfileSub_apply, ← Real.rpow_mul hξpos]
    congr 1
    ring
  rwa [hfun]

/-! ### 3. Temporal Scale ODE, Conservation Invariant $\Gamma$, and Global Well-Posedness -/

/-- Conservation invariant $\Gamma := \sigma_1 - \sigma_0^{-\alpha}$ of the degenerate-viscosity
temporal scale equation, where $\sigma_0 = \sigma(0)$ and $\sigma_1 = \sigma'(0)$. -/
def degViscGamma (α σ₀ σ₁ : ℝ) : ℝ := σ₁ - σ₀ ^ (-α)

theorem degViscGamma_def (α σ₀ σ₁ : ℝ) : degViscGamma α σ₀ σ₁ = σ₁ - σ₀ ^ (-α) := by rfl

@[simp, grind =]
theorem degViscGamma_apply (α σ₀ σ₁ : ℝ) : degViscGamma α σ₀ σ₁ = σ₁ - σ₀ ^ (-α) := by rfl

private lemma hasDerivWithinAt_rpow_neg_scale {α : ℝ} {σ : ℝ → ℝ} {t : ℝ} (hσ_pos : 0 < σ t)
    (hσ_diff : DifferentiableWithinAt ℝ σ (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ (σ s) ^ (-α))
      (-α * (derivWithin σ (Set.Ici 0) t / (σ t) ^ (α + 1))) (Set.Ici 0) t := by
  convert hσ_diff.hasDerivWithinAt.rpow_const (p := -α) (Or.inl hσ_pos.ne') using 1
  have hexp : -α - 1 = -(α + 1) := by ring
  rw [hexp, Real.rpow_neg hσ_pos.le]
  ring

/-- Substituting `SatisfiesDegViscProfileODE α S ρ₀` into the self-similar Lagrangian residual on
an open set $S$ factors the residual into $x\,\rho_0(x)\,(\sigma''(t) - (\sigma^{-\alpha})'(t))$. -/
theorem degLagrangianResidualOn_selfSimilar_of_profileODE {α : ℝ} {S : Set ℝ} {ρ₀ σ : ℝ → ℝ}
    {x t : ℝ} (hα : 0 < α) (hS : IsOpen S) (hprof : SatisfiesDegViscProfileODE α S ρ₀)
    (hx : x ∈ S) (ht : t ∈ Set.Ici (0 : ℝ)) (hσ_pos : 0 < σ t)
    (hσ' : DifferentiableWithinAt ℝ σ (Set.Ici 0) t)
    (hσ'' : DifferentiableWithinAt ℝ (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t) :
    degLagrangianResidualOn α S ρ₀ (selfSimilarEta σ) (selfSimilarVel σ) x t =
      x * ρ₀ x * (derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t -
        derivWithin (fun s ↦ (σ s) ^ (-α)) (Set.Ici 0) t) := by
  rw [degLagrangianResidualOn_selfSimilar_eq hS hx ht hσ_pos (hprof.pos hx)
      (hprof.differentiableAt hS hα.ne' hx) hσ'',
    hprof.deriv_rpow hx,
    (hasDerivWithinAt_rpow_neg_scale hσ_pos hσ').derivWithin (uniqueDiffOn_Ici 0 t ht)]
  ring

/-- At any non-origin material point $x \in S \setminus \{0\}$, the self-similar Lagrangian momentum
residual vanishes if and only if the second-order scale ODE
$\sigma''(t) - (\sigma^{-\alpha})'(t) = 0$ holds at $t$. -/
theorem degLagrangianResidualOn_selfSimilar_eq_zero_iff_second_order {α : ℝ} {S : Set ℝ}
    {ρ₀ σ : ℝ → ℝ} {x t : ℝ} (hα : 0 < α) (hS : IsOpen S)
    (hprof : SatisfiesDegViscProfileODE α S ρ₀) (hx : x ∈ S) (hx0 : x ≠ 0)
    (ht : t ∈ Set.Ici (0 : ℝ)) (hσ_pos : 0 < σ t)
    (hσ' : DifferentiableWithinAt ℝ σ (Set.Ici 0) t)
    (hσ'' : DifferentiableWithinAt ℝ (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t) :
    degLagrangianResidualOn α S ρ₀ (selfSimilarEta σ) (selfSimilarVel σ) x t = 0 ↔
      derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t -
        derivWithin (fun s ↦ (σ s) ^ (-α)) (Set.Ici 0) t = 0 := by
  rw [degLagrangianResidualOn_selfSimilar_of_profileODE hα hS hprof hx ht hσ_pos hσ' hσ'']
  have hfactor : x * ρ₀ x ≠ 0 := mul_ne_zero hx0 (hprof.pos hx).ne'
  exact mul_eq_zero.trans (or_iff_right hfactor)

/-- Integrating $\sigma''(t) - (\sigma^{-\alpha})'(t) = 0$ on $[0, \infty)$ yields the first-order
conservation law $\sigma'(t) = \sigma(t)^{-\alpha} + \Gamma$ with
$\Gamma = \sigma'(0) - \sigma(0)^{-\alpha}$. -/
theorem derivWithin_eq_rpow_neg_add_degViscGamma_of_second_order {α : ℝ} {σ : ℝ → ℝ}
    (hσ_pos : ∀ s ∈ Set.Ici (0 : ℝ), 0 < σ s)
    (hσ' : ∀ s ∈ Set.Ici (0 : ℝ), DifferentiableWithinAt ℝ σ (Set.Ici 0) s)
    (hσ'' : ∀ s ∈ Set.Ici (0 : ℝ),
      DifferentiableWithinAt ℝ (derivWithin σ (Set.Ici 0)) (Set.Ici 0) s)
    (hode : ∀ s ∈ Set.Ici (0 : ℝ),
      derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) s -
        derivWithin (fun τ ↦ (σ τ) ^ (-α)) (Set.Ici 0) s = 0)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin σ (Set.Ici 0) t =
      (σ t) ^ (-α) + degViscGamma α (σ 0) (derivWithin σ (Set.Ici 0) 0) := by
  let g : ℝ → ℝ := fun s ↦ derivWithin σ (Set.Ici 0) s - (σ s) ^ (-α)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := by
    intro s hs
    have hd1 := (hσ'' s hs).hasDerivWithinAt
    have hd2 : DifferentiableWithinAt ℝ (fun τ ↦ (σ τ) ^ (-α)) (Set.Ici 0) s :=
      (hσ' s hs).rpow_const (Or.inl (hσ_pos s hs).ne')
    simpa only [hode s hs] using HasDerivWithinAt.fun_sub hd1 hd2.hasDerivWithinAt
  have hg_diff : DifferentiableOn ℝ g (Set.Ici 0) :=
    fun s hs ↦ (hg_deriv s hs).differentiableWithinAt
  have hg_fderiv : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ g (Set.Ici 0) s = 0 := by
    intro s hs
    rw [(hg_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
    simp
  have hconst : g t = g 0 :=
    (convex_Ici 0).is_const_of_fderivWithin_eq_zero hg_diff hg_fderiv ht self_mem_Ici
  dsimp only [g] at hconst
  rw [degViscGamma_apply]
  linarith

/-- Global positive solution on $[0, \infty)$ of the first-order degenerate-viscosity scale initial
value problem $\sigma(0) = \sigma_0$, $\sigma'(t) = \sigma(t)^{-\alpha} + \Gamma$ with
$\Gamma = \sigma_1 - \sigma_0^{-\alpha}$. -/
def IsGlobalDegViscScaleSolution (α σ₀ σ₁ : ℝ) (σ : ℝ → ℝ) : Prop :=
  σ 0 = σ₀ ∧ (∀ t ≥ 0, 0 < σ t) ∧
    ∀ t ≥ 0, HasDerivWithinAt σ ((σ t) ^ (-α) + degViscGamma α σ₀ σ₁) (Set.Ici 0) t

theorem isGlobalDegViscScaleSolution_def (α σ₀ σ₁ : ℝ) (σ : ℝ → ℝ) :
    IsGlobalDegViscScaleSolution α σ₀ σ₁ σ ↔
      σ 0 = σ₀ ∧ (∀ t ≥ 0, 0 < σ t) ∧
        ∀ t ≥ 0, HasDerivWithinAt σ ((σ t) ^ (-α) + degViscGamma α σ₀ σ₁) (Set.Ici 0) t := by
  rfl

@[simp, grind =]
theorem isGlobalDegViscScaleSolution_iff (α σ₀ σ₁ : ℝ) (σ : ℝ → ℝ) :
    IsGlobalDegViscScaleSolution α σ₀ σ₁ σ ↔
      σ 0 = σ₀ ∧ (∀ t ≥ 0, 0 < σ t) ∧
        ∀ t ≥ 0, HasDerivWithinAt σ ((σ t) ^ (-α) + degViscGamma α σ₀ σ₁) (Set.Ici 0) t := by
  rfl

/-- Pointwise evaluation of $\sigma'(t)$ on $[0, \infty)$ for a global scale solution. -/
theorem IsGlobalDegViscScaleSolution.derivWithin_eq {α σ₀ σ₁ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin σ (Set.Ici 0) t = (σ t) ^ (-α) + degViscGamma α σ₀ σ₁ :=
  (hσ.2.2 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Every global scale solution recovers the prescribed initial velocity scale
$\sigma'(0) = \sigma_1$. -/
theorem IsGlobalDegViscScaleSolution.derivWithin_zero {α σ₀ σ₁ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) :
    derivWithin σ (Set.Ici 0) 0 = σ₁ := by
  rw [hσ.derivWithin_eq le_rfl, hσ.1, degViscGamma_apply]
  ring

/-- Every positive solution of `IsGlobalDegViscScaleSolution` on $[0, \infty)$ is $C^\infty$ smooth
on $[0, \infty)$. -/
theorem IsGlobalDegViscScaleSolution.contDiffOn {α σ₀ σ₁ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) :
    ContDiffOn ℝ (⊤ : ℕ∞) σ (Set.Ici 0) := by
  have hdiff : DifferentiableOn ℝ σ (Set.Ici 0) :=
    fun t ht ↦ (hσ.2.2 t ht).differentiableWithinAt
  have heq : Set.EqOn (derivWithin σ (Set.Ici 0))
      (fun t ↦ (σ t) ^ (-α) + degViscGamma α σ₀ σ₁) (Set.Ici 0) :=
    fun t ht ↦ hσ.derivWithin_eq ht
  have hne : ∀ t ∈ Set.Ici (0 : ℝ), σ t ≠ 0 := fun t ht ↦ (hσ.2.1 t ht).ne'
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ m ih =>
    rw [Nat.cast_add_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨hdiff, by simp, ?_⟩
    have hrhs : ContDiffOn ℝ m (fun t ↦ (σ t) ^ (-α) + degViscGamma α σ₀ σ₁) (Set.Ici 0) :=
      (ih.rpow_const_of_ne hne).add contDiffOn_const
    exact hrhs.congr heq

/-- Every solution of `IsGlobalDegViscScaleSolution` is twice differentiable within $[0, \infty)$
and satisfies the second-order ODE $\sigma''(t) - (\sigma^{-\alpha})'(t) = 0$ for all $t \ge 0$. -/
theorem IsGlobalDegViscScaleSolution.second_order_eq_zero {α σ₀ σ₁ : ℝ} {σ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableWithinAt ℝ (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t ∧
      derivWithin (derivWithin σ (Set.Ici 0)) (Set.Ici 0) t -
        derivWithin (fun s ↦ (σ s) ^ (-α)) (Set.Ici 0) t = 0 := by
  have h1 : DifferentiableWithinAt ℝ σ (Set.Ici 0) t := (hσ.2.2 t ht).differentiableWithinAt
  have hrpow : HasDerivWithinAt (fun s ↦ (σ s) ^ (-α))
      (derivWithin (fun s ↦ (σ s) ^ (-α)) (Set.Ici 0) t) (Set.Ici 0) t :=
    (h1.rpow_const (Or.inl (hσ.2.1 t ht).ne')).hasDerivWithinAt
  have hrhs : HasDerivWithinAt (fun s ↦ (σ s) ^ (-α) + degViscGamma α σ₀ σ₁)
      (derivWithin (fun s ↦ (σ s) ^ (-α)) (Set.Ici 0) t) (Set.Ici 0) t := by
    simpa using hrpow.add_const (degViscGamma α σ₀ σ₁)
  have hev : derivWithin σ (Set.Ici 0) =ᶠ[𝓝[Set.Ici 0] t]
      fun s ↦ (σ s) ^ (-α) + degViscGamma α σ₀ σ₁ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hσ.derivWithin_eq hs
  have hd2 : HasDerivWithinAt (derivWithin σ (Set.Ici 0))
      (derivWithin (fun s ↦ (σ s) ^ (-α)) (Set.Ici 0) t) (Set.Ici 0) t :=
    hrhs.congr_of_eventuallyEq hev (hσ.derivWithin_eq ht)
  exact ⟨hd2.differentiableWithinAt,
    sub_eq_zero.mpr (hd2.derivWithin (uniqueDiffOn_Ici 0 t ht))⟩

/-- Any global temporal scale solution `σ` paired with any spatial profile `ρ₀` satisfying
`SatisfiesDegViscProfileODE α S ρ₀` on an open set $S$ produces an exact global solution of the
degenerate-viscosity Lagrangian momentum PDE on $S \times [0, \infty)$. -/
theorem IsGlobalDegViscScaleSolution.degLagrangianResidualOn_eq_zero {α σ₀ σ₁ : ℝ} {S : Set ℝ}
    {ρ₀ σ : ℝ → ℝ} (hα : 0 < α) (hS : IsOpen S) (hprof : SatisfiesDegViscProfileODE α S ρ₀)
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) {x t : ℝ} (hx : x ∈ S) (ht : 0 ≤ t) :
    degLagrangianResidualOn α S ρ₀ (selfSimilarEta σ) (selfSimilarVel σ) x t = 0 := by
  obtain ⟨hd2, hode⟩ := hσ.second_order_eq_zero ht
  rw [degLagrangianResidualOn_selfSimilar_of_profileODE hα hS hprof hx ht (hσ.2.1 t ht)
    (hσ.2.2 t ht).differentiableWithinAt hd2, hode, mul_zero]

/-- For $\alpha > 1$ and any global scale solution `σ`, the Lagrangian viscous stress
$(\rho_0(x)/\eta_x(x,t))^\alpha (v_x(x,t)/\eta_x(x,t))$ vanishes at both moving boundaries
$x \to 1^-$ and $x \to (-1)^+$. -/
theorem IsGlobalDegViscScaleSolution.tendsto_super_viscousStress_boundary {α σ₀ σ₁ : ℝ} {σ : ℝ → ℝ}
    (hα : 1 < α) (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun x ↦
        ((degViscProfileSuper α x /
            derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x) ^ α) *
          (derivWithin (fun z ↦ selfSimilarVel σ z t) (Set.Ioo (-1) 1) x /
            derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x))
      (𝓝[Set.Ioo (-1) 1] 1) (𝓝 0) ∧
    Tendsto (fun x ↦
        ((degViscProfileSuper α x /
            derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x) ^ α) *
          (derivWithin (fun z ↦ selfSimilarVel σ z t) (Set.Ioo (-1) 1) x /
            derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x))
      (𝓝[Set.Ioo (-1) 1] (-1)) (𝓝 0) := by
  have hσt : 0 < σ t := hσ.2.1 t ht
  let c : ℝ := derivWithin σ (Set.Ici 0) t / (σ t) ^ (α + 1)
  have hcongr : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      ((degViscProfileSuper α x /
          derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x) ^ α) *
        (derivWithin (fun z ↦ selfSimilarVel σ z t) (Set.Ioo (-1) 1) x /
          derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x) =
        (degViscProfileSuper α x) ^ α * c := by
    intro x hx
    have hη : derivWithin (fun z ↦ selfSimilarEta σ z t) (Set.Ioo (-1) 1) x = σ t := by
      simpa only [selfSimilarEta_apply] using derivWithin_const_mul_on_open isOpen_Ioo hx (σ t)
    have hv : derivWithin (fun z ↦ selfSimilarVel σ z t) (Set.Ioo (-1) 1) x =
        derivWithin σ (Set.Ici 0) t := by
      simpa only [selfSimilarVel_apply] using
        derivWithin_const_mul_on_open isOpen_Ioo hx (derivWithin σ (Set.Ici 0) t)
    have hρ : 0 ≤ degViscProfileSuper α x := (degViscProfileSuper_pos hα x hx).le
    rw [hη, hv, Real.div_rpow hρ hσt.le]
    dsimp only [c]
    rw [Real.rpow_add_one hσt.ne']
    ring
  constructor
  · have hsub1 : Set.Ioo (-1 : ℝ) 1 ⊆ Set.Iio 1 := fun _ hx ↦ hx.2
    have hlim1 : Tendsto (fun x ↦ (degViscProfileSuper α x) ^ α * c)
        (𝓝[Set.Ioo (-1) 1] 1) (𝓝 0) := by
      have ht := ((tendsto_degViscProfileSuper_rpow_one hα).mono_left
        (nhdsWithin_mono 1 hsub1)).mul_const c
      rwa [zero_mul] at ht
    exact hlim1.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hcongr x hx).symm)
  · have hsub2 : Set.Ioo (-1 : ℝ) 1 ⊆ Set.Ioi (-1) := fun _ hx ↦ hx.1
    have hlim2 : Tendsto (fun x ↦ (degViscProfileSuper α x) ^ α * c)
        (𝓝[Set.Ioo (-1) 1] (-1)) (𝓝 0) := by
      have ht := ((tendsto_degViscProfileSuper_rpow_neg_one hα).mono_left
        (nhdsWithin_mono (-1) hsub2)).mul_const c
      rwa [zero_mul] at ht
    exact hlim2.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hcongr x hx).symm)

/-- **Unconditional uniqueness on $[0, \infty)$**: for $\alpha > 0$, any two global positive
solutions $\sigma, \tau$ of `IsGlobalDegViscScaleSolution α σ₀ σ₁` coincide at every $t \ge 0$. -/
theorem eq_of_isGlobalDegViscScaleSolution {α σ₀ σ₁ : ℝ} (hα : 0 < α) {σ τ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ)
    (hτ : IsGlobalDegViscScaleSolution α σ₀ σ₁ τ) :
    ∀ t ≥ 0, σ t = τ t := by
  let φ : ℝ → ℝ := fun t ↦ (σ t - τ t) ^ 2
  let φ' : ℝ → ℝ := fun t ↦ 2 * (σ t - τ t) * ((σ t) ^ (-α) - (τ t) ^ (-α))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ici 0) t := by
    intro t ht
    have hsub : HasDerivWithinAt (fun s ↦ σ s - τ s) ((σ t) ^ (-α) - (τ t) ^ (-α)) (Set.Ici 0) t :=
      by simpa using HasDerivWithinAt.fun_sub (hσ.2.2 t ht) (hτ.2.2 t ht)
    convert hsub.pow 2 using 1
    dsimp only [φ']
    ring
  have hnonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), φ' t ≤ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hσt : 0 < σ t := hσ.2.1 t ht0
    have hτt : 0 < τ t := hτ.2.1 t ht0
    dsimp only [φ']
    rcases lt_trichotomy (σ t) (τ t) with hlt | heq | hgt
    · have hpow : (τ t) ^ (-α) < (σ t) ^ (-α) :=
        Real.rpow_lt_rpow_of_neg hσt hlt (neg_lt_zero.mpr hα)
      nlinarith
    · simp [heq]
    · have hpow : (σ t) ^ (-α) < (τ t) ^ (-α) :=
        Real.rpow_lt_rpow_of_neg hτt hgt (neg_lt_zero.mpr hα)
      nlinarith
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hanti : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) hnonpos
  intro t ht
  have hle : φ t ≤ φ 0 := hanti self_mem_Ici ht ht
  have hφ0 : φ 0 = 0 := by simp [φ, hσ.1, hτ.1]
  have hsq_le : (σ t - τ t) ^ 2 ≤ 0 := by simpa [φ, hφ0] using hle
  have hsq_eq : (σ t - τ t) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)

/-- Explicit algebraic global solution
$\sigma(t) = (\sigma_0^{\alpha + 1} + (\alpha + 1)t)^{1/(\alpha + 1)}$ when the conservation
invariant $\Gamma = \sigma_1 - \sigma_0^{-\alpha}$ vanishes. -/
theorem isGlobalDegViscScaleSolution_of_degViscGamma_eq_zero {α σ₀ σ₁ : ℝ} (hα : 0 < α)
    (hσ₀ : 0 < σ₀) (hΓ : degViscGamma α σ₀ σ₁ = 0) :
    IsGlobalDegViscScaleSolution α σ₀ σ₁
      (fun t ↦ (σ₀ ^ (α + 1) + (α + 1) * t) ^ (1 / (α + 1))) := by
  have hα1 : 0 < α + 1 := by linarith
  have hinner_pos : ∀ t : ℝ, 0 ≤ t → 0 < σ₀ ^ (α + 1) + (α + 1) * t := by
    intro t ht
    have hbase : 0 < σ₀ ^ (α + 1) := Real.rpow_pos_of_pos hσ₀ (α + 1)
    have hlin : 0 ≤ (α + 1) * t := mul_nonneg hα1.le ht
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [mul_zero, add_zero]
    rw [← Real.rpow_mul hσ₀.le, mul_one_div_cancel hα1.ne', Real.rpow_one]
  · intro t ht
    exact Real.rpow_pos_of_pos (hinner_pos t ht) _
  · intro t ht
    have hpos := hinner_pos t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ σ₀ ^ (α + 1) + (α + 1) * s) (α + 1) t := by
      simpa using ((hasDerivAt_id t).const_mul (α + 1)).const_add (σ₀ ^ (α + 1))
    have hrpow : HasDerivAt (fun s ↦ (σ₀ ^ (α + 1) + (α + 1) * s) ^ (1 / (α + 1)))
        (((σ₀ ^ (α + 1) + (α + 1) * t) ^ (1 / (α + 1))) ^ (-α) + degViscGamma α σ₀ σ₁) t := by
      convert hlin.rpow_const (p := 1 / (α + 1)) (Or.inl hpos.ne') using 1
      rw [hΓ, add_zero, ← Real.rpow_mul hpos.le]
      have hexp : 1 / (α + 1) * -α = 1 / (α + 1) - 1 := by
        field_simp
        ring
      rw [hexp]
      field_simp
    exact hrpow.hasDerivWithinAt

/-! ### 4. Separation-of-Variables ODE Construction and Asymptotic Dichotomy -/

/-- Autonomous separation-of-variables solver on an open convex set $V \subseteq \mathbb{R}$:
if $g$ is continuous and strictly positive on $V$, $y_0 \in V$, and $\int_{y_0}^y g(u)^{-1}\,du$ is
unbounded above as $y$ increases in $V$, then there exists a monotone solution $z$ on $[0, \infty)$
with $z(0) = y_0$, $z(t) \in V$, $z'(t) = g(z(t))$, and image covering all $y \in V$ with
$y_0 \le y$. -/
private lemma exists_strictMono_ode_on_open_convex {V : Set ℝ} {y₀ : ℝ} {g : ℝ → ℝ}
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V) (hy₀ : y₀ ∈ V) (hg_cont : ContinuousOn g V)
    (hg_pos : ∀ y ∈ V, 0 < g y)
    (h_unbdd : ∀ T : ℝ, ∃ y ∈ V, y₀ ≤ y ∧ T ≤ ∫ u in y₀..y, (g u)⁻¹) :
    ∃ z : ℝ → ℝ, z 0 = y₀ ∧ (∀ t ≥ 0, z t ∈ V) ∧ MonotoneOn z (Set.Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt z (g (z t)) (Set.Ici 0) t) ∧
      (∀ y ∈ V, y₀ ≤ y → ∃ T ≥ 0, z T = y) := by
  let F : ℝ → ℝ := fun y ↦ ∫ u in y₀..y, (g u)⁻¹
  have hginv_cont : ContinuousOn (fun u ↦ (g u)⁻¹) V :=
    hg_cont.inv₀ fun u hu ↦ (hg_pos u hu).ne'
  have hF_deriv : ∀ y ∈ V, HasDerivAt F ((g y)⁻¹) y := by
    intro y hy
    have huIcc : Set.uIcc y₀ y ⊆ V := hV_conv.ordConnected.uIcc_subset hy₀ hy
    have hint : IntervalIntegrable (fun u ↦ (g u)⁻¹) volume y₀ y :=
      (hginv_cont.mono huIcc).intervalIntegrable
    have hcontAt : ContinuousAt (fun u ↦ (g u)⁻¹) y :=
      hginv_cont.continuousAt (hV_open.mem_nhds hy)
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ (g u)⁻¹) (𝓝 y) volume :=
      hginv_cont.stronglyMeasurableAtFilter hV_open y hy
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hF_cont : ContinuousOn F V := fun y hy ↦ (hF_deriv y hy).continuousAt.continuousWithinAt
  have hF_mono : StrictMonoOn F V := by
    refine strictMonoOn_of_deriv_pos hV_conv hF_cont fun y hy ↦ ?_
    have hyV : y ∈ V := interior_subset hy
    rw [(hF_deriv y hyV).deriv]
    exact inv_pos.mpr (hg_pos y hyV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀
  let y_low : ℝ := y₀ - ε / 2
  have hy_low_lt : y_low < y₀ := by dsimp only [y_low]; linarith
  have hy_low_mem : y_low ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [y_low]
    rw [abs_of_neg (by linarith)]
    linarith
  have hF_y₀ : F y₀ = 0 := intervalIntegral.integral_same
  let t_low : ℝ := F y_low
  have ht_low_neg : t_low < 0 := by simpa only [t_low, hF_y₀] using hF_mono hy_low_mem hy₀ hy_low_lt
  let W : Set ℝ := V ∩ Set.Ioi y_low
  have hW_open : IsOpen W := hV_open.inter isOpen_Ioi
  have hy₀_W : y₀ ∈ W := ⟨hy₀, hy_low_lt⟩
  have hF_injW : Set.InjOn F W := (hF_mono.mono Set.inter_subset_left).injOn
  have hFW : F '' W = Set.Ioi t_low := by
    ext t
    constructor
    · rintro ⟨y, ⟨hyV, hy_gt⟩, rfl⟩
      exact hF_mono hy_low_mem hyV hy_gt
    · intro ht
      obtain ⟨y_hi, hy_hiV, hy₀_le_hi, ht_le_hi⟩ := h_unbdd (max t 0)
      have hlow_le_hi : y_low ≤ y_hi := hy_low_lt.le.trans hy₀_le_hi
      have hIcc_sub : Set.Icc y_low y_hi ⊆ V := hV_conv.ordConnected.out hy_low_mem hy_hiV
      have ht_gt : F y_low < t := ht
      have ht_mem : t ∈ Set.Icc (F y_low) (F y_hi) :=
        ⟨ht_gt.le, (le_max_left t 0).trans ht_le_hi⟩
      obtain ⟨y, hy_Icc, hFy⟩ :=
        intermediate_value_Icc hlow_le_hi (hF_cont.mono hIcc_sub) ht_mem
      have hy_ne : y ≠ y_low := by
        intro heq
        rw [heq] at hFy
        exact ht_gt.ne hFy
      exact ⟨y, ⟨hIcc_sub hy_Icc, lt_of_le_of_ne hy_Icc.1 hy_ne.symm⟩, hFy⟩
  let z : ℝ → ℝ := Function.invFunOn F W
  have hz_spec : ∀ t ∈ Set.Ioi t_low, z t ∈ W ∧ F (z t) = t := by
    intro t ht
    have hex : ∃ y ∈ W, F y = t := by rwa [← Set.mem_image, hFW]
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hz_left_inv : ∀ y ∈ W, z (F y) = y := fun y hy ↦ hF_injW.leftInvOn_invFunOn hy
  have hz_mono_Ioi : StrictMonoOn z (Set.Ioi t_low) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    obtain ⟨hz₁W, hFz₁⟩ := hz_spec t₁ ht₁
    obtain ⟨hz₂W, hFz₂⟩ := hz_spec t₂ ht₂
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · linarith [congrArg F heq]
    · have hFgt := hF_mono hz₂W.1 hz₁W.1 hgt
      linarith
  have hz_image : z '' Set.Ioi t_low = W := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (hz_spec t ht).1
    · intro hy
      refine ⟨F y, ?_, hz_left_inv y hy⟩
      rw [← hFW]
      exact ⟨y, hy, rfl⟩
  have hz_contAt : ∀ t ∈ Set.Ioi t_low, ContinuousAt z t := by
    intro t ht
    apply hz_mono_Ioi.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds ht)
    rw [hz_image]
    exact hW_open.mem_nhds (hz_spec t ht).1
  have hz_derivAt : ∀ t ∈ Set.Ioi t_low, HasDerivAt z (g (z t)) t := by
    intro t ht
    obtain ⟨hzW, _⟩ := hz_spec t ht
    have hFd : HasDerivAt F ((g (z t))⁻¹) (z t) := hF_deriv (z t) hzW.1
    have hne : (g (z t))⁻¹ ≠ 0 := inv_ne_zero (hg_pos (z t) hzW.1).ne'
    have hev : ∀ᶠ s in 𝓝 t, F (z s) = s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (hz_spec s hs).2
    simpa only [inv_inv] using HasDerivAt.of_local_left_inverse (hz_contAt t ht) hFd hne hev
  have hIci_sub : ∀ t : ℝ, 0 ≤ t → t ∈ Set.Ioi t_low :=
    fun t ht ↦ lt_of_lt_of_le ht_low_neg ht
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hz_left_inv y₀ hy₀_W
    rwa [hF_y₀] at h0
  · intro t ht
    exact (hz_spec t (hIci_sub t ht)).1.1
  · exact (hz_mono_Ioi.mono fun t ht ↦ hIci_sub t ht).monotoneOn
  · intro t ht
    exact (hz_derivAt t (hIci_sub t ht)).hasDerivWithinAt
  · intro y hyV hy₀_le
    have hyW : y ∈ W := ⟨hyV, hy_low_lt.trans_le hy₀_le⟩
    have hFy_nonneg : 0 ≤ F y := by
      rcases eq_or_lt_of_le hy₀_le with rfl | hlt
      · simp [hF_y₀]
      · simpa only [hF_y₀] using (hF_mono hy₀ hyV hlt).le
    exact ⟨F y, hFy_nonneg, hz_left_inv y hyW⟩

/-- Elementary convexity/monotonicity upper bound on $z^{-\alpha}$: for $\alpha > 0$ and $m > 0$,
$z \mapsto z^{-\alpha} + (\alpha m^{-\alpha - 1}) z$ is monotone nondecreasing on $[m, \infty)$. -/
private lemma monotoneOn_rpow_neg_add_linear {α m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    MonotoneOn (fun z ↦ z ^ (-α) + (α * m ^ (-α - 1)) * z) (Set.Ici m) := by
  let k : ℝ → ℝ := fun z ↦ z ^ (-α) + (α * m ^ (-α - 1)) * z
  let k' : ℝ → ℝ := fun z ↦ (-α) * z ^ (-α - 1) + α * m ^ (-α - 1)
  have hk_deriv : ∀ z ∈ Set.Ici m, HasDerivWithinAt k (k' z) (Set.Ici m) z := by
    intro z hz
    have hz_pos : 0 < z := hm.trans_le hz
    have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ (-α)) (1 * (-α) * z ^ (-α - 1)) z :=
      (hasDerivAt_id z).rpow_const (Or.inl hz_pos.ne')
    have hd2 : HasDerivAt (fun w : ℝ ↦ (α * m ^ (-α - 1)) * w) (α * m ^ (-α - 1)) z := by
      simpa using (hasDerivAt_id z).const_mul (α * m ^ (-α - 1))
    convert (hd1.add hd2).hasDerivWithinAt using 1
    dsimp only [k']
    ring
  have hk_cont : ContinuousOn k (Set.Ici m) :=
    fun z hz ↦ (hk_deriv z hz).continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici m) hk_cont
    (fun z hz ↦ (hk_deriv z (interior_subset hz)).mono interior_subset) fun z hz ↦ ?_
  have hmz : m ≤ z := interior_subset hz
  have hpow : z ^ (-α - 1) ≤ m ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos hm hmz (by linarith)
  dsimp only [k']
  nlinarith

/-- Unbounded separation-of-variables integral for $\Gamma \ge 0$ on $(0, \infty)$. -/
private lemma unbdd_integral_scale_nonneg {α σ₀ Γ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀) (hΓ : 0 ≤ Γ) :
    ∀ T : ℝ, ∃ y ∈ Set.Ioi (0 : ℝ), σ₀ ≤ y ∧
      T ≤ ∫ u in σ₀..y, (u ^ (-α) + Γ)⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ u ^ (-α) + Γ
  have hg_cont : ContinuousOn (fun u ↦ (g u)⁻¹) (Set.Ioi 0) := by
    refine ((continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioi (0 : ℝ)) ↦
      Or.inl (ne_of_gt hu)).add continuousOn_const).inv₀ ?_
    intro u (hu : 0 < u)
    have hpos : 0 < u ^ (-α) := Real.rpow_pos_of_pos hu (-α)
    exact (by linarith : 0 < u ^ (-α) + Γ).ne'
  let M : ℝ := max σ₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right σ₀ 1)
  have hσ₀_le_M : σ₀ ≤ M := le_max_left σ₀ 1
  have h_init_nonneg : 0 ≤ ∫ u in σ₀..M, (g u)⁻¹ := by
    apply intervalIntegral.integral_nonneg hσ₀_le_M
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hσ₀ hu.1
    have hgu_pos : 0 < g u := by
      have hp : 0 < u ^ (-α) := Real.rpow_pos_of_pos hu_pos (-α)
      dsimp only [g]
      linarith
    exact inv_nonneg.mpr hgu_pos.le
  intro T
  let y : ℝ := M + max T 0 * (1 + Γ)
  have h1Γ : 0 < 1 + Γ := by linarith
  have hM_le_y : M ≤ y := by
    dsimp only [y]
    nlinarith [le_max_right T 0]
  have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hM_le_y
  refine ⟨y, hy_pos, hσ₀_le_M.trans hM_le_y, ?_⟩
  have hint1 : IntervalIntegrable (fun u ↦ (g u)⁻¹) volume σ₀ M :=
    (hg_cont.mono fun u hu ↦ by
      rw [Set.uIcc_of_le hσ₀_le_M] at hu
      exact lt_of_lt_of_le hσ₀ hu.1).intervalIntegrable
  have hint2 : IntervalIntegrable (fun u ↦ (g u)⁻¹) volume M y :=
    (hg_cont.mono fun u hu ↦ by
      rw [Set.uIcc_of_le hM_le_y] at hu
      exact lt_of_lt_of_le hM_pos hu.1).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have htail : (y - M) * (1 + Γ)⁻¹ ≤ ∫ u in M..y, (g u)⁻¹ := by
    calc
      (y - M) * (1 + Γ)⁻¹ = ∫ _ in M..y, (1 + Γ)⁻¹ := by simp [smul_eq_mul]
      _ ≤ ∫ u in M..y, (g u)⁻¹ := by
        apply intervalIntegral.integral_mono_on hM_le_y intervalIntegrable_const hint2
        intro u hu
        have hu1 : 1 ≤ u := (le_max_right σ₀ 1).trans hu.1
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
        have hpow : u ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
        have hgu_pos : 0 < g u := by
          have hp : 0 < u ^ (-α) := Real.rpow_pos_of_pos hu_pos (-α)
          dsimp only [g]
          linarith
        have hgu_le : g u ≤ 1 + Γ := by dsimp only [g]; linarith
        exact inv_anti₀ hgu_pos hgu_le
  have hval : (y - M) * (1 + Γ)⁻¹ = max T 0 := by
    dsimp only [y]
    field_simp
    ring
  linarith [le_max_left T 0]

private lemma rpow_neg_one_div_rpow_neg {α Γ : ℝ} (hα : 0 < α) (hΓ : Γ < 0) :
    ((-Γ) ^ (-1 / α)) ^ (-α) = -Γ := by
  rw [← Real.rpow_mul (by linarith : 0 ≤ -Γ)]
  have hexp : -1 / α * -α = 1 := by
    have hne : α ≠ 0 := hα.ne'
    field_simp
  rw [hexp, Real.rpow_one]

/-- Logarithmic divergence of $\int_a^y g(u)^{-1}\,du$ as $y \to b^-$ whenever
$0 < g(u) \le C(b - u)$ on $[a, b)$. -/
private lemma unbdd_integral_of_linear_upper_bound {a b C : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hC : 0 < C) (hg_cont : ContinuousOn g (Set.Ico a b))
    (hg_pos : ∀ u ∈ Set.Ico a b, 0 < g u)
    (hg_le : ∀ u ∈ Set.Ico a b, g u ≤ C * (b - u)) :
    ∀ T : ℝ, ∃ y ∈ Set.Ico a b, T ≤ ∫ u in a..y, (g u)⁻¹ := by
  intro T
  let δ : ℝ := min ((b - a) / 2) ((b - a) * Real.exp (-(C * max T 0)))
  have hδ_pos : 0 < δ := by
    have hsub : 0 < b - a := sub_pos.mpr hab
    exact lt_min (half_pos hsub) (mul_pos hsub (Real.exp_pos _))
  let y : ℝ := b - δ
  have hy_lt : y < b := by dsimp only [y]; linarith
  have ha_le_y : a ≤ y := by
    have hle : δ ≤ (b - a) / 2 := min_le_left _ _
    dsimp only [y]
    linarith
  refine ⟨y, ⟨ha_le_y, hy_lt⟩, ?_⟩
  have hsub_Ico : Set.Icc a y ⊆ Set.Ico a b :=
    fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hy_lt⟩
  have hginv_cont : ContinuousOn (fun u ↦ (g u)⁻¹) (Set.uIcc a y) := by
    rw [Set.uIcc_of_le ha_le_y]
    exact (hg_cont.mono hsub_Ico).inv₀ fun u hu ↦ (hg_pos u (hsub_Ico hu)).ne'
  have hlin_cont : ContinuousOn (fun u ↦ C⁻¹ * (b - u)⁻¹) (Set.uIcc a y) := by
    rw [Set.uIcc_of_le ha_le_y]
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ ?_)
    intro u (hu : u ∈ Set.Icc a y)
    exact sub_ne_zero.mpr (lt_of_le_of_lt hu.2 hy_lt).ne'
  have hcmp : ∫ u in a..y, C⁻¹ * (b - u)⁻¹ ≤ ∫ u in a..y, (g u)⁻¹ := by
    apply intervalIntegral.integral_mono_on ha_le_y hlin_cont.intervalIntegrable
      hginv_cont.intervalIntegrable
    intro u hu
    have hu_mem : u ∈ Set.Ico a b := hsub_Ico hu
    simpa only [mul_inv_rev, mul_comm] using inv_anti₀ (hg_pos u hu_mem) (hg_le u hu_mem)
  have hlog_int : ∫ u in a..y, C⁻¹ * (b - u)⁻¹ = C⁻¹ * (Real.log (b - a) - Real.log (b - y)) := by
    have hprim : ∀ u ∈ Set.uIcc a y,
        HasDerivAt (fun w ↦ -C⁻¹ * Real.log (b - w)) (C⁻¹ * (b - u)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le ha_le_y] at hu
      have hsub_ne : b - u ≠ 0 := by linarith [hy_lt, hu.2]
      have hd_sub : HasDerivAt (fun w ↦ b - w) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub b
      convert (hd_sub.log hsub_ne).const_mul (-C⁻¹) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hlin_cont.intervalIntegrable]
    ring
  have hsub_y : b - y = δ := by dsimp only [y]; ring
  have hlog_le : Real.log δ ≤ Real.log ((b - a) * Real.exp (-(C * max T 0))) :=
    Real.log_le_log hδ_pos (min_le_right _ _)
  have hlog_rhs : Real.log ((b - a) * Real.exp (-(C * max T 0))) =
      Real.log (b - a) - C * max T 0 := by
    rw [Real.log_mul (sub_pos.mpr hab).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hdiff_ge : C * max T 0 ≤ Real.log (b - a) - Real.log (b - y) := by
    rw [hsub_y]
    linarith
  have hdiv : max T 0 ≤ C⁻¹ * (Real.log (b - a) - Real.log (b - y)) := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (inv_nonneg.mpr hC.le)
    rwa [inv_mul_cancel_left₀ hC.ne'] at hmul
  linarith [le_max_left T 0]

private lemma tendsto_nhds_of_monotoneOn_surj_Ico {z : ℝ → ℝ} {y₀ b : ℝ}
    (hz_mono : MonotoneOn z (Set.Ici 0)) (hz_lt : ∀ t ≥ 0, z t < b) (hy₀_lt : y₀ < b)
    (hz_surj : ∀ y ∈ Set.Ico y₀ b, ∃ T ≥ 0, z T = y) :
    Tendsto z atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let y : ℝ := max y₀ (b - ε / 2)
  have hy_mem : y ∈ Set.Ico y₀ b := ⟨le_max_left _ _, max_lt hy₀_lt (by linarith)⟩
  obtain ⟨T, hT_nonneg, hzT⟩ := hz_surj y hy_mem
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT_nonneg.trans ht
  have hle : y ≤ z t := by simpa only [hzT] using hz_mono hT_nonneg ht0 ht
  have hlt_b : z t < b := hz_lt t ht0
  have hlb : b - ε / 2 ≤ y := le_max_right _ _
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt_b)]
  linarith

private lemma unbdd_integral_scale_neg_below {α σ₀ Γ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀)
    (hΓ : Γ < 0) (h_lt : σ₀ < (-Γ) ^ (-1 / α)) :
    ∀ T : ℝ, ∃ y ∈ Set.Ioo (0 : ℝ) ((-Γ) ^ (-1 / α)), σ₀ ≤ y ∧
      T ≤ ∫ u in σ₀..y, (u ^ (-α) + Γ)⁻¹ := by
  let σs : ℝ := (-Γ) ^ (-1 / α)
  have hσs_pow : σs ^ (-α) = -Γ := rpow_neg_one_div_rpow_neg hα hΓ
  let C : ℝ := α * σ₀ ^ (-α - 1)
  have hC_pos : 0 < C := mul_pos hα (Real.rpow_pos_of_pos hσ₀ _)
  have hg_cont : ContinuousOn (fun u : ℝ ↦ u ^ (-α) + Γ) (Set.Ico σ₀ σs) :=
    (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ico σ₀ σs) ↦
      Or.inl (lt_of_lt_of_le hσ₀ hu.1).ne').add continuousOn_const
  have hg_pos : ∀ u ∈ Set.Ico σ₀ σs, 0 < u ^ (-α) + Γ := by
    intro u hu
    have hpow := Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le hσ₀ hu.1) hu.2 (neg_lt_zero.mpr hα)
    linarith [hσs_pow]
  have hg_le : ∀ u ∈ Set.Ico σ₀ σs, u ^ (-α) + Γ ≤ C * (σs - u) := by
    intro u hu
    have hmono := monotoneOn_rpow_neg_add_linear hα hσ₀ hu.1 (hu.1.trans hu.2.le) hu.2.le
    dsimp only [C] at *
    linarith [hσs_pow]
  intro T
  obtain ⟨y, hy_mem, hT⟩ := unbdd_integral_of_linear_upper_bound h_lt hC_pos hg_cont hg_pos hg_le T
  exact ⟨y, ⟨lt_of_lt_of_le hσ₀ hy_mem.1, hy_mem.2⟩, hy_mem.1, hT⟩

private lemma unbdd_integral_scale_neg_above {α σ₀ Γ : ℝ} (hα : 0 < α) (hΓ : Γ < 0)
    (h_gt : (-Γ) ^ (-1 / α) < σ₀) :
    ∀ T : ℝ, ∃ z ∈ Set.Iio (-((-Γ) ^ (-1 / α))), -σ₀ ≤ z ∧
      T ≤ ∫ w in (-σ₀)..z, (-(((-w) ^ (-α)) + Γ))⁻¹ := by
  let σs : ℝ := (-Γ) ^ (-1 / α)
  have hσs_pos : 0 < σs := Real.rpow_pos_of_pos (neg_pos.mpr hΓ) _
  have hσs_pow : σs ^ (-α) = -Γ := rpow_neg_one_div_rpow_neg hα hΓ
  let C : ℝ := α * σs ^ (-α - 1)
  have hC_pos : 0 < C := mul_pos hα (Real.rpow_pos_of_pos hσs_pos _)
  have hg_cont : ContinuousOn (fun w : ℝ ↦ -(((-w) ^ (-α)) + Γ)) (Set.Ico (-σ₀) (-σs)) := by
    refine ((continuousOn_id.neg.rpow_const fun w (hw : w ∈ Set.Ico (-σ₀) (-σs)) ↦
      Or.inl ?_).add continuousOn_const).neg
    change -w ≠ 0
    linarith [hw.2, hσs_pos]
  have hg_pos : ∀ w ∈ Set.Ico (-σ₀) (-σs), 0 < -(((-w) ^ (-α)) + Γ) := by
    intro w hw
    have hw_gt : σs < -w := by linarith [hw.2]
    have hpow := Real.rpow_lt_rpow_of_neg hσs_pos hw_gt (neg_lt_zero.mpr hα)
    linarith [hσs_pow]
  have hg_le : ∀ w ∈ Set.Ico (-σ₀) (-σs), -(((-w) ^ (-α)) + Γ) ≤ C * (-σs - w) := by
    intro w hw
    have hw_gt : σs ≤ -w := by linarith [hw.2]
    have hmono := monotoneOn_rpow_neg_add_linear hα hσs_pos self_mem_Ici hw_gt hw_gt
    dsimp only [C] at *
    linarith [hσs_pow]
  intro T
  obtain ⟨z, hz_mem, hT⟩ :=
    unbdd_integral_of_linear_upper_bound (neg_lt_neg h_gt) hC_pos hg_cont hg_pos hg_le T
  exact ⟨z, hz_mem.2, hz_mem.1, hT⟩

private lemma exists_scale_nonneg_with_tendsto {α σ₀ σ₁ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀)
    (hΓ : 0 ≤ degViscGamma α σ₀ σ₁) :
    ∃ σ : ℝ → ℝ, IsGlobalDegViscScaleSolution α σ₀ σ₁ σ ∧ Tendsto σ atTop atTop := by
  let Γ : ℝ := degViscGamma α σ₀ σ₁
  have hg_cont : ContinuousOn (fun y : ℝ ↦ y ^ (-α) + Γ) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun y (hy : 0 < y) ↦ Or.inl (ne_of_gt hy)).add continuousOn_const
  have hg_pos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < y ^ (-α) + Γ := by
    intro y hy
    have hp : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy (-α)
    linarith
  obtain ⟨σ, hσ0, hσpos, hσmono, hσderiv, hσsurj⟩ :=
    exists_strictMono_ode_on_open_convex isOpen_Ioi (convex_Ioi 0) hσ₀ hg_cont hg_pos
      (unbdd_integral_scale_nonneg hα hσ₀ hΓ)
  refine ⟨σ, ⟨hσ0, hσpos, hσderiv⟩, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let y : ℝ := max b (σ₀ + 1)
  have hy_pos : y ∈ Set.Ioi (0 : ℝ) :=
    lt_of_lt_of_le (by linarith) (le_max_right b (σ₀ + 1))
  have hσ₀_le_y : σ₀ ≤ y :=
    (by linarith : σ₀ ≤ σ₀ + 1).trans (le_max_right b (σ₀ + 1))
  obtain ⟨T, hT_nonneg, hσT⟩ := hσsurj y hy_pos hσ₀_le_y
  refine ⟨T, fun t ht ↦ ?_⟩
  calc
    b ≤ y := le_max_left b (σ₀ + 1)
    _ = σ T := hσT.symm
    _ ≤ σ t := hσmono hT_nonneg (hT_nonneg.trans ht) ht

private lemma exists_scale_neg_with_tendsto {α σ₀ σ₁ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀)
    (hΓ : degViscGamma α σ₀ σ₁ < 0) :
    ∃ σ : ℝ → ℝ, IsGlobalDegViscScaleSolution α σ₀ σ₁ σ ∧
      Tendsto σ atTop (𝓝 ((-degViscGamma α σ₀ σ₁) ^ (-1 / α))) := by
  let Γ : ℝ := degViscGamma α σ₀ σ₁
  let σs : ℝ := (-Γ) ^ (-1 / α)
  have hσs_pos : 0 < σs := Real.rpow_pos_of_pos (neg_pos.mpr hΓ) _
  have hσs_pow : σs ^ (-α) = -Γ := rpow_neg_one_div_rpow_neg hα hΓ
  rcases lt_trichotomy σ₀ σs with h_lt | h_eq | h_gt
  · have hg_cont : ContinuousOn (fun y : ℝ ↦ y ^ (-α) + Γ) (Set.Ioo 0 σs) :=
      (continuousOn_id.rpow_const fun y (hy : y ∈ Set.Ioo (0 : ℝ) σs) ↦
        Or.inl hy.1.ne').add continuousOn_const
    have hg_pos : ∀ y ∈ Set.Ioo (0 : ℝ) σs, 0 < y ^ (-α) + Γ := by
      intro y hy
      have hpow := Real.rpow_lt_rpow_of_neg hy.1 hy.2 (neg_lt_zero.mpr hα)
      linarith [hσs_pow]
    obtain ⟨σ, hσ0, hσmem, hσmono, hσderiv, hσsurj⟩ :=
      exists_strictMono_ode_on_open_convex isOpen_Ioo (convex_Ioo 0 σs) ⟨hσ₀, h_lt⟩ hg_cont hg_pos
        (unbdd_integral_scale_neg_below hα hσ₀ hΓ h_lt)
    refine ⟨σ, ⟨hσ0, fun t ht ↦ (hσmem t ht).1, hσderiv⟩,
      tendsto_nhds_of_monotoneOn_surj_Ico hσmono (fun t ht ↦ (hσmem t ht).2) h_lt
        (fun y hy ↦ hσsurj y ⟨lt_of_lt_of_le hσ₀ hy.1, hy.2⟩ hy.1)⟩
  · refine ⟨fun _ ↦ σs, ⟨h_eq.symm, fun _ _ ↦ hσs_pos, fun t _ ↦ ?_⟩, tendsto_const_nhds⟩
    have hzero : σs ^ (-α) + degViscGamma α σ₀ σ₁ = 0 := by
      change σs ^ (-α) + Γ = 0
      linarith [hσs_pow]
    rw [hzero]
    exact hasDerivWithinAt_const t (Set.Ici 0) σs
  · have hg_cont : ContinuousOn (fun z : ℝ ↦ -(((-z) ^ (-α)) + Γ)) (Set.Iio (-σs)) := by
      refine ((continuousOn_id.neg.rpow_const fun z (hz : z < -σs) ↦
        Or.inl ?_).add continuousOn_const).neg
      change -z ≠ 0
      linarith [hz, hσs_pos]
    have hg_pos : ∀ z ∈ Set.Iio (-σs), 0 < -(((-z) ^ (-α)) + Γ) := by
      intro z (hz : z < -σs)
      have hz_gt : σs < -z := by linarith [hz]
      have hpow := Real.rpow_lt_rpow_of_neg hσs_pos hz_gt (neg_lt_zero.mpr hα)
      linarith [hσs_pow]
    have hn_mem : -σ₀ ∈ Set.Iio (-σs) := neg_lt_neg h_gt
    obtain ⟨z, hz0, hzmem, hzmono, hzderiv, hzsurj⟩ :=
      exists_strictMono_ode_on_open_convex isOpen_Iio (convex_Iio (-σs)) hn_mem hg_cont hg_pos
        (unbdd_integral_scale_neg_above hα hΓ h_gt)
    refine ⟨fun t ↦ -z t, ⟨by simp [hz0], fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩
    · have hlt : z t < -σs := hzmem t ht
      linarith
    · have hdn := (hzderiv t ht).fun_neg
      rwa [neg_neg] at hdn
    · simpa only [neg_neg] using
        (tendsto_nhds_of_monotoneOn_surj_Ico hzmono hzmem hn_mem
          (fun w hw ↦ hzsurj w hw.2 hw.1)).neg

/-- **Unconditional global existence on $[0, \infty)$**: for every viscosity exponent $\alpha > 0$,
initial domain scale $\sigma_0 > 0$, and initial velocity scale $\sigma_1 \in \mathbb{R}$, there
exists a global positive solution $\sigma$ of `IsGlobalDegViscScaleSolution α σ₀ σ₁ σ`. -/
theorem exists_isGlobalDegViscScaleSolution {α σ₀ σ₁ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀) :
    ∃ σ : ℝ → ℝ, IsGlobalDegViscScaleSolution α σ₀ σ₁ σ := by
  rcases le_or_gt 0 (degViscGamma α σ₀ σ₁) with hΓ | hΓ
  · obtain ⟨σ, hσ, _⟩ := exists_scale_nonneg_with_tendsto hα hσ₀ hΓ
    exact ⟨σ, hσ⟩
  · obtain ⟨σ, hσ, _⟩ := exists_scale_neg_with_tendsto hα hσ₀ hΓ
    exact ⟨σ, hσ⟩

/-- **Large-energy asymptotic regime ($\Gamma \ge 0$)**: when
$\Gamma = \sigma_1 - \sigma_0^{-\alpha} \ge 0$, every global scale solution $\sigma$ expands
unboundedly ($\lim_{t \to \infty} \sigma(t) = \infty$) and its expansion rate converges to $\Gamma$
($\lim_{t \to \infty} \sigma'(t) = \Gamma$). -/
theorem tendsto_of_isGlobalDegViscScaleSolution_nonneg {α σ₀ σ₁ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀)
    (hΓ : 0 ≤ degViscGamma α σ₀ σ₁) {σ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) :
    Tendsto σ atTop atTop ∧
      Tendsto (fun t ↦ derivWithin σ (Set.Ici 0) t) atTop (𝓝 (degViscGamma α σ₀ σ₁)) := by
  obtain ⟨σ_c, hσ_c, htend_c⟩ := exists_scale_nonneg_with_tendsto hα hσ₀ hΓ
  have heq : σ_c =ᶠ[atTop] σ := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact eq_of_isGlobalDegViscScaleSolution hα hσ_c hσ t ht
  have htend : Tendsto σ atTop atTop := htend_c.congr' heq
  refine ⟨htend, ?_⟩
  have hrpow0 : Tendsto (fun t ↦ (σ t) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp htend
  have hrpow : Tendsto (fun t ↦ (σ t) ^ (-α) + degViscGamma α σ₀ σ₁) atTop
      (𝓝 (degViscGamma α σ₀ σ₁)) := by
    simpa only [zero_add] using hrpow0.add_const (degViscGamma α σ₀ σ₁)
  refine hrpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hσ.derivWithin_eq ht).symm

/-- **Small-energy asymptotic regime ($\Gamma < 0$)**: when
$\Gamma = \sigma_1 - \sigma_0^{-\alpha} < 0$, every global scale solution $\sigma$ converges to the
finite positive terminal radius $(-\Gamma)^{-1/\alpha} > 0$ and becomes asymptotically stationary
($\lim_{t \to \infty} \sigma'(t) = 0$). -/
theorem tendsto_of_isGlobalDegViscScaleSolution_neg {α σ₀ σ₁ : ℝ} (hα : 0 < α) (hσ₀ : 0 < σ₀)
    (hΓ : degViscGamma α σ₀ σ₁ < 0) {σ : ℝ → ℝ}
    (hσ : IsGlobalDegViscScaleSolution α σ₀ σ₁ σ) :
    Tendsto σ atTop (𝓝 ((-degViscGamma α σ₀ σ₁) ^ (-1 / α))) ∧
      Tendsto (fun t ↦ derivWithin σ (Set.Ici 0) t) atTop (𝓝 0) := by
  obtain ⟨σ_c, hσ_c, htend_c⟩ := exists_scale_neg_with_tendsto hα hσ₀ hΓ
  have heq : σ_c =ᶠ[atTop] σ := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact eq_of_isGlobalDegViscScaleSolution hα hσ_c hσ t ht
  have htend : Tendsto σ atTop (𝓝 ((-degViscGamma α σ₀ σ₁) ^ (-1 / α))) := htend_c.congr' heq
  refine ⟨htend, ?_⟩
  let σs : ℝ := (-degViscGamma α σ₀ σ₁) ^ (-1 / α)
  have hσs_pos : 0 < σs := Real.rpow_pos_of_pos (neg_pos.mpr hΓ) _
  have hσs_zero : σs ^ (-α) + degViscGamma α σ₀ σ₁ = 0 := by
    linarith [rpow_neg_one_div_rpow_neg hα hΓ]
  have hrpow0 : Tendsto (fun t ↦ (σ t) ^ (-α)) atTop (𝓝 (σs ^ (-α))) :=
    (Real.continuousAt_rpow_const σs (-α) (Or.inl hσs_pos.ne')).tendsto.comp htend
  have hrpow : Tendsto (fun t ↦ (σ t) ^ (-α) + degViscGamma α σ₀ σ₁) atTop (𝓝 0) := by
    simpa only [hσs_zero] using hrpow0.add_const (degViscGamma α σ₀ σ₁)
  refine hrpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hσ.derivWithin_eq ht).symm

/-! ### 5. Initial-Data Sensitivity and Concrete Benchmark Witnesses -/

/-- For every $\alpha > 0$, $\sigma_0 > 0$, and spatial profile $\rho_0$ solving
`SatisfiesDegViscProfileODE α S ρ₀` on an open domain $S$, the exact same initial density profile
admits both an unboundedly expanding global self-similar PDE solution (large-energy initial
velocity) and an asymptotically stationary bounded-domain global self-similar PDE solution
(small-energy initial velocity). -/
theorem degVisc_asymptotic_dichotomy_same_initial_density {α σ₀ : ℝ} {S : Set ℝ} {ρ₀ : ℝ → ℝ}
    (hα : 0 < α) (hσ₀ : 0 < σ₀) (hS : IsOpen S) (hprof : SatisfiesDegViscProfileODE α S ρ₀) :
    (∃ σ_large : ℝ → ℝ,
      IsGlobalDegViscScaleSolution α σ₀ (σ₀ ^ (-α) + 1) σ_large ∧
      (∀ x ∈ S, ∀ t ≥ 0,
        degLagrangianResidualOn α S ρ₀ (selfSimilarEta σ_large) (selfSimilarVel σ_large) x t = 0) ∧
      Tendsto σ_large atTop atTop ∧
      Tendsto (fun t ↦ derivWithin σ_large (Set.Ici 0) t) atTop (𝓝 1)) ∧
    (∃ σ_small : ℝ → ℝ,
      IsGlobalDegViscScaleSolution α σ₀ 0 σ_small ∧
      (∀ x ∈ S, ∀ t ≥ 0,
        degLagrangianResidualOn α S ρ₀ (selfSimilarEta σ_small) (selfSimilarVel σ_small) x t = 0) ∧
      Tendsto σ_small atTop (𝓝 σ₀) ∧
      Tendsto (fun t ↦ derivWithin σ_small (Set.Ici 0) t) atTop (𝓝 0)) := by
  constructor
  · have hΓ_eq : degViscGamma α σ₀ (σ₀ ^ (-α) + 1) = 1 := by
      rw [degViscGamma_apply]
      ring
    have hΓ_nonneg : 0 ≤ degViscGamma α σ₀ (σ₀ ^ (-α) + 1) := by linarith
    obtain ⟨σ_large, hsol⟩ :=
      exists_isGlobalDegViscScaleSolution (σ₁ := σ₀ ^ (-α) + 1) hα hσ₀
    obtain ⟨htend, hd_tend⟩ :=
      tendsto_of_isGlobalDegViscScaleSolution_nonneg hα hσ₀ hΓ_nonneg hsol
    rw [hΓ_eq] at hd_tend
    exact ⟨σ_large, hsol, fun x hx t ht ↦ hsol.degLagrangianResidualOn_eq_zero hα hS hprof hx ht,
      htend, hd_tend⟩
  · have hΓ_neg : degViscGamma α σ₀ 0 < 0 := by
      rw [degViscGamma_apply, zero_sub, neg_lt_zero]
      exact Real.rpow_pos_of_pos hσ₀ (-α)
    obtain ⟨σ_small, hsol⟩ := exists_isGlobalDegViscScaleSolution (σ₁ := 0) hα hσ₀
    obtain ⟨htend, hd_tend⟩ := tendsto_of_isGlobalDegViscScaleSolution_neg hα hσ₀ hΓ_neg hsol
    have hterm : (-degViscGamma α σ₀ 0) ^ (-1 / α) = σ₀ := by
      rw [degViscGamma_apply, zero_sub, neg_neg, ← Real.rpow_mul hσ₀.le]
      have hexp : -α * (-1 / α) = 1 := by
        have hne : α ≠ 0 := hα.ne'
        field_simp
      rw [hexp, Real.rpow_one]
    rw [hterm] at htend
    exact ⟨σ_small, hsol, fun x hx t ht ↦ hsol.degLagrangianResidualOn_eq_zero hα hS hprof hx ht,
      htend, hd_tend⟩

/-- Concrete large-energy self-similar benchmark ($\alpha = 2$, $\sigma_0 = 1$, $\sigma_1 = 2$)
paired with the compactly supported quadratic density profile
`degViscProfileSuper 2 x = (1 - x^2)/2` on $(-1, 1)$, yielding $\Gamma = 1 > 0$,
$\lim_{t \to \infty} \sigma(t) = \infty$, and $\lim_{t \to \infty} \sigma'(t) = 1$. -/
theorem benchmark_large_energy_degVisc_super :
    degViscGamma 2 1 2 = 1 ∧
      ∃ σ : ℝ → ℝ,
        IsGlobalDegViscScaleSolution 2 1 2 σ ∧
        (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ≥ 0,
          degLagrangianResidualOn 2 (Set.Ioo (-1) 1) (degViscProfileSuper 2)
            (selfSimilarEta σ) (selfSimilarVel σ) x t = 0) ∧
        Tendsto σ atTop atTop ∧
        Tendsto (fun t ↦ derivWithin σ (Set.Ici 0) t) atTop (𝓝 1) := by
  have hΓ : degViscGamma 2 1 2 = 1 := by
    rw [degViscGamma_apply]
    norm_num
  refine ⟨hΓ, ?_⟩
  obtain ⟨σ, hσ⟩ :=
    exists_isGlobalDegViscScaleSolution (α := 2) (σ₀ := 1) (σ₁ := 2) (by norm_num) (by norm_num)
  have hprof := satisfiesDegViscProfileODE_degViscProfileSuper (α := 2) (by norm_num)
  obtain ⟨htend, hd_tend⟩ := tendsto_of_isGlobalDegViscScaleSolution_nonneg
    (by norm_num) (by norm_num) (by linarith) hσ
  rw [hΓ] at hd_tend
  exact ⟨σ, hσ,
    fun x hx t ht ↦ hσ.degLagrangianResidualOn_eq_zero (by norm_num) isOpen_Ioo hprof hx ht,
    htend, hd_tend⟩

/-- Concrete small-energy self-similar benchmark ($\alpha = 2$, $\sigma_0 = 1$, $\sigma_1 = 0$)
paired with the identical initial density profile `degViscProfileSuper 2` on $(-1, 1)$, yielding
$\Gamma = -1 < 0$, finite terminal radius $\lim_{t \to \infty} \sigma(t) = 1$, and
$\lim_{t \to \infty} \sigma'(t) = 0$. -/
theorem benchmark_small_energy_degVisc_super :
    degViscGamma 2 1 0 = -1 ∧
      ∃ σ : ℝ → ℝ,
        IsGlobalDegViscScaleSolution 2 1 0 σ ∧
        (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ≥ 0,
          degLagrangianResidualOn 2 (Set.Ioo (-1) 1) (degViscProfileSuper 2)
            (selfSimilarEta σ) (selfSimilarVel σ) x t = 0) ∧
        Tendsto σ atTop (𝓝 1) ∧
        Tendsto (fun t ↦ derivWithin σ (Set.Ici 0) t) atTop (𝓝 0) := by
  have hΓ : degViscGamma 2 1 0 = -1 := by
    rw [degViscGamma_apply]
    norm_num
  refine ⟨hΓ, ?_⟩
  obtain ⟨σ, hσ⟩ :=
    exists_isGlobalDegViscScaleSolution (α := 2) (σ₀ := 1) (σ₁ := 0) (by norm_num) (by norm_num)
  have hprof := satisfiesDegViscProfileODE_degViscProfileSuper (α := 2) (by norm_num)
  obtain ⟨htend, hd_tend⟩ := tendsto_of_isGlobalDegViscScaleSolution_neg
    (by norm_num) (by norm_num) (by linarith) hσ
  have hterm : (-degViscGamma 2 1 0) ^ (-1 / (2 : ℝ)) = 1 := by
    rw [hΓ]
    norm_num
  rw [hterm] at htend
  exact ⟨σ, hσ,
    fun x hx t ht ↦ hσ.degLagrangianResidualOn_eq_zero (by norm_num) isOpen_Ioo hprof hx ht,
    htend, hd_tend⟩

end Papers.arxiv_2504_05130
