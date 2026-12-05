module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22366.Defs
public import PaperLib.Analysis.PDE.ViscousBurgers
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conformable Viscous Burgers Equation & Cole–Hopf Reduction (`arXiv:2512.22366v1`, §4.2)

Formalizes Example 4 of Section 4.2 of El Ghazouani, Amir, Mohamed, and Elomari
(`arXiv:2512.22366v1`) under standard Lean axioms, proving that the conformable viscous Burgers
equation $D_\psi^\alpha u + u \partial_x u = \nu \partial_x^2 u$ reduces via
$u(x, t) = v(x, \phi_\alpha(t))$ to the classical viscous Burgers equation
`TauCeti.PDE.IsClassicalViscousBurgersOn` in $\tau = \phi_\alpha(t)$ and is solved by the
Cole–Hopf transformation applied to the heat equation:

- `IsConformableViscousBurgersOn` and `conformableBurgers_iff_classicalBurgers`: exact
  time-reparametrization equivalence on $\Omega \times I$ ($I \subseteq (0, \infty)$).
- `conformableBurgers_coleHopf_solution`, `conformableBurgers_woodSol`,
  `heatCauchyPotential_coleHopf_solution`, `conformableBurgers_coleHopfCauchy_solution`:
  Cole–Hopf reduction instantiated on Wood's exact solution and on the Cauchy heat potential
  `coleHopfCauchyPotential` with initial profile recovery $u(x, 0) = f(x)$.
- `example4_erratum_counterexample`: refutes both the literal unnormalized formula and the
  normalized formula when the inner integral has upper limit $x$ instead of $y$.

## Main declarations

- `IsConformableViscousBurgersOn`: conformable viscous Burgers PDE predicate.
- `conformableBurgers_iff_classicalBurgers`, `conformableBurgers_coleHopf_solution`: equivalence
  and general Cole–Hopf reduction.
- `conformableBurgers_woodSol`, `conformableBurgers_woodSol_nontrivial`,
  `exists_nontrivial_isConformableViscousBurgersOn`: non-trivial exact Wood solution witness.
- `coleHopfInitialPotential`, `coleHopfCauchyPotential`, `coleHopfCauchyPotential_eq_integral`,
  `heatCauchyPotential_coleHopf_solution`, `conformableBurgers_coleHopfCauchy_solution`:
  Gaussian Cauchy potential Cole–Hopf solution.
- `paperBurgersThetaLit`, `paperBurgersThetaNorm`, `example4_erratum_counterexample`: Erratum #4
  counterexamples.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 4.2, Example 4, Eq. (7), lines 318–350).

## Formalization notes

In Example 4 (following Eq. (7) in `Critical.tex`), the Cole–Hopf heat potential is written as
$\theta(x, \tau) = \int_{-\infty}^\infty \exp(-\frac{1}{2\nu}\int_0^x f(y)\,dy -
\frac{(x-y)^2}{4\nu\tau})\,dy$ with upper limit $x$ inside the inner integral (and omits the
$(4\pi\nu\tau)^{-1/2}$ normalization factor). The repaired potential integrates over $z \in [0, y]$
with factor $(4\pi\nu\tau)^{-1/2}$ (`coleHopfCauchyPotential_eq_integral`), while both forms
with upper limit $x$ fail the heat equation $\partial_\tau \theta = \nu \partial_x^2 \theta$
(`example4_erratum_counterexample`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus MeasureTheory Set Topology
open scoped ContDiff Convolution Laplacian Real

public section

noncomputable section

private lemma differentiableAt_comp_φ_iff (R : TimeReparam) (w : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ w (R.φ s)) t ↔ DifferentiableAt ℝ w (R.φ t) := by
  constructor
  · intro hw
    have heq : w =ᶠ[𝓝 (R.φ t)] (fun s ↦ w (R.φ s)) ∘ R.φInv := by
      filter_upwards [isOpen_Ioi.mem_nhds (R.φ_pos ht)] with τ hτ
      simp only [Function.comp_apply, R.φ_φInv hτ]
    have hcomp : DifferentiableAt ℝ ((fun s ↦ w (R.φ s)) ∘ R.φInv) (R.φ t) := by
      refine DifferentiableAt.comp (R.φ t) ?_ (R.hasDerivAt_φInv (R.φ_pos ht)).differentiableAt
      rwa [R.φInv_φ ht]
    exact hcomp.congr_of_eventuallyEq heq
  · intro hw
    exact hw.comp t (R.hasDerivAt_φ ht).differentiableAt

private lemma weightedConformableDeriv_comp_φ_eq_deriv (R : TimeReparam) (w : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    weightedConformableDeriv R.ψ (fun s ↦ w (R.φ s)) t = deriv w (R.φ t) := by
  rw [R.weightedConformableDeriv_eq_deriv_comp_inv (fun s ↦ w (R.φ s)) ht]
  have heq : ((fun s ↦ w (R.φ s)) ∘ R.φInv) =ᶠ[𝓝 (R.φ t)] w := by
    filter_upwards [isOpen_Ioi.mem_nhds (R.φ_pos ht)] with τ hτ
    simp only [Function.comp_apply, R.φ_φInv hτ]
  exact heq.deriv_eq

private lemma laplacian_real_eq_deriv_deriv (g : ℝ → ℝ) (x : ℝ) :
    Δ g x = deriv (deriv g) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma heatCauchyPotential_real_eq_integral {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (x : ℝ) :
    TauCeti.heatCauchyPotential g s x =
      (1 / Real.sqrt (4 * Real.pi * s)) * ∫ y : ℝ, g y * Real.exp (-(x - y) ^ 2 / (4 * s)) := by
  rw [TauCeti.heatCauchyPotential_eq_convolution g hs x, convolution_def]
  have hpi : 0 < 4 * Real.pi * s := by positivity
  have hpref : (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (4 * Real.pi * s) := by
    have hexp : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [hexp, Real.rpow_neg hpi.le, ← Real.sqrt_eq_rpow, one_div]
  have hsub :
      (∫ t : ℝ, ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s t) (g (x - t))) =
        ∫ y : ℝ, ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s (x - y)) (g y) := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s (x - y)) (g y))
      volume x
    simpa only [sub_sub_cancel] using h
  have hint :
      (∫ y : ℝ, ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s (x - y)) (g y)) =
        ∫ y : ℝ, (1 / Real.sqrt (4 * Real.pi * s)) *
          (g y * Real.exp (-(x - y) ^ 2 / (4 * s))) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [ContinuousLinearMap.lsmul_apply]
    rw [smul_eq_mul, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, hpref,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [hsub, hint, integral_const_mul]

/-- A space-time function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the conformable
viscous Burgers equation $D_\psi^\alpha u + u \, \partial_x u = \nu \, \partial_x^2 u$ on
$\Omega \times I$ if $\nu > 0$, $u$ is twice spatially differentiable and once temporally
differentiable at every $(x, t) \in \Omega \times I$, and
$D_\psi^\alpha u(x, t) = \nu \partial_x^2 u(x, t) - u(x, t) \partial_x u(x, t)$. -/
def IsConformableViscousBurgersOn (R : TimeReparam) (ν : ℝ) (u : ℝ → ℝ → ℝ)
    (Ω I : Set ℝ) : Prop :=
  0 < ν ∧
    ∀ x ∈ Ω, ∀ t ∈ I,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        weightedConformableDeriv R.ψ (fun s ↦ u x s) t =
          TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y t) x

/-- Definitional unfolding of `IsConformableViscousBurgersOn`. -/
theorem isConformableViscousBurgersOn_def (R : TimeReparam) (ν : ℝ) (u : ℝ → ℝ → ℝ)
    (Ω I : Set ℝ) :
    IsConformableViscousBurgersOn R ν u Ω I =
      (0 < ν ∧
        ∀ x ∈ Ω, ∀ t ∈ I,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
            DifferentiableAt ℝ (fun s ↦ u x s) t ∧
            weightedConformableDeriv R.ψ (fun s ↦ u x s) t =
              TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y t) x) := by
  rfl

/-- Pointwise characterization of `IsConformableViscousBurgersOn`. -/
@[simp]
theorem isConformableViscousBurgersOn_iff {R : TimeReparam} {ν : ℝ} {u : ℝ → ℝ → ℝ}
    {Ω I : Set ℝ} :
    IsConformableViscousBurgersOn R ν u Ω I ↔
      0 < ν ∧
        ∀ x ∈ Ω, ∀ t ∈ I,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
            DifferentiableAt ℝ (fun s ↦ u x s) t ∧
            weightedConformableDeriv R.ψ (fun s ↦ u x s) t =
              TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y t) x := by
  rfl

/-- Space-time domain monotonicity of `IsConformableViscousBurgersOn`. -/
theorem IsConformableViscousBurgersOn.mono {R : TimeReparam} {ν : ℝ} {u : ℝ → ℝ → ℝ}
    {Ω₁ Ω₂ I₁ I₂ : Set ℝ} (hu : IsConformableViscousBurgersOn R ν u Ω₂ I₂)
    (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsConformableViscousBurgersOn R ν u Ω₁ I₁ :=
  ⟨hu.1, fun x hx t ht ↦ hu.2 x (hΩ hx) t (hI ht)⟩

/-- Temporal monotonicity of `IsConformableViscousBurgersOn`. -/
theorem IsConformableViscousBurgersOn.mono_time {R : TimeReparam} {ν : ℝ} {u : ℝ → ℝ → ℝ}
    {Ω I₁ I₂ : Set ℝ} (hu : IsConformableViscousBurgersOn R ν u Ω I₂) (hI : I₁ ⊆ I₂) :
    IsConformableViscousBurgersOn R ν u Ω I₁ :=
  hu.mono Subset.rfl hI

/-- Every constant field solves `IsConformableViscousBurgersOn` for any positive viscosity. -/
theorem isConformableViscousBurgersOn_const (R : TimeReparam) {ν : ℝ} (hν : 0 < ν)
    (c : ℝ) (Ω I : Set ℝ) :
    IsConformableViscousBurgersOn R ν (fun _ _ ↦ c) Ω I := by
  refine ⟨hν, fun x _ t _ ↦ ⟨differentiableAt_const c, ?_, differentiableAt_const c, ?_⟩⟩
  · have h0 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
    rw [h0]
    exact differentiableAt_const 0
  · rw [TauCeti.PDE.viscousBurgersSpatialOp_apply, weightedConformableDeriv_const]
    simp

/-- Non-tautology witness: the linear spatial profile $u(x, t) = x$ is not a conformable viscous
Burgers solution whenever $\Omega$ contains a nonzero point and $I$ is nonempty. -/
theorem not_isConformableViscousBurgersOn_id_space (R : TimeReparam) {ν : ℝ}
    {Ω I : Set ℝ} {x₀ t₀ : ℝ} (hx₀ : x₀ ∈ Ω) (hx₀_ne : x₀ ≠ 0) (ht₀ : t₀ ∈ I) :
    ¬ IsConformableViscousBurgersOn R ν (fun x _ ↦ x) Ω I := by
  intro h
  have heq := (h.2 x₀ hx₀ t₀ ht₀).2.2.2
  rw [TauCeti.PDE.viscousBurgersSpatialOp_apply, weightedConformableDeriv_const, deriv_id''] at heq
  simp only [deriv_const, mul_zero, mul_one, zero_sub, zero_eq_neg] at heq
  exact hx₀_ne heq

/-- Time-reparametrization equivalence for the viscous Burgers equation: for
$I \subseteq (0, \infty)$, the field $u(x, t) = v(x, \phi_\alpha(t))$ solves the conformable
viscous Burgers equation on $\Omega \times I$ if and only if $v(x, \tau)$ solves the classical
viscous Burgers equation `TauCeti.PDE.IsClassicalViscousBurgersOn` on
$\Omega \times \phi_\alpha(I)$. -/
theorem conformableBurgers_iff_classicalBurgers (R : TimeReparam) (ν : ℝ)
    (v : ℝ → ℝ → ℝ) (Ω : Set ℝ) {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    IsConformableViscousBurgersOn R ν (fun x t ↦ v x (R.φ t)) Ω I ↔
      TauCeti.PDE.IsClassicalViscousBurgersOn ν v Ω (R.φ '' I) := by
  rw [isConformableViscousBurgersOn_iff, TauCeti.PDE.isClassicalViscousBurgersOn_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    obtain ⟨hx1, hx2, ht1, hpde⟩ := h x hx t ht
    refine ⟨hx1, hx2, (differentiableAt_comp_φ_iff R (fun s ↦ v x s) (hI ht)).mp ht1, ?_⟩
    rw [TauCeti.PDE.viscousBurgersResidual_eq_zero_iff]
    rw [weightedConformableDeriv_comp_φ_eq_deriv R (fun s ↦ v x s) (hI ht)] at hpde
    exact hpde
  · intro h x hx t ht
    obtain ⟨hx1, hx2, hτ1, hres⟩ := h x hx (R.φ t) (mem_image_of_mem R.φ ht)
    refine ⟨hx1, hx2, (differentiableAt_comp_φ_iff R (fun s ↦ v x s) (hI ht)).mpr hτ1, ?_⟩
    rw [weightedConformableDeriv_comp_φ_eq_deriv R (fun s ↦ v x s) (hI ht)]
    exact (TauCeti.PDE.viscousBurgersResidual_eq_zero_iff ν v x (R.φ t)).mp hres

/-- Any classical viscous Burgers solution $v(x, \tau)$ on $\Omega \times J$ with
$\phi_\alpha(I) \subseteq J$ and $I \subseteq (0, \infty)$ pulls back via
$u(x, t) = v(x, \phi_\alpha(t))$ to a conformable viscous Burgers solution on $\Omega \times I$. -/
theorem isConformableViscousBurgersOn_of_classical (R : TimeReparam) {ν : ℝ}
    {v : ℝ → ℝ → ℝ} {Ω I J : Set ℝ} (hI : I ⊆ Ioi 0) (hmap : MapsTo R.φ I J)
    (hv : TauCeti.PDE.IsClassicalViscousBurgersOn ν v Ω J) :
    IsConformableViscousBurgersOn R ν (fun x t ↦ v x (R.φ t)) Ω I :=
  (conformableBurgers_iff_classicalBurgers R ν v Ω hI).mpr (hv.mono_time hmap.image_subset)

/-- Cole–Hopf theorem for the conformable viscous Burgers equation: if $\nu > 0$, $\Omega$ is
open, $I \subseteq (0, \infty)$, and $\theta(x, \tau)$ is a nonvanishing smooth solution of the
classical heat equation $\partial_\tau \theta = \nu \partial_x^2 \theta$ on
$\Omega \times \phi_\alpha(I)$ with commuting mixed partials, then
$u(x, t) = -2\nu \, \frac{\partial_x \theta(x, \phi_\alpha(t))}{\theta(x, \phi_\alpha(t))}$
solves `IsConformableViscousBurgersOn` on $\Omega \times I$. -/
theorem conformableBurgers_coleHopf_solution (R : TimeReparam) {ν : ℝ} (hν : 0 < ν)
    {θ : ℝ → ℝ → ℝ} {Ω I : Set ℝ} (hΩ : IsOpen Ω) (hI : I ⊆ Ioi 0)
    (hθ_ne : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I, θ x τ ≠ 0)
    (hθ_x : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I, DifferentiableAt ℝ (fun z ↦ θ z τ) x)
    (hθ_xx : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I, DifferentiableAt ℝ (deriv (fun z ↦ θ z τ)) x)
    (hθ_xxx : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I, DifferentiableAt ℝ (deriv (deriv (fun z ↦ θ z τ))) x)
    (hθ_τ : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I, DifferentiableAt ℝ (fun s ↦ θ x s) τ)
    (hθ_xτ : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I,
      DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ θ y s) x) τ)
    (hheat : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I,
      deriv (fun s ↦ θ x s) τ = ν * deriv (deriv (fun z ↦ θ z τ)) x)
    (hcomm : ∀ x ∈ Ω, ∀ τ ∈ R.φ '' I,
      deriv (fun s ↦ deriv (fun y ↦ θ y s) x) τ =
        deriv (fun y ↦ deriv (fun s ↦ θ y s) τ) x) :
    IsConformableViscousBurgersOn R ν
      (fun x t ↦ TauCeti.PDE.coleHopfTransform ν θ x (R.φ t)) Ω I :=
  (conformableBurgers_iff_classicalBurgers R ν (TauCeti.PDE.coleHopfTransform ν θ) Ω hI).mpr
    (TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform hν hΩ hθ_ne hθ_x hθ_xx hθ_xxx
      hθ_τ hθ_xτ hheat hcomm)

/-- Wood's exact non-trivial Cole–Hopf solution for the conformable viscous Burgers equation:
for every time reparametrization `R`, $\alpha_0 > 1$, and $\nu > 0$,
$u(x, t) = u_{\mathrm{Wood}, \alpha_0, \nu}(x, \phi_\alpha(t))$ solves
`IsConformableViscousBurgersOn` on $\mathbb{R} \times (0, \infty)$. -/
theorem conformableBurgers_woodSol (R : TimeReparam) {α₀ ν : ℝ} (hα₀ : 1 < α₀)
    (hν : 0 < ν) :
    IsConformableViscousBurgersOn R ν
      (fun x t ↦ TauCeti.PDE.woodBurgersSol α₀ ν x (R.φ t)) univ (Ioi 0) :=
  isConformableViscousBurgersOn_of_classical R Subset.rfl
    (fun _ ht ↦ (R.φ_pos ht).le)
    (TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol hα₀ hν Subset.rfl)

/-- Non-vanishing of the time-reparametrized Wood Burgers solution at the spatial midpoint
$x = 1/2$ and interior time $t = \phi_\alpha^{-1}(1) > 0$ (as well as at $t = \phi_\alpha^{-1}(0)
= 0$). -/
theorem conformableBurgers_woodSol_nontrivial (R : TimeReparam) {α₀ ν : ℝ} (hα₀ : 1 < α₀)
    (hν : 0 < ν) :
    R.φInv 1 ∈ Ioi 0 ∧
      TauCeti.PDE.woodBurgersSol α₀ ν (1 / 2) (R.φ (R.φInv 1)) ≠ 0 ∧
      TauCeti.PDE.woodBurgersSol α₀ ν (1 / 2) (R.φ (R.φInv 0)) ≠ 0 := by
  refine ⟨R.φInv_pos zero_lt_one, ?_, ?_⟩
  · rw [R.φ_φInv zero_lt_one, TauCeti.PDE.woodBurgersSol_eq,
      TauCeti.PDE.woodHeatPotential_apply]
    have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, add_zero, mul_one]
    have hpos : 0 < 2 * ν * Real.pi * Real.exp (-ν * Real.pi ^ 2 * 1) / α₀ := by positivity
    exact hpos.ne'
  · rw [R.φInv_zero, R.φ_zero]
    exact TauCeti.PDE.woodBurgersSol_half_zero_ne_zero hα₀ hν

/-- Non-vacuity witness for `IsConformableViscousBurgersOn`: for every time reparametrization `R`
and viscosity $\nu > 0$, there exists a global conformable viscous Burgers solution on
$\mathbb{R} \times (0, \infty)$ that is non-zero at $(1/2, \phi_\alpha^{-1}(1))$. -/
theorem exists_nontrivial_isConformableViscousBurgersOn (R : TimeReparam) {ν : ℝ}
    (hν : 0 < ν) :
    ∃ u : ℝ → ℝ → ℝ,
      IsConformableViscousBurgersOn R ν u univ (Ioi 0) ∧ u (1 / 2) (R.φInv 1) ≠ 0 :=
  ⟨fun x t ↦ TauCeti.PDE.woodBurgersSol 2 ν x (R.φ t),
    conformableBurgers_woodSol R one_lt_two hν,
    (conformableBurgers_woodSol_nontrivial R one_lt_two hν).2.1⟩

/-- Cole–Hopf initial heat potential
$\theta_0(y) = \exp\!\left(-\frac{1}{2\nu} \int_0^y f(z)\,dz\right)$
associated with an initial Burgers profile $f : \mathbb{R} \to \mathbb{R}$ and viscosity
$\nu > 0$. -/
def coleHopfInitialPotential (ν : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (-(1 / (2 * ν)) * ∫ z in (0 : ℝ)..y, f z)

/-- Definitional expansion of `coleHopfInitialPotential`. -/
theorem coleHopfInitialPotential_def (ν : ℝ) (f : ℝ → ℝ) :
    coleHopfInitialPotential ν f = fun y ↦ Real.exp (-(1 / (2 * ν)) * ∫ z in (0 : ℝ)..y, f z) :=
  by rfl

/-- Pointwise evaluation of `coleHopfInitialPotential`. -/
@[simp]
theorem coleHopfInitialPotential_apply (ν : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    coleHopfInitialPotential ν f y = Real.exp (-(1 / (2 * ν)) * ∫ z in (0 : ℝ)..y, f z) := by
  rfl

/-- Cauchy heat potential $\theta(x, \tau) = (e^{\nu \tau \Delta} \theta_0)(x)$ solving
$\partial_\tau \theta = \nu \partial_x^2 \theta$ with initial datum
$\theta(x, 0) = \theta_0(x)$. -/
def coleHopfCauchyPotential (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  TauCeti.heatCauchyPotential (coleHopfInitialPotential ν f) (ν * τ) x

/-- Definitional expansion of `coleHopfCauchyPotential`. -/
theorem coleHopfCauchyPotential_def (ν : ℝ) (f : ℝ → ℝ) :
    coleHopfCauchyPotential ν f =
      fun x τ ↦ TauCeti.heatCauchyPotential (coleHopfInitialPotential ν f) (ν * τ) x := by
  rfl

/-- Pointwise evaluation of `coleHopfCauchyPotential`. -/
@[simp]
theorem coleHopfCauchyPotential_apply (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) :
    coleHopfCauchyPotential ν f x τ =
      TauCeti.heatCauchyPotential (coleHopfInitialPotential ν f) (ν * τ) x := by
  rfl

/-- Initial value $\theta(x, 0) = \theta_0(x)$ of `coleHopfCauchyPotential`. -/
theorem coleHopfCauchyPotential_zero (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    coleHopfCauchyPotential ν f x 0 = coleHopfInitialPotential ν f x := by
  rw [coleHopfCauchyPotential_apply, mul_zero, TauCeti.heatCauchyPotential_zero]

/-- Explicit Gaussian integral representation of `coleHopfCauchyPotential` for $\nu > 0$ and
$\tau > 0$:
$$\theta(x, \tau) = \frac{1}{\sqrt{4\pi \nu \tau}} \int_{-\infty}^{\infty}
  \exp\!\left(-\frac{1}{2\nu} \int_0^y f(z)\,dz - \frac{(x - y)^2}{4\nu\tau}\right) dy.$$ -/
theorem coleHopfCauchyPotential_eq_integral {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℝ)
    (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    coleHopfCauchyPotential ν f x τ =
      (1 / Real.sqrt (4 * Real.pi * (ν * τ))) *
        ∫ y : ℝ, Real.exp (-(1 / (2 * ν)) * (∫ z in (0 : ℝ)..y, f z) -
          (x - y) ^ 2 / (4 * ν * τ)) := by
  rw [coleHopfCauchyPotential_apply, heatCauchyPotential_real_eq_integral (mul_pos hν hτ) x]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [coleHopfInitialPotential_apply, ← Real.exp_add]
  congr 1
  ring

private lemma fderiv_real_apply_one {h : ℝ → ℝ} {z : ℝ} (hd : DifferentiableAt ℝ h z) :
    fderiv ℝ h z 1 = deriv h z := by
  rw [hd.hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma contDiff_infty_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (deriv h) := by
  have heq : deriv h = fun y ↦ fderiv ℝ h y 1 :=
    funext fun y ↦ (fderiv_real_apply_one (hh.differentiable (by simp) y)).symm
  rw [heq]
  exact ((contDiff_infty_iff_fderiv.mp hh).2).clm_apply contDiff_const

private lemma differentiableAt_heatCauchyPotential_time {g : ℝ → ℝ}
    (_hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bound : ∀ᵐ y, ‖g y‖ ≤ M)
    {ν : ℝ} (hν : 0 < ν) (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential g (ν * s) x)
      (ν * deriv (deriv (TauCeti.heatCauchyPotential g (ν * τ))) x) τ := by
  have hs : 0 < ν * τ := mul_pos hν hτ
  have h1 := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le hg_bound hs x
  have h2 : HasDerivAt (fun s : ℝ ↦ ν * s) ν τ := by
    simpa using (hasDerivAt_id τ).const_mul ν
  have hcomp := h1.comp τ h2
  rw [laplacian_real_eq_deriv_deriv, mul_comm] at hcomp
  exact hcomp

private lemma hasDerivAt_deriv_heatCauchyPotential_space_time {g : ℝ → ℝ}
    (hg_diff : ContDiff ℝ 1 g) {M₁ : ℝ} (hg'_bound : ∀ y, ‖fderiv ℝ g y‖ ≤ M₁)
    {ν : ℝ} (hν : 0 < ν) (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ deriv (TauCeti.heatCauchyPotential g (ν * s)) x)
      (ν * deriv (deriv (deriv (TauCeti.heatCauchyPotential g (ν * τ)))) x) τ := by
  have hs : 0 < ν * τ := mul_pos hν hτ
  let g₁ : ℝ → ℝ := fun y ↦ fderiv ℝ g y 1
  have hg₁_bound : ∀ᵐ y, ‖g₁ y‖ ≤ M₁ := Eventually.of_forall fun y ↦ by
    calc ‖fderiv ℝ g y 1‖ ≤ ‖fderiv ℝ g y‖ * ‖(1 : ℝ)‖ := (fderiv ℝ g y).le_opNorm 1
      _ = ‖fderiv ℝ g y‖ := by simp
      _ ≤ M₁ := hg'_bound y
  have hslice : ∀ r : ℝ,
      deriv (TauCeti.heatCauchyPotential g r) x = TauCeti.heatCauchyPotential g₁ r x := by
    intro r
    have hfd := TauCeti.fderiv_heatCauchyPotential hg_diff hg'_bound r
    have hdiff : DifferentiableAt ℝ (TauCeti.heatCauchyPotential g r) x := by
      have hfd_at : HasFDerivAt (TauCeti.heatCauchyPotential g r)
          (TauCeti.heatCauchyPotential (fderiv ℝ g) r x) x :=
        TauCeti.hasFDerivAt_heatCauchyPotential
          (fun y ↦ (hg_diff.differentiable one_ne_zero y).hasFDerivAt)
          (hg_diff.continuous_fderiv one_ne_zero) hg'_bound r x
      exact hfd_at.differentiableAt
    rw [← fderiv_real_apply_one hdiff, hfd, TauCeti.heatCauchyPotential_def,
      TauCeti.heatCauchyPotential_def, ContinuousLinearMap.integral_apply]
    · simp only [smul_apply, smul_eq_mul, g₁]
    · have hfd_cont : Continuous (fderiv ℝ g) := hg_diff.continuous_fderiv one_ne_zero
      have hcont :
          Continuous (fun y : ℝ ↦ TauCeti.heatKernel (1 : ℝ) y • fderiv ℝ g (x - √r • y)) := by
        have hk : Continuous (TauCeti.heatKernel (E := ℝ) (1 : ℝ)) :=
          (TauCeti.contDiff_heatKernel (E := ℝ) (k := ∞) (1 : ℝ)).continuous
        fun_prop
      have hint_norm : Integrable (fun y : ℝ ↦ ‖TauCeti.heatKernel (1 : ℝ) y‖ * M₁) :=
        (TauCeti.integrable_heatKernel (E := ℝ) zero_lt_one).norm.mul_const M₁
      refine hint_norm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hg'_bound _) (norm_nonneg _)
  have hfun : (fun s ↦ deriv (TauCeti.heatCauchyPotential g (ν * s)) x) =
      fun s ↦ TauCeti.heatCauchyPotential g₁ (ν * s) x :=
    funext fun s ↦ hslice (ν * s)
  rw [hfun]
  have h1 :=
    TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le hg₁_bound hs x
  have h2 : HasDerivAt (fun s : ℝ ↦ ν * s) ν τ := by
    simpa using (hasDerivAt_id τ).const_mul ν
  have hcomp := h1.comp τ h2
  have heq_g₁ : TauCeti.heatCauchyPotential g₁ (ν * τ) =
      deriv (TauCeti.heatCauchyPotential g (ν * τ)) := by
    ext y
    have hfd := TauCeti.fderiv_heatCauchyPotential hg_diff hg'_bound (ν * τ)
    have hdiff : DifferentiableAt ℝ (TauCeti.heatCauchyPotential g (ν * τ)) y := by
      have hfd_at : HasFDerivAt (TauCeti.heatCauchyPotential g (ν * τ))
          (TauCeti.heatCauchyPotential (fderiv ℝ g) (ν * τ) y) y :=
        TauCeti.hasFDerivAt_heatCauchyPotential
          (fun z ↦ (hg_diff.differentiable one_ne_zero z).hasFDerivAt)
          (hg_diff.continuous_fderiv one_ne_zero) hg'_bound (ν * τ) y
      exact hfd_at.differentiableAt
    rw [← fderiv_real_apply_one hdiff, hfd, TauCeti.heatCauchyPotential_def,
      TauCeti.heatCauchyPotential_def, ContinuousLinearMap.integral_apply]
    · simp only [smul_apply, smul_eq_mul, g₁]
    · have hfd_cont : Continuous (fderiv ℝ g) := hg_diff.continuous_fderiv one_ne_zero
      have hcont : Continuous
          (fun z : ℝ ↦ TauCeti.heatKernel (1 : ℝ) z • fderiv ℝ g (y - √(ν * τ) • z)) := by
        have hk : Continuous (TauCeti.heatKernel (E := ℝ) (1 : ℝ)) :=
          (TauCeti.contDiff_heatKernel (E := ℝ) (k := ∞) (1 : ℝ)).continuous
        fun_prop
      have hint_norm : Integrable (fun z : ℝ ↦ ‖TauCeti.heatKernel (1 : ℝ) z‖ * M₁) :=
        (TauCeti.integrable_heatKernel (E := ℝ) zero_lt_one).norm.mul_const M₁
      refine hint_norm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hg'_bound _) (norm_nonneg _)
  rw [laplacian_real_eq_deriv_deriv, heq_g₁, mul_comm] at hcomp
  exact hcomp

/-- Cauchy heat potential Cole–Hopf theorem: for any bounded $C^1$ initial potential
$\theta_0 : \mathbb{R} \to \mathbb{R}$ bounded uniformly away from $0$ and $\infty$ with bounded
first derivative, $\theta(x, \tau) = (e^{\nu \tau \Delta} \theta_0)(x)$ solves
$\partial_\tau \theta = \nu \partial_x^2 \theta$ on $\mathbb{R} \times (0, \infty)$ and
$u(x, t) = -2\nu \partial_x \theta(x, \phi_\alpha(t)) / \theta(x, \phi_\alpha(t))$ solves
`IsConformableViscousBurgersOn` on $\mathbb{R} \times (0, \infty)$. -/
theorem heatCauchyPotential_coleHopf_solution (R : TimeReparam) {ν c M₀ M₁ : ℝ}
    (hν : 0 < ν) (hc : 0 < c) {θ₀ : ℝ → ℝ} (hθ₀_diff : ContDiff ℝ 1 θ₀)
    (hθ₀_lower : ∀ y, c ≤ θ₀ y) (hθ₀_bound : ∀ y, ‖θ₀ y‖ ≤ M₀)
    (hθ₀'_bound : ∀ y, ‖fderiv ℝ θ₀ y‖ ≤ M₁) :
    IsConformableViscousBurgersOn R ν
      (fun x t ↦ TauCeti.PDE.coleHopfTransform ν
        (fun y τ ↦ TauCeti.heatCauchyPotential θ₀ (ν * τ) y) x (R.φ t))
      univ (Ioi 0) := by
  have hθ₀_meas : AEStronglyMeasurable θ₀ := hθ₀_diff.continuous.aestronglyMeasurable
  have hθ₀_ae : ∀ᵐ y, ‖θ₀ y‖ ≤ M₀ := Eventually.of_forall hθ₀_bound
  have hsmooth : ∀ {τ : ℝ}, 0 < τ →
      ContDiff ℝ ∞ (fun z ↦ TauCeti.heatCauchyPotential θ₀ (ν * τ) z) := by
    intro τ hτ
    have heq : (fun z ↦ TauCeti.heatCauchyPotential θ₀ (ν * τ) z) =
        TauCeti.heatKernel (ν * τ) ⋆ θ₀ :=
      TauCeti.heatCauchyPotential_eq_convolution_fun θ₀ (mul_pos hν hτ)
    rw [heq]
    exact TauCeti.contDiff_heatKernel_convolution (mul_pos hν hτ) hθ₀_ae
  refine conformableBurgers_coleHopf_solution R hν isOpen_univ Subset.rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    have hs : 0 < ν * R.φ t := mul_pos hν (R.φ_pos ht)
    have hpos : 0 < TauCeti.heatCauchyPotential θ₀ (ν * R.φ t) x := by
      rw [TauCeti.heatCauchyPotential_def]
      have hint_pos :
          0 < ∫ y : ℝ, TauCeti.heatKernel 1 y • θ₀ (x - √(ν * R.φ t) • y) := by
        have hdom : Integrable (fun y : ℝ ↦ TauCeti.heatKernel (1 : ℝ) y * M₀) :=
          (TauCeti.integrable_heatKernel (E := ℝ) zero_lt_one).mul_const M₀
        have hint_f :
            Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y • θ₀ (x - √(ν * R.φ t) • y)) := by
          have hcont_f : Continuous
              (fun y : ℝ ↦ TauCeti.heatKernel (1 : ℝ) y • θ₀ (x - √(ν * R.φ t) • y)) := by
            have hk : Continuous (TauCeti.heatKernel (E := ℝ) (1 : ℝ)) :=
              (TauCeti.contDiff_heatKernel (E := ℝ) (k := ∞) (1 : ℝ)).continuous
            have hθc : Continuous θ₀ := hθ₀_diff.continuous
            fun_prop
          refine hdom.mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
          have hkpos : 0 ≤ TauCeti.heatKernel (1 : ℝ) y :=
            (TauCeti.heatKernel_pos (E := ℝ) zero_lt_one y).le
          rw [norm_smul, Real.norm_of_nonneg hkpos]
          exact mul_le_mul_of_nonneg_left (hθ₀_bound _) hkpos
        have hint_c : Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y * c) :=
          (TauCeti.integrable_heatKernel (E := ℝ) zero_lt_one).mul_const c
        have hle2 : (∫ y : ℝ, TauCeti.heatKernel 1 y * c) ≤
            ∫ y : ℝ, TauCeti.heatKernel 1 y • θ₀ (x - √(ν * R.φ t) • y) := by
          refine integral_mono hint_c hint_f fun y ↦ ?_
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hθ₀_lower _)
            (TauCeti.heatKernel_pos (E := ℝ) zero_lt_one y).le
        rw [integral_mul_const, TauCeti.integral_heatKernel zero_lt_one, one_mul] at hle2
        exact lt_of_lt_of_le hc hle2
      exact hint_pos
    exact hpos.ne'
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    exact ((hsmooth (R.φ_pos ht)).differentiable (by simp)).differentiableAt
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    exact ((contDiff_infty_deriv (hsmooth (R.φ_pos ht))).differentiable
      (by simp)).differentiableAt
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    have h2 := contDiff_infty_deriv (contDiff_infty_deriv (hsmooth (R.φ_pos ht)))
    exact (h2.differentiable (by simp)).differentiableAt
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    exact (differentiableAt_heatCauchyPotential_time hθ₀_meas hθ₀_ae hν x
      (R.φ_pos ht)).differentiableAt
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    exact (hasDerivAt_deriv_heatCauchyPotential_space_time hθ₀_diff hθ₀'_bound hν x
      (R.φ_pos ht)).differentiableAt
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    exact (differentiableAt_heatCauchyPotential_time hθ₀_meas hθ₀_ae hν x (R.φ_pos ht)).deriv
  · intro x _ τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    rw [(hasDerivAt_deriv_heatCauchyPotential_space_time hθ₀_diff hθ₀'_bound hν x
      (R.φ_pos ht)).deriv]
    have heq : (fun y ↦ deriv (fun s ↦ TauCeti.heatCauchyPotential θ₀ (ν * s) y) (R.φ t)) =
        fun y ↦ ν * deriv (deriv (TauCeti.heatCauchyPotential θ₀ (ν * R.φ t))) y :=
      funext fun y ↦
        (differentiableAt_heatCauchyPotential_time hθ₀_meas hθ₀_ae hν y (R.φ_pos ht)).deriv
    rw [heq]
    have h3 : DifferentiableAt ℝ (deriv (deriv (TauCeti.heatCauchyPotential θ₀ (ν * R.φ t)))) x :=
      ((contDiff_infty_deriv (contDiff_infty_deriv (hsmooth (R.φ_pos ht)))).differentiable
        (by simp)).differentiableAt
    rw [deriv_const_mul ν h3]

private lemma intervalIntegral_norm_le_integral {f : ℝ → ℝ} (hf_int : Integrable f) (y : ℝ) :
    ‖∫ z in (0 : ℝ)..y, f z‖ ≤ ∫ z : ℝ, ‖f z‖ := by
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
  · rw [intervalIntegral.integral_of_ge hy, norm_neg]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hf_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))

private lemma hasDerivAt_coleHopfInitialPotential {ν : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (y : ℝ) :
    HasDerivAt (coleHopfInitialPotential ν f)
      (coleHopfInitialPotential ν f y * (-(1 / (2 * ν)) * f y)) y := by
  have hint : HasDerivAt (fun w : ℝ ↦ ∫ z in (0 : ℝ)..w, f z) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 y)
      (hf_cont.stronglyMeasurableAtFilter _ _)
      hf_cont.continuousAt
  have hmul : HasDerivAt (fun w : ℝ ↦ -(1 / (2 * ν)) * ∫ z in (0 : ℝ)..w, f z)
      (-(1 / (2 * ν)) * f y) y :=
    hint.const_mul (-(1 / (2 * ν)))
  exact hmul.exp

/-- Direct Cole–Hopf Cauchy solution for the conformable viscous Burgers equation: for any
bounded continuous integrable initial datum $f : \mathbb{R} \to \mathbb{R}$ and $\nu > 0$,
$$u(x, t) = -2\nu \, \frac{\partial_x \theta(x, \phi_\alpha(t))}{\theta(x, \phi_\alpha(t))},
  \qquad \theta(x, \tau) = \frac{1}{\sqrt{4\pi\nu\tau}} \int_{-\infty}^{\infty}
  \exp\!\left(-\frac{1}{2\nu}\int_0^y f(z)\,dz - \frac{(x-y)^2}{4\nu\tau}\right) dy$$
solves `IsConformableViscousBurgersOn` on $\mathbb{R} \times (0, \infty)$ and satisfies the
initial condition $u(x, 0) = f(x)$ for every $x \in \mathbb{R}$. -/
theorem conformableBurgers_coleHopfCauchy_solution (R : TimeReparam) {ν Mf : ℝ}
    (hν : 0 < ν) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (hf_bound : ∀ y, ‖f y‖ ≤ Mf) :
    IsConformableViscousBurgersOn R ν
      (fun x t ↦ TauCeti.PDE.coleHopfTransform ν (coleHopfCauchyPotential ν f) x (R.φ t))
      univ (Ioi 0) ∧
      ∀ x : ℝ,
        TauCeti.PDE.coleHopfTransform ν (coleHopfCauchyPotential ν f) x (R.φ 0) = f x := by
  let B : ℝ := ∫ z : ℝ, ‖f z‖
  let c : ℝ := Real.exp (-B / (2 * ν))
  let M₀ : ℝ := Real.exp (B / (2 * ν))
  let M₁ : ℝ := M₀ * (|-(1 / (2 * ν))| * Mf)
  have hθ₀_lower : ∀ y, c ≤ coleHopfInitialPotential ν f y := by
    intro y
    rw [coleHopfInitialPotential_apply]
    refine Real.exp_le_exp.mpr ?_
    have hnorm := intervalIntegral_norm_le_integral hf_int y
    rw [Real.norm_eq_abs] at hnorm
    have h1 : -(1 / (2 * ν)) * (∫ z in (0 : ℝ)..y, f z) ≥ -(1 / (2 * ν)) * B := by
      have hpos : 0 ≤ 1 / (2 * ν) := by positivity
      have habs := abs_le.mp hnorm
      nlinarith
    linarith [show -B / (2 * ν) = -(1 / (2 * ν)) * B by ring]
  have hθ₀_bound : ∀ y, ‖coleHopfInitialPotential ν f y‖ ≤ M₀ := by
    intro y
    rw [coleHopfInitialPotential_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hnorm := intervalIntegral_norm_le_integral hf_int y
    rw [Real.norm_eq_abs] at hnorm
    have habs := abs_le.mp hnorm
    have hpos : 0 ≤ 1 / (2 * ν) := by positivity
    have h1 : -(1 / (2 * ν)) * (∫ z in (0 : ℝ)..y, f z) ≤ 1 / (2 * ν) * B := by nlinarith
    linarith [show B / (2 * ν) = 1 / (2 * ν) * B by ring]
  have hθ₀_deriv : ∀ y,
      deriv (coleHopfInitialPotential ν f) y =
        coleHopfInitialPotential ν f y * (-(1 / (2 * ν)) * f y) :=
    fun y ↦ (hasDerivAt_coleHopfInitialPotential hf_cont y).deriv
  have hθ₀_diff : ContDiff ℝ 1 (coleHopfInitialPotential ν f) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_coleHopfInitialPotential hf_cont y).differentiableAt, ?_⟩
    have heq : deriv (coleHopfInitialPotential ν f) =
        fun y ↦ coleHopfInitialPotential ν f y * (-(1 / (2 * ν)) * f y) :=
      funext hθ₀_deriv
    rw [heq]
    have hcont0 : Continuous (coleHopfInitialPotential ν f) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_coleHopfInitialPotential hf_cont y).continuousAt
    exact hcont0.mul (continuous_const.mul hf_cont)
  have hθ₀'_bound : ∀ y, ‖fderiv ℝ (coleHopfInitialPotential ν f) y‖ ≤ M₁ := by
    intro y
    have hfd : fderiv ℝ (coleHopfInitialPotential ν f) y =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (coleHopfInitialPotential ν f y * (-(1 / (2 * ν)) * f y)) :=
      (hasDerivAt_coleHopfInitialPotential hf_cont y).hasFDerivAt.fderiv
    have hnorm_le : ‖fderiv ℝ (coleHopfInitialPotential ν f) y‖ ≤
        ‖coleHopfInitialPotential ν f y * (-(1 / (2 * ν)) * f y)‖ := by
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simp [norm_mul, mul_comm]
    refine hnorm_le.trans ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hθ₀_bound y)
      (mul_le_mul_of_nonneg_left (hf_bound y) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · exact heatCauchyPotential_coleHopf_solution R hν (Real.exp_pos _) hθ₀_diff
      hθ₀_lower hθ₀_bound hθ₀'_bound
  · intro x
    rw [R.φ_zero, TauCeti.PDE.coleHopfTransform_apply]
    have hslice : (fun y ↦ coleHopfCauchyPotential ν f y 0) = coleHopfInitialPotential ν f :=
      funext fun y ↦ coleHopfCauchyPotential_zero ν f y
    rw [hslice, coleHopfCauchyPotential_zero, hθ₀_deriv x, coleHopfInitialPotential_apply]
    have hexp_ne : Real.exp (-(1 / (2 * ν)) * ∫ z in (0 : ℝ)..x, f z) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hν.ne', hexp_ne]

/-- Literal inner-integral expression written in Example 4 (following Eq. (7)) with upper limit
$x$ instead of the outer integration variable $y$. -/
def paperBurgersThetaLit (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  ∫ y : ℝ, Real.exp (-(1 / (2 * ν)) * (∫ z in (0 : ℝ)..x, f z) - (x - y) ^ 2 / (4 * ν * τ))

/-- Definitional unfolding of `paperBurgersThetaLit`. -/
theorem paperBurgersThetaLit_def (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) :
    paperBurgersThetaLit ν f x τ =
      ∫ y : ℝ, Real.exp (-(1 / (2 * ν)) * (∫ z in (0 : ℝ)..x, f z) -
        (x - y) ^ 2 / (4 * ν * τ)) := by
  rfl

/-- Pointwise evaluation of `paperBurgersThetaLit`. -/
@[simp]
theorem paperBurgersThetaLit_apply (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) :
    paperBurgersThetaLit ν f x τ =
      ∫ y : ℝ, Real.exp (-(1 / (2 * ν)) * (∫ z in (0 : ℝ)..x, f z) -
        (x - y) ^ 2 / (4 * ν * τ)) := by
  rfl

/-- Normalized form of the inner-integral expression with upper limit $x$. -/
def paperBurgersThetaNorm (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * ν * τ)) * paperBurgersThetaLit ν f x τ

/-- Definitional unfolding of `paperBurgersThetaNorm`. -/
theorem paperBurgersThetaNorm_def (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) :
    paperBurgersThetaNorm ν f x τ =
      (1 / Real.sqrt (4 * Real.pi * ν * τ)) * paperBurgersThetaLit ν f x τ := by
  rfl

/-- Pointwise evaluation of `paperBurgersThetaNorm`. -/
@[simp]
theorem paperBurgersThetaNorm_apply (ν : ℝ) (f : ℝ → ℝ) (x τ : ℝ) :
    paperBurgersThetaNorm ν f x τ =
      (1 / Real.sqrt (4 * Real.pi * ν * τ)) * paperBurgersThetaLit ν f x τ := by
  rfl

private lemma integral_exp_neg_sq_div {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * s))) = Real.sqrt (4 * Real.pi * s) := by
  have h1 : TauCeti.heatCauchyPotential (fun _ : ℝ ↦ (1 : ℝ)) s x = 1 := by
    rw [TauCeti.heatCauchyPotential_def]
    simpa only [smul_eq_mul, mul_one] using TauCeti.integral_heatKernel (E := ℝ) zero_lt_one
  have h2 := heatCauchyPotential_real_eq_integral (g := fun _ : ℝ ↦ (1 : ℝ)) hs x
  rw [h1] at h2
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
  have h3 := congrArg (Real.sqrt (4 * Real.pi * s) * ·) h2
  simp only [one_mul, mul_one] at h3
  rw [← mul_assoc, mul_one_div_cancel hsqrt_pos.ne', one_mul] at h3
  exact h3.symm

private lemma paperBurgersThetaLit_eq_mul {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ)
    (f : ℝ → ℝ) (x : ℝ) :
    paperBurgersThetaLit ν f x τ =
      Real.sqrt (4 * Real.pi * ν * τ) * coleHopfInitialPotential ν f x := by
  have hs : 0 < ν * τ := mul_pos hν hτ
  have heq : (fun y : ℝ ↦ Real.exp (-(1 / (2 * ν)) * (∫ z in (0 : ℝ)..x, f z) -
        (x - y) ^ 2 / (4 * ν * τ))) =
      fun y : ℝ ↦ coleHopfInitialPotential ν f x * Real.exp (-(x - y) ^ 2 / (4 * (ν * τ))) := by
    ext y
    rw [coleHopfInitialPotential_apply, ← Real.exp_add]
    congr 1
    ring
  rw [paperBurgersThetaLit_apply, heq, integral_const_mul, integral_exp_neg_sq_div hs x, mul_comm]
  congr 2
  ring

private lemma paperBurgersThetaNorm_eq_initial {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ)
    (f : ℝ → ℝ) (x : ℝ) :
    paperBurgersThetaNorm ν f x τ = coleHopfInitialPotential ν f x := by
  have hpos : 0 < Real.sqrt (4 * Real.pi * ν * τ) := Real.sqrt_pos.mpr (by positivity)
  rw [paperBurgersThetaNorm_apply, paperBurgersThetaLit_eq_mul hν hτ, ← mul_assoc,
    one_div_mul_cancel hpos.ne', one_mul]

/-- Erratum counterexample for the Cole–Hopf heat potential inner integration limit:
for $f(z) = e^{-z^2}$ and $\nu = 1$:
1. The normalized expression with upper limit $x$ reduces to $\theta_0(x)$ independently of $\tau$,
   so $\partial_\tau \theta_{\mathrm{norm}}(0, 1) = 0$ whereas
   $\partial_x^2 \theta_{\mathrm{norm}}(0, 1) = 1/4 \ne 0$.
2. The literal expression without normalization evaluates to $\sqrt{4\pi\tau}\,\theta_0(x)$, so
   $\partial_\tau \theta_{\mathrm{lit}}(0, 1) = \sqrt{\pi}$ whereas
   $\partial_x^2 \theta_{\mathrm{lit}}(0, 1) = \sqrt{\pi}/2 \ne \sqrt{\pi}$. -/
theorem example4_erratum_counterexample :
    let f : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2)
    (deriv (fun s ↦ paperBurgersThetaNorm 1 f 0 s) 1 = 0 ∧
      1 * deriv (deriv (fun z ↦ paperBurgersThetaNorm 1 f z 1)) 0 = 1 / 4 ∧
      deriv (fun s ↦ paperBurgersThetaNorm 1 f 0 s) 1 ≠
        1 * deriv (deriv (fun z ↦ paperBurgersThetaNorm 1 f z 1)) 0) ∧
    (deriv (fun s ↦ paperBurgersThetaLit 1 f 0 s) 1 = Real.sqrt Real.pi ∧
      1 * deriv (deriv (fun z ↦ paperBurgersThetaLit 1 f z 1)) 0 = Real.sqrt Real.pi / 2 ∧
      deriv (fun s ↦ paperBurgersThetaLit 1 f 0 s) 1 ≠
        1 * deriv (deriv (fun z ↦ paperBurgersThetaLit 1 f z 1)) 0) := by
  intro f
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_id.pow 2).neg
  have hθ₀_0 : coleHopfInitialPotential 1 f 0 = 1 := by
    simp [coleHopfInitialPotential_apply]
  have hf_0 : f 0 = 1 := by
    simp [f]
  have hf_deriv0 : HasDerivAt f 0 0 := by
    have hpow : HasDerivAt (fun z : ℝ ↦ -z ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
      norm_num
    simpa [f] using hpow.exp
  have hθ₀_hasDeriv : ∀ y : ℝ, HasDerivAt (coleHopfInitialPotential 1 f)
      (coleHopfInitialPotential 1 f y * (-(1 / 2) * f y)) y := by
    intro y
    simpa [mul_one] using hasDerivAt_coleHopfInitialPotential (ν := 1) hf_cont y
  have hθ₀_deriv_eq : deriv (coleHopfInitialPotential 1 f) =
      fun y : ℝ ↦ coleHopfInitialPotential 1 f y * (-(1 / 2) * f y) :=
    funext fun y ↦ (hθ₀_hasDeriv y).deriv
  have hθ₀_deriv2 : deriv (deriv (coleHopfInitialPotential 1 f)) 0 = 1 / 4 := by
    rw [hθ₀_deriv_eq]
    have h0 := hθ₀_hasDeriv 0
    rw [hθ₀_0, hf_0] at h0
    have hprod := h0.mul ((hf_deriv0.const_mul (-(1 / 2 : ℝ))))
    convert hprod.deriv using 1
    rw [hθ₀_0, hf_0]
    ring
  have hnorm_t : deriv (fun s ↦ paperBurgersThetaNorm 1 f 0 s) 1 = 0 := by
    have hev : (fun s ↦ paperBurgersThetaNorm 1 f 0 s) =ᶠ[𝓝 (1 : ℝ)]
        fun _ ↦ coleHopfInitialPotential 1 f 0 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
      exact paperBurgersThetaNorm_eq_initial zero_lt_one hs f 0
    rw [hev.deriv_eq, deriv_const]
  have hnorm_x : 1 * deriv (deriv (fun z ↦ paperBurgersThetaNorm 1 f z 1)) 0 = 1 / 4 := by
    have heq : (fun z ↦ paperBurgersThetaNorm 1 f z 1) = coleHopfInitialPotential 1 f :=
      funext fun z ↦ paperBurgersThetaNorm_eq_initial zero_lt_one zero_lt_one f z
    rw [heq, one_mul, hθ₀_deriv2]
  have hlit_t : deriv (fun s ↦ paperBurgersThetaLit 1 f 0 s) 1 = Real.sqrt Real.pi := by
    have hev : (fun s ↦ paperBurgersThetaLit 1 f 0 s) =ᶠ[𝓝 (1 : ℝ)]
        fun s ↦ Real.sqrt (4 * Real.pi * s) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
      rw [paperBurgersThetaLit_eq_mul zero_lt_one hs f 0, hθ₀_0, mul_one]
      congr 1
      ring
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (4 * Real.pi)
    have h4pi : (4 * Real.pi * 1 : ℝ) ≠ 0 := by positivity
    have hd := (hlin.sqrt h4pi).deriv
    rw [hd, mul_one]
    have h4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring
  have hlit_x : 1 * deriv (deriv (fun z ↦ paperBurgersThetaLit 1 f z 1)) 0 =
      Real.sqrt Real.pi / 2 := by
    have heq : (fun z ↦ paperBurgersThetaLit 1 f z 1) =
        fun z ↦ Real.sqrt (4 * Real.pi) * coleHopfInitialPotential 1 f z := by
      ext z
      rw [paperBurgersThetaLit_eq_mul zero_lt_one zero_lt_one f z, mul_one, mul_one]
    have hd1 : deriv (fun z ↦ Real.sqrt (4 * Real.pi) * coleHopfInitialPotential 1 f z) =
        fun z ↦ Real.sqrt (4 * Real.pi) * deriv (coleHopfInitialPotential 1 f) z := by
      ext z
      exact deriv_const_mul _ ((hθ₀_hasDeriv z).differentiableAt)
    have hd2 : deriv (fun z ↦ Real.sqrt (4 * Real.pi) * deriv (coleHopfInitialPotential 1 f) z) 0 =
        Real.sqrt (4 * Real.pi) * deriv (deriv (coleHopfInitialPotential 1 f)) 0 := by
      have hdiff1 : DifferentiableAt ℝ (deriv (coleHopfInitialPotential 1 f)) 0 := by
        rw [hθ₀_deriv_eq]
        exact ((hθ₀_hasDeriv 0).differentiableAt).mul
          (hf_deriv0.differentiableAt.const_mul (-(1 / 2 : ℝ)))
      exact deriv_const_mul _ hdiff1
    rw [one_mul, heq, hd1, hd2, hθ₀_deriv2]
    have h4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    ring
  refine ⟨⟨hnorm_t, hnorm_x, ?_⟩, ⟨hlit_t, hlit_x, ?_⟩⟩
  · rw [hnorm_t, hnorm_x]; norm_num
  · rw [hlit_t, hlit_x]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    intro h
    have h2 : Real.sqrt Real.pi = 0 := by linarith
    exact hpi h2

end

end

end Papers.arxiv_2512_22366
