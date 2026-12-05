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
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Conformable Heat Equation (`arXiv:2512.22366v1`, Section 4.2, Example 5)

Formalizes Example 5 of Section 4.2 of El Ghazouani, Amir, Mohamed, and Elomari
(`arXiv:2512.22366v1`) under standard Lean axioms, proving that the conformable heat equation
$D_\psi^\alpha u(x, t) = \partial_x^2 u(x, t)$ reduces via $u(x, t) = v(x, \phi_\alpha(t))$ to
the classical one-dimensional heat equation $\partial_\tau v(x, \tau) = \partial_x^2 v(x, \tau)$,
solved explicitly by the heat-kernel convolution $u(x, t) = (K_{\phi_\alpha(t)} \star f)(x)$ with
initial condition $u(x, 0) = f(x)$, and specializing to $\phi_\alpha(t) = t^\alpha / \alpha$.

## Main declarations

- `IsConformableHeatOn`, `IsClassicalHeatOn`: conformable and classical 1D heat equation
  predicates.
- `isConformableHeatOn_const`, `not_isConformableHeatOn_quadratic_space`: positive and negative
  sanity checks.
- `conformableHeat_iff_classicalHeat`: exact equivalence under $u(x, t) = v(x, \phi_\alpha(t))$.
- `isClassicalHeatOn_heatCauchyPotential`, `conformableHeat_cauchyPotential_sol`: Cauchy heat
  potential solution with initial value $u(x, 0) = f(x)$.
- `conformableHeat_khalil_heatKernel_conv`: explicit Khalil heat-kernel integral representation
  at $\tau = t^\alpha / \alpha$ using `_root_.conformableDeriv`.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 4.2, Example 5,
lines 352–383).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus MeasureTheory Set Topology
open scoped ContDiff Convolution Laplacian Real

public section

noncomputable section

private lemma heatDifferentiableAt_comp_φ_iff (R : TimeReparam) (w : ℝ → ℝ) {t : ℝ}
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

private lemma heatWeightedConformableDeriv_comp_φ_eq_deriv (R : TimeReparam) (w : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    weightedConformableDeriv R.ψ (fun s ↦ w (R.φ s)) t = deriv w (R.φ t) := by
  rw [R.weightedConformableDeriv_eq_deriv_comp_inv (fun s ↦ w (R.φ s)) ht]
  have heq : ((fun s ↦ w (R.φ s)) ∘ R.φInv) =ᶠ[𝓝 (R.φ t)] w := by
    filter_upwards [isOpen_Ioi.mem_nhds (R.φ_pos ht)] with τ hτ
    simp only [Function.comp_apply, R.φ_φInv hτ]
  exact heq.deriv_eq

private lemma heatLaplacian_real_eq_deriv_deriv (g : ℝ → ℝ) (x : ℝ) :
    Δ g x = deriv (deriv g) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

private lemma heatContDiff_infty_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (deriv h) := by
  have heq : deriv h = fun y ↦ fderiv ℝ h y 1 :=
    funext fun y ↦ by
      rw [(hh.differentiable (by simp) y).hasDerivAt.hasFDerivAt.fderiv]
      simp
  rw [heq]
  exact ((contDiff_infty_iff_fderiv.mp hh).2).clm_apply contDiff_const

private lemma heatCauchyPotential_real_eq_integral' {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (x : ℝ) :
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
heat equation $D_\psi^\alpha u(x, t) = \partial_x^2 u(x, t)$ on $\mathbb{R} \times I$ if for every
$x \in \mathbb{R}$ and $t \in I$, $u$ is twice spatially differentiable and once temporally
differentiable at $(x, t)$ and $D_\psi^\alpha u(x, t) = \partial_x^2 u(x, t)$. -/
def IsConformableHeatOn (R : TimeReparam) (u : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      weightedConformableDeriv R.ψ (fun s ↦ u x s) t = deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `IsConformableHeatOn`. -/
theorem isConformableHeatOn_def (R : TimeReparam) (u : ℝ → ℝ → ℝ) (I : Set ℝ) :
    IsConformableHeatOn R u I =
      (∀ x : ℝ, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          weightedConformableDeriv R.ψ (fun s ↦ u x s) t = deriv (deriv (fun y ↦ u y t)) x) := by
  rfl

/-- Pointwise characterization of `IsConformableHeatOn`. -/
@[simp]
theorem isConformableHeatOn_iff {R : TimeReparam} {u : ℝ → ℝ → ℝ} {I : Set ℝ} :
    IsConformableHeatOn R u I ↔
      ∀ x : ℝ, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          weightedConformableDeriv R.ψ (fun s ↦ u x s) t =
            deriv (deriv (fun y ↦ u y t)) x := by
  rfl

/-- A space-time function $v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ solves the classical
one-dimensional heat equation $\partial_\tau v(x, \tau) = \partial_x^2 v(x, \tau)$ on
$\mathbb{R} \times J$. -/
def IsClassicalHeatOn (v : ℝ → ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ τ ∈ J,
    DifferentiableAt ℝ (fun y ↦ v y τ) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ v y τ)) x ∧
      DifferentiableAt ℝ (fun s ↦ v x s) τ ∧
      deriv (fun s ↦ v x s) τ = deriv (deriv (fun y ↦ v y τ)) x

/-- Definitional unfolding of `IsClassicalHeatOn`. -/
theorem isClassicalHeatOn_def (v : ℝ → ℝ → ℝ) (J : Set ℝ) :
    IsClassicalHeatOn v J =
      (∀ x : ℝ, ∀ τ ∈ J,
        DifferentiableAt ℝ (fun y ↦ v y τ) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ v y τ)) x ∧
          DifferentiableAt ℝ (fun s ↦ v x s) τ ∧
          deriv (fun s ↦ v x s) τ = deriv (deriv (fun y ↦ v y τ)) x) := by
  rfl

/-- Pointwise characterization of `IsClassicalHeatOn`. -/
@[simp]
theorem isClassicalHeatOn_iff {v : ℝ → ℝ → ℝ} {J : Set ℝ} :
    IsClassicalHeatOn v J ↔
      ∀ x : ℝ, ∀ τ ∈ J,
        DifferentiableAt ℝ (fun y ↦ v y τ) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ v y τ)) x ∧
          DifferentiableAt ℝ (fun s ↦ v x s) τ ∧
          deriv (fun s ↦ v x s) τ = deriv (deriv (fun y ↦ v y τ)) x := by
  rfl

/-- Temporal monotonicity of `IsConformableHeatOn`. -/
theorem IsConformableHeatOn.mono_time {R : TimeReparam} {u : ℝ → ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hu : IsConformableHeatOn R u I₂) (hI : I₁ ⊆ I₂) :
    IsConformableHeatOn R u I₁ :=
  fun x t ht ↦ hu x t (hI ht)

/-- Temporal monotonicity of `IsClassicalHeatOn`. -/
theorem IsClassicalHeatOn.mono_time {v : ℝ → ℝ → ℝ} {J₁ J₂ : Set ℝ}
    (hv : IsClassicalHeatOn v J₂) (hJ : J₁ ⊆ J₂) :
    IsClassicalHeatOn v J₁ :=
  fun x τ hτ ↦ hv x τ (hJ hτ)

/-- Every constant function solves `IsConformableHeatOn`. -/
theorem isConformableHeatOn_const (R : TimeReparam) (c : ℝ) (I : Set ℝ) :
    IsConformableHeatOn R (fun _ _ ↦ c) I := by
  refine fun _ _ _ ↦ ⟨differentiableAt_const c, ?_, differentiableAt_const c, ?_⟩
  · have h0 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
    rw [h0]
    exact differentiableAt_const 0
  · rw [weightedConformableDeriv_const]
    simp

/-- Every constant function solves `IsClassicalHeatOn`. -/
theorem isClassicalHeatOn_const (c : ℝ) (J : Set ℝ) :
    IsClassicalHeatOn (fun _ _ ↦ c) J := by
  refine fun _ _ _ ↦ ⟨differentiableAt_const c, ?_, differentiableAt_const c, ?_⟩
  · have h0 : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
    rw [h0]
    exact differentiableAt_const 0
  · simp

/-- Non-tautology witness: the time-independent quadratic profile $u(x, t) = x^2$ fails
`IsConformableHeatOn` whenever $I$ is nonempty (since $D_\psi^\alpha(x^2) = 0 \ne 2 =
\partial_x^2(x^2)$). -/
theorem not_isConformableHeatOn_quadratic_space (R : TimeReparam) {I : Set ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) :
    ¬ IsConformableHeatOn R (fun x _ ↦ x ^ 2) I := by
  intro h
  have heq := (h 0 t₀ ht₀).2.2.2
  have h1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := by
    ext y
    simp
  have h2 : deriv (fun y : ℝ ↦ 2 * y) 0 = 2 := by
    simp
  rw [h1, h2, weightedConformableDeriv_const] at heq
  norm_num at heq

/-- Time-reparametrization equivalence for the heat equation: for $I \subseteq (0, \infty)$,
$u(x, t) = v(x, \phi_\alpha(t))$ solves the conformable heat equation on $\mathbb{R} \times I$ if
and only if $v(x, \tau)$ solves the classical heat equation on $\mathbb{R} \times \phi_\alpha(I)$.
-/
theorem conformableHeat_iff_classicalHeat (R : TimeReparam) (v : ℝ → ℝ → ℝ)
    {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    IsConformableHeatOn R (fun x t ↦ v x (R.φ t)) I ↔ IsClassicalHeatOn v (R.φ '' I) := by
  rw [isConformableHeatOn_iff, isClassicalHeatOn_iff]
  constructor
  · intro h x τ hτ
    rcases hτ with ⟨t, ht, rfl⟩
    obtain ⟨hx1, hx2, ht1, hpde⟩ := h x t ht
    refine ⟨hx1, hx2, (heatDifferentiableAt_comp_φ_iff R (fun s ↦ v x s) (hI ht)).mp ht1, ?_⟩
    rwa [heatWeightedConformableDeriv_comp_φ_eq_deriv R (fun s ↦ v x s) (hI ht)] at hpde
  · intro h x t ht
    obtain ⟨hx1, hx2, hτ1, hpde⟩ := h x (R.φ t) (mem_image_of_mem R.φ ht)
    refine ⟨hx1, hx2, (heatDifferentiableAt_comp_φ_iff R (fun s ↦ v x s) (hI ht)).mpr hτ1, ?_⟩
    rwa [heatWeightedConformableDeriv_comp_φ_eq_deriv R (fun s ↦ v x s) (hI ht)]

/-- The Cauchy heat potential $v(x, \tau) = (e^{\tau \Delta} f)(x)$ solves the classical
one-dimensional heat equation on $\mathbb{R} \times (0, \infty)$ for any essentially bounded
strongly measurable initial datum $f : \mathbb{R} \to \mathbb{R}$. -/
theorem isClassicalHeatOn_heatCauchyPotential {f : ℝ → ℝ}
    (_hf_meas : AEStronglyMeasurable f) {M : ℝ} (hf_bound : ∀ᵐ y, ‖f y‖ ≤ M) :
    IsClassicalHeatOn (fun x τ ↦ TauCeti.heatCauchyPotential f τ x) (Ioi 0) := by
  intro x τ hτ
  have hsmooth : ContDiff ℝ ∞ (fun y ↦ TauCeti.heatCauchyPotential f τ y) := by
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun f hτ]
    exact TauCeti.contDiff_heatKernel_convolution hτ hf_bound
  have ht := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le hf_bound hτ x
  refine ⟨(hsmooth.differentiable (by simp)).differentiableAt,
    ((heatContDiff_infty_deriv hsmooth).differentiable (by simp)).differentiableAt,
    ht.differentiableAt, ?_⟩
  rw [ht.deriv, heatLaplacian_real_eq_deriv_deriv]

/-- Cauchy heat kernel solution of the conformable heat equation: for any time reparametrization
`R` and any essentially bounded strongly measurable initial datum $f : \mathbb{R} \to \mathbb{R}$,
$u(x, t) = (e^{\phi_\alpha(t) \Delta} f)(x)$ solves `IsConformableHeatOn` on
$\mathbb{R} \times (0, \infty)$ and satisfies $u(x, 0) = f(x)$ for every $x \in \mathbb{R}$. -/
theorem conformableHeat_cauchyPotential_sol (R : TimeReparam) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f) {M : ℝ} (hf_bound : ∀ᵐ y, ‖f y‖ ≤ M) :
    IsConformableHeatOn R (fun x t ↦ TauCeti.heatCauchyPotential f (R.φ t) x) (Ioi 0) ∧
      ∀ x : ℝ, TauCeti.heatCauchyPotential f (R.φ 0) x = f x := by
  refine ⟨(conformableHeat_iff_classicalHeat R
      (fun x τ ↦ TauCeti.heatCauchyPotential f τ x) Subset.rfl).mpr
      ((isClassicalHeatOn_heatCauchyPotential hf_meas hf_bound).mono_time
        (image_subset_iff.mpr fun _ ht ↦ R.φ_pos ht)), ?_⟩
  intro x
  rw [R.φ_zero, TauCeti.heatCauchyPotential_zero]

/-- Khalil conformable heat kernel representation: for $\alpha > 0$ and any essentially bounded
strongly measurable $f : \mathbb{R} \to \mathbb{R}$,
$$u(x, t) = (K_{t^\alpha / \alpha} \star f)(x) =
  \frac{1}{\sqrt{4\pi (t^\alpha / \alpha)}} \int_{-\infty}^{\infty}
  f(y) \exp\!\left(-\frac{(x - y)^2}{4(t^\alpha / \alpha)}\right) dy$$
solves the Khalil conformable heat equation (using both `IsConformableHeatOn` and
`_root_.conformableDeriv α`) on $\mathbb{R} \times (0, \infty)$. -/
theorem conformableHeat_khalil_heatKernel_conv {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f) {M : ℝ} (hf_bound : ∀ᵐ y, ‖f y‖ ≤ M) :
    IsConformableHeatOn (khalilTimeReparam hα)
        (fun x t ↦ (TauCeti.heatKernel (t ^ α / α) ⋆ f) x) (Ioi 0) ∧
      (∀ x : ℝ, ∀ {t : ℝ}, 0 < t →
        conformableDeriv α (fun s ↦ (TauCeti.heatKernel (s ^ α / α) ⋆ f) x) t =
          deriv (deriv (fun y ↦ (TauCeti.heatKernel (t ^ α / α) ⋆ f) y)) x) ∧
      ∀ x : ℝ, ∀ {t : ℝ}, 0 < t →
        (TauCeti.heatKernel (t ^ α / α) ⋆ f) x =
          (1 / Real.sqrt (4 * Real.pi * (t ^ α / α))) *
            ∫ y : ℝ, f y * Real.exp (-(x - y) ^ 2 / (4 * (t ^ α / α))) := by
  let R := khalilTimeReparam hα
  have hsol := (conformableHeat_cauchyPotential_sol R hf_meas hf_bound).1
  have hmain : IsConformableHeatOn R
      (fun x t ↦ (TauCeti.heatKernel (t ^ α / α) ⋆ f) x) (Ioi 0) := by
    intro x t ht
    have heq_space : (fun y ↦ (TauCeti.heatKernel (t ^ α / α) ⋆ f) y) =
        fun y ↦ TauCeti.heatCauchyPotential f (R.φ t) y := by
      ext y
      rw [khalilTimeReparam_φ, TauCeti.heatCauchyPotential_eq_convolution f
        (div_pos (Real.rpow_pos_of_pos ht α) hα) y]
    have heq_time : (fun s ↦ (TauCeti.heatKernel (s ^ α / α) ⋆ f) x) =ᶠ[𝓝 t]
        fun s ↦ TauCeti.heatCauchyPotential f (R.φ s) x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [khalilTimeReparam_φ, TauCeti.heatCauchyPotential_eq_convolution f
        (div_pos (Real.rpow_pos_of_pos hs α) hα) x]
    obtain ⟨hx1, hx2, ht1, hpde⟩ := hsol x t ht
    have hcd : weightedConformableDeriv R.ψ (fun s ↦ (TauCeti.heatKernel (s ^ α / α) ⋆ f) x) t =
        weightedConformableDeriv R.ψ (fun s ↦ TauCeti.heatCauchyPotential f (R.φ s) x) t := by
      rw [R.weightedConformableDeriv_eq_deriv_comp_inv _ ht,
        R.weightedConformableDeriv_eq_deriv_comp_inv _ ht]
      have hcont : Tendsto R.φInv (𝓝 (R.φ t)) (𝓝 t) := by
        have h1 := (R.hasDerivAt_φInv (R.φ_pos ht)).continuousAt
        dsimp only [ContinuousAt] at h1
        rwa [R.φInv_φ ht] at h1
      exact (heq_time.comp_tendsto hcont).deriv_eq
    refine ⟨?_, ?_, ht1.congr_of_eventuallyEq heq_time, ?_⟩
    · simpa only [heq_space] using hx1
    · simpa only [heq_space] using hx2
    · rw [hcd]
      simpa only [heq_space] using hpde
  refine ⟨hmain, fun x {t} ht ↦ ?_, fun x {t} ht ↦ ?_⟩
  · have hpde := (hmain x t ht).2.2.2
    have hψ : R.ψ = fun s ↦ s ^ (1 - α) := funext (khalilTimeReparam_ψ hα)
    rwa [hψ, weightedConformableDeriv_khalil_eq] at hpde
  · have hτ : 0 < t ^ α / α := div_pos (Real.rpow_pos_of_pos ht α) hα
    rw [← TauCeti.heatCauchyPotential_eq_convolution f hτ x,
      heatCauchyPotential_real_eq_integral' hτ x]

end

end

end Papers.arxiv_2512_22366
