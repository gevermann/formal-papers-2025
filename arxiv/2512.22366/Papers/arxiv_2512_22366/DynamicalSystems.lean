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
public import PaperLib.Dynamics.PeriodicPts.FlowPeriod
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dynamical Systems and Chaos Time-Rescaling (`arXiv:2512.22366v1`, §§4.4, 5.1, 5.2)

Formalizes Sections 4.4, 5.1, and 5.2 of El Ghazouani, Amir, Mohamed, and Elomari
(`arXiv:2512.22366v1`) under standard Lean axioms:

- **Proposition 2** (Section 4.4): Autonomous conformable dynamical systems
  $D_\psi^\alpha \mathbf{x}(t) = \mathbf{f}(\mathbf{x}(t))$, $\mathbf{x}(0) = \mathbf{x}_0$ are
  equivalent via $\mathbf{x}(t) = \mathbf{y}(\phi_\alpha(t))$ to the classical autonomous systems
  $\mathbf{y}'(\tau) = \mathbf{f}(\mathbf{y}(\tau))$, $\mathbf{y}(0) = \mathbf{x}_0$.
- **Example 6** (Section 4.4): Equivalence of the conformable Lorenz system with weight
  $\psi_\alpha(t) = t^{1-\alpha}$ to the classical Lorenz system under $\tau = t^\alpha / \alpha$,
  both in vector form and componentwise, together with period rescaling
  $T \mapsto (\alpha T)^{1/\alpha}$ and $(t^\alpha + \alpha T)^{1/\alpha}$.
- **Remark 2 & Proposition 3** (Section 4.4): Invariance of equilibria, Jacobian linearizations
  and their eigenvalues, bifurcation parameter loci, exponential Lyapunov growth-rate scaling
  by $\phi_\alpha(t)/t$, positive and minimal flow periods, and sensitive dependence on initial
  conditions under smooth time reparametrization.
- **Proposition 4** (Section 5.1): Strict monotonicity and strict concavity of the Khalil time
  scale $\tau(t) = t^\alpha / \alpha$ ($0 < \alpha < 1$), short-time acceleration ($\tau'(t) > 1$
  for $0 < t < 1$) versus long-time deceleration ($\tau'(t) < 1$ for $t > 1$), exact crossover
  characterization $\tau(t) \le t \iff t \ge \alpha^{-1/(1-\alpha)}$ (refuting the claim
  $\tau(t) \le t$ for all $t > 1$ at $\alpha = 1/2, t = 2$), velocity distortion, and power-law
  clock linearization.
- **Proposition 5** (Section 5.2): Phase-space trajectory and two-dimensional coordinate
  projection invariance of the conformable Lorenz attractor together with exact velocity-norm
  scaling $\|x'(t)\| = t^{\alpha - 1} \|y'(t^\alpha / \alpha)\|$ and short-time amplification.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`):
- Section 4.4 (lines 451–581): Proposition 2, Example 6, Remark 2, and Proposition 3.
- Section 5.1 (lines 584–607): Proposition 4 (`khalilTimeScale`, `khalilTimeScale_le_self_iff`,
  `proposition4_crossover_counterexample`, `proposition4_velocity_distortion`,
  `proposition4_powerClock_linearization`).
- Section 5.2 (lines 608–682): Proposition 5 (`proposition5_chaotic_rescaling`).

## Formalization Notes

Section 5.1 (`Critical.tex`, line 593) states $\tau(t) = t^\alpha / \alpha \le t$ for all
$t > 1$ when $0 < \alpha < 1$; the true threshold is $t \ge \alpha^{-1/(1-\alpha)} > 1$, proved
in `khalilTimeScale_le_self_iff` and refuted at $\alpha = 1/2, t = 2$ in
`proposition4_crossover_counterexample`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

public section

/-! ### Section 4.4: Autonomous Dynamical Systems (Proposition 2) -/

section Proposition2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial value preservation $\mathbf{y}(\phi_\alpha(0)) = \mathbf{y}(0)$ for any
time reparametrization $R$. -/
theorem comp_φ_zero (R : TimeReparam) {X : Type*} (y : ℝ → X) : (y ∘ R.φ) 0 = y 0 := by
  simp [R.φ_zero]

/-- Initial value preservation $\mathbf{x}(\phi_\alpha^{-1}(0)) = \mathbf{x}(0)$ for any
time reparametrization $R$. -/
theorem comp_φInv_zero (R : TimeReparam) {X : Type*} (x : ℝ → X) :
    (x ∘ R.φInv) 0 = x 0 := by
  simp [R.φInv_zero]

/-- **Proposition 2** (`arXiv:2512.22366v1`, Section 4.4): On $(0, \infty)$,
$\mathbf{x}(t) = \mathbf{y}(\phi_\alpha(t))$ is a trajectory of the autonomous conformable
dynamical system $D_\psi^\alpha \mathbf{x}(t) = \mathbf{f}(\mathbf{x}(t))$ if and only if
$\mathbf{y}(\tau)$ is a trajectory of the classical autonomous dynamical system
$\mathbf{y}'(\tau) = \mathbf{f}(\mathbf{y}(\tau))$. -/
theorem proposition2_autonomous_ode_iff (R : TimeReparam) (f : E → E) (y : ℝ → E) :
    IsConformableODETraj R (fun _ v ↦ f v) (y ∘ R.φ) ↔
      IsClassicalODETraj (fun _ v ↦ f v) y := by
  rw [isConformableODETraj_iff, isClassicalODETraj_iff]
  constructor
  · intro hx τ hτ
    have ht : 0 < R.φInv τ := R.φInv_pos hτ
    have hconf := (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
      (y ∘ R.φ) (f ((y ∘ R.φ) (R.φInv τ))) ht).mp (hx (R.φInv τ) ht)
    rw [Function.comp_apply, R.φ_φInv hτ] at hconf
    refine hconf.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    exact (congrArg y (R.φ_φInv hs)).symm
  · intro hy t ht
    have hτ : 0 < R.φ t := R.φ_pos ht
    have hclass : HasDerivAt ((y ∘ R.φ) ∘ R.φInv) (f ((y ∘ R.φ) t)) (R.φ t) := by
      refine (hy (R.φ t) hτ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hτ] with s hs
      exact congrArg y (R.φ_φInv hs)
    exact (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv
      (y ∘ R.φ) (f ((y ∘ R.φ) t)) ht).mpr hclass

/-- Inverse-coordinate form of **Proposition 2** (`arXiv:2512.22366v1`, Section 4.4):
$\mathbf{y}(\tau) = \mathbf{x}(\phi_\alpha^{-1}(\tau))$ satisfies the classical autonomous system
$\mathbf{y}'(\tau) = \mathbf{f}(\mathbf{y}(\tau))$ on $(0, \infty)$ if and only if
$\mathbf{x}(t)$ satisfies $D_\psi^\alpha \mathbf{x}(t) = \mathbf{f}(\mathbf{x}(t))$. -/
theorem proposition2_autonomous_ode_comp_φInv_iff (R : TimeReparam) (f : E → E) (x : ℝ → E) :
    IsClassicalODETraj (fun _ v ↦ f v) (x ∘ R.φInv) ↔
      IsConformableODETraj R (fun _ v ↦ f v) x := by
  rw [isClassicalODETraj_iff, isConformableODETraj_iff]
  constructor
  · intro hy t ht
    exact (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv x (f (x t)) ht).mpr
      (by simpa [R.φInv_φ ht] using hy (R.φ t) (R.φ_pos ht))
  · intro hx τ hτ
    have ht : 0 < R.φInv τ := R.φInv_pos hτ
    simpa [R.φ_φInv hτ] using
      (R.hasWeightedConformableDerivAt_iff_hasDerivAt_comp_inv x (f (x (R.φInv τ))) ht).mp
        (hx (R.φInv τ) ht)

/-- Initial-value problem equivalence for **Proposition 2** (`arXiv:2512.22366v1`, Section 4.4):
combining trajectory equivalence on $(0, \infty)$ with the initial condition at $t = 0$. -/
theorem proposition2_autonomous_ivp_iff (R : TimeReparam) (f : E → E) (y : ℝ → E) (x₀ : E) :
    (IsConformableODETraj R (fun _ v ↦ f v) (y ∘ R.φ) ∧ (y ∘ R.φ) 0 = x₀) ↔
      (IsClassicalODETraj (fun _ v ↦ f v) y ∧ y 0 = x₀) := by
  rw [proposition2_autonomous_ode_iff, comp_φ_zero]

end Proposition2

/-! ### Section 4.4, Example 6: Conformable Lorenz System and Period Rescaling -/

section Example6

/-- **Example 6** (`arXiv:2512.22366v1`, Section 4.4): For $\alpha > 0$ and weight
$\psi_\alpha(t) = t^{1-\alpha}$, $\mathbf{x}(t) = \mathbf{y}(t^\alpha / \alpha)$ solves the
conformable Lorenz system on $(0, \infty)$ if and only if $\mathbf{y}(\tau)$ solves the classical
Lorenz system on $(0, \infty)$. -/
theorem example6_conformable_lorenz_iff {α : ℝ} (hα : 0 < α) (σ ρ β : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsConformableODETraj (khalilTimeReparam hα) (fun _ v ↦ lorenzField σ ρ β v)
        (fun t ↦ y (t ^ α / α)) ↔
      IsClassicalODETraj (fun _ v ↦ lorenzField σ ρ β v) y := by
  have hcomp : (fun t ↦ y (t ^ α / α)) = y ∘ (khalilTimeReparam hα).φ := by
    ext t
    simp [khalilTimeReparam_φ]
  rw [hcomp]
  exact proposition2_autonomous_ode_iff (khalilTimeReparam hα) (lorenzField σ ρ β) y

/-- Coordinate-wise form of **Example 6** (`arXiv:2512.22366v1`, Section 4.4): a curve
$\mathbf{x}(t) = (x_0(t), x_1(t), x_2(t))$ in $\mathbb{R}^3$ satisfies the vector conformable
Lorenz equation if and only if each coordinate satisfies its scalar conformable Lorenz equation
for $t > 0$. -/
theorem example6_conformable_lorenz_coord_iff {α : ℝ} (hα : 0 < α) (σ ρ β : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsConformableODETraj (khalilTimeReparam hα) (fun _ v ↦ lorenzField σ ρ β v) x ↔
      ∀ t : ℝ, 0 < t →
        HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - α)) (fun s ↦ x s 0)
            (σ * (x t 1 - x t 0)) t ∧
          HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - α)) (fun s ↦ x s 1)
            (ρ * x t 0 - x t 1 - x t 0 * x t 2) t ∧
          HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - α)) (fun s ↦ x s 2)
            (x t 0 * x t 1 - β * x t 2) t := by
  rw [isConformableODETraj_iff]
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  refine forall₂_congr fun t ht ↦ ?_
  have hψ : ((khalilTimeReparam hα).ψ t) ≠ 0 := (khalilTimeReparam hα).ψ_ne_zero ht
  have hψ_eq : (khalilTimeReparam hα).ψ = fun s : ℝ ↦ s ^ (1 - α) := by
    ext s; exact khalilTimeReparam_ψ hα s
  rw [hψ_eq] at hψ ⊢
  rw [hasWeightedConformableDerivAt_iff_hasDerivAt (ψ := fun s : ℝ ↦ s ^ (1 - α)) hψ,
    hasWeightedConformableDerivAt_iff_hasDerivAt (ψ := fun s : ℝ ↦ s ^ (1 - α)) hψ,
    hasWeightedConformableDerivAt_iff_hasDerivAt (ψ := fun s : ℝ ↦ s ^ (1 - α)) hψ,
    hasWeightedConformableDerivAt_iff_hasDerivAt (ψ := fun s : ℝ ↦ s ^ (1 - α)) hψ]
  have he : HasDerivAt x ((t ^ (1 - α))⁻¹ • lorenzField σ ρ β (x t)) t ↔
      HasDerivAt (fun s ↦ e (x s)) (e ((t ^ (1 - α))⁻¹ • lorenzField σ ρ β (x t))) t := by
    refine ⟨fun hx ↦ e.hasFDerivAt.comp_hasDerivAt t hx, fun hx ↦ ?_⟩
    convert e.symm.hasFDerivAt.comp_hasDerivAt t hx using 1
    · exact funext fun s ↦ (e.symm_apply_apply (x s)).symm
    · exact (e.symm_apply_apply _).symm
  have he_apply : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), e v i = v i := fun _ _ ↦ rfl
  have h1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have h2 : (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) := rfl
  rw [he, hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    IsEmpty.forall_iff]
  simp only [he_apply, PiLp.smul_apply, smul_eq_mul, and_true]
  rw [h1, h2, lorenzField_apply_zero, lorenzField_apply_one, lorenzField_apply_two]

/-- Period rescaling in **Example 6** (`arXiv:2512.22366v1`, Section 4.4): if $\mathbf{y}(\tau)$
is $T$-periodic on $[0, \infty)$ ($T > 0$), then $\mathbf{x}(t) = \mathbf{y}(t^\alpha / \alpha)$
returns to $\mathbf{x}(0)$ at $t = (\alpha T)^{1/\alpha}$ and satisfies
$\mathbf{x}((t^\alpha + \alpha T)^{1/\alpha}) = \mathbf{x}(t)$ for all $t > 0$. -/
theorem example6_period_rescaling {α : ℝ} (hα : 0 < α) {X : Type*} (y : ℝ → X)
    {T : ℝ} (hT : 0 < T) (hper : ∀ τ : ℝ, 0 ≤ τ → y (τ + T) = y τ) :
    let x : ℝ → X := fun t ↦ y (t ^ α / α)
    x ((α * T) ^ α⁻¹) = x 0 ∧
      ∀ t : ℝ, 0 < t → x ((t ^ α + α * T) ^ α⁻¹) = x t := by
  dsimp only
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hpos : 0 < α * T := mul_pos hα hT
    have harg : ((α * T) ^ α⁻¹) ^ α / α = 0 + T := by
      rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one,
        mul_div_cancel_left₀ _ hα.ne', zero_add]
    rw [harg, hper 0 le_rfl, Real.zero_rpow hα.ne', zero_div]
  · have hpos : 0 < t ^ α + α * T := add_pos (Real.rpow_pos_of_pos ht α) (mul_pos hα hT)
    have harg : ((t ^ α + α * T) ^ α⁻¹) ^ α / α = t ^ α / α + T := by
      rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one, add_div,
        mul_div_cancel_left₀ _ hα.ne']
    rw [harg, hper (t ^ α / α) (div_nonneg (Real.rpow_nonneg ht.le α) hα.le)]

end Example6

/-! ### Section 4.4, Remark 2 & Proposition 3: Invariance of Qualitative Properties -/

section Proposition3

/-- **Proposition 3(1)** (`arXiv:2512.22366v1`, Section 4.4): $\mathbf{x}_0$ is an equilibrium
point ($\mathbf{f}(\mathbf{x}_0) = 0$) if and only if the constant curve $t \mapsto \mathbf{x}_0$
is a conformable trajectory, if and only if $\tau \mapsto \mathbf{x}_0$ is a classical
trajectory. -/
theorem proposition3_fixed_points (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (x₀ : E) :
    (f x₀ = 0 ↔ IsConformableODETraj R (fun _ v ↦ f v) (fun _ ↦ x₀)) ∧
      (IsConformableODETraj R (fun _ v ↦ f v) (fun _ ↦ x₀) ↔
        IsClassicalODETraj (fun _ v ↦ f v) (fun _ ↦ x₀)) := by
  have heq : IsConformableODETraj R (fun _ v ↦ f v) (fun _ ↦ x₀) ↔
      IsClassicalODETraj (fun _ v ↦ f v) (fun _ ↦ x₀) :=
    proposition2_autonomous_ode_iff R f (fun _ ↦ x₀)
  refine ⟨?_, heq⟩
  rw [heq, isClassicalODETraj_iff]
  refine ⟨fun hf0 τ _ ↦ hf0 ▸ hasDerivAt_const τ x₀, fun htraj ↦ ?_⟩
  exact (htraj 1 zero_lt_one).unique (hasDerivAt_const (1 : ℝ) x₀)

/-- **Proposition 3(2)** (`arXiv:2512.22366v1`, Section 4.4): For a differentiable autonomous
vector field $\mathbf{f}$ with Fréchet derivative $Df$ at $\mathbf{x}_0$, the linearized
conformable system $D_\psi^\alpha \mathbf{v}(t) = Df(\mathbf{v}(t))$ is equivalent to the
linearized classical system $\mathbf{w}'(\tau) = Df(\mathbf{w}(\tau))$ via
$\mathbf{v} = \mathbf{w} \circ \phi_\alpha$, with identical Jacobian operator and eigenvalues. -/
theorem proposition3_linearization_eigenvalues (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {Df : E →L[ℝ] E} (hf : HasFDerivAt f Df x₀)
    (w : ℝ → E) (μ : ℝ) :
    (IsConformableODETraj R (fun _ v ↦ Df v) (w ∘ R.φ) ↔
        IsClassicalODETraj (fun _ v ↦ Df v) w) ∧
      (Module.End.HasEigenvalue (fderiv ℝ f x₀ : E →ₗ[ℝ] E) μ ↔
        Module.End.HasEigenvalue (Df : E →ₗ[ℝ] E) μ) := by
  refine ⟨proposition2_autonomous_ode_iff R (fun v ↦ Df v) w, ?_⟩
  rw [hf.fderiv]

/-- **Remark 2 (Lyapunov / exponential growth rate scaling and bifurcation parameter invariance,
`arXiv:2512.22366v1`, Section 4.4)**:
1. Along any classical exponential mode $\mathbf{w}(\tau) = e^{\mu \tau} \mathbf{v}_0$ with
   $\mathbf{v}_0 \ne 0$, the reparametrized mode $\mathbf{v}(t) = \mathbf{w}(\phi_\alpha(t))$
   satisfies $t^{-1} \ln(\|\mathbf{v}(t)\| / \|\mathbf{v}_0\|) = \mu \cdot (\phi_\alpha(t) / t)$
   for all $t > 0$.
2. For a parameter-dependent family $\mathbf{f}_\mu$, equilibrium-bifurcation parameter values
   (where $0$ is an eigenvalue of $Df_\mu(\mathbf{x}^*)$) are identical for the conformable and
   classical systems. -/
theorem remark2_lyapunov_rate_and_bifurcation (R : TimeReparam)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ : E) (hv₀ : v₀ ≠ 0) (μ t : ℝ) (_ht : 0 < t)
    (f : ℝ → E → E) (x₀ : E) (μc : ℝ) :
    Real.log (‖Real.exp (μ * R.φ t) • v₀‖ / ‖v₀‖) / t = μ * (R.φ t / t) ∧
      ((f μc x₀ = 0 ∧ Module.End.HasEigenvalue (fderiv ℝ (f μc) x₀ : E →ₗ[ℝ] E) (0 : ℝ)) ↔
        (IsConformableODETraj R (fun _ v ↦ f μc v) (fun _ ↦ x₀) ∧
          Module.End.HasEigenvalue (fderiv ℝ (f μc) x₀ : E →ₗ[ℝ] E) (0 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · have hnorm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_div_cancel_right₀ _ hnorm, Real.log_exp]
    ring
  · exact and_congr_left' (proposition3_fixed_points R (f μc) x₀).1

/-- **Proposition 3(3)** (positive flow periods, `arXiv:2512.22366v1`, Section 4.4): For $T \ge 0$,
$T$ is a positive period of the classical flow at $\mathbf{x}_0$ if and only if
$\phi_\alpha^{-1}(T) > 0$ and $\mathrm{flow}(\phi_\alpha(\phi_\alpha^{-1}(T)), \mathbf{x}_0) =
\mathbf{x}_0$. -/
theorem proposition3_isFlowPeriod_iff (R : TimeReparam) {X : Type*}
    (flow : ℝ → X → X) (x₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    Dynamics.IsFlowPeriod flow x₀ T ↔
      0 < R.φInv T ∧ flow (R.φ (R.φInv T)) x₀ = x₀ := by
  rw [Dynamics.isFlowPeriod_iff]
  rcases eq_or_lt_of_le hT with rfl | hpos
  · simp [R.φInv_zero]
  · refine ⟨fun ⟨_, hfix⟩ ↦ ⟨R.φInv_pos hpos, by rwa [R.φ_φInv hpos]⟩,
      fun ⟨_, hfix⟩ ↦ ⟨hpos, by rwa [R.φ_φInv hpos] at hfix⟩⟩

/-- **Proposition 3(3)** (minimal positive periods, `arXiv:2512.22366v1`, Section 4.4): For
$T \ge 0$, $T$ is the minimal positive period of the classical flow at $\mathbf{x}_0$ if and only
if $\phi_\alpha^{-1}(T) > 0$, $\mathrm{flow}(\phi_\alpha(\phi_\alpha^{-1}(T)), \mathbf{x}_0) =
\mathbf{x}_0$, and no $t \in (0, \phi_\alpha^{-1}(T))$ fixes $\mathbf{x}_0$ under the
reparametrized evolution $(t, x) \mapsto \mathrm{flow}(\phi_\alpha(t), x)$. -/
theorem proposition3_isMinimalPeriod_iff (R : TimeReparam) {X : Type*}
    (flow : ℝ → X → X) (x₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    Dynamics.IsMinimalPeriod flow x₀ T ↔
      0 < R.φInv T ∧ flow (R.φ (R.φInv T)) x₀ = x₀ ∧
        ∀ t : ℝ, 0 < t → t < R.φInv T → flow (R.φ t) x₀ ≠ x₀ := by
  rw [Dynamics.isMinimalPeriod_iff]
  rcases eq_or_lt_of_le hT with rfl | hpos
  · simp [R.φInv_zero]
  · refine ⟨fun ⟨_, hfix, hmin⟩ ↦ ⟨R.φInv_pos hpos, by rwa [R.φ_φInv hpos], fun t ht0 htT ↦ ?_⟩,
      fun ⟨_, hfix, hmin⟩ ↦ ⟨hpos, by rwa [R.φ_φInv hpos] at hfix, fun τ hτ0 hτT ↦ ?_⟩⟩
    · have hφt_lt : R.φ t < T := by
        simpa [R.φ_φInv hpos] using R.strictMonoOn_φ_Ioi ht0 (R.φInv_pos hpos) htT
      exact hmin (R.φ t) (R.φ_pos ht0) hφt_lt
    · have ht_lt : R.φInv τ < R.φInv T := R.strictMonoOn_φInv_Ioi hτ0 hpos hτT
      simpa [R.φ_φInv hτ0] using hmin (R.φInv τ) (R.φInv_pos hτ0) ht_lt

/-- Reparametrized minimal-period equivalence for **Proposition 3(3)** (`arXiv:2512.22366v1`,
Section 4.4): $T \ge 0$ is the minimal positive period of `flow` at $\mathbf{x}_0$ if and only if
$\phi_\alpha^{-1}(T)$ is the minimal positive period of
$(t, x) \mapsto \mathrm{flow}(\phi_\alpha(t), x)$ at $\mathbf{x}_0$. -/
theorem proposition3_reparamFlow_minimalPeriod_iff (R : TimeReparam) {X : Type*}
    (flow : ℝ → X → X) (x₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    Dynamics.IsMinimalPeriod flow x₀ T ↔
      Dynamics.IsMinimalPeriod (fun t x ↦ flow (R.φ t) x) x₀ (R.φInv T) := by
  rw [proposition3_isMinimalPeriod_iff R flow x₀ hT, Dynamics.isMinimalPeriod_iff]

/-- Sensitive dependence on initial conditions at $\mathbf{x}_0$ with sensitivity constant
$\delta > 0$: arbitrarily close to $\mathbf{x}_0$ there exists a point $\mathbf{y}$ whose
forward trajectory separates from $\mathbf{x}_0$ by at least $\delta$ at some positive time. -/
def HasSensitiveDependenceOnIC {X : Type*} [PseudoMetricSpace X]
    (flow : ℝ → X → X) (x₀ : X) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ y : X, dist y x₀ < ε ∧ ∃ τ : ℝ, 0 < τ ∧ δ ≤ dist (flow τ y) (flow τ x₀)

/-- Definitional unfolding of `HasSensitiveDependenceOnIC`. -/
theorem hasSensitiveDependenceOnIC_def {X : Type*} [PseudoMetricSpace X]
    (flow : ℝ → X → X) (x₀ : X) (δ : ℝ) :
    HasSensitiveDependenceOnIC flow x₀ δ =
      (0 < δ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ y : X, dist y x₀ < ε ∧ ∃ τ : ℝ, 0 < τ ∧ δ ≤ dist (flow τ y) (flow τ x₀)) := by
  rfl

/-- Simp characterization of `HasSensitiveDependenceOnIC`. -/
@[simp]
theorem hasSensitiveDependenceOnIC_iff {X : Type*} [PseudoMetricSpace X]
    {flow : ℝ → X → X} {x₀ : X} {δ : ℝ} :
    HasSensitiveDependenceOnIC flow x₀ δ ↔
      0 < δ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ y : X, dist y x₀ < ε ∧ ∃ τ : ℝ, 0 < τ ∧ δ ≤ dist (flow τ y) (flow τ x₀) := by
  rfl

/-- **Proposition 3(4)** (`arXiv:2512.22366v1`, Section 4.4): Sensitive dependence on initial
conditions at $\mathbf{x}_0$ is invariant under any time reparametrization $R$. -/
theorem proposition3_sensitivity_invariance (R : TimeReparam)
    {X : Type*} [PseudoMetricSpace X] (flow : ℝ → X → X) (x₀ : X) (δ : ℝ) :
    HasSensitiveDependenceOnIC flow x₀ δ ↔
      HasSensitiveDependenceOnIC (fun t x ↦ flow (R.φ t) x) x₀ δ := by
  simp only [hasSensitiveDependenceOnIC_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦
    exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨τ, hτ, hdist⟩
    refine ⟨R.φInv τ, R.φInv_pos hτ, ?_⟩
    rwa [R.φ_φInv hτ]
  · rintro ⟨t, ht, hdist⟩
    exact ⟨R.φ t, R.φ_pos ht, hdist⟩

end Proposition3

/-! ### Section 5.1, Proposition 4: Concavity, Acceleration/Deceleration, and Crossover -/

section Proposition4

/-- Khalil conformable time transformation $\tau(t) = t^\alpha / \alpha$
(`arXiv:2512.22366v1`, Section 5.1). -/
noncomputable def khalilTimeScale (α t : ℝ) : ℝ := t ^ α / α

/-- Definitional unfolding of `khalilTimeScale`. -/
theorem khalilTimeScale_def (α : ℝ) : khalilTimeScale α = fun t ↦ t ^ α / α := by
  rfl

/-- Simp evaluation of `khalilTimeScale`. -/
@[simp]
theorem khalilTimeScale_apply (α t : ℝ) : khalilTimeScale α t = t ^ α / α := by
  rfl

/-- For $\alpha > 0$, $t \mapsto t^\alpha / \alpha$ is strictly increasing on $[0, \infty)$
(`arXiv:2512.22366v1`, Section 5.1). -/
theorem strictMonoOn_khalilTimeScale {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (khalilTimeScale α) (Ici 0) := by
  have heq : EqOn (khalilTimeScale α) (khalilTimeReparam hα).φ (Ici 0) := fun t _ ↦ by
    simp [khalilTimeReparam_φ]
  exact (khalilTimeReparam hα).strictMonoOn_φ_Ici.congr heq.symm

/-- For $0 < \alpha < 1$, $t \mapsto t^\alpha / \alpha$ is strictly concave on $(0, \infty)$
(`arXiv:2512.22366v1`, Section 5.1). -/
theorem strictConcaveOn_khalilTimeScale {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Ioi 0) (khalilTimeScale α) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := (Real.strictConcaveOn_rpow hα0 hα1).2
    (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy ha hb hab
  simp only [smul_eq_mul, khalilTimeScale_apply] at h ⊢
  calc a * (x ^ α / α) + b * (y ^ α / α)
      = (a * x ^ α + b * y ^ α) / α := by ring
    _ < (a * x + b * y) ^ α / α := div_lt_div_of_pos_right h hα0

/-- Derivative $\tau'(t) = t^{\alpha - 1}$ of `khalilTimeScale α` for $\alpha \ne 0$ and
$t > 0$. -/
theorem deriv_khalilTimeScale {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    deriv (khalilTimeScale α) t = t ^ (α - 1) := by
  have hd : HasDerivAt (khalilTimeScale α) (t ^ (1 - α))⁻¹ t :=
    khalil_reparam_hasDerivAt hα ht
  rw [hd.deriv, ← Real.rpow_neg ht.le, neg_sub]

/-- Short-time acceleration: for $0 < \alpha < 1$ and $0 < t < 1$, $\tau'(t) > 1$. -/
theorem deriv_khalilTimeScale_gt_one_of_lt_one {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    1 < deriv (khalilTimeScale α) t := by
  have hd : HasDerivAt (khalilTimeScale α) (t ^ (1 - α))⁻¹ t :=
    khalil_reparam_hasDerivAt hα0.ne' ht0
  rw [hd.deriv]
  have hlt : t ^ (1 - α) < 1 := Real.rpow_lt_one ht0.le ht1 (sub_pos.mpr hα1)
  exact (one_lt_inv₀ (Real.rpow_pos_of_pos ht0 _)).mpr hlt

/-- Long-time deceleration: for $0 < \alpha < 1$ and $t > 1$, $\tau'(t) < 1$. -/
theorem deriv_khalilTimeScale_lt_one_of_gt_one {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht1 : 1 < t) :
    deriv (khalilTimeScale α) t < 1 := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hd : HasDerivAt (khalilTimeScale α) (t ^ (1 - α))⁻¹ t :=
    khalil_reparam_hasDerivAt hα0.ne' ht0
  rw [hd.deriv]
  have hgt : 1 < t ^ (1 - α) := Real.one_lt_rpow ht1 (sub_pos.mpr hα1)
  exact inv_lt_one_of_one_lt₀ hgt

/-- Exact crossover threshold for $0 < \alpha < 1$ and $t > 0$:
$t^\alpha / \alpha \le t \iff t \ge \alpha^{-1/(1 - \alpha)}$. -/
theorem khalilTimeScale_le_self_iff {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    khalilTimeScale α t ≤ t ↔ α ^ (-(1 - α)⁻¹) ≤ t := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hprod : α * t = t ^ α * (α * t ^ (1 - α)) := by
    calc α * t = α * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = α * t ^ (α + (1 - α)) := by ring_nf
      _ = t ^ α * (α * t ^ (1 - α)) := by rw [Real.rpow_add ht]; ring
  rw [khalilTimeScale_apply, div_le_iff₀ hα0, mul_comm t α]
  have hstep1 : t ^ α ≤ α * t ↔ α⁻¹ ≤ t ^ (1 - α) := by
    calc t ^ α ≤ α * t
        ↔ t ^ α * 1 ≤ t ^ α * (α * t ^ (1 - α)) := by rw [mul_one, ← hprod]
      _ ↔ 1 ≤ α * t ^ (1 - α) := mul_le_mul_iff_right₀ htα
      _ ↔ α⁻¹ ≤ t ^ (1 - α) := by rw [inv_le_iff_one_le_mul₀' hα0]
  rw [hstep1]
  have hrpow : (α⁻¹ ≤ t ^ (1 - α)) ↔ (α⁻¹) ^ (1 - α)⁻¹ ≤ (t ^ (1 - α)) ^ (1 - α)⁻¹ :=
    (Real.rpow_le_rpow_iff (inv_nonneg.mpr hα0.le)
      (Real.rpow_nonneg ht.le (1 - α)) (inv_pos.mpr h1α)).symm
  rw [hrpow, ← Real.rpow_neg_one α, ← Real.rpow_mul hα0.le, neg_one_mul,
    ← Real.rpow_mul ht.le, mul_inv_cancel₀ h1α.ne', Real.rpow_one]

/-- Counterexample to the inequality $\tau(t) \le t$ for all $t > 1$ claimed in
`arXiv:2512.22366v1`, Section 5.1: at $\alpha = 1/2$ and $t = 2 > 1$,
$\tau(2) = 2^{1/2} / (1/2) = 2\sqrt{2} > 2$. -/
theorem proposition4_crossover_counterexample :
    (1 : ℝ) < 2 ∧ 2 < khalilTimeScale (1 / 2) 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [khalilTimeScale_apply, ← Real.sqrt_eq_rpow]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- **Proposition 4** (`arXiv:2512.22366v1`, Section 5.1): Velocity distortion under the concave
Khalil time reparametrization $\tau(t) = t^\alpha / \alpha$ ($0 < \alpha < 1$): for any curve
$\mathbf{y}$ differentiable at $\tau(t)$ ($t > 0$),
$\frac{d}{dt}\mathbf{y}(\tau(t)) = t^{\alpha - 1} \mathbf{y}'(\tau(t))$, amplifying speed for
$0 < t < 1$ and attenuating speed for $t > 1$ whenever $\mathbf{y}'(\tau(t)) \ne 0$. -/
theorem proposition4_velocity_distortion {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : ℝ → E}
    (hy : DifferentiableAt ℝ y (khalilTimeScale α t)) :
    deriv (fun s ↦ y (khalilTimeScale α s)) t = t ^ (α - 1) • deriv y (khalilTimeScale α t) ∧
      (t < 1 → deriv y (khalilTimeScale α t) ≠ 0 →
        ‖deriv y (khalilTimeScale α t)‖ < ‖deriv (fun s ↦ y (khalilTimeScale α s)) t‖) ∧
      (1 < t → deriv y (khalilTimeScale α t) ≠ 0 →
        ‖deriv (fun s ↦ y (khalilTimeScale α s)) t‖ < ‖deriv y (khalilTimeScale α t)‖) := by
  have hd_τ : HasDerivAt (khalilTimeScale α) (t ^ (α - 1)) t := by
    have hd := khalil_reparam_hasDerivAt hα0.ne' ht
    rwa [← Real.rpow_neg ht.le, neg_sub] at hd
  have hcomp : HasDerivAt (fun s ↦ y (khalilTimeScale α s))
      (t ^ (α - 1) • deriv y (khalilTimeScale α t)) t :=
    HasDerivAt.scomp t hy.hasDerivAt hd_τ
  have hderiv : deriv (fun s ↦ y (khalilTimeScale α s)) t =
      t ^ (α - 1) • deriv y (khalilTimeScale α t) := hcomp.deriv
  refine ⟨hderiv, fun ht1 hne ↦ ?_, fun ht1 hne ↦ ?_⟩
  · have hnorm_pos : 0 < ‖deriv y (khalilTimeScale α t)‖ := norm_pos_iff.mpr hne
    have hpow_gt : 1 < t ^ (α - 1) := by
      have h1 := deriv_khalilTimeScale_gt_one_of_lt_one hα0 hα1 ht ht1
      rwa [deriv_khalilTimeScale hα0.ne' ht] at h1
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    nlinarith
  · have hnorm_pos : 0 < ‖deriv y (khalilTimeScale α t)‖ := norm_pos_iff.mpr hne
    have hpow_lt : t ^ (α - 1) < 1 := by
      have h1 := deriv_khalilTimeScale_lt_one_of_gt_one hα0 hα1 ht1
      rwa [deriv_khalilTimeScale hα0.ne' ht] at h1
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    nlinarith

/-- **Proposition 4 (Power-law clock linearization, `arXiv:2512.22366v1`, Section 5.1)**:
Under the reparametrized clock $s = \tau(t) = t^\alpha / \alpha$ ($\alpha > 0$), a curve
$\mathbf{x}(t) = \mathbf{y}(\tau(t))$ satisfies $\mathbf{x}(t) = \mathbf{y}(s)$ and has
constant conformable velocity $T_\alpha \mathbf{x}(t) = \mathbf{v}_0$ whenever
$\mathbf{y}(\tau) = \mathbf{y}_0 + \tau \mathbf{v}_0$ is affine in $\tau$, turning power-law
trajectories $t \mapsto \mathbf{y}_0 + (t^\alpha / \alpha)\mathbf{v}_0$ into linear functions of
$\tau = t^\alpha / \alpha$. -/
theorem proposition4_powerClock_linearization {α : ℝ} (hα : 0 < α)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y₀ v₀ : E) :
    let x : ℝ → E := fun t ↦ y₀ + khalilTimeScale α t • v₀
    ∀ t : ℝ, 0 < t →
      x t = y₀ + (khalilTimeScale α t) • v₀ ∧
        HasWeightedConformableDerivAt (fun s : ℝ ↦ s ^ (1 - α)) x v₀ t := by
  intro x t ht
  refine ⟨rfl, ?_⟩
  have hd : HasDerivAt x ((t ^ (1 - α))⁻¹ • v₀) t := by
    have hd_τ : HasDerivAt (khalilTimeScale α) (t ^ (1 - α))⁻¹ t :=
      khalil_reparam_hasDerivAt hα.ne' ht
    simpa [x] using (hd_τ.smul_const v₀).const_add y₀
  have hψ : (t ^ (1 - α)) ≠ 0 := (Real.rpow_pos_of_pos ht (1 - α)).ne'
  exact (hasWeightedConformableDerivAt_iff_hasDerivAt
    (ψ := fun s : ℝ ↦ s ^ (1 - α)) hψ).mpr hd

end Proposition4

/-! ### Section 5.2, Proposition 5: Temporal Rescaling of Chaotic Dynamics -/

section Proposition5

/-- **Proposition 5** (`arXiv:2512.22366v1`, Section 5.2): For $0 < \alpha < 1$ and a classical
Lorenz trajectory $\mathbf{y} : \mathbb{R} \to \mathbb{R}^3$, the conformable trajectory
$\mathbf{x}(t) = \mathbf{y}(t^\alpha / \alpha)$ traces the exact same phase-space orbit and
two-dimensional coordinate projections on $(0, \infty)$, while scaling the velocity norm by
$\|\mathbf{x}'(t)\| = t^{\alpha - 1} \|\mathbf{y}'(t^\alpha / \alpha)\|$ with initial
amplification for $0 < t < 1$. -/
theorem proposition5_chaotic_rescaling {α σ ρ β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsClassicalODETraj (fun _ v ↦ lorenzField σ ρ β v) y) :
    let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ y (t ^ α / α)
    x '' Ioi 0 = y '' Ioi 0 ∧
      (fun v ↦ (v 0, v 1)) '' (x '' Ioi 0) = (fun v ↦ (v 0, v 1)) '' (y '' Ioi 0) ∧
      (fun v ↦ (v 0, v 2)) '' (x '' Ioi 0) = (fun v ↦ (v 0, v 2)) '' (y '' Ioi 0) ∧
      (fun v ↦ (v 1, v 2)) '' (x '' Ioi 0) = (fun v ↦ (v 1, v 2)) '' (y '' Ioi 0) ∧
      (∀ t : ℝ, 0 < t → ‖deriv x t‖ = t ^ (α - 1) * ‖deriv y (t ^ α / α)‖) ∧
      (∀ t : ℝ, 0 < t → t < 1 → deriv y (t ^ α / α) ≠ 0 →
        ‖deriv y (t ^ α / α)‖ < ‖deriv x t‖) := by
  dsimp only
  rw [isClassicalODETraj_iff] at hy
  let R := khalilTimeReparam hα0
  have hφ_img : (fun t : ℝ ↦ t ^ α / α) '' Ioi 0 = Ioi 0 := by
    ext τ
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ div_pos (Real.rpow_pos_of_pos ht α) hα0, fun hτ ↦ ?_⟩
    refine ⟨R.φInv τ, R.φInv_pos hτ, ?_⟩
    simpa [R, khalilTimeReparam_φ] using R.φ_φInv hτ
  have himg : (fun t ↦ y (t ^ α / α)) '' Ioi 0 = y '' Ioi 0 := by
    calc (fun t ↦ y (t ^ α / α)) '' Ioi 0
        = y '' ((fun t : ℝ ↦ t ^ α / α) '' Ioi 0) := (image_image y _ _).symm
      _ = y '' Ioi 0 := by rw [hφ_img]
  refine ⟨himg, by rw [himg], by rw [himg], by rw [himg], fun t ht ↦ ?_, fun t ht0 ht1 hne ↦ ?_⟩
  · have hτ : 0 < khalilTimeScale α t := div_pos (Real.rpow_pos_of_pos ht α) hα0
    have hy_diff : DifferentiableAt ℝ y (khalilTimeScale α t) := (hy _ hτ).differentiableAt
    obtain ⟨hderiv, _, _⟩ := proposition4_velocity_distortion hα0 hα1 ht hy_diff
    change ‖deriv (fun s ↦ y (khalilTimeScale α s)) t‖ = _
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    rfl
  · have hτ : 0 < khalilTimeScale α t := div_pos (Real.rpow_pos_of_pos ht0 α) hα0
    have hy_diff : DifferentiableAt ℝ y (khalilTimeScale α t) := (hy _ hτ).differentiableAt
    obtain ⟨_, hamp, _⟩ := proposition4_velocity_distortion hα0 hα1 ht0 hy_diff
    exact hamp ht1 hne

end Proposition5

end

end Papers.arxiv_2512_22366
