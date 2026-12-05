module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.MixedAndTransport

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Appendix A Characteristic Flow Derivation and Evolving Continuum Mass Balance

This module formalizes under standard Lean axioms the Lagrangian characteristic transport
identities and sharp evolving-continuum integral mass balance of Appendix A of `arXiv:2511.11874`:

1. **Characteristic flow maps and invariant continuum transport**: `IsCharacteristicFlowMap`,
   vanishing time derivative along characteristics (`hasDerivAt_conc_along_characteristic`),
   invariance of concentration (`conc_along_characteristic_eq_init_of_convex`,
   `conc_along_characteristic_eq_zero_of_convex`), and Lagrangian invariance of discontinuous
   continuum indicators $\psi_k = \mathbf{1}_{I_k}$ (`evolvingContinuumSet`,
   `continuumIndicator_along_characteristic_eq`,
   `mem_evolvingContinuumSet_along_characteristic_iff`).
2. **Exact Appendix A evolving-continuum rectangular mass balance without indicator regularity**:
   `hasDerivAt_setIntegral_evolvingContinuumSet_planarRect` and
   `hasDerivAt_setIntegral_conc_mul_indicator_planarRect` prove
   $$\frac{d}{d\tau}\Big|_{\tau = t}
     \int_{\Omega_k(\tau) \cap ([x_j, x_{j+1}] \times [y_0, y_1])} c(\tau, z)\,dz
     = -\left(\int_{y_0}^{y_1} (c\,\psi_k(c)\,v_0)(t, x_{j+1}, y)\,dy
       - \int_{y_0}^{y_1} (c\,\psi_k(c)\,v_0)(t, x_j, y)\,dy\right)$$
   directly by volume-preserving pullback along `IsCharacteristicFlowMap` and 1D fiberwise crossing
   calculus, without any differentiability or continuity hypothesis on $\psi_k = \mathbf{1}_{I_k}$,
   instantiated on a concrete slanted-interface 2D dual-continuum witness
   (`hasDerivAt_setIntegral_evolvingContinuumSet_witness`).

## Main declarations

* `Papers.arxiv_2511_11874.IsCharacteristicFlowMap`,
  `Papers.arxiv_2511_11874.hasDerivAt_conc_along_characteristic`,
  `Papers.arxiv_2511_11874.conc_along_characteristic_eq_init_of_convex`,
  `Papers.arxiv_2511_11874.conc_along_characteristic_eq_zero_of_convex`,
  `Papers.arxiv_2511_11874.evolvingContinuumSet`,
  `Papers.arxiv_2511_11874.continuumIndicator_along_characteristic_eq`,
  `Papers.arxiv_2511_11874.setIntegral_pointwiseDiv_modifiedVel_planarRect`.
* `Papers.arxiv_2511_11874.continuousAt_continuumIndicator_of_notMem_frontier`,
  `Papers.arxiv_2511_11874.hasDerivAt_setIntegral_evolvingContinuumSet_planarRect`,
  `Papers.arxiv_2511_11874.hasDerivAt_setIntegral_conc_mul_indicator_planarRect`,
  `Papers.arxiv_2511_11874.hasDerivAt_setIntegral_evolvingContinuumSet_witness`.

## Source correspondence

* `paper6.tex`, Appendix A (`\label{sec:appendix}`, lines
  1146–1183): characteristic ODE $\partial_t X_s = v(X_s)$, Lagrangian invariance of $\psi_i$ and
  $\Omega_i(t)$, modified-velocity divergence identity, and exact time-derivative flux formula on
  $\Omega_i(t) \cap ([x_j, x_{j+1}] \times Y)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

section CharacteristicFlowDerivation

variable {d N : ℕ}

/-- Classical characteristic flow map $X : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$
originating at time $s \in \mathbb{R}$ for a velocity field $v$: $X(s, x) = x$ on $\Omega_0$ and
$\partial_t X(t, x) = v(t, X(t, x))$ for all $(t, x) \in I_t \times \Omega_0$. -/
def IsCharacteristicFlowMap
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I_t : Set ℝ) (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ Ω₀, X s x = x) ∧
    ∀ t ∈ I_t, ∀ x ∈ Ω₀, HasDerivAt (fun τ ↦ X τ x) (v t (X t x)) t

/-- Definitional formula for `IsCharacteristicFlowMap`. -/
theorem isCharacteristicFlowMap_def
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I_t : Set ℝ) (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCharacteristicFlowMap v s X I_t Ω₀ =
      ((∀ x ∈ Ω₀, X s x = x) ∧
        ∀ t ∈ I_t, ∀ x ∈ Ω₀, HasDerivAt (fun τ ↦ X τ x) (v t (X t x)) t) := rfl

/-- Unfolding characterization of `IsCharacteristicFlowMap`. -/
@[simp, grind =]
theorem isCharacteristicFlowMap_iff
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I_t : Set ℝ} {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} :
    IsCharacteristicFlowMap v s X I_t Ω₀ ↔
      (∀ x ∈ Ω₀, X s x = x) ∧
        ∀ t ∈ I_t, ∀ x ∈ Ω₀, HasDerivAt (fun τ ↦ X τ x) (v t (X t x)) t := Iff.rfl

/-- Domain monotonicity for `IsCharacteristicFlowMap`. -/
theorem IsCharacteristicFlowMap.mono
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsCharacteristicFlowMap v s X I₂ Ω₂) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsCharacteristicFlowMap v s X I₁ Ω₁ :=
  ⟨fun x hx ↦ h.1 x (hΩ hx), fun t ht x hx ↦ h.2 t (hI ht) x (hΩ hx)⟩

/-- **Vanishing time derivative of concentration along characteristics.** If $c$ solves
`IsAdvectiveTransportOn v c I_t Ω`, $X$ satisfies `IsCharacteristicFlowMap v s X I_t Ω₀`,
$X(t, x) \in \Omega$, and `Function.uncurry c` is Fréchet differentiable at $(t, X(t, x))$, then
$\tau \mapsto c(\tau, X(\tau, x))$ has derivative $0$ at $t$. -/
theorem hasDerivAt_conc_along_characteristic
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I_t : Set ℝ} {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    (hflow : IsCharacteristicFlowMap v s X I_t Ω₀)
    {t : ℝ} (ht : t ∈ I_t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω₀)
    (hXΩ : X t x ∈ Ω) (hc : DifferentiableAt ℝ (Function.uncurry c) (t, X t x)) :
    HasDerivAt (fun τ ↦ c τ (X τ x)) 0 t := by
  rw [isAdvectiveTransportOn_iff] at hadv
  have hpde := (hadv t ht (X t x) hXΩ).2.2
  let L := fderiv ℝ (Function.uncurry c) (t, X t x)
  have hL : HasFDerivAt (Function.uncurry c) L (t, X t x) := hc.hasFDerivAt
  have hpair : HasDerivAt (fun τ ↦ (τ, X τ x)) (1, v t (X t x)) t :=
    (hasDerivAt_id t).prodMk (hflow.2 t ht x hx)
  have hcomp : HasDerivAt (fun τ ↦ c τ (X τ x)) (L (1, v t (X t x))) t := by
    have h := HasFDerivAt.comp_hasDerivAt t hL hpair
    simpa [Function.comp_def] using h
  have hpair_t : HasDerivAt (fun τ ↦ (τ, X t x)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (X t x))
  have ht_slice : HasDerivAt (fun τ ↦ c τ (X t x)) (L (1, 0)) t := by
    have h := HasFDerivAt.comp_hasDerivAt t hL hpair_t
    simpa [Function.comp_def] using h
  have hx_slice : HasFDerivAt (c t)
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (X t x) :=
    HasFDerivAt.comp (X t x) hL (hasFDerivAt_prodMk_right t (X t x))
  have hgrad_inner : L (0, v t (X t x)) = ⟪v t (X t x), gradient (c t) (X t x)⟫_ℝ := by
    calc L (0, v t (X t x))
        = (fderiv ℝ (c t) (X t x)) (v t (X t x)) := by rw [hx_slice.fderiv]; rfl
      _ = ⟪gradient (c t) (X t x), v t (X t x)⟫_ℝ := by rw [← toDual_gradient, toDual_apply_apply]
      _ = ⟪v t (X t x), gradient (c t) (X t x)⟫_ℝ := real_inner_comm _ _
  have hsplit : ((1 : ℝ), v t (X t x)) =
      (1, (0 : EuclideanSpace ℝ (Fin d))) + (0, v t (X t x)) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  calc L (1, v t (X t x))
      = L ((1, (0 : EuclideanSpace ℝ (Fin d))) + (0, v t (X t x))) := congrArg L hsplit
    _ = L (1, 0) + L (0, v t (X t x)) := map_add L _ _
    _ = deriv (fun τ ↦ c τ (X t x)) t + ⟪v t (X t x), gradient (c t) (X t x)⟫_ℝ := by
        rw [← ht_slice.deriv, hgrad_inner]
    _ = 0 := hpde

/-- **Characteristic invariance of concentration from general initial time $s$.** On any convex
time interval $I_t$ containing $s$, if $c$ solves `IsAdvectiveTransportOn v c I_t Ω`, $X$ solves
`IsCharacteristicFlowMap v s X I_t Ω₀`, and $X(\tau, x) \in \Omega$ with joint differentiability
of $c$ at $(\tau, X(\tau, x))$ for all $\tau \in I_t$, then $c(t, X(t, x)) = c(s, x)$. -/
theorem conc_along_characteristic_eq_init_of_convex
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I_t : Set ℝ} (hconv : Convex ℝ I_t) (hs : s ∈ I_t)
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    (hflow : IsCharacteristicFlowMap v s X I_t Ω₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω₀)
    (hXΩ : ∀ τ ∈ I_t, X τ x ∈ Ω)
    (hc : ∀ τ ∈ I_t, DifferentiableAt ℝ (Function.uncurry c) (τ, X τ x))
    {t : ℝ} (ht : t ∈ I_t) :
    c t (X t x) = c s x := by
  let g : ℝ → ℝ := fun θ ↦ c ((1 - θ) * s + θ * t) (X ((1 - θ) * s + θ * t) x)
  have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 θ := by
    intro θ hθ
    have hmem : (1 - θ) * s + θ * t ∈ I_t :=
      hconv hs ht (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * s + r * t) (t - s) θ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * s) (-1 * s) θ :=
        ((hasDerivAt_id θ).const_sub 1).mul_const s
      have h2 : HasDerivAt (fun r : ℝ ↦ r * t) (1 * t) θ :=
        (hasDerivAt_id θ).mul_const t
      exact (h1.add h2).congr_deriv (by ring)
    have h0 := hasDerivAt_conc_along_characteristic hadv hflow hmem hx (hXΩ _ hmem) (hc _ hmem)
    exact (HasDerivAt.comp (h₂ := fun τ ↦ c τ (X τ x)) θ h0 hlin).congr_deriv (by simp)
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) zero_lt_one
    (fun θ hθ ↦ (hg_deriv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ hg_deriv θ ⟨hθ.1.le, hθ.2.le⟩)
  have heq : g 1 = g 0 := by
    rw [sub_zero, div_one] at hξ
    linarith
  simpa [g, hflow.1 x hx] using heq

/-- **Characteristic invariance of concentration from $t = 0$.** On any convex time interval $I_t$
containing $0$, $c(t, X(t, x)) = c(0, x)$. -/
theorem conc_along_characteristic_eq_zero_of_convex
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I_t : Set ℝ} (hconv : Convex ℝ I_t) (h0 : (0 : ℝ) ∈ I_t)
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    (hflow : IsCharacteristicFlowMap v 0 X I_t Ω₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω₀)
    (hXΩ : ∀ τ ∈ I_t, X τ x ∈ Ω)
    (hc : ∀ τ ∈ I_t, DifferentiableAt ℝ (Function.uncurry c) (τ, X τ x))
    {t : ℝ} (ht : t ∈ I_t) :
    c t (X t x) = c 0 x :=
  conc_along_characteristic_eq_init_of_convex hconv h0 hadv hflow hx hXΩ hc ht

/-- Dynamically evolving $k$-th continuum spatial subregion
$\Omega_k(t) = \{y \in \mathbb{R}^d \mid \psi_k(c(t, y)) = 1\}$. -/
def evolvingContinuumSet (I : Fin N → Set ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin N) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | continuumIndicator I k (c t y) = 1}

/-- Definitional formula for `evolvingContinuumSet`. -/
theorem evolvingContinuumSet_def (I : Fin N → Set ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin N) (t : ℝ) :
    evolvingContinuumSet I c k t = {y | continuumIndicator I k (c t y) = 1} := rfl

/-- Membership characterization $y \in \Omega_k(t) \iff c(t, y) \in I_k$. -/
@[simp, grind =]
theorem mem_evolvingContinuumSet_iff {I : Fin N → Set ℝ} {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin N} {t : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ evolvingContinuumSet I c k t ↔ c t y ∈ I k := by
  rw [evolvingContinuumSet_def, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hnot
    rw [continuumIndicator_notMem hnot] at h
    norm_num at h
  · exact continuumIndicator_mem

/-- **Lagrangian transport of sharp continuum indicators.** Without any differentiability
assumption on $\mathbf{1}_{I_k}$, $c(t, X(t, x)) = c(0, x)$ implies
$\psi_k(c(t, X(t, x))) = \psi_k(c(0, x))$. -/
theorem continuumIndicator_along_characteristic_eq
    (I : Fin N → Set ℝ) (k : Fin N)
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinv : c t (X t x) = c 0 x) :
    continuumIndicator I k (c t (X t x)) = continuumIndicator I k (c 0 x) :=
  congrArg (continuumIndicator I k) hinv

/-- **Lagrangian membership characterization for evolving continua.** Whenever
$c(t, X(t, x)) = c(0, x)$, $X(t, x)$ belongs to $\{y \mid \psi_k(c(t, y)) = 1\}$ if and only if
$c(0, x) \in I_k$. -/
theorem mem_evolvingContinuumSet_along_characteristic_iff
    (I : Fin N → Set ℝ) (k : Fin N)
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinv : c t (X t x) = c 0 x) :
    X t x ∈ {y | continuumIndicator I k (c t y) = 1} ↔ c 0 x ∈ I k := by
  change X t x ∈ evolvingContinuumSet I c k t ↔ c 0 x ∈ I k
  rw [mem_evolvingContinuumSet_iff, hinv]

/-- **Modified-velocity rectangular flux identity.** On $[x_j, x_{j+1}] \times [y_0, y_1]$, for any
$C^1$ scalar field $g$ and $C^1$ vector fields $v, \tilde{v}$ such that $\tilde{v}_0 = 0$ on
$z_0 \in \{x_j, x_{j+1}\}$ and $\tilde{v}_1 = v_1 = 0$ on $z_1 \in \{y_0, y_1\}$, the set integral
of $\mathrm{div}(g (\tilde{v} - v))$ equals the negative right-minus-left $v_0$-flux across
$x_j$ and $x_{j+1}$. -/
theorem setIntegral_pointwiseDiv_modifiedVel_planarRect
    {x_j x_next y₀ y₁ : ℝ} (hx : x_j ≤ x_next) (hy : y₀ ≤ y₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 1 g)
    {v v_mod : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiff ℝ 1 v) (hv_mod : ContDiff ℝ 1 v_mod)
    (hmod_x : ∀ y ∈ Set.Icc y₀ y₁,
      v_mod (planarPt x_j y) 0 = 0 ∧ v_mod (planarPt x_next y) 0 = 0)
    (hvy : ∀ x ∈ Set.Icc x_j x_next,
      v (planarPt x y₀) 1 = 0 ∧ v (planarPt x y₁) 1 = 0)
    (hmod_y : ∀ x ∈ Set.Icc x_j x_next,
      v_mod (planarPt x y₀) 1 = 0 ∧ v_mod (planarPt x y₁) 1 = 0) :
    (∫ z in planarRect x_j x_next y₀ y₁,
        TauCeti.PDE.pointwiseDiv (fun z ↦ g z • (v_mod z - v z)) z) =
      -((∫ y in y₀..y₁, g (planarPt x_next y) * v (planarPt x_next y) 0) -
        ∫ y in y₀..y₁, g (planarPt x_j y) * v (planarPt x_j y) 0) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ g z • (v_mod z - v z)
  have hF : ContDiff ℝ 1 F := hg.smul (hv_mod.sub hv)
  rw [setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux hx hy hF, rectBoundaryFlux_def]
  have hy_int : (∫ y in y₀..y₁, (F (planarPt x_next y) 0 - F (planarPt x_j y) 0)) =
      -((∫ y in y₀..y₁, g (planarPt x_next y) * v (planarPt x_next y) 0) -
        ∫ y in y₀..y₁, g (planarPt x_j y) * v (planarPt x_j y) 0) := by
    have hcongr : (∫ y in y₀..y₁, (F (planarPt x_next y) 0 - F (planarPt x_j y) 0)) =
        ∫ y in y₀..y₁,
          (-(g (planarPt x_next y) * v (planarPt x_next y) 0) -
            -(g (planarPt x_j y) * v (planarPt x_j y) 0)) := by
      refine intervalIntegral.integral_congr fun y hy_mem ↦ ?_
      rw [Set.uIcc_of_le hy] at hy_mem
      obtain ⟨hj0, hnext0⟩ := hmod_x y hy_mem
      simp only [F, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hj0, hnext0]
      ring
    have hint_next : IntervalIntegrable
        (fun y ↦ -(g (planarPt x_next y) * v (planarPt x_next y) 0)) volume y₀ y₁ := by
      refine Continuous.intervalIntegrable ?_ y₀ y₁
      exact ((hg.continuous.comp (contDiff_planarPt.continuous.comp
        (continuous_const.prodMk continuous_id))).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv.continuous).comp
          (contDiff_planarPt.continuous.comp (continuous_const.prodMk continuous_id)))).neg
    have hint_j : IntervalIntegrable
        (fun y ↦ -(g (planarPt x_j y) * v (planarPt x_j y) 0)) volume y₀ y₁ := by
      refine Continuous.intervalIntegrable ?_ y₀ y₁
      exact ((hg.continuous.comp (contDiff_planarPt.continuous.comp
        (continuous_const.prodMk continuous_id))).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv.continuous).comp
          (contDiff_planarPt.continuous.comp (continuous_const.prodMk continuous_id)))).neg
    rw [hcongr, intervalIntegral.integral_sub hint_next hint_j,
      intervalIntegral.integral_neg, intervalIntegral.integral_neg]
    ring
  have hx_int : (∫ x in x_j..x_next, (F (planarPt x y₁) 1 - F (planarPt x y₀) 1)) = 0 := by
    have hcongr : (∫ x in x_j..x_next, (F (planarPt x y₁) 1 - F (planarPt x y₀) 1)) =
        ∫ _x in x_j..x_next, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx_mem ↦ ?_
      rw [Set.uIcc_of_le hx] at hx_mem
      obtain ⟨hv0, hv1⟩ := hvy x hx_mem
      obtain ⟨hm0, hm1⟩ := hmod_y x hx_mem
      simp [F, hv0, hv1, hm0, hm1]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hy_int, hx_int, add_zero]

/-- Pointwise continuity of `continuumIndicator I k` away from `frontier (I k)`. -/
theorem continuousAt_continuumIndicator_of_notMem_frontier
    {I : Fin N → Set ℝ} {k : Fin N} {s₀ : ℝ} (hs₀ : s₀ ∉ frontier (I k)) :
    ContinuousAt (continuumIndicator I k) s₀ := by
  by_cases hmem : s₀ ∈ I k
  · have hin : s₀ ∈ interior (I k) := by
      by_contra hni
      exact hs₀ ⟨subset_closure hmem, hni⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [isOpen_interior.mem_nhds hin] with s hs
    exact (continuumIndicator_mem (interior_subset hs)).symm
  · have hncl : s₀ ∉ closure (I k) := fun hcl ↦
      hs₀ ⟨hcl, fun hin ↦ hmem (interior_subset hin)⟩
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hncl] with s hs
    exact (continuumIndicator_notMem fun hm ↦ hs (subset_closure hm)).symm

private lemma exists_crossing_hasDerivAt
    {a b c₀ t M δ : ℝ} (hab : a ≤ b)
    {g g_x : ℝ → ℝ → ℝ} {w : ℝ}
    (hg_t : ∀ x, g t x = x)
    (hg_lip_t : ∀ τ, |τ - t| < δ → ∀ x, |g τ x - x| ≤ M * |τ - t|)
    (hMδ : M * δ < min (c₀ - a) (b - c₀))
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hg_deriv_x : ∀ τ, |τ - t| < δ → ∀ x ∈ Set.Icc a b,
      HasDerivAt (g τ) (g_x τ x) x ∧ 1 / 2 ≤ g_x τ x)
    (hg_x_cont : ContinuousAt (Function.uncurry g_x) (t, c₀))
    (hg_deriv_t : HasDerivAt (fun τ ↦ g τ c₀) w t) :
    ∃ ξ : ℝ → ℝ,
      ξ t = c₀ ∧
      (∀ τ, |τ - t| < δ →
        ξ τ ∈ Set.Icc a b ∧ g τ (ξ τ) = c₀ ∧ |ξ τ - c₀| ≤ 2 * M * |τ - t|) ∧
      (∀ τ, |τ - t| < δ → ∀ x : ℝ, (c₀ ≤ g τ x ↔ ξ τ ≤ x) ∧ (g τ x ≤ c₀ ↔ x ≤ ξ τ)) ∧
      HasDerivAt ξ (-w) t := by
  have hac : a < c₀ := by
    have := (mul_nonneg hM hδ.le).trans_lt (hMδ.trans_le (min_le_left _ _))
    linarith
  have hcb : c₀ < b := by
    have := (mul_nonneg hM hδ.le).trans_lt (hMδ.trans_le (min_le_right _ _))
    linarith
  have hc₀_mem : c₀ ∈ Set.Icc a b := ⟨hac.le, hcb.le⟩
  have hex : ∀ τ, |τ - t| < δ → ∃ x ∈ Set.Icc a b, g τ x = c₀ := by
    intro τ hτ
    have hcont : ContinuousOn (g τ) (Set.Icc a b) := fun x hx ↦
      (hg_deriv_x τ hτ x hx).1.continuousAt.continuousWithinAt
    have hMτ : M * |τ - t| < min (c₀ - a) (b - c₀) :=
      (mul_le_mul_of_nonneg_left hτ.le hM).trans_lt hMδ
    have hga : g τ a < c₀ := by
      have h1 := (abs_le.mp (hg_lip_t τ hτ a)).2
      have h2 := hMτ.trans_le (min_le_left _ _)
      linarith
    have hgb : c₀ < g τ b := by
      have h1 := (abs_le.mp (hg_lip_t τ hτ b)).1
      have h2 := hMτ.trans_le (min_le_right _ _)
      linarith
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hab hcont ⟨hga.le, hgb.le⟩
    exact ⟨x, hx, hgx⟩
  classical
  let ξ : ℝ → ℝ := fun τ ↦ if hτ : |τ - t| < δ then (hex τ hτ).choose else c₀
  have hξ_spec : ∀ τ (hτ : |τ - t| < δ), ξ τ ∈ Set.Icc a b ∧ g τ (ξ τ) = c₀ := fun τ hτ ↦ by
    simp only [ξ, hτ, ↓reduceDIte]
    exact (hex τ hτ).choose_spec
  have hξ_t : ξ t = c₀ := by
    have ht0 : |t - t| < δ := by simpa using hδ
    have hgt := (hξ_spec t ht0).2
    rwa [hg_t] at hgt
  have hstrict : ∀ τ, |τ - t| < δ → StrictMonoOn (g τ) (Set.Icc a b) := fun τ hτ ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun x hx ↦ (hg_deriv_x τ hτ x hx).1.continuousAt.continuousWithinAt) fun x hx ↦ ?_
    have hx_mem : x ∈ Set.Icc a b := interior_subset hx
    rw [(hg_deriv_x τ hτ x hx_mem).1.deriv]
    linarith [(hg_deriv_x τ hτ x hx_mem).2]
  have hmvt : ∀ τ, |τ - t| < δ →
      ∃ η ∈ Set.Icc a b, |η - c₀| ≤ |ξ τ - c₀| ∧
        g_x τ η * (ξ τ - c₀) = -(g τ c₀ - g t c₀) := by
    intro τ hτ
    obtain ⟨hξ_ab, hξ_eq⟩ := hξ_spec τ hτ
    rcases lt_trichotomy (ξ τ) c₀ with hlt | heq | hgt
    · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (g τ) (g_x τ) hlt
        (fun x hx ↦ (hg_deriv_x τ hτ x ⟨hξ_ab.1.trans hx.1, hx.2.trans hc₀_mem.2⟩).1
          |>.continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv_x τ hτ x ⟨hξ_ab.1.trans hx.1.le, hx.2.le.trans hc₀_mem.2⟩).1)
      refine ⟨η, ⟨hξ_ab.1.trans hη.1.le, hη.2.le.trans hc₀_mem.2⟩, ?_, ?_⟩
      · rw [abs_of_neg (by linarith [hη.2]), abs_of_neg (by linarith)]
        linarith [hη.1]
      · have hne : c₀ - ξ τ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hm := (div_eq_iff hne).mp hslope.symm
        rw [hξ_eq] at hm
        rw [hg_t c₀]
        linarith
    · refine ⟨c₀, hc₀_mem, by simp [heq], ?_⟩
      have hgc : g τ c₀ = c₀ := by conv_lhs => rw [← heq]; exact hξ_eq
      rw [heq, sub_self, mul_zero, hg_t c₀, hgc, sub_self, neg_zero]
    · obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (g τ) (g_x τ) hgt
        (fun x hx ↦ (hg_deriv_x τ hτ x ⟨hc₀_mem.1.trans hx.1, hx.2.trans hξ_ab.2⟩).1
          |>.continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv_x τ hτ x ⟨hc₀_mem.1.trans hx.1.le, hx.2.le.trans hξ_ab.2⟩).1)
      refine ⟨η, ⟨hc₀_mem.1.trans hη.1.le, hη.2.le.trans hξ_ab.2⟩, ?_, ?_⟩
      · rw [abs_of_pos (by linarith [hη.1]), abs_of_pos (by linarith)]
        linarith [hη.2]
      · have hne : ξ τ - c₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have hm := (div_eq_iff hne).mp hslope.symm
        rw [hξ_eq] at hm
        rw [hg_t c₀]
        linarith
  have hξ_lip : ∀ τ, |τ - t| < δ → |ξ τ - c₀| ≤ 2 * M * |τ - t| := by
    intro τ hτ
    obtain ⟨η, hη_ab, _, heq⟩ := hmvt τ hτ
    have hpos : (0 : ℝ) < g_x τ η := by linarith [(hg_deriv_x τ hτ η hη_ab).2]
    have habs : g_x τ η * |ξ τ - c₀| = |g τ c₀ - c₀| := by
      calc g_x τ η * |ξ τ - c₀|
          = |g_x τ η * (ξ τ - c₀)| := by rw [abs_mul, abs_of_pos hpos]
        _ = |-(g τ c₀ - g t c₀)| := by rw [heq]
        _ = |g τ c₀ - c₀| := by rw [abs_neg, hg_t c₀]
    have hle1 : (1 / 2 : ℝ) * |ξ τ - c₀| ≤ g_x τ η * |ξ τ - c₀| :=
      mul_le_mul_of_nonneg_right (hg_deriv_x τ hτ η hη_ab).2 (abs_nonneg _)
    have hle2 : |g τ c₀ - c₀| ≤ M * |τ - t| := hg_lip_t τ hτ c₀
    linarith
  have hiff : ∀ τ, |τ - t| < δ → ∀ x : ℝ,
      (c₀ ≤ g τ x ↔ ξ τ ≤ x) ∧ (g τ x ≤ c₀ ↔ x ≤ ξ τ) := by
    intro τ hτ x
    obtain ⟨hξ_ab, hξ_eq⟩ := hξ_spec τ hτ
    have hMτ : M * |τ - t| < min (c₀ - a) (b - c₀) :=
      (mul_le_mul_of_nonneg_left hτ.le hM).trans_lt hMδ
    have hξ_gt_a : a < ξ τ := by
      have h1 := (abs_le.mp (hg_lip_t τ hτ (ξ τ))).2
      have h2 := hMτ.trans_le (min_le_left _ _)
      linarith
    have hξ_lt_b : ξ τ < b := by
      have h1 := (abs_le.mp (hg_lip_t τ hτ (ξ τ))).1
      have h2 := hMτ.trans_le (min_le_right _ _)
      linarith
    rcases lt_trichotomy x a with hxa | hx_eq | hax
    · have hgx : g τ x < c₀ := by
        have h1 := (abs_le.mp (hg_lip_t τ hτ x)).2
        have h2 := hMτ.trans_le (min_le_left _ _)
        linarith
      exact ⟨⟨fun h ↦ absurd h (not_le.mpr hgx), fun h ↦ absurd h (not_le.mpr (hxa.trans hξ_gt_a))⟩,
        ⟨fun _ ↦ (hxa.trans hξ_gt_a).le, fun _ ↦ hgx.le⟩⟩
    · subst hx_eq
      have hga : g τ x < c₀ := by
        have h1 := (abs_le.mp (hg_lip_t τ hτ x)).2
        have h2 := hMτ.trans_le (min_le_left _ _)
        linarith
      exact ⟨⟨fun h ↦ absurd h (not_le.mpr hga), fun h ↦ absurd h (not_le.mpr hξ_gt_a)⟩,
        ⟨fun _ ↦ hξ_gt_a.le, fun _ ↦ hga.le⟩⟩
    · rcases le_or_gt x b with hxb | hbx
      · have hx_ab : x ∈ Set.Icc a b := ⟨hax.le, hxb⟩
        rw [← hξ_eq]
        exact ⟨(hstrict τ hτ).le_iff_le hξ_ab hx_ab, (hstrict τ hτ).le_iff_le hx_ab hξ_ab⟩
      · have hgx : c₀ < g τ x := by
          have h1 := (abs_le.mp (hg_lip_t τ hτ x)).1
          have h2 := hMτ.trans_le (min_le_right _ _)
          linarith
        exact ⟨⟨fun _ ↦ (hξ_lt_b.trans hbx).le, fun _ ↦ hgx.le⟩,
          ⟨fun h ↦ absurd h (not_le.mpr hgx),
            fun h ↦ absurd h (not_le.mpr (hξ_lt_b.trans hbx))⟩⟩
  refine ⟨ξ, hξ_t, fun τ hτ ↦ ⟨(hξ_spec τ hτ).1, (hξ_spec τ hτ).2, hξ_lip τ hτ⟩, hiff, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  let η_fn : ℝ → ℝ := fun τ ↦ if hτ : |τ - t| < δ then (hmvt τ hτ).choose else c₀
  have hgx_tc : g_x t c₀ = 1 := by
    have hd1 : HasDerivAt (g t) 1 c₀ :=
      (hasDerivAt_id c₀).congr_of_eventuallyEq (Filter.Eventually.of_forall hg_t)
    have hd2 := (hg_deriv_x t (by simpa using hδ) c₀ hc₀_mem).1
    exact hd2.unique hd1
  have hη_tendsto : Filter.Tendsto (fun τ ↦ (τ, η_fn τ)) (𝓝[≠] t) (𝓝 (t, c₀)) := by
    refine Filter.Tendsto.prodMk_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hball : Metric.ball t (min δ (ε / (2 * M + 1))) ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t (lt_min hδ (by positivity)))
    filter_upwards [hball] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hτδ : |τ - t| < δ := lt_of_lt_of_le hτ (min_le_left _ _)
    have hτe : |τ - t| < ε / (2 * M + 1) := lt_of_lt_of_le hτ (min_le_right _ _)
    simp only [η_fn, hτδ, ↓reduceDIte, Real.dist_eq]
    have h1 := (hmvt τ hτδ).choose_spec.2.1
    have h2 := hξ_lip τ hτδ
    have h3 : (2 * M) * |τ - t| ≤ (2 * M + 1) * |τ - t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h4 : (2 * M + 1) * |τ - t| < ε := (lt_div_iff₀' (by positivity)).mp hτe
    linarith
  have hdenom : Filter.Tendsto (fun τ ↦ g_x τ (η_fn τ)) (𝓝[≠] t) (𝓝 1) := by
    rw [← hgx_tc]
    exact hg_x_cont.tendsto.comp hη_tendsto
  have hnum : Filter.Tendsto (slope (fun τ ↦ g τ c₀) t) (𝓝[≠] t) (𝓝 w) :=
    hasDerivAt_iff_tendsto_slope.mp hg_deriv_t
  have hquot : Filter.Tendsto
      (fun τ ↦ -(slope (fun σ ↦ g σ c₀) t τ / g_x τ (η_fn τ))) (𝓝[≠] t) (𝓝 (-w)) := by
    simpa using (hnum.div hdenom one_ne_zero).neg
  refine hquot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ),
    self_mem_nhdsWithin] with τ hτ_ball (hne : τ ≠ t)
  have hτ : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
  simp only [η_fn, hτ, ↓reduceDIte]
  have hm := (hmvt τ hτ).choose_spec.2.2
  have hgx_ne : g_x τ (hmvt τ hτ).choose ≠ 0 := by
    linarith [(hg_deriv_x τ hτ _ (hmvt τ hτ).choose_spec.1).2]
  simp only [slope_def_field, hξ_t]
  have h1 : ξ τ - c₀ = -(g τ c₀ - g t c₀) / g_x τ (hmvt τ hτ).choose := by
    rw [eq_div_iff hgx_ne, mul_comm]
    exact hm
  conv_rhs => rw [h1]
  ring

/-- **Exact Appendix A characteristic mass balance for evolving continua without indicator
regularity** (`paper6.tex`, lines 1159–1182). Given an advected $C^1$ concentration $c$ on the
horizontal strip $S = \{z \mid z_1 \in [y_0, y_1]\}$, a $C^1$ volume-preserving characteristic flow
map $X_t$ originating at $t \in \mathrm{interior}\;I_t$ that leaves $S$ invariant with bounded
horizontal velocity $|v_0| \le M$, and a.e. non-degeneracy $c(t, (x_j, y)), c(t, (x_{j+1}, y))
\notin \mathrm{frontier}(I_k)$ along the two vertical edges, the evolving continuum integral
$\tau \mapsto \int_{\Omega_k(\tau) \cap ([x_j, x_{j+1}] \times [y_0, y_1])} c(\tau, z)\,dz$ is
differentiable at $t$ with derivative equal to the negative net horizontal continuum flux across
$\{x_j, x_{j+1}\} \times [y_0, y_1]$, **with zero smoothness hypothesis on
$\psi_k = \mathbf{1}_{I_k}$**. -/
theorem hasDerivAt_setIntegral_evolvingContinuumSet_planarRect
    {I : Fin N → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (k : Fin N)
    {x_j x_next y₀ y₁ : ℝ} (hx : x_j ≤ x_next) (hy : y₀ ≤ y₁)
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {X_t : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {I_t : Set ℝ} (hconv : Convex ℝ I_t) {t : ℝ} (ht_int : I_t ∈ 𝓝 t)
    (hc : ContDiff ℝ 1 (Function.uncurry c))
    (hadv : IsAdvectiveTransportOn v c I_t {z | z 1 ∈ Set.Icc y₀ y₁})
    (hflow : IsCharacteristicFlowMap v t X_t I_t {z | z 1 ∈ Set.Icc y₀ y₁})
    (hX_smooth : ContDiff ℝ 1 (Function.uncurry X_t))
    (hmp : ∀ τ ∈ I_t, MeasurePreserving (X_t τ) volume volume ∧ MeasurableEmbedding (X_t τ))
    (hstrip : ∀ τ ∈ I_t, ∀ x, (X_t τ x) 1 ∈ Set.Icc y₀ y₁ ↔ x 1 ∈ Set.Icc y₀ y₁)
    {M : ℝ} (hM : 0 ≤ M)
    (hv_bdd : ∀ τ ∈ I_t, ∀ z, z 1 ∈ Set.Icc y₀ y₁ → |v τ z 0| ≤ M)
    (hfront_j : ∀ᵐ y ∂volume.restrict (Set.Icc y₀ y₁),
      c t (planarPt x_j y) ∉ frontier (I k))
    (hfront_next : ∀ᵐ y ∂volume.restrict (Set.Icc y₀ y₁),
      c t (planarPt x_next y) ∉ frontier (I k)) :
    HasDerivAt
      (fun τ ↦ ∫ z in evolvingContinuumSet I c k τ ∩ planarRect x_j x_next y₀ y₁, c τ z)
      (-((∫ y in y₀..y₁,
            c t (planarPt x_next y) * continuumIndicator I k (c t (planarPt x_next y)) *
              v t (planarPt x_next y) 0) -
          ∫ y in y₀..y₁,
            c t (planarPt x_j y) * continuumIndicator I k (c t (planarPt x_j y)) *
              v t (planarPt x_j y) 0)) t := by
  let R := planarRect x_j x_next y₀ y₁
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 1 ∈ Set.Icc y₀ y₁}
  let a := x_j - 1
  let b := x_next + 1
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have ht_mem : t ∈ I_t := mem_of_mem_nhds ht_int
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c t x * continuumIndicator I k (c t x)
  have hct_cont : Continuous (c t) := hc.continuous.comp (continuous_const.prodMk continuous_id)
  have hh_meas : Measurable h :=
    hct_cont.measurable.mul ((measurable_const.indicator (hI k)).comp hct_cont.measurable)
  obtain ⟨C_max, hC_nonneg, hC_max⟩ : ∃ C_max : ℝ, 0 ≤ C_max ∧
      ∀ x ∈ planarRect a b y₀ y₁, |h x| ≤ C_max := by
    rcases (Set.eq_empty_or_nonempty (planarRect a b y₀ y₁)) with hemp | hne
    · exact ⟨0, le_rfl, fun x hx ↦ absurd (hemp ▸ hx) (Set.notMem_empty x)⟩
    · obtain ⟨x₀, _, hmax⟩ := (isCompact_planarRect a b y₀ y₁).exists_isMaxOn hne
        (continuous_abs.comp hct_cont).continuousOn
      refine ⟨|c t x₀|, abs_nonneg _, fun x hx ↦ ?_⟩
      dsimp only [h]
      rw [abs_mul, abs_of_nonneg (continuumIndicator_nonneg I k _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (continuumIndicator_le_one I k _)).trans
        (hmax hx)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    ((fderiv ℝ (Function.uncurry X_t) (q.1, planarPt q.2.1 q.2.2)) (0, e₀)) 0
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, planarPt q.2.1 q.2.2)) :=
      continuous_fst.prodMk (contDiff_planarPt.continuous.comp continuous_snd)
    have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
        (fderiv ℝ (Function.uncurry X_t) (q.1, planarPt q.2.1 q.2.2)) (0, e₀)) :=
      ((hX_smooth.continuous_fderiv one_ne_zero).comp h1).clm_apply continuous_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h2
  have hΦ_deriv : ∀ τ p₀ y,
      HasDerivAt (fun s : ℝ ↦ (X_t τ (planarPt s y)) 0) (Φ (τ, (p₀, y))) p₀ := by
    intro τ p₀ y
    have hpath : HasDerivAt (fun s : ℝ ↦ (τ, planarPt s y)) (0, e₀) p₀ :=
      (hasDerivAt_const p₀ τ).prodMk (hasDerivAt_planarPt_fst p₀ y)
    have hX := (hX_smooth.differentiable one_ne_zero (τ, planarPt p₀ y)).hasFDerivAt.comp_hasDerivAt
      p₀ hpath
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt p₀ hX
  have hΦ_at_t : ∀ p₀ y, y ∈ Set.Icc y₀ y₁ → Φ (t, (p₀, y)) = 1 := by
    intro p₀ y hy_mem
    have hid : (fun s : ℝ ↦ (X_t t (planarPt s y)) 0) = id := by
      ext s
      have hsS : planarPt s y ∈ S := by change (planarPt s y) 1 ∈ Set.Icc y₀ y₁; rwa [planarPt_one]
      rw [hflow.1 _ hsS, planarPt_zero, id_eq]
    have hd1 := hΦ_deriv t p₀ y
    rw [hid] at hd1
    exact hd1.unique (hasDerivAt_id p₀)
  obtain ⟨U_t, V_xy, hU_open, _, htU, hV_sub, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_Icc (a := a) (b := b) |>.prod
      (isCompact_Icc (a := y₀) (b := y₁)))
    (isOpen_Ioo.preimage hΦ_cont) (by
      rintro ⟨τ, p₀, y⟩ ⟨hτ, hp₀, hy_mem⟩
      have hτ_eq : τ = t := Set.mem_singleton_iff.mp hτ
      rw [hτ_eq]
      change Φ (t, (p₀, y)) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)
      rw [hΦ_at_t p₀ y hy_mem]
      norm_num)
  obtain ⟨δ_I, hδ_I_pos, hδ_I_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ht_int (hU_open.mem_nhds (htU (Set.mem_singleton t))))
  let δ : ℝ := min δ_I (1 / (4 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min hδ_I_pos (by positivity)
  have hτ_mem : ∀ τ, |τ - t| < δ → τ ∈ I_t ∧ τ ∈ U_t := fun τ hτ ↦
    hδ_I_sub (lt_of_lt_of_le hτ (min_le_left _ _))
  have hMδ_half : M * δ < 1 / 2 := by
    have hdle : δ ≤ 1 / (4 * (M + 1)) := min_le_right _ _
    have h1 : M * δ ≤ M * (1 / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hdle hM
    have h2 : M * (1 / (4 * (M + 1))) < 1 / 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    exact h1.trans_lt h2
  have hX_lip_t : ∀ τ, |τ - t| < δ → ∀ x ∈ S, |(X_t τ x) 0 - x 0| ≤ M * |τ - t| := by
    intro τ hτ x hxS
    have hτI : τ ∈ I_t := (hτ_mem τ hτ).1
    let γ : ℝ → ℝ := fun θ ↦ (X_t ((1 - θ) * t + θ * τ) x) 0
    have hγ_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∃ d_θ : ℝ, HasDerivAt γ d_θ θ ∧ |d_θ| ≤ M * |τ - t| := by
      intro θ hθ
      let σ := (1 - θ) * t + θ * τ
      have hσ : σ ∈ I_t := hconv ht_mem hτI (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
      have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) * t + r * τ) (τ - t) θ := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * t) (-1 * t) θ :=
          ((hasDerivAt_id θ).const_sub 1).mul_const t
        have h2 : HasDerivAt (fun r : ℝ ↦ r * τ) (1 * τ) θ := (hasDerivAt_id θ).mul_const τ
        exact (h1.add h2).congr_deriv (by ring)
      have hXσ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt σ
        (hflow.2 σ hσ x hxS)
      have hcomp := hXσ.comp θ hlin
      refine ⟨(v σ (X_t σ x) 0) * (τ - t), hcomp, ?_⟩
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hv_bdd σ hσ (X_t σ x) ((hstrip σ hσ x).mpr hxS)) (abs_nonneg _)
    obtain ⟨θ₀, hθ₀, hslope⟩ := exists_hasDerivAt_eq_slope γ
      (fun θ ↦ if hθ : θ ∈ Set.Icc (0 : ℝ) 1 then (hγ_deriv θ hθ).choose else 0) zero_lt_one
      (fun θ hθ ↦ (hγ_deriv θ hθ).choose_spec.1.continuousAt.continuousWithinAt)
      (fun θ hθ ↦ by
        have hm : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
        simpa [hm] using (hγ_deriv θ hm).choose_spec.1)
    have hθ_mem : θ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ₀.1.le, hθ₀.2.le⟩
    simp only [hθ_mem, ↓reduceDIte, sub_zero, div_one] at hslope
    have h1 : γ 1 = (X_t τ x) 0 := by simp [γ]
    have h0 : γ 0 = x 0 := by simp [γ, hflow.1 x hxS]
    rw [← h1, ← h0, ← hslope]
    exact (hγ_deriv θ₀ hθ_mem).choose_spec.2
  let F : ℝ → ℝ → ℝ := fun τ y ↦
    ∫ p₀ : ℝ, ((X_t τ) ⁻¹' R).indicator h (planarPt p₀ y)
  have hpullback : ∀ τ, |τ - t| < δ →
      (∫ z in evolvingContinuumSet I c k τ ∩ R, c τ z) =
        ∫ y in Set.Icc y₀ y₁, F τ y := by
    intro τ hτ
    have hτI : τ ∈ I_t := (hτ_mem τ hτ).1
    have hΩ_meas : MeasurableSet (evolvingContinuumSet I c k τ) := by
      have heq : evolvingContinuumSet I c k τ = (c τ) ⁻¹' (I k) := by
        ext z; exact mem_evolvingContinuumSet_iff
      rw [heq]
      exact (hI k).preimage (hc.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hind_eq : (∫ z in evolvingContinuumSet I c k τ ∩ R, c τ z) =
        ∫ z in R, c τ z * continuumIndicator I k (c τ z) := by
      rw [Set.inter_comm, ← MeasureTheory.setIntegral_indicator hΩ_meas]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun z _ ↦ ?_
      by_cases hz : z ∈ evolvingContinuumSet I c k τ
      · rw [Set.indicator_of_mem hz, continuumIndicator_mem (mem_evolvingContinuumSet_iff.mp hz),
          mul_one]
      · rw [Set.indicator_of_notMem hz,
          continuumIndicator_notMem (fun hm ↦ hz (mem_evolvingContinuumSet_iff.mpr hm)), mul_zero]
    rw [hind_eq, ← (hmp τ hτI).1.setIntegral_preimage_emb (hmp τ hτI).2
      (fun z ↦ c τ z * continuumIndicator I k (c τ z)) R]
    have hpre_meas : MeasurableSet ((X_t τ) ⁻¹' R) :=
      (measurableSet_planarRect _ _ _ _).preimage (hmp τ hτI).2.measurable
    have hcongr_pre : (∫ x in (X_t τ) ⁻¹' R,
        c τ (X_t τ x) * continuumIndicator I k (c τ (X_t τ x))) =
        ∫ x in (X_t τ) ⁻¹' R, h x := by
      refine MeasureTheory.setIntegral_congr_fun hpre_meas fun x hx ↦ ?_
      have hxS : x ∈ S := (hstrip τ hτI x).mp hx.2
      have hinv : c τ (X_t τ x) = c t x :=
        conc_along_characteristic_eq_init_of_convex hconv ht_mem hadv hflow hxS
          (fun σ hσ ↦ (hstrip σ hσ x).mpr hxS)
          (fun σ _ ↦ hc.differentiable one_ne_zero _) hτI
      dsimp only [h]
      rw [hinv]
    rw [hcongr_pre, ← MeasureTheory.integral_indicator hpre_meas]
    have hpre_sub : (X_t τ) ⁻¹' R ⊆ planarRect a b y₀ y₁ := by
      intro x hx
      have hxS : x ∈ S := (hstrip τ hτI x).mp hx.2
      have hlip := hX_lip_t τ hτ x hxS
      have hMτ : M * |τ - t| < 1 / 2 := (mul_le_mul_of_nonneg_left hτ.le hM).trans_lt hMδ_half
      have h1 := (abs_le.mp hlip).1
      have h2 := (abs_le.mp hlip).2
      refine ⟨⟨?_, ?_⟩, hxS⟩
      · dsimp only [a]; linarith [hx.1.1, hMτ]
      · dsimp only [b]; linarith [hx.1.2, hMτ]
    let H : ℝ × ℝ → ℝ := fun p ↦ ((X_t τ) ⁻¹' R).indicator h (planarPt p.1 p.2)
    have hH_int : Integrable H (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have hsupp : ∀ p ∉ Set.Icc a b ×ˢ Set.Icc y₀ y₁, H p = 0 := fun p hp ↦
        Set.indicator_of_notMem (fun hm ↦ hp (by
          have hr := hpre_sub hm
          exact ⟨by simpa using hr.1, by simpa using hr.2⟩)) _
      have hmeasH : Measurable H :=
        (hh_meas.indicator hpre_meas).comp contDiff_planarPt.continuous.measurable
      have hon : IntegrableOn H (Set.Icc a b ×ˢ Set.Icc y₀ y₁) volume := by
        refine MeasureTheory.IntegrableOn.of_bound
          ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
          hmeasH.aestronglyMeasurable C_max ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        dsimp only [H]
        by_cases hm : planarPt p.1 p.2 ∈ (X_t τ) ⁻¹' R
        · rw [Set.indicator_of_mem hm, Real.norm_eq_abs]
          exact hC_max _ ⟨by simpa using hp.1, by simpa using hp.2⟩
        · simp [Set.indicator_of_notMem hm, hC_nonneg]
      have hindH : H = (Set.Icc a b ×ˢ Set.Icc y₀ y₁).indicator H := by
        ext p
        by_cases hp : p ∈ Set.Icc a b ×ˢ Set.Icc y₀ y₁
        · exact (Set.indicator_of_mem hp H).symm
        · rw [Set.indicator_of_notMem hp, hsupp p hp]
      rw [hindH]
      exact (MeasureTheory.integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
        hon
    have heq_vol : (∫ x, ((X_t τ) ⁻¹' R).indicator h x) = ∫ p, H p := by
      have hfn : (fun x ↦ ((X_t τ) ⁻¹' R).indicator h x) =
          fun x ↦ H (MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) := by
        ext x; simp [H, planarPt_eta]
      have hpres : MeasurePreserving
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ MeasurableEquiv.finTwoArrow (WithLp.ofLp x))
          volume volume :=
        (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
      have hemb : MeasurableEmbedding
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) :=
        MeasurableEquiv.finTwoArrow.measurableEmbedding.comp
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
      rw [hfn]
      simpa using hpres.setIntegral_preimage_emb hemb H Set.univ
    rw [heq_vol, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hH_int]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy_not ↦ ?_).symm
    have hzero : (fun p₀ : ℝ ↦ ((X_t τ) ⁻¹' R).indicator h (planarPt p₀ y)) = fun _ ↦ 0 := by
      ext p₀
      refine Set.indicator_of_notMem (fun hm ↦ hy_not ?_) h
      have hs := (hstrip τ hτI (planarPt p₀ y)).mp hm.2
      simpa using hs
    change (∫ p₀ : ℝ, ((X_t τ) ⁻¹' R).indicator h (planarPt p₀ y)) = 0
    rw [hzero, MeasureTheory.integral_zero]
  have hF_int : ∀ τ, |τ - t| < δ → Integrable (F τ) (volume.restrict (Set.Icc y₀ y₁)) := by
    intro τ hτ
    have hτI : τ ∈ I_t := (hτ_mem τ hτ).1
    have hpre_meas : MeasurableSet ((X_t τ) ⁻¹' R) :=
      (measurableSet_planarRect _ _ _ _).preimage (hmp τ hτI).2.measurable
    have hMτ : M * |τ - t| < 1 / 2 := (mul_le_mul_of_nonneg_left hτ.le hM).trans_lt hMδ_half
    have hpre_sub : (X_t τ) ⁻¹' R ⊆ planarRect a b y₀ y₁ := by
      intro x hx
      have hxS : x ∈ S := (hstrip τ hτI x).mp hx.2
      have hlip := hX_lip_t τ hτ x hxS
      have h1 := (abs_le.mp hlip).1
      have h2 := (abs_le.mp hlip).2
      refine ⟨⟨by dsimp only [a]; linarith [h1, hx.1.1, hMτ],
        by dsimp only [b]; linarith [h2, hx.1.2, hMτ]⟩, hxS⟩
    let H : ℝ × ℝ → ℝ := fun p ↦ ((X_t τ) ⁻¹' R).indicator h (planarPt p.1 p.2)
    have hmeasH : Measurable H :=
      (hh_meas.indicator hpre_meas).comp contDiff_planarPt.continuous.measurable
    have hH_int : Integrable H (volume.prod (volume.restrict (Set.Icc y₀ y₁))) := by
      have hon : IntegrableOn H (Set.Icc a b ×ˢ Set.Icc y₀ y₁) volume := by
        refine MeasureTheory.IntegrableOn.of_bound
          ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)
          hmeasH.aestronglyMeasurable C_max ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        dsimp only [H]
        by_cases hm : planarPt p.1 p.2 ∈ (X_t τ) ⁻¹' R
        · rw [Set.indicator_of_mem hm, Real.norm_eq_abs]
          exact hC_max _ ⟨by simpa using hp.1, by simpa using hp.2⟩
        · simp [Set.indicator_of_notMem hm, hC_nonneg]
      have hsupp : ∀ p ∉ Set.Icc a b ×ˢ Set.Icc y₀ y₁, H p = 0 := fun p hp ↦
        Set.indicator_of_notMem (fun hm ↦ hp (by
          have hr := hpre_sub hm
          exact ⟨by simpa using hr.1, by simpa using hr.2⟩)) _
      have hindH : H = (Set.Icc a b ×ˢ Set.Icc y₀ y₁).indicator H := by
        ext p
        by_cases hp : p ∈ Set.Icc a b ×ˢ Set.Icc y₀ y₁
        · exact (Set.indicator_of_mem hp H).symm
        · rw [Set.indicator_of_notMem hp, hsupp p hp]
      have h1 : Integrable H (volume.prod volume) := by
        rw [← Measure.volume_eq_prod, hindH]
        exact (MeasureTheory.integrable_indicator_iff
          (measurableSet_Icc.prod measurableSet_Icc)).mpr hon
      exact h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    exact hH_int.integral_prod_right
  have hfiber : ∀ y ∈ Set.Icc y₀ y₁,
      (∀ τ, |τ - t| < δ → τ ≠ t →
        ‖slope (fun σ ↦ F σ y) t τ‖ ≤ 4 * C_max * M) ∧
      (c t (planarPt x_j y) ∉ frontier (I k) →
        c t (planarPt x_next y) ∉ frontier (I k) →
        HasDerivAt (fun τ ↦ F τ y)
          (-(h (planarPt x_next y) * v t (planarPt x_next y) 0 -
            h (planarPt x_j y) * v t (planarPt x_j y) 0)) t) := by
    intro y hy_mem
    let g : ℝ → ℝ → ℝ := fun τ p₀ ↦ (X_t τ (planarPt p₀ y)) 0
    let g_x : ℝ → ℝ → ℝ := fun τ p₀ ↦ Φ (τ, (p₀, y))
    have hsS_of : ∀ p₀ : ℝ, planarPt p₀ y ∈ S := fun p₀ ↦ by
      change (planarPt p₀ y) 1 ∈ Set.Icc y₀ y₁; rwa [planarPt_one]
    have hg_t : ∀ p₀, g t p₀ = p₀ := fun p₀ ↦ by
      simp [g, hflow.1 _ (hsS_of p₀)]
    have hg_lip : ∀ τ, |τ - t| < δ → ∀ p₀, |g τ p₀ - p₀| ≤ M * |τ - t| := fun τ hτ p₀ ↦ by
      simpa [g] using hX_lip_t τ hτ (planarPt p₀ y) (hsS_of p₀)
    have hg_dx : ∀ τ, |τ - t| < δ → ∀ p₀ ∈ Set.Icc a b,
        HasDerivAt (g τ) (g_x τ p₀) p₀ ∧ 1 / 2 ≤ g_x τ p₀ := by
      intro τ hτ p₀ hp₀
      refine ⟨hΦ_deriv τ p₀ y, ?_⟩
      have hmemUV : (τ, (p₀, y)) ∈ U_t ×ˢ V_xy :=
        ⟨(hτ_mem τ hτ).2, hV_sub ⟨hp₀, hy_mem⟩⟩
      exact (hUV hmemUV).1.le
    have hg_x_cont_at : ∀ c₀ : ℝ, ContinuousAt (Function.uncurry g_x) (t, c₀) := fun c₀ ↦ by
      have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1, (q.2, y))) :=
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
      exact (hΦ_cont.comp hmap).continuousAt
    have hMδ_j : M * δ < min (x_j - a) (b - x_j) := by
      have hmin : (1 : ℝ) ≤ min (x_j - a) (b - x_j) := by
        dsimp only [a, b]; exact le_min (by linarith) (by linarith)
      linarith [hMδ_half]
    have hMδ_next : M * δ < min (x_next - a) (b - x_next) := by
      have hmin : (1 : ℝ) ≤ min (x_next - a) (b - x_next) := by
        dsimp only [a, b]; exact le_min (by linarith) (by linarith)
      linarith [hMδ_half]
    have hdt_at : ∀ c₀ : ℝ, HasDerivAt (fun τ ↦ g τ c₀) (v t (planarPt c₀ y) 0) t := fun c₀ ↦ by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (hflow.2 t ht_mem (planarPt c₀ y) (hsS_of c₀))
      rw [hflow.1 _ (hsS_of c₀)] at hd
      simpa [g, Function.comp_def] using hd
    obtain ⟨ξL, hξL_t, hξL_spec, hξL_iff, hξL_deriv⟩ := exists_crossing_hasDerivAt hab hg_t
      hg_lip hMδ_j hM hδ_pos hg_dx (hg_x_cont_at x_j) (hdt_at x_j)
    obtain ⟨ξR, hξR_t, hξR_spec, hξR_iff, hξR_deriv⟩ := exists_crossing_hasDerivAt hab hg_t
      hg_lip hMδ_next hM hδ_pos hg_dx (hg_x_cont_at x_next) (hdt_at x_next)
    have hF_eq : ∀ τ, |τ - t| < δ →
        F τ y = ∫ p₀ in ξL τ..ξR τ, h (planarPt p₀ y) := by
      intro τ hτ
      have hτI : τ ∈ I_t := (hτ_mem τ hτ).1
      have hLR : ξL τ ≤ ξR τ := by
        refine ((hξL_iff τ hτ (ξR τ)).1).mp ?_
        rw [(hξR_spec τ hτ).2.1]
        exact hx
      have hset : {p₀ : ℝ | planarPt p₀ y ∈ (X_t τ) ⁻¹' R} = Set.Icc (ξL τ) (ξR τ) := by
        ext p₀
        have h1 : (X_t τ (planarPt p₀ y)) 1 ∈ Set.Icc y₀ y₁ := (hstrip τ hτI _).mpr (hsS_of p₀)
        change (g τ p₀ ∈ Set.Icc x_j x_next ∧ (X_t τ (planarPt p₀ y)) 1 ∈ Set.Icc y₀ y₁) ↔
          p₀ ∈ Set.Icc (ξL τ) (ξR τ)
        simp only [h1, and_true, Set.mem_Icc]
        exact ⟨fun ⟨hl, hr⟩ ↦ ⟨((hξL_iff τ hτ p₀).1).mp hl, ((hξR_iff τ hτ p₀).2).mp hr⟩,
          fun ⟨hl, hr⟩ ↦ ⟨((hξL_iff τ hτ p₀).1).mpr hl, ((hξR_iff τ hτ p₀).2).mpr hr⟩⟩
      dsimp only [F]
      have hind_p : (fun p₀ : ℝ ↦ ((X_t τ) ⁻¹' R).indicator h (planarPt p₀ y)) =
          (Set.Icc (ξL τ) (ξR τ)).indicator (fun p₀ ↦ h (planarPt p₀ y)) := by
        ext p₀
        by_cases hp : p₀ ∈ Set.Icc (ξL τ) (ξR τ)
        · have hm : planarPt p₀ y ∈ (X_t τ) ⁻¹' R := by
            have : p₀ ∈ {s | planarPt s y ∈ (X_t τ) ⁻¹' R} := hset.symm ▸ hp
            exact this
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hp]
        · have hm : planarPt p₀ y ∉ (X_t τ) ⁻¹' R := fun h' ↦ hp (hset ▸ h')
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hp]
      rw [hind_p, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR]
    have hhy_int : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
        IntervalIntegrable (fun p₀ ↦ h (planarPt p₀ y)) volume u v := by
      intro u v hu hv
      rw [intervalIntegrable_iff]
      refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
        (hh_meas.comp (contDiff_planarPt.continuous.comp
          (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable C_max ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with p₀ hp₀
      have hp_ab : p₀ ∈ Set.Icc a b := uIcc_subset_Icc hu hv (Set.uIoc_subset_uIcc hp₀)
      rw [Real.norm_eq_abs]
      exact hC_max _ ⟨by simpa using hp_ab, by simpa using hy_mem⟩
    constructor
    · intro τ hτ hne
      have hFt : F t y = ∫ p₀ in x_j..x_next, h (planarPt p₀ y) := by
        simpa [hξL_t, hξR_t] using hF_eq t (by simpa using hδ_pos)
      have hFτ := hF_eq τ hτ
      have hx_ab_j : x_j ∈ Set.Icc a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
      have hx_ab_n : x_next ∈ Set.Icc a b := by
        dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
      have hξL_ab : ξL τ ∈ Set.Icc a b := (hξL_spec τ hτ).1
      have hξR_ab : ξR τ ∈ Set.Icc a b := (hξR_spec τ hτ).1
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hhy_int (ξL τ) x_j hξL_ab hx_ab_j) (hhy_int x_j x_next hx_ab_j hx_ab_n)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hhy_int (ξL τ) x_next hξL_ab hx_ab_n) (hhy_int x_next (ξR τ) hx_ab_n hξR_ab)
      have hdiff : F τ y - F t y =
          (∫ p₀ in x_next..ξR τ, h (planarPt p₀ y)) -
            ∫ p₀ in x_j..ξL τ, h (planarPt p₀ y) := by
        rw [hFτ, hFt, ← hsplit2, ← hsplit1, intervalIntegral.integral_symm x_j (ξL τ)]
        ring
      have hbR : ‖∫ p₀ in x_next..ξR τ, h (planarPt p₀ y)‖ ≤ C_max * |ξR τ - x_next| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun p₀ hp₀ ↦ ?_
        have hp_ab : p₀ ∈ Set.Icc a b := uIoc_subset_uIcc hp₀ |> uIcc_subset_Icc hx_ab_n hξR_ab
        rw [Real.norm_eq_abs]
        exact hC_max _ ⟨by simpa using hp_ab, by simpa using hy_mem⟩
      have hbL : ‖∫ p₀ in x_j..ξL τ, h (planarPt p₀ y)‖ ≤ C_max * |ξL τ - x_j| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun p₀ hp₀ ↦ ?_
        have hp_ab : p₀ ∈ Set.Icc a b := uIoc_subset_uIcc hp₀ |> uIcc_subset_Icc hx_ab_j hξL_ab
        rw [Real.norm_eq_abs]
        exact hC_max _ ⟨by simpa using hp_ab, by simpa using hy_mem⟩
      have hnorm_diff : ‖F τ y - F t y‖ ≤ 4 * C_max * M * |τ - t| := by
        calc ‖F τ y - F t y‖
            ≤ ‖∫ p₀ in x_next..ξR τ, h (planarPt p₀ y)‖ +
                ‖∫ p₀ in x_j..ξL τ, h (planarPt p₀ y)‖ := by rw [hdiff]; exact norm_sub_le _ _
          _ ≤ C_max * |ξR τ - x_next| + C_max * |ξL τ - x_j| := add_le_add hbR hbL
          _ ≤ C_max * (2 * M * |τ - t|) + C_max * (2 * M * |τ - t|) :=
              add_le_add (mul_le_mul_of_nonneg_left (hξR_spec τ hτ).2.2 hC_nonneg)
                (mul_le_mul_of_nonneg_left (hξL_spec τ hτ).2.2 hC_nonneg)
          _ = 4 * C_max * M * |τ - t| := by ring
      simp only [slope_def_field, norm_div, Real.norm_eq_abs]
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hnorm_diff
    · intro hfj hfn
      have hx_ab_a : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
      have hx_ab_j : x_j ∈ Set.Icc a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
      have hx_ab_n : x_next ∈ Set.Icc a b := by
        dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
      have hhy_meas : Measurable (fun p₀ : ℝ ↦ h (planarPt p₀ y)) :=
        hh_meas.comp (contDiff_planarPt.continuous.comp
          (continuous_id.prodMk continuous_const)).measurable
      have hcont_at : ∀ c₀ : ℝ, c t (planarPt c₀ y) ∉ frontier (I k) →
          ContinuousAt (fun p₀ ↦ h (planarPt p₀ y)) c₀ := fun c₀ hc₀ ↦ by
        have hpt_cont : ContinuousAt (fun p₀ : ℝ ↦ planarPt p₀ y) c₀ :=
          (contDiff_planarPt.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        have hc_path : ContinuousAt (fun p₀ : ℝ ↦ c t (planarPt p₀ y)) c₀ :=
          hct_cont.continuousAt.comp hpt_cont
        exact hc_path.mul (ContinuousAt.comp (g := continuumIndicator I k)
          (f := fun p₀ ↦ c t (planarPt p₀ y))
          (continuousAt_continuumIndicator_of_notMem_frontier hc₀) hc_path)
      have hdR0 := intervalIntegral.integral_hasDerivAt_right
        (hhy_int a x_next hx_ab_a hx_ab_n)
        (hhy_meas.stronglyMeasurable.stronglyMeasurableAtFilter)
        (hcont_at x_next hfn)
      have hdL0 := intervalIntegral.integral_hasDerivAt_right
        (hhy_int a x_j hx_ab_a hx_ab_j)
        (hhy_meas.stronglyMeasurable.stronglyMeasurableAtFilter)
        (hcont_at x_j hfj)
      have hdR : HasDerivAt (fun τ ↦ ∫ p₀ in a..ξR τ, h (planarPt p₀ y))
          (h (planarPt x_next y) * (-v t (planarPt x_next y) 0)) t := by
        have h1 : HasDerivAt (fun u ↦ ∫ p₀ in a..u, h (planarPt p₀ y))
            (h (planarPt (ξR t) y)) (ξR t) := by
          simpa [hξR_t] using hdR0
        simpa [Function.comp_def, hξR_t] using h1.comp t hξR_deriv
      have hdL : HasDerivAt (fun τ ↦ ∫ p₀ in a..ξL τ, h (planarPt p₀ y))
          (h (planarPt x_j y) * (-v t (planarPt x_j y) 0)) t := by
        have h1 : HasDerivAt (fun u ↦ ∫ p₀ in a..u, h (planarPt p₀ y))
            (h (planarPt (ξL t) y)) (ξL t) := by
          simpa [hξL_t] using hdL0
        simpa [Function.comp_def, hξL_t] using h1.comp t hξL_deriv
      have hd_sub : HasDerivAt
          (fun τ ↦ (∫ p₀ in a..ξR τ, h (planarPt p₀ y)) -
            ∫ p₀ in a..ξL τ, h (planarPt p₀ y))
          (-(h (planarPt x_next y) * v t (planarPt x_next y) 0 -
            h (planarPt x_j y) * v t (planarPt x_j y) 0)) t :=
        (hdR.sub hdL).congr_deriv (by ring)
      refine hd_sub.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t hδ_pos] with τ hτ_ball
      have hτ : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
      rw [hF_eq τ hτ]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hhy_int a (ξL τ) hx_ab_a (hξL_spec τ hτ).1)
        (hhy_int (ξL τ) (ξR τ) (hξL_spec τ hτ).1 (hξR_spec τ hτ).1)
      linarith
  let I_int : ℝ → ℝ := fun τ ↦
    ∫ z in evolvingContinuumSet I c k τ ∩ R, c τ z
  let lim_fn : ℝ → ℝ := fun y ↦
    -(h (planarPt x_next y) * v t (planarPt x_next y) 0 -
      h (planarPt x_j y) * v t (planarPt x_j y) 0)
  rw [hasDerivAt_iff_tendsto_slope]
  have hdom : Filter.Tendsto
      (fun τ ↦ ∫ y in Set.Icc y₀ y₁, slope (fun σ ↦ F σ y) t τ) (𝓝[≠] t)
      (𝓝 (∫ y in Set.Icc y₀ y₁, lim_fn y)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ 4 * C_max * M) ?_ ?_ ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos)] with τ hτ_ball
      have hτ : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
      have h1 := (hF_int τ hτ).aestronglyMeasurable
      have h2 := (hF_int t (by simpa using hδ_pos)).aestronglyMeasurable
      have hfn : (fun y ↦ slope (fun σ ↦ F σ y) t τ) =
          fun y ↦ (τ - t)⁻¹ • (F τ y - F t y) := by
        ext y; simp [slope_def_field, div_eq_inv_mul]
      rw [hfn]
      exact (h1.sub h2).const_smul (τ - t)⁻¹
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos),
        self_mem_nhdsWithin] with τ hτ_ball hne
      have hτ : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy_mem
      exact (hfiber y hy_mem).1 τ hτ hne
    · exact integrableOn_const measure_Icc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hfront_j, hfront_next] with y hy_mem
        hfj hfn
      exact hasDerivAt_iff_tendsto_slope.mp ((hfiber y hy_mem).2 hfj hfn)
  have hedge_int : ∀ c₀ ∈ Set.Icc a b,
      IntegrableOn (fun y ↦ h (planarPt c₀ y) * v t (planarPt c₀ y) 0) (Set.Icc y₀ y₁) := by
    intro c₀ hc₀
    let vt0 : ℝ → ℝ := fun y ↦
      ((fderiv ℝ (Function.uncurry X_t) (t, planarPt c₀ y)) (1, 0)) 0
    have hvt0_cont : Continuous vt0 := by
      have h1 : Continuous (fun y : ℝ ↦ (t, planarPt c₀ y)) :=
        continuous_const.prodMk (contDiff_planarPt.continuous.comp
          (continuous_const.prodMk continuous_id))
      have h2 : Continuous (fun y : ℝ ↦
          (fderiv ℝ (Function.uncurry X_t) (t, planarPt c₀ y)) (1, 0)) :=
        ((hX_smooth.continuous_fderiv one_ne_zero).comp h1).clm_apply continuous_const
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h2
    have hvt0_eq : ∀ y ∈ Set.Icc y₀ y₁, v t (planarPt c₀ y) 0 = vt0 y := fun y hy_mem ↦ by
      have hsS : planarPt c₀ y ∈ S := by
        change (planarPt c₀ y) 1 ∈ Set.Icc y₀ y₁; rwa [planarPt_one]
      have hd1 : HasDerivAt (fun τ ↦ (X_t τ (planarPt c₀ y)) 0) (v t (planarPt c₀ y) 0) t := by
        have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
          (hflow.2 t ht_mem _ hsS)
        rw [hflow.1 _ hsS] at hd
        simpa [Function.comp_def] using hd
      have hd2 : HasDerivAt (fun τ ↦ (X_t τ (planarPt c₀ y)) 0) (vt0 y) t := by
        have hpath : HasDerivAt (fun τ : ℝ ↦ (τ, planarPt c₀ y))
            (1, (0 : EuclideanSpace ℝ (Fin 2))) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
        have hX := (hX_smooth.differentiable one_ne_zero (t, planarPt c₀ y)).hasFDerivAt
          |>.comp_hasDerivAt t hpath
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hX
      exact hd1.unique hd2
    have hmeas_edge : Measurable (fun y : ℝ ↦ h (planarPt c₀ y) * vt0 y) :=
      (hh_meas.comp (contDiff_planarPt.continuous.comp
        (continuous_const.prodMk continuous_id)).measurable).mul hvt0_cont.measurable
    have hon : IntegrableOn (fun y : ℝ ↦ h (planarPt c₀ y) * vt0 y) (Set.Icc y₀ y₁) := by
      refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
        hmeas_edge.aestronglyMeasurable (C_max * M) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy_mem
      rw [← hvt0_eq y hy_mem, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC_max _ ⟨by simpa using hc₀, by simpa using hy_mem⟩)
        (hv_bdd t ht_mem _ (by simp [hy_mem])) (abs_nonneg _) hC_nonneg
    exact hon.congr_fun (fun y hy_mem ↦ by rw [hvt0_eq y hy_mem]) measurableSet_Icc
  have hlim_eq : (∫ y in Set.Icc y₀ y₁, lim_fn y) =
      -((∫ y in y₀..y₁,
            c t (planarPt x_next y) * continuumIndicator I k (c t (planarPt x_next y)) *
              v t (planarPt x_next y) 0) -
          ∫ y in y₀..y₁,
            c t (planarPt x_j y) * continuumIndicator I k (c t (planarPt x_j y)) *
              v t (planarPt x_j y) 0) := by
    have hx_ab_j : x_j ∈ Set.Icc a b := by dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
    have hx_ab_n : x_next ∈ Set.Icc a b := by
      dsimp only [a, b]; exact ⟨by linarith, by linarith⟩
    dsimp only [lim_fn]
    rw [MeasureTheory.integral_neg,
      MeasureTheory.integral_sub (hedge_int x_next hx_ab_n) (hedge_int x_j hx_ab_j),
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy, ← intervalIntegral.integral_of_le hy]
  rw [← hlim_eq]
  refine hdom.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos)] with τ hτ_ball
  have hτ : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
  have ht0 : |t - t| < δ := by simpa using hδ_pos
  change (∫ y in Set.Icc y₀ y₁, slope (fun σ ↦ F σ y) t τ) = slope I_int t τ
  rw [slope_def_field]
  dsimp only [I_int]
  rw [hpullback τ hτ, hpullback t ht0, div_eq_inv_mul,
    ← MeasureTheory.integral_sub (hF_int τ hτ) (hF_int t ht0), ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  simp [slope_def_field, div_eq_inv_mul]

/-- **Product-integrand form of Appendix A's characteristic mass balance** (without any $C^1$ or
continuity assumption on `continuumIndicator I k`):
$\frac{d}{d\tau}\big|_{\tau = t} \int_{[x_j, x_{j+1}] \times [y_0, y_1]} c(\tau, z)
\psi_k(c(\tau, z))\,dz = -\bigl(\int_{y_0}^{y_1} (c \psi_k(c) v_0)(t, x_{j+1}, y)\,dy -
\int_{y_0}^{y_1} (c \psi_k(c) v_0)(t, x_j, y)\,dy\bigr)$. -/
theorem hasDerivAt_setIntegral_conc_mul_indicator_planarRect
    {I : Fin N → Set ℝ} (hI : ∀ j, MeasurableSet (I j)) (k : Fin N)
    {x_j x_next y₀ y₁ : ℝ} (hx : x_j ≤ x_next) (hy : y₀ ≤ y₁)
    {v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {X_t : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {I_t : Set ℝ} (hconv : Convex ℝ I_t) {t : ℝ} (ht_int : I_t ∈ 𝓝 t)
    (hc : ContDiff ℝ 1 (Function.uncurry c))
    (hadv : IsAdvectiveTransportOn v c I_t {z | z 1 ∈ Set.Icc y₀ y₁})
    (hflow : IsCharacteristicFlowMap v t X_t I_t {z | z 1 ∈ Set.Icc y₀ y₁})
    (hX_smooth : ContDiff ℝ 1 (Function.uncurry X_t))
    (hmp : ∀ τ ∈ I_t, MeasurePreserving (X_t τ) volume volume ∧ MeasurableEmbedding (X_t τ))
    (hstrip : ∀ τ ∈ I_t, ∀ x, (X_t τ x) 1 ∈ Set.Icc y₀ y₁ ↔ x 1 ∈ Set.Icc y₀ y₁)
    {M : ℝ} (hM : 0 ≤ M)
    (hv_bdd : ∀ τ ∈ I_t, ∀ z, z 1 ∈ Set.Icc y₀ y₁ → |v τ z 0| ≤ M)
    (hfront_j : ∀ᵐ y ∂volume.restrict (Set.Icc y₀ y₁),
      c t (planarPt x_j y) ∉ frontier (I k))
    (hfront_next : ∀ᵐ y ∂volume.restrict (Set.Icc y₀ y₁),
      c t (planarPt x_next y) ∉ frontier (I k)) :
    HasDerivAt
      (fun τ ↦ ∫ z in planarRect x_j x_next y₀ y₁,
        c τ z * continuumIndicator I k (c τ z))
      (-((∫ y in y₀..y₁,
            c t (planarPt x_next y) * continuumIndicator I k (c t (planarPt x_next y)) *
              v t (planarPt x_next y) 0) -
          ∫ y in y₀..y₁,
            c t (planarPt x_j y) * continuumIndicator I k (c t (planarPt x_j y)) *
              v t (planarPt x_j y) 0)) t := by
  have hmain := hasDerivAt_setIntegral_evolvingContinuumSet_planarRect hI k hx hy hconv ht_int hc
    hadv hflow hX_smooth hmp hstrip hM hv_bdd hfront_j hfront_next
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [ht_int] with τ _
  have hΩ_meas : MeasurableSet (evolvingContinuumSet I c k τ) := by
    have heq : evolvingContinuumSet I c k τ = (c τ) ⁻¹' (I k) := by
      ext z; exact mem_evolvingContinuumSet_iff
    rw [heq]
    exact (hI k).preimage (hc.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Set.inter_comm, ← MeasureTheory.setIntegral_indicator hΩ_meas]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun z _ ↦ ?_
  by_cases hz : z ∈ evolvingContinuumSet I c k τ
  · rw [Set.indicator_of_mem hz, continuumIndicator_mem (mem_evolvingContinuumSet_iff.mp hz),
      mul_one]
  · rw [Set.indicator_of_notMem hz,
      continuumIndicator_notMem (fun hm ↦ hz (mem_evolvingContinuumSet_iff.mpr hm)), mul_zero]

/-- **Concrete 2D slanted-interface dual-continuum witness for Appendix A's evolving-continuum
mass balance.** On `coarseBlockZero` ($[0, 9/10] \times [0, 3]$) under `dualContinuumIntervals`
($I_0 = [1/2, 1]$, $I_1 = [0, 1/2)$) with unit horizontal velocity $v = e_1$ and slanted advected
concentration $c(\tau, z) = \frac{3}{4} - \frac{1}{2}(z_0 - \tau) - \frac{1}{12} z_1$:
1. the indicator $\psi_0 = \mathbf{1}_{[1/2, 1]}$ is discontinuous at $1/2$ across the moving
   slanted interface $z_0 + \frac{1}{6} z_1 = \frac{1}{2} + \tau$;
2. both continua have strictly positive 2D volume inside `coarseBlockZero` at $\tau = 0$;
3. `hasDerivAt_setIntegral_evolvingContinuumSet_planarRect` applies directly at $\tau = 0$ and
   yields the exact positive rate $\frac{d}{d\tau}\big|_{\tau = 0}
   \int_{\Omega_0(\tau) \cap \mathrm{coarseBlockZero}} c(\tau, z)\,dz = \frac{15}{8} > 0$. -/
theorem hasDerivAt_setIntegral_evolvingContinuumSet_witness :
    let R := planarRect 0 (9 / 10) 0 3
    let v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ gravityUnitVec 2
    let c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun τ z ↦ 3 / 4 - (z 0 - τ) / 2 - z 1 / 12
    ¬ ContinuousAt (continuumIndicator dualContinuumIntervals 0) (1 / 2) ∧
      0 < continuumVolume dualContinuumIntervals R (c 0) 0 ∧
      0 < continuumVolume dualContinuumIntervals R (c 0) 1 ∧
      IsAdvectiveTransportOn v c (Set.Ioo (-1) 1) {z | z 1 ∈ Set.Icc 0 3} ∧
      HasDerivAt
        (fun τ ↦ ∫ z in evolvingContinuumSet dualContinuumIntervals c 0 τ ∩ R, c τ z)
        (15 / 8) 0 := by
  intro R v c
  have hnot_cont : ¬ ContinuousAt (continuumIndicator dualContinuumIntervals 0) (1 / 2) := by
    intro hcont
    let seq : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 2)
    have hlim : Filter.Tendsto seq Filter.atTop (𝓝 (1 / 2)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        refine (h.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        push_cast; ring
      simpa [seq, sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
    have hval := hcont.tendsto.comp hlim
    have hzero : (continuumIndicator dualContinuumIntervals 0) ∘ seq = fun _ : ℕ ↦ (0 : ℝ) := by
      ext n
      rw [Function.comp_apply, continuumIndicator_notMem]
      simp only [dualContinuumIntervals_zero, Set.mem_Icc, not_and_or, not_le]
      left
      dsimp only [seq]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [hzero] at hval
    have h12 : continuumIndicator dualContinuumIntervals 0 (1 / 2) = 1 :=
      continuumIndicator_mem (by simp [dualContinuumIntervals_zero]; norm_num)
    rw [h12] at hval
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hval
    norm_num at h01
  have hvol0_pos : 0 < continuumVolume dualContinuumIntervals R (c 0) 0 := by
    rw [continuumVolume_def]
    let sub0 := planarRect 0 (1 / 4) 0 1
    have hsub : sub0 ⊆ R := fun z hz ↦
      ⟨⟨hz.1.1, hz.1.2.trans (by norm_num)⟩, ⟨hz.2.1, hz.2.2.trans (by norm_num)⟩⟩
    have hon : ∀ z ∈ sub0, continuumIndicator dualContinuumIntervals 0 (c 0 z) = 1 := fun z hz ↦ by
      refine continuumIndicator_mem ?_
      rw [dualContinuumIntervals_zero, Set.mem_Icc]
      dsimp only [c]
      exact ⟨by linarith [hz.1.2, hz.2.2], by linarith [hz.1.1, hz.2.1]⟩
    have hintR : IntegrableOn (fun z ↦ continuumIndicator dualContinuumIntervals 0 (c 0 z)) R := by
      refine MeasureTheory.IntegrableOn.of_bound (isCompact_planarRect _ _ _ _).measure_lt_top
        ((measurable_const.indicator measurableSet_Icc).comp
          ((continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
            continuous_const).div_const 2)).sub
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).div_const 12)).measurable
            |>.aestronglyMeasurable) 1 ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (continuumIndicator_nonneg _ _ _)]
      exact continuumIndicator_le_one _ _ _
    have hge := MeasureTheory.setIntegral_mono_set hintR
      (Filter.Eventually.of_forall fun z ↦ continuumIndicator_nonneg _ _ _)
      (Filter.Eventually.of_forall hsub)
    have hval : (∫ z in sub0, continuumIndicator dualContinuumIntervals 0 (c 0 z)) = 1 / 4 := by
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) hon,
        setIntegral_const_planarRect (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hvol1_pos : 0 < continuumVolume dualContinuumIntervals R (c 0) 1 := by
    rw [continuumVolume_def]
    let sub1 := planarRect (3 / 5) (9 / 10) 0 3
    have hsub : sub1 ⊆ R := fun z hz ↦
      ⟨⟨le_trans (by norm_num) hz.1.1, hz.1.2⟩, hz.2⟩
    have hon : ∀ z ∈ sub1, continuumIndicator dualContinuumIntervals 1 (c 0 z) = 1 := fun z hz ↦ by
      refine continuumIndicator_mem ?_
      rw [dualContinuumIntervals_one, Set.mem_Ico]
      dsimp only [c]
      exact ⟨by linarith [hz.1.2, hz.2.2], by linarith [hz.1.1, hz.2.1]⟩
    have hintR : IntegrableOn (fun z ↦ continuumIndicator dualContinuumIntervals 1 (c 0 z)) R := by
      refine MeasureTheory.IntegrableOn.of_bound (isCompact_planarRect _ _ _ _).measure_lt_top
        ((measurable_const.indicator measurableSet_Ico).comp
          ((continuous_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub
            continuous_const).div_const 2)).sub
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).div_const 12)).measurable
            |>.aestronglyMeasurable) 1 ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (continuumIndicator_nonneg _ _ _)]
      exact continuumIndicator_le_one _ _ _
    have hge := MeasureTheory.setIntegral_mono_set hintR
      (Filter.Eventually.of_forall fun z ↦ continuumIndicator_nonneg _ _ _)
      (Filter.Eventually.of_forall hsub)
    have hval : (∫ z in sub1, continuumIndicator dualContinuumIntervals 1 (c 0 z)) = 9 / 10 := by
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) hon,
        setIntegral_const_planarRect (by norm_num) (by norm_num)]
      norm_num
    linarith
  refine ⟨hnot_cont, hvol0_pos, hvol1_pos, ?_⟩
  let X_0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun τ x ↦ x + τ • gravityUnitVec 2
  have hI_meas : ∀ j, MeasurableSet (dualContinuumIntervals j) := fun j ↦ by
    fin_cases j
    · change MeasurableSet (dualContinuumIntervals 0)
      rw [dualContinuumIntervals_zero]; exact measurableSet_Icc
    · change MeasurableSet (dualContinuumIntervals 1)
      rw [dualContinuumIntervals_one]; exact measurableSet_Ico
  have hc_smooth : ContDiff ℝ 1 (Function.uncurry c) := by
    have h0 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (q.2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (q.2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    exact (contDiff_const.sub ((h0.sub contDiff_fst).div_const 2)).sub (h1.div_const 12)
  have hadv : IsAdvectiveTransportOn v c (Set.Ioo (-1) 1) {z | z 1 ∈ Set.Icc 0 3} := by
    rw [isAdvectiveTransportOn_iff]
    intro τ _ z _
    have hct : HasDerivAt (fun σ : ℝ ↦ c σ z) (1 / 2) τ := by
      have h1 : HasDerivAt (fun σ : ℝ ↦ (z 0 - σ) / 2) (-1 / 2) τ :=
        (((hasDerivAt_id τ).const_sub (z 0)).div_const 2).congr_deriv (by ring)
      exact ((h1.const_sub (3 / 4 : ℝ)).sub_const (z 1 / 12)).congr_deriv (by ring)
    have hcz : HasGradientAt (c τ)
        ((-1 / 2 : ℝ) • EuclideanSpace.single 0 1 + (-1 / 12 : ℝ) • EuclideanSpace.single 1 1)
        z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hx1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hf := ((hasFDerivAt_const (3 / 4 : ℝ) z).sub
        ((hx0.sub (hasFDerivAt_const τ z)).const_smul (1 / 2 : ℝ))).sub
        (hx1.const_smul (1 / 12 : ℝ))
      have hc_eq : c τ = fun y ↦ 3 / 4 - (1 / 2 : ℝ) * (y 0 - τ) - (1 / 12 : ℝ) * y 1 := by
        ext y; dsimp [c]; ring
      rw [hc_eq]
      refine hf.congr_fderiv ?_
      ext w
      simp only [toDual_apply_apply, sub_apply, smul_apply, zero_apply, PiLp.proj_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
      ring
    refine ⟨hct.differentiableAt, hcz.differentiableAt, ?_⟩
    rw [hct.deriv, hcz.gradient]
    simp only [v, inner_gravityUnitVec_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one]
    ring
  refine ⟨hadv, ?_⟩
  have hflow : IsCharacteristicFlowMap v 0 X_0 (Set.Ioo (-1) 1) {z | z 1 ∈ Set.Icc 0 3} := by
    refine ⟨fun x _ ↦ by simp [X_0], fun τ _ x _ ↦ ?_⟩
    simpa [X_0, v] using ((hasDerivAt_id τ).smul_const (gravityUnitVec 2)).const_add x
  have hX_smooth : ContDiff ℝ 1 (Function.uncurry X_0) :=
    contDiff_snd.add (contDiff_fst.smul contDiff_const)
  have hmp : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1,
      MeasurePreserving (X_0 τ) volume volume ∧ MeasurableEmbedding (X_0 τ) := fun τ _ ↦
    ⟨measurePreserving_add_right volume (τ • gravityUnitVec 2),
      (Homeomorph.addRight (τ • gravityUnitVec 2)).measurableEmbedding⟩
  have hstrip : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, ∀ x,
      (X_0 τ x) 1 ∈ Set.Icc (0 : ℝ) 3 ↔ x 1 ∈ Set.Icc (0 : ℝ) 3 := fun τ _ x ↦ by
    simp [X_0, gravityUnitVec_apply]
  have hv_bdd : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, ∀ z, z 1 ∈ Set.Icc (0 : ℝ) 3 → |v τ z 0| ≤ 1 :=
    fun _ _ _ _ ↦ by simp [v, gravityUnitVec_apply]
  have hfront_j : ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 3),
      c 0 (planarPt 0 y) ∉ frontier (dualContinuumIntervals 0) := by
    have hnull : volume.restrict (Set.Icc (0 : ℝ) 3) {3} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 3)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Icc, compl_mem_ae_iff.mpr hnull] with y hy_mem hy3
    have hlt3 : y < 3 := lt_of_le_of_ne hy_mem.2 hy3
    have hin : c 0 (planarPt 0 y) ∈ interior (dualContinuumIntervals 0) := by
      rw [dualContinuumIntervals_zero]
      refine mem_interior.mpr ⟨Set.Ioo (1 / 2) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, ?_⟩
      dsimp only [c]
      simp only [planarPt_zero, planarPt_one, Set.mem_Ioo]
      exact ⟨by linarith, by linarith [hy_mem.1]⟩
    exact fun hf ↦ hf.2 hin
  have hfront_next : ∀ᵐ y ∂volume.restrict (Set.Icc (0 : ℝ) 3),
      c 0 (planarPt (9 / 10) y) ∉ frontier (dualContinuumIntervals 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy_mem
    intro hf
    have hcl : c 0 (planarPt (9 / 10) y) ∈ Set.Icc (1 / 2) 1 := by
      have h := hf.1
      rwa [dualContinuumIntervals_zero, isClosed_Icc.closure_eq] at h
    dsimp only [c] at hcl
    simp only [planarPt_zero, planarPt_one, Set.mem_Icc] at hcl
    linarith [hcl.1, hy_mem.1]
  have hmain := hasDerivAt_setIntegral_evolvingContinuumSet_planarRect hI_meas 0
    (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (0 : ℝ) ≤ 3)
    (convex_Ioo (-1) 1) (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1))
    hc_smooth hadv hflow hX_smooth hmp hstrip zero_le_one hv_bdd hfront_j hfront_next
  refine hmain.congr_deriv ?_
  have hr_int : (∫ y in (0 : ℝ)..3,
      c 0 (planarPt (9 / 10) y) * continuumIndicator dualContinuumIntervals 0
        (c 0 (planarPt (9 / 10) y)) * v 0 (planarPt (9 / 10) y) 0) = 0 := by
    have hcongr : (∫ y in (0 : ℝ)..3,
        c 0 (planarPt (9 / 10) y) * continuumIndicator dualContinuumIntervals 0
          (c 0 (planarPt (9 / 10) y)) * v 0 (planarPt (9 / 10) y) 0) =
        ∫ _y in (0 : ℝ)..3, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy_u ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy_u
      rw [continuumIndicator_notMem]
      · ring
      · rw [dualContinuumIntervals_zero, Set.mem_Icc]
        dsimp only [c]
        simp only [planarPt_zero, planarPt_one, not_and_or, not_le]
        left; linarith [hy_u.1]
    rw [hcongr, intervalIntegral.integral_zero]
  have hl_int : (∫ y in (0 : ℝ)..3,
      c 0 (planarPt 0 y) * continuumIndicator dualContinuumIntervals 0
        (c 0 (planarPt 0 y)) * v 0 (planarPt 0 y) 0) = 15 / 8 := by
    have hcongr : (∫ y in (0 : ℝ)..3,
        c 0 (planarPt 0 y) * continuumIndicator dualContinuumIntervals 0
          (c 0 (planarPt 0 y)) * v 0 (planarPt 0 y) 0) =
        ∫ y in (0 : ℝ)..3, (3 / 4 - y / 12) := by
      refine intervalIntegral.integral_congr fun y hy_u ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy_u
      have hmem : c 0 (planarPt 0 y) ∈ dualContinuumIntervals 0 := by
        rw [dualContinuumIntervals_zero, Set.mem_Icc]
        dsimp only [c]
        simp only [planarPt_zero, planarPt_one]
        exact ⟨by linarith [hy_u.2], by linarith [hy_u.1]⟩
      rw [continuumIndicator_mem hmem]
      dsimp only [c, v]
      simp only [planarPt_zero, planarPt_one, gravityUnitVec_apply, ↓reduceIte]
      ring
    rw [hcongr]
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 3,
        HasDerivAt (fun s : ℝ ↦ 3 / 4 * s - s ^ 2 / 24) (3 / 4 - y / 12) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 / 4 * s) (3 / 4) y :=
        ((hasDerivAt_id y).const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 24) (y / 12) y :=
        ((hasDerivAt_pow 2 y).div_const 24).congr_deriv (by ring)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_id.div_const 12)).intervalIntegrable 0 3)]
    norm_num
  rw [hr_int, hl_int]
  norm_num

end CharacteristicFlowDerivation

end Papers.arxiv_2511_11874

end
