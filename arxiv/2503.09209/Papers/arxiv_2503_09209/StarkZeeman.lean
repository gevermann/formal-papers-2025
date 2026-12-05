module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.StarkZeemanGeometry

import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Planar Stark-Zeeman Equations and Variational Principle

This module formalizes the dynamical and variational equivalence of Section 2 of Urs Frauenfelder,
*Periodic orbits in time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under
standard Lean axioms.

It introduces the twisted Hamiltonian vector field $X_{H_t}^\sigma$, proves its characterization
$dH_t = \omega_\sigma(\cdot, X_{H_t}^\sigma)$ and uniqueness via nondegeneracy of
$\omega_\sigma$, establishes the three-way equivalence between Hamiltonian periodic orbits, the
first-order Stark-Zeeman ODE system, and the second-order Lorentz-Coulomb ODE, defines the
Lagrangian action functional $\mathfrak{F}$ on $\mathfrak{LQ}$, proves its first-variation
formula and critical-point equivalence, and verifies all hypotheses on a period-`1` circular
Kepler orbit.

## Main declarations

* `Papers.arxiv_2503_09209.twistedHamiltonianVecField`: twisted Hamiltonian vector field
  $X_{H_t}^\sigma$.
* `Papers.arxiv_2503_09209.fderiv_starkZeemanHamiltonian_eq_twistedSymplectic`,
  `Papers.arxiv_2503_09209.eq_twistedHamiltonianVecField_iff`: symplectic characterization and
  uniqueness.
* `Papers.arxiv_2503_09209.IsHamiltonianPeriodicOrbit`,
  `Papers.arxiv_2503_09209.SatisfiesFirstOrderStarkZeeman`,
  `Papers.arxiv_2503_09209.IsStarkZeemanPeriodicOrbit`: Hamiltonian, first-order, and
  second-order periodic orbits, and their equivalences.
* `Papers.arxiv_2503_09209.starkZeemanAction`,
  `Papers.arxiv_2503_09209.IsCriticalPointStarkZeemanAction`,
  `Papers.arxiv_2503_09209.hasDerivAt_starkZeemanAction`,
  `Papers.arxiv_2503_09209.isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit`:
  action functional, first variation, and variational equivalence.
* `Papers.arxiv_2503_09209.keplerPeriodicOrbit`,
  `Papers.arxiv_2503_09209.isCriticalPoint_and_periodicOrbit_kepler`: concrete non-vacuity
  benchmark on a circular Kepler orbit.

## Source correspondence

* Section 2 (`\label{stark}`, eqs. `\label{ham}`, lines 110–155):
  `twistedHamiltonianVecField`, `fderiv_starkZeemanHamiltonian_eq_twistedSymplectic`,
  `eq_twistedHamiltonianVecField_iff`, `IsHamiltonianPeriodicOrbit`,
  `SatisfiesFirstOrderStarkZeeman`, `IsStarkZeemanPeriodicOrbit`,
  `isHamiltonianPeriodicOrbit_pair_iff`, `satisfiesFirstOrderStarkZeeman_iff_secondOrder`,
  `starkZeemanAction`, `IsCriticalPointStarkZeemanAction`, `hasDerivAt_starkZeemanAction`, and
  `isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit`.

## Formalization Notes

* Section 2 writes $-\int_{S^1} q^* A$ in the action functional $\mathfrak{F}(q)$ and
  differentiates it as $-\int_0^1 dA(q)(\dot{q}, \xi)\,dt$. By integration by parts on $S^1$,
  $\frac{d}{ds}\big|_{s=0} \int_0^1 A(q + s\xi)(\dot{q} + s\dot{\xi})\,dt =
  \int_0^1 dA(q)(\xi, \dot{q})\,dt = -\int_0^1 dA(q)(\dot{q}, \xi)\,dt =
  -\langle B i \dot{q}, \xi \rangle$, so matching the second-order Lorentz-Coulomb equation
  $\ddot{q} = -B(q) i \dot{q} - \nabla V_t(q)$ requires $+\int_{S^1} q^* A$ in
  `starkZeemanAction`.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

/-- The magnetically twisted Hamiltonian vector field
$X_{H_t}^\sigma(q, p) = (p,\; -B(q)\,i\,p - \nabla V_t(q))$ on $T^*\mathfrak{Q}$. -/
noncomputable def twistedHamiltonianVecField (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (t : UnitAddCircle) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.2, -(B x.1 : ℂ) * I * x.2 - complexGrad (starkZeemanPotential E t) x.1)

/-- Defining formula for `twistedHamiltonianVecField`. -/
theorem twistedHamiltonianVecField_def (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (t : UnitAddCircle) (x : ℂ × ℂ) :
    twistedHamiltonianVecField B E t x =
      (x.2, -(B x.1 : ℂ) * I * x.2 - complexGrad (starkZeemanPotential E t) x.1) := rfl

@[simp, grind =]
theorem twistedHamiltonianVecField_fst (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (t : UnitAddCircle) (x : ℂ × ℂ) :
    (twistedHamiltonianVecField B E t x).1 = x.2 := rfl

@[simp, grind =]
theorem twistedHamiltonianVecField_snd (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (t : UnitAddCircle) (x : ℂ × ℂ) :
    (twistedHamiltonianVecField B E t x).2 =
      -(B x.1 : ℂ) * I * x.2 - complexGrad (starkZeemanPotential E t) x.1 := rfl

private lemma hasFDerivAt_starkZeemanHamiltonian {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (t : UnitAddCircle) {x : ℂ × ℂ} (hx : x.1 ∈ puncturedDomain Q₀) :
    HasFDerivAt (starkZeemanHamiltonian E t)
      ((innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) +
        (fderiv ℝ (starkZeemanPotential E t) x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) x := by
  have hdE : DifferentiableAt ℝ (electricPotentialAt E t) x.1 :=
    ((hE.contDiffOn_at hQ₀ t).contDiffAt (hQ₀.mem_nhds hx.1)).differentiableAt (by simp)
  have hdV : DifferentiableAt ℝ (starkZeemanPotential E t) x.1 := by
    have heq : starkZeemanPotential E t = electricPotentialAt E t + fun z : ℂ ↦ -‖z‖⁻¹ := by
      ext z; simp [sub_eq_add_neg]
    rw [heq]; exact hdE.add (hasFDerivAt_inv_norm hx.2).neg.differentiableAt
  have hkin : HasFDerivAt (fun y : ℂ × ℂ ↦ ‖y.2‖ ^ 2 / 2)
      ((innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x := by
    have hns : HasFDerivAt (fun y : ℂ × ℂ ↦ ‖y.2‖ ^ 2)
        ((2 • innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
      (hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.comp x
        (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
    have hdiv := hns.const_mul (2⁻¹ : ℝ)
    have hfun : (fun y : ℂ × ℂ ↦ 2⁻¹ * ‖y.2‖ ^ 2) = fun y : ℂ × ℂ ↦ ‖y.2‖ ^ 2 / 2 := by
      ext y; ring
    rw [hfun] at hdiv
    refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, Nat.cast_ofNat, nsmul_eq_mul]
    ring
  exact hkin.add (hdV.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt)

/-- **Symplectic characterization of the twisted Hamiltonian vector field**:
$dH_t(x)(w) = \omega_\sigma(w, X_{H_t}^\sigma(x))$ for every $x = (q, p) \in T^*\mathfrak{Q}$ and
every tangent vector $w \in T_x(T^*\mathfrak{Q})$. -/
theorem fderiv_starkZeemanHamiltonian_eq_twistedSymplectic {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (t : UnitAddCircle) {x : ℂ × ℂ} (hx : x.1 ∈ puncturedDomain Q₀) (w : ℂ × ℂ) :
    fderiv ℝ (starkZeemanHamiltonian E t) x w =
      twistedSymplecticTwoForm B x ![w, twistedHamiltonianVecField B E t x] := by
  rw [(hasFDerivAt_starkZeemanHamiltonian hQ₀ hE t hx).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, Complex.inner,
    ← re_conjComplexGrad_mul (starkZeemanPotential E t) x.1 w.1, conjComplexGrad_def]
  simp only [twistedSymplecticTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    twistedHamiltonianVecField_fst, twistedHamiltonianVecField_snd, sub_re, sub_im, neg_mul,
    neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
  ring

/-- Nondegeneracy of the twisted symplectic two-form $\omega_\sigma$: if
$\omega_\sigma(w, v) = 0$ for all $w \in \mathbb{C} \times \mathbb{C}$, then $v = 0$. -/
theorem eq_zero_of_forall_twistedSymplecticTwoForm_eq_zero (B : ℂ → ℝ) (x v : ℂ × ℂ)
    (h : ∀ w : ℂ × ℂ, twistedSymplecticTwoForm B x ![w, v] = 0) : v = 0 := by
  have h1 := h (0, 1)
  have h2 := h (0, I)
  have hv1 : v.1 = 0 := by
    apply Complex.ext <;> simp only [zero_re, zero_im]
    · simp only [twistedSymplecticTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_re, zero_im, one_re, one_im] at h1
      linarith
    · simp only [twistedSymplecticTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_re, zero_im, I_re, I_im] at h2
      linarith
  have h3 := h (1, 0)
  have h4 := h (I, 0)
  have hv2 : v.2 = 0 := by
    apply Complex.ext <;> simp only [zero_re, zero_im]
    · simp only [twistedSymplecticTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hv1, zero_re, zero_im, one_re, one_im] at h3
      linarith
    · simp only [twistedSymplecticTwoForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hv1, zero_re, zero_im, I_re, I_im] at h4
      linarith
  exact Prod.ext hv1 hv2

/-- Uniqueness of the vector field satisfying $\omega_\sigma(\cdot, X) = dH_t$:
`X = twistedHamiltonianVecField B E t x` iff `∀ w, dH_t(x)(w) = ω_σ(w, X)`. -/
theorem eq_twistedHamiltonianVecField_iff {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (t : UnitAddCircle) {x : ℂ × ℂ} (hx : x.1 ∈ puncturedDomain Q₀) (X : ℂ × ℂ) :
    X = twistedHamiltonianVecField B E t x ↔
      ∀ w : ℂ × ℂ, fderiv ℝ (starkZeemanHamiltonian E t) x w =
        twistedSymplecticTwoForm B x ![w, X] := by
  refine ⟨fun hX w ↦ hX ▸ fderiv_starkZeemanHamiltonian_eq_twistedSymplectic hQ₀ B hE t hx w,
    fun hX ↦ ?_⟩
  have hdiff : ∀ w : ℂ × ℂ,
      twistedSymplecticTwoForm B x ![w, X - twistedHamiltonianVecField B E t x] = 0 := by
    intro w
    have hlin : ![w, X - twistedHamiltonianVecField B E t x] =
        update ![w, 0] 1 (X - twistedHamiltonianVecField B E t x) :=
      funext fun i ↦ by fin_cases i <;> rfl
    have hsub := (twistedSymplecticTwoForm B x).map_update_sub ![w, 0] 1 X
      (twistedHamiltonianVecField B E t x)
    have u1 : update ![w, (0 : ℂ × ℂ)] 1 X = ![w, X] := funext fun i ↦ by fin_cases i <;> rfl
    have u2 : update ![w, (0 : ℂ × ℂ)] 1 (twistedHamiltonianVecField B E t x) =
        ![w, twistedHamiltonianVecField B E t x] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hlin, hsub, u1, u2, ← hX w,
      fderiv_starkZeemanHamiltonian_eq_twistedSymplectic hQ₀ B hE t hx w, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_forall_twistedSymplecticTwoForm_eq_zero B x _ hdiff)

/-- Smooth `1`-periodic cotangent curves $(q, p) : S^1 \to T^*\mathfrak{Q}$ satisfying the
Hamiltonian ODE $\dot{x}(t) = X_{H_t}^\sigma(x(t))$. -/
def IsHamiltonianPeriodicOrbit (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (x : UnitAddCircle → ℂ × ℂ) : Prop :=
  ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ x ∧
    (∀ t : UnitAddCircle, (x t).1 ∈ puncturedDomain Q₀) ∧
    ∀ t : ℝ, deriv (fun s : ℝ ↦ x s) t = twistedHamiltonianVecField B E t (x t)

/-- Defining formula for `IsHamiltonianPeriodicOrbit`. -/
theorem isHamiltonianPeriodicOrbit_def (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (x : UnitAddCircle → ℂ × ℂ) :
    IsHamiltonianPeriodicOrbit Q₀ B E x =
      (ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ x ∧
        (∀ t : UnitAddCircle, (x t).1 ∈ puncturedDomain Q₀) ∧
        ∀ t : ℝ, deriv (fun s : ℝ ↦ x s) t = twistedHamiltonianVecField B E t (x t)) := rfl

/-- First-order Stark-Zeeman ODE system:
$\dot{q} = p$ and $\dot{p} = -B(q)\,i\,p - \nabla V_t(q)$. -/
def SatisfiesFirstOrderStarkZeeman (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : FreeLoop (puncturedDomain Q₀)) (p : FreeLoop (univ : Set ℂ)) : Prop :=
  ∀ t : UnitAddCircle,
    loopDeriv q t = p t ∧
      loopDeriv p t = -(B (q t) : ℂ) * I * p t - complexGrad (starkZeemanPotential E t) (q t)

/-- Defining formula for `SatisfiesFirstOrderStarkZeeman`. -/
theorem satisfiesFirstOrderStarkZeeman_def (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : FreeLoop (puncturedDomain Q₀)) (p : FreeLoop (univ : Set ℂ)) :
    SatisfiesFirstOrderStarkZeeman Q₀ B E q p =
      ∀ t : UnitAddCircle,
        loopDeriv q t = p t ∧
          loopDeriv p t =
            -(B (q t) : ℂ) * I * p t - complexGrad (starkZeemanPotential E t) (q t) := rfl

/-- Second-order Stark-Zeeman periodic orbit equation:
$\ddot{q}(t) = -B(q(t))\,i\,\dot{q}(t) - \nabla V_t(q(t))$ for all $t \in S^1$. -/
def IsStarkZeemanPeriodicOrbit (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : FreeLoop (puncturedDomain Q₀)) : Prop :=
  ∀ t : UnitAddCircle,
    loopSecondDeriv q t =
      -(B (q t) : ℂ) * I * loopDeriv q t - complexGrad (starkZeemanPotential E t) (q t)

/-- Defining formula for `IsStarkZeemanPeriodicOrbit`. -/
theorem isStarkZeemanPeriodicOrbit_def (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : FreeLoop (puncturedDomain Q₀)) :
    IsStarkZeemanPeriodicOrbit Q₀ B E q =
      ∀ t : UnitAddCircle,
        loopSecondDeriv q t =
          -(B (q t) : ℂ) * I * loopDeriv q t - complexGrad (starkZeemanPotential E t) (q t) := rfl

/-- Explicit Coulomb + electric form of the second-order Stark-Zeeman equation:
$\ddot{q}(t) = -B(q(t))\,i\,\dot{q}(t) - \frac{q(t)}{|q(t)|^3} - \nabla E_t(q(t))$. -/
theorem isStarkZeemanPeriodicOrbit_iff_coulomb {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (q : FreeLoop (puncturedDomain Q₀)) :
    IsStarkZeemanPeriodicOrbit Q₀ B E q ↔
      ∀ t : UnitAddCircle,
        loopSecondDeriv q t =
          -(B (q t) : ℂ) * I * loopDeriv q t - q t / (‖q t‖ : ℂ) ^ 3 -
            complexGrad (electricPotentialAt E t) (q t) := by
  rw [isStarkZeemanPeriodicOrbit_def]
  refine forall_congr' fun t ↦ ?_
  rw [complexGrad_starkZeemanPotential hQ₀ hE t (q.apply_mem t)]
  constructor <;> intro h <;> rw [h] <;> ring

/-- Equivalence between `IsHamiltonianPeriodicOrbit` and first-order Stark-Zeeman solutions for
$x(t) = (q(t), p(t))$. -/
theorem isHamiltonianPeriodicOrbit_pair_iff (Q₀ : Set ℂ) (B : ℂ → ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : FreeLoop (puncturedDomain Q₀))
    (p : FreeLoop (univ : Set ℂ)) :
    IsHamiltonianPeriodicOrbit Q₀ B E (fun t ↦ (q t, p t)) ↔
      SatisfiesFirstOrderStarkZeeman Q₀ B E q p := by
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun t ↦ (q t, p t)) :=
    q.contMDiff_toFun.prodMk_space p.contMDiff_toFun
  have hmem : ∀ t : UnitAddCircle, (q t, p t).1 ∈ puncturedDomain Q₀ := q.apply_mem
  have hderiv : ∀ t : ℝ,
      deriv (fun s : ℝ ↦ (q s, p s)) t = (deriv q.periodicLift t, deriv p.periodicLift t) := by
    intro t
    have h1 : HasDerivAt q.periodicLift (deriv q.periodicLift t) t :=
      (q.contDiff_periodicLift.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt p.periodicLift (deriv p.periodicLift t) t :=
      (p.contDiff_periodicLift.differentiable (by simp) t).hasDerivAt
    have hprod := (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
    simpa using hprod.deriv
  rw [isHamiltonianPeriodicOrbit_def, satisfiesFirstOrderStarkZeeman_def]
  constructor
  · rintro ⟨_, _, hode⟩ t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hs := hode s
    rw [hderiv s, Prod.mk.injEq] at hs
    simpa [loopDeriv_coe, twistedHamiltonianVecField_def] using hs
  · intro h1
    refine ⟨hsm, hmem, fun s ↦ ?_⟩
    obtain ⟨hq, hp⟩ := h1 s
    rw [hderiv s]
    exact Prod.ext (by simpa [loopDeriv_coe] using hq) (by simpa [loopDeriv_coe] using hp)

/-- Equivalence between the first-order Stark-Zeeman system and the second-order Stark-Zeeman
periodic orbit equation together with $p = \dot{q}$. -/
theorem satisfiesFirstOrderStarkZeeman_iff_secondOrder (Q₀ : Set ℂ) (B : ℂ → ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : FreeLoop (puncturedDomain Q₀))
    (p : FreeLoop (univ : Set ℂ)) :
    SatisfiesFirstOrderStarkZeeman Q₀ B E q p ↔
      p = loopDeriv q ∧ IsStarkZeemanPeriodicOrbit Q₀ B E q := by
  rw [satisfiesFirstOrderStarkZeeman_def, isStarkZeemanPeriodicOrbit_def]
  constructor
  · intro h
    have hp : p = loopDeriv q := by ext t; exact (h t).1.symm
    refine ⟨hp, fun t ↦ ?_⟩
    have h2 := (h t).2
    rw [hp, ← loopSecondDeriv_def] at h2
    exact h2
  · rintro ⟨rfl, h2⟩ t
    exact ⟨rfl, h2 t⟩

/-- The Lagrangian action functional $\mathfrak{F} : \mathfrak{LQ} \to \mathbb{R}$ for planar
Stark-Zeeman systems (with the $+\int_{S^1} q^*A$ sign matching the Lorentz-Coulomb Euler-Lagrange
equation):
$$\mathfrak{F}(q) =
  \int_0^1 \left(\frac{1}{2}|\dot{q}(t)|^2 + \frac{1}{|q(t)|} - E_t(q(t))\right) dt
  + \int_0^1 A_{q(t)}(\dot{q}(t))\,dt.$$ -/
noncomputable def starkZeemanAction (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1,
    (‖deriv (fun s : ℝ ↦ q s) t‖ ^ 2 / 2 + ‖q t‖⁻¹ - E (q t) t)) +
    ∫ t in (0 : ℝ)..1, A (q t) ![deriv (fun s : ℝ ↦ q s) t]

/-- Defining formula for `starkZeemanAction`. -/
theorem starkZeemanAction_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) :
    starkZeemanAction A E q =
      (∫ t in (0 : ℝ)..1,
        (‖deriv (fun s : ℝ ↦ q s) t‖ ^ 2 / 2 + ‖q t‖⁻¹ - E (q t) t)) +
        ∫ t in (0 : ℝ)..1, A (q t) ![deriv (fun s : ℝ ↦ q s) t] := rfl

/-- In terms of `starkZeemanPotential`, $\frac{1}{|q|} - E_t(q) = -V_t(q)$. -/
theorem starkZeemanAction_eq_sub_potential (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) :
    starkZeemanAction A E q =
      (∫ t in (0 : ℝ)..1,
        (‖deriv (fun s : ℝ ↦ q s) t‖ ^ 2 / 2 - starkZeemanPotential E t (q t))) +
        ∫ t in (0 : ℝ)..1, A (q t) ![deriv (fun s : ℝ ↦ q s) t] := by
  simp only [starkZeemanAction_def, starkZeemanPotential_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Openness of the free loop domain $\mathfrak{LQ}$ along every smooth variation
$\xi \in \mathfrak{L}\mathbb{C}$: for $q \in \mathfrak{LQ}$ and $\xi \in \mathfrak{L}\mathbb{C}$,
there exists $\varepsilon > 0$ such that $q(t) + s\xi(t) \in \mathfrak{Q}$ for all
$|s| < \varepsilon$ and all $t \in S^1$. -/
theorem exists_pos_forall_variation_mem {U : Set ℂ} (hU : IsOpen U) (q : FreeLoop U)
    (ξ : FreeLoop (univ : Set ℂ)) :
    ∃ ε > (0 : ℝ), ∀ s : ℝ, |s| < ε → ∀ t : UnitAddCircle, q t + (s : ℂ) * ξ t ∈ U := by
  let S : Set (ℝ × UnitAddCircle) := {p | q p.2 + (p.1 : ℂ) * ξ p.2 ∈ U}
  have hS_open : IsOpen S :=
    hU.preimage ((q.continuous.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (ξ.continuous.comp continuous_snd)))
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set UnitAddCircle) ⊆ S := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    simp [S]
  obtain ⟨V, W, hV_open, _, h0V, hYW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS_open hsub
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (mem_singleton 0))
  refine ⟨ε, hε_pos, fun s hs t ↦ ?_⟩
  have hmemS : (s, t) ∈ S := hVW ⟨hball (by simpa [Real.dist_eq] using hs), hYW (mem_univ t)⟩
  exact hmemS

/-- Critical points of the Stark-Zeeman action functional $\mathfrak{F}$ on $\mathfrak{LQ}$:
the directional derivative $\left.\frac{d}{ds}\right|_{s=0} \mathfrak{F}(q + s\xi)$ vanishes for
every smooth loop variation $\xi \in \mathfrak{L}\mathbb{C}$. -/
def IsCriticalPointStarkZeemanAction {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : FreeLoop (puncturedDomain Q₀)) : Prop :=
  ∀ ξ : FreeLoop (univ : Set ℂ),
    HasDerivAt (fun s : ℝ ↦ starkZeemanAction A E (fun t ↦ q t + (s : ℂ) * ξ t)) 0 0

/-- Defining formula for `IsCriticalPointStarkZeemanAction`. -/
theorem isCriticalPointStarkZeemanAction_def {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : FreeLoop (puncturedDomain Q₀)) :
    IsCriticalPointStarkZeemanAction A E q =
      ∀ ξ : FreeLoop (univ : Set ℂ),
        HasDerivAt (fun s : ℝ ↦ starkZeemanAction A E (fun t ↦ q t + (s : ℂ) * ξ t)) 0 0 := rfl

private lemma deriv_perturbed_loop {U : Set ℂ} (q : FreeLoop U) (ξ : FreeLoop (univ : Set ℂ))
    (s t : ℝ) :
    deriv (fun τ : ℝ ↦ q τ + (s : ℂ) * ξ τ) t =
      deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t := by
  have h1 : HasDerivAt q.periodicLift (deriv q.periodicLift t) t :=
    (q.contDiff_periodicLift.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt ξ.periodicLift (deriv ξ.periodicLift t) t :=
    (ξ.contDiff_periodicLift.differentiable (by simp) t).hasDerivAt
  exact (h1.add (h2.const_mul (s : ℂ))).deriv

private lemma continuous_oneForm_apply {X : Type*} [TopologicalSpace X]
    {f : X → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {v : X → ℂ} (hf : Continuous f) (hv : Continuous v) :
    Continuous fun x ↦ f x ![v x] := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ) (F := ℝ)).symm
  have hclm : Continuous fun x ↦ L (f x) := L.continuous.comp hf
  have heq : (fun x ↦ f x ![v x]) = fun x ↦ (L (f x)) (v x) := by
    ext x
    have hm : (![v x] : Fin 1 → ℂ) = fun _ ↦ v x := funext fun i ↦ by fin_cases i; rfl
    rw [hm]; rfl
  rw [heq]
  exact hclm.clm_apply hv

private lemma contDiffOn_oneForm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : X → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {v : X → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (hv : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (fun x ↦ f x ![v x]) S := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (𝕜 := ℝ) (E := ℂ) (F := ℝ)).symm
  have hclm : ContDiffOn ℝ ∞ (fun x ↦ L (f x)) S := L.contDiff.comp_contDiffOn hf
  have heq : (fun x ↦ f x ![v x]) = fun x ↦ (L (f x)) (v x) := by
    ext x
    have hm : (![v x] : Fin 1 → ℂ) = fun _ ↦ v x := funext fun i ↦ by fin_cases i; rfl
    rw [hm]; rfl
  rw [heq]
  exact hclm.clm_apply hv

private lemma continuousOn_extDeriv_oneForm {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A Q₀) :
    ContinuousOn (extDeriv A) Q₀ := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ A) Q₀ := hA.fderiv_of_isOpen hQ₀ (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℂ ℝ
    (n := 1)).continuous.comp_continuousOn hfd.continuousOn

private lemma continuous_B_comp_loop {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    (q : FreeLoop (puncturedDomain Q₀)) :
    Continuous fun t : ℝ ↦ B (q t) := by
  have hB_eq : ∀ z ∈ Q₀, B z = (extDeriv A z) ![1, I] := fun z hz ↦ by rw [hdA z hz]; simp
  have hext_c := (continuousOn_extDeriv_oneForm hQ₀ hA).comp_continuous
    q.contDiff_periodicLift.continuous (fun t ↦ (q.periodicLift_mem t).1)
  let ev : (ℂ [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ ℂ ℝ ![(1 : ℂ), I]
  have heval_c : Continuous fun t : ℝ ↦ (extDeriv A (q t)) ![1, I] := ev.continuous.comp hext_c
  have heq_t : (fun t : ℝ ↦ B (q t)) = fun t : ℝ ↦ (extDeriv A (q t)) ![1, I] :=
    funext fun t ↦ hB_eq (q t) (q.apply_mem t).1
  rwa [heq_t]

private lemma continuous_complexGrad_potential_comp_loop {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (q : FreeLoop (puncturedDomain Q₀)) :
    Continuous fun t : ℝ ↦ complexGrad (starkZeemanPotential E t) (q t) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have hpt_cont : Continuous fun t : ℝ ↦
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q.periodicLift t, t) :=
    hfd_cd.continuousOn.comp_continuous (q.contDiff_periodicLift.continuous.prodMk continuous_id)
      fun t ↦ ⟨(q.periodicLift_mem t).1, trivial⟩
  have hpart (v : ℂ) : (fun t : ℝ ↦ fderiv ℝ (electricPotentialAt E t) (q t) v) =
      fun t : ℝ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q.periodicLift t, t) (v, 0) := by
    ext t
    have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q.periodicLift t, t) :=
      (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds
        ⟨(q.periodicLift_mem t).1, trivial⟩)).differentiableAt (by simp)
    have hinj : HasFDerivAt (fun z : ℂ ↦ (z, t))
        (ContinuousLinearMap.inl ℝ ℂ ℝ) (q.periodicLift t) :=
      (hasFDerivAt_id (q.periodicLift t)).prodMk (hasFDerivAt_const t (q.periodicLift t))
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
      (hd_pair.hasFDerivAt.comp (q.periodicLift t) hinj).fderiv
  have hc1 : Continuous fun t : ℝ ↦ fderiv ℝ (electricPotentialAt E t) (q t) 1 := by
    rw [hpart 1]; exact hpt_cont.clm_apply continuous_const
  have hcI : Continuous fun t : ℝ ↦ fderiv ℝ (electricPotentialAt E t) (q t) I := by
    rw [hpart I]; exact hpt_cont.clm_apply continuous_const
  have hgradE_cont : Continuous fun t : ℝ ↦ complexGrad (electricPotentialAt E t) (q t) :=
    (Complex.continuous_ofReal.comp hc1).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hcI))
  have hcoul_cont : Continuous fun t : ℝ ↦ q.periodicLift t / (‖q.periodicLift t‖ : ℂ) ^ 3 :=
    q.contDiff_periodicLift.continuous.div
      ((Complex.continuous_ofReal.comp q.contDiff_periodicLift.continuous.norm).pow 3)
      fun t ↦ pow_ne_zero 3 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (q.periodicLift_mem t).2))
  have heq_grad : (fun t : ℝ ↦ complexGrad (starkZeemanPotential E t) (q t)) =
      fun t : ℝ ↦ q.periodicLift t / (‖q.periodicLift t‖ : ℂ) ^ 3 +
        complexGrad (electricPotentialAt E t) (q t) :=
    funext fun t ↦ complexGrad_starkZeemanPotential hQ₀ hE t (q.apply_mem t)
  rw [heq_grad]
  exact hcoul_cont.add hgradE_cont

private lemma oneForm_variation_ibp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    (q : FreeLoop (puncturedDomain Q₀)) (ξ : FreeLoop (univ : Set ℂ)) :
    (∫ t in (0 : ℝ)..1,
      ((fderiv ℝ A (q t) (ξ t)) ![loopDeriv q t] + A (q t) ![loopDeriv ξ t])) =
      -∫ t in (0 : ℝ)..1, (((B (q t) : ℂ) * I * loopDeriv q t) * conj (ξ t)).re := by
  let qL := q.periodicLift
  let ξL := ξ.periodicLift
  have hqQ₀ : ∀ t : ℝ, qL t ∈ Q₀ := fun t ↦ (q.periodicLift_mem t).1
  have hAq_diff : ∀ t : ℝ, DifferentiableAt ℝ A (qL t) := fun t ↦
    (hA.contDiffAt (hQ₀.mem_nhds (hqQ₀ t))).differentiableAt (by simp)
  let g : ℝ → ℝ := fun t ↦ A (qL t) ![ξL t]
  have hg_per : Periodic g 1 := fun t ↦ by
    change A (q.periodicLift (t + 1)) ![ξ.periodicLift (t + 1)] =
      A (q.periodicLift t) ![ξ.periodicLift t]
    rw [q.periodic_periodicLift t, ξ.periodic_periodicLift t]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((fderiv ℝ A (qL t) (deriv qL t)) ![ξL t] + A (qL t) ![deriv ξL t]) t := by
    intro t
    have hComp : HasFDerivAt (A ∘ qL)
        ((fderiv ℝ A (qL t)).comp (fderiv ℝ qL t)) t :=
      (hAq_diff t).hasFDerivAt.comp t
        (q.contDiff_periodicLift.differentiable (by simp) t).hasFDerivAt
    have hVec : ∀ i : Fin 1, HasFDerivAt (fun τ : ℝ ↦ (![ξL τ] : Fin 1 → ℂ) i)
        (fderiv ℝ ξL t) t := fun i ↦ by
      fin_cases i
      exact (ξ.contDiff_periodicLift.differentiable (by simp) t).hasFDerivAt
    have hEval := hComp.continuousAlternatingMap_apply hVec
    have heq_g : (fun τ : ℝ ↦ (A ∘ qL) τ fun i ↦ (![ξL τ] : Fin 1 → ℂ) i) = g :=
      funext fun τ ↦ congrArg (A (qL τ)) (funext fun i ↦ by fin_cases i; rfl)
    rw [heq_g] at hEval
    refine hEval.hasDerivAt.congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
      ContinuousAlternatingMap.toContinuousLinearMap_apply, Fin.sum_univ_one, Function.comp_apply]
    have h0 : (fun x : Fin 1 ↦ (![ξL t] : Fin 1 → ℂ) x) = ![ξL t] :=
      funext fun i ↦ by fin_cases i; rfl
    have hu : update (fun x : Fin 1 ↦ (![ξL t] : Fin 1 → ℂ) x) 0 ((fderiv ℝ ξL t) 1) =
        ![deriv ξL t] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hu, h0]
    rfl
  have hA_cont : Continuous fun t : ℝ ↦ A (qL t) :=
    hA.continuousOn.comp_continuous q.contDiff_periodicLift.continuous hqQ₀
  have hfderivA_cont : Continuous fun t : ℝ ↦ fderiv ℝ A (qL t) := by
    have hcd : ContDiffOn ℝ 1 (fderiv ℝ A) Q₀ := hA.fderiv_of_isOpen hQ₀ (by simp)
    exact hcd.continuousOn.comp_continuous q.contDiff_periodicLift.continuous hqQ₀
  have hdq_cont : Continuous (deriv qL) := (loopDeriv q).contDiff_periodicLift.continuous
  have hdξ_cont : Continuous (deriv ξL) := (loopDeriv ξ).contDiff_periodicLift.continuous
  have hξ_cont : Continuous ξL := ξ.contDiff_periodicLift.continuous
  have hcont_g' : Continuous fun t : ℝ ↦
      (fderiv ℝ A (qL t) (deriv qL t)) ![ξL t] + A (qL t) ![deriv ξL t] :=
    (continuous_oneForm_apply (hfderivA_cont.clm_apply hdq_cont) hξ_cont).add
      (continuous_oneForm_apply hA_cont hdξ_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hg_deriv t) (hcont_g'.intervalIntegrable 0 1)
  have hg_bd : g 1 - g 0 = 0 := by
    have : g 1 = g 0 := by simpa using hg_per 0
    rw [this, sub_self]
  rw [hg_bd] at hftc
  have hdA_pt : ∀ t : ℝ,
      ((fderiv ℝ A (qL t) (ξL t)) ![deriv qL t] + A (qL t) ![deriv ξL t]) =
        ((fderiv ℝ A (qL t) (deriv qL t)) ![ξL t] + A (qL t) ![deriv ξL t]) -
          (((B (qL t) : ℂ) * I * deriv qL t) * conj (ξL t)).re := by
    intro t
    have hex := congrArg (fun η : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![deriv qL t, ξL t]) (hdA (qL t) (hqQ₀ t))
    rw [magneticTwoForm_eq_re_mul_conj, extDeriv_apply (hAq_diff t), Fin.sum_univ_two] at hex
    have hr0 : Fin.removeNth (0 : Fin 2) ![deriv qL t, ξL t] = ![ξL t] :=
      funext fun i ↦ by fin_cases i; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) ![deriv qL t, ξL t] = ![deriv qL t] :=
      funext fun i ↦ by fin_cases i; rfl
    have hf1 (w u : ℂ) : fderiv ℝ (fun z ↦ A z ![w]) (qL t) u = (fderiv ℝ A (qL t) u) ![w] := by
      have hvec_c : ∀ i : Fin 1, HasFDerivAt (fun _ : ℂ ↦ (![w] : Fin 1 → ℂ) i)
          (0 : ℂ →L[ℝ] ℂ) (qL t) := fun _ ↦ hasFDerivAt_const _ _
      have h := ((hAq_diff t).hasFDerivAt.continuousAlternatingMap_apply hvec_c).fderiv
      have heq_fn : (fun z : ℂ ↦ A z fun i ↦ (![w] : Fin 1 → ℂ) i) = fun z ↦ A z ![w] :=
        funext fun z ↦ congrArg (A z) (funext fun i ↦ by fin_cases i; rfl)
      rw [heq_fn] at h
      have happ := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L u) h
      have h0 : (fun i : Fin 1 ↦ (![w] : Fin 1 → ℂ) i) = ![w] :=
        funext fun i ↦ by fin_cases i; rfl
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
        ContinuousAlternatingMap.toContinuousLinearMap_apply, Fin.sum_univ_one,
        zero_apply, h0] at happ
      have hupd0 : (A (qL t)) (update ![w] 0 0) = 0 := (A (qL t)).map_coord_zero 0 (by simp)
      rw [hupd0, add_zero] at happ
      exact happ
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, hf1] at hex
    linarith
  have hcont_mag : Continuous fun t : ℝ ↦
      (((B (qL t) : ℂ) * I * deriv qL t) * conj (ξL t)).re :=
    Complex.continuous_re.comp
      ((((Complex.continuous_ofReal.comp (continuous_B_comp_loop hQ₀ hA hdA q)).mul
        continuous_const).mul hdq_cont).mul (Complex.continuous_conj.comp hξ_cont))
  have hint_eq : (∫ t in (0 : ℝ)..1,
      ((fderiv ℝ A (qL t) (ξL t)) ![deriv qL t] + A (qL t) ![deriv ξL t])) =
      (∫ t in (0 : ℝ)..1,
        ((fderiv ℝ A (qL t) (deriv qL t)) ![ξL t] + A (qL t) ![deriv ξL t])) -
      ∫ t in (0 : ℝ)..1, (((B (qL t) : ℂ) * I * deriv qL t) * conj (ξL t)).re := by
    rw [← intervalIntegral.integral_sub (hcont_g'.intervalIntegrable 0 1)
      (hcont_mag.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun t _ ↦ hdA_pt t
  simp only [qL, ξL, FreeLoop.periodicLift_apply, loopDeriv_coe] at hint_eq hftc ⊢
  linarith

private lemma hasDerivAt_affine_ray (a b : ℂ) :
    HasDerivAt (fun s : ℝ ↦ a + (s : ℂ) * b) b 0 := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * b) ((1 : ℂ) * b) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := 0)).congr_deriv (by simp)).mul_const b
  have hadd := (hasDerivAt_const (0 : ℝ) a).add h0
  have hfn : ((fun _ : ℝ ↦ a) + fun s : ℝ ↦ (s : ℂ) * b) = fun s : ℝ ↦ a + (s : ℂ) * b := rfl
  rw [hfn] at hadd
  exact hadd.congr_deriv (by simp)

/-- **First variation formula for the Stark-Zeeman action functional**:
for every $q \in \mathfrak{LQ}$ and every smooth variation $\xi \in \mathfrak{L}\mathbb{C}$,
$$\left.\frac{d}{ds}\right|_{s=0} \mathfrak{F}(q + s\xi) =
  -\left\langle \ddot{q} + B(q)\,i\,\dot{q} + \nabla V_t(q),\; \xi \right\rangle.$$ -/
theorem hasDerivAt_starkZeemanAction {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (q : FreeLoop (puncturedDomain Q₀)) (ξ : FreeLoop (univ : Set ℂ)) :
    HasDerivAt (fun s : ℝ ↦ starkZeemanAction A E (fun t ↦ q t + (s : ℂ) * ξ t))
      (-l2Inner (fun t ↦
          loopSecondDeriv q t + (B (q t) : ℂ) * I * loopDeriv q t +
            complexGrad (starkZeemanPotential E t) (q t))
        ξ.periodicLift) 0 := by
  obtain ⟨ε, hε_pos, hmem⟩ := exists_pos_forall_variation_mem (isOpen_puncturedDomain hQ₀) q ξ
  let U : Set ℝ := ball 0 ε
  have hU_open : IsOpen U := isOpen_ball
  have h0U : (0 : ℝ) ∈ U := mem_ball_self hε_pos
  have hmemU : ∀ s ∈ U, ∀ t : ℝ,
      q.periodicLift t + (s : ℂ) * ξ.periodicLift t ∈ puncturedDomain Q₀ := by
    intro s hs t
    exact hmem s (by simpa [U, Real.dist_eq] using hs) t
  let F₁ : ℝ → ℝ → ℝ := fun s t ↦
    ‖deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t‖ ^ 2 / 2 +
      ‖q.periodicLift t + (s : ℂ) * ξ.periodicLift t‖⁻¹ -
      E (q.periodicLift t + (s : ℂ) * ξ.periodicLift t) t
  let F₂ : ℝ → ℝ → ℝ := fun s t ↦
    A (q.periodicLift t + (s : ℂ) * ξ.periodicLift t)
      ![deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t]
  have hact_eq : (fun s : ℝ ↦ starkZeemanAction A E (fun t ↦ q t + (s : ℂ) * ξ t)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..1, F₁ s t) + ∫ t in (0 : ℝ)..1, F₂ s t := by
    filter_upwards [hU_open.mem_nhds h0U] with s _
    simp only [starkZeemanAction_def, F₁, F₂, deriv_perturbed_loop q ξ s,
      FreeLoop.periodicLift_apply]
  have hpos_sm : ContDiff ℝ ∞
      (fun p : ℝ × ℝ ↦ q.periodicLift p.2 + (p.1 : ℂ) * ξ.periodicLift p.2) :=
    (q.contDiff_periodicLift.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (ξ.contDiff_periodicLift.comp contDiff_snd))
  have hvel_sm : ContDiff ℝ ∞
      (fun p : ℝ × ℝ ↦ deriv q.periodicLift p.2 + (p.1 : ℂ) * deriv ξ.periodicLift p.2) :=
    ((loopDeriv q).contDiff_periodicLift.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        ((loopDeriv ξ).contDiff_periodicLift.comp contDiff_snd))
  have hF₁_sm : ContDiffOn ℝ 1 F₁.uncurry (U ×ˢ [[(0 : ℝ), 1]]) := by
    have hsub : ContDiffOn ℝ ∞ F₁.uncurry (U ×ˢ (univ : Set ℝ)) := by
      have hkin : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦
            ‖deriv q.periodicLift p.2 + (p.1 : ℂ) * deriv ξ.periodicLift p.2‖ ^ 2 / 2)
          (U ×ˢ univ) :=
        (((contDiff_norm_sq ℝ).comp hvel_sm).div_const 2).contDiffOn
      have hcoul : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ ‖q.periodicLift p.2 + (p.1 : ℂ) * ξ.periodicLift p.2‖⁻¹)
          (U ×ˢ univ) := by
        intro p hp
        have hnz : q.periodicLift p.2 + (p.1 : ℂ) * ξ.periodicLift p.2 ≠ 0 :=
          (hmemU p.1 hp.1 p.2).2
        exact (((contDiffAt_norm ℝ hnz).comp p hpos_sm.contDiffAt).inv
          (norm_ne_zero_iff.mpr hnz)).contDiffWithinAt
      have helec : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ E (q.periodicLift p.2 + (p.1 : ℂ) * ξ.periodicLift p.2) p.2)
          (U ×ˢ univ) := by
        have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
        exact hElift.comp (hpos_sm.prodMk contDiff_snd).contDiffOn
          fun p hp ↦ ⟨(hmemU p.1 hp.1 p.2).1, trivial⟩
      exact (hkin.add hcoul).sub helec
    exact (hsub.mono (prod_mono_right (subset_univ _))).of_le (by simp)
  have hF₂_sm : ContDiffOn ℝ 1 F₂.uncurry (U ×ˢ [[(0 : ℝ), 1]]) := by
    have hsub : ContDiffOn ℝ ∞ F₂.uncurry (U ×ˢ (univ : Set ℝ)) :=
      contDiffOn_oneForm_apply
        (hA.comp hpos_sm.contDiffOn fun p (hp : p ∈ U ×ˢ (univ : Set ℝ)) ↦ (hmemU p.1 hp.1 p.2).1)
        hvel_sm.contDiffOn
    exact (hsub.mono (prod_mono_right (subset_univ _))).of_le (by simp)
  have hdI₁ := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU_open.mem_nhds h0U) hF₁_sm).hasDerivAt
  have hdI₂ := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU_open.mem_nhds h0U) hF₂_sm).hasDerivAt
  have hdF₁_pt : ∀ t : ℝ,
      fderiv ℝ (fun s ↦ F₁ s t) 0 1 =
        (deriv q.periodicLift t * conj (deriv ξ.periodicLift t)).re -
          (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ.periodicLift t)).re := by
    intro t
    have h1 := hasDerivAt_affine_ray (deriv q.periodicLift t) (deriv ξ.periodicLift t)
    have hpt_vel : deriv q.periodicLift t + ((0 : ℝ) : ℂ) * deriv ξ.periodicLift t =
        deriv q.periodicLift t := by simp
    have hns0 : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2)
        (2 • innerSL ℝ (deriv q.periodicLift t))
        (deriv q.periodicLift t + ((0 : ℝ) : ℂ) * deriv ξ.periodicLift t) := by
      rw [hpt_vel]
      exact (hasStrictFDerivAt_norm_sq (deriv q.periodicLift t)).hasFDerivAt
    have hkin_s : HasDerivAt
        (fun s : ℝ ↦ ‖deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t‖ ^ 2 / 2)
        (deriv q.periodicLift t * conj (deriv ξ.periodicLift t)).re 0 := by
      have hsq := (hns0.comp_hasDerivAt (0 : ℝ) h1).const_mul (2⁻¹ : ℝ)
      have hfn :
          (fun y : ℝ ↦ 2⁻¹ *
            ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun s : ℝ ↦
              deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t) y) =
            fun s : ℝ ↦ ‖deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t‖ ^ 2 / 2 := by
        ext s; dsimp; ring
      rw [hfn] at hsq
      refine hsq.congr_deriv ?_
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, Complex.inner,
        mul_re, conj_re, conj_im]
      ring
    have hpos_s := hasDerivAt_affine_ray (q.periodicLift t) (ξ.periodicLift t)
    have hdE_q : DifferentiableAt ℝ (electricPotentialAt E t) (q t) :=
      ((hE.contDiffOn_at hQ₀ t).contDiffAt (hQ₀.mem_nhds (q.apply_mem t).1)).differentiableAt
        (by simp)
    have hdV_q : DifferentiableAt ℝ (starkZeemanPotential E t) (q t) := by
      have heq : starkZeemanPotential E t = electricPotentialAt E t + fun z : ℂ ↦ -‖z‖⁻¹ := by
        ext z; simp [sub_eq_add_neg]
      rw [heq]; exact hdE_q.add (hasFDerivAt_inv_norm (q.apply_mem t).2).neg.differentiableAt
    have hpt_pos : q.periodicLift t + ((0 : ℝ) : ℂ) * ξ.periodicLift t = q t := by simp
    have hdV_0 : HasFDerivAt (starkZeemanPotential E t)
        (fderiv ℝ (starkZeemanPotential E t) (q t))
        (q.periodicLift t + ((0 : ℝ) : ℂ) * ξ.periodicLift t) := by
      rw [hpt_pos]; exact hdV_q.hasFDerivAt
    have hpot_s : HasDerivAt
        (fun s : ℝ ↦ -starkZeemanPotential E t (q.periodicLift t + (s : ℂ) * ξ.periodicLift t))
        (-(fderiv ℝ (starkZeemanPotential E t) (q t) (ξ.periodicLift t))) 0 :=
      (hdV_0.comp_hasDerivAt (0 : ℝ) hpos_s).neg
    have hF₁_eq : (fun s : ℝ ↦ F₁ s t) =
        fun s : ℝ ↦ ‖deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t‖ ^ 2 / 2 +
          (-starkZeemanPotential E t (q.periodicLift t + (s : ℂ) * ξ.periodicLift t)) := by
      ext s; simp only [F₁, starkZeemanPotential_def]; ring
    have htot : HasDerivAt (fun s ↦ F₁ s t)
        ((deriv q.periodicLift t * conj (deriv ξ.periodicLift t)).re -
          (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ.periodicLift t)).re) 0 := by
      rw [hF₁_eq]
      refine (hkin_s.add hpot_s).congr_deriv ?_
      have hre : (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ.periodicLift t)).re =
          fderiv ℝ (starkZeemanPotential E t) (q t) (ξ.periodicLift t) := by
        have hconj : conj (ξ.periodicLift t * conj (complexGrad (starkZeemanPotential E t) (q t))) =
            complexGrad (starkZeemanPotential E t) (q t) * conj (ξ.periodicLift t) := by
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
        rw [← hconj, conj_re, re_mul_conj_complexGrad]
      linarith
    exact htot.deriv
  have hdF₂_pt : ∀ t : ℝ,
      fderiv ℝ (fun s ↦ F₂ s t) 0 1 =
        (fderiv ℝ A (q t) (ξ t)) ![loopDeriv q t] + A (q t) ![loopDeriv ξ t] := by
    intro t
    have hAq : DifferentiableAt ℝ A (q t) :=
      (hA.contDiffAt (hQ₀.mem_nhds (q.apply_mem t).1)).differentiableAt (by simp)
    have hpt_pos : q.periodicLift t + ((0 : ℝ) : ℂ) * ξ.periodicLift t = q t := by simp
    have hAq_0 : HasFDerivAt A (fderiv ℝ A (q t))
        (q.periodicLift t + ((0 : ℝ) : ℂ) * ξ.periodicLift t) := by
      rw [hpt_pos]; exact hAq.hasFDerivAt
    have hpos_s : HasFDerivAt (fun s : ℝ ↦ q.periodicLift t + (s : ℂ) * ξ.periodicLift t)
        (ContinuousLinearMap.toSpanSingleton ℝ (ξ.periodicLift t)) 0 :=
      (hasDerivAt_affine_ray (q.periodicLift t) (ξ.periodicLift t)).hasFDerivAt
    have hA_s : HasFDerivAt (fun s : ℝ ↦ A (q.periodicLift t + (s : ℂ) * ξ.periodicLift t))
        ((fderiv ℝ A (q t)).comp (ContinuousLinearMap.toSpanSingleton ℝ (ξ.periodicLift t))) 0 :=
      hAq_0.comp 0 hpos_s
    have hv_s : ∀ i : Fin 1, HasFDerivAt
        (fun s : ℝ ↦ (![deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t] : Fin 1 → ℂ) i)
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv ξ.periodicLift t)) 0 := fun i ↦ by
      fin_cases i
      exact (hasDerivAt_affine_ray (deriv q.periodicLift t) (deriv ξ.periodicLift t)).hasFDerivAt
    have hEval := (hA_s.continuousAlternatingMap_apply hv_s).hasDerivAt
    have heqF₂ : (fun s : ℝ ↦ A (q.periodicLift t + (s : ℂ) * ξ.periodicLift t) fun i ↦
        (![deriv q.periodicLift t + (s : ℂ) * deriv ξ.periodicLift t] : Fin 1 → ℂ) i) =
        fun s ↦ F₂ s t :=
      funext fun s ↦ congrArg _ (funext fun i ↦ by fin_cases i; rfl)
    rw [heqF₂] at hEval
    have hderiv_eq : fderiv ℝ (fun s ↦ F₂ s t) 0 1 = deriv (fun s ↦ F₂ s t) 0 := rfl
    rw [hderiv_eq, hEval.deriv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.toContinuousLinearMap_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, Fin.sum_univ_one]
    have hu : update
        (fun i : Fin 1 ↦ (![deriv q.periodicLift t + ((0 : ℝ) : ℂ) * deriv ξ.periodicLift t] :
          Fin 1 → ℂ) i) 0 (deriv ξ.periodicLift t) = ![loopDeriv ξ t] :=
      funext fun i ↦ by fin_cases i; simp [loopDeriv_coe]
    have hu0 : (fun i : Fin 1 ↦
        (![deriv q.periodicLift t + ((0 : ℝ) : ℂ) * deriv ξ.periodicLift t] : Fin 1 → ℂ) i) =
        ![loopDeriv q t] :=
      funext fun i ↦ by fin_cases i; simp [loopDeriv_coe]
    rw [hu, hu0, hpt_pos]
    rfl
  have hcont_kin : Continuous fun t : ℝ ↦
      (deriv q.periodicLift t * conj (deriv ξ.periodicLift t)).re :=
    Complex.continuous_re.comp (((loopDeriv q).contDiff_periodicLift.continuous).mul
      (Complex.continuous_conj.comp ((loopDeriv ξ).contDiff_periodicLift.continuous)))
  have hcont_pot : Continuous fun t : ℝ ↦
      (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ.periodicLift t)).re :=
    Complex.continuous_re.comp ((continuous_complexGrad_potential_comp_loop hQ₀ hE q).mul
      (Complex.continuous_conj.comp ξ.contDiff_periodicLift.continuous))
  have hcont_dF₁ : Continuous fun t : ℝ ↦ fderiv ℝ (fun s ↦ F₁ s t) 0 1 := by
    rw [funext hdF₁_pt]; exact hcont_kin.sub hcont_pot
  have hcont_dF₂ : Continuous fun t : ℝ ↦ fderiv ℝ (fun s ↦ F₂ s t) 0 1 := by
    rw [funext hdF₂_pt]
    have hqQ₀ : ∀ t : ℝ, q.periodicLift t ∈ Q₀ := fun t ↦ (q.periodicLift_mem t).1
    have hfA_cd : ContDiffOn ℝ 1 (fderiv ℝ A) Q₀ := hA.fderiv_of_isOpen hQ₀ (by simp)
    have hfA : Continuous fun t : ℝ ↦ fderiv ℝ A (q.periodicLift t) :=
      hfA_cd.continuousOn.comp_continuous q.contDiff_periodicLift.continuous hqQ₀
    have hAc : Continuous fun t : ℝ ↦ A (q.periodicLift t) :=
      hA.continuousOn.comp_continuous q.contDiff_periodicLift.continuous hqQ₀
    exact (continuous_oneForm_apply (hfA.clm_apply ξ.contDiff_periodicLift.continuous)
      (loopDeriv q).contDiff_periodicLift.continuous).add
      (continuous_oneForm_apply hAc (loopDeriv ξ).contDiff_periodicLift.continuous)
  let toSpanR : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  have hspan (L : ℝ →L[ℝ] ℝ) : L = toSpanR (L 1) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx := L.map_smul x (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at hx
    simp only [toSpanR, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hx]
    ring
  have hint_clm₁ : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun s ↦ F₁ s t) 0) volume 0 1 := by
    rw [funext fun t ↦ hspan (fderiv ℝ (fun s ↦ F₁ s t) 0)]
    exact (toSpanR.continuous.comp hcont_dF₁).intervalIntegrable 0 1
  have hint_clm₂ : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun s ↦ F₂ s t) 0) volume 0 1 := by
    rw [funext fun t ↦ hspan (fderiv ℝ (fun s ↦ F₂ s t) 0)]
    exact (toSpanR.continuous.comp hcont_dF₂).intervalIntegrable 0 1
  refine ((hdI₁.add hdI₂).congr_of_eventuallyEq hact_eq).congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hint_clm₁ 1,
    ContinuousLinearMap.intervalIntegral_apply hint_clm₂ 1]
  have hi1_eq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F₁ s t) 0 1) =
      loopInner (loopDeriv q) (loopDeriv ξ) -
        ∫ t in (0 : ℝ)..1,
          (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ.periodicLift t)).re := by
    rw [intervalIntegral.integral_congr (fun t _ ↦ hdF₁_pt t),
      intervalIntegral.integral_sub (hcont_kin.intervalIntegrable 0 1)
        (hcont_pot.intervalIntegrable 0 1)]
    rfl
  have hi2_eq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F₂ s t) 0 1) =
      -∫ t in (0 : ℝ)..1, (((B (q t) : ℂ) * I * loopDeriv q t) * conj (ξ t)).re := by
    rw [intervalIntegral.integral_congr (fun t _ ↦ hdF₂_pt t),
      oneForm_variation_ibp hQ₀ hA hdA q ξ]
  rw [hi1_eq, hi2_eq, loopInner_loopDeriv_left, loopInner_def]
  have hcont_q2 : Continuous fun t : ℝ ↦ (loopSecondDeriv q t * conj (ξ t)).re :=
    Complex.continuous_re.comp (((loopSecondDeriv q).contDiff_periodicLift.continuous).mul
      (Complex.continuous_conj.comp ξ.contDiff_periodicLift.continuous))
  have hcont_mag : Continuous fun t : ℝ ↦
      (((B (q t) : ℂ) * I * loopDeriv q t) * conj (ξ t)).re :=
    Complex.continuous_re.comp
      ((((Complex.continuous_ofReal.comp (continuous_B_comp_loop hQ₀ hA hdA q)).mul
        continuous_const).mul (loopDeriv q).contDiff_periodicLift.continuous).mul
        (Complex.continuous_conj.comp ξ.contDiff_periodicLift.continuous))
  have hcont_pot' : Continuous fun t : ℝ ↦
      (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ t)).re := hcont_pot
  simp only [l2Inner_def, FreeLoop.periodicLift_apply]
  have hpt : (fun t : ℝ ↦
      ((loopSecondDeriv q t + (B (q t) : ℂ) * I * loopDeriv q t +
        complexGrad (starkZeemanPotential E t) (q t)) * conj (ξ t)).re) =
      fun t : ℝ ↦ ((loopSecondDeriv q t * conj (ξ t)).re +
        (((B (q t) : ℂ) * I * loopDeriv q t) * conj (ξ t)).re) +
        (complexGrad (starkZeemanPotential E t) (q t) * conj (ξ t)).re := by
    ext t; simp only [add_mul, add_re]
  have ha1 := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 1)
    ((hcont_q2.add hcont_mag).intervalIntegrable 0 1) (hcont_pot'.intervalIntegrable 0 1)
  have ha2 := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 1)
    (hcont_q2.intervalIntegrable 0 1) (hcont_mag.intervalIntegrable 0 1)
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [hpt, ha1, ha2]
  linarith

/-- **Variational characterization of periodic Stark-Zeeman orbits**:
a smooth loop $q \in \mathfrak{LQ}$ is a critical point of the action functional $\mathfrak{F}$ if
and only if $q$ solves the second-order Stark-Zeeman periodic orbit equation. -/
theorem isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Q₀) (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (q : FreeLoop (puncturedDomain Q₀)) :
    IsCriticalPointStarkZeemanAction A E q ↔ IsStarkZeemanPeriodicOrbit Q₀ B E q := by
  let resid : ℝ → ℂ := fun t ↦
    loopSecondDeriv q t + (B (q t) : ℂ) * I * loopDeriv q t +
      complexGrad (starkZeemanPotential E t) (q t)
  constructor
  · intro hcrit
    have horth : ∀ ξ : FreeLoop (univ : Set ℂ), l2Inner resid ξ.periodicLift = 0 := by
      intro ξ
      have heq := (hasDerivAt_starkZeemanAction hQ₀ hA hdA hE q ξ).unique (hcrit ξ)
      linarith
    have hper : Periodic resid 1 := fun t ↦ by simp only [resid, AddCircle.coe_add_period]
    have hcont : Continuous resid :=
      (((loopSecondDeriv q).contDiff_periodicLift.continuous).add
        (((Complex.continuous_ofReal.comp (continuous_B_comp_loop hQ₀ hA hdA q)).mul
          continuous_const).mul (loopDeriv q).contDiff_periodicLift.continuous)).add
        (continuous_complexGrad_potential_comp_loop hQ₀ hE q)
    have hzero := congrFun (eq_zero_of_forall_loopInner_eq_zero hcont hper horth)
    intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hs : loopSecondDeriv q (s : UnitAddCircle) +
        (B (q (s : UnitAddCircle)) : ℂ) * I * loopDeriv q (s : UnitAddCircle) +
        complexGrad (starkZeemanPotential E (s : UnitAddCircle)) (q (s : UnitAddCircle)) = 0 :=
      hzero s
    linear_combination hs
  · intro hode ξ
    have hd1 := hasDerivAt_starkZeemanAction hQ₀ hA hdA hE q ξ
    have hres0 : (fun t : ℝ ↦
        loopSecondDeriv q t + (B (q t) : ℂ) * I * loopDeriv q t +
          complexGrad (starkZeemanPotential E t) (q t)) = 0 := by
      ext t
      have ht := hode t
      change loopSecondDeriv q t + (B (q t) : ℂ) * I * loopDeriv q t +
        complexGrad (starkZeemanPotential E t) (q t) = 0
      linear_combination ht
    rw [hres0, l2Inner_zero_left, neg_zero] at hd1
    exact hd1

/-! ### Non-Vacuity Benchmark: Circular Kepler Periodic Orbit -/

/-- Radius $R_0 = (2\pi)^{-2/3} > 0$ of the period-`1` circular Kepler orbit
$q_0(t) = R_0 e^{2\pi i t}$ solving $\ddot{q}_0 = -q_0 / |q_0|^3$. -/
noncomputable def keplerOrbitRadius : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ ^ ((3 : ℝ)⁻¹)

theorem keplerOrbitRadius_pos : 0 < keplerOrbitRadius := by
  unfold keplerOrbitRadius
  positivity

private lemma keplerOrbitRadius_cube :
    keplerOrbitRadius ^ 3 = ((2 * Real.pi) ^ 2)⁻¹ := by
  unfold keplerOrbitRadius
  have hbase : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹ := by positivity
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase]
  norm_num

/-- Underlying `1`-periodic smooth curve $q_0(t) = R_0 e^{2\pi i t}$ of the benchmark circular
Kepler orbit. -/
noncomputable def keplerOrbitCurve (t : ℝ) : ℂ :=
  (keplerOrbitRadius : ℂ) * Complex.exp (2 * Real.pi * I * t)

@[simp]
theorem norm_keplerOrbitCurve (t : ℝ) : ‖keplerOrbitCurve t‖ = keplerOrbitRadius := by
  unfold keplerOrbitCurve
  have hexp : 2 * Real.pi * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg
    keplerOrbitRadius_pos.le]

theorem keplerOrbitCurve_ne_zero (t : ℝ) : keplerOrbitCurve t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_keplerOrbitCurve]; exact keplerOrbitRadius_pos.ne')

private lemma contDiff_keplerOrbitCurve : ContDiff ℝ ∞ keplerOrbitCurve := by
  unfold keplerOrbitCurve
  refine contDiff_const.mul (Complex.contDiff_exp.comp ?_)
  exact contDiff_const.mul Complex.ofRealCLM.contDiff

private lemma periodic_keplerOrbitCurve : Periodic keplerOrbitCurve 1 := by
  intro t
  unfold keplerOrbitCurve
  congr 1
  have h : 2 * Real.pi * I * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * I * (t : ℂ) + 2 * Real.pi * I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The period-`1` circular Kepler orbit as a genuine inhabitant of
`FreeLoop (puncturedDomain univ)`. -/
noncomputable def keplerPeriodicOrbit : FreeLoop (puncturedDomain (univ : Set ℂ)) :=
  FreeLoop.ofPeriodic keplerOrbitCurve (by exact contDiff_keplerOrbitCurve)
    (by exact periodic_keplerOrbitCurve) fun t ↦ ⟨mem_univ _, keplerOrbitCurve_ne_zero t⟩

@[simp]
theorem periodicLift_keplerPeriodicOrbit :
    keplerPeriodicOrbit.periodicLift = keplerOrbitCurve := rfl

@[simp]
theorem keplerPeriodicOrbit_coe (t : ℝ) :
    keplerPeriodicOrbit (t : UnitAddCircle) = keplerOrbitCurve t := rfl

private lemma hasDerivAt_keplerOrbitCurve (t : ℝ) :
    HasDerivAt keplerOrbitCurve ((2 * Real.pi * I) * keplerOrbitCurve t) t := by
  unfold keplerOrbitCurve
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * I * (s : ℂ)) (2 * Real.pi * I) t := by
    have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * I)
    exact h0.congr_deriv (by simp)
  have hexp := hlin.cexp
  have hmul := hexp.const_mul (keplerOrbitRadius : ℂ)
  refine hmul.congr_deriv ?_
  ring

private lemma deriv_keplerOrbitCurve :
    deriv keplerOrbitCurve = fun t ↦ (2 * Real.pi * I) * keplerOrbitCurve t :=
  funext fun t ↦ (hasDerivAt_keplerOrbitCurve t).deriv

private lemma deriv2_keplerOrbitCurve (t : ℝ) :
    deriv (deriv keplerOrbitCurve) t = -((2 * Real.pi : ℂ) ^ 2) * keplerOrbitCurve t := by
  rw [deriv_keplerOrbitCurve]
  have hd := (hasDerivAt_keplerOrbitCurve t).const_mul (2 * Real.pi * I)
  rw [hd.deriv]
  have hI : I * I = -1 := I_mul_I
  calc (2 * Real.pi * I) * ((2 * Real.pi * I) * keplerOrbitCurve t)
      = (2 * Real.pi : ℂ) ^ 2 * (I * I) * keplerOrbitCurve t := by ring
    _ = -((2 * Real.pi : ℂ) ^ 2) * keplerOrbitCurve t := by rw [hI]; ring

/-- Non-vacuity benchmark: for $Q_0 = \mathbb{C}$, $B = 0$, $A = 0$, and $E = 0$, all standing
hypotheses (`IsOpen Q₀`, `ContDiffOn ℝ ∞ A Q₀`, `extDeriv A = magneticTwoForm B`,
`IsSmoothElectricPotential Q₀ E`) hold and `keplerPeriodicOrbit` is a genuine non-constant critical
point of `starkZeemanAction` and solution of `IsStarkZeemanPeriodicOrbit`. -/
theorem isCriticalPoint_and_periodicOrbit_kepler :
    IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) ∧
      IsStarkZeemanPeriodicOrbit (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0) keplerPeriodicOrbit ∧
      IsCriticalPointStarkZeemanAction (fun _ ↦ 0) (fun _ _ ↦ 0) keplerPeriodicOrbit := by
  have hE : IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) :=
    (isSmoothElectricPotential_iff_contDiffOn isOpen_univ _).mpr contDiffOn_const
  have hdA : ∀ q ∈ (univ : Set ℂ),
      extDeriv (fun _ : ℂ ↦ (0 : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) q = magneticTwoForm (fun _ ↦ 0) q := by
    intro q _
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  have hode : IsStarkZeemanPeriodicOrbit (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
      keplerPeriodicOrbit := by
    rw [isStarkZeemanPeriodicOrbit_iff_coulomb isOpen_univ _ hE]
    intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hgrad0 : complexGrad (electricPotentialAt (fun _ _ ↦ 0) (s : UnitAddCircle))
        (keplerPeriodicOrbit (s : UnitAddCircle)) = 0 := by
      have hc : electricPotentialAt (fun _ _ ↦ (0 : ℝ)) (s : UnitAddCircle) = fun _ ↦ 0 := rfl
      simp [complexGrad_def, hc]
    rw [loopSecondDeriv_coe, periodicLift_keplerPeriodicOrbit, deriv2_keplerOrbitCurve s, hgrad0]
    simp only [keplerPeriodicOrbit_coe, ofReal_zero, neg_zero, zero_mul, sub_zero,
      norm_keplerOrbitCurve]
    have hcube : ((keplerOrbitRadius : ℂ) ^ 3) = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) := by
      rw [← ofReal_pow, keplerOrbitRadius_cube]
    rw [hcube]
    have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hpi_ne]
    ring
  have hcrit := (isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit
    isOpen_univ contDiffOn_const hdA hE keplerPeriodicOrbit).mpr hode
  exact ⟨hE, hode, hcrit⟩

end Papers.arxiv_2503_09209
