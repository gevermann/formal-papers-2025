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

public import Papers.arxiv_2503_09209.StarkZeeman
public import Papers.arxiv_2503_09209.TimeReparam

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Loop Space Blow-Up, Pullback Action Functional, and Delay Equation Definitions

This module formalizes the loop space blow-up construction, the regularized action functional
$\mathcal{F}$ on untwisted and twisted blown-up loops, the action pullback theorem
$\Sigma^*\mathfrak{F} = \mathcal{F}|_{\mathfrak{LZ}}$, and the regularized and unregularized
second-order delay equation interfaces for Urs Frauenfelder, *Periodic orbits in time-dependent
planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09209.squaringDomain`,
  `Papers.arxiv_2503_09209.squaringDomainZero`: the punctured squaring preimage
  $\mathfrak{Z} = \varsigma^{-1}(\mathfrak{Q})$ and unpunctured squaring preimage
  $\mathfrak{Z}_0 = \varsigma^{-1}(\mathfrak{Q}_0)$.
* `Papers.arxiv_2503_09209.BlownUpFreeLoop`,
  `Papers.arxiv_2503_09209.BlownUpTwistedLoop`: the untwisted and twisted blown-up loop spaces
  $\mathfrak{L^*Z}_0$ and $\mathfrak{L^*_-Z}_0$ of smooth loops with positive $L^2$ norm.
* `Papers.arxiv_2503_09209.loopBlowUp`,
  `Papers.arxiv_2503_09209.twistedLoopBlowUp`: the nonlocal Levi-Civita loop blow-up map
  $\Sigma(z)(t) = z(\tau_z(t))^2$ on untwisted and twisted noncollisional loops.
* `Papers.arxiv_2503_09209.kineticPart`, `Papers.arxiv_2503_09209.magneticPart`,
  `Papers.arxiv_2503_09209.coulombPart`, `Papers.arxiv_2503_09209.electricPart`,
  `Papers.arxiv_2503_09209.blownUpAction`: the four action components $\mathcal{K}$,
  $\mathcal{A}$, $\mathcal{C}$, $\mathcal{E}$ and total regularized action functional
  $\mathcal{F} = \mathcal{K} + \mathcal{A} + \mathcal{C} - \mathcal{E}$.
* `Papers.arxiv_2503_09209.starkZeemanAction_loopBlowUp`,
  `Papers.arxiv_2503_09209.starkZeemanAction_twistedLoopBlowUp`: pullback identity
  $\mathfrak{F}(\Sigma(z)) = \mathcal{F}(z)$ on $\mathfrak{LZ}$ and $\mathfrak{L}_-\mathfrak{Z}$.
* `Papers.arxiv_2503_09209.IsCriticalPointBlownUpAction`,
  `Papers.arxiv_2503_09209.IsTwistedCriticalPointBlownUpAction`,
  `Papers.arxiv_2503_09209.SatisfiesDelayEq`,
  `Papers.arxiv_2503_09209.SatisfiesUnregularizedDelayEq`: critical-point predicates and the
  regularized and unregularized second-order delay equations.

## Source correspondence

* Section 3 (`\label{blow}`, eqs. `\label{kin}`–`\label{pullback}`): `squaringDomain`,
  `squaringDomainZero`, `BlownUpFreeLoop`, `loopBlowUp`, `blownUpAction`, and
  `starkZeemanAction_loopBlowUp`.
* Section 4 (`\label{critic}`, eq. `\label{delay}`): `IsCriticalPointBlownUpAction`,
  `electricAuxPart`, `epsilonField1`, `epsilonField2`, `epsilonField3`, `epsilonField`,
  `delayEqRHS`, and `SatisfiesDelayEq`.
* Section 5 (`\label{regular}`, eqs. `\label{t1}`–`\label{delayq}`): `loopElectricMean`,
  `loopElectricMoment`, `unregularizedDelayRHS`, `SatisfiesUnregularizedDelayEq`, and
  reparametrization evaluation identities.
* Section 7: involution invariance under $I : z \mapsto -z$,
  `BlownUpTwistedLoop`, `twistedLoopBlowUp`, `starkZeemanAction_twistedLoopBlowUp`, and
  `IsTwistedCriticalPointBlownUpAction`.

## Formalization Notes

* Matching `starkZeemanAction` in `StarkZeeman.lean`, `blownUpAction` uses $+\mathcal{A}(z) =
  +\int_{S^1} z^*\varsigma^* A$ so that integration by parts produces the $-B i z'$ Lorentz sign in
  the critical-point delay equation.
* In Section 3, the displayed pullback formulas write $-\frac{1}{\|z\|^2}$ for the Coulomb term,
  whereas $-\int_0^1 V_t(q_z(t))\,dt = -\int_0^1 (E_t(q_z(t)) - |q_z(t)|^{-1})\,dt =
  +\frac{1}{\|z\|^2} - \mathcal{E}(z)$, as later stated in Section 4
  ($\mathcal{F} = \mathcal{K} - \mathcal{A} + \mathcal{C} - \mathcal{E}$ with
  $\mathcal{C}(z) = \|z\|^{-2}$) and used in the $-\frac{1}{2\|z\|^6} z(\tau)$ term of the delay
  equation. `blownUpAction` uses $+\mathcal{C}(z) = +\|z\|^{-2}$ consistently throughout.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

/-! ### 1. Squaring Domains and $L^2$ Norm Bridge -/

/-- The punctured squaring preimage $\mathfrak{Z} = \varsigma^{-1}(\mathfrak{Q}) =
\{z \in \mathbb{C} : z^2 \in \mathfrak{Q}_0 \setminus \{0\}\}$. -/
def squaringDomain (Q₀ : Set ℂ) : Set ℂ := squaringPreimage (puncturedDomain Q₀)

/-- Defining formula for `squaringDomain`. -/
theorem squaringDomain_def (Q₀ : Set ℂ) :
    squaringDomain Q₀ = squaringPreimage (puncturedDomain Q₀) := rfl

@[simp, grind =] theorem mem_squaringDomain_iff {Q₀ : Set ℂ} {z : ℂ} :
    z ∈ squaringDomain Q₀ ↔ z ^ 2 ∈ Q₀ ∧ z ≠ 0 := by
  rw [squaringDomain_def, mem_squaringPreimage, mem_puncturedDomain_iff]
  exact and_congr_right fun _ ↦ ⟨fun h hz ↦ h (by simp [hz]), pow_ne_zero 2⟩

theorem mem_squaringDomain_iff_puncturedDomain {Q₀ : Set ℂ} {z : ℂ} :
    z ∈ squaringDomain Q₀ ↔ z ^ 2 ∈ puncturedDomain Q₀ := by
  rw [squaringDomain_def, mem_squaringPreimage]

/-- The unpunctured squaring preimage $\mathfrak{Z}_0 = \varsigma^{-1}(\mathfrak{Q}_0) =
\{z \in \mathbb{C} : z^2 \in \mathfrak{Q}_0\}$. -/
def squaringDomainZero (Q₀ : Set ℂ) : Set ℂ := squaringPreimage Q₀

/-- Defining formula for `squaringDomainZero`. -/
theorem squaringDomainZero_def (Q₀ : Set ℂ) : squaringDomainZero Q₀ = squaringPreimage Q₀ := rfl

@[simp, grind =] theorem mem_squaringDomainZero_iff {Q₀ : Set ℂ} {z : ℂ} :
    z ∈ squaringDomainZero Q₀ ↔ z ^ 2 ∈ Q₀ := by
  rw [squaringDomainZero_def, mem_squaringPreimage]

theorem squaringDomain_subset_squaringDomainZero (Q₀ : Set ℂ) :
    squaringDomain Q₀ ⊆ squaringDomainZero Q₀ := fun _ hz ↦
  mem_squaringDomainZero_iff.mpr (mem_squaringDomain_iff.mp hz).1

theorem squaringDomain_subset_squaringPreimage (Q₀ : Set ℂ) :
    squaringDomain Q₀ ⊆ squaringPreimage Q₀ := fun _ hz ↦
  mem_squaringPreimage.mpr (mem_squaringDomain_iff.mp hz).1

/-- When $\mathfrak{Q}_0 \subseteq \mathbb{C}$ is open, $\mathfrak{Z}$ is open. -/
theorem isOpen_squaringDomain {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) : IsOpen (squaringDomain Q₀) := by
  rw [squaringDomain_def]; exact isOpen_squaringPreimage (isOpen_puncturedDomain hQ₀)

/-- When $\mathfrak{Q}_0 \subseteq \mathbb{C}$ is open, $\mathfrak{Z}_0$ is open. -/
theorem isOpen_squaringDomainZero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) :
    IsOpen (squaringDomainZero Q₀) := by
  rw [squaringDomainZero_def]; exact isOpen_squaringPreimage hQ₀

/-- The origin does not belong to $\mathfrak{Z}$. -/
theorem zero_notMem_squaringDomain (Q₀ : Set ℂ) : (0 : ℂ) ∉ squaringDomain Q₀ := by
  rw [squaringDomain_def, puncturedDomain_def]; exact zero_notMem_squaringPreimage_sdiff_zero Q₀

/-- When $\mathfrak{Q}_0$ is an open neighborhood of $0$, the origin belongs to the closure of
$\mathfrak{Z}$. -/
theorem zero_mem_closure_squaringDomain {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) (h0 : (0 : ℂ) ∈ Q₀) :
    (0 : ℂ) ∈ closure (squaringDomain Q₀) := by
  rw [squaringDomain_def, puncturedDomain_def]; exact zero_mem_closure_squaringPreimage hQ₀ h0

/-- When $0 \in \mathfrak{Q}_0$, $\mathfrak{Z}_0 = \mathfrak{Z} \cup \{0\}$. -/
theorem squaringDomainZero_eq_union_zero {Q₀ : Set ℂ} (h0 : (0 : ℂ) ∈ Q₀) :
    squaringDomainZero Q₀ = squaringDomain Q₀ ∪ {0} := by
  rw [squaringDomainZero_def, squaringDomain_def, puncturedDomain_def]
  exact squaringPreimage_eq_union_zero h0

/-- Negation preserves membership in $\mathfrak{Z}$. -/
theorem neg_mem_squaringDomain_iff {Q₀ : Set ℂ} {z : ℂ} :
    -z ∈ squaringDomain Q₀ ↔ z ∈ squaringDomain Q₀ := by simp [mem_squaringDomain_iff]

/-- Negation preserves membership in $\mathfrak{Z}_0$. -/
theorem neg_mem_squaringDomainZero_iff {Q₀ : Set ℂ} {z : ℂ} :
    -z ∈ squaringDomainZero Q₀ ↔ z ∈ squaringDomainZero Q₀ := by simp [mem_squaringDomainZero_iff]

/-- The $L^2$ norm-squared integral `normSqIntegral z` equals the self-inner product
`l2Inner z z`. -/
theorem normSqIntegral_eq_l2Inner_self (z : ℝ → ℂ) : normSqIntegral z = l2Inner z z := by
  rw [normSqIntegral_def, l2Inner_self_eq_integral_norm_sq]

/-- The squared $L^2$ norm `l2Norm z ^ 2` equals `normSqIntegral z`. -/
theorem l2Norm_sq_eq_normSqIntegral (z : ℝ → ℂ) : l2Norm z ^ 2 = normSqIntegral z := by
  rw [l2Norm_sq_eq_integral, normSqIntegral_def]

/-- Positivity of `normSqIntegral z` is equivalent to `l2Norm z ≠ 0`. -/
theorem normSqIntegral_pos_iff_l2Norm_ne_zero (z : ℝ → ℂ) :
    0 < normSqIntegral z ↔ l2Norm z ≠ 0 := by
  rw [← l2Norm_sq_eq_normSqIntegral]
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ sq_pos_of_ne_zero h⟩

/-- Quadratic expansion $\|z + s\zeta\|_{L^2}^2 = \|z\|_{L^2}^2 + 2s\langle z, \zeta\rangle +
s^2\|\zeta\|_{L^2}^2$ along any continuous curve variation. -/
theorem normSqIntegral_add_mul {z ζ : ℝ → ℂ} (hz : Continuous z) (hζ : Continuous ζ) (s : ℝ) :
    normSqIntegral (fun τ ↦ z τ + (s : ℂ) * ζ τ) =
      normSqIntegral z + 2 * s * l2Inner z ζ + s ^ 2 * normSqIntegral ζ := by
  have hpt : (fun τ ↦ ‖z τ + (s : ℂ) * ζ τ‖ ^ 2) =
      fun τ ↦ (‖z τ‖ ^ 2 + 2 * s * (z τ * conj (ζ τ)).re) + s ^ 2 * ‖ζ τ‖ ^ 2 := by
    ext τ
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have hi1 : IntervalIntegrable (fun τ ↦ ‖z τ‖ ^ 2) volume 0 1 :=
    (hz.norm.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun τ ↦ 2 * s * (z τ * conj (ζ τ)).re) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp
      (hz.mul (Complex.continuous_conj.comp hζ)))).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun τ ↦ s ^ 2 * ‖ζ τ‖ ^ 2) volume 0 1 :=
    (continuous_const.mul (hζ.norm.pow 2)).intervalIntegrable 0 1
  rw [normSqIntegral_def, hpt, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← normSqIntegral_def, ← l2Inner_def, ← normSqIntegral_def]

/-- Directional derivative $\left.\frac{d}{ds}\right|_{s=0} \|z + s\zeta\|_{L^2}^2 =
2\langle z, \zeta\rangle$ for continuous curves $z, \zeta : \mathbb{R} \to \mathbb{C}$. -/
theorem hasDerivAt_normSqIntegral_add_mul {z ζ : ℝ → ℂ} (hz : Continuous z) (hζ : Continuous ζ) :
    HasDerivAt (fun s : ℝ ↦ normSqIntegral (fun τ ↦ z τ + (s : ℂ) * ζ τ))
      (2 * l2Inner z ζ) 0 := by
  have heq : (fun s : ℝ ↦ normSqIntegral (fun τ ↦ z τ + (s : ℂ) * ζ τ)) =
      fun s : ℝ ↦ normSqIntegral z + 2 * s * l2Inner z ζ + s ^ 2 * normSqIntegral ζ :=
    funext (normSqIntegral_add_mul hz hζ)
  rw [heq]
  have hd1 : HasDerivAt (fun s : ℝ ↦ normSqIntegral z + 2 * s * l2Inner z ζ)
      (0 + (2 * 1) * l2Inner z ζ) 0 :=
    (hasDerivAt_const 0 (normSqIntegral z)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (l2Inner z ζ))
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * normSqIntegral ζ)
      ((2 * (0 : ℝ) ^ (2 - 1)) * normSqIntegral ζ) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const (normSqIntegral ζ)
  exact (hd1.add hd2).congr_deriv (by ring)

/-! ### 2. Negation on Squaring-Preimage and Twisted Loop Spaces, and Blown-Up Loop Spaces -/

namespace FreeLoop

/-- Involution $I : z \mapsto -z$ on `FreeLoop (squaringPreimage S)`. -/
instance instNegSquaringPreimage {S : Set ℂ} : Neg (FreeLoop (squaringPreimage S)) where
  neg z := ⟨fun t ↦ -z t, z.contMDiff_toFun.neg, fun t ↦ by
    rw [mem_squaringPreimage, neg_sq]; exact mem_squaringPreimage.mp (z.apply_mem t)⟩

instance instInvolutiveNegSquaringPreimage {S : Set ℂ} :
    InvolutiveNeg (FreeLoop (squaringPreimage S)) where
  neg_neg z := by ext t; exact neg_neg (z t)

@[simp, grind =] theorem neg_squaringPreimage_apply {S : Set ℂ} (z : FreeLoop (squaringPreimage S))
    (t : UnitAddCircle) : (-z) t = -z t := rfl

@[simp, grind =] theorem periodicLift_neg_squaringPreimage {S : Set ℂ}
    (z : FreeLoop (squaringPreimage S)) : (-z).periodicLift = -z.periodicLift := rfl

/-- Involution $I : z \mapsto -z$ on `FreeLoop (squaringDomain Q₀)`. -/
instance instNegSquaringDomain {Q₀ : Set ℂ} : Neg (FreeLoop (squaringDomain Q₀)) where
  neg z := ⟨fun t ↦ -z t, z.contMDiff_toFun.neg,
    fun t ↦ neg_mem_squaringDomain_iff.mpr (z.apply_mem t)⟩

instance instInvolutiveNegSquaringDomain {Q₀ : Set ℂ} :
    InvolutiveNeg (FreeLoop (squaringDomain Q₀)) where
  neg_neg z := by ext t; exact neg_neg (z t)

@[simp, grind =] theorem neg_squaringDomain_apply {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀))
    (t : UnitAddCircle) : (-z) t = -z t := rfl

@[simp, grind =] theorem periodicLift_neg_squaringDomain {Q₀ : Set ℂ}
    (z : FreeLoop (squaringDomain Q₀)) : (-z).periodicLift = -z.periodicLift := rfl

end FreeLoop

namespace TwistedLoop

instance instZero : Zero (TwistedLoop (univ : Set ℂ)) where
  zero := ⟨0, contDiff_const, fun _ ↦ by simp, fun _ ↦ mem_univ _⟩

instance instAdd : Add (TwistedLoop (univ : Set ℂ)) where
  add ξ η := ⟨fun t ↦ ξ t + η t, ξ.contDiff_toFun.add η.contDiff_toFun,
    fun t ↦ by dsimp only; rw [ξ.apply_add_one, η.apply_add_one, neg_add], fun _ ↦ mem_univ _⟩

instance instNeg : Neg (TwistedLoop (univ : Set ℂ)) where
  neg ξ := ⟨fun t ↦ -ξ t, ξ.contDiff_toFun.neg,
    fun t ↦ by dsimp only; rw [ξ.apply_add_one], fun _ ↦ mem_univ _⟩

instance instInvolutiveNeg : InvolutiveNeg (TwistedLoop (univ : Set ℂ)) where
  neg_neg ξ := by ext t; exact neg_neg (ξ t)

instance instSub : Sub (TwistedLoop (univ : Set ℂ)) where
  sub ξ η := ⟨fun t ↦ ξ t - η t, ξ.contDiff_toFun.sub η.contDiff_toFun,
    fun t ↦ by dsimp only; rw [ξ.apply_add_one, η.apply_add_one]; ring, fun _ ↦ mem_univ _⟩

@[simp, grind =] theorem zero_apply (t : ℝ) : (0 : TwistedLoop (univ : Set ℂ)) t = 0 := rfl
@[simp, grind =] theorem add_apply (ξ η : TwistedLoop (univ : Set ℂ)) (t : ℝ) :
    (ξ + η) t = ξ t + η t := rfl
@[simp, grind =] theorem neg_apply (ξ : TwistedLoop (univ : Set ℂ)) (t : ℝ) : (-ξ) t = -ξ t := rfl
@[simp, grind =] theorem sub_apply (ξ η : TwistedLoop (univ : Set ℂ)) (t : ℝ) :
    (ξ - η) t = ξ t - η t := rfl

/-- Involution $I : z \mapsto -z$ on `TwistedLoop (squaringPreimage S)`. -/
instance instNegSquaringPreimage {S : Set ℂ} : Neg (TwistedLoop (squaringPreimage S)) where
  neg z := ⟨fun t ↦ -z t, z.contDiff_toFun.neg,
    fun t ↦ by dsimp only; rw [z.apply_add_one], fun t ↦ by
      rw [mem_squaringPreimage, neg_sq]; exact mem_squaringPreimage.mp (z.apply_mem t)⟩

instance instInvolutiveNegSquaringPreimage {S : Set ℂ} :
    InvolutiveNeg (TwistedLoop (squaringPreimage S)) where
  neg_neg z := by ext t; exact neg_neg (z t)

@[simp, grind =] theorem neg_squaringPreimage_apply {S : Set ℂ}
    (z : TwistedLoop (squaringPreimage S)) (t : ℝ) : (-z) t = -z t := rfl

/-- Involution $I : z \mapsto -z$ on `TwistedLoop (squaringDomain Q₀)`. -/
instance instNegSquaringDomain {Q₀ : Set ℂ} : Neg (TwistedLoop (squaringDomain Q₀)) where
  neg z := ⟨fun t ↦ -z t, z.contDiff_toFun.neg,
    fun t ↦ by dsimp only; rw [z.apply_add_one],
    fun t ↦ neg_mem_squaringDomain_iff.mpr (z.apply_mem t)⟩

instance instInvolutiveNegSquaringDomain {Q₀ : Set ℂ} :
    InvolutiveNeg (TwistedLoop (squaringDomain Q₀)) where
  neg_neg z := by ext t; exact neg_neg (z t)

@[simp, grind =] theorem neg_squaringDomain_apply {Q₀ : Set ℂ}
    (z : TwistedLoop (squaringDomain Q₀)) (t : ℝ) : (-z) t = -z t := rfl

end TwistedLoop

/-- The blown-up untwisted free loop space
$\mathfrak{L^*Z}_0 = \{z \in \mathfrak{LZ}_0 : \|z\|_{L^2} \neq 0\}$. -/
@[ext]
structure BlownUpFreeLoop (Q₀ : Set ℂ) where
  /-- The underlying smooth loop in $\mathfrak{Z}_0 = \varsigma^{-1}(\mathfrak{Q}_0)$. -/
  toFreeLoop : FreeLoop (squaringPreimage Q₀)
  /-- Strict positivity of the $L^2$ norm-squared integral (`‖z‖ ≠ 0`). -/
  normSqIntegral_pos : 0 < normSqIntegral toFreeLoop.periodicLift

instance instCoeFunBlownUpFreeLoop {Q₀ : Set ℂ} :
    CoeFun (BlownUpFreeLoop Q₀) (fun _ ↦ UnitAddCircle → ℂ) where
  coe z := z.toFreeLoop

namespace BlownUpFreeLoop

/-- The `1`-periodic lift `ℝ → ℂ` of a blown-up free loop `z : BlownUpFreeLoop Q₀`. -/
def periodicLift {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : ℝ → ℂ := z.toFreeLoop.periodicLift

/-- Defining formula for `BlownUpFreeLoop.periodicLift`. -/
theorem periodicLift_def {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    z.periodicLift = z.toFreeLoop.periodicLift := rfl

@[simp] theorem coe_mk {Q₀ : Set ℂ} (f : FreeLoop (squaringPreimage Q₀))
    (hf : 0 < normSqIntegral f.periodicLift) :
    ((⟨f, hf⟩ : BlownUpFreeLoop Q₀) : UnitAddCircle → ℂ) = f := rfl

@[simp] theorem mk_apply {Q₀ : Set ℂ} (f : FreeLoop (squaringPreimage Q₀))
    (hf : 0 < normSqIntegral f.periodicLift) (t : UnitAddCircle) :
    (⟨f, hf⟩ : BlownUpFreeLoop Q₀) t = f t := rfl

@[simp, grind =] theorem periodicLift_apply {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (t : ℝ) :
    z.periodicLift t = z (t : UnitAddCircle) := rfl

@[simp, grind =] theorem periodicLift_toFreeLoop {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    z.toFreeLoop.periodicLift = z.periodicLift := rfl

theorem contMDiff_toFun {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ z :=
  z.toFreeLoop.contMDiff_toFun

theorem continuous {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : Continuous z := z.toFreeLoop.continuous

theorem contDiff_periodicLift {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    ContDiff ℝ ∞ z.periodicLift := z.toFreeLoop.contDiff_periodicLift

theorem periodic_periodicLift {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    Periodic z.periodicLift 1 := z.toFreeLoop.periodic_periodicLift

/-- Pointwise membership $z(t) \in \varsigma^{-1}(\mathfrak{Q}_0)$. -/
theorem apply_mem {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (t : UnitAddCircle) :
    z t ∈ squaringPreimage Q₀ := z.toFreeLoop.apply_mem t

@[simp] theorem apply_sq_mem {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (t : UnitAddCircle) :
    (z t) ^ 2 ∈ Q₀ := mem_squaringPreimage.mp (z.apply_mem t)

theorem periodicLift_mem {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (t : ℝ) :
    z.periodicLift t ∈ squaringPreimage Q₀ := z.toFreeLoop.periodicLift_mem t

theorem periodicLift_sq_mem {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (t : ℝ) :
    (z.periodicLift t) ^ 2 ∈ Q₀ := mem_squaringPreimage.mp (z.periodicLift_mem t)

theorem normSqIntegral_periodicLift_pos {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    0 < normSqIntegral z.periodicLift := z.normSqIntegral_pos

theorem normSqIntegral_periodicLift_ne_zero {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    normSqIntegral z.periodicLift ≠ 0 := z.normSqIntegral_pos.ne'

theorem l2Norm_periodicLift_ne_zero {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    l2Norm z.periodicLift ≠ 0 :=
  (normSqIntegral_pos_iff_l2Norm_ne_zero z.periodicLift).mp z.normSqIntegral_pos

/-- Equivalence of the defining condition `0 < normSqIntegral z.periodicLift` of
`BlownUpFreeLoop Q₀` with `l2Norm z.periodicLift ≠ 0`. -/
theorem normSqIntegral_pos_iff_l2Norm_periodicLift_ne_zero {Q₀ : Set ℂ}
    (z : FreeLoop (squaringPreimage Q₀)) :
    0 < normSqIntegral z.periodicLift ↔ l2Norm z.periodicLift ≠ 0 :=
  normSqIntegral_pos_iff_l2Norm_ne_zero z.periodicLift

/-- Construct a `BlownUpFreeLoop Q₀` from `l2Norm z.periodicLift ≠ 0`. -/
def ofL2NormNeZero {Q₀ : Set ℂ} (z : FreeLoop (squaringPreimage Q₀))
    (hz : l2Norm z.periodicLift ≠ 0) : BlownUpFreeLoop Q₀ where
  toFreeLoop := z
  normSqIntegral_pos := by exact (normSqIntegral_pos_iff_l2Norm_ne_zero z.periodicLift).mpr hz

@[simp, grind =] theorem ofL2NormNeZero_apply {Q₀ : Set ℂ} (z : FreeLoop (squaringPreimage Q₀))
    (hz : l2Norm z.periodicLift ≠ 0) (t : UnitAddCircle) : ofL2NormNeZero z hz t = z t := rfl

/-- The covering involution $I : \mathfrak{L^*Z}_0 \to \mathfrak{L^*Z}_0$, $z \mapsto -z$. -/
def neg {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : BlownUpFreeLoop Q₀ where
  toFreeLoop := -z.toFreeLoop
  normSqIntegral_pos := by
    rw [FreeLoop.periodicLift_neg_squaringPreimage, normSqIntegral_neg]
    exact z.normSqIntegral_pos

/-- Defining formula for `BlownUpFreeLoop.neg`. -/
theorem neg_def {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : z.neg.toFreeLoop = -z.toFreeLoop := rfl

instance instNeg {Q₀ : Set ℂ} : Neg (BlownUpFreeLoop Q₀) where neg := BlownUpFreeLoop.neg

instance instInvolutiveNeg {Q₀ : Set ℂ} : InvolutiveNeg (BlownUpFreeLoop Q₀) where
  neg_neg z := by ext t; exact _root_.neg_neg (z t)

@[simp] theorem neg_neg {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) : z.neg.neg = z := _root_.neg_neg z

@[simp, grind =] theorem neg_apply {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) (t : UnitAddCircle) :
    (-z) t = -z t := rfl

@[simp, grind =] theorem periodicLift_neg {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    (-z).periodicLift = -z.periodicLift := rfl

@[simp, grind =] theorem toFreeLoop_neg {Q₀ : Set ℂ} (z : BlownUpFreeLoop Q₀) :
    (-z).toFreeLoop = -z.toFreeLoop := rfl

/-- Canonical open-subset inclusion $\mathfrak{LZ} \hookrightarrow \mathfrak{L^*Z}_0$. -/
def ofFreeLoop {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) : BlownUpFreeLoop Q₀ where
  toFreeLoop := z.map_subset (squaringDomain_subset_squaringPreimage Q₀)
  normSqIntegral_pos := by
    rw [FreeLoop.periodicLift_map_subset]
    exact normSqIntegral_pos_of_ne_zero z.contDiff_periodicLift.continuous
      fun τ ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem τ)).2

/-- Defining formula for `BlownUpFreeLoop.ofFreeLoop`. -/
theorem ofFreeLoop_def {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    (ofFreeLoop z).toFreeLoop = z.map_subset (squaringDomain_subset_squaringPreimage Q₀) := rfl

@[simp, grind =] theorem ofFreeLoop_apply {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀))
    (t : UnitAddCircle) : ofFreeLoop z t = z t := rfl

@[simp, grind =] theorem periodicLift_ofFreeLoop {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    (ofFreeLoop z).periodicLift = z.periodicLift := rfl

theorem ofFreeLoop_injective {Q₀ : Set ℂ} : Function.Injective (ofFreeLoop (Q₀ := Q₀)) :=
  fun _ _ h ↦ by ext t; exact congrArg (fun w : BlownUpFreeLoop Q₀ ↦ w t) h

@[simp] theorem ofFreeLoop_neg {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    ofFreeLoop (-z) = -ofFreeLoop z := by ext t; rfl

end BlownUpFreeLoop

/-- The blown-up twisted loop space
$\mathfrak{L^*_-Z}_0 = \{z \in \mathfrak{L}_-\mathfrak{Z}_0 : \|z\|_{L^2} > 0\}$. -/
@[ext]
structure BlownUpTwistedLoop (Q₀ : Set ℂ) where
  /-- The underlying `1`-antiperiodic smooth loop in $\mathfrak{Z}_0$. -/
  toTwistedLoop : TwistedLoop (squaringPreimage Q₀)
  /-- Strict positivity of the $L^2$ norm-squared integral (`‖z‖ > 0`). -/
  normSqIntegral_pos : 0 < normSqIntegral toTwistedLoop

instance instCoeFunBlownUpTwistedLoop {Q₀ : Set ℂ} :
    CoeFun (BlownUpTwistedLoop Q₀) (fun _ ↦ ℝ → ℂ) where
  coe z := z.toTwistedLoop

namespace BlownUpTwistedLoop

@[simp] theorem coe_mk {Q₀ : Set ℂ} (f : TwistedLoop (squaringPreimage Q₀))
    (hf : 0 < normSqIntegral f) : ((⟨f, hf⟩ : BlownUpTwistedLoop Q₀) : ℝ → ℂ) = f := rfl

@[simp] theorem mk_apply {Q₀ : Set ℂ} (f : TwistedLoop (squaringPreimage Q₀))
    (hf : 0 < normSqIntegral f) (t : ℝ) : (⟨f, hf⟩ : BlownUpTwistedLoop Q₀) t = f t := rfl

theorem contDiff_toFun {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) : ContDiff ℝ ∞ z :=
  z.toTwistedLoop.contDiff_toFun

theorem continuous {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) : Continuous z :=
  z.toTwistedLoop.continuous

theorem antiperiodic {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) : Antiperiodic z 1 :=
  z.toTwistedLoop.antiperiodic

@[grind =] theorem apply_add_one {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) (t : ℝ) :
    z (t + 1) = -z t := z.toTwistedLoop.apply_add_one t

@[grind =] theorem norm_add_one {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) (t : ℝ) :
    ‖z (t + 1)‖ = ‖z t‖ := z.toTwistedLoop.norm_add_one t

@[grind =] theorem sq_add_one {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) (t : ℝ) :
    (z (t + 1)) ^ 2 = (z t) ^ 2 := z.toTwistedLoop.sq_add_one t

/-- Pointwise membership $z(t) \in \varsigma^{-1}(\mathfrak{Q}_0)$. -/
theorem apply_mem {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) (t : ℝ) :
    z t ∈ squaringPreimage Q₀ := z.toTwistedLoop.apply_mem t

@[simp] theorem apply_sq_mem {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) (t : ℝ) :
    (z t) ^ 2 ∈ Q₀ := mem_squaringPreimage.mp (z.apply_mem t)

theorem normSqIntegral_ne_zero {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    normSqIntegral z ≠ 0 := z.normSqIntegral_pos.ne'

theorem l2Norm_ne_zero {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    l2Norm z ≠ 0 := (normSqIntegral_pos_iff_l2Norm_ne_zero z).mp z.normSqIntegral_pos

/-- Equivalence of `0 < normSqIntegral z` and `l2Norm z ≠ 0` on `TwistedLoop (squaringPreimage Q₀)`.
-/
theorem normSqIntegral_pos_iff_l2Norm_twisted_ne_zero {Q₀ : Set ℂ}
    (z : TwistedLoop (squaringPreimage Q₀)) :
    0 < normSqIntegral z ↔ l2Norm z ≠ 0 :=
  normSqIntegral_pos_iff_l2Norm_ne_zero z

/-- Construct a `BlownUpTwistedLoop Q₀` from `l2Norm z ≠ 0`. -/
def ofL2NormNeZero {Q₀ : Set ℂ} (z : TwistedLoop (squaringPreimage Q₀))
    (hz : l2Norm z ≠ 0) : BlownUpTwistedLoop Q₀ where
  toTwistedLoop := z
  normSqIntegral_pos := by exact (normSqIntegral_pos_iff_l2Norm_ne_zero z).mpr hz

@[simp, grind =] theorem ofL2NormNeZero_apply {Q₀ : Set ℂ} (z : TwistedLoop (squaringPreimage Q₀))
    (hz : l2Norm z ≠ 0) (t : ℝ) : ofL2NormNeZero z hz t = z t := rfl

/-- The covering involution $I : \mathfrak{L^*_-Z}_0 \to \mathfrak{L^*_-Z}_0$, $z \mapsto -z$. -/
def neg {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) : BlownUpTwistedLoop Q₀ where
  toTwistedLoop := -z.toTwistedLoop
  normSqIntegral_pos := by
    change 0 < normSqIntegral (-⇑z.toTwistedLoop)
    rw [normSqIntegral_neg]
    exact z.normSqIntegral_pos

/-- Defining formula for `BlownUpTwistedLoop.neg`. -/
theorem neg_def {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    z.neg.toTwistedLoop = -z.toTwistedLoop := rfl

instance instNeg {Q₀ : Set ℂ} : Neg (BlownUpTwistedLoop Q₀) where neg := BlownUpTwistedLoop.neg

instance instInvolutiveNeg {Q₀ : Set ℂ} : InvolutiveNeg (BlownUpTwistedLoop Q₀) where
  neg_neg z := by ext t; exact _root_.neg_neg (z t)

@[simp] theorem neg_neg {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) : z.neg.neg = z :=
  _root_.neg_neg z

@[simp, grind =] theorem neg_apply {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) (t : ℝ) :
    (-z) t = -z t := rfl

/-- Coercion to `ℝ → ℂ` commutes with negation. -/
theorem coe_neg {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    ((-z : BlownUpTwistedLoop Q₀) : ℝ → ℂ) = -z := rfl

@[simp, grind =] theorem toTwistedLoop_neg {Q₀ : Set ℂ} (z : BlownUpTwistedLoop Q₀) :
    (-z).toTwistedLoop = -z.toTwistedLoop := rfl

/-- Canonical open-subset inclusion $\mathfrak{L}_-\mathfrak{Z} \hookrightarrow
\mathfrak{L^*_-Z}_0$. -/
def ofTwistedLoop {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) : BlownUpTwistedLoop Q₀ where
  toTwistedLoop := z.map_subset (squaringDomain_subset_squaringPreimage Q₀)
  normSqIntegral_pos := by
    exact normSqIntegral_pos_of_ne_zero z.continuous
      fun τ ↦ (mem_squaringDomain_iff.mp (z.apply_mem τ)).2

/-- Defining formula for `BlownUpTwistedLoop.ofTwistedLoop`. -/
theorem ofTwistedLoop_def {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    (ofTwistedLoop z).toTwistedLoop = z.map_subset (squaringDomain_subset_squaringPreimage Q₀) :=
  rfl

@[simp, grind =] theorem ofTwistedLoop_apply {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀))
    (t : ℝ) : ofTwistedLoop z t = z t := rfl

@[simp] theorem coe_ofTwistedLoop {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    ((ofTwistedLoop z : BlownUpTwistedLoop Q₀) : ℝ → ℂ) = z := rfl

theorem ofTwistedLoop_injective {Q₀ : Set ℂ} :
    Function.Injective (ofTwistedLoop (Q₀ := Q₀)) := fun _ _ h ↦ by
  ext t; exact congrArg (fun w : BlownUpTwistedLoop Q₀ ↦ w t) h

@[simp] theorem ofTwistedLoop_neg {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    ofTwistedLoop (-z) = -ofTwistedLoop z := by ext t; rfl

end BlownUpTwistedLoop

/-! ### 3. Loop Blow-Up Map $\Sigma$ on Untwisted and Twisted Loops -/

/-- The loop blow-up map $\Sigma : \mathfrak{LZ} \to \mathfrak{LQ}$, sending a noncollisional
untwisted loop $z$ to $q_z(t) = z(\tau_z(t))^2$. -/
noncomputable def loopBlowUp {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    FreeLoop (puncturedDomain Q₀) :=
  FreeLoop.ofPeriodic (blownUpCurve z.periodicLift)
    (by
      exact contDiff_blownUpCurve_of_ne_zero z.contDiff_periodicLift
        (fun s ↦ by rw [z.periodic_periodicLift s])
        (fun τ ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem τ)).2))
    (by
      have hne : ∀ τ, z.periodicLift τ ≠ 0 :=
        fun τ ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem τ)).2
      exact periodic_blownUpCurve_of_periodic z.contDiff_periodicLift z.periodic_periodicLift
        (normSqIntegral_pos_of_ne_zero z.contDiff_periodicLift.continuous hne)
        (finite_zeros_of_ne_zero hne))
    (by
      intro t
      rw [blownUpCurve_apply, ← mem_squaringDomain_iff_puncturedDomain]
      exact z.periodicLift_mem (reparamInvLift z.periodicLift t))

@[simp, grind =]
theorem periodicLift_loopBlowUp {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    (loopBlowUp z).periodicLift = blownUpCurve z.periodicLift := rfl

@[simp, grind =]
theorem loopBlowUp_coe {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) (t : ℝ) :
    loopBlowUp z (t : UnitAddCircle) = blownUpCurve z.periodicLift t := rfl

/-- Defining formula for `loopBlowUp`. -/
theorem loopBlowUp_def {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) (t : ℝ) :
    loopBlowUp z (t : UnitAddCircle) =
      (z.periodicLift (reparamInvLift z.periodicLift t)) ^ 2 := by
  rw [loopBlowUp_coe, blownUpCurve_apply]

/-- Involution invariance $\Sigma(-z) = \Sigma(z)$ on $\mathfrak{LZ}$. -/
@[simp]
theorem loopBlowUp_neg {Q₀ : Set ℂ} (z : FreeLoop (squaringDomain Q₀)) :
    loopBlowUp (-z) = loopBlowUp z := by
  ext t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp

/-- The loop blow-up map $\Sigma : \mathfrak{L}_-\mathfrak{Z} \to \mathfrak{LQ}$ on noncollisional
twisted (`1`-antiperiodic) loops, defined by $q_z(t) = z(\tau_z(t))^2$. -/
noncomputable def twistedLoopBlowUp {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    FreeLoop (puncturedDomain Q₀) :=
  FreeLoop.ofPeriodic (blownUpCurve z)
    (by
      exact contDiff_blownUpCurve_of_ne_zero z.contDiff_toFun z.norm_add_one
        (fun τ ↦ (mem_squaringDomain_iff.mp (z.apply_mem τ)).2))
    (by
      have hne : ∀ τ, z τ ≠ 0 := fun τ ↦ (mem_squaringDomain_iff.mp (z.apply_mem τ)).2
      exact periodic_blownUpCurve_of_antiperiodic z.contDiff_toFun z.antiperiodic
        (normSqIntegral_pos_of_ne_zero z.continuous hne) (finite_zeros_of_ne_zero hne))
    (by
      intro t
      rw [blownUpCurve_apply, ← mem_squaringDomain_iff_puncturedDomain]
      exact z.apply_mem (reparamInvLift z t))

@[simp, grind =]
theorem periodicLift_twistedLoopBlowUp {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    (twistedLoopBlowUp z).periodicLift = blownUpCurve z := rfl

@[simp, grind =]
theorem twistedLoopBlowUp_coe {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) (t : ℝ) :
    twistedLoopBlowUp z (t : UnitAddCircle) = blownUpCurve z t := rfl

/-- Defining formula for `twistedLoopBlowUp`. -/
theorem twistedLoopBlowUp_def {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) (t : ℝ) :
    twistedLoopBlowUp z (t : UnitAddCircle) = (z (reparamInvLift z t)) ^ 2 := by
  rw [twistedLoopBlowUp_coe, blownUpCurve_apply]

/-- Involution invariance $\Sigma(-z) = \Sigma(z)$ on $\mathfrak{L}_-\mathfrak{Z}$. -/
@[simp]
theorem twistedLoopBlowUp_neg {Q₀ : Set ℂ} (z : TwistedLoop (squaringDomain Q₀)) :
    twistedLoopBlowUp (-z) = twistedLoopBlowUp z := by
  ext t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hneg : ((-z : TwistedLoop (squaringDomain Q₀)) : ℝ → ℂ) = -z := rfl
  simp [hneg]

/-! ### 4. Blown-Up Action Functional $\mathcal{F}$ and Action Pullback Theorems -/

private lemma deriv_neg_fun (f : ℝ → ℂ) : deriv (-f) = -deriv f :=
  funext fun _ ↦ deriv.neg

/-- Kinetic part $\mathcal{K}(z) = 2\|z\|_{L^2}^2 \|z'\|_{L^2}^2$ of the blown-up action
functional. -/
noncomputable def kineticPart (z : ℝ → ℂ) : ℝ :=
  2 * normSqIntegral z * normSqIntegral (deriv z)

/-- Defining formula for `kineticPart`. -/
theorem kineticPart_def (z : ℝ → ℂ) :
    kineticPart z = 2 * normSqIntegral z * normSqIntegral (deriv z) := rfl

@[simp]
theorem kineticPart_neg (z : ℝ → ℂ) :
    kineticPart (-z) = kineticPart z := by
  rw [kineticPart_def, kineticPart_def, normSqIntegral_neg, deriv_neg_fun, normSqIntegral_neg]

/-- Evaluation of the pulled-back `1`-form $\varsigma^* A$ under complex squaring
$\varsigma(w) = w^2$: $(\varsigma^* A)_w(v) = A_{w^2}(2 w v)$. -/
@[simp, grind =]
theorem pullbackOneForm_complexSquaring_apply (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (w : ℂ) (v : Fin 1 → ℂ) :
    pullbackOneForm complexSquaring A w v = A (w ^ 2) ![2 * w * v 0] := by
  have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w :=
    (hasDerivAt_pow 2 w).congr_deriv (by ring)
  have hfderiv : fderiv ℝ complexSquaring w =
      (ContinuousLinearMap.toSpanSingleton ℂ (2 * w)).restrictScalars ℝ := by
    have hfun : complexSquaring = fun z : ℂ ↦ z ^ 2 := funext complexSquaring_def
    rw [hfun]
    exact (hsq.hasFDerivAt.restrictScalars ℝ).fderiv
  change ((A (complexSquaring w)).compContinuousLinearMap (fderiv ℝ complexSquaring w)) v =
    A (w ^ 2) ![2 * w * v 0]
  rw [complexSquaring_apply, hfderiv, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  dsimp
  ring

/-- Magnetic part $\mathcal{A}(z) = \int_0^1 A_{z(\tau)^2}(2 z(\tau) z'(\tau))\,d\tau =
\int_{S^1} z^*\varsigma^* A$ of the blown-up action functional. -/
noncomputable def magneticPart (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (z : ℝ → ℂ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, A ((z τ) ^ 2) ![2 * z τ * deriv z τ]

/-- Defining formula for `magneticPart`. -/
theorem magneticPart_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (z : ℝ → ℂ) :
    magneticPart A z = ∫ τ in (0 : ℝ)..1, A ((z τ) ^ 2) ![2 * z τ * deriv z τ] := rfl

/-- Geometric pullback expression $\mathcal{A}(z) = \int_0^1 (\varsigma^* A)_{z(\tau)}(z'(\tau))\,
d\tau$ in terms of `pullbackOneForm complexSquaring A`. -/
theorem magneticPart_eq_pullbackOneForm (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (z : ℝ → ℂ) :
    magneticPart A z =
      ∫ τ in (0 : ℝ)..1, pullbackOneForm complexSquaring A (z τ) ![deriv z τ] := by
  rw [magneticPart_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [pullbackOneForm_complexSquaring_apply, Matrix.cons_val_zero]

@[simp]
theorem magneticPart_neg (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (z : ℝ → ℂ) :
    magneticPart A (-z) = magneticPart A z := by
  rw [magneticPart_def, magneticPart_def, deriv_neg_fun]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [Pi.neg_apply, neg_sq]
  congr 1
  ext i
  fin_cases i
  dsimp
  ring

/-- Coulomb part $\mathcal{C}(z) = \|z\|_{L^2}^{-2}$ of the blown-up action functional. -/
noncomputable def coulombPart (z : ℝ → ℂ) : ℝ :=
  (normSqIntegral z)⁻¹

/-- Defining formula for `coulombPart`. -/
theorem coulombPart_def (z : ℝ → ℂ) :
    coulombPart z = (normSqIntegral z)⁻¹ := rfl

@[simp]
theorem coulombPart_neg (z : ℝ → ℂ) :
    coulombPart (-z) = coulombPart z := by
  rw [coulombPart_def, coulombPart_def, normSqIntegral_neg]

/-- Electric part $\mathcal{E}(z) = \|z\|_{L^2}^{-2} \int_0^1 E_{t_z(\tau)}(z(\tau)^2)
|z(\tau)|^2\,d\tau$ of the blown-up action functional. -/
noncomputable def electricPart (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) : ℝ :=
  (normSqIntegral z)⁻¹ *
    ∫ τ in (0 : ℝ)..1, E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) * ‖z τ‖ ^ 2

/-- Defining formula for `electricPart`. -/
theorem electricPart_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    electricPart E z =
      (normSqIntegral z)⁻¹ *
        ∫ τ in (0 : ℝ)..1, E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) * ‖z τ‖ ^ 2 := rfl

@[simp]
theorem electricPart_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    electricPart E (-z) = electricPart E z := by
  simp [electricPart_def]

/-- The regularized blown-up action functional
$\mathcal{F}(z) = \mathcal{K}(z) + \mathcal{A}(z) + \mathcal{C}(z) - \mathcal{E}(z)$, extending
$\Sigma^*\mathfrak{F}$ smoothly across collisions to $\mathfrak{L^*Z}_0 \cup
\mathfrak{L^*_-Z}_0$. -/
noncomputable def blownUpAction (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) : ℝ :=
  kineticPart z + magneticPart A z + coulombPart z - electricPart E z

/-- Defining formula for `blownUpAction`. -/
theorem blownUpAction_def (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    blownUpAction A E z =
      kineticPart z + magneticPart A z + coulombPart z - electricPart E z := rfl

/-- Involution invariance $\mathcal{F}(-z) = \mathcal{F}(z)$ of the blown-up action functional. -/
@[simp]
theorem blownUpAction_neg (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    blownUpAction A E (-z) = blownUpAction A E z := by
  simp [blownUpAction_def]

private lemma starkZeemanAction_eq_blownUpAction_of_periodicLift {Q₀ : Set ℂ}
    (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hm : ∀ τ, z τ ∈ squaringDomain Q₀)
    (q : FreeLoop (puncturedDomain Q₀)) (hq : q.periodicLift = blownUpCurve z) :
    starkZeemanAction A E q = blownUpAction A E z := by
  have hne : ∀ τ, z τ ≠ 0 := fun τ ↦ (mem_squaringDomain_iff.mp (hm τ)).2
  have hpos : 0 < normSqIntegral z := normSqIntegral_pos_of_ne_zero hz.continuous hne
  have hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite := finite_zeros_of_ne_zero hne
  have hkin := integral_norm_deriv_blownUpCurve_sq hz hper hpos hfin
  have hcoul := integral_inv_norm_blownUpCurve hz hper hpos hfin
  have hE_contOn : ContinuousOn (uncurry E) (Q₀ ×ˢ univ) := by
    rw [isSmoothElectricPotential_def] at hE
    exact hE.continuousOn
  have hpair_cont : Continuous (fun t : ℝ ↦ (blownUpCurve z t, (t : UnitAddCircle))) :=
    (contDiff_blownUpCurve_of_ne_zero hz hper hne).continuous.prodMk
      (AddCircle.contMDiff_coe (1 : ℝ) ∞).continuous
  have hE_cont : Continuous (fun t : ℝ ↦ E (blownUpCurve z t) (t : UnitAddCircle)) :=
    hE_contOn.comp_continuous hpair_cont fun t ↦
      ⟨by rw [blownUpCurve_apply]; exact (mem_squaringDomain_iff.mp (hm _)).1, trivial⟩
  have hkin_div : IntervalIntegrable (fun t ↦ ‖deriv (blownUpCurve z) t‖ ^ 2 / 2) volume 0 1 :=
    hkin.1.div_const 2
  have helec_int :
      IntervalIntegrable (fun t : ℝ ↦ E (blownUpCurve z t) (t : UnitAddCircle)) volume 0 1 :=
    hE_cont.intervalIntegrable 0 1
  have hq_lift : (fun s : ℝ ↦ q s) = blownUpCurve z := hq
  have hq_eval : ∀ t : ℝ, q (t : UnitAddCircle) = blownUpCurve z t := fun t ↦ congrFun hq t
  rw [starkZeemanAction_def]
  simp_rw [hq_lift, hq_eval]
  rw [intervalIntegral.integral_sub (hkin_div.add hcoul.1) helec_int,
    intervalIntegral.integral_add hkin_div hcoul.1, intervalIntegral.integral_div, hkin.2,
    ← normSqIntegral_def, hcoul.2,
    integral_timeFunc_blownUpCurve hz hper hpos hfin (fun t w ↦ E w (t : UnitAddCircle)),
    integral_oneForm_blownUpCurve hz hper hne A,
    blownUpAction_def, kineticPart_def, magneticPart_def, coulombPart_def, electricPart_def]
  ring

/-- **Action pullback theorem on untwisted loops**: for every smooth electric potential $E$ on
$\mathfrak{Q}_0 \times S^1$ and every noncollisional loop $z \in \mathfrak{LZ}$,
$\mathfrak{F}(\Sigma(z)) = \mathcal{F}(z)$. -/
theorem starkZeemanAction_loopBlowUp {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : FreeLoop (squaringDomain Q₀)) :
    starkZeemanAction A E (loopBlowUp z) = blownUpAction A E z.periodicLift :=
  starkZeemanAction_eq_blownUpAction_of_periodicLift A hE z.periodicLift
    z.contDiff_periodicLift (fun s ↦ by rw [z.periodic_periodicLift s]) z.periodicLift_mem
    (loopBlowUp z) (periodicLift_loopBlowUp z)

/-- **Action pullback theorem on twisted loops**: for every smooth electric potential $E$ on
$\mathfrak{Q}_0 \times S^1$ and every noncollisional twisted loop
$z \in \mathfrak{L}_-\mathfrak{Z}$, $\mathfrak{F}(\Sigma(z)) = \mathcal{F}(z)$. -/
theorem starkZeemanAction_twistedLoopBlowUp {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : TwistedLoop (squaringDomain Q₀)) :
    starkZeemanAction A E (twistedLoopBlowUp z) = blownUpAction A E z :=
  starkZeemanAction_eq_blownUpAction_of_periodicLift A hE z z.contDiff_toFun z.norm_add_one
    z.apply_mem (twistedLoopBlowUp z) (periodicLift_twistedLoopBlowUp z)

/-! ### 5. Variation Openness, Critical Points, and Regularized / Unregularized Delay Equations -/

/-- Openness of the blown-up untwisted loop space $\mathfrak{L^*Z}_0$ along any smooth variation
$\zeta \in \mathfrak{L}\mathbb{C}$: for $z \in \mathfrak{L^*Z}_0$ and open $\mathfrak{Q}_0$,
there exists $\delta > 0$ such that for $|s| < \delta$, $z + s\zeta$ stays in
$\mathfrak{Z}_0 = \varsigma^{-1}(\mathfrak{Q}_0)$ and maintains positive $L^2$ norm. -/
theorem exists_pos_forall_blownUpFreeLoop_variation {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (z : BlownUpFreeLoop Q₀) (ζ : FreeLoop (univ : Set ℂ)) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ →
      (∀ τ : UnitAddCircle, z τ + (s : ℂ) * ζ τ ∈ squaringPreimage Q₀) ∧
        0 < normSqIntegral (fun τ : ℝ ↦ z.periodicLift τ + (s : ℂ) * ζ.periodicLift τ) := by
  obtain ⟨δ₁, hδ₁, hmem⟩ :=
    exists_pos_forall_variation_mem (isOpen_squaringPreimage hQ₀) z.toFreeLoop ζ
  let φ : ℝ → ℝ := fun s ↦
    normSqIntegral (fun τ : ℝ ↦ z.periodicLift τ + (s : ℂ) * ζ.periodicLift τ)
  have hφ_cont : Continuous φ := by
    have heq : φ = fun s : ℝ ↦ normSqIntegral z.periodicLift +
        2 * s * l2Inner z.periodicLift ζ.periodicLift +
        s ^ 2 * normSqIntegral ζ.periodicLift :=
      funext (normSqIntegral_add_mul z.contDiff_periodicLift.continuous
        ζ.contDiff_periodicLift.continuous)
    rw [heq]
    fun_prop
  have hφ0 : 0 < φ 0 := by
    dsimp only [φ]
    simp only [ofReal_zero, zero_mul, add_zero]
    exact z.normSqIntegral_pos
  obtain ⟨δ₂, hδ₂, hpos⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hφ_cont) 0 hφ0
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ⟨hmem s (hs.trans_le (min_le_left _ _)), ?_⟩⟩
  exact hpos (by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _))

/-- Openness of the blown-up twisted loop space $\mathfrak{L^*_-Z}_0$ along any smooth
`1`-antiperiodic variation $\zeta \in \mathfrak{L}_-\mathbb{C}$: for $z \in \mathfrak{L^*_-Z}_0$
and open $\mathfrak{Q}_0$, there exists $\delta > 0$ such that for $|s| < \delta$, $z + s\zeta$
stays in $\mathfrak{Z}_0$ for all $\tau \in \mathbb{R}$ and maintains positive $L^2$ norm. -/
theorem exists_pos_forall_blownUpTwistedLoop_variation {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (z : BlownUpTwistedLoop Q₀) (ζ : TwistedLoop (univ : Set ℂ)) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ →
      (∀ τ : ℝ, z τ + (s : ℂ) * ζ τ ∈ squaringPreimage Q₀) ∧
        0 < normSqIntegral (fun τ : ℝ ↦ z τ + (s : ℂ) * ζ τ) := by
  let S : Set (ℝ × ℝ) := {p | z p.2 + (p.1 : ℂ) * ζ p.2 ∈ squaringPreimage Q₀}
  have hS_open : IsOpen S :=
    (isOpen_squaringPreimage hQ₀).preimage ((z.continuous.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul (ζ.continuous.comp continuous_snd)))
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ S := by
    rintro ⟨s, τ⟩ ⟨hs, _⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    simp [S]
  obtain ⟨V, W, hV_open, _, h0V, hIccW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hS_open hsub
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (mem_singleton 0))
  let φ : ℝ → ℝ := fun s ↦ normSqIntegral (fun τ : ℝ ↦ z τ + (s : ℂ) * ζ τ)
  have hφ_cont : Continuous φ := by
    have heq : φ = fun s : ℝ ↦
        normSqIntegral z + 2 * s * l2Inner z ζ + s ^ 2 * normSqIntegral ζ :=
      funext (normSqIntegral_add_mul z.continuous ζ.continuous)
    rw [heq]
    fun_prop
  have hφ0 : 0 < φ 0 := by
    dsimp only [φ]
    simp only [ofReal_zero, zero_mul, add_zero]
    exact z.normSqIntegral_pos
  obtain ⟨δ₂, hδ₂, hpos⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hφ_cont) 0 hφ0
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ⟨fun τ ↦ ?_, ?_⟩⟩
  · have hper_sq : Periodic (fun u : ℝ ↦ (z u + (s : ℂ) * ζ u) ^ 2) 1 := fun u ↦ by
      dsimp only
      rw [z.apply_add_one, ζ.apply_add_one]
      ring
    have hmem_fract : (s, Int.fract τ) ∈ S :=
      hVW ⟨hball (by simpa [Real.dist_eq] using hs.trans_le (min_le_left _ _)),
        hIccW ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩⟩
    change z (Int.fract τ) + (s : ℂ) * ζ (Int.fract τ) ∈ squaringPreimage Q₀ at hmem_fract
    rw [mem_squaringPreimage] at hmem_fract ⊢
    have hshift : (z (τ - (⌊τ⌋ : ℝ)) + (s : ℂ) * ζ (τ - (⌊τ⌋ : ℝ))) ^ 2 =
        (z τ + (s : ℂ) * ζ τ) ^ 2 := by
      simpa using hper_sq.sub_zsmul_eq (x := τ) ⌊τ⌋
    rwa [Int.fract, hshift] at hmem_fract
  · exact hpos (by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _))

/-- Critical points of the blown-up action functional $\mathcal{F}$ on $\mathfrak{L^*Z}_0$:
$\left.\frac{d}{ds}\right|_{s=0} \mathcal{F}(z + s\zeta) = 0$ for every smooth loop variation
$\zeta \in \mathfrak{L}\mathbb{C}$. -/
def IsCriticalPointBlownUpAction {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpFreeLoop Q₀) : Prop :=
  ∀ ζ : FreeLoop (univ : Set ℂ),
    HasDerivAt
      (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z.periodicLift τ + (s : ℂ) * ζ.periodicLift τ))
      0 0

/-- Defining formula for `IsCriticalPointBlownUpAction`. -/
theorem isCriticalPointBlownUpAction_def {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpFreeLoop Q₀) :
    IsCriticalPointBlownUpAction A E z =
      ∀ ζ : FreeLoop (univ : Set ℂ),
        HasDerivAt
          (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z.periodicLift τ + (s : ℂ) * ζ.periodicLift τ))
          0 0 := rfl

private lemma isCriticalPointBlownUpAction_neg_of {Q₀ : Set ℂ}
    (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (E : ℂ → UnitAddCircle → ℝ) {z : BlownUpFreeLoop Q₀}
    (hz : IsCriticalPointBlownUpAction A E z) :
    IsCriticalPointBlownUpAction A E (-z) := by
  intro ζ
  have hfun :
      (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ (-z).periodicLift τ + (s : ℂ) * ζ.periodicLift τ)) =
      fun s : ℝ ↦
        blownUpAction A E (fun τ ↦ z.periodicLift τ + (s : ℂ) * (-ζ).periodicLift τ) := by
    ext s
    have hpt : (fun τ ↦ (-z).periodicLift τ + (s : ℂ) * ζ.periodicLift τ) =
        -(fun τ ↦ z.periodicLift τ + (s : ℂ) * (-ζ).periodicLift τ) := by
      ext τ
      simp only [BlownUpFreeLoop.periodicLift_neg, FreeLoop.periodicLift_neg, Pi.neg_apply]
      ring
    rw [hpt, blownUpAction_neg]
  rw [hfun]
  exact hz (-ζ)

/-- Involution symmetry of critical points on $\mathfrak{L^*Z}_0$: $-z$ is a critical point of
$\mathcal{F}$ if and only if $z$ is. -/
@[simp]
theorem isCriticalPointBlownUpAction_neg_iff {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpFreeLoop Q₀) :
    IsCriticalPointBlownUpAction A E (-z) ↔ IsCriticalPointBlownUpAction A E z :=
  ⟨fun h ↦ by simpa using isCriticalPointBlownUpAction_neg_of A E h,
    isCriticalPointBlownUpAction_neg_of A E⟩

/-- Critical points of the blown-up action functional $\mathcal{F}$ on the twisted loop space
$\mathfrak{L^*_-Z}_0$: $\left.\frac{d}{ds}\right|_{s=0} \mathcal{F}(z + s\zeta) = 0$ for every
smooth `1`-antiperiodic variation $\zeta \in \mathfrak{L}_-\mathbb{C}$. -/
def IsTwistedCriticalPointBlownUpAction {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpTwistedLoop Q₀) : Prop :=
  ∀ ζ : TwistedLoop (univ : Set ℂ),
    HasDerivAt (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z τ + (s : ℂ) * ζ τ)) 0 0

/-- Defining formula for `IsTwistedCriticalPointBlownUpAction`. -/
theorem isTwistedCriticalPointBlownUpAction_def {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpTwistedLoop Q₀) :
    IsTwistedCriticalPointBlownUpAction A E z =
      ∀ ζ : TwistedLoop (univ : Set ℂ),
        HasDerivAt (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z τ + (s : ℂ) * ζ τ)) 0 0 := rfl

private lemma isTwistedCriticalPointBlownUpAction_neg_of {Q₀ : Set ℂ}
    (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (E : ℂ → UnitAddCircle → ℝ) {z : BlownUpTwistedLoop Q₀}
    (hz : IsTwistedCriticalPointBlownUpAction A E z) :
    IsTwistedCriticalPointBlownUpAction A E (-z) := by
  intro ζ
  have hfun : (fun s : ℝ ↦ blownUpAction A E (fun τ ↦ (-z) τ + (s : ℂ) * ζ τ)) =
      fun s : ℝ ↦ blownUpAction A E (fun τ ↦ z τ + (s : ℂ) * (-ζ) τ) := by
    ext s
    have hpt : (fun τ ↦ (-z) τ + (s : ℂ) * ζ τ) = -(fun τ ↦ z τ + (s : ℂ) * (-ζ) τ) := by
      ext τ
      simp only [BlownUpTwistedLoop.neg_apply, TwistedLoop.neg_apply, Pi.neg_apply]
      ring
    rw [hpt, blownUpAction_neg]
  rw [hfun]
  exact hz (-ζ)

/-- Involution symmetry of critical points on $\mathfrak{L^*_-Z}_0$: $-z$ is a critical point of
$\mathcal{F}$ if and only if $z$ is. -/
@[simp]
theorem isTwistedCriticalPointBlownUpAction_neg_iff {Q₀ : Set ℂ}
    (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpTwistedLoop Q₀) :
    IsTwistedCriticalPointBlownUpAction A E (-z) ↔ IsTwistedCriticalPointBlownUpAction A E z :=
  ⟨fun h ↦ by simpa using isTwistedCriticalPointBlownUpAction_neg_of A E h,
    isTwistedCriticalPointBlownUpAction_neg_of A E⟩

/-- Auxiliary electric functional
$\mathcal{E}^1(z) = \frac{1}{\|z\|_{L^2}^4} \int_0^1 \left(\int_0^\sigma |z(s)|^2\,ds\right)
\dot{E}_{t_z(\sigma)}(z(\sigma)^2) |z(\sigma)|^2\,d\sigma$. -/
noncomputable def electricAuxPart (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) : ℝ :=
  (normSqIntegral z ^ 2)⁻¹ *
    ∫ σ in (0 : ℝ)..1,
      (∫ s in (0 : ℝ)..σ, ‖z s‖ ^ 2) *
        timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2

/-- Defining formula for `electricAuxPart`. -/
theorem electricAuxPart_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    electricAuxPart E z =
      (normSqIntegral z ^ 2)⁻¹ *
        ∫ σ in (0 : ℝ)..1,
          (∫ s in (0 : ℝ)..σ, ‖z s‖ ^ 2) *
            timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 := rfl

@[simp]
theorem electricAuxPart_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    electricAuxPart E (-z) = electricAuxPart E z := by
  simp [electricAuxPart_def]

/-- First auxiliary electric vector field
$\varepsilon_1(z)(\tau) = \frac{1}{\|z\|_{L^2}^2}
\left(\int_\tau^1 \dot{E}_{t_z(\sigma)}(z(\sigma)^2) |z(\sigma)|^2\,d\sigma\right) z(\tau)$. -/
noncomputable def epsilonField1 (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (((normSqIntegral z)⁻¹ *
    ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 : ℝ) : ℂ) * z τ

/-- Defining formula for `epsilonField1`. -/
theorem epsilonField1_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField1 E z τ =
      (((normSqIntegral z)⁻¹ *
        ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 : ℝ) : ℂ) *
        z τ := rfl

theorem epsilonField1_apply (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField1 E z τ =
      (((normSqIntegral z)⁻¹ *
        ∫ σ in τ..1, timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2 : ℝ) : ℂ) *
        z τ := rfl

@[simp]
theorem epsilonField1_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField1 E (-z) τ = -epsilonField1 E z τ := by
  simp [epsilonField1_def]

/-- Second auxiliary electric vector field
$\varepsilon_2(z)(\tau) = |z(\tau)|^2 \nabla E_{t_z(\tau)}(z(\tau)^2) \overline{z(\tau)}$. -/
noncomputable def epsilonField2 (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ((‖z τ‖ ^ 2 : ℝ) : ℂ) *
    complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) *
    starRingEnd ℂ (z τ)

/-- Defining formula for `epsilonField2`. -/
theorem epsilonField2_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField2 E z τ =
      ((‖z τ‖ ^ 2 : ℝ) : ℂ) *
        complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) *
        starRingEnd ℂ (z τ) := rfl

theorem epsilonField2_apply (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField2 E z τ =
      ((‖z τ‖ ^ 2 : ℝ) : ℂ) *
        complexGrad (electricPotentialAt E (reparamLift z τ : UnitAddCircle)) ((z τ) ^ 2) *
        starRingEnd ℂ (z τ) := rfl

@[simp]
theorem epsilonField2_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField2 E (-z) τ = -epsilonField2 E z τ := by
  simp [epsilonField2_def]

/-- Third auxiliary electric vector field
$\varepsilon_3(z)(\tau) = E_{t_z(\tau)}(z(\tau)^2) z(\tau)$. -/
noncomputable def epsilonField3 (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) : ℂ) * z τ

/-- Defining formula for `epsilonField3`. -/
theorem epsilonField3_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField3 E z τ = (E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) : ℂ) * z τ := rfl

theorem epsilonField3_apply (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField3 E z τ = (E ((z τ) ^ 2) (reparamLift z τ : UnitAddCircle) : ℂ) * z τ := rfl

@[simp]
theorem epsilonField3_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField3 E (-z) τ = -epsilonField3 E z τ := by
  simp [epsilonField3_def]

/-- Total auxiliary electric vector field
$\varepsilon(z) = \varepsilon_1(z) + \varepsilon_2(z) + \varepsilon_3(z)$. -/
noncomputable def epsilonField (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  epsilonField1 E z τ + epsilonField2 E z τ + epsilonField3 E z τ

/-- Defining formula for `epsilonField`. -/
theorem epsilonField_def (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField E z τ = epsilonField1 E z τ + epsilonField2 E z τ + epsilonField3 E z τ := rfl

theorem epsilonField_apply (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField E z τ = epsilonField1 E z τ + epsilonField2 E z τ + epsilonField3 E z τ := rfl

@[simp]
theorem epsilonField_neg (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    epsilonField E (-z) τ = -epsilonField E z τ := by
  rw [epsilonField_def, epsilonField_def, epsilonField1_neg, epsilonField2_neg, epsilonField3_neg]
  ring

/-- Right-hand side of the regularized second-order delay equation:
$$-\frac{\varepsilon(z)(\tau)}{2\|z\|^4}
  - \frac{|z(\tau)|^2 B(z(\tau)^2)}{\|z\|^2}\,i\,z'(\tau)
  + \left(\frac{\|z'\|^2}{\|z\|^2}
    + \frac{\mathcal{E}(z) + \mathcal{E}^1(z)}{2\|z\|^4}
    - \frac{1}{2\|z\|^6}\right) z(\tau).$$ -/
noncomputable def delayEqRHS (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ)
    (τ : ℝ) : ℂ :=
  -epsilonField E z τ / (2 * (normSqIntegral z : ℂ) ^ 2) -
    ((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I * deriv z τ +
    (((normSqIntegral (deriv z) / normSqIntegral z +
      (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
      1 / (2 * normSqIntegral z ^ 3) : ℝ)) : ℂ) * z τ

/-- Defining formula for `delayEqRHS`. -/
theorem delayEqRHS_def (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    delayEqRHS B E z τ =
      -epsilonField E z τ / (2 * (normSqIntegral z : ℂ) ^ 2) -
        ((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I * deriv z τ +
        (((normSqIntegral (deriv z) / normSqIntegral z +
          (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
          1 / (2 * normSqIntegral z ^ 3) : ℝ)) : ℂ) * z τ := rfl

theorem delayEqRHS_apply (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    delayEqRHS B E z τ =
      -epsilonField E z τ / (2 * (normSqIntegral z : ℂ) ^ 2) -
        ((‖z τ‖ ^ 2 * B ((z τ) ^ 2) / normSqIntegral z : ℝ) : ℂ) * Complex.I * deriv z τ +
        (((normSqIntegral (deriv z) / normSqIntegral z +
          (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
          1 / (2 * normSqIntegral z ^ 3) : ℝ)) : ℂ) * z τ := rfl

@[simp]
theorem delayEqRHS_neg (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) (τ : ℝ) :
    delayEqRHS B E (-z) τ = -delayEqRHS B E z τ := by
  rw [delayEqRHS_def, delayEqRHS_def, epsilonField_neg, normSqIntegral_neg, deriv_neg_fun,
    normSqIntegral_neg, electricPart_neg, electricAuxPart_neg]
  simp only [Pi.neg_apply, norm_neg, neg_sq]
  ring

/-- Regularized second-order delay equation $z''(\tau) = \mathrm{delayEqRHS}(B, E, z, \tau)$ for
all $\tau \in \mathbb{R}$. -/
def SatisfiesDelayEq (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) : Prop :=
  ∀ τ : ℝ, deriv (deriv z) τ = delayEqRHS B E z τ

/-- Defining formula for `SatisfiesDelayEq`. -/
theorem satisfiesDelayEq_def (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    SatisfiesDelayEq B E z = ∀ τ : ℝ, deriv (deriv z) τ = delayEqRHS B E z τ := rfl

/-- Involution symmetry of the regularized delay equation: $-z$ solves the delay equation if and
only if $z$ does. -/
@[simp]
theorem satisfiesDelayEq_neg_iff (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : ℝ → ℂ) :
    SatisfiesDelayEq B E (-z) ↔ SatisfiesDelayEq B E z := by
  rw [satisfiesDelayEq_def, satisfiesDelayEq_def]
  refine forall_congr' fun τ ↦ ?_
  rw [deriv_neg_fun, deriv_neg_fun, Pi.neg_apply, delayEqRHS_neg, neg_inj]

/-- Mean electric potential $\mathfrak{E}(q) = \int_0^1 E_t(q(t))\,dt$ along an unregularized
curve $q : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def loopElectricMean (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, E (q t) (t : UnitAddCircle)

/-- Defining formula for `loopElectricMean`. -/
theorem loopElectricMean_def (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) :
    loopElectricMean E q = ∫ t in (0 : ℝ)..1, E (q t) (t : UnitAddCircle) := rfl

/-- First time-moment $\mathfrak{E}^1(q) = \int_0^1 s\,\dot{E}_s(q(s))\,ds$ of the electric
potential time-derivative along $q : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def loopElectricMoment (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s * timeDerivElectric E s (q s)

/-- Defining formula for `loopElectricMoment`. -/
theorem loopElectricMoment_def (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) :
    loopElectricMoment E q = ∫ s in (0 : ℝ)..1, s * timeDerivElectric E s (q s) := rfl

/-- Right-hand side of the unregularized second-order delay equation for $q(t)$:
$$\frac{1}{\overline{q(t)}}\left(
  \mathfrak{E}(q) + \mathfrak{E}^1(q) + \frac{\|\dot{q}\|_{L^2}^2}{2}
  - \int_0^1 \frac{1}{|q(s)|}\,ds
  - \int_t^1 \dot{E}_s(q(s))\,ds - E_t(q(t)) - \frac{|\dot{q}(t)|^2}{2}
\right).$$ -/
noncomputable def unregularizedDelayRHS (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / starRingEnd ℂ (q t)) *
    (((loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
      (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) -
      (∫ s in t..1, timeDerivElectric E s (q s)) -
      E (q t) (t : UnitAddCircle) - ‖deriv q t‖ ^ 2 / 2 : ℝ)) : ℂ)

/-- Defining formula for `unregularizedDelayRHS`. -/
theorem unregularizedDelayRHS_def (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) (t : ℝ) :
    unregularizedDelayRHS E q t =
      (1 / starRingEnd ℂ (q t)) *
        (((loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
          (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) -
          (∫ s in t..1, timeDerivElectric E s (q s)) -
          E (q t) (t : UnitAddCircle) - ‖deriv q t‖ ^ 2 / 2 : ℝ)) : ℂ) := rfl

theorem unregularizedDelayRHS_apply (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) (t : ℝ) :
    unregularizedDelayRHS E q t =
      (1 / starRingEnd ℂ (q t)) *
        (((loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
          (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) -
          (∫ s in t..1, timeDerivElectric E s (q s)) -
          E (q t) (t : UnitAddCircle) - ‖deriv q t‖ ^ 2 / 2 : ℝ)) : ℂ) := rfl

/-- Unregularized second-order delay equation
$\ddot{q}(t) + B(q(t))\,i\,\dot{q}(t) + \nabla E_t(q(t)) = \mathrm{unregularizedDelayRHS}(E, q, t)$
for all $t \in \mathbb{R}$. -/
def SatisfiesUnregularizedDelayEq (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
      complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t) =
      unregularizedDelayRHS E q t

/-- Defining formula for `SatisfiesUnregularizedDelayEq`. -/
theorem satisfiesUnregularizedDelayEq_def (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : ℝ → ℂ) :
    SatisfiesUnregularizedDelayEq B E q =
      ∀ t : ℝ,
        deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
          complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t) =
          unregularizedDelayRHS E q t := rfl

/-! ### 6. Reparametrization Identities Connecting Regularized and Unregularized Quantities -/

/-- Pullback identity $\mathfrak{E}(q_z) = \mathcal{E}(z)$ in both regular and isolated-collision
regimes. -/
theorem loopElectricMean_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (E : ℂ → UnitAddCircle → ℝ) :
    loopElectricMean E (blownUpCurve z) = electricPart E z := by
  rw [loopElectricMean_def, electricPart_def]
  exact integral_timeFunc_blownUpCurve hz hper hpos hfin (fun t w ↦ E w (t : UnitAddCircle))

/-- Pullback identity $\mathfrak{E}^1(q_z) = \mathcal{E}^1(z)$ in both regular and
isolated-collision regimes. -/
theorem loopElectricMoment_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (E : ℂ → UnitAddCircle → ℝ) :
    loopElectricMoment E (blownUpCurve z) = electricAuxPart E z := by
  rw [loopElectricMoment_def, electricAuxPart_def,
    integral_timeFunc_blownUpCurve hz hper hpos hfin (fun s w ↦ s * timeDerivElectric E s w)]
  have hcongr : (fun τ ↦
      (reparamLift z τ * timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2)) * ‖z τ‖ ^ 2) =
      fun τ ↦ (normSqIntegral z)⁻¹ *
        ((∫ s in (0 : ℝ)..τ, ‖z s‖ ^ 2) *
          timeDerivElectric E (reparamLift z τ) ((z τ) ^ 2) * ‖z τ‖ ^ 2) := by
    ext τ
    rw [reparamLift_def]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Evaluation of $\varepsilon_1(z)$ at $\tau_z(t)$ along a blown-up curve with isolated zeros:
$\varepsilon_1(z)(\tau_z(t)) = \left(\int_t^1 \dot{E}_s(q_z(s))\,ds\right) z(\tau_z(t))$. -/
theorem epsilonField1_reparamInvLift {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hpos : 0 < normSqIntegral z) (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (t : ℝ) :
    epsilonField1 E z (reparamInvLift z t) =
      ((∫ s in t..1, timeDerivElectric E s (blownUpCurve z s) : ℝ) : ℂ) *
        z (reparamInvLift z t) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have hfd_cont : ContinuousOn (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hfd_cd.continuousOn
  have htd_eq : ∀ s : ℝ, ∀ q ∈ Q₀,
      timeDerivElectric E s q = fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) (0, 1) := by
    intro s q hq
    have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q, s) :=
      (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt
        (by simp)
    have hinj : HasDerivAt (fun u : ℝ ↦ (q, u)) (0, 1) s :=
      (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
    rw [timeDerivElectric_def]
    exact (hd_pair.hasFDerivAt.comp_hasDerivAt s hinj).deriv
  have hcont_g : Continuous (fun s : ℝ ↦ timeDerivElectric E s (blownUpCurve z s)) := by
    have hq_cont := continuous_blownUpCurve hz hper hpos hfin
    have hq_mem : ∀ s : ℝ, blownUpCurve z s ∈ Q₀ := fun s ↦ by
      rw [blownUpCurve_apply]; exact hm _
    have heq_fn : (fun s : ℝ ↦ timeDerivElectric E s (blownUpCurve z s)) =
        fun s : ℝ ↦ fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (blownUpCurve z s, s) (0, 1) :=
      funext fun s ↦ htd_eq s (blownUpCurve z s) (hq_mem s)
    rw [heq_fn]
    exact (hfd_cont.comp_continuous (hq_cont.prodMk continuous_id)
      fun s ↦ ⟨hq_mem s, trivial⟩).clm_apply continuous_const
  set τ₀ := reparamInvLift z t
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (a := τ₀) (b := 1) (f := reparamLift z) (f' := fun σ ↦ ‖z σ‖ ^ 2 / normSqIntegral z)
    (g := fun s ↦ timeDerivElectric E s (blownUpCurve z s))
    (fun σ _ ↦ hasDerivAt_reparamLift hz.continuous σ)
    ((hz.continuous.norm.pow 2).div_const _).continuousOn
    hcont_g.continuousOn
  rw [reparamLift_reparamInvLift hz hper hpos hfin t, reparamLift_one hpos.ne'] at hcov
  rw [epsilonField1_def, ← hcov]
  congr 1
  congr 1
  have hcongr : (fun σ ↦ ((fun s ↦ timeDerivElectric E s (blownUpCurve z s)) ∘ reparamLift z) σ *
      (‖z σ‖ ^ 2 / normSqIntegral z)) =
      fun σ ↦ (normSqIntegral z)⁻¹ *
        (timeDerivElectric E (reparamLift z σ) ((z σ) ^ 2) * ‖z σ‖ ^ 2) := by
    ext σ
    simp only [Function.comp_apply, blownUpCurve_apply,
      reparamInvLift_reparamLift hz hper hpos hfin σ]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Evaluation of $\varepsilon_2(z)$ at $\tau_z(t)$ along a blown-up curve with isolated zeros:
$\varepsilon_2(z)(\tau_z(t)) = \overline{q_z(t)}\,\nabla E_t(q_z(t))\,z(\tau_z(t))$. -/
theorem epsilonField2_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (E : ℂ → UnitAddCircle → ℝ) (t : ℝ) :
    epsilonField2 E z (reparamInvLift z t) =
      starRingEnd ℂ (blownUpCurve z t) *
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (blownUpCurve z t) *
        z (reparamInvLift z t) := by
  set τ₀ := reparamInvLift z t
  have hnorm_z : ((‖z τ₀‖ ^ 2 : ℝ) : ℂ) = z τ₀ * starRingEnd ℂ (z τ₀) := by
    rw [← normSq_eq_norm_sq, mul_conj]
  rw [epsilonField2_def, reparamLift_reparamInvLift hz hper hpos hfin t, blownUpCurve_apply,
    hnorm_z, map_pow]
  ring

/-- Evaluation of $\varepsilon_3(z)$ at $\tau_z(t)$ along a blown-up curve with isolated zeros:
$\varepsilon_3(z)(\tau_z(t)) = E_t(q_z(t))\,z(\tau_z(t))$. -/
theorem epsilonField3_reparamInvLift {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (E : ℂ → UnitAddCircle → ℝ) (t : ℝ) :
    epsilonField3 E z (reparamInvLift z t) =
      (E (blownUpCurve z t) (t : UnitAddCircle) : ℂ) * z (reparamInvLift z t) := by
  rw [epsilonField3_def, reparamLift_reparamInvLift hz hper hpos hfin t, blownUpCurve_apply]

/-! ### 7. Non-Vacuity Benchmarks: Collisional Blown-Up Loop and Twisted Kepler Lift -/

/-- Underlying smooth `1`-periodic collisional curve $z(\tau) = \sin(2\pi\tau)$. -/
noncomputable def collisionalSineCurve (τ : ℝ) : ℂ :=
  Real.sin (2 * Real.pi * τ)

private lemma contDiff_collisionalSineCurve : ContDiff ℝ ∞ collisionalSineCurve :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma periodic_collisionalSineCurve : Periodic collisionalSineCurve 1 := fun τ ↦ by
  dsimp [collisionalSineCurve]
  congr 1
  rw [show 2 * Real.pi * (τ + 1) = 2 * Real.pi * τ + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- A genuine collisional untwisted blown-up loop $z(\tau) = \sin(2\pi\tau) \in
\mathfrak{L^*Z}_0 \setminus \mathfrak{LZ}$ passing through the origin at $\tau = 0$ while
maintaining strictly positive $L^2$ norm. -/
noncomputable def collisionalSineLoop : BlownUpFreeLoop (univ : Set ℂ) where
  toFreeLoop := FreeLoop.ofPeriodic collisionalSineCurve (by exact contDiff_collisionalSineCurve)
    (by exact periodic_collisionalSineCurve) (fun _ ↦ by simp)
  normSqIntegral_pos := by
    rw [FreeLoop.periodicLift_ofPeriodic]
    have hq : collisionalSineCurve (1 / 4) ≠ 0 := by
      dsimp [collisionalSineCurve]
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, ofReal_one]
      exact one_ne_zero
    exact normSqIntegral_pos_of_exists_ne_zero contDiff_collisionalSineCurve.continuous
      ⟨by norm_num, by norm_num⟩ hq

@[simp]
theorem periodicLift_collisionalSineLoop :
    collisionalSineLoop.periodicLift = collisionalSineCurve := rfl

@[simp]
theorem collisionalSineLoop_zero : collisionalSineLoop 0 = 0 := by
  rw [← QuotientAddGroup.mk_zero, ← BlownUpFreeLoop.periodicLift_apply,
    periodicLift_collisionalSineLoop]
  simp [collisionalSineCurve]

/-- Underlying `1`-antiperiodic square-root lift $z_0(\tau) = \sqrt{R_0}\,e^{\pi i \tau}$ of the
period-`1` circular Kepler orbit $q_0(t) = R_0 e^{2\pi i t}$. -/
noncomputable def keplerTwistedSqrtCurve (τ : ℝ) : ℂ :=
  (√keplerOrbitRadius : ℂ) * Complex.exp (Real.pi * I * τ)

@[simp]
theorem norm_keplerTwistedSqrtCurve (τ : ℝ) :
    ‖keplerTwistedSqrtCurve τ‖ = √keplerOrbitRadius := by
  dsimp [keplerTwistedSqrtCurve]
  rw [norm_mul, show Real.pi * I * (τ : ℂ) = ((Real.pi * τ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma contDiff_keplerTwistedSqrtCurve : ContDiff ℝ ∞ keplerTwistedSqrtCurve :=
  contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

private lemma antiperiodic_keplerTwistedSqrtCurve : Antiperiodic keplerTwistedSqrtCurve 1 :=
  fun τ ↦ by
    dsimp [keplerTwistedSqrtCurve]
    rw [show Real.pi * I * ((τ + 1 : ℝ) : ℂ) = Real.pi * I * (τ : ℂ) + Real.pi * I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

/-- The smooth `1`-antiperiodic square-root lift of `keplerPeriodicOrbit` in
`TwistedLoop (squaringDomain univ)`. -/
noncomputable def keplerTwistedSqrtLoop : TwistedLoop (squaringDomain (univ : Set ℂ)) where
  toFun := keplerTwistedSqrtCurve
  contDiff_toFun := by exact contDiff_keplerTwistedSqrtCurve
  antiperiodic := by exact antiperiodic_keplerTwistedSqrtCurve
  mem_target τ := by
    rw [mem_squaringDomain_iff]
    refine ⟨mem_univ _, norm_ne_zero_iff.mp ?_⟩
    rw [norm_keplerTwistedSqrtCurve]
    exact (Real.sqrt_pos.mpr keplerOrbitRadius_pos).ne'

/-- Canonical image of `keplerTwistedSqrtLoop` in `BlownUpTwistedLoop univ`. -/
noncomputable def keplerBlownUpTwistedLoop : BlownUpTwistedLoop (univ : Set ℂ) :=
  BlownUpTwistedLoop.ofTwistedLoop keplerTwistedSqrtLoop

/-- Non-vacuity benchmark: the twisted loop blow-up map $\Sigma$ sends `keplerTwistedSqrtLoop`
onto the circular Kepler periodic orbit `keplerPeriodicOrbit`. -/
theorem twistedLoopBlowUp_keplerTwistedSqrtLoop :
    twistedLoopBlowUp keplerTwistedSqrtLoop = keplerPeriodicOrbit := by
  have hInt : normSqIntegral keplerTwistedSqrtCurve = keplerOrbitRadius := by
    rw [normSqIntegral_def]; simp [Real.sq_sqrt keplerOrbitRadius_pos.le]
  have hrep : ∀ t : ℝ, reparamLift keplerTwistedSqrtCurve t = t := fun t ↦ by
    rw [reparamLift_def, hInt]
    simp [Real.sq_sqrt keplerOrbitRadius_pos.le,
      mul_div_cancel_right₀ _ keplerOrbitRadius_pos.ne']
  have hne : ∀ τ : ℝ, keplerTwistedSqrtCurve τ ≠ 0 := fun τ ↦
    norm_ne_zero_iff.mp (by
      rw [norm_keplerTwistedSqrtCurve]; exact (Real.sqrt_pos.mpr keplerOrbitRadius_pos).ne')
  have hinv : ∀ t : ℝ, reparamInvLift keplerTwistedSqrtCurve t = t := fun t ↦ by
    have h := reparamInvLift_reparamLift contDiff_keplerTwistedSqrtCurve
      (fun s ↦ by simp [norm_keplerTwistedSqrtCurve]) (hInt ▸ keplerOrbitRadius_pos)
      (finite_zeros_of_ne_zero hne) t
    rwa [hrep t] at h
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [twistedLoopBlowUp_def, keplerPeriodicOrbit_coe]
  change (keplerTwistedSqrtCurve (reparamInvLift keplerTwistedSqrtCurve t)) ^ 2 =
    (keplerOrbitRadius : ℂ) * Complex.exp (2 * Real.pi * I * t)
  rw [hinv t]
  dsimp [keplerTwistedSqrtCurve]
  rw [mul_pow, ← ofReal_pow, Real.sq_sqrt keplerOrbitRadius_pos.le, sq, ← Complex.exp_add]
  congr 2
  ring

end Papers.arxiv_2503_09209
