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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_09209.ConverseRegularization
public import Papers.arxiv_2503_09209.Examples
public import Papers.arxiv_2503_09209.LoopDiffeomorphisms

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Correspondence of Solutions, Winding Number Modulo 2, and Main Theorem

This module completes Section 7 and proves the headline bijection between involution-quotiented
critical points of the blown-up action functional and collisional periodic solutions of the planar
Stark-Zeeman ODE for Urs Frauenfelder, *Periodic orbits in time-dependent planar Stark-Zeeman
systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

## Main declarations

* `involution_invariance_blownUpFreeLoop`, `involution_invariance_blownUpTwistedLoop`: involution
  invariance of `blownUpAction`, its critical points, `SatisfiesDelayEq`, and the extended blow-up
  maps under $I(z) = -z$, plus `InvolutiveNeg` instances on critical-point subtypes.
* `isCriticalPointBlownUpAction_ofFreeLoop_iff_isCriticalPointStarkZeemanAction`,
  `isTwistedCriticalPointBlownUpAction_ofTwistedLoop_iff_isCriticalPointStarkZeemanAction`,
  `evenSectorCriticalPointEquiv`, `oddSectorCriticalPointEquiv`, `regularCriticalPointEquiv`:
  regular critical-point correspondence $\mathrm{crit}(\Sigma^*\mathfrak{F})/I \simeq
  \mathrm{crit}(\mathfrak{F})$ matching winding number $m$ with $m/2$.
* `HasEvenCollisionalWinding`, `HasOddCollisionalWinding`, `collisionalWindingModTwo`,
  `collisionalWindingModTwo_of_isStarkZeemanPeriodicOrbit`: winding parity predicates and
  $\mathbb{Z}/2\mathbb{Z}$-valued winding number modulo $2$ compatible with `loopWindingNumber`.
* `mainCollisionalCorrespondenceEquiv`, `main_correspondence_theorem`,
  `exists_magneticPotential_main_correspondence`: headline correspondence theorem and
  potential-free corollary from smooth $B$.
* `isCollisionalPeriodicOrbit_and_evenWinding_untwistedCollisionalKepler`,
  `untwistedCollisionalKeplerDecomposition`,
  `untwistedCollisionalKeplerDecomposition_count_pos`,
  `isCollisionalPeriodicOrbit_and_oddWinding_twistedCollisionalTimeDep`,
  `collisionalWindingModTwo_unitCircleLoop`: concrete collisional and non-autonomous witnesses.

## Source correspondence

* Section 7 (`\label{correspondence}`, lines 523–530): `satisfiesDelayEq_periodicLift_neg_iff`,
  `satisfiesDelayEq_blownUpTwistedLoop_neg_iff`, `involution_invariance_blownUpFreeLoop`, and
  `involution_invariance_blownUpTwistedLoop` (re-exporting `delayEqRHS_neg` and
  `satisfiesDelayEq_neg_iff` from `LoopBlowUp.lean`).
* Section 7 (`\label{correspondence}`, lines 558–563): `starkZeemanAction_combinedRegularBlowUp`,
  `isCriticalPointBlownUpAction_ofFreeLoop_iff_isCriticalPointStarkZeemanAction`,
  `isTwistedCriticalPointBlownUpAction_ofTwistedLoop_iff_isCriticalPointStarkZeemanAction`,
  `evenSectorCriticalPointEquiv`, `oddSectorCriticalPointEquiv`, and `regularCriticalPointEquiv`.
* Section 7 (`\label{correspondence}`, lines 565–572): `HasEvenCollisionalWinding`,
  `HasOddCollisionalWinding`, `not_hasEven_and_hasOddCollisionalWinding`,
  `isCollisionalPeriodicOrbit_iff_even_or_odd`, `collisionalWindingModTwo`, and
  `collisionalWindingModTwo_of_isStarkZeemanPeriodicOrbit`.
* Section 7, Theorem 7.1 (`\label{main}`, lines 573–576): `mainCollisionalCorrespondenceEquiv`,
  `main_correspondence_theorem`, and `exists_magneticPotential_main_correspondence`.

## Formalization Notes

None.
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff Diffeology Interval Manifold

namespace Papers.arxiv_2503_09209

/-! ### 1. Involution Invariance and Critical-Point Subtypes -/

private lemma continuousOn_magneticField_of_extDeriv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q) : ContinuousOn B Q₀ := by
  have hrot := (extDeriv_eq_magneticTwoForm_iff_oneFormRot hQ₀ hA).mp hdA
  have hcomp (w u : ℂ) : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ (fun z ↦ A z ![w]) q u) Q₀ :=
    (((ContinuousAlternatingMap.apply ℝ ℂ ℝ ![w]).contDiff.comp_contDiffOn hA).fderiv_of_isOpen
      hQ₀ (by simp)).clm_apply contDiffOn_const
  have hrot_sm : ContDiffOn ℝ ∞ (oneFormRot A) Q₀ := by
    rw [funext (oneFormRot_def A)]; exact (hcomp I 1).sub (hcomp 1 I)
  exact (hrot_sm.congr fun q hq ↦ (hrot q hq).symm).continuousOn

/-- Involution symmetry of the regularized delay equation along `z.periodicLift` on
`BlownUpFreeLoop Q₀`. -/
theorem satisfiesDelayEq_periodicLift_neg_iff {Q₀ : Set ℂ} (B : ℂ → ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpFreeLoop Q₀) :
    SatisfiesDelayEq B E (-z).periodicLift ↔ SatisfiesDelayEq B E z.periodicLift := by
  rw [BlownUpFreeLoop.periodicLift_neg, satisfiesDelayEq_neg_iff]

/-- Involution symmetry of the regularized delay equation on `BlownUpTwistedLoop Q₀`. -/
theorem satisfiesDelayEq_blownUpTwistedLoop_neg_iff {Q₀ : Set ℂ} (B : ℂ → ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpTwistedLoop Q₀) :
    SatisfiesDelayEq B E ((-z : BlownUpTwistedLoop Q₀) : ℝ → ℂ) ↔ SatisfiesDelayEq B E z := by
  rw [BlownUpTwistedLoop.coe_neg, satisfiesDelayEq_neg_iff]

/-- Joint involution invariance of `blownUpAction`, its critical points, `SatisfiesDelayEq`, and
`collisionalBlowUp` under $I(z) = -z$ on $\mathfrak{L^*Z}_0$. -/
theorem involution_invariance_blownUpFreeLoop {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpFreeLoop Q₀) :
    blownUpAction A E (-z).periodicLift = blownUpAction A E z.periodicLift ∧
      (IsCriticalPointBlownUpAction A E (-z) ↔ IsCriticalPointBlownUpAction A E z) ∧
      (SatisfiesDelayEq B E (-z).periodicLift ↔ SatisfiesDelayEq B E z.periodicLift) ∧
      collisionalBlowUp (-z) = collisionalBlowUp z := by
  exact ⟨by rw [BlownUpFreeLoop.periodicLift_neg, blownUpAction_neg],
    isCriticalPointBlownUpAction_neg_iff A E z, satisfiesDelayEq_periodicLift_neg_iff B E z,
    collisionalBlowUp_neg z⟩

/-- Joint involution invariance of `blownUpAction`, its critical points, `SatisfiesDelayEq`, and
`twistedCollisionalBlowUp` under $I(z) = -z$ on $\mathfrak{L^*_-Z}_0$. -/
theorem involution_invariance_blownUpTwistedLoop {Q₀ : Set ℂ} (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (z : BlownUpTwistedLoop Q₀) :
    blownUpAction A E ((-z : BlownUpTwistedLoop Q₀) : ℝ → ℂ) = blownUpAction A E z ∧
      (IsTwistedCriticalPointBlownUpAction A E (-z) ↔ IsTwistedCriticalPointBlownUpAction A E z) ∧
      (SatisfiesDelayEq B E ((-z : BlownUpTwistedLoop Q₀) : ℝ → ℂ) ↔ SatisfiesDelayEq B E z) ∧
      twistedCollisionalBlowUp (-z) = twistedCollisionalBlowUp z := by
  exact ⟨by rw [BlownUpTwistedLoop.coe_neg, blownUpAction_neg],
    isTwistedCriticalPointBlownUpAction_neg_iff A E z,
    satisfiesDelayEq_blownUpTwistedLoop_neg_iff B E z, twistedCollisionalBlowUp_neg z⟩

/-- Covering involution $I(z) = -z$ on untwisted blown-up critical points. -/
instance instNegCritBlownUpFreeLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    Neg {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z} :=
  ⟨fun z ↦ ⟨-z.1, (isCriticalPointBlownUpAction_neg_iff A E z.1).mpr z.2⟩⟩

instance instInvolutiveNegCritBlownUpFreeLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    InvolutiveNeg {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z} :=
  ⟨fun z ↦ Subtype.ext (neg_neg z.1)⟩

@[simp, grind =]
theorem val_neg_critBlownUpFreeLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ}
    (z : {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z}) :
    ((-z : {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z}) :
      BlownUpFreeLoop Q₀) = -z.1 := by rfl

/-- Covering involution $I(z) = -z$ on twisted blown-up critical points. -/
instance instNegCritBlownUpTwistedLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    Neg {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z} :=
  ⟨fun z ↦ ⟨-z.1, (isTwistedCriticalPointBlownUpAction_neg_iff A E z.1).mpr z.2⟩⟩

instance instInvolutiveNegCritBlownUpTwistedLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    InvolutiveNeg {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z} :=
  ⟨fun z ↦ Subtype.ext (neg_neg z.1)⟩

@[simp, grind =]
theorem val_neg_critBlownUpTwistedLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ}
    (z : {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z}) :
    ((-z : {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z}) :
      BlownUpTwistedLoop Q₀) = -z.1 := by rfl

/-- Covering involution $I(z) = -z$ on regular untwisted critical points. -/
instance instNegCritRegularFreeLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    Neg {z : FreeLoop (squaringDomain Q₀) //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)} :=
  ⟨fun z ↦ ⟨-z.1, by
    rw [BlownUpFreeLoop.ofFreeLoop_neg, isCriticalPointBlownUpAction_neg_iff]; exact z.2⟩⟩

instance instInvolutiveNegCritRegularFreeLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    InvolutiveNeg {z : FreeLoop (squaringDomain Q₀) //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)} :=
  ⟨fun z ↦ Subtype.ext (neg_neg z.1)⟩

@[simp, grind =]
theorem val_neg_critRegularFreeLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ}
    (z : {z : FreeLoop (squaringDomain Q₀) //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)}) :
    ((-z : {z : FreeLoop (squaringDomain Q₀) //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)}) :
      FreeLoop (squaringDomain Q₀)) = -z.1 := by rfl

/-- Covering involution $I(z) = -z$ on regular twisted critical points. -/
instance instNegCritRegularTwistedLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    Neg {z : TwistedLoop (squaringDomain Q₀) //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)} :=
  ⟨fun z ↦ ⟨-z.1, by
    rw [BlownUpTwistedLoop.ofTwistedLoop_neg, isTwistedCriticalPointBlownUpAction_neg_iff]
    exact z.2⟩⟩

instance instInvolutiveNegCritRegularTwistedLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} :
    InvolutiveNeg {z : TwistedLoop (squaringDomain Q₀) //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)} :=
  ⟨fun z ↦ Subtype.ext (neg_neg z.1)⟩

@[simp, grind =]
theorem val_neg_critRegularTwistedLoop {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ}
    (z : {z : TwistedLoop (squaringDomain Q₀) //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)}) :
    ((-z : {z : TwistedLoop (squaringDomain Q₀) //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)}) :
      TwistedLoop (squaringDomain Q₀)) = -z.1 := by rfl

/-- Covering involution $I(z) = -z$ on critical points in $\mathfrak{L}_n\mathfrak{Z}$. -/
instance instNegCritFreeLoopSector {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {n : ℤ} :
    Neg {z : FreeLoopSector (squaringDomain Q₀) n //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1)} :=
  ⟨fun z ↦ ⟨-z.1, by
    rw [FreeLoopSector.val_neg, BlownUpFreeLoop.ofFreeLoop_neg,
      isCriticalPointBlownUpAction_neg_iff]; exact z.2⟩⟩

instance instInvolutiveNegCritFreeLoopSector {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {n : ℤ} :
    InvolutiveNeg {z : FreeLoopSector (squaringDomain Q₀) n //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1)} :=
  ⟨fun z ↦ Subtype.ext (neg_neg z.1)⟩

@[simp, grind =]
theorem val_neg_critFreeLoopSector {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {n : ℤ}
    (z : {z : FreeLoopSector (squaringDomain Q₀) n //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1)}) :
    ((-z : {z : FreeLoopSector (squaringDomain Q₀) n //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1)}) :
      FreeLoopSector (squaringDomain Q₀) n) = -z.1 := by rfl

/-- Covering involution $I(z) = -z$ on critical points in $\mathfrak{L}_{n + 1/2}\mathfrak{Z}$. -/
instance instNegCritTwistedLoopHalfIntSector {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {n : ℤ} :
    Neg {z : TwistedLoopHalfIntSector (squaringDomain Q₀) n //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1)} :=
  ⟨fun z ↦ ⟨-z.1, by
    rw [TwistedLoopHalfIntSector.val_neg, BlownUpTwistedLoop.ofTwistedLoop_neg,
      isTwistedCriticalPointBlownUpAction_neg_iff]; exact z.2⟩⟩

instance instInvolutiveNegCritTwistedLoopHalfIntSector {Q₀ : Set ℂ}
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {E : ℂ → UnitAddCircle → ℝ} {n : ℤ} :
    InvolutiveNeg {z : TwistedLoopHalfIntSector (squaringDomain Q₀) n //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1)} :=
  ⟨fun z ↦ Subtype.ext (neg_neg z.1)⟩

@[simp, grind =]
theorem val_neg_critTwistedLoopHalfIntSector {Q₀ : Set ℂ} {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {n : ℤ}
    (z : {z : TwistedLoopHalfIntSector (squaringDomain Q₀) n //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1)}) :
    ((-z : {z : TwistedLoopHalfIntSector (squaringDomain Q₀) n //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1)}) :
      TwistedLoopHalfIntSector (squaringDomain Q₀) n) = -z.1 := by rfl

/-! ### 2. Regular Critical-Point Correspondence and Half-Integer Winding Sectors -/

/-- Pullback of $\mathfrak{F}$ along the global regular blow-up map on both untwisted and twisted
noncollisional loops agrees with `blownUpAction`. -/
theorem starkZeemanAction_combinedRegularBlowUp {Q₀ : Set ℂ}
    (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) :
    (∀ z : FreeLoop (squaringDomain Q₀),
      starkZeemanAction A E
        (combinedRegularBlowUpEquiv Q₀ (Sum.inl (Quotient.mk (involutionSetoid _) z))) =
        blownUpAction A E z.periodicLift) ∧
    (∀ z : TwistedLoop (squaringDomain Q₀),
      starkZeemanAction A E
        (combinedRegularBlowUpEquiv Q₀ (Sum.inr (Quotient.mk (involutionSetoid _) z))) =
        blownUpAction A E z) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [combinedRegularBlowUpEquiv_inl_mk]; exact starkZeemanAction_loopBlowUp A hE z
  · rw [combinedRegularBlowUpEquiv_inr_mk]; exact starkZeemanAction_twistedLoopBlowUp A hE z

/-- An untwisted noncollisional loop $z \in \mathfrak{LZ}$ is a critical point of $\mathcal{F}$
if and only if $\Sigma(z) \in \mathfrak{LQ}$ is a critical point of $\mathfrak{F}$. -/
theorem isCriticalPointBlownUpAction_ofFreeLoop_iff_isCriticalPointStarkZeemanAction
    {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Q₀) (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : FreeLoop (squaringDomain Q₀)) :
    IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z) ↔
      IsCriticalPointStarkZeemanAction A E (loopBlowUp z) := by
  rw [isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE,
    BlownUpFreeLoop.periodicLift_ofFreeLoop,
    satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_loopBlowUp hQ₀ B hE z,
    isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit hQ₀ hA hdA hE (loopBlowUp z)]

/-- A twisted noncollisional loop $z \in \mathfrak{L}_-\mathfrak{Z}$ is a critical point of
$\mathcal{F}$ if and only if $\Sigma(z) \in \mathfrak{LQ}$ is a critical point of
$\mathfrak{F}$. -/
theorem isTwistedCriticalPointBlownUpAction_ofTwistedLoop_iff_isCriticalPointStarkZeemanAction
    {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀) {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Q₀) (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : TwistedLoop (squaringDomain Q₀)) :
    IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z) ↔
      IsCriticalPointStarkZeemanAction A E (twistedLoopBlowUp z) := by
  rw [isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE,
    BlownUpTwistedLoop.coe_ofTwistedLoop,
    satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp hQ₀ B hE z,
    isCriticalPointStarkZeemanAction_iff_isStarkZeemanPeriodicOrbit hQ₀ hA hdA hE
      (twistedLoopBlowUp z)]

private noncomputable def involutionQuotientSubtypeEquiv {X Y : Type*} [InvolutiveNeg X]
    {P : X → Prop} [InvolutiveNeg {x : X // P x}] (hneg : ∀ x : {x : X // P x}, (-x).1 = -x.1)
    (e : InvolutionQuotient X ≃ Y) {Q : Y → Prop}
    (hPQ : ∀ x : X, P x ↔ Q (e (Quotient.mk (involutionSetoid X) x))) :
    InvolutionQuotient {x : X // P x} ≃ {y : Y // Q y} :=
  Equiv.ofBijective
    (Quotient.lift (s := involutionSetoid _)
      (fun x : {x : X // P x} ↦ ⟨e (Quotient.mk (involutionSetoid X) x.1), (hPQ x.1).mp x.2⟩)
      fun a b hab ↦ by
        rcases involutionSetoid_rel_iff.mp hab with rfl | rfl
        · rfl
        · refine Subtype.ext (congrArg e ?_); rw [hneg b, quotient_mk_involutionSetoid_neg])
    ⟨fun q₁ q₂ hq ↦ by
      refine Quotient.inductionOn₂ q₁ q₂ (fun x₁ x₂ hx ↦ ?_) hq
      have hmk := e.injective (congrArg Subtype.val hx)
      rw [quotient_mk_involutionSetoid_eq_iff] at hmk ⊢
      exact hmk.imp Subtype.ext fun hn ↦ Subtype.ext (by rw [hneg]; exact hn),
     fun y ↦ by
      obtain ⟨qx, hqx⟩ := e.surjective y.1
      refine Quotient.inductionOn qx (fun x hx ↦ ?_) hqx
      exact ⟨Quotient.mk (involutionSetoid _) ⟨x, (hPQ x).mpr (by rw [hx]; exact y.2)⟩,
        Subtype.ext hx⟩⟩

/-- One-to-one correspondence between involution-quotiented critical points in
$\mathfrak{L}_n\mathfrak{Z}$ and critical points of $\mathfrak{F}$ in
$\mathfrak{L}_{2n}\mathfrak{Q}$. -/
noncomputable def evenSectorCriticalPointEquiv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (n : ℤ) :
    InvolutionQuotient
        {z : FreeLoopSector (squaringDomain Q₀) n //
          IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1)} ≃
      {q : FreeLoopSector (puncturedDomain Q₀) (2 * n) //
        IsCriticalPointStarkZeemanAction A E q.1} :=
  involutionQuotientSubtypeEquiv (fun _ ↦ rfl) (loopBlowUpSectorDiffeomorph Q₀ n).toEquiv
    fun z ↦ by
      change IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1) ↔
        IsCriticalPointStarkZeemanAction A E
          (loopBlowUpSectorDiffeomorph Q₀ n (Quotient.mk (involutionSetoid _) z)).1
      rw [loopBlowUpSectorDiffeomorph_mk_apply, val_loopBlowUpSector]
      exact isCriticalPointBlownUpAction_ofFreeLoop_iff_isCriticalPointStarkZeemanAction
        hQ₀ hA hdA hE z.1

@[simp]
theorem evenSectorCriticalPointEquiv_mk_val {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (n : ℤ)
    (z : {z : FreeLoopSector (squaringDomain Q₀) n //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z.1)}) :
    (evenSectorCriticalPointEquiv hQ₀ hA hdA hE n (Quotient.mk (involutionSetoid _) z)).1 =
      loopBlowUpSector Q₀ n z.1 := by
  exact loopBlowUpSectorDiffeomorph_mk_apply Q₀ n z.1

/-- One-to-one correspondence between involution-quotiented critical points in
$\mathfrak{L}_{n + 1/2}\mathfrak{Z}$ and critical points of $\mathfrak{F}$ in
$\mathfrak{L}_{2n + 1}\mathfrak{Q}$. -/
noncomputable def oddSectorCriticalPointEquiv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (n : ℤ) :
    InvolutionQuotient
        {z : TwistedLoopHalfIntSector (squaringDomain Q₀) n //
          IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1)} ≃
      {q : FreeLoopSector (puncturedDomain Q₀) (2 * n + 1) //
        IsCriticalPointStarkZeemanAction A E q.1} :=
  involutionQuotientSubtypeEquiv (fun _ ↦ rfl) (twistedLoopBlowUpSectorDiffeomorph Q₀ n).toEquiv
    fun z ↦ by
      change IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1) ↔
        IsCriticalPointStarkZeemanAction A E
          (twistedLoopBlowUpSectorDiffeomorph Q₀ n (Quotient.mk (involutionSetoid _) z)).1
      rw [twistedLoopBlowUpSectorDiffeomorph_mk_apply, val_twistedLoopBlowUpSector]
      exact isTwistedCriticalPointBlownUpAction_ofTwistedLoop_iff_isCriticalPointStarkZeemanAction
        hQ₀ hA hdA hE z.1

@[simp]
theorem oddSectorCriticalPointEquiv_mk_val {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (n : ℤ)
    (z : {z : TwistedLoopHalfIntSector (squaringDomain Q₀) n //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z.1)}) :
    (oddSectorCriticalPointEquiv hQ₀ hA hdA hE n (Quotient.mk (involutionSetoid _) z)).1 =
      twistedLoopBlowUpSector Q₀ n z.1 := by
  exact twistedLoopBlowUpSectorDiffeomorph_mk_apply Q₀ n z.1

private noncomputable def regularCriticalPointMap {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    InvolutionQuotient
        {z : FreeLoop (squaringDomain Q₀) //
          IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)} ⊕
      InvolutionQuotient
        {z : TwistedLoop (squaringDomain Q₀) //
          IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)} →
      {q : FreeLoop (puncturedDomain Q₀) // IsCriticalPointStarkZeemanAction A E q} :=
  Sum.elim
    (Quotient.lift (s := involutionSetoid _)
      (fun z ↦ ⟨loopBlowUp z.1,
        (isCriticalPointBlownUpAction_ofFreeLoop_iff_isCriticalPointStarkZeemanAction
          hQ₀ hA hdA hE z.1).mp z.2⟩)
      fun a b hab ↦ by
        rcases involutionSetoid_rel_iff.mp hab with rfl | rfl
        · rfl
        · exact Subtype.ext (loopBlowUp_neg b.1))
    (Quotient.lift (s := involutionSetoid _)
      (fun z ↦ ⟨twistedLoopBlowUp z.1,
        (isTwistedCriticalPointBlownUpAction_ofTwistedLoop_iff_isCriticalPointStarkZeemanAction
          hQ₀ hA hdA hE z.1).mp z.2⟩)
      fun a b hab ↦ by
        rcases involutionSetoid_rel_iff.mp hab with rfl | rfl
        · rfl
        · exact Subtype.ext (twistedLoopBlowUp_neg b.1))

private lemma bijective_regularCriticalPointMap {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    Bijective (regularCriticalPointMap hQ₀ hA hdA hE) := by
  refine ⟨?_, fun q ↦ ?_⟩
  · rintro (q₁ | q₁) (q₂ | q₂) hq
    · refine congrArg Sum.inl (Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq)
      have hval : loopBlowUp z₁.1 = loopBlowUp z₂.1 := congrArg Subtype.val hz
      rw [← combinedRegularBlowUpEquiv_inl_mk Q₀ z₁.1,
        ← combinedRegularBlowUpEquiv_inl_mk Q₀ z₂.1] at hval
      have hmk := Sum.inl.inj ((combinedRegularBlowUpEquiv Q₀).injective hval)
      rw [quotient_mk_involutionSetoid_eq_iff] at hmk ⊢
      exact hmk.imp Subtype.ext Subtype.ext
    · refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
      have hval : loopBlowUp z₁.1 = twistedLoopBlowUp z₂.1 := congrArg Subtype.val hz
      rw [← combinedRegularBlowUpEquiv_inl_mk Q₀ z₁.1,
        ← combinedRegularBlowUpEquiv_inr_mk Q₀ z₂.1] at hval
      exact nomatch (combinedRegularBlowUpEquiv Q₀).injective hval
    · refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
      have hval : twistedLoopBlowUp z₁.1 = loopBlowUp z₂.1 := congrArg Subtype.val hz
      rw [← combinedRegularBlowUpEquiv_inr_mk Q₀ z₁.1,
        ← combinedRegularBlowUpEquiv_inl_mk Q₀ z₂.1] at hval
      exact nomatch (combinedRegularBlowUpEquiv Q₀).injective hval
    · refine congrArg Sum.inr (Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq)
      have hval : twistedLoopBlowUp z₁.1 = twistedLoopBlowUp z₂.1 := congrArg Subtype.val hz
      rw [← combinedRegularBlowUpEquiv_inr_mk Q₀ z₁.1,
        ← combinedRegularBlowUpEquiv_inr_mk Q₀ z₂.1] at hval
      have hmk := Sum.inr.inj ((combinedRegularBlowUpEquiv Q₀).injective hval)
      rw [quotient_mk_involutionSetoid_eq_iff] at hmk ⊢
      exact hmk.imp Subtype.ext Subtype.ext
  · obtain ⟨qz | qz, hc⟩ := (combinedRegularBlowUpEquiv Q₀).surjective q.1
    · refine Quotient.inductionOn qz (fun z hz ↦ ?_) hc
      rw [combinedRegularBlowUpEquiv_inl_mk] at hz
      exact ⟨Sum.inl (Quotient.mk (involutionSetoid _) ⟨z,
        (isCriticalPointBlownUpAction_ofFreeLoop_iff_isCriticalPointStarkZeemanAction
          hQ₀ hA hdA hE z).mpr (by rw [hz]; exact q.2)⟩), Subtype.ext hz⟩
    · refine Quotient.inductionOn qz (fun z hz ↦ ?_) hc
      rw [combinedRegularBlowUpEquiv_inr_mk] at hz
      exact ⟨Sum.inr (Quotient.mk (involutionSetoid _) ⟨z,
        (isTwistedCriticalPointBlownUpAction_ofTwistedLoop_iff_isCriticalPointStarkZeemanAction
          hQ₀ hA hdA hE z).mpr (by rw [hz]; exact q.2)⟩), Subtype.ext hz⟩

/-- Global regular critical-point bijection $\mathrm{crit}(\Sigma^*\mathfrak{F})/I \simeq
\mathrm{crit}(\mathfrak{F})$ across all untwisted and twisted noncollisional winding sectors. -/
noncomputable def regularCriticalPointEquiv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    InvolutionQuotient
        {z : FreeLoop (squaringDomain Q₀) //
          IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)} ⊕
      InvolutionQuotient
        {z : TwistedLoop (squaringDomain Q₀) //
          IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)} ≃
      {q : FreeLoop (puncturedDomain Q₀) // IsCriticalPointStarkZeemanAction A E q} :=
  Equiv.ofBijective (regularCriticalPointMap hQ₀ hA hdA hE)
    (bijective_regularCriticalPointMap hQ₀ hA hdA hE)

@[simp]
theorem regularCriticalPointEquiv_inl_mk {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : {z : FreeLoop (squaringDomain Q₀) //
      IsCriticalPointBlownUpAction A E (BlownUpFreeLoop.ofFreeLoop z)}) :
    (regularCriticalPointEquiv hQ₀ hA hdA hE (Sum.inl (Quotient.mk (involutionSetoid _) z))).1 =
      loopBlowUp z.1 := by rfl

@[simp]
theorem regularCriticalPointEquiv_inr_mk {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : {z : TwistedLoop (squaringDomain Q₀) //
      IsTwistedCriticalPointBlownUpAction A E (BlownUpTwistedLoop.ofTwistedLoop z)}) :
    (regularCriticalPointEquiv hQ₀ hA hdA hE (Sum.inr (Quotient.mk (involutionSetoid _) z))).1 =
      twistedLoopBlowUp z.1 := by rfl

/-! ### 3. Winding Number Modulo 2 for Collisional Periodic Orbits -/

/-- A collisional periodic solution $q$ of the planar Stark-Zeeman ODE has **even winding number**
when it corresponds under $\Sigma$ to an untwisted blown-up solution $z \in \mathfrak{L^*Z}_0$ of
the regularized second-order delay equation. -/
def HasEvenCollisionalWinding (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : UnitAddCircle → ℂ) : Prop :=
  IsCollisionalPeriodicOrbit Q₀ B E q ∧
    ∃ z : BlownUpFreeLoop Q₀, SatisfiesDelayEq B E z.periodicLift ∧ collisionalBlowUp z = q

/-- Defining formula for `HasEvenCollisionalWinding`. -/
theorem hasEvenCollisionalWinding_def (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : UnitAddCircle → ℂ) :
    HasEvenCollisionalWinding Q₀ B E q =
      (IsCollisionalPeriodicOrbit Q₀ B E q ∧
        ∃ z : BlownUpFreeLoop Q₀,
          SatisfiesDelayEq B E z.periodicLift ∧ collisionalBlowUp z = q) := by rfl

@[grind =]
theorem hasEvenCollisionalWinding_iff {Q₀ : Set ℂ} {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    {q : UnitAddCircle → ℂ} :
    HasEvenCollisionalWinding Q₀ B E q ↔
      IsCollisionalPeriodicOrbit Q₀ B E q ∧
        ∃ z : BlownUpFreeLoop Q₀,
          SatisfiesDelayEq B E z.periodicLift ∧ collisionalBlowUp z = q := by rfl

/-- A collisional periodic solution $q$ of the planar Stark-Zeeman ODE has **odd winding number**
when it corresponds under $\Sigma$ to a twisted blown-up solution $z \in \mathfrak{L^*_-Z}_0$ of
the regularized second-order delay equation. -/
def HasOddCollisionalWinding (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : UnitAddCircle → ℂ) : Prop :=
  IsCollisionalPeriodicOrbit Q₀ B E q ∧
    ∃ z : BlownUpTwistedLoop Q₀, SatisfiesDelayEq B E z ∧ twistedCollisionalBlowUp z = q

/-- Defining formula for `HasOddCollisionalWinding`. -/
theorem hasOddCollisionalWinding_def (Q₀ : Set ℂ) (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ)
    (q : UnitAddCircle → ℂ) :
    HasOddCollisionalWinding Q₀ B E q =
      (IsCollisionalPeriodicOrbit Q₀ B E q ∧
        ∃ z : BlownUpTwistedLoop Q₀,
          SatisfiesDelayEq B E z ∧ twistedCollisionalBlowUp z = q) := by rfl

@[grind =]
theorem hasOddCollisionalWinding_iff {Q₀ : Set ℂ} {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    {q : UnitAddCircle → ℂ} :
    HasOddCollisionalWinding Q₀ B E q ↔
      IsCollisionalPeriodicOrbit Q₀ B E q ∧
        ∃ z : BlownUpTwistedLoop Q₀,
          SatisfiesDelayEq B E z ∧ twistedCollisionalBlowUp z = q := by rfl

/-- Under standing regularity of $(Q_0, B, E)$, `HasEvenCollisionalWinding` is equivalent to being
the extended blow-up of an untwisted delay-equation solution. -/
theorem hasEvenCollisionalWinding_iff_exists_delayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    HasEvenCollisionalWinding Q₀ B E q ↔
      ∃ z : BlownUpFreeLoop Q₀,
        SatisfiesDelayEq B E z.periodicLift ∧ collisionalBlowUp z = q := by
  exact ⟨And.right, fun ⟨z, hdel, hq⟩ ↦
    ⟨hq ▸ isCollisionalPeriodicOrbit_collisionalBlowUp hQ₀ hB hE hdel, z, hdel, hq⟩⟩

/-- Under standing regularity of $(Q_0, B, E)$, `HasOddCollisionalWinding` is equivalent to being
the extended blow-up of a twisted delay-equation solution. -/
theorem hasOddCollisionalWinding_iff_exists_delayEq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    HasOddCollisionalWinding Q₀ B E q ↔
      ∃ z : BlownUpTwistedLoop Q₀,
        SatisfiesDelayEq B E z ∧ twistedCollisionalBlowUp z = q := by
  exact ⟨And.right, fun ⟨z, hdel, hq⟩ ↦
    ⟨hq ▸ isCollisionalPeriodicOrbit_twistedCollisionalBlowUp hQ₀ hB hE hdel, z, hdel, hq⟩⟩

/-- Variational characterization of `HasEvenCollisionalWinding` via untwisted critical points of
`blownUpAction`. -/
theorem hasEvenCollisionalWinding_iff_exists_criticalPoint {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    HasEvenCollisionalWinding Q₀ B E q ↔
      ∃ z : BlownUpFreeLoop Q₀, IsCriticalPointBlownUpAction A E z ∧ collisionalBlowUp z = q := by
  rw [hasEvenCollisionalWinding_iff_exists_delayEq hQ₀
    (continuousOn_magneticField_of_extDeriv hQ₀ hA hdA) hE]
  exact exists_congr fun z ↦ and_congr_left fun _ ↦
    (isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z).symm

/-- Variational characterization of `HasOddCollisionalWinding` via twisted critical points of
`blownUpAction`. -/
theorem hasOddCollisionalWinding_iff_exists_twistedCriticalPoint {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    HasOddCollisionalWinding Q₀ B E q ↔
      ∃ z : BlownUpTwistedLoop Q₀,
        IsTwistedCriticalPointBlownUpAction A E z ∧ twistedCollisionalBlowUp z = q := by
  rw [hasOddCollisionalWinding_iff_exists_delayEq hQ₀
    (continuousOn_magneticField_of_extDeriv hQ₀ hA hdA) hE]
  exact exists_congr fun z ↦ and_congr_left fun _ ↦
    (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z).symm

/-- Mutual exclusivity of even and odd collisional winding numbers. -/
theorem not_hasEven_and_hasOddCollisionalWinding {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    ¬ (HasEvenCollisionalWinding Q₀ B E q ∧ HasOddCollisionalWinding Q₀ B E q) := by
  rintro ⟨⟨_, z₁, hdel₁, rfl⟩, ⟨_, z₂, hdel₂, hEq⟩⟩
  exact collisionalBlowUp_ne_twistedCollisionalBlowUp hQ₀ hB hE hdel₁ hdel₂ hEq.symm

/-- Partition of collisional periodic solutions into even and odd winding-parity classes. -/
theorem isCollisionalPeriodicOrbit_iff_even_or_odd {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (q : UnitAddCircle → ℂ) :
    IsCollisionalPeriodicOrbit Q₀ B E q ↔
      HasEvenCollisionalWinding Q₀ B E q ∨ HasOddCollisionalWinding Q₀ B E q := by
  rw [hasEvenCollisionalWinding_iff_exists_delayEq hQ₀ hB hE,
    hasOddCollisionalWinding_iff_exists_delayEq hQ₀ hB hE]
  exact isCollisionalPeriodicOrbit_iff_exists_blownUpLoop hQ₀ hB hE q

/-- The winding number modulo $2$ in $\mathbb{Z}/2\mathbb{Z}$ associated to a collisional periodic
orbit, equal to $0$ in the untwisted (even) case and $1$ in the twisted (odd) case. -/
noncomputable def collisionalWindingModTwo (Q₀ : Set ℂ) (B : ℂ → ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) : ZMod 2 :=
  @ite _ (HasOddCollisionalWinding Q₀ B E q) (Classical.propDecidable _) 1 0

/-- Defining formula for `collisionalWindingModTwo`. -/
theorem collisionalWindingModTwo_def (Q₀ : Set ℂ) (B : ℂ → ℝ)
    (E : ℂ → UnitAddCircle → ℝ) (q : UnitAddCircle → ℂ) :
    collisionalWindingModTwo Q₀ B E q =
      @ite _ (HasOddCollisionalWinding Q₀ B E q) (Classical.propDecidable _) 1 0 := by rfl

/-- `collisionalWindingModTwo` equals $1 \in \mathbb{Z}/2\mathbb{Z}$ if and only if $q$ has odd
collisional winding number. -/
@[simp]
theorem collisionalWindingModTwo_eq_one_iff {Q₀ : Set ℂ} {B : ℂ → ℝ}
    {E : ℂ → UnitAddCircle → ℝ} {q : UnitAddCircle → ℂ} :
    collisionalWindingModTwo Q₀ B E q = 1 ↔ HasOddCollisionalWinding Q₀ B E q := by
  rw [collisionalWindingModTwo_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- For any collisional periodic solution $q$, `collisionalWindingModTwo` equals
$0 \in \mathbb{Z}/2\mathbb{Z}$ if and only if $q$ has even collisional winding number. -/
theorem collisionalWindingModTwo_eq_zero_iff {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : UnitAddCircle → ℂ}
    (hq : IsCollisionalPeriodicOrbit Q₀ B E q) :
    collisionalWindingModTwo Q₀ B E q = 0 ↔ HasEvenCollisionalWinding Q₀ B E q := by
  rw [collisionalWindingModTwo_def]
  split_ifs with hodd
  · exact iff_of_false (by decide) fun heven ↦
      not_hasEven_and_hasOddCollisionalWinding hQ₀ hB hE q ⟨heven, hodd⟩
  · exact iff_of_true rfl
      (((isCollisionalPeriodicOrbit_iff_even_or_odd hQ₀ hB hE q).mp hq).resolve_right hodd)

/-- **Compatibility with the integer winding number in the collision-free regime**: for every
regular periodic Stark-Zeeman orbit $q \in \mathfrak{LQ}$, `collisionalWindingModTwo` agrees with
the reduction modulo $2$ of `loopWindingNumber q`. -/
theorem collisionalWindingModTwo_of_isStarkZeemanPeriodicOrbit {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContinuousOn B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : FreeLoop (puncturedDomain Q₀)}
    (hode : IsStarkZeemanPeriodicOrbit Q₀ B E q) :
    collisionalWindingModTwo Q₀ B E q = (loopWindingNumber q : ZMod 2) := by
  have hq_coll : IsCollisionalPeriodicOrbit Q₀ B E q :=
    (isCollisionalPeriodicOrbit_iff_isStarkZeemanPeriodicOrbit hQ₀ hE q).mpr hode
  rcases Int.even_or_odd (loopWindingNumber q) with ⟨n, hn⟩ | ⟨n, hn⟩
  · have h2n : loopWindingNumber q = 2 * n := by omega
    obtain ⟨qz, hqz⟩ := EquivLike.surjective (loopBlowUpSectorDiffeomorph Q₀ n) ⟨q, h2n⟩
    obtain ⟨z, hz⟩ : ∃ z : FreeLoop (squaringDomain Q₀), loopBlowUp z = q :=
      Quotient.inductionOn qz (fun z h ↦ by
        rw [loopBlowUpSectorDiffeomorph_mk_apply] at h
        exact ⟨z.1, by simpa only [val_loopBlowUpSector] using congrArg Subtype.val h⟩) hqz
    have hdel : SatisfiesDelayEq B E z.periodicLift :=
      (satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_loopBlowUp hQ₀ B hE z).mpr
        (by rw [hz]; exact hode)
    have heven : HasEvenCollisionalWinding Q₀ B E q :=
      ⟨hq_coll, BlownUpFreeLoop.ofFreeLoop z, by rwa [BlownUpFreeLoop.periodicLift_ofFreeLoop],
        by rw [collisionalBlowUp_ofFreeLoop, hz]⟩
    have hmod : ((2 * n : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [(by decide : (2 : ZMod 2) = 0), zero_mul]
    rw [(collisionalWindingModTwo_eq_zero_iff hQ₀ hB hE hq_coll).mpr heven, h2n, hmod]
  · obtain ⟨qz, hqz⟩ := EquivLike.surjective (twistedLoopBlowUpSectorDiffeomorph Q₀ n) ⟨q, hn⟩
    obtain ⟨z, hz⟩ : ∃ z : TwistedLoop (squaringDomain Q₀), twistedLoopBlowUp z = q :=
      Quotient.inductionOn qz (fun z h ↦ by
        rw [twistedLoopBlowUpSectorDiffeomorph_mk_apply] at h
        exact ⟨z.1, by simpa only [val_twistedLoopBlowUpSector] using congrArg Subtype.val h⟩) hqz
    have hdel : SatisfiesDelayEq B E z :=
      (satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp hQ₀ B hE z).mpr
        (by rw [hz]; exact hode)
    have hodd : HasOddCollisionalWinding Q₀ B E q :=
      ⟨hq_coll, BlownUpTwistedLoop.ofTwistedLoop z, by rwa [BlownUpTwistedLoop.coe_ofTwistedLoop],
        by rw [twistedCollisionalBlowUp_ofTwistedLoop, hz]⟩
    have hmod : ((2 * n + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast; rw [(by decide : (2 : ZMod 2) = 0), zero_mul, zero_add]
    rw [collisionalWindingModTwo_eq_one_iff.mpr hodd, hn, hmod]

/-! ### 4. Main Collisional Correspondence Theorem -/

private noncomputable def mainCollisionalCorrespondenceMap {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    InvolutionQuotient
        {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z} ⊕
      InvolutionQuotient
        {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z} →
      {q : UnitAddCircle → ℂ // IsCollisionalPeriodicOrbit Q₀ B E q} :=
  Sum.elim
    (Quotient.lift (s := involutionSetoid _)
      (fun z ↦ ⟨collisionalBlowUp z.1,
        isCollisionalPeriodicOrbit_collisionalBlowUp hQ₀
          (continuousOn_magneticField_of_extDeriv hQ₀ hA hdA) hE
          ((isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z.1).mp z.2)⟩)
      fun a b hab ↦ by
        rcases involutionSetoid_rel_iff.mp hab with rfl | rfl
        · rfl
        · exact Subtype.ext (collisionalBlowUp_neg b.1))
    (Quotient.lift (s := involutionSetoid _)
      (fun z ↦ ⟨twistedCollisionalBlowUp z.1,
        isCollisionalPeriodicOrbit_twistedCollisionalBlowUp hQ₀
          (continuousOn_magneticField_of_extDeriv hQ₀ hA hdA) hE
          ((isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z.1).mp z.2)⟩)
      fun a b hab ↦ by
        rcases involutionSetoid_rel_iff.mp hab with rfl | rfl
        · rfl
        · exact Subtype.ext (twistedCollisionalBlowUp_neg b.1))

private lemma bijective_mainCollisionalCorrespondenceMap {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    Bijective (mainCollisionalCorrespondenceMap hQ₀ hA hdA hE) := by
  have hB : ContinuousOn B Q₀ := continuousOn_magneticField_of_extDeriv hQ₀ hA hdA
  refine ⟨?_, fun q ↦ ?_⟩
  · rintro (q₁ | q₁) (q₂ | q₂) hq
    · refine congrArg Sum.inl (Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq)
      have hdel₁ := (isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₁.1).mp z₁.2
      have hdel₂ := (isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₂.1).mp z₂.2
      rw [quotient_mk_involutionSetoid_eq_iff]
      exact (eq_or_eq_neg_blownUpFreeLoop_of_collisionalBlowUp_eq hQ₀ hB hE hdel₁ hdel₂
        (congrArg Subtype.val hz)).imp Subtype.ext Subtype.ext
    · refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
      exact (collisionalBlowUp_ne_twistedCollisionalBlowUp hQ₀ hB hE
        ((isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₁.1).mp z₁.2)
        ((isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₂.1).mp z₂.2)
        (congrArg Subtype.val hz)).elim
    · refine Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq
      exact (collisionalBlowUp_ne_twistedCollisionalBlowUp hQ₀ hB hE
        ((isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₂.1).mp z₂.2)
        ((isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₁.1).mp z₁.2)
        (congrArg Subtype.val hz).symm).elim
    · refine congrArg Sum.inr (Quotient.inductionOn₂ q₁ q₂ (fun z₁ z₂ hz ↦ ?_) hq)
      have hdel₁ :=
        (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₁.1).mp z₁.2
      have hdel₂ :=
        (isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z₂.1).mp z₂.2
      rw [quotient_mk_involutionSetoid_eq_iff]
      exact (eq_or_eq_neg_blownUpTwistedLoop_of_twistedCollisionalBlowUp_eq hQ₀ hB hE hdel₁ hdel₂
        (congrArg Subtype.val hz)).imp Subtype.ext Subtype.ext
  · rcases (isCollisionalPeriodicOrbit_iff_exists_criticalPointBlownUpAction hQ₀ hA hdA hE q.1).mp
        q.2 with ⟨z, hz, hblow⟩ | ⟨z, hz, hblow⟩
    · exact ⟨Sum.inl (Quotient.mk (involutionSetoid _) ⟨z, hz⟩), Subtype.ext hblow⟩
    · exact ⟨Sum.inr (Quotient.mk (involutionSetoid _) ⟨z, hz⟩), Subtype.ext hblow⟩

/-- **Bundled main correspondence bijection**: one-to-one correspondence between
$\mathrm{crit}(\mathcal{F})/I$ on untwisted and twisted blown-up loops and collisional periodic
solutions of the planar Stark-Zeeman ODE on $Q_0$. -/
noncomputable def mainCollisionalCorrespondenceEquiv {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    InvolutionQuotient
        {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z} ⊕
      InvolutionQuotient
        {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z} ≃
      {q : UnitAddCircle → ℂ // IsCollisionalPeriodicOrbit Q₀ B E q} :=
  Equiv.ofBijective (mainCollisionalCorrespondenceMap hQ₀ hA hdA hE)
    (bijective_mainCollisionalCorrespondenceMap hQ₀ hA hdA hE)

@[simp]
theorem mainCollisionalCorrespondenceEquiv_inl_mk {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z}) :
    (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE
      (Sum.inl (Quotient.mk (involutionSetoid _) z))).1 = collisionalBlowUp z.1 := by rfl

@[simp]
theorem mainCollisionalCorrespondenceEquiv_inr_mk {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : {z : BlownUpTwistedLoop Q₀ // IsTwistedCriticalPointBlownUpAction A E z}) :
    (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE
      (Sum.inr (Quotient.mk (involutionSetoid _) z))).1 = twistedCollisionalBlowUp z.1 := by rfl

/-- An equivalence class $c \in \mathrm{crit}(\mathcal{F})/I$ maps to a collisional periodic
solution of even winding number if and only if $c$ lies in the untwisted summand (`c.isLeft`). -/
@[simp]
theorem hasEvenCollisionalWinding_mainCollisionalCorrespondenceEquiv_iff {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Q₀) (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (c : InvolutionQuotient {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z} ⊕
      InvolutionQuotient {z : BlownUpTwistedLoop Q₀ //
        IsTwistedCriticalPointBlownUpAction A E z}) :
    HasEvenCollisionalWinding Q₀ B E
        (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1 ↔ c.isLeft := by
  have hB := continuousOn_magneticField_of_extDeriv hQ₀ hA hdA
  rcases c with qz | qz
  · refine Quotient.inductionOn qz fun z ↦ iff_of_true ?_ rfl
    rw [mainCollisionalCorrespondenceEquiv_inl_mk]
    exact (hasEvenCollisionalWinding_iff_exists_criticalPoint hQ₀ hA hdA hE _).mpr ⟨z.1, z.2, rfl⟩
  · refine Quotient.inductionOn qz fun z ↦ iff_of_false ?_ (by simp)
    rw [mainCollisionalCorrespondenceEquiv_inr_mk]
    exact fun heven ↦ not_hasEven_and_hasOddCollisionalWinding hQ₀ hB hE _ ⟨heven,
      (hasOddCollisionalWinding_iff_exists_twistedCriticalPoint hQ₀ hA hdA hE _).mpr
        ⟨z.1, z.2, rfl⟩⟩

/-- An equivalence class $c \in \mathrm{crit}(\mathcal{F})/I$ maps to a collisional periodic
solution of odd winding number if and only if $c$ lies in the twisted summand (`c.isRight`). -/
@[simp]
theorem hasOddCollisionalWinding_mainCollisionalCorrespondenceEquiv_iff {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Q₀) (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (c : InvolutionQuotient {z : BlownUpFreeLoop Q₀ // IsCriticalPointBlownUpAction A E z} ⊕
      InvolutionQuotient {z : BlownUpTwistedLoop Q₀ //
        IsTwistedCriticalPointBlownUpAction A E z}) :
    HasOddCollisionalWinding Q₀ B E
        (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1 ↔ c.isRight := by
  have hB := continuousOn_magneticField_of_extDeriv hQ₀ hA hdA
  rcases c with qz | qz
  · refine Quotient.inductionOn qz fun z ↦ iff_of_false ?_ (by simp)
    rw [mainCollisionalCorrespondenceEquiv_inl_mk]
    exact fun hodd ↦ not_hasEven_and_hasOddCollisionalWinding hQ₀ hB hE _
      ⟨(hasEvenCollisionalWinding_iff_exists_criticalPoint hQ₀ hA hdA hE _).mpr ⟨z.1, z.2, rfl⟩,
        hodd⟩
  · refine Quotient.inductionOn qz fun z ↦ iff_of_true ?_ rfl
    rw [mainCollisionalCorrespondenceEquiv_inr_mk]
    exact (hasOddCollisionalWinding_iff_exists_twistedCriticalPoint hQ₀ hA hdA hE _).mpr
      ⟨z.1, z.2, rfl⟩

/-- Headline correspondence theorem between $\mathrm{crit}(\mathcal{F})/I$ and collisional
periodic solutions of the time-dependent planar Stark-Zeeman ODE:
1. `mainCollisionalCorrespondenceEquiv` is a bijection onto collisional periodic solutions;
2. untwisted critical points correspond to collisional solutions of even winding number;
3. twisted critical points correspond to collisional solutions of odd winding number;
4. critical points of $\mathcal{F}$ are precisely the solutions of `SatisfiesDelayEq`. -/
theorem main_correspondence_theorem {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} {B : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Q₀)
    (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E) :
    Bijective (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE) ∧
      (∀ c,
        (c.isLeft ↔ HasEvenCollisionalWinding Q₀ B E
          (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1) ∧
        (c.isLeft ↔ collisionalWindingModTwo Q₀ B E
          (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1 = 0)) ∧
      (∀ c,
        (c.isRight ↔ HasOddCollisionalWinding Q₀ B E
          (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1) ∧
        (c.isRight ↔ collisionalWindingModTwo Q₀ B E
          (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1 = 1)) ∧
      (∀ z : BlownUpFreeLoop Q₀,
        IsCriticalPointBlownUpAction A E z ↔ SatisfiesDelayEq B E z.periodicLift) ∧
      (∀ z : BlownUpTwistedLoop Q₀,
        IsTwistedCriticalPointBlownUpAction A E z ↔ SatisfiesDelayEq B E z) := by
  have hB := continuousOn_magneticField_of_extDeriv hQ₀ hA hdA
  refine ⟨(mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE).bijective,
    fun c ↦ ?_, fun c ↦ ?_,
    fun z ↦ isCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z,
    fun z ↦ isTwistedCriticalPointBlownUpAction_iff_satisfiesDelayEq hQ₀ hA hdA hE z⟩
  · have heven := (hasEvenCollisionalWinding_mainCollisionalCorrespondenceEquiv_iff
      hQ₀ hA hdA hE c).symm
    exact ⟨heven, heven.trans (collisionalWindingModTwo_eq_zero_iff hQ₀ hB hE
      (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).2).symm⟩
  · have hodd := (hasOddCollisionalWinding_mainCollisionalCorrespondenceEquiv_iff
      hQ₀ hA hdA hE c).symm
    exact ⟨hodd, hodd.trans collisionalWindingModTwo_eq_one_iff.symm⟩

/-- Potential-free formulation of the main correspondence theorem from smooth $B$ on open
$Q_0$. -/
theorem exists_magneticPotential_main_correspondence {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} (hB : ContDiffOn ℝ ∞ B Q₀) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) :
    ∃ (A : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A Q₀)
      (hdA : ∀ q ∈ Q₀, extDeriv A q = magneticTwoForm B q),
      Bijective (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE) ∧
        (∀ c,
          (c.isLeft ↔ HasEvenCollisionalWinding Q₀ B E
            (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1) ∧
          (c.isRight ↔ HasOddCollisionalWinding Q₀ B E
            (mainCollisionalCorrespondenceEquiv hQ₀ hA hdA hE c).1)) ∧
        (∀ z : BlownUpFreeLoop Q₀,
          IsCriticalPointBlownUpAction A E z ↔ SatisfiesDelayEq B E z.periodicLift) ∧
        (∀ z : BlownUpTwistedLoop Q₀,
          IsTwistedCriticalPointBlownUpAction A E z ↔ SatisfiesDelayEq B E z) := by
  obtain ⟨A, hA, hdA⟩ := exists_magneticPotential_of_isOpen hQ₀ hB
  obtain ⟨hbij, heven, hodd, hdel_free, hdel_tw⟩ := main_correspondence_theorem hQ₀ hA hdA hE
  exact ⟨A, hA, hdA, hbij, fun c ↦ ⟨(heven c).1, (hodd c).1⟩, hdel_free, hdel_tw⟩

/-! ### 5. End-to-End Instantiations on Collisional and Magnetized Non-Autonomous Orbits -/

/-- **Concrete even-winding collisional periodic orbit**: the extended blow-up of
`untwistedCollisionalKeplerLoop` collides at $t = 0$, satisfies `HasEvenCollisionalWinding`, and
has `collisionalWindingModTwo = 0`. -/
theorem isCollisionalPeriodicOrbit_and_evenWinding_untwistedCollisionalKepler :
    IsCollisionalPeriodicOrbit (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (collisionalBlowUp untwistedCollisionalKeplerLoop) ∧
      collisionalBlowUp untwistedCollisionalKeplerLoop 0 = 0 ∧
      HasEvenCollisionalWinding (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (collisionalBlowUp untwistedCollisionalKeplerLoop) ∧
      collisionalWindingModTwo (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (collisionalBlowUp untwistedCollisionalKeplerLoop) = 0 := by
  obtain ⟨_, hz0, _, hdelay, _⟩ := isCriticalPoint_untwistedCollisionalKeplerLoop
  have hE : IsSmoothElectricPotential (univ : Set ℂ) (fun _ _ ↦ 0) :=
    (isSmoothElectricPotential_iff_contDiffOn isOpen_univ _).mpr contDiffOn_const
  have hcoll := isCollisionalPeriodicOrbit_collisionalBlowUp isOpen_univ continuousOn_const hE
    hdelay
  have hfin := finite_zeros_Icc_of_satisfiesDelayEq isOpen_univ continuousOn_const hE
    untwistedCollisionalKeplerLoop.contDiff_periodicLift
    untwistedCollisionalKeplerLoop.normSqIntegral_periodicLift_pos
    untwistedCollisionalKeplerLoop.periodicLift_sq_mem hdelay
  have hper_norm : ∀ s : ℝ, ‖untwistedCollisionalKeplerLoop.periodicLift (s + 1)‖ =
      ‖untwistedCollisionalKeplerLoop.periodicLift s‖ :=
    fun s ↦ by rw [untwistedCollisionalKeplerLoop.periodic_periodicLift s]
  have h0 : collisionalBlowUp untwistedCollisionalKeplerLoop 0 = 0 := by
    rw [← QuotientAddGroup.mk_zero, collisionalBlowUp_coe _ hfin 0, blownUpCurve_apply,
      reparamInvLift_zero untwistedCollisionalKeplerLoop.contDiff_periodicLift hper_norm
        untwistedCollisionalKeplerLoop.normSqIntegral_periodicLift_pos hfin,
      BlownUpFreeLoop.periodicLift_apply, QuotientAddGroup.mk_zero, hz0, zero_pow two_ne_zero]
  have heven : HasEvenCollisionalWinding (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (collisionalBlowUp untwistedCollisionalKeplerLoop) :=
    ⟨hcoll, untwistedCollisionalKeplerLoop, hdelay, rfl⟩
  exact ⟨hcoll, h0, heven,
    (collisionalWindingModTwo_eq_zero_iff isOpen_univ continuousOn_const hE hcoll).mpr heven⟩

/-- Concrete instantiation of `CollisionIntervalDecomposition` on the untwisted collisional Kepler
orbit `collisionalBlowUp untwistedCollisionalKeplerLoop`. -/
noncomputable def untwistedCollisionalKeplerDecomposition :
    CollisionIntervalDecomposition (collisionalBlowUp untwistedCollisionalKeplerLoop) :=
  collisionIntervalDecompositionOfFinite
    (isCollisionalPeriodicOrbit_and_evenWinding_untwistedCollisionalKepler.1.2.2.1)

/-- `untwistedCollisionalKeplerDecomposition` has at least one open collision arc since
`collisionalBlowUp untwistedCollisionalKeplerLoop 0 = 0`. -/
theorem untwistedCollisionalKeplerDecomposition_count_pos :
    0 < untwistedCollisionalKeplerDecomposition.count :=
  collisionIntervalDecompositionOfFinite_count_pos _
    ⟨0, isCollisionalPeriodicOrbit_and_evenWinding_untwistedCollisionalKepler.2.1⟩

/-- **Concrete odd-winding collisional periodic orbit in a non-autonomous electric potential**:
in `transverseTimeDepPotential` ($\partial_t E \neq 0$), the extended blow-up of
`twistedCollisionalTimeDepLoop` collides at $t = 0$, satisfies `HasOddCollisionalWinding`, and has
`collisionalWindingModTwo = 1`. -/
theorem isCollisionalPeriodicOrbit_and_oddWinding_twistedCollisionalTimeDep :
    timeDerivElectric transverseTimeDepPotential 0 Complex.I ≠ 0 ∧
      IsCollisionalPeriodicOrbit (univ : Set ℂ) (fun _ ↦ 0) transverseTimeDepPotential
        (twistedCollisionalBlowUp twistedCollisionalTimeDepLoop) ∧
      twistedCollisionalBlowUp twistedCollisionalTimeDepLoop 0 = 0 ∧
      HasOddCollisionalWinding (univ : Set ℂ) (fun _ ↦ 0) transverseTimeDepPotential
        (twistedCollisionalBlowUp twistedCollisionalTimeDepLoop) ∧
      collisionalWindingModTwo (univ : Set ℂ) (fun _ ↦ 0) transverseTimeDepPotential
        (twistedCollisionalBlowUp twistedCollisionalTimeDepLoop) = 1 := by
  obtain ⟨hE, htd_ne, hz0, hdelay, _⟩ := isTwistedCriticalPoint_twistedCollisionalTimeDepLoop
  have hcoll := isCollisionalPeriodicOrbit_twistedCollisionalBlowUp isOpen_univ continuousOn_const
    hE hdelay
  have hfin := finite_zeros_Icc_of_satisfiesDelayEq isOpen_univ continuousOn_const hE
    twistedCollisionalTimeDepLoop.contDiff_toFun twistedCollisionalTimeDepLoop.normSqIntegral_pos
    twistedCollisionalTimeDepLoop.apply_sq_mem hdelay
  have h0 : twistedCollisionalBlowUp twistedCollisionalTimeDepLoop 0 = 0 := by
    rw [← QuotientAddGroup.mk_zero, twistedCollisionalBlowUp_coe _ hfin 0, blownUpCurve_apply,
      reparamInvLift_zero twistedCollisionalTimeDepLoop.contDiff_toFun
        twistedCollisionalTimeDepLoop.norm_add_one
        twistedCollisionalTimeDepLoop.normSqIntegral_pos hfin,
      hz0, zero_pow two_ne_zero]
  have hodd : HasOddCollisionalWinding (univ : Set ℂ) (fun _ ↦ 0) transverseTimeDepPotential
      (twistedCollisionalBlowUp twistedCollisionalTimeDepLoop) :=
    ⟨hcoll, twistedCollisionalTimeDepLoop, hdelay, rfl⟩
  exact ⟨htd_ne, hcoll, h0, hodd, collisionalWindingModTwo_eq_one_iff.mpr hodd⟩

/-- The magnetized non-autonomous periodic orbit `unitCircleLoop` has integer winding number
$1$. -/
@[simp]
theorem loopWindingNumber_unitCircleLoop : loopWindingNumber unitCircleLoop = 1 := by
  rw [loopWindingNumber_def]
  have hne : ∀ t : ℝ, unitCircleLoop.periodicLift t ≠ 0 :=
    fun t ↦ (unitCircleLoop.periodicLift_mem t).2
  refine (eq_curveWindingInt_of_integral unitCircleLoop.contDiff_periodicLift
    unitCircleLoop.periodic_periodicLift hne ?_).symm
  have hquot :
      (fun t : ℝ ↦ deriv unitCircleLoop.periodicLift t / unitCircleLoop.periodicLift t) =
        fun _ ↦ 2 * Real.pi * I := by
    ext t
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * I * (s : ℂ)) (2 * Real.pi * I) t := by
      simpa [Complex.real_smul, mul_one] using
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul (2 * Real.pi * I)
    have hd : HasDerivAt unitCircleLoop.periodicLift
        ((2 * Real.pi * I) * unitCircleLoop.periodicLift t) t := by
      rw [periodicLift_unitCircleLoop]
      exact hd_lin.cexp.congr_deriv (by ring)
    rw [hd.deriv, mul_div_cancel_right₀ _ (hne t)]
  rw [hquot, intervalIntegral.integral_const]
  simp

/-- **Concrete magnetized non-autonomous regular orbit compatibility**: on `unitCircleLoop`
($B = 1 \neq 0$, $\partial_t E \neq 0$), `collisionalWindingModTwo` equals
$1 \in \mathbb{Z}/2\mathbb{Z}$, matching `loopWindingNumber unitCircleLoop = 1`. -/
theorem collisionalWindingModTwo_unitCircleLoop :
    unitMagneticField 0 ≠ 0 ∧
      timeDerivElectric rotatingElectricPotential 0 Complex.I ≠ 0 ∧
      loopWindingNumber unitCircleLoop = 1 ∧
      collisionalWindingModTwo (univ : Set ℂ) unitMagneticField rotatingElectricPotential
        unitCircleLoop = 1 := by
  have hode := isStarkZeemanPeriodicOrbit_and_criticalPoint_unitCircleLoop.1
  have hB_cont : ContinuousOn unitMagneticField (univ : Set ℂ) := by
    rw [unitMagneticField_def]; exact continuousOn_const
  have hmod := collisionalWindingModTwo_of_isStarkZeemanPeriodicOrbit isOpen_univ
    hB_cont isSmoothElectricPotential_rotating hode
  rw [loopWindingNumber_unitCircleLoop, Int.cast_one] at hmod
  exact ⟨by simp, timeDerivElectric_rotating_ne_zero, loopWindingNumber_unitCircleLoop, hmod⟩

end Papers.arxiv_2503_09209
