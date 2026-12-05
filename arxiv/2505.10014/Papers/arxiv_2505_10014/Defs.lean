module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Core Definitions and Travel-Time Coordinate Inverse for the Generalized Bathtub Model

This module defines the fundamental quantities of the generalized bathtub model from
`arXiv:2505.10014v1` (Section 2 and Section 3.1.1) and establishes the one-dimensional inverse
function $\tau = z^{-1}$ for strictly positive continuous network travel speeds.

## Main declarations

* `enteringRate`, `cumulDemand`, `totalEntering`: entering rate $f(t, x) = f(t) \phi(t, x)$,
  cumulative demand $F(t, x) = F_0(x) + \int_0^t f(s, x)\,\mathrm{d}s$, and total entering trips
  $F(t) = F_{0,\infty} + \int_0^t f(s)\,\mathrm{d}s$.
* `networkTravelDist`, `charDist`, `remDistAt`: cumulative network travel distance
  $z(t) = \int_0^t v(s)\,\mathrm{d}s$, characteristic distance $\theta = x + z(t)$, and remaining
  distance $y = x + z(t) - z(s)$.
* `cumulFlow`, `completedTrips`, `activeTrips`, `remTrips`: cumulative number of trips ahead
  $N(t, x)$, completed trips $G(t) = N(t, 0)$, active trips $\lambda(t) = F(t) - G(t)$, and
  complement $K(t, x) = F(t) - N(t, x)$.
* `IsNFDClosed`: Assumption 2 (network fundamental diagram speed closure
  $v(t) = V(\lambda(t) / L)$).
* `travelTime`: inverse coordinate map $\tau = z^{-1}$ on $[0, z(T)]$, with monotonicity,
  bijection identities, continuity, and `HasDerivAt` formula $\tau'(z_0) = v(\tau(z_0))^{-1}$.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 2.1: `enteringRate`, `cumulDemand`,
    `totalEntering`, `networkTravelDist`, `charDist`, `remDistAt`, `cumulFlow`,
    `completedTrips`, `activeTrips`.
  * Section 2.2: `IsNFDClosed`, `remTrips`.
  * Section 3.1.1 (line 287): `travelTime` and `hasDerivAt_travelTime`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2505_10014

/-! ### 1. Demand, Kinematics, and Cumulative Flow Definitions -/

section CoreDefs

/-- Entering rate of trips with lengths at most `x` at time `t`: $f(t, x) = f(t) \phi(t, x)$. -/
def enteringRate (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  f t * φ t x

theorem enteringRate_def (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    enteringRate f φ = fun t x ↦ f t * φ t x := rfl

theorem enteringRate_apply (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    enteringRate f φ t x = f t * φ t x := rfl

/-- Cumulative number of trips entering before `t` with lengths at most `x`:
$F(t, x) = F_0(x) + \int_0^t f(s) \phi(s, x)\,\mathrm{d}s$. -/
def cumulDemand (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  F₀ x + ∫ s in (0 : ℝ)..t, enteringRate f φ s x

theorem cumulDemand_def (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    cumulDemand F₀ f φ = fun t x ↦ F₀ x + ∫ s in (0 : ℝ)..t, enteringRate f φ s x := rfl

theorem cumulDemand_apply (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    cumulDemand F₀ f φ t x = F₀ x + ∫ s in (0 : ℝ)..t, enteringRate f φ s x := rfl

@[simp]
theorem cumulDemand_zero (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) :
    cumulDemand F₀ f φ 0 x = F₀ x := by
  simp [cumulDemand_apply]

/-- Total number of trips having entered the network by time `t`:
$F(t) = F_{0,\infty} + \int_0^t f(s)\,\mathrm{d}s$. -/
def totalEntering (F₀_inf : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  F₀_inf + ∫ s in (0 : ℝ)..t, f s

theorem totalEntering_def (F₀_inf : ℝ) (f : ℝ → ℝ) :
    totalEntering F₀_inf f = fun t ↦ F₀_inf + ∫ s in (0 : ℝ)..t, f s := rfl

theorem totalEntering_apply (F₀_inf : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    totalEntering F₀_inf f t = F₀_inf + ∫ s in (0 : ℝ)..t, f s := rfl

@[simp]
theorem totalEntering_zero (F₀_inf : ℝ) (f : ℝ → ℝ) :
    totalEntering F₀_inf f 0 = F₀_inf := by
  simp [totalEntering_apply]

/-- Cumulative network travel distance at time `t`: $z(t) = \int_0^t v(s)\,\mathrm{d}s$. -/
def networkTravelDist (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, v s

theorem networkTravelDist_def (v : ℝ → ℝ) :
    networkTravelDist v = fun t ↦ ∫ s in (0 : ℝ)..t, v s := rfl

theorem networkTravelDist_apply (v : ℝ → ℝ) (t : ℝ) :
    networkTravelDist v t = ∫ s in (0 : ℝ)..t, v s := rfl

@[simp]
theorem networkTravelDist_zero (v : ℝ → ℝ) : networkTravelDist v 0 = 0 := by
  simp [networkTravelDist_apply]

/-- Characteristic distance $\theta = x + z(t)$ of a trip with remaining distance `x` at `t`. -/
def charDist (v : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x + networkTravelDist v t

theorem charDist_def (v : ℝ → ℝ) :
    charDist v = fun t x ↦ x + networkTravelDist v t := rfl

theorem charDist_apply (v : ℝ → ℝ) (t x : ℝ) :
    charDist v t x = x + networkTravelDist v t := rfl

@[simp]
theorem charDist_zero_time (v : ℝ → ℝ) (x : ℝ) : charDist v 0 x = x := by
  simp [charDist_apply]

/-- Remaining distance at time `s` of the trip passing `(t, x)`:
$y = x + z(t) - z(s)$. -/
def remDistAt (v : ℝ → ℝ) (s t x : ℝ) : ℝ :=
  x + networkTravelDist v t - networkTravelDist v s

theorem remDistAt_def (v : ℝ → ℝ) :
    remDistAt v = fun s t x ↦ x + networkTravelDist v t - networkTravelDist v s := rfl

theorem remDistAt_apply (v : ℝ → ℝ) (s t x : ℝ) :
    remDistAt v s t x = x + networkTravelDist v t - networkTravelDist v s := rfl

@[simp]
theorem remDistAt_self (v : ℝ → ℝ) (t x : ℝ) : remDistAt v t t x = x := by
  simp [remDistAt_apply]

/-- Cumulative number of trips entering before `t` and ahead of a trip at `(t, x)`:
$N(t, x) = F_0(x + z(t)) + \int_0^t f(s, x + z(t) - z(s))\,\mathrm{d}s$. -/
def cumulFlow (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t x : ℝ) : ℝ :=
  F₀ (x + networkTravelDist v t) +
    ∫ s in (0 : ℝ)..t, enteringRate f φ s (x + networkTravelDist v t - networkTravelDist v s)

theorem cumulFlow_def (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    cumulFlow F₀ f φ v = fun t x ↦
      F₀ (x + networkTravelDist v t) +
        ∫ s in (0 : ℝ)..t,
          enteringRate f φ s (x + networkTravelDist v t - networkTravelDist v s) := rfl

theorem cumulFlow_apply (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t x : ℝ) :
    cumulFlow F₀ f φ v t x =
      F₀ (x + networkTravelDist v t) +
        ∫ s in (0 : ℝ)..t,
          enteringRate f φ s (x + networkTravelDist v t - networkTravelDist v s) := rfl

@[simp]
theorem cumulFlow_zero_time (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    cumulFlow F₀ f φ v 0 x = F₀ x := by
  simp [cumulFlow_apply]

/-- Number of completed trips at time `t`: $G(t) = N(t, 0)$. -/
def completedTrips (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  cumulFlow F₀ f φ v t 0

theorem completedTrips_def (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    completedTrips F₀ f φ v = fun t ↦ cumulFlow F₀ f φ v t 0 := rfl

theorem completedTrips_apply (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    completedTrips F₀ f φ v t = cumulFlow F₀ f φ v t 0 := rfl

/-- Number of active trips in the network at time `t`: $\lambda(t) = F(t) - N(t, 0)$. -/
def activeTrips (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  totalEntering F₀_inf f t - completedTrips F₀ f φ v t

theorem activeTrips_def (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    activeTrips F₀_inf F₀ f φ v =
      fun t ↦ totalEntering F₀_inf f t - completedTrips F₀ f φ v t := rfl

theorem activeTrips_apply (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (t : ℝ) :
    activeTrips F₀_inf F₀ f φ v t =
      totalEntering F₀_inf f t - completedTrips F₀ f φ v t := rfl

@[simp]
theorem activeTrips_zero (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    activeTrips F₀_inf F₀ f φ v 0 = F₀_inf - F₀ 0 := by
  simp [activeTrips_apply, completedTrips_apply]

/-- Number of active trips with remaining distances not smaller than `x` at `t`:
$K(t, x) = F(t) - N(t, x)$. -/
def remTrips (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  totalEntering F₀_inf f t - cumulFlow F₀ f φ v t x

theorem remTrips_def (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    remTrips F₀_inf F₀ f φ v = fun t x ↦ totalEntering F₀_inf f t - cumulFlow F₀ f φ v t x := rfl

theorem remTrips_apply (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (t x : ℝ) :
    remTrips F₀_inf F₀ f φ v t x = totalEntering F₀_inf f t - cumulFlow F₀ f φ v t x := rfl

/-- At zero remaining distance, `remTrips` coincides with `activeTrips`: $K(t, 0) = \lambda(t)$. -/
theorem remTrips_zero_space (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (t : ℝ) :
    remTrips F₀_inf F₀ f φ v t 0 = activeTrips F₀_inf F₀ f φ v t := rfl

/-- Conservation partition of total entering trips into active trips at or beyond `x` and
cumulative flow ahead of `x`: $K(t, x) + N(t, x) = F(t)$. -/
theorem remTrips_add_cumulFlow (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (v : ℝ → ℝ) (t x : ℝ) :
    remTrips F₀_inf F₀ f φ v t x + cumulFlow F₀ f φ v t x = totalEntering F₀_inf f t := by
  rw [remTrips_apply]; ring

/-- Network fundamental diagram (NFD) speed-density closure on a time set `I`:
$v(t) = V(\lambda(t) / L)$ for all $t \in I$. -/
def IsNFDClosed (V : ℝ → ℝ) (L : ℝ) (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, v t = V (activeTrips F₀_inf F₀ f φ v t / L)

@[simp]
theorem isNFDClosed_iff (V : ℝ → ℝ) (L : ℝ) (F₀_inf : ℝ) (F₀ : ℝ → ℝ) (f : ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (I : Set ℝ) :
    IsNFDClosed V L F₀_inf F₀ f φ v I ↔
      ∀ t ∈ I, v t = V (activeTrips F₀_inf F₀ f φ v t / L) := Iff.rfl

end CoreDefs

/-! ### 2. Coordinate Inverse $\tau = z^{-1}$ for Positive Speed -/

section TravelTimeInverse

/-- Inverse function $t = \tau(z)$ of the cumulative network travel distance $z(t)$ restricted
to the study interval $[0, T]$. -/
def travelTime (v : ℝ → ℝ) (T : ℝ) (z₀ : ℝ) : ℝ :=
  Function.invFunOn (networkTravelDist v) (Icc 0 T) z₀

theorem travelTime_def (v : ℝ → ℝ) (T : ℝ) :
    travelTime v T = Function.invFunOn (networkTravelDist v) (Icc 0 T) := rfl

/-- On $[0, T]$ with $0 \le T$ and $v$ continuous on $[0, T]$, `networkTravelDist v` is
differentiable with derivative `v t` at every interior point $t \in (0, T)$. -/
theorem hasDerivAt_networkTravelDist {v : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (networkTravelDist v) (v t) t := by
  have hcont : ContinuousOn v [[0, T]] := by rwa [uIcc_of_le hT]
  have hint : IntervalIntegrable v volume 0 t :=
    hcont.intervalIntegrable.mono_set
      ((uIcc_subset_Icc (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self ht)).trans
        (by rw [uIcc_of_le hT]))
  have hmeas : StronglyMeasurableAtFilter v (𝓝 t) :=
    (hv.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hct : ContinuousAt v t :=
    hv.continuousAt (Icc_mem_nhds ht.1 ht.2)
  simpa [networkTravelDist_def] using intervalIntegral.integral_hasDerivAt_right hint hmeas hct

/-- `networkTravelDist v` is continuous on $[0, T]$ whenever $v$ is continuous on $[0, T]$. -/
theorem continuousOn_networkTravelDist {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (networkTravelDist v) (Icc 0 T) := by
  have hcont : ContinuousOn v [[0, T]] := by rwa [uIcc_of_le hT]
  have hint : IntervalIntegrable v volume 0 T := hcont.intervalIntegrable
  have ha : (0 : ℝ) ∈ [[0, T]] := by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT
  have hprim : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, v s) [[0, T]] :=
    intervalIntegral.continuousOn_primitive_interval' hint ha
  rw [uIcc_of_le hT] at hprim
  simpa [networkTravelDist_def] using hprim

/-- When $v$ is continuous on $[0, T]$ and strictly positive on $(0, T)$, `networkTravelDist v`
is strictly monotone on $[0, T]$. -/
theorem strictMonoOn_networkTravelDist {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ t ∈ Ioo 0 T, 0 < v t) :
    StrictMonoOn (networkTravelDist v) (Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) (continuousOn_networkTravelDist hT hv) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_networkTravelDist hT hv ht).deriv]
  exact hv_pos t ht

/-- Image of $[0, T]$ under `networkTravelDist v` equals $[0, z(T)]$. -/
theorem image_networkTravelDist_Icc {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ t ∈ Ioo 0 T, 0 < v t) :
    networkTravelDist v '' Icc 0 T = Icc 0 (networkTravelDist v T) := by
  have hmono := strictMonoOn_networkTravelDist hT hv hv_pos
  have hcont := continuousOn_networkTravelDist hT hv
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using hmono.monotoneOn (left_mem_Icc.mpr hT) ht ht.1
    · exact hmono.monotoneOn ht (right_mem_Icc.mpr hT) ht.2
  · intro y hy
    have hy' : y ∈ Icc (networkTravelDist v 0) (networkTravelDist v T) := by simpa using hy
    exact intermediate_value_Icc hT hcont hy'

/-- Image of $(0, T)$ under `networkTravelDist v` equals $(0, z(T))$. -/
theorem image_networkTravelDist_Ioo {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ t ∈ Ioo 0 T, 0 < v t) :
    networkTravelDist v '' Ioo 0 T = Ioo 0 (networkTravelDist v T) := by
  have hmono := strictMonoOn_networkTravelDist hT hv hv_pos
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using hmono (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self ht) ht.1
    · exact hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT) ht.2
  · intro y hy
    obtain ⟨t, ht, hzt⟩ := (image_networkTravelDist_Icc hT hv hv_pos).symm.subset
      ⟨hy.1.le, hy.2.le⟩
    refine ⟨t, ⟨?_, ?_⟩, hzt⟩
    · refine lt_of_le_of_ne ht.1 ?_
      rintro rfl
      rw [networkTravelDist_zero] at hzt
      exact hy.1.ne hzt
    · refine lt_of_le_of_ne ht.2 ?_
      rintro rfl
      exact hy.2.ne hzt.symm

/-- Left inverse identity $\tau(z(t)) = t$ for $t \in [0, T]$. -/
theorem travelTime_networkTravelDist_eq {v : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (ht : t ∈ Icc 0 T) :
    travelTime v T (networkTravelDist v t) = t :=
  (strictMonoOn_networkTravelDist hT hv hv_pos).injOn.leftInvOn_invFunOn ht

/-- Right inverse identity $z(\tau(z_0)) = z_0$ for $z_0 \in [0, z(T)]$. -/
theorem networkTravelDist_travelTime_eq {v : ℝ → ℝ} {T z₀ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) :
    networkTravelDist v (travelTime v T z₀) = z₀ := by
  have him : z₀ ∈ networkTravelDist v '' Icc 0 T := by
    rwa [image_networkTravelDist_Icc hT hv hv_pos]
  exact Function.invFunOn_eq him

/-- $\tau(z_0) \in [0, T]$ for $z_0 \in [0, z(T)]$. -/
theorem travelTime_mem_Icc {v : ℝ → ℝ} {T z₀ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) :
    travelTime v T z₀ ∈ Icc 0 T := by
  have him : z₀ ∈ networkTravelDist v '' Icc 0 T := by
    rwa [image_networkTravelDist_Icc hT hv hv_pos]
  exact Function.invFunOn_mem him

/-- $\tau(z_0) \in (0, T)$ for $z_0 \in (0, z(T))$. -/
theorem travelTime_mem_Ioo {v : ℝ → ℝ} {T z₀ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Ioo 0 (networkTravelDist v T)) :
    travelTime v T z₀ ∈ Ioo 0 T := by
  obtain ⟨t, ht, rfl⟩ := (image_networkTravelDist_Ioo hT hv hv_pos).symm.subset hz
  rwa [travelTime_networkTravelDist_eq hT hv hv_pos (Ioo_subset_Icc_self ht)]

@[simp]
theorem travelTime_zero {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) :
    travelTime v T 0 = 0 := by
  simpa using travelTime_networkTravelDist_eq hT hv hv_pos (left_mem_Icc.mpr hT)

/-- $\tau$ is strictly monotone on $[0, z(T)]$. -/
theorem strictMonoOn_travelTime {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) :
    StrictMonoOn (travelTime v T) (Icc 0 (networkTravelDist v T)) := by
  have hmono := strictMonoOn_networkTravelDist hT hv hv_pos
  intro z₁ hz₁ z₂ hz₂ hlt
  have ht₁ := travelTime_mem_Icc hT hv hv_pos hz₁
  have ht₂ := travelTime_mem_Icc hT hv hv_pos hz₂
  by_contra hle
  push Not at hle
  have hzle : networkTravelDist v (travelTime v T z₂) ≤
      networkTravelDist v (travelTime v T z₁) :=
    hmono.monotoneOn ht₂ ht₁ hle
  rw [networkTravelDist_travelTime_eq hT hv hv_pos hz₁,
    networkTravelDist_travelTime_eq hT hv hv_pos hz₂] at hzle
  exact hlt.not_ge hzle

/-- $\tau$ is continuous at every interior point $z_0 \in (0, z(T))$. -/
theorem continuousAt_travelTime {v : ℝ → ℝ} {T z₀ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Ioo 0 (networkTravelDist v T)) :
    ContinuousAt (travelTime v T) z₀ := by
  have hmono := (strictMonoOn_travelTime hT hv hv_pos).mono (Ioo_subset_Icc_self (a := 0))
  have him : travelTime v T '' Ioo 0 (networkTravelDist v T) = Ioo 0 T := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact travelTime_mem_Ioo hT hv hv_pos hy
    · intro t ht
      refine ⟨networkTravelDist v t, ?_,
        travelTime_networkTravelDist_eq hT hv hv_pos (Ioo_subset_Icc_self ht)⟩
      exact (image_networkTravelDist_Ioo hT hv hv_pos).subset ⟨t, ht, rfl⟩
  refine hmono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hz) ?_
  rw [him]
  exact isOpen_Ioo.mem_nhds (travelTime_mem_Ioo hT hv hv_pos hz)

/-- Derivative of the inverse travel-time function $\tau = z^{-1}$ at an interior point
$z_0 \in (0, z(T))$: $\tau'(z_0) = v(\tau(z_0))^{-1}$. -/
theorem hasDerivAt_travelTime {v : ℝ → ℝ} {T z₀ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Ioo 0 (networkTravelDist v T)) :
    HasDerivAt (travelTime v T) (v (travelTime v T z₀))⁻¹ z₀ := by
  have ht_mem : travelTime v T z₀ ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hz_deriv : HasDerivAt (networkTravelDist v) (v (travelTime v T z₀))
      (travelTime v T z₀) :=
    hasDerivAt_networkTravelDist hT hv ht_mem
  have hv_ne : v (travelTime v T z₀) ≠ 0 := (hv_pos _ ht_mem).ne'
  have hcont : ContinuousAt (travelTime v T) z₀ := continuousAt_travelTime hT hv hv_pos hz
  have hinv : ∀ᶠ y in 𝓝 z₀, networkTravelDist v (travelTime v T y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hy)
  exact hz_deriv.of_local_left_inverse hcont hv_ne hinv

/-- Equivalent speed identity $v(\tau(z_0)) = 1 / \tau'(z_0)$ at $z_0 \in (0, z(T))$. -/
theorem speed_eq_inv_deriv_travelTime {v : ℝ → ℝ} {T z₀ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z₀ ∈ Ioo 0 (networkTravelDist v T)) :
    v (travelTime v T z₀) = (deriv (travelTime v T) z₀)⁻¹ := by
  rw [(hasDerivAt_travelTime hT hv hv_pos hz).deriv, inv_inv]

/-- `travelTime v T` is continuous on the closed interval $[0, z(T)]$. -/
theorem continuousOn_travelTime {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) :
    ContinuousOn (travelTime v T) (Icc 0 (networkTravelDist v T)) := by
  have hmono := strictMonoOn_travelTime hT hv hv_pos
  have hzmono := strictMonoOn_networkTravelDist hT hv hv_pos
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp [Icc_self, continuousOn_singleton]
  have hzT_gt : 0 < networkTravelDist v T := by
    simpa [networkTravelDist_zero] using
      hzmono (left_mem_Icc.mpr hTpos.le) (right_mem_Icc.mpr hTpos.le) hTpos
  intro z₀ hz₀
  rcases eq_or_lt_of_le hz₀.1 with rfl | hz₀_pos
  · have hright := hmono.continuousWithinAt_right_of_exists_between (Icc_mem_nhdsGE hzT_gt)
      fun b hb ↦ by
        rw [travelTime_zero hT hv hv_pos] at hb
        set c : ℝ := min b T
        have hc_pos : 0 < c := lt_min hb hTpos
        have hc_mem : c ∈ Icc 0 T := ⟨hc_pos.le, min_le_right _ _⟩
        refine ⟨networkTravelDist v c,
          (image_networkTravelDist_Icc hT hv hv_pos).subset ⟨c, hc_mem, rfl⟩, ?_⟩
        rw [travelTime_networkTravelDist_eq hT hv hv_pos hc_mem,
          travelTime_zero hT hv hv_pos]
        exact ⟨hc_pos, min_le_left _ _⟩
    exact hright.mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hz₀.2 with rfl | hz₀_lt
    · have hleft := hmono.continuousWithinAt_left_of_exists_between (Icc_mem_nhdsLE hzT_gt)
        fun b hb ↦ by
          have hτT : travelTime v T (networkTravelDist v T) = T :=
            travelTime_networkTravelDist_eq hT hv hv_pos (right_mem_Icc.mpr hTpos.le)
          rw [hτT] at hb
          set c : ℝ := max b 0
          have hc_lt : c < T := max_lt hb hTpos
          have hc_mem : c ∈ Icc 0 T := ⟨le_max_right _ _, hc_lt.le⟩
          refine ⟨networkTravelDist v c,
            (image_networkTravelDist_Icc hT hv hv_pos).subset ⟨c, hc_mem, rfl⟩, ?_⟩
          rw [travelTime_networkTravelDist_eq hT hv hv_pos hc_mem, hτT]
          exact ⟨le_max_left _ _, hc_lt⟩
      exact hleft.mono Icc_subset_Iic_self
    · exact (continuousAt_travelTime hT hv hv_pos ⟨hz₀_pos, hz₀_lt⟩).continuousWithinAt

end TravelTimeInverse

end Papers.arxiv_2505_10014

end
