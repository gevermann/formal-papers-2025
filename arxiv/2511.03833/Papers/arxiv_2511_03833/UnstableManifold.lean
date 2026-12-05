module

/-
Source paper attribution (adapted work):
- Title: "The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit"
- Authors / Creators: Christian Kuehn, Giacomo Landi
- Source: arXiv:2511.03833v1 (https://arxiv.org/abs/2511.03833)
- Copyright: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint; any statement discrepancies are documented in `README.md#formalization-notes`.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensors.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2511_03833.EmpiricalContinuum
public import Papers.arxiv_2511_03833.OttAntonsen
public import Papers.arxiv_2511_03833.PeriodicContinuum
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuum-Limit Unstable Manifold of the Ott–Antonsen Manifold

This module formalizes the twisted-state equilibria, the direct transport bridge between the
Ott–Antonsen mean-field evolution and the periodic circular-quantile reduction, the explicit
two-dimensional invariant unstable manifold $W^{\mathrm{u}}(y_q)$ of the attractive Kuramoto
continuum-limit equation on $C([0, 1], \mathbb{R})$, and its Section 3 dynamical consequences
from Christian Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is an Unstable
Manifold in the Continuum Limit"* (`arXiv:2511.03833v1`). All declarations live in
`namespace Papers.«arxiv-2511.03833»`.

## Main declarations

* `twistedState`, `incoherentTwistedState`, `discreteTwistedState`: twisted continuum equilibria
  $y_{q,m}, y_q$, discrete equilibria $y_q^N$, stationarity (`integral_sin_twistedState_sub`,
  `sum_sin_discreteTwistedState_sub`, `literal_discreteTwistedState_not_equilibrium`), and the
  Haar/quantile bridge (`map_incoherentTwistedState_unitLabelMeasure`,
  `circularInvCdf_const_inv_two_pi`).
* `ottAntonsenShift`, `isPeriodicProbDensity_ottAntonsenDensity`,
  `isPeriodicMeanFieldSolution_ottAntonsenDensity`,
  `tendsto_periodicBoundaryDrift_ottAntonsenDensity_atBot`: shift $C(\alpha,\beta)$ as the
  $t_0 \to -\infty$ boundary-drift limit along the Ott–Antonsen mean-field solution.
* `continuumOAManifoldElem`, `continuumOAManifold`, `hasDerivAt_continuumOAManifoldElem`,
  `continuumOAManifoldElem_solves_attractiveKuramotoCL`,
  `continuumOAManifoldElem_solves_iff_ode`: repaired manifold profiles
  $F_{\alpha,\beta}^{-1}(\xi + C(\alpha,\beta) + q/(2\pi))$, derivative identity, and ODE
  equivalence.
* `kuramotoContinuumField`, `kuramotoContinuumFlow`, `continuumOAManifoldSet`,
  `isInvariant_continuumOAManifoldSet`, `continuumOAManifoldSet_subset_unstableSet`,
  `continuumOAManifoldMap_injOn`: global Lipschitz flow on $C([0, 1], \mathbb{R})$ via
  `ODE.globalSolution`, invariance, 2D injectivity, and inclusion in `Flow.unstableSet`.
* `not_globalAttractor_continuumOAManifoldSet`,
  `tendsto_continuumOAManifoldElem_atTop_addCircle`: non-global-attractor separation via
  $y_{q+\pi}$ and forward-time convergence on $\mathbb{R}/2\pi\mathbb{Z}$ to $-\alpha + 2\pi$.

## Source correspondence

Anchored to `arXiv:2511.03833v1` (`main_result.tex`):
* Twisted states and equilibrium bridge (lines 223–227): `twistedState`,
  `incoherentTwistedState`, `discreteTwistedState`, `integral_sin_twistedState_sub`,
  `sum_sin_discreteTwistedState_sub`, `literal_discreteTwistedState_not_equilibrium`,
  `map_incoherentTwistedState_unitLabelMeasure`, `circularInvCdf_const_inv_two_pi`.
* Boundary-flux bridge (`\label{prop2}` to Theorem 2.6, lines 170, 312, 335–336):
  `ottAntonsenShift`, `hasDerivAt_ottAntonsenShift_alpha`, `hasDerivAt_ottAntonsenShift_beta`,
  `isPeriodicProbDensity_ottAntonsenDensity`, `circularCdf_ottAntonsenDensity`,
  `circularInvCdf_ottAntonsenDensity`, `isPeriodicMeanFieldSolution_ottAntonsenDensity`,
  `periodicBoundaryDrift_ottAntonsenDensity`,
  `tendsto_periodicBoundaryDrift_ottAntonsenDensity_atBot`.
* Explicit unstable manifold and ODE equivalence (lines 171–173, 308–350, `\eqref{eq:1}`):
  `continuumOAManifoldElem`, `continuumOAManifold`, `hasDerivAt_continuumOAManifoldElem`,
  `continuumOAManifoldElem_solves_attractiveKuramotoCL`, `continuumOAManifoldElem_solves_iff_ode`,
  `kuramotoContinuumFlow`, `continuumOAManifoldSet_subset_unstableSet`,
  `continuumOAManifoldMap_injOn`.
* Section 3 consequences (lines 354–355): `not_globalAttractor_continuumOAManifoldSet`,
  `tendsto_continuumOAManifoldElem_atTop_addCircle`.
-/

public section

namespace Papers.arxiv_2511_03833

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Topology

/-! ### Twisted states and the incoherent equilibrium bridge -/

/-- General $m$-twisted continuum-limit profile $y_{q,m}(\xi) = 2\pi\xi m + q$. -/
noncomputable def twistedState (q : ℝ) (m : ℤ) (ξ : ℝ) : ℝ := 2 * Real.pi * ξ * (m : ℝ) + q

/-- Explicit formula for `twistedState`. -/
theorem twistedState_def (q : ℝ) (m : ℤ) (ξ : ℝ) :
    twistedState q m ξ = 2 * Real.pi * ξ * (m : ℝ) + q := by rfl

@[simp, grind =] theorem twistedState_zero_xi (q : ℝ) (m : ℤ) : twistedState q m 0 = q := by
  simp [twistedState_def]

@[simp, grind =] theorem twistedState_zero_m (q ξ : ℝ) : twistedState q 0 ξ = q := by
  rw [twistedState_def, Int.cast_zero, mul_zero, zero_add]

/-- Degree-$m$ quasi-periodicity of `twistedState q m` under $\xi \mapsto \xi + 1$. -/
theorem twistedState_add_one (q : ℝ) (m : ℤ) (ξ : ℝ) :
    twistedState q m (ξ + 1) = twistedState q m ξ + 2 * Real.pi * (m : ℝ) := by
  rw [twistedState_def, twistedState_def]; ring

/-- Incoherent $1$-twisted continuum-limit equilibrium profile $y_q(\xi) = 2\pi\xi + q$. -/
noncomputable def incoherentTwistedState (q ξ : ℝ) : ℝ := 2 * Real.pi * ξ + q

/-- Explicit formula for `incoherentTwistedState`. -/
theorem incoherentTwistedState_def (q ξ : ℝ) :
    incoherentTwistedState q ξ = 2 * Real.pi * ξ + q := by rfl

@[simp, grind =] theorem incoherentTwistedState_zero_xi (q : ℝ) :
    incoherentTwistedState q 0 = q := by
  rw [incoherentTwistedState_def]; ring

@[simp, grind =] theorem incoherentTwistedState_one_xi (q : ℝ) :
    incoherentTwistedState q 1 = 2 * Real.pi + q := by
  rw [incoherentTwistedState_def]; ring

/-- `incoherentTwistedState q` is the $m = 1$ specialization of `twistedState`. -/
theorem incoherentTwistedState_eq_twistedState_one (q : ℝ) :
    incoherentTwistedState q = twistedState q 1 := by
  ext ξ; simp [incoherentTwistedState_def, twistedState_def]

/-- Degree-one quasi-periodicity of `incoherentTwistedState q`. -/
theorem incoherentTwistedState_add_one (q ξ : ℝ) :
    incoherentTwistedState q (ξ + 1) = incoherentTwistedState q ξ + 2 * Real.pi := by
  rw [incoherentTwistedState_def, incoherentTwistedState_def]; ring

/-- Continuity of `incoherentTwistedState q`. -/
@[fun_prop] theorem continuous_incoherentTwistedState (q : ℝ) :
    Continuous (incoherentTwistedState q) := by
  rw [show incoherentTwistedState q = fun ξ ↦ 2 * Real.pi * ξ + q from
    funext fun ξ ↦ incoherentTwistedState_def q ξ]
  fun_prop

/-- Discrete $N$-oscillator twisted state $y_q^N(i) = \frac{2\pi i}{N} + q$ for
$i \in \mathrm{Fin}\,N$. -/
noncomputable def discreteTwistedState (N : ℕ) (q : ℝ) (i : Fin N) : ℝ :=
  2 * Real.pi * (i : ℝ) / (N : ℝ) + q

/-- Explicit formula for `discreteTwistedState`. -/
theorem discreteTwistedState_def (N : ℕ) (q : ℝ) (i : Fin N) :
    discreteTwistedState N q i = 2 * Real.pi * (i : ℝ) / (N : ℝ) + q := by rfl

@[simp, grind =] theorem discreteTwistedState_zero_idx (N : ℕ) (q : ℝ) :
    discreteTwistedState (N + 1) q 0 = q := by
  simp [discreteTwistedState_def]

/-- Every nonzero-winding twisted state $y_{q,m}$ ($m \ne 0$) is a stationary equilibrium of the
attractive continuum-limit Kuramoto equation. -/
theorem integral_sin_twistedState_sub {m : ℤ} (hm : m ≠ 0) (q ξ : ℝ) :
    ∫ z in (0 : ℝ)..1, Real.sin (twistedState q m z - twistedState q m ξ) = 0 := by
  have hmR : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
    mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.mpr hm)
  let c : ℝ := 2 * Real.pi * ξ * (m : ℝ)
  have hsub : ∀ z : ℝ, twistedState q m z - twistedState q m ξ =
      2 * Real.pi * (m : ℝ) * z - c := fun z ↦ by
    rw [twistedState_def, twistedState_def]; dsimp [c]; ring
  simp_rw [hsub]
  have hanti : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u ↦ -((2 * Real.pi * (m : ℝ))⁻¹ *
        Real.cos (2 * Real.pi * (m : ℝ) * u - c)))
        (Real.sin (2 * Real.pi * (m : ℝ) * z - c)) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * (m : ℝ) * u - c)
        (2 * Real.pi * (m : ℝ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Real.pi * (m : ℝ))).sub_const c
    exact ((h1.cos.const_mul (2 * Real.pi * (m : ℝ))⁻¹).fun_neg).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((by fun_prop : Continuous fun z ↦ Real.sin (2 * Real.pi * (m : ℝ) * z - c)).intervalIntegrable
      _ _)]
  have hper : Real.cos (2 * Real.pi * (m : ℝ) - c) = Real.cos (-c) := by
    rw [show 2 * Real.pi * (m : ℝ) - c = -c + (m : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_periodic.int_mul m (-c)
  simp only [mul_zero, zero_sub, mul_one]
  rw [hper]; ring

/-- Every nonzero-winding twisted state $y_{q,m}$ ($m \ne 0$) also makes the opposite-sign
Kuramoto interaction integral vanish identically. -/
theorem integral_sin_sub_twistedState {m : ℤ} (hm : m ≠ 0) (q ξ : ℝ) :
    ∫ z in (0 : ℝ)..1, Real.sin (twistedState q m ξ - twistedState q m z) = 0 := by
  have hneg : (fun z ↦ Real.sin (twistedState q m ξ - twistedState q m z)) =
      fun z ↦ -Real.sin (twistedState q m z - twistedState q m ξ) := funext fun z ↦ by
    rw [← Real.sin_neg]; ring_nf
  rw [hneg, intervalIntegral.integral_neg, integral_sin_twistedState_sub hm q ξ, neg_zero]

/-- The incoherent twisted state $y_q$ is a stationary equilibrium of the attractive Kuramoto
continuum-limit integral. -/
theorem integral_sin_incoherentTwistedState_sub (q ξ : ℝ) :
    ∫ z in (0 : ℝ)..1, Real.sin (incoherentTwistedState q z - incoherentTwistedState q ξ) = 0 := by
  rw [incoherentTwistedState_eq_twistedState_one]
  exact integral_sin_twistedState_sub one_ne_zero q ξ

/-- For every $N \ge 2$, the discrete twisted state $y_q^N$ is a stationary equilibrium of the
$N$-oscillator Kuramoto ODE system. -/
theorem sum_sin_discreteTwistedState_sub {N : ℕ} (hN : 2 ≤ N) (q : ℝ) (i : Fin N) :
    ∑ j : Fin N, Real.sin (discreteTwistedState N q j - discreteTwistedState N q i) = 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let α : ℂ := Complex.exp (-(↑(2 * Real.pi * (i : ℝ) / (N : ℝ)) * Complex.I))
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin N,
      Real.sin (discreteTwistedState N q j - discreteTwistedState N q i) =
        (α * w ^ (j : ℕ)).im := fun j ↦ by
    rw [discreteTwistedState_def, discreteTwistedState_def,
      show 2 * Real.pi * (j : ℝ) / (N : ℝ) + q - (2 * Real.pi * (i : ℝ) / (N : ℝ) + q) =
        2 * Real.pi * (j : ℝ) / (N : ℝ) - 2 * Real.pi * (i : ℝ) / (N : ℝ) by ring,
      ← Complex.exp_ofReal_mul_I_im]
    congr 1; dsimp [α, w]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Complex.im_sum, ← Finset.mul_sum]
  have hw_pow : w ^ N = 1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
      2 * Real.pi * Complex.I by field_simp [hNC], Complex.exp_two_pi_mul_I]
  have hw_ne : w ≠ 1 := by
    intro hw1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h1 : (1 : ℂ) = (k : ℂ) * (N : ℂ) := by
      have hmul := congrArg (fun z : ℂ ↦ z * (N : ℂ)) hk
      have hmul' : 2 * Real.pi * Complex.I = ((k : ℂ) * (N : ℂ)) * (2 * Real.pi * Complex.I) := by
        calc 2 * Real.pi * Complex.I
            = (2 * Real.pi * Complex.I / (N : ℂ)) * (N : ℂ) := by field_simp [hNC]
          _ = ((k : ℂ) * (N : ℂ)) * (2 * Real.pi * Complex.I) := by linear_combination hmul
      exact mul_right_cancel₀ h2piI (by simpa [one_mul] using hmul')
    have hkZ : (1 : ℤ) = k * (N : ℤ) := Int.cast_injective (α := ℂ) (by simpa using h1)
    have hdvd : N ∣ 1 := by
      rw [← Int.natAbs_natCast N, ← show (1 : ℤ).natAbs = 1 by rfl]
      exact Int.natAbs_dvd_natAbs.mpr ⟨k, by linarith⟩
    have hNle : N ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  have hsum_zero : ∑ j : Fin N, w ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul w N
    rw [hw_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)
  rw [hsum_zero, mul_zero, Complex.zero_im]

/-- Counterexample at $N = 2$ and $q = \pi/2$: omitting $+ q$ on coordinate $0$ in
$y_q^N = (0, \frac{2\pi}{N} + q, \ldots, \frac{2\pi}{N}(N-1) + q)$ yields $y^{(0)} = 0$,
$y^{(1)} = \pi + \pi/2$, which fails the $2$-particle Kuramoto equilibrium condition at $i = 0$,
whereas `discreteTwistedState` satisfies it. -/
theorem literal_discreteTwistedState_not_equilibrium :
    (∑ j : Fin 2, Real.sin ((![0, Real.pi + Real.pi / 2] : Fin 2 → ℝ) j -
        (![0, Real.pi + Real.pi / 2] : Fin 2 → ℝ) 0)) ≠ 0 ∧
      (∀ i : Fin 2, ∑ j : Fin 2,
        Real.sin (discreteTwistedState 2 (Real.pi / 2) j -
          discreteTwistedState 2 (Real.pi / 2) i) = 0) := by
  refine ⟨?_, fun i ↦ sum_sin_discreteTwistedState_sub (by norm_num) (Real.pi / 2) i⟩
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, sub_self, Real.sin_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, zero_add]
  rw [add_comm, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

/-- Pushing `unitLabelMeasure` forward along the circle projection of `incoherentTwistedState q`
produces the normalized uniform Haar probability measure on $\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem map_incoherentTwistedState_unitLabelMeasure (q : ℝ) :
    unitLabelMeasure.map
        (fun ξ ↦ ((incoherentTwistedState q ξ : ℝ) : AddCircle (2 * Real.pi))) =
      @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let φ : ℝ → AddCircle (2 * Real.pi) :=
    fun ξ ↦ ((incoherentTwistedState q ξ : ℝ) : AddCircle (2 * Real.pi))
  have hφ_meas : Measurable φ :=
    (AddCircle.measurable_mk' (a := 2 * Real.pi)).comp
      (continuous_incoherentTwistedState q).measurable
  have hunit : unitLabelMeasure = volume.restrict (Ioc 0 1) := by
    rw [unitLabelMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  ext s hs
  rw [Measure.map_apply hφ_meas hs, hunit, Measure.restrict_apply (hφ_meas hs)]
  let u : Set ℝ := ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' s ∩ Ioc q (q + 2 * Real.pi)
  have hpre : φ ⁻¹' s ∩ Ioc 0 1 = (fun ξ ↦ 2 * Real.pi * ξ + q) ⁻¹' u := by
    ext ξ
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, u, φ, incoherentTwistedState_def]
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    exact ⟨fun ⟨hsξ, h0, h1⟩ ↦ ⟨hsξ, by nlinarith, by nlinarith⟩,
      fun ⟨hsξ, hq1, hq2⟩ ↦ ⟨hsξ, by nlinarith, by nlinarith⟩⟩
  have hu_meas : MeasurableSet u := (AddCircle.measurable_mk' hs).inter measurableSet_Ioc
  have hv_meas : MeasurableSet ((fun y ↦ y + q) ⁻¹' u) := (measurable_id.add_const q) hu_meas
  rw [hpre, show (fun ξ ↦ 2 * Real.pi * ξ + q) ⁻¹' u =
      (fun ξ ↦ 2 * Real.pi * ξ) ⁻¹' ((fun y ↦ y + q) ⁻¹' u) from rfl,
    ← Measure.map_apply (measurable_const_mul (2 * Real.pi)) hv_meas,
    Real.map_volume_mul_left Real.two_pi_pos.ne', smul_apply, smul_eq_mul,
    measure_preimage_add_right, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hu_eq : volume u = (volume : Measure (AddCircle (2 * Real.pi))) s := by
    simpa [u] using (AddCircle.add_projection_respects_measure (2 * Real.pi) q hs).symm
  rw [hu_eq, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Conversely, applying `circularInvCdf` of the uniform density $(2\pi)^{-1}$ at the rescaled
shift $\xi + q / (2\pi)$ recovers `incoherentTwistedState q ξ`. -/
theorem circularInvCdf_const_inv_two_pi (q ξ : ℝ) :
    circularInvCdf (fun _ ↦ (2 * Real.pi)⁻¹) (ξ + q / (2 * Real.pi)) =
      incoherentTwistedState q ξ := by
  have hd := isPeriodicProbDensity_const_inv_two_pi
  refine (bijective_circularCdf hd).1 ?_
  rw [circularCdf_circularInvCdf hd, circularCdf_eq_integral, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, incoherentTwistedState_def]
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp

/-! ### Direct bridge between Ott–Antonsen densities and the periodic continuum reduction -/

/-- Boundary-flux shift $C(\alpha, \beta) = -\pi^{-1}\mathrm{ottAntonsenPhaseTerm}(\beta, \alpha)
= -\frac{1}{\pi}\arctan\bigl(\frac{\beta\sin\alpha}{1 - \beta\cos\alpha}\bigr)$. -/
noncomputable def ottAntonsenShift (α β : ℝ) : ℝ :=
  -Real.pi⁻¹ * ottAntonsenPhaseTerm β α

/-- Explicit formula for `ottAntonsenShift`. -/
theorem ottAntonsenShift_def (α β : ℝ) :
    ottAntonsenShift α β = -Real.pi⁻¹ * ottAntonsenPhaseTerm β α := by rfl

@[simp, grind =] theorem ottAntonsenShift_zero_beta (α : ℝ) : ottAntonsenShift α 0 = 0 := by
  simp [ottAntonsenShift_def]

@[simp, grind =] theorem ottAntonsenShift_zero_alpha (β : ℝ) : ottAntonsenShift 0 β = 0 := by
  simp [ottAntonsenShift_def]

/-- Periodicity of `ottAntonsenShift · β` in $\alpha$ with period $2\pi$. -/
theorem ottAntonsenShift_periodic_alpha (β : ℝ) :
    Function.Periodic (fun α ↦ ottAntonsenShift α β) (2 * Real.pi) := fun α ↦ by
  simp only [ottAntonsenShift_def, ottAntonsenPhaseTerm_periodic β α]

/-- Partial derivative $\partial_\alpha C(\alpha, \beta)$ for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenShift_alpha {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    HasDerivAt (fun a ↦ ottAntonsenShift a β)
      (-Real.pi⁻¹ * ((β * Real.cos α - β ^ 2) / ottAntonsenDenom α β 0)) α := by
  refine ((hasDerivAt_ottAntonsenPhaseTerm_right hβ α).const_mul (-Real.pi⁻¹)).congr_deriv ?_
  rw [ottAntonsenDenom_def, add_zero]

/-- Partial derivative $\partial_\beta C(\alpha, \beta)$ for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenShift_beta {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    HasDerivAt (fun b ↦ ottAntonsenShift α b)
      (-Real.pi⁻¹ * (Real.sin α / ottAntonsenDenom α β 0)) β := by
  refine ((hasDerivAt_ottAntonsenPhaseTerm_left hβ α).const_mul (-Real.pi⁻¹)).congr_deriv ?_
  rw [ottAntonsenDenom_def, add_zero]

/-- For $|\beta| < 1$, `ottAntonsenDensity α β` satisfies `IsPeriodicProbDensity`. -/
theorem isPeriodicProbDensity_ottAntonsenDensity {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    IsPeriodicProbDensity (ottAntonsenDensity α β) :=
  isPeriodicProbDensity_iff.2 ⟨continuous_ottAntonsenDensity hβ α,
    ottAntonsenDensity_periodic_theta α β, ottAntonsenDensity_pos hβ α,
    integral_ottAntonsenDensity_eq_one hβ α⟩

/-- For $|\beta| < 1$, `circularCdf` of `ottAntonsenDensity α β` coincides with
`ottAntonsenCdf α β`. -/
theorem circularCdf_ottAntonsenDensity {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    circularCdf (ottAntonsenDensity α β) = ottAntonsenCdf α β := by
  ext θ
  rw [circularCdf_eq_integral, ← ottAntonsenCdf_eq_integral hβ α θ]

/-- For $|\beta| < 1$, `circularInvCdf` of `ottAntonsenDensity α β` coincides with
`ottAntonsenInvCdf α β`. -/
theorem circularInvCdf_ottAntonsenDensity {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    circularInvCdf (ottAntonsenDensity α β) = ottAntonsenInvCdf α β := by
  ext ξ
  have hp := isPeriodicProbDensity_ottAntonsenDensity hβ α
  rw [eq_comm, ottAntonsenInvCdf_eq_iff hβ, eq_comm, ← circularCdf_ottAntonsenDensity hβ α,
    circularCdf_circularInvCdf hp ξ]

private lemma ottAntonsenBeta_abs_lt_one {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1) (t : ℝ) :
    |ottAntonsenBeta β₀ t| < 1 := by
  have hm := ottAntonsenBeta_mem_Ico hβ₀ t; rw [abs_of_nonneg hm.1]; exact hm.2

private lemma contDiff_ottAntonsenBeta {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1) :
    ContDiff ℝ 1 (ottAntonsenBeta β₀) := by
  rw [show ottAntonsenBeta β₀ =
      fun t ↦ β₀ / Real.sqrt (β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t)) from
    funext fun t ↦ ottAntonsenBeta_def β₀ t, contDiff_iff_contDiffAt]
  intro t
  have h1 : 0 < 1 - β₀ ^ 2 := by nlinarith [hβ₀.1, hβ₀.2]
  have hrad : 0 < β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t) := by positivity
  exact contDiffAt_const.div ((by fun_prop : ContDiffAt ℝ 1
    (fun s : ℝ ↦ β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-s)) t).sqrt hrad.ne')
    (Real.sqrt_pos.mpr hrad).ne'

/-- For $\beta_0 \in [0, 1)$, $\alpha \in \mathbb{R}$, and $T > 0$, the Ott–Antonsen density
evolution $(t, \theta) \mapsto f_{\alpha, \beta(t)}(\theta)$ satisfies
`IsPeriodicMeanFieldSolution` for the attractive Kuramoto interaction kernel
$\phi(x, y) = \sin(y - x)$. -/
theorem isPeriodicMeanFieldSolution_ottAntonsenDensity {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (α : ℝ) {T : ℝ} (hT : 0 < T) :
    IsPeriodicMeanFieldSolution T (fun x y ↦ Real.sin (y - x))
      (fun t θ ↦ ottAntonsenDensity α (ottAntonsenBeta β₀ t) θ) := by
  rw [isPeriodicMeanFieldSolution_iff]
  have hcdiff_beta := contDiff_ottAntonsenBeta hβ₀
  have hflux_eq : ∀ t : ℝ, (fun z ↦ ottAntonsenDensity α (ottAntonsenBeta β₀ t) z *
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin (y - z) * ottAntonsenDensity α (ottAntonsenBeta β₀ t) y) =
      -(fun z ↦ ottAntonsenDensity α (ottAntonsenBeta β₀ t) z *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ottAntonsenDensity α (ottAntonsenBeta β₀ t) y * Real.sin (z - y)) := fun t ↦ by
    ext z
    have heq : (fun y ↦ Real.sin (y - z) * ottAntonsenDensity α (ottAntonsenBeta β₀ t) y) =
        fun y ↦ -(ottAntonsenDensity α (ottAntonsenBeta β₀ t) y * Real.sin (z - y)) :=
      funext fun y ↦ by rw [show y - z = -(z - y) by ring, Real.sin_neg]; ring
    rw [Pi.neg_apply, heq, intervalIntegral.integral_neg, mul_neg]
  refine ⟨hT, by fun_prop, fun x y ↦ ⟨?_, ?_⟩, ?_,
    fun t _ ↦ isPeriodicProbDensity_ottAntonsenDensity (ottAntonsenBeta_abs_lt_one hβ₀ t) α,
    fun t _ ↦ ?_, fun t _ x ↦ ?_⟩
  · rw [show y - (x + 2 * Real.pi) = y - x - 2 * Real.pi by ring]; exact Real.sin_sub_two_pi _
  · rw [show y + 2 * Real.pi - x = y - x + 2 * Real.pi by ring]; exact Real.sin_add_two_pi _
  · rw [show Function.uncurry (fun t θ ↦ ottAntonsenDensity α (ottAntonsenBeta β₀ t) θ) =
        fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * ((1 - ottAntonsenBeta β₀ p.1 ^ 2) /
          (1 - 2 * ottAntonsenBeta β₀ p.1 * Real.cos (α + p.2) +
            ottAntonsenBeta β₀ p.1 ^ 2)) from funext fun p ↦ by
      rw [Function.uncurry, ottAntonsenDensity_def, ottAntonsenDenom_def], contDiff_iff_contDiffAt]
    intro ⟨t, θ⟩
    have hD : 1 - 2 * ottAntonsenBeta β₀ t * Real.cos (α + θ) +
        ottAntonsenBeta β₀ t ^ 2 ≠ 0 := by
      simpa [ottAntonsenDenom_def] using
        (ottAntonsenDenom_pos (ottAntonsenBeta_abs_lt_one hβ₀ t) α θ).ne'
    have hb : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ ottAntonsenBeta β₀ p.1) (t, θ) :=
      hcdiff_beta.contDiffAt.comp (t, θ) contDiffAt_fst
    exact contDiffAt_const.mul ((contDiffAt_const.sub (hb.pow 2)).div
      (((contDiffAt_const.sub ((contDiffAt_const.mul hb).mul
        ((contDiffAt_const.add contDiffAt_snd).cos))).add (hb.pow 2))) hD)
  · rw [hflux_eq t]
    simp_rw [integral_ottAntonsenDensity_mul_sin_sub (ottAntonsenBeta_abs_lt_one hβ₀ t) α]
    have hdens_diff : Differentiable ℝ (ottAntonsenDensity α (ottAntonsenBeta β₀ t)) := by
      rw [show ottAntonsenDensity α (ottAntonsenBeta β₀ t) = fun z ↦
          (2 * Real.pi)⁻¹ * ((1 - ottAntonsenBeta β₀ t ^ 2) /
            (1 - 2 * ottAntonsenBeta β₀ t * Real.cos (α + z) + ottAntonsenBeta β₀ t ^ 2)) from
        funext fun z ↦ by rw [ottAntonsenDensity_def, ottAntonsenDenom_def]]
      refine Differentiable.const_mul (Differentiable.div (differentiable_const _) (by fun_prop)
        fun z ↦ by simpa [ottAntonsenDenom_def] using
          (ottAntonsenDenom_pos (ottAntonsenBeta_abs_lt_one hβ₀ t) α z).ne') _
    exact (hdens_diff.mul (by fun_prop)).neg
  · rw [hflux_eq t, deriv.neg, neg_neg]; exact ottAntonsenDensity_solves_homKuramotoMFL hβ₀ α t x

/-- Along the Ott–Antonsen mean-field evolution, the periodic boundary drift from $t_0$ to $t$
equals `ottAntonsenShift α (ottAntonsenBeta β₀ t) - ottAntonsenShift α (ottAntonsenBeta β₀ t₀)`. -/
theorem periodicBoundaryDrift_ottAntonsenDensity {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (α t₀ t : ℝ) :
    periodicBoundaryDrift t₀ (fun x y ↦ Real.sin (y - x))
        (fun s θ ↦ ottAntonsenDensity α (ottAntonsenBeta β₀ s) θ) t =
      ottAntonsenShift α (ottAntonsenBeta β₀ t) -
        ottAntonsenShift α (ottAntonsenBeta β₀ t₀) := by
  rw [periodicBoundaryDrift_def]
  have hint_eq : ∀ s : ℝ, ottAntonsenDensity α (ottAntonsenBeta β₀ s) 0 *
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        Real.sin (y - 0) * ottAntonsenDensity α (ottAntonsenBeta β₀ s) y) =
      -Real.pi⁻¹ * (Real.sin α / ottAntonsenDenom α (ottAntonsenBeta β₀ s) 0) *
        ((1 / 2 : ℝ) * ottAntonsenBeta β₀ s * (1 - ottAntonsenBeta β₀ s ^ 2)) := fun s ↦ by
    have heq : (fun y ↦ Real.sin (y - 0) * ottAntonsenDensity α (ottAntonsenBeta β₀ s) y) =
        fun y ↦ -(ottAntonsenDensity α (ottAntonsenBeta β₀ s) y * Real.sin (0 - y)) :=
      funext fun y ↦ by rw [show y - 0 = -(0 - y) by ring, Real.sin_neg]; ring
    rw [heq, intervalIntegral.integral_neg,
      integral_ottAntonsenDensity_mul_sin_sub (ottAntonsenBeta_abs_lt_one hβ₀ s) α 0, zero_add,
      ottAntonsenDensity_def]; ring
  simp_rw [hint_eq]
  have hcont_b := (contDiff_ottAntonsenBeta hβ₀).continuous
  have hcont_int : Continuous (fun s ↦
      -Real.pi⁻¹ * (Real.sin α / ottAntonsenDenom α (ottAntonsenBeta β₀ s) 0) *
        ((1 / 2 : ℝ) * ottAntonsenBeta β₀ s * (1 - ottAntonsenBeta β₀ s ^ 2))) := by
    refine (continuous_const.mul (continuous_const.div ?_ fun s ↦
      (ottAntonsenDenom_pos (ottAntonsenBeta_abs_lt_one hβ₀ s) α 0).ne')).mul (by fun_prop)
    rw [show (fun s ↦ ottAntonsenDenom α (ottAntonsenBeta β₀ s) 0) =
        fun s ↦ 1 - 2 * ottAntonsenBeta β₀ s * Real.cos (α + 0) + ottAntonsenBeta β₀ s ^ 2 from
      funext fun s ↦ ottAntonsenDenom_def α _ 0]
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hasDerivAt_ottAntonsenShift_beta (ottAntonsenBeta_abs_lt_one hβ₀ s) α).comp s
      (hasDerivAt_ottAntonsenBeta hβ₀ s))
    (hcont_int.intervalIntegrable t₀ t)

/-- As $t_0 \to -\infty$, the periodic boundary drift from $t_0$ to $t$ converges to
`ottAntonsenShift α (ottAntonsenBeta β₀ t)`. -/
theorem tendsto_periodicBoundaryDrift_ottAntonsenDensity_atBot {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (α t : ℝ) :
    Tendsto (fun t₀ ↦ periodicBoundaryDrift t₀ (fun x y ↦ Real.sin (y - x))
        (fun s θ ↦ ottAntonsenDensity α (ottAntonsenBeta β₀ s) θ) t)
      atBot (nhds (ottAntonsenShift α (ottAntonsenBeta β₀ t))) := by
  simp_rw [periodicBoundaryDrift_ottAntonsenDensity hβ₀ α _ t]
  have hcont : ContinuousAt (ottAntonsenShift α) 0 :=
    (hasDerivAt_ottAntonsenShift_beta (by norm_num) α).continuousAt
  have hlim : Tendsto (fun t₀ ↦ ottAntonsenShift α (ottAntonsenBeta β₀ t₀)) atBot (nhds 0) := by
    rw [← ottAntonsenShift_zero_beta α]
    exact hcont.tendsto.comp (tendsto_ottAntonsenBeta_atBot hβ₀)
  simpa using tendsto_const_nhds.sub hlim

/-! ### Explicit unstable manifold, parameter derivatives, and errata counterexamples -/

/-- Repaired explicit Ott–Antonsen continuum-limit manifold profile
$\Theta_{\alpha,\beta}(\xi) = F_{\alpha,\beta}^{-1}(\xi + C(\alpha, \beta) + q/(2\pi))$. -/
noncomputable def continuumOAManifoldElem (q α β ξ : ℝ) : ℝ :=
  ottAntonsenInvCdf α β (ξ + ottAntonsenShift α β + q / (2 * Real.pi))

/-- Explicit formula for `continuumOAManifoldElem`. -/
theorem continuumOAManifoldElem_def (q α β ξ : ℝ) :
    continuumOAManifoldElem q α β ξ =
      ottAntonsenInvCdf α β (ξ + ottAntonsenShift α β + q / (2 * Real.pi)) := by rfl

@[simp, grind =] theorem continuumOAManifoldElem_zero_beta (q α ξ : ℝ) :
    continuumOAManifoldElem q α 0 ξ = incoherentTwistedState q ξ := by
  rw [continuumOAManifoldElem_def, ottAntonsenShift_zero_beta, ottAntonsenInvCdf_zero_beta,
    incoherentTwistedState_def]
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp; ring

/-- Degree-one quasi-periodicity of `continuumOAManifoldElem q α β` in $\xi$ for $|\beta| < 1$. -/
theorem continuumOAManifoldElem_add_one {β : ℝ} (hβ : |β| < 1) (q α ξ : ℝ) :
    continuumOAManifoldElem q α β (ξ + 1) = continuumOAManifoldElem q α β ξ + 2 * Real.pi := by
  rw [continuumOAManifoldElem_def, continuumOAManifoldElem_def,
    show ξ + 1 + ottAntonsenShift α β + q / (2 * Real.pi) =
      (ξ + ottAntonsenShift α β + q / (2 * Real.pi)) + 1 by ring,
    ottAntonsenInvCdf_add_one hβ]

/-- Continuity of `continuumOAManifoldElem q α β` in $\xi$ for $|\beta| < 1$. -/
theorem continuous_continuumOAManifoldElem {β : ℝ} (hβ : |β| < 1) (q α : ℝ) :
    Continuous (continuumOAManifoldElem q α β) := by
  rw [show continuumOAManifoldElem q α β =
      fun ξ ↦ ottAntonsenInvCdf α β (ξ + ottAntonsenShift α β + q / (2 * Real.pi)) from
    funext fun ξ ↦ continuumOAManifoldElem_def q α β ξ]
  exact (continuous_ottAntonsenInvCdf hβ).comp (by fun_prop)

/-- Shifting $q$ by $2\pi$ shifts `continuumOAManifoldElem` by $2\pi$ for $|\beta| < 1$. -/
theorem continuumOAManifoldElem_add_two_pi {β : ℝ} (hβ : |β| < 1) (q α ξ : ℝ) :
    continuumOAManifoldElem (q + 2 * Real.pi) α β ξ =
      continuumOAManifoldElem q α β ξ + 2 * Real.pi := by
  rw [continuumOAManifoldElem_def, continuumOAManifoldElem_def,
    show ξ + ottAntonsenShift α β + (q + 2 * Real.pi) / (2 * Real.pi) =
      (ξ + ottAntonsenShift α β + q / (2 * Real.pi)) + 1 by
        have h2pi := Real.two_pi_pos.ne'; field_simp; ring,
    ottAntonsenInvCdf_add_one hβ]

/-- Circle-quotient well-definedness in $q \in \mathbb{R}/2\pi\mathbb{Z}$: shifting $q$ by $2\pi$
leaves `continuumOAManifoldElem` unchanged in `AddCircle (2 * Real.pi)` for $|\beta| < 1$. -/
theorem continuumOAManifoldElem_add_two_pi_addCircle {β : ℝ} (hβ : |β| < 1) (q α ξ : ℝ) :
    ((continuumOAManifoldElem (q + 2 * Real.pi) α β ξ : ℝ) : AddCircle (2 * Real.pi)) =
      ((continuumOAManifoldElem q α β ξ : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [continuumOAManifoldElem_add_two_pi hβ, AddCircle.coe_add_period]

/-- Unstable manifold set of `incoherentTwistedState q` as a subset of $\mathbb{R} \to \mathbb{R}$.
-/
def continuumOAManifold (q : ℝ) : Set (ℝ → ℝ) :=
  {Θ | ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
    Θ = continuumOAManifoldElem q α β}

/-- Explicit characterization of `continuumOAManifold`. -/
theorem continuumOAManifold_def (q : ℝ) :
    continuumOAManifold q =
      {Θ | ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        Θ = continuumOAManifoldElem q α β} := by rfl

@[simp, grind =] theorem mem_continuumOAManifold_iff {q : ℝ} {Θ : ℝ → ℝ} :
    Θ ∈ continuumOAManifold q ↔
      ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        Θ = continuumOAManifoldElem q α β := by rfl

/-- The incoherent twisted equilibrium `incoherentTwistedState q` belongs to
`continuumOAManifold q`. -/
theorem incoherentTwistedState_mem_continuumOAManifold (q : ℝ) :
    incoherentTwistedState q ∈ continuumOAManifold q :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
    funext fun ξ ↦ (continuumOAManifoldElem_zero_beta q 0 ξ).symm⟩

/-- Counterexample at $q = \pi/2$, $\alpha = 0 \in [-\pi, \pi]$, $\beta = 0$, $\xi = 0 \in [0, 1]$
showing that the unscaled shift $+ q$ fails to reproduce $y_q$ both in $\mathbb{R}$ and in
$\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem literal_unscaled_shift_ne_incoherentTwistedState :
    (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ottAntonsenInvCdf 0 0 (0 + ottAntonsenShift 0 0 + Real.pi / 2) ≠
        incoherentTwistedState (Real.pi / 2) 0 ∧
      ((ottAntonsenInvCdf 0 0 (0 + ottAntonsenShift 0 0 + Real.pi / 2) : ℝ) :
          AddCircle (2 * Real.pi)) ≠
        ((incoherentTwistedState (Real.pi / 2) 0 : ℝ) : AddCircle (2 * Real.pi)) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hval : ottAntonsenInvCdf 0 0 (0 + ottAntonsenShift 0 0 + Real.pi / 2) = Real.pi ^ 2 := by
    rw [ottAntonsenShift_zero_alpha, ottAntonsenInvCdf_zero_beta]; ring
  have hy : incoherentTwistedState (Real.pi / 2) 0 = Real.pi / 2 :=
    incoherentTwistedState_zero_xi _
  refine ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · rw [hval, hy]; nlinarith
  · rw [hval, hy]
    intro heq
    have hsub0 : ((Real.pi ^ 2 - Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, heq, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hsub0
    rw [zsmul_eq_mul] at hn
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hn_eq : (n : ℝ) = Real.pi / 2 - 1 / 4 := by
      have hdiv := congrArg (· / (2 * Real.pi)) hn
      rw [mul_div_cancel_right₀ _ h2pi] at hdiv
      rw [hdiv]; field_simp; ring
    have hn1 : (1 : ℤ) < n := Int.cast_lt.mp (by simpa using (by linarith : (1 : ℝ) < (n : ℝ)))
    have hn2 : n < (2 : ℤ) := Int.cast_lt.mp (by simpa using (by linarith : (n : ℝ) < (2 : ℝ)))
    omega

/-- Action of the attractive Kuramoto continuum-limit integral operator on
`continuumOAManifoldElem q α β` for $|\beta| < 1$. -/
theorem integral_sin_continuumOAManifoldElem_sub {β : ℝ} (hβ : |β| < 1) (q α ξ : ℝ) :
    ∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem q α β z - continuumOAManifoldElem q α β ξ) =
      -β * Real.sin (α + continuumOAManifoldElem q α β ξ) := by
  simp_rw [continuumOAManifoldElem_def, add_assoc]
  exact integral_sin_ottAntonsenInvCdf_sub_shift α
    (ottAntonsenInvCdf α β (ξ + (ottAntonsenShift α β + q / (2 * Real.pi))))
    (ottAntonsenShift α β + q / (2 * Real.pi)) hβ

/-- Exact parameter-derivative identity along differentiable curves $(\alpha(s), \beta(s))$ with
$|\beta(t)| < 1$. -/
theorem hasDerivAt_continuumOAManifoldElem {α β : ℝ → ℝ} {α' β' t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) (hβt : |β t| < 1) (q ξ : ℝ) :
    HasDerivAt (fun s ↦ continuumOAManifoldElem q (α s) (β s) ξ)
      ((-2 / (1 - β t ^ 2)) *
        ((β t * Real.cos (α t + continuumOAManifoldElem q (α t) (β t) ξ) - β t ^ 2) * α' +
          Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ) * β')) t := by
  have heq : (fun s ↦ continuumOAManifoldElem q (α s) (β s) ξ) =
      fun s ↦ ottAntonsenInvCdf (α s) (β s)
        ((ξ + q / (2 * Real.pi)) - Real.pi⁻¹ * ottAntonsenPhaseTerm (β s) (α s)) :=
    funext fun s ↦ by rw [continuumOAManifoldElem_def, ottAntonsenShift_def]; ring_nf
  rw [heq]
  exact (hasDerivAt_ottAntonsenInvCdf_shifted (ξ + q / (2 * Real.pi)) hα hβ hβt).congr_deriv
    (by rw [← congrFun heq t])

/-- Repaired PDE verification: if $\beta(t) \in [0, 1)$, $\dot{\alpha}(t) = 0$, and
$\dot{\beta}(t) = \frac{1}{2}\beta(t)(1 - \beta(t)^2)$, then `continuumOAManifoldElem` solves
the attractive Kuramoto continuum-limit PDE at time $t$. -/
theorem continuumOAManifoldElem_solves_attractiveKuramotoCL {α β : ℝ → ℝ} {t : ℝ}
    (hβt : β t ∈ Set.Ico 0 1) (hα : HasDerivAt α 0 t)
    (hβ : HasDerivAt β ((1 / 2) * β t * (1 - β t ^ 2)) t) (q ξ : ℝ) :
    HasDerivAt (fun s ↦ continuumOAManifoldElem q (α s) (β s) ξ)
      (∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem q (α t) (β t) z -
          continuumOAManifoldElem q (α t) (β t) ξ)) t := by
  have habs : |β t| < 1 := by rw [abs_of_nonneg hβt.1]; exact hβt.2
  have h1b : 1 - β t ^ 2 ≠ 0 := by nlinarith [hβt.1, hβt.2]
  rw [integral_sin_continuumOAManifoldElem_sub habs]
  refine (hasDerivAt_continuumOAManifoldElem hα hβ habs q ξ).congr_deriv ?_
  field_simp; ring

/-- Explicit time-dependent trajectory specialization of
`continuumOAManifoldElem_solves_attractiveKuramotoCL` along `ottAntonsenBeta β₀`. -/
theorem continuumOAManifoldElem_ottAntonsenBeta_solves {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (q α ξ t : ℝ) :
    HasDerivAt (fun s ↦ continuumOAManifoldElem q α (ottAntonsenBeta β₀ s) ξ)
      (∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem q α (ottAntonsenBeta β₀ t) z -
          continuumOAManifoldElem q α (ottAntonsenBeta β₀ t) ξ)) t :=
  continuumOAManifoldElem_solves_attractiveKuramotoCL (ottAntonsenBeta_mem_Ico hβ₀ t)
    (hasDerivAt_const t α) (hasDerivAt_ottAntonsenBeta hβ₀ t) q ξ

private lemma exists_mem_Icc_alpha_add_continuumOAManifoldElem {β : ℝ} (hβ : |β| < 1)
    (q α θ : ℝ) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ,
      α + continuumOAManifoldElem q α β ξ = θ + (k : ℝ) * (2 * Real.pi) := by
  let φ : ℝ → ℝ := fun ξ ↦ α + continuumOAManifoldElem q α β ξ
  have hφ_cont : Continuous φ := continuous_const.add (continuous_continuumOAManifoldElem hβ q α)
  have hφ_one : φ 1 = φ 0 + 2 * Real.pi := by
    dsimp [φ]; rw [show (1 : ℝ) = 0 + 1 by ring, continuumOAManifoldElem_add_one hβ]; ring
  let k : ℤ := ⌈(φ 0 - θ) / (2 * Real.pi)⌉
  have hle : (φ 0 - θ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
  have hlt : (k : ℝ) - 1 < (φ 0 - θ) / (2 * Real.pi) := by
    linarith [Int.ceil_lt_add_one ((φ 0 - θ) / (2 * Real.pi))]
  have hmem : θ + (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (φ 0) (φ 1) := by
    have h1 := (div_le_iff₀ Real.two_pi_pos).mp hle
    have h2 := (lt_div_iff₀ Real.two_pi_pos).mp hlt
    rw [hφ_one]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ_mem, hξ⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmem
  exact ⟨ξ, hξ_mem, k, hξ⟩

/-- Converse parameter-ODE equivalence: for $\beta(t) \in (0, 1)$, `continuumOAManifoldElem`
solves the attractive Kuramoto continuum-limit PDE for all $\xi \in [0, 1]$ if and only if
$\dot{\alpha}(t) = 0$ and $\dot{\beta}(t) = \frac{1}{2}\beta(t)(1 - \beta(t)^2)$. -/
theorem continuumOAManifoldElem_solves_iff_ode {α β : ℝ → ℝ} {α' β' t : ℝ}
    (hβt : β t ∈ Set.Ioo 0 1) (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) (q : ℝ) :
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun s ↦ continuumOAManifoldElem q (α s) (β s) ξ) t =
          ∫ z in (0 : ℝ)..1,
            Real.sin (continuumOAManifoldElem q (α t) (β t) z -
              continuumOAManifoldElem q (α t) (β t) ξ)) ↔
      α' = 0 ∧ β' = (1 / 2) * β t * (1 - β t ^ 2) := by
  constructor
  · intro hpde
    have habs : |β t| < 1 := by rw [abs_of_pos hβt.1]; exact hβt.2
    have h1b : 1 - β t ^ 2 ≠ 0 := by nlinarith [hβt.1, hβt.2]
    have hrel : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        (β t * Real.cos (α t + continuumOAManifoldElem q (α t) (β t) ξ) - β t ^ 2) * α' +
          (β' - (1 / 2) * β t * (1 - β t ^ 2)) *
            Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ) = 0 := by
      intro ξ hξ
      have hd := (hasDerivAt_continuumOAManifoldElem hα hβ habs q ξ).deriv
      have heq := hpde ξ hξ
      rw [hd, integral_sin_continuumOAManifoldElem_sub habs] at heq
      have hmul := congrArg (fun u ↦ (-(1 - β t ^ 2) / 2) * u) heq
      have hclean : (β t * Real.cos (α t + continuumOAManifoldElem q (α t) (β t) ξ) - β t ^ 2) *
          α' + Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ) * β' =
          (1 / 2) * β t * (1 - β t ^ 2) *
            Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ) := by
        calc (β t * Real.cos (α t + continuumOAManifoldElem q (α t) (β t) ξ) - β t ^ 2) * α' +
              Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ) * β'
            = (-(1 - β t ^ 2) / 2) * ((-2 / (1 - β t ^ 2)) *
                ((β t * Real.cos (α t + continuumOAManifoldElem q (α t) (β t) ξ) - β t ^ 2) *
                  α' + Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ) * β')) := by
              field_simp [h1b]
          _ = (-(1 - β t ^ 2) / 2) *
              (-β t * Real.sin (α t + continuumOAManifoldElem q (α t) (β t) ξ)) := hmul
          _ = _ := by ring
      linarith
    obtain ⟨ξ₁, hξ₁_mem, k₁, hξ₁⟩ :=
      exists_mem_Icc_alpha_add_continuumOAManifoldElem habs q (α t) 0
    have hrel₁ := hrel ξ₁ hξ₁_mem
    rw [hξ₁, Real.cos_periodic.int_mul, Real.sin_periodic.int_mul,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at hrel₁
    have hα'_zero : α' = 0 :=
      (mul_eq_zero.mp (by linarith : (β t * (1 - β t)) * α' = 0)).resolve_left
        (mul_ne_zero hβt.1.ne' (sub_ne_zero.mpr hβt.2.ne'))
    obtain ⟨ξ₂, hξ₂_mem, k₂, hξ₂⟩ :=
      exists_mem_Icc_alpha_add_continuumOAManifoldElem habs q (α t) (Real.pi / 2)
    have hrel₂ := hrel ξ₂ hξ₂_mem
    rw [hα'_zero, mul_zero, zero_add, hξ₂, Real.sin_periodic.int_mul, Real.sin_pi_div_two,
      mul_one] at hrel₂
    exact ⟨hα'_zero, sub_eq_zero.mp hrel₂⟩
  · rintro ⟨hα', hβ'⟩ ξ _
    rw [hα'] at hα; rw [hβ'] at hβ
    exact (continuumOAManifoldElem_solves_attractiveKuramotoCL
      ⟨hβt.1.le, hβt.2⟩ hα hβ q ξ).deriv

/-- Counterexample at $q = 0$, $\alpha = 0$, $\beta_0 = 1/2$, $\xi = 1/4$, $t = 0$ showing that the
forward-time Ott–Antonsen continuum trajectory does not solve the literal opposite-sign equation. -/
theorem continuumOAManifold_not_solves_literalCLKura :
    deriv (fun s ↦ continuumOAManifoldElem 0 0 (ottAntonsenBeta (1 / 2) s) (1 / 4)) 0 ≠
      ∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem 0 0 (1 / 2) (1 / 4) -
          continuumOAManifoldElem 0 0 (1 / 2) z) := by
  have hβ₀ : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hsol := (continuumOAManifoldElem_ottAntonsenBeta_solves hβ₀ 0 0 (1 / 4) 0).deriv
  rw [ottAntonsenBeta_zero_time] at hsol
  have hLHS : deriv (fun s ↦ continuumOAManifoldElem 0 0 (ottAntonsenBeta (1 / 2) s) (1 / 4)) 0 =
      -(1 / 2 : ℝ) * Real.sin (ottAntonsenInvCdf 0 (1 / 2) (1 / 4)) := by
    rw [hsol, integral_sin_continuumOAManifoldElem_sub (by norm_num), continuumOAManifoldElem_def,
      ottAntonsenShift_zero_alpha, zero_div, add_zero, add_zero, zero_add]
  have hRHS : (∫ z in (0 : ℝ)..1, Real.sin (continuumOAManifoldElem 0 0 (1 / 2) (1 / 4) -
      continuumOAManifoldElem 0 0 (1 / 2) z)) =
      (1 / 2 : ℝ) * Real.sin (ottAntonsenInvCdf 0 (1 / 2) (1 / 4)) := by
    have hneg : (fun z ↦ Real.sin (continuumOAManifoldElem 0 0 (1 / 2) (1 / 4) -
        continuumOAManifoldElem 0 0 (1 / 2) z)) =
        fun z ↦ -Real.sin (continuumOAManifoldElem 0 0 (1 / 2) z -
          continuumOAManifoldElem 0 0 (1 / 2) (1 / 4)) :=
      funext fun z ↦ by rw [← Real.sin_neg]; ring_nf
    rw [hneg, intervalIntegral.integral_neg, integral_sin_continuumOAManifoldElem_sub (by norm_num),
      continuumOAManifoldElem_def, ottAntonsenShift_zero_alpha, zero_div, add_zero, add_zero,
      zero_add]; ring
  have hmono := strictMono_ottAntonsenInvCdf (α := 0) (β := 1 / 2) (by norm_num)
  have h0 : (0 : ℝ) < ottAntonsenInvCdf 0 (1 / 2) (1 / 4) := by
    have hlt := hmono (show (0 : ℝ) < 1 / 4 by norm_num)
    rwa [ottAntonsenInvCdf_zero_xi (by norm_num) 0] at hlt
  have hpi : ottAntonsenInvCdf 0 (1 / 2) (1 / 4) < Real.pi := by
    have hj := ottAntonsenInvCdf_jumpPoint (α := 0) (β := 1 / 2)
      ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ hβ₀
    rw [ottAntonsenJumpPoint_zero_alpha, sub_zero] at hj; rw [← hj]; exact hmono (by norm_num)
  linarith [Real.sin_pos_of_pos_of_lt_pi h0 hpi]

/-- Under time reversal $\dot{\beta}(t) = -\frac{1}{2}\beta(t)(1 - \beta(t)^2)$ and
$\dot{\alpha}(t) = 0$, `continuumOAManifoldElem` solves the opposite-sign continuum-limit
equation. -/
theorem continuumOAManifoldElem_solves_literalCLKura_timeReversed {α β : ℝ → ℝ} {t : ℝ}
    (hβt : β t ∈ Set.Ico 0 1) (hα : HasDerivAt α 0 t)
    (hβ : HasDerivAt β (-(1 / 2) * β t * (1 - β t ^ 2)) t) (q ξ : ℝ) :
    HasDerivAt (fun s ↦ continuumOAManifoldElem q (α s) (β s) ξ)
      (∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem q (α t) (β t) ξ -
          continuumOAManifoldElem q (α t) (β t) z)) t := by
  have habs : |β t| < 1 := by rw [abs_of_nonneg hβt.1]; exact hβt.2
  have h1b : 1 - β t ^ 2 ≠ 0 := by nlinarith [hβt.1, hβt.2]
  have hneg : (fun z ↦ Real.sin (continuumOAManifoldElem q (α t) (β t) ξ -
      continuumOAManifoldElem q (α t) (β t) z)) =
      fun z ↦ -Real.sin (continuumOAManifoldElem q (α t) (β t) z -
        continuumOAManifoldElem q (α t) (β t) ξ) := funext fun z ↦ by
    rw [← Real.sin_neg]; ring_nf
  rw [hneg, intervalIntegral.integral_neg, integral_sin_continuumOAManifoldElem_sub habs]
  refine (hasDerivAt_continuumOAManifoldElem hα hβ habs q ξ).congr_deriv ?_
  field_simp; ring

/-! ### Global Banach flow on $C([0, 1], \mathbb{R})$ and `Flow.unstableSet` realization -/

/-- Attractive Kuramoto continuum-limit vector field on the Banach space $C([0, 1], \mathbb{R})$. -/
noncomputable def kuramotoContinuumField (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun ξ := ∫ z in (0 : ℝ)..1, Real.sin (Set.IccExtend zero_le_one u z - u ξ)
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro ξ₀ ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (u.continuous.continuousAt (x := ξ₀)) ε hε
    refine ⟨δ, hδ, fun {ξ} hξ ↦ ?_⟩
    have hcont_u : Continuous (Set.IccExtend zero_le_one u) := u.continuous.comp continuous_projIcc
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    have hbound : ∀ z ∈ uIoc (0 : ℝ) 1,
        ‖Real.sin (Set.IccExtend zero_le_one u z - u ξ) -
          Real.sin (Set.IccExtend zero_le_one u z - u ξ₀)‖ ≤ dist (u ξ) (u ξ₀) := fun z _ ↦ by
      rw [Real.norm_eq_abs, Real.dist_eq]
      refine (Real.abs_sin_sub_sin_le _ _).trans ?_
      rw [show (Set.IccExtend zero_le_one u z - u ξ) -
          (Set.IccExtend zero_le_one u z - u ξ₀) = -(u ξ - u ξ₀) by ring, abs_neg]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint_le
    exact hint_le.trans_lt (hcont hξ)

/-- Pointwise evaluation formula for `kuramotoContinuumField`. -/
theorem kuramotoContinuumField_def (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (ξ : Set.Icc (0 : ℝ) 1) :
    kuramotoContinuumField u ξ =
      ∫ z in (0 : ℝ)..1, Real.sin (Set.IccExtend zero_le_one u z - u ξ) := by rfl

@[simp, grind =] theorem kuramotoContinuumField_apply (u : C(Set.Icc (0 : ℝ) 1, ℝ))
    (ξ : Set.Icc (0 : ℝ) 1) :
    kuramotoContinuumField u ξ =
      ∫ z in (0 : ℝ)..1, Real.sin (Set.IccExtend zero_le_one u z - u ξ) := by rfl

/-- The vector field `kuramotoContinuumField` is globally $2$-Lipschitz on
$C([0, 1], \mathbb{R})$. -/
theorem lipschitzWith_kuramotoContinuumField : LipschitzWith 2 kuramotoContinuumField := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [ContinuousMap.dist_le (by positivity)]
  intro ξ
  have hcu : Continuous (Set.IccExtend zero_le_one u) := u.continuous.comp continuous_projIcc
  have hcv : Continuous (Set.IccExtend zero_le_one v) := v.continuous.comp continuous_projIcc
  rw [Real.dist_eq, kuramotoContinuumField_apply, kuramotoContinuumField_apply,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hbound : ∀ z ∈ uIoc (0 : ℝ) 1,
      ‖Real.sin (Set.IccExtend zero_le_one u z - u ξ) -
        Real.sin (Set.IccExtend zero_le_one v z - v ξ)‖ ≤ 2 * dist u v := fun z _ ↦ by
    rw [Real.norm_eq_abs]
    have hsin := Real.abs_sin_sub_sin_le
      (Set.IccExtend zero_le_one u z - u ξ) (Set.IccExtend zero_le_one v z - v ξ)
    have htri : |(Set.IccExtend zero_le_one u z - u ξ) -
        (Set.IccExtend zero_le_one v z - v ξ)| ≤
        |Set.IccExtend zero_le_one u z - Set.IccExtend zero_le_one v z| + |u ξ - v ξ| := by
      rw [show (Set.IccExtend zero_le_one u z - u ξ) -
          (Set.IccExtend zero_le_one v z - v ξ) =
          (Set.IccExtend zero_le_one u z - Set.IccExtend zero_le_one v z) - (u ξ - v ξ) by ring]
      exact abs_sub _ _
    have h1 : |Set.IccExtend zero_le_one u z - Set.IccExtend zero_le_one v z| ≤ dist u v := by
      simpa [Set.IccExtend, Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := u) (g := v) (Set.projIcc 0 1 zero_le_one z)
    have h2 : |u ξ - v ξ| ≤ dist u v := by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := u) (g := v) ξ
    linarith
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Global dynamical flow on $C([0, 1], \mathbb{R})$ generated by `kuramotoContinuumField` via
`ODE.globalSolution`. -/
noncomputable def kuramotoContinuumFlow : _root_.Flow ℝ C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun t u := ODE.globalSolution kuramotoContinuumField lipschitzWith_kuramotoContinuumField u t
  cont' := ODE.continuous_globalSolution kuramotoContinuumField lipschitzWith_kuramotoContinuumField
  map_add' t₁ t₂ u := by
    rw [add_comm t₁ t₂]
    exact ODE.globalSolution_add kuramotoContinuumField lipschitzWith_kuramotoContinuumField u t₂ t₁
  map_zero' u :=
    ODE.globalSolution_zero kuramotoContinuumField lipschitzWith_kuramotoContinuumField u

/-- Underlying `ODE.globalSolution` characterization of `kuramotoContinuumFlow`. -/
theorem kuramotoContinuumFlow_def (t : ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    kuramotoContinuumFlow t u =
      ODE.globalSolution kuramotoContinuumField lipschitzWith_kuramotoContinuumField u t := by rfl

/-- Along every initial condition $u \in C([0, 1], \mathbb{R})$, `kuramotoContinuumFlow · u` solves
the Banach-space ODE $\dot{\gamma}(t) = \mathrm{kuramotoContinuumField}(\gamma(t))$. -/
theorem hasDerivAt_kuramotoContinuumFlow (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoContinuumFlow s u)
      (kuramotoContinuumField (kuramotoContinuumFlow t u)) t :=
  ODE.hasDerivAt_globalSolution kuramotoContinuumField lipschitzWith_kuramotoContinuumField u t

/-- Uniqueness: every global $C([0, 1], \mathbb{R})$ solution of `kuramotoContinuumField` agrees
with `kuramotoContinuumFlow t (γ 0)`. -/
theorem eq_kuramotoContinuumFlow_of_hasDerivAt {γ : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hγ : ∀ t, HasDerivAt γ (kuramotoContinuumField (γ t)) t) (t : ℝ) :
    γ t = kuramotoContinuumFlow t (γ 0) :=
  congrFun (ODE.eq_globalSolution kuramotoContinuumField lipschitzWith_kuramotoContinuumField hγ) t

/-- The incoherent twisted state $y_q(\xi) = 2\pi\xi + q$ bundled as a continuous map on
$[0, 1]$. -/
noncomputable def incoherentTwistedStateMap (q : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun ξ := incoherentTwistedState q ξ
  continuous_toFun := (continuous_incoherentTwistedState q).comp continuous_subtype_val

/-- Explicit evaluation formula for `incoherentTwistedStateMap`. -/
theorem incoherentTwistedStateMap_def (q : ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    incoherentTwistedStateMap q ξ = incoherentTwistedState q ξ := by rfl

@[simp, grind =] theorem incoherentTwistedStateMap_apply (q : ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    incoherentTwistedStateMap q ξ = incoherentTwistedState q ξ := by rfl

/-- The explicit Ott–Antonsen continuum profile `continuumOAManifoldElem q α β` bundled as a
continuous map on $[0, 1]$ (defaulting to $2\pi(\xi + C(\alpha,\beta) + q/(2\pi))$ when
$|\beta| \ge 1$). -/
noncomputable def continuumOAManifoldMap (q α β : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun ξ := continuumOAManifoldElem q α β ξ
  continuous_toFun := by
    by_cases hβ : |β| < 1
    · exact (continuous_continuumOAManifoldElem hβ q α).comp continuous_subtype_val
    · have heq : (fun ξ : Set.Icc (0 : ℝ) 1 ↦ continuumOAManifoldElem q α β ξ) =
          fun ξ : Set.Icc (0 : ℝ) 1 ↦
            2 * Real.pi * ((ξ : ℝ) + ottAntonsenShift α β + q / (2 * Real.pi)) := funext fun ξ ↦ by
        rw [continuumOAManifoldElem_def, ottAntonsenInvCdf_def]
        simp only [hβ, ↓reduceDIte]
      rw [heq]; fun_prop

/-- Explicit evaluation formula for `continuumOAManifoldMap`. -/
theorem continuumOAManifoldMap_def (q α β : ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    continuumOAManifoldMap q α β ξ = continuumOAManifoldElem q α β ξ := by rfl

@[simp, grind =] theorem continuumOAManifoldMap_apply (q α β : ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    continuumOAManifoldMap q α β ξ = continuumOAManifoldElem q α β ξ := by rfl

@[simp, grind =] theorem continuumOAManifoldMap_zero_beta (q α : ℝ) :
    continuumOAManifoldMap q α 0 = incoherentTwistedStateMap q := by
  ext ξ; simp

/-- The explicit Ott–Antonsen unstable manifold subset inside the Banach phase space
$C([0, 1], \mathbb{R})$. -/
def continuumOAManifoldSet (q : ℝ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {Θ | ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
    Θ = continuumOAManifoldMap q α β}

/-- Explicit characterization of `continuumOAManifoldSet`. -/
theorem continuumOAManifoldSet_def (q : ℝ) :
    continuumOAManifoldSet q =
      {Θ | ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        Θ = continuumOAManifoldMap q α β} := by rfl

@[simp, grind =]
theorem mem_continuumOAManifoldSet_iff {q : ℝ} {Θ : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    Θ ∈ continuumOAManifoldSet q ↔
      ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        Θ = continuumOAManifoldMap q α β := by rfl

/-- The incoherent equilibrium `incoherentTwistedStateMap q` lies in
`continuumOAManifoldSet q`. -/
theorem incoherentTwistedStateMap_mem_continuumOAManifoldSet (q : ℝ) :
    incoherentTwistedStateMap q ∈ continuumOAManifoldSet q :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
    (continuumOAManifoldMap_zero_beta q 0).symm⟩

private lemma continuumOAManifoldElem_sub_incoherent {β : ℝ} (hβ : |β| < 1) (q α ξ : ℝ) :
    continuumOAManifoldElem q α β ξ - incoherentTwistedState q ξ =
      -2 * ottAntonsenPhaseTerm β (continuumOAManifoldElem q α β ξ + α) := by
  have hid := ottAntonsenInvCdf_sub_phaseTerm_eq hβ α (ξ + q / (2 * Real.pi))
  have heq1 : ottAntonsenInvCdf α β
      ((ξ + q / (2 * Real.pi)) - Real.pi⁻¹ * ottAntonsenPhaseTerm β α) =
      continuumOAManifoldElem q α β ξ := by
    rw [continuumOAManifoldElem_def, ottAntonsenShift_def]; ring_nf
  have heq2 : 2 * Real.pi * (ξ + q / (2 * Real.pi)) = incoherentTwistedState q ξ := by
    rw [incoherentTwistedState_def]; have h2pi := Real.two_pi_pos.ne'; field_simp
  rwa [heq1, heq2] at hid

private lemma kuramotoContinuumField_continuumOAManifoldMap_apply (q α β : ℝ)
    (ξ : Set.Icc (0 : ℝ) 1) :
    kuramotoContinuumField (continuumOAManifoldMap q α β) ξ =
      ∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem q α β z - continuumOAManifoldElem q α β ξ) := by
  rw [kuramotoContinuumField_apply, continuumOAManifoldMap_apply]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le zero_le_one] at hz
  rw [Set.IccExtend_of_mem _ _ hz, continuumOAManifoldMap_apply]

private lemma abs_phaseTerm_sub_le_div {a b ψ r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hr : r < 1) :
    |ottAntonsenPhaseTerm b ψ - ottAntonsenPhaseTerm a ψ| ≤ (1 / (1 - r) ^ 2) * |b - a| := by
  have hsub : Set.Icc (min a b) (max a b) ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [abs_le.mp ha, abs_le.mp hb, le_min (abs_le.mp ha).1 (abs_le.mp hb).1, hx.1],
      by linarith [abs_le.mp ha, abs_le.mp hb, max_le (abs_le.mp ha).2 (abs_le.mp hb).2, hx.2]⟩
  have hmvt := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ ottAntonsenPhaseTerm x ψ)
    (f' := fun x ↦ Real.sin ψ / (1 - 2 * x * Real.cos ψ + x ^ 2))
    (fun x hx ↦ (hasDerivAt_ottAntonsenPhaseTerm_left (abs_lt.mpr (hsub hx)) ψ).hasDerivWithinAt)
    (fun x hx ↦ by
      have hxr : |x| ≤ r := abs_le.mpr
        ⟨(le_min (abs_le.mp ha).1 (abs_le.mp hb).1).trans hx.1,
          hx.2.trans (max_le (abs_le.mp ha).2 (abs_le.mp hb).2)⟩
      have hD_pos : 0 < 1 - 2 * x * Real.cos ψ + x ^ 2 := by
        simpa [ottAntonsenDenom_def] using ottAntonsenDenom_pos (hxr.trans_lt hr) 0 ψ
      have hD_ge : (1 - r) ^ 2 ≤ 1 - 2 * x * Real.cos ψ + x ^ 2 :=
        (by nlinarith [abs_nonneg x] : (1 - r) ^ 2 ≤ (1 - |x|) ^ 2).trans
          (by simpa [ottAntonsenDenom_def] using one_sub_abs_sq_le_ottAntonsenDenom 0 x ψ)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hD_pos.le).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (sub_pos.mpr hr)) hD_ge))
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  simpa only [Real.norm_eq_abs] using hmvt

private lemma continuumOAManifoldElem_lipschitz_beta {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (q α : ℝ) {b₁ b₂ : ℝ} (hb₁ : |b₁| ≤ r) (hb₂ : |b₂| ≤ r) (ξ : ℝ) :
    |continuumOAManifoldElem q α b₁ ξ - continuumOAManifoldElem q α b₂ ξ| ≤
      (2 * (1 + r) / (1 - r) ^ 3) * |b₁ - b₂| := by
  have habs₁ : |b₁| < 1 := hb₁.trans_lt hr1
  have habs₂ : |b₂| < 1 := hb₂.trans_lt hr1
  set Θ₁ := continuumOAManifoldElem q α b₁ ξ; set Θ₂ := continuumOAManifoldElem q α b₂ ξ
  set ψ₁ := Θ₁ + α; set ψ₂ := Θ₂ + α
  have h1 := continuumOAManifoldElem_sub_incoherent habs₁ q α ξ
  have h2 := continuumOAManifoldElem_sub_incoherent habs₂ q α ξ
  have hrel : Θ₁ - Θ₂ = -2 * (ottAntonsenPhaseTerm b₁ ψ₁ - ottAntonsenPhaseTerm b₂ ψ₂) := by
    dsimp [Θ₁, Θ₂, ψ₁, ψ₂] at h1 h2 ⊢; linarith
  have hc_eq : ottAntonsenCdf 0 b₂ ψ₁ - ottAntonsenCdf 0 b₂ ψ₂ =
      Real.pi⁻¹ * (ottAntonsenPhaseTerm b₂ ψ₁ - ottAntonsenPhaseTerm b₁ ψ₁) := by
    rw [ottAntonsenCdf_def, ottAntonsenCdf_def]
    simp only [add_zero, ottAntonsenPhaseTerm_zero_right, sub_zero]
    have h12 : ψ₁ / (2 * Real.pi) + Real.pi⁻¹ * ottAntonsenPhaseTerm b₂ ψ₁ -
        (ψ₂ / (2 * Real.pi) + Real.pi⁻¹ * ottAntonsenPhaseTerm b₂ ψ₂) =
        (Θ₁ - Θ₂) / (2 * Real.pi) +
          Real.pi⁻¹ * (ottAntonsenPhaseTerm b₂ ψ₁ - ottAntonsenPhaseTerm b₂ ψ₂) := by
      dsimp [ψ₁, ψ₂]; ring
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [h12, hrel]; field_simp; ring
  let c : ℝ := (2 * Real.pi)⁻¹ * ((1 - r) / (1 + r))
  have hc_pos : 0 < c :=
    mul_pos (inv_pos.mpr Real.two_pi_pos) (div_pos (sub_pos.mpr hr1) (by linarith))
  have hmono : Monotone (fun x ↦ ottAntonsenCdf 0 b₂ x - c * x) := by
    refine monotone_of_deriv_nonneg (fun x ↦ ((hasDerivAt_ottAntonsenCdf_theta habs₂ 0 x).sub
        (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))).differentiableAt) fun x ↦ ?_
    have hd : HasDerivAt (fun y ↦ ottAntonsenCdf 0 b₂ y - c * y)
        (ottAntonsenDensity 0 b₂ x - c) x :=
      (hasDerivAt_ottAntonsenCdf_theta habs₂ 0 x).sub
        (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))
    rw [hd.deriv, sub_nonneg, ottAntonsenDensity_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
    have hD_pos := ottAntonsenDenom_pos habs₂ 0 x
    have hD_le := ottAntonsenDenom_le_one_add_abs_sq 0 b₂ x
    have h1ab : 0 < 1 + |b₂| := by linarith [abs_nonneg b₂]
    have hstep1 : (1 - |b₂|) / (1 + |b₂|) ≤ (1 - b₂ ^ 2) / ottAntonsenDenom 0 b₂ x := by
      rw [show 1 - b₂ ^ 2 = (1 - |b₂|) * (1 + |b₂|) by rw [← sq_abs]; ring]
      calc (1 - |b₂|) / (1 + |b₂|) = (1 - |b₂|) * (1 + |b₂|) / (1 + |b₂|) ^ 2 := by field_simp
        _ ≤ (1 - |b₂|) * (1 + |b₂|) / ottAntonsenDenom 0 b₂ x :=
            div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr habs₂.le) h1ab.le) hD_pos hD_le
    exact ((div_le_div_iff₀ (by linarith) h1ab).mpr (by nlinarith [hb₂])).trans hstep1
  have hlower : c * |ψ₁ - ψ₂| ≤ |ottAntonsenCdf 0 b₂ ψ₁ - ottAntonsenCdf 0 b₂ ψ₂| := by
    have hcdf_mono := (strictMono_ottAntonsenCdf 0 habs₂).monotone
    rcases le_total ψ₁ ψ₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr (hcdf_mono hle))]
      linarith [hmono hle]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr (hcdf_mono hle))]
      linarith [hmono hle]
  have hupper : |ottAntonsenCdf 0 b₂ ψ₁ - ottAntonsenCdf 0 b₂ ψ₂| ≤
      Real.pi⁻¹ * ((1 / (1 - r) ^ 2) * |b₁ - b₂|) := by
    rw [hc_eq, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_sub_comm b₁ b₂]
    exact mul_le_mul_of_nonneg_left (abs_phaseTerm_sub_le_div hb₁ hb₂ hr1)
      (inv_nonneg.mpr Real.pi_pos.le)
  rw [show |Θ₁ - Θ₂| = |ψ₁ - ψ₂| by dsimp [ψ₁, ψ₂]; ring_nf, ← mul_le_mul_iff_right₀ hc_pos]
  calc c * |ψ₁ - ψ₂| ≤ Real.pi⁻¹ * ((1 / (1 - r) ^ 2) * |b₁ - b₂|) := hlower.trans hupper
    _ = c * ((2 * (1 + r) / (1 - r) ^ 3) * |b₁ - b₂|) := by
        have hpi := Real.pi_pos.ne'; have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
        have h2r : 1 + r ≠ 0 := by linarith
        dsimp [c]; field_simp

private lemma continuous_continuumOAManifoldMap_beta {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (q α : ℝ) :
    Continuous (fun s ↦ continuumOAManifoldMap q α (ottAntonsenBeta β₀ s)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hcont_b : ContinuousAt (ottAntonsenBeta β₀) t :=
    (contDiff_ottAntonsenBeta hβ₀).continuous.continuousAt
  let b₀ := ottAntonsenBeta β₀ t
  have hb₀_mem := ottAntonsenBeta_mem_Ico hβ₀ t
  let r : ℝ := (b₀ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [hb₀_mem.1]
  have hr1 : r < 1 := by dsimp [r]; linarith [hb₀_mem.2]
  have hb₀_lt_r : |b₀| < r := by rw [abs_of_nonneg hb₀_mem.1]; dsimp [r]; linarith [hb₀_mem.2]
  have hev_r : ∀ᶠ s in nhds t, |ottAntonsenBeta β₀ s| ≤ r :=
    ((tendsto_order.mp (continuous_abs.continuousAt.comp hcont_b).tendsto).2 r hb₀_lt_r).mono
      fun _ hs ↦ hs.le
  let K : ℝ := 2 * (1 + r) / (1 - r) ^ 3
  have hbound : ∀ᶠ s in nhds t,
      dist (continuumOAManifoldMap q α (ottAntonsenBeta β₀ s))
        (continuumOAManifoldMap q α b₀) ≤ K * |ottAntonsenBeta β₀ s - b₀| := by
    filter_upwards [hev_r] with s hs
    rw [ContinuousMap.dist_le (mul_nonneg (by dsimp [K]; positivity) (abs_nonneg _))]
    intro ξ; rw [Real.dist_eq, continuumOAManifoldMap_apply, continuumOAManifoldMap_apply]
    exact continuumOAManifoldElem_lipschitz_beta hr0 hr1 q α hs hb₀_lt_r.le ξ
  have hlim : Tendsto (fun s ↦ K * |ottAntonsenBeta β₀ s - b₀|) (nhds t) (nhds 0) := by
    have hc : Tendsto (fun s ↦ |ottAntonsenBeta β₀ s - b₀|) (nhds t) (nhds |b₀ - b₀|) :=
      continuous_abs.continuousAt.tendsto.comp (hcont_b.sub continuousAt_const).tendsto
    simpa [sub_self, abs_zero, mul_zero] using hc.const_mul K
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    hbound hlim)

/-- The incoherent twisted state `incoherentTwistedStateMap q` is a stationary fixed point of
`kuramotoContinuumFlow`. -/
theorem kuramotoContinuumFlow_incoherentTwistedStateMap (q t : ℝ) :
    kuramotoContinuumFlow t (incoherentTwistedStateMap q) = incoherentTwistedStateMap q := by
  have hfield : kuramotoContinuumField (incoherentTwistedStateMap q) = 0 := by
    ext ξ
    rw [kuramotoContinuumField_apply, ContinuousMap.zero_apply, incoherentTwistedStateMap_apply]
    have hcongr : (∫ z in (0 : ℝ)..1,
        Real.sin (Set.IccExtend zero_le_one (incoherentTwistedStateMap q) z -
          incoherentTwistedState q ξ)) =
        ∫ z in (0 : ℝ)..1, Real.sin (incoherentTwistedState q z - incoherentTwistedState q ξ) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le zero_le_one] at hz
      rw [Set.IccExtend_of_mem _ _ hz, incoherentTwistedStateMap_apply]
    rw [hcongr, integral_sin_incoherentTwistedState_sub]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ incoherentTwistedStateMap q)
      (kuramotoContinuumField (incoherentTwistedStateMap q)) s := fun s ↦ by
    rw [hfield]; exact hasDerivAt_const s _
  exact (eq_kuramotoContinuumFlow_of_hasDerivAt hderiv t).symm

/-- For $\beta_0 \in [0, 1)$, $\alpha \in \mathbb{R}$, and $q \in \mathbb{R}$, the flow
`kuramotoContinuumFlow t` acts on `continuumOAManifoldMap q α β₀` by advancing $\beta_0$ along
`ottAntonsenBeta β₀ t`. -/
theorem kuramotoContinuumFlow_continuumOAManifoldMap {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (q α t : ℝ) :
    kuramotoContinuumFlow t (continuumOAManifoldMap q α β₀) =
      continuumOAManifoldMap q α (ottAntonsenBeta β₀ t) := by
  let γ : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun s ↦ continuumOAManifoldMap q α (ottAntonsenBeta β₀ s)
  have hγ_cont : Continuous γ := continuous_continuumOAManifoldMap_beta hβ₀ q α
  have hv_cont : Continuous (fun s ↦ kuramotoContinuumField (γ s)) :=
    lipschitzWith_kuramotoContinuumField.continuous.comp hγ_cont
  have hderiv : ∀ r : ℝ, HasDerivAt γ (kuramotoContinuumField (γ r)) r := fun r ↦ by
    have heq_int : ∀ s : ℝ, γ s = γ r + ∫ u in r..s, kuramotoContinuumField (γ u) := fun s ↦ by
      ext ξ
      rw [ContinuousMap.add_apply]
      have hcomm := (ContinuousMap.evalCLM ℝ ξ).intervalIntegral_comp_comm
        (hv_cont.intervalIntegrable (μ := volume) r s)
      change γ s ξ = γ r ξ + (ContinuousMap.evalCLM ℝ ξ) (∫ u in r..s, kuramotoContinuumField (γ u))
      rw [← hcomm]
      have hftc : ∫ u in r..s, (ContinuousMap.evalCLM ℝ ξ) (kuramotoContinuumField (γ u)) =
          γ s ξ - γ r ξ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ γ u ξ) (fun u _ ↦ ?_)
          (((ContinuousMap.evalCLM ℝ ξ).continuous.comp hv_cont).intervalIntegrable r s)
        rw [ContinuousMap.evalCLM_apply]
        dsimp [γ]
        rw [kuramotoContinuumField_continuumOAManifoldMap_apply]
        exact continuumOAManifoldElem_ottAntonsenBeta_solves hβ₀ q α ξ u
      linarith
    have hprim : HasDerivAt (fun s ↦ γ r + ∫ u in r..s, kuramotoContinuumField (γ u))
        (kuramotoContinuumField (γ r)) r := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable r r)
        (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt).const_add (γ r)
    exact hprim.congr_of_eventuallyEq (Eventually.of_forall heq_int)
  simpa [γ, ottAntonsenBeta_zero_time] using (eq_kuramotoContinuumFlow_of_hasDerivAt hderiv t).symm

/-- The explicit Ott–Antonsen manifold `continuumOAManifoldSet q` is invariant under
`kuramotoContinuumFlow`. -/
theorem isInvariant_continuumOAManifoldSet (q : ℝ) :
    IsInvariant kuramotoContinuumFlow (continuumOAManifoldSet q) := by
  rintro t _ ⟨β, hβ, α, hα, rfl⟩
  rw [kuramotoContinuumFlow_continuumOAManifoldMap hβ]
  exact ⟨ottAntonsenBeta β t, ottAntonsenBeta_mem_Ico hβ t, α, hα, rfl⟩

/-- Every point on `continuumOAManifoldSet q` converges backward in time ($t \to -\infty$) in
the uniform norm of $C([0, 1], \mathbb{R})$ to the incoherent equilibrium
`incoherentTwistedStateMap q`, so `continuumOAManifoldSet q ⊆ Flow.unstableSet`. -/
theorem continuumOAManifoldSet_subset_unstableSet (q : ℝ) :
    continuumOAManifoldSet q ⊆
      Flow.unstableSet kuramotoContinuumFlow (incoherentTwistedStateMap q) := by
  rintro _ ⟨β, hβ, α, -, rfl⟩
  rw [Flow.mem_unstableSet]
  simp_rw [kuramotoContinuumFlow_continuumOAManifoldMap hβ]
  let g : ℝ → ℝ := fun b ↦ 2 * Real.arctan (b / (1 - b))
  have hg_cont : ContinuousAt g 0 :=
    continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
      (ContinuousAt.div continuousAt_id (by fun_prop) (by norm_num)))
  have hg_lim : Tendsto (g ∘ ottAntonsenBeta β) atBot (nhds 0) := by
    rw [show (0 : ℝ) = g 0 by simp [g]]
    exact hg_cont.tendsto.comp (tendsto_ottAntonsenBeta_atBot hβ)
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_) hg_lim)
  have hbt := ottAntonsenBeta_mem_Ico hβ t
  have habs : |ottAntonsenBeta β t| < 1 := by rw [abs_of_nonneg hbt.1]; exact hbt.2
  have hg_nn : 0 ≤ g (ottAntonsenBeta β t) := by
    dsimp [g]
    exact mul_nonneg two_pos.le (Real.arctan_nonneg.mpr (div_nonneg hbt.1 (sub_pos.mpr hbt.2).le))
  dsimp only [Function.comp_apply]
  rw [ContinuousMap.dist_le hg_nn]
  intro ξ
  rw [Real.dist_eq, continuumOAManifoldMap_apply, incoherentTwistedStateMap_apply,
    continuumOAManifoldElem_sub_incoherent habs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have hph := abs_ottAntonsenPhaseTerm_le habs
    (continuumOAManifoldElem q α (ottAntonsenBeta β t) ξ + α)
  rw [abs_of_nonneg hbt.1] at hph
  exact mul_le_mul_of_nonneg_left hph two_pos.le

/-- Genuine 2-dimensional parameterization: `(α, β) ↦ continuumOAManifoldMap q α β` is injective
on $[-\pi, \pi) \times (0, 1)$ in $C([0, 1], \mathbb{R})$. -/
theorem continuumOAManifoldMap_injOn (q : ℝ) :
    Set.InjOn (fun p : ℝ × ℝ ↦ continuumOAManifoldMap q p.1 p.2)
      (Set.Ico (-Real.pi) Real.pi ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rintro ⟨α₁, β₁⟩ ⟨hα₁, hβ₁⟩ ⟨α₂, β₂⟩ ⟨hα₂, hβ₂⟩ heq
  have habs₁ : |β₁| < 1 := by rw [abs_of_pos hβ₁.1]; exact hβ₁.2
  have habs₂ : |β₂| < 1 := by rw [abs_of_pos hβ₂.1]; exact hβ₂.2
  have hpt : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      continuumOAManifoldElem q α₁ β₁ ξ = continuumOAManifoldElem q α₂ β₂ ξ := fun ξ hξ ↦ by
    simpa [continuumOAManifoldMap_apply] using ContinuousMap.congr_fun heq ⟨ξ, hξ⟩
  have hsin_Icc : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      β₁ * Real.sin (α₁ + continuumOAManifoldElem q α₁ β₁ ξ) =
        β₂ * Real.sin (α₂ + continuumOAManifoldElem q α₁ β₁ ξ) := by
    intro ξ hξ
    have hint : (∫ z in (0 : ℝ)..1,
        Real.sin (continuumOAManifoldElem q α₁ β₁ z - continuumOAManifoldElem q α₁ β₁ ξ)) =
        ∫ z in (0 : ℝ)..1,
          Real.sin (continuumOAManifoldElem q α₂ β₂ z - continuumOAManifoldElem q α₂ β₂ ξ) := by
      rw [hpt ξ hξ]
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le zero_le_one] at hz
      rw [hpt z hz]
    rw [integral_sin_continuumOAManifoldElem_sub habs₁,
      integral_sin_continuumOAManifoldElem_sub habs₂, ← hpt ξ hξ] at hint
    linarith
  have hsin_all : ∀ θ : ℝ, β₁ * Real.sin (α₁ + θ) = β₂ * Real.sin (α₂ + θ) := fun θ ↦ by
    obtain ⟨ξ, hξ_mem, k, hξ⟩ :=
      exists_mem_Icc_alpha_add_continuumOAManifoldElem habs₁ q α₁ (α₁ + θ)
    have hξ' : continuumOAManifoldElem q α₁ β₁ ξ = θ + (k : ℝ) * (2 * Real.pi) := by linarith
    have hsin := hsin_Icc ξ hξ_mem
    rw [hξ', show α₁ + (θ + (k : ℝ) * (2 * Real.pi)) = (α₁ + θ) + (k : ℝ) * (2 * Real.pi) by ring,
      show α₂ + (θ + (k : ℝ) * (2 * Real.pi)) = (α₂ + θ) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_periodic.int_mul, Real.sin_periodic.int_mul] at hsin
    exact hsin
  have hsin0 := hsin_all (-α₁)
  rw [add_neg_cancel, Real.sin_zero, mul_zero, show α₂ + -α₁ = α₂ - α₁ by ring] at hsin0
  have hsin_diff : Real.sin (α₂ - α₁) = 0 :=
    (mul_eq_zero.mp hsin0.symm).resolve_left hβ₂.1.ne'
  have hcos_eq : β₁ = β₂ * Real.cos (α₂ - α₁) := by
    have h := hsin_all (Real.pi / 2 - α₁)
    rw [show α₁ + (Real.pi / 2 - α₁) = Real.pi / 2 by ring,
      show α₂ + (Real.pi / 2 - α₁) = (α₂ - α₁) + Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one, Real.sin_add_pi_div_two] at h
    exact h
  have hcos_sq : Real.cos (α₂ - α₁) ^ 2 = 1 := by
    have hcs := Real.cos_sq_add_sin_sq (α₂ - α₁); rw [hsin_diff] at hcs; linarith
  have hcos_one : Real.cos (α₂ - α₁) = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (Real.cos (α₂ - α₁)) 1 (by linarith) with h1 | h1
    · exact h1
    · exfalso; rw [h1] at hcos_eq; linarith [hβ₁.1, hβ₂.1]
  have hβ_eq : β₁ = β₂ := by rw [hcos_one, mul_one] at hcos_eq; exact hcos_eq
  have hα_sub := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hα₁.2, hα₂.1])
    (by linarith [hα₁.1, hα₂.2])).mp hcos_one
  exact Prod.ext (by linarith) hβ_eq

/-! ### Non-global-attractor property and forward-time synchronous asymptotics -/

/-- For every $q \in \mathbb{R}$, the antipodal incoherent twisted state
`incoherentTwistedStateMap (q + Real.pi)` (which represents a distinct equilibrium modulo $2\pi$) is
a fixed point of `kuramotoContinuumFlow` lying strictly outside the uniform closure of
`continuumOAManifoldSet q`. Consequently, `continuumOAManifoldSet q` cannot be a global
attractor. -/
theorem not_globalAttractor_continuumOAManifoldSet (q : ℝ) :
    (∀ t : ℝ,
        kuramotoContinuumFlow t (incoherentTwistedStateMap (q + Real.pi)) =
          incoherentTwistedStateMap (q + Real.pi)) ∧
      incoherentTwistedStateMap (q + Real.pi) ∉ closure (continuumOAManifoldSet q) ∧
      ((q + Real.pi : ℝ) : AddCircle (2 * Real.pi)) ≠ (q : AddCircle (2 * Real.pi)) := by
  refine ⟨fun t ↦ kuramotoContinuumFlow_incoherentTwistedStateMap (q + Real.pi) t, ?_, ?_⟩
  · intro hmem
    obtain ⟨Θ, hΘ_mem, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / 4 : ℝ) (by norm_num)
    rw [dist_comm] at hdist
    obtain ⟨β, hβ, α, -, rfl⟩ := hΘ_mem
    have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
    have hd0 : |continuumOAManifoldElem q α β 0 - (q + Real.pi)| < 1 / 4 := by
      have h := (ContinuousMap.dist_apply_le_dist ⟨0, left_mem_Icc.mpr zero_le_one⟩).trans_lt hdist
      simpa [Real.dist_eq, incoherentTwistedState_def] using h
    have hd1 : |continuumOAManifoldElem q α β (1 / 2) - (q + 2 * Real.pi)| < 1 / 4 := by
      have h := (ContinuousMap.dist_apply_le_dist ⟨1 / 2, by norm_num, by norm_num⟩).trans_lt hdist
      simp only [Real.dist_eq, continuumOAManifoldMap_apply, incoherentTwistedStateMap_apply,
        incoherentTwistedState_def] at h
      rwa [show 2 * Real.pi * (1 / 2 : ℝ) + (q + Real.pi) = q + 2 * Real.pi by ring] at h
    let x₀ := continuumOAManifoldElem q α β 0; let x₁ := continuumOAManifoldElem q α β (1 / 2)
    let ψ₀ := x₀ + α; let ψ₁ := x₁ + α
    have hx₀_eq := continuumOAManifoldElem_sub_incoherent habs q α 0
    have hx₁_eq := continuumOAManifoldElem_sub_incoherent habs q α (1 / 2)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [incoherentTwistedState_zero_xi] at hx₀_eq
    rw [show incoherentTwistedState q (1 / 2) = q + Real.pi by
      rw [incoherentTwistedState_def]; ring] at hx₁_eq
    have hph₀ : ottAntonsenPhaseTerm β ψ₀ < -(Real.pi / 4) := by
      linarith [(abs_lt.mp hd0).1, show x₀ - q = -2 * ottAntonsenPhaseTerm β ψ₀ from hx₀_eq]
    have hph₁ : ottAntonsenPhaseTerm β ψ₁ < -(Real.pi / 4) := by
      linarith [(abs_lt.mp hd1).1,
        show x₁ - (q + Real.pi) = -2 * ottAntonsenPhaseTerm β ψ₁ from hx₁_eq]
    have hratio : ∀ ψ : ℝ, ottAntonsenPhaseTerm β ψ < -(Real.pi / 4) →
        1 < β * (Real.cos ψ - Real.sin ψ) := fun ψ hlt ↦ by
      rw [ottAntonsenPhaseTerm_def, ← Real.arctan_one, ← Real.arctan_neg,
        Real.arctan_lt_arctan_iff] at hlt
      have hden : 0 < 1 - β * Real.cos ψ := by
        have hle : β * Real.cos ψ ≤ |β| := (le_abs_self _).trans
          (by simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one ψ))
        linarith
      rw [div_lt_iff₀ hden] at hlt; linarith
    let δ : ℝ := (ψ₁ - ψ₀) - Real.pi
    have hδ : |δ| < 1 / 2 := by
      rw [show δ = (x₁ - (q + 2 * Real.pi)) - (x₀ - (q + Real.pi)) by dsimp [δ, ψ₀, ψ₁]; ring]
      exact (abs_sub _ _).trans_lt (by linarith [abs_lt.mp hd1, abs_lt.mp hd0])
    have hψ₁_eq : ψ₁ = (ψ₀ + δ) + Real.pi := by dsimp [δ]; ring
    have hcos_bnd : |Real.cos ψ₀ + Real.cos ψ₁| < 1 / 2 := by
      rw [hψ₁_eq, Real.cos_add_pi, ← sub_eq_add_neg]
      exact (Real.abs_cos_sub_cos_le _ _).trans_lt
        (by simpa [show ψ₀ - (ψ₀ + δ) = -δ by ring] using hδ)
    have hsin_bnd : |Real.sin ψ₀ + Real.sin ψ₁| < 1 / 2 := by
      rw [hψ₁_eq, Real.sin_add_pi, ← sub_eq_add_neg]
      exact (Real.abs_sin_sub_sin_le _ _).trans_lt
        (by simpa [show ψ₀ - (ψ₀ + δ) = -δ by ring] using hδ)
    have hdiff_bnd : |(Real.cos ψ₀ + Real.cos ψ₁) - (Real.sin ψ₀ + Real.sin ψ₁)| < 1 :=
      (abs_sub _ _).trans_lt (by linarith)
    have hupper : β * ((Real.cos ψ₀ + Real.cos ψ₁) - (Real.sin ψ₀ + Real.sin ψ₁)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hβ.1).trans
        ((mul_le_mul hβ.2.le hdiff_bnd.le (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    linarith [hratio ψ₀ hph₀, hratio ψ₁ hph₁]
  · intro heq
    have hpi0 : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      simpa [AddCircle.coe_add] using congrArg (· - (q : AddCircle (2 * Real.pi))) heq
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hpi0
    rw [zsmul_eq_mul] at hn
    have h2n : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := by
      push_cast
      have hdiv := congrArg (· / Real.pi) hn
      rw [div_self Real.pi_pos.ne'] at hdiv
      calc 2 * (n : ℝ) = (n : ℝ) * (2 * Real.pi) / Real.pi := by field_simp [Real.pi_pos.ne']
        _ = 1 := hdiv
    have hZ : 2 * n = 1 := Int.cast_injective h2n
    omega

/-- Forward-time connecting-orbit asymptotics: for every $q, \alpha \in \mathbb{R}$,
$\beta_0 \in (0, 1)$, and non-antipodal label $\xi$ satisfying
$\xi + q/(2\pi) + \alpha/(2\pi) - 1/2 \notin \mathbb{Z}$, the circle projection of
`continuumOAManifoldElem q α (ottAntonsenBeta β₀ t) ξ` converges as $t \to +\infty$ to the
synchronous state $(-\alpha + 2\pi) \in \mathbb{R}/2\pi\mathbb{Z}$. -/
theorem tendsto_continuumOAManifoldElem_atTop_addCircle (q α : ℝ) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Set.Ioo 0 1) {ξ : ℝ}
    (hξ : ∀ k : ℤ, ξ + q / (2 * Real.pi) + α / (2 * Real.pi) - 1 / 2 ≠ (k : ℝ)) :
    Tendsto
      (fun t ↦ ((continuumOAManifoldElem q α (ottAntonsenBeta β₀ t) ξ : ℝ) :
        AddCircle (2 * Real.pi)))
      atTop (nhds ((-α + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi))) := by
  let u : ℝ := ξ + q / (2 * Real.pi); let v : ℝ := u + α / (2 * Real.pi)
  let k : ℤ := ⌊v + 1 / 2⌋
  have hle : (k : ℝ) ≤ v + 1 / 2 := Int.floor_le _
  have hlt : v + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hne : v ≠ (k : ℝ) - 1 / 2 := fun heq ↦
    hξ (k - 1) (by dsimp [v, u] at heq; push_cast; linarith)
  have hgt : (k : ℝ) - 1 / 2 < v := lt_of_le_of_ne (by linarith) hne.symm
  let w : ℝ := Real.pi * (v - (k : ℝ))
  have hw_mem : w ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [w]; nlinarith [Real.pi_pos], by dsimp [w]; nlinarith [Real.pi_pos]⟩
  have hrep : ∀ t : ℝ, continuumOAManifoldElem q α (ottAntonsenBeta β₀ t) ξ =
      -α + 2 * (k : ℝ) * Real.pi +
        2 * Real.arctan (((1 - ottAntonsenBeta β₀ t) / (1 + ottAntonsenBeta β₀ t)) *
          Real.tan w) := by
    intro t
    let b : ℝ := ottAntonsenBeta β₀ t
    have hb_mem := ottAntonsenBeta_mem_Ico ⟨hβ₀.1.le, hβ₀.2⟩ t
    have habs : |b| < 1 := by rw [abs_of_pos (ottAntonsenBeta_pos hβ₀ t)]; exact hb_mem.2
    let Θ := continuumOAManifoldElem q α b ξ; let ψ := Θ + α - 2 * (k : ℝ) * Real.pi
    have hcdf := ottAntonsenCdf_ottAntonsenInvCdf habs α
      (ξ + ottAntonsenShift α b + q / (2 * Real.pi))
    change ottAntonsenCdf α b Θ = ξ + ottAntonsenShift α b + q / (2 * Real.pi) at hcdf
    rw [ottAntonsenCdf_def, ottAntonsenShift_def] at hcdf
    have hper : ottAntonsenPhaseTerm b (Θ + α) = ottAntonsenPhaseTerm b ψ := by
      rw [show Θ + α = ψ + (k : ℝ) * (2 * Real.pi) by dsimp [ψ]; ring]
      exact (ottAntonsenPhaseTerm_periodic b).int_mul k ψ
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsum_w : ψ / 2 + ottAntonsenPhaseTerm b ψ = w := by
      have hmul := congrArg (Real.pi * ·) hcdf
      have h1 : Θ / 2 + ottAntonsenPhaseTerm b ψ = Real.pi * ξ + q / 2 := by
        rw [← hper]
        calc Θ / 2 + ottAntonsenPhaseTerm b (Θ + α)
            = Real.pi * (Θ / (2 * Real.pi) +
                Real.pi⁻¹ * (ottAntonsenPhaseTerm b (Θ + α) - ottAntonsenPhaseTerm b α)) -
              Real.pi * (-Real.pi⁻¹ * ottAntonsenPhaseTerm b α) := by field_simp; ring
          _ = Real.pi * (ξ + -Real.pi⁻¹ * ottAntonsenPhaseTerm b α + q / (2 * Real.pi)) -
              Real.pi * (-Real.pi⁻¹ * ottAntonsenPhaseTerm b α) := by rw [hmul]
          _ = Real.pi * ξ + q / 2 := by field_simp; ring
      dsimp [ψ, w, v, u]; field_simp; linarith
    have hcdf0 : ottAntonsenCdf 0 b ψ = w / Real.pi := by
      rw [ottAntonsenCdf_def, add_zero, ottAntonsenPhaseTerm_zero_right, sub_zero]
      field_simp; linarith
    have hcdf_neg : ottAntonsenCdf 0 b (-Real.pi) = -(1 / 2 : ℝ) := by
      have hper_neg : ottAntonsenPhaseTerm b (-Real.pi) = 0 := by
        rw [show -Real.pi = Real.pi + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by
          simp only [Int.cast_neg, Int.cast_one]; ring,
          (ottAntonsenPhaseTerm_periodic b).int_mul, ottAntonsenPhaseTerm_pi]
      rw [ottAntonsenCdf_def, add_zero, ottAntonsenPhaseTerm_zero_right, hper_neg, sub_zero,
        mul_zero, add_zero]; field_simp
    have hcdf_pos : ottAntonsenCdf 0 b Real.pi = 1 / 2 := by
      rw [ottAntonsenCdf_def, add_zero, ottAntonsenPhaseTerm_zero_right, sub_zero,
        ottAntonsenPhaseTerm_pi, mul_zero, add_zero]; field_simp
    have hmono := strictMono_ottAntonsenCdf 0 habs
    have hψ_mem : ψ ∈ Set.Ioo (-Real.pi) Real.pi := by
      have hw1 : -(1 / 2 : ℝ) < w / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; linarith [hw_mem.1]
      have hw2 : w / Real.pi < 1 / 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith [hw_mem.2]
      refine ⟨?_, ?_⟩
      · by_contra hle'; linarith [hmono.monotone (not_lt.mp hle'), hcdf_neg, hcdf0, hw1]
      · by_contra hle'; linarith [hmono.monotone (not_lt.mp hle'), hcdf_pos, hcdf0, hw2]
    have hhalf := ottAntonsenPhaseTerm_half_angle habs hψ_mem
    rw [hsum_w] at hhalf
    have htan := congrArg Real.tan hhalf.symm
    rw [Real.tan_arctan] at htan
    have h1b : (0 : ℝ) < 1 - b := sub_pos.mpr hb_mem.2
    have h1pb : (0 : ℝ) < 1 + b := by linarith [hb_mem.1]
    have htan_ψ : Real.tan (ψ / 2) = ((1 - b) / (1 + b)) * Real.tan w := by
      have hm := congrArg (fun z ↦ (1 - b) * z) htan
      have hm' : (1 + b) * Real.tan (ψ / 2) = (1 - b) * Real.tan w := by
        calc (1 + b) * Real.tan (ψ / 2)
            = (1 - b) * (((1 + b) / (1 - b)) * Real.tan (ψ / 2)) := by field_simp [h1b.ne']
          _ = (1 - b) * Real.tan w := hm
      field_simp [h1b.ne', h1pb.ne']; linarith
    have harctan := Real.arctan_eq_of_tan_eq htan_ψ ⟨by linarith [hψ_mem.1], by linarith [hψ_mem.2]⟩
    change Θ = -α + 2 * (k : ℝ) * Real.pi + 2 * Real.arctan (((1 - b) / (1 + b)) * Real.tan w)
    have hψ_def : Θ = -α + 2 * (k : ℝ) * Real.pi + ψ := by dsimp [ψ]; ring
    linarith
  simp_rw [hrep]
  have hlim_ratio : Tendsto
      (fun t ↦ ((1 - ottAntonsenBeta β₀ t) / (1 + ottAntonsenBeta β₀ t)) * Real.tan w)
      atTop (nhds 0) := by
    have hb := tendsto_ottAntonsenBeta_atTop hβ₀
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hb).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hb) (by norm_num)).mul_const (Real.tan w)
  have hlim_real : Tendsto
      (fun t ↦ -α + 2 * (k : ℝ) * Real.pi +
        2 * Real.arctan (((1 - ottAntonsenBeta β₀ t) / (1 + ottAntonsenBeta β₀ t)) * Real.tan w))
      atTop (nhds (-α + 2 * (k : ℝ) * Real.pi)) := by
    simpa using tendsto_const_nhds.add
      ((Real.continuous_arctan.continuousAt.tendsto.comp hlim_ratio).const_mul 2)
  have hlim_circle : Tendsto
      (fun t ↦ ((-α + 2 * (k : ℝ) * Real.pi +
        2 * Real.arctan (((1 - ottAntonsenBeta β₀ t) / (1 + ottAntonsenBeta β₀ t)) * Real.tan w) :
          ℝ) : AddCircle (2 * Real.pi)))
      atTop (nhds ((-α + 2 * (k : ℝ) * Real.pi : ℝ) : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).continuousAt.tendsto.comp hlim_real
  have htarget : ((-α + 2 * (k : ℝ) * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      ((-α + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_period, add_zero,
      show 2 * (k : ℝ) * Real.pi = k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rwa [htarget] at hlim_circle

end Papers.arxiv_2511_03833

end
