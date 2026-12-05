module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Beri, John Palastro, Qian Qian, Kyle
   Miller, Brandon Russell, Alexander Thomas, "Photon Phase-Space Dynamics in a Plasma Wakefield
   Accelerator", arXiv:2512.08295 (v1), https://arxiv.org/abs/2512.08295v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08295.KineticTheory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linearized Photon Phase-Space Trajectories in a Plasma Wakefield

Formalizes Section 2.2.1 of Beri et al., "Photon Phase-Space Dynamics in a Plasma Wakefield
Accelerator" (`arXiv:2512.08295v1`), including the Jacobian linearization of the comoving ray
equations about `(ξ_δ, k_δ)`, reparameterization by the central wave number `k_δ` and
logarithmic shift `θ = ln(k_δ / k_{δ0})`, exact closed-form damped oscillatory trajectories,
the unit-determinant linear characteristic flow equivalence on `ℝ × ℝ`, and asymptotic attractor
stability in `(Δξ, Δk / k_δ)` phase space.

## Main declarations

- `Papers.arxiv_2512_08295.logShift`: Logarithmic frequency shift `θ(k_δ) = ln(k_δ / k_{δ0})`.
- `Papers.arxiv_2512_08295.IsLinearizedWakeRayZGeneral` / `IsLinearizedWakeRayZ`: Linearized
  comoving ray equations in `z` ( + ).
- `Papers.arxiv_2512_08295.IsLinearizedWakeRayKDelta` / `IsLinearizedWakeRayTheta`:
  Reparameterized ODEs in `k_δ` and `θ`.
- `Papers.arxiv_2512_08295.phaseOffset` / `amplitudeSq` / `initialPhase` / `oscillationPhase`:
  Phase offset `ψ = arctan(3 / √7)`, invariant `R^2`, initial phase `φ`, and `Θ(k_δ)`.
- `Papers.arxiv_2512_08295.linDeltaXi` / `linDeltaK`: Exact closed-form linearized
  trajectories `Δξ(k_δ)` and `Δk(k_δ)`.
- `Papers.arxiv_2512_08295.linFlowMap` / `linInvFlowMap` / `linFlowLinearEquiv`: Forward and
  backward linearized characteristic maps on `ℝ × ℝ`, mutually inverse and measure-preserving
  with unit determinant.
- `Papers.arxiv_2512_08295.tendsto_linDeltaXi_atTop` /
  `tendsto_linDeltaK_div_atTop`: Attractor stability `lim_{k_δ → ∞} Δξ = 0` and
  `lim_{k_δ → ∞} Δk / k_δ = 0`.

## Source correspondence

- `IsLinearizedWakeRayZGeneral`, `linearizedWakeRayZ_of_comoving`, `IsLinearizedWakeRayZ`,
  `linWakeRayZ_to_kdelta_consistent`, `linWakeRayZ_to_kdelta_of_phasematching`,
  `linWakeRayZ_phasematching_counterexample`:
  Section 2.2.1.
- `logShift`, `IsLinearizedWakeRayTheta`, `linWakeRay_kdelta_iff_theta`:
  Section 2.2.1.
- `phaseOffset`, `sin_phaseOffset`, `cos_phaseOffset`, `amplitudeSq`, `initialPhase`,
  `linDeltaXi`, `linDeltaK`, `hasDerivAt_linDeltaXi_kdelta`, `hasDerivAt_linDeltaK_kdelta`:
  Section 2.2.1.
- `linFlowMap`, `linInvFlowMap`, `linFlowLinearEquiv`, `linFlowMap_measurePreserving`,
  `linFlowMap_jacobian_det`, `tendsto_linDeltaXi_atTop`, `tendsto_linDeltaK_div_atTop`:
  Section 2.2.1 (phase-space stability and area-preserving characteristic flow).

## Formalization Notes

- As printed, Eq. `(11b)` uses `dk_δ / dz = A_d n_δ^{3/2} / (2 k_δ)`,
  whereas Eqs. `(12)`–`(13)` and the surrounding prose
  state that both `d(Δξ)/dz, d(Δk)/dz` and `dk_δ / dz` are proportional to `n_δ^1`. For
  `n_δ ≠ 1`, dividing Eqs. `(12)`–`(13)` by Eq. `(11b)` leaves an extra factor `n_δ^{-1/2}` and
  does not yield Eq. `(14)` (`linWakeRayZ_phasematching_counterexample`). Under the consistent
  rate `dk_δ / dz = A_d n_δ / (2 k_δ)` (which agrees with Eq. `(10b)` and Eq. `(13)`), Eqs.
  `(12)`–`(13)` transform identically to Eq. `(14)` (`linWakeRayZ_to_kdelta_consistent`).
-/

namespace Papers.arxiv_2512_08295

public section

/-! ### Logarithmic Wavenumber Shift and Linearized ODEs -/

/-- Logarithmic central wavenumber shift `θ(k_δ) = ln(k_δ / k_{δ0})`. -/
noncomputable def logShift (kδ0 kδ : ℝ) : ℝ :=
  Real.log (kδ / kδ0)

/-- Definitional expansion of `logShift`. -/
theorem logShift_def (kδ0 kδ : ℝ) :
    logShift kδ0 kδ = Real.log (kδ / kδ0) := by rfl

@[simp]
theorem logShift_self {kδ0 : ℝ} (hk0 : kδ0 ≠ 0) :
    logShift kδ0 kδ0 = 0 := by
  rw [logShift_def, div_self hk0, Real.log_one]

/-- Derivative `dθ / dk_δ = 1 / k_δ` for `k_{δ0} > 0` and `k_δ > 0`. -/
theorem hasDerivAt_logShift {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ) :
    HasDerivAt (logShift kδ0) (1 / kδ) kδ := by
  have hfun : logShift kδ0 = fun x ↦ Real.log (x / kδ0) := by
    ext x; exact logShift_def kδ0 x
  rw [hfun]
  have hdiv : HasDerivAt (fun x ↦ x / kδ0) (1 / kδ0) kδ := by
    convert (hasDerivAt_id kδ).mul_const kδ0⁻¹ using 1
    · ext x; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hlog := hdiv.log (div_pos hk hk0).ne'
  convert hlog using 1
  field_simp [hk0.ne', hk.ne']

/-- General linearized comoving ray equations  on domain `s ⊆ ℝ` around
`(ξ_δ, k_δ)` for wakefield density `n_δ(z)` and derivatives `dn_dξ(z) = ∂_ξ n|_{ξ_δ}`,
`d2n_dξ2(z) = ∂_ξ^2 n|_{ξ_δ}`. -/
def IsLinearizedWakeRayZGeneral (s : Set ℝ) (nδ dn_dξ d2n_dξ2 kδ Δξ Δk : ℝ → ℝ) : Prop :=
  ∀ z ∈ s,
    HasDerivAt Δξ
      (-(1 / (2 * kδ z ^ 2)) * dn_dξ z * Δξ z + (nδ z / kδ z ^ 3) * Δk z) z ∧
    HasDerivAt Δk
      (-(1 / (2 * kδ z)) * d2n_dξ2 z * Δξ z + (1 / (2 * kδ z ^ 2)) * dn_dξ z * Δk z) z

/-- Jacobian linearization of the comoving ray vector field `(-n(ξ)/(2k^2), -∂_ξ n(ξ)/(2k))`
at `(ξ_δ, k_δ)` yields the exact coefficients of . -/
theorem linearizedWakeRayZ_of_comoving
    {n dn_dξ d2n_dξ2 : ℝ → ℝ} {ξδ kδ : ℝ} (hk : kδ ≠ 0)
    (hn : HasDerivAt n (dn_dξ ξδ) ξδ)
    (hdn : HasDerivAt dn_dξ (d2n_dξ2 ξδ) ξδ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-n p.1 / (2 * p.2 ^ 2), -dn_dξ p.1 / (2 * p.2))
    let DF : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ContinuousLinearMap.prod
        ((-(1 / (2 * kδ ^ 2)) * dn_dξ ξδ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (n ξδ / kδ ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-(1 / (2 * kδ)) * d2n_dξ2 ξδ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / (2 * kδ ^ 2)) * dn_dξ ξδ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt F DF (ξδ, kδ) := by
  intro F DF
  have hξ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (ξδ, kδ) :=
    hasFDerivAt_fst
  have hk_f : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (ξδ, kδ) :=
    hasFDerivAt_snd
  have hn_p : HasFDerivAt (fun p : ℝ × ℝ ↦ -n p.1)
      ((-dn_dξ ξδ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ξδ, kδ) := by
    convert (hn.comp_hasFDerivAt (ξδ, kδ) hξ).neg using 1
    · rfl
    · ext <;> simp
  have hdn_p : HasFDerivAt (fun p : ℝ × ℝ ↦ -dn_dξ p.1)
      ((-d2n_dξ2 ξδ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ξδ, kδ) := by
    convert (hdn.comp_hasFDerivAt (ξδ, kδ) hξ).neg using 1
    · rfl
    · ext <;> simp
  have hinv2k2_d : HasDerivAt (fun x : ℝ ↦ (2 * x ^ 2)⁻¹)
      (-(4 * kδ) / (2 * kδ ^ 2) ^ 2) kδ := by
    have hpow : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * kδ) kδ := by
      convert ((hasDerivAt_pow 2 kδ).const_mul 2) using 1; ring
    exact hpow.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hk))
  have hinv2k2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (2 * p.2 ^ 2)⁻¹)
      ((-(4 * kδ) / (2 * kδ ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξδ, kδ) := by
    convert hinv2k2_d.comp_hasFDerivAt (ξδ, kδ) hk_f using 1
    rfl
  have hinv2k_d : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹) (-(2 : ℝ) / (2 * kδ) ^ 2) kδ := by
    have hmul2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 kδ := by
      simpa using (hasDerivAt_id kδ).const_mul (2 : ℝ)
    exact hmul2.inv (mul_ne_zero two_ne_zero hk)
  have hinv2k : HasFDerivAt (fun p : ℝ × ℝ ↦ (2 * p.2)⁻¹)
      ((-(2 : ℝ) / (2 * kδ) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξδ, kδ) := by
    convert hinv2k_d.comp_hasFDerivAt (ξδ, kδ) hk_f using 1
    rfl
  have hF1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -n p.1 / (2 * p.2 ^ 2))
      ((-(1 / (2 * kδ ^ 2)) * dn_dξ ξδ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (n ξδ / kδ ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξδ, kδ) := by
    have hfun : (fun p : ℝ × ℝ ↦ -n p.1 / (2 * p.2 ^ 2)) =
        fun p : ℝ × ℝ ↦ (-n p.1) * (2 * p.2 ^ 2)⁻¹ := by
      ext p; ring
    rw [hfun]
    have hmul := hn_p.mul hinv2k2
    convert hmul using 1
    ext
    · simp
    · simp
      field_simp [hk]
      ring
  have hF2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -dn_dξ p.1 / (2 * p.2))
      ((-(1 / (2 * kδ)) * d2n_dξ2 ξδ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / (2 * kδ ^ 2)) * dn_dξ ξδ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξδ, kδ) := by
    have hfun : (fun p : ℝ × ℝ ↦ -dn_dξ p.1 / (2 * p.2)) =
        fun p : ℝ × ℝ ↦ (-dn_dξ p.1) * (2 * p.2)⁻¹ := by
      ext p; ring
    rw [hfun]
    have hmul := hdn_p.mul hinv2k
    convert hmul using 1
    ext
    · simp
    · simp
      field_simp [hk]
  exact hF1.prodMk hF2

/-- Linearized ray equations in longitudinal driver coordinate `z` on domain `s ⊆ ℝ`
( combined with the wakefield derivatives :
`∂n/∂ξ = -A_d n_δ` and `∂^2 n/∂ξ^2 = 2 A_d^2 n_δ`). -/
def IsLinearizedWakeRayZ (s : Set ℝ) (Ad : ℝ) (kδ nδ Δξ Δk : ℝ → ℝ) : Prop :=
  IsLinearizedWakeRayZGeneral s nδ (fun z ↦ -Ad * nδ z) (fun z ↦ 2 * Ad ^ 2 * nδ z) kδ Δξ Δk

/-- Reparameterizing `IsLinearizedWakeRayZ` ( + ) by `k_δ(z)`
under the consistent rate `dk_δ / dz = A_d n_δ / (2 k_δ)` eliminates `n_δ(z)` and yields the
exact `k_δ`-system . -/
theorem linWakeRayZ_to_kdelta_consistent {s : Set ℝ} {Ad z : ℝ} (hz : z ∈ s) (hAd : Ad ≠ 0)
    {kδ nδ Δξz Δkz Δξk Δkk : ℝ → ℝ}
    (hkδ : 0 < kδ z) (hnδ : 0 < nδ z)
    (hcompξ : ∀ u, Δξz u = Δξk (kδ u))
    (hcompk : ∀ u, Δkz u = Δkk (kδ u))
    (hdk : HasDerivAt kδ (Ad * nδ z / (2 * kδ z)) z)
    (hrayZ : IsLinearizedWakeRayZ s Ad kδ nδ Δξz Δkz)
    (hdiffξ : DifferentiableAt ℝ Δξk (kδ z))
    (hdiffk : DifferentiableAt ℝ Δkk (kδ z)) :
    HasDerivAt Δξk ((1 / kδ z) * Δξk (kδ z) + (2 / (Ad * kδ z ^ 2)) * Δkk (kδ z)) (kδ z) ∧
    HasDerivAt Δkk (-2 * Ad * Δξk (kδ z) - (1 / kδ z) * Δkk (kδ z)) (kδ z) := by
  obtain ⟨hξz, hkz⟩ := hrayZ z hz
  have h1 : HasDerivAt (fun u ↦ Δξk (kδ u))
      (deriv Δξk (kδ z) * (Ad * nδ z / (2 * kδ z))) z :=
    hdiffξ.hasDerivAt.comp z hdk
  have h2 : HasDerivAt (fun u ↦ Δkk (kδ u))
      (deriv Δkk (kδ z) * (Ad * nδ z / (2 * kδ z))) z :=
    hdiffk.hasDerivAt.comp z hdk
  have hξz' : HasDerivAt (fun u ↦ Δξk (kδ u))
      (-(1 / (2 * kδ z ^ 2)) * (-Ad * nδ z) * Δξk (kδ z) +
        (nδ z / kδ z ^ 3) * Δkk (kδ z)) z := by
    convert hξz using 1
    · ext u; exact (hcompξ u).symm
    · rw [← hcompξ z, ← hcompk z]
  have hkz' : HasDerivAt (fun u ↦ Δkk (kδ u))
      (-(1 / (2 * kδ z)) * (2 * Ad ^ 2 * nδ z) * Δξk (kδ z) +
        (1 / (2 * kδ z ^ 2)) * (-Ad * nδ z) * Δkk (kδ z)) z := by
    convert hkz using 1
    · ext u; exact (hcompk u).symm
    · rw [← hcompξ z, ← hcompk z]
  have hrate_ne : Ad * nδ z / (2 * kδ z) ≠ 0 :=
    div_ne_zero (mul_ne_zero hAd hnδ.ne') (mul_ne_zero two_ne_zero hkδ.ne')
  have heqξ := h1.unique hξz'
  have heqk := h2.unique hkz'
  refine ⟨?_, ?_⟩
  · convert hdiffξ.hasDerivAt using 1
    apply mul_right_cancel₀ hrate_ne
    rw [heqξ]
    field_simp [hAd, hkδ.ne', hnδ.ne']
  · convert hdiffk.hasDerivAt using 1
    apply mul_right_cancel₀ hrate_ne
    rw [heqk]
    field_simp [hAd, hkδ.ne', hnδ.ne']
    ring

/-- Reparameterizing `IsLinearizedWakeRayZ` directly by `IsWakePhaseMatched` (with Eq. `(11b)`
`dk_δ / dz = A_d n_δ^{3/2} / (2 k_δ)`) leaves an extra factor `n_δ(z)^{-1/2}` on every
right-hand side term, reducing to Eq. `(14)` iff `n_δ(z) = 1`. -/
theorem linWakeRayZ_to_kdelta_of_phasematching {s : Set ℝ} {Ad z : ℝ} (hz : z ∈ s) (hAd : Ad ≠ 0)
    {ξ_of_n ξδ kδ nδ Δξz Δkz Δξk Δkk : ℝ → ℝ}
    (hkδ : 0 < kδ z) (hnδ : 0 < nδ z)
    (hcompξ : ∀ u, Δξz u = Δξk (kδ u))
    (hcompk : ∀ u, Δkz u = Δkk (kδ u))
    (hpm : IsWakePhaseMatched s Ad ξ_of_n ξδ kδ nδ)
    (hrayZ : IsLinearizedWakeRayZ s Ad kδ nδ Δξz Δkz)
    (hdiffξ : DifferentiableAt ℝ Δξk (kδ z))
    (hdiffk : DifferentiableAt ℝ Δkk (kδ z)) :
    HasDerivAt Δξk
      ((1 / Real.sqrt (nδ z)) *
        ((1 / kδ z) * Δξk (kδ z) + (2 / (Ad * kδ z ^ 2)) * Δkk (kδ z))) (kδ z) ∧
    HasDerivAt Δkk
      ((1 / Real.sqrt (nδ z)) *
        (-2 * Ad * Δξk (kδ z) - (1 / kδ z) * Δkk (kδ z))) (kδ z) := by
  rw [isWakePhaseMatched_iff] at hpm
  obtain ⟨_, _, _, _, _, hdk, _⟩ := hpm z hz
  obtain ⟨hξz, hkz⟩ := hrayZ z hz
  have h1 : HasDerivAt (fun u ↦ Δξk (kδ u))
      (deriv Δξk (kδ z) * (Ad * nδ z ^ ((3 : ℝ) / 2) / (2 * kδ z))) z :=
    hdiffξ.hasDerivAt.comp z hdk
  have h2 : HasDerivAt (fun u ↦ Δkk (kδ u))
      (deriv Δkk (kδ z) * (Ad * nδ z ^ ((3 : ℝ) / 2) / (2 * kδ z))) z :=
    hdiffk.hasDerivAt.comp z hdk
  have hξz' : HasDerivAt (fun u ↦ Δξk (kδ u))
      (-(1 / (2 * kδ z ^ 2)) * (-Ad * nδ z) * Δξk (kδ z) +
        (nδ z / kδ z ^ 3) * Δkk (kδ z)) z := by
    convert hξz using 1
    · ext u; exact (hcompξ u).symm
    · rw [← hcompξ z, ← hcompk z]
  have hkz' : HasDerivAt (fun u ↦ Δkk (kδ u))
      (-(1 / (2 * kδ z)) * (2 * Ad ^ 2 * nδ z) * Δξk (kδ z) +
        (1 / (2 * kδ z ^ 2)) * (-Ad * nδ z) * Δkk (kδ z)) z := by
    convert hkz using 1
    · ext u; exact (hcompk u).symm
    · rw [← hcompξ z, ← hcompk z]
  have hrpow : nδ z ^ ((3 : ℝ) / 2) = nδ z * Real.sqrt (nδ z) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hnδ, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt (nδ z) ≠ 0 := (Real.sqrt_pos.mpr hnδ).ne'
  have hrate_ne : Ad * nδ z ^ ((3 : ℝ) / 2) / (2 * kδ z) ≠ 0 :=
    div_ne_zero (mul_ne_zero hAd (Real.rpow_pos_of_pos hnδ _).ne')
      (mul_ne_zero two_ne_zero hkδ.ne')
  have heqξ := h1.unique hξz'
  have heqk := h2.unique hkz'
  refine ⟨?_, ?_⟩
  · convert hdiffξ.hasDerivAt using 1
    apply mul_right_cancel₀ hrate_ne
    rw [heqξ, hrpow]
    field_simp [hAd, hkδ.ne', hnδ.ne', hsqrt_ne]
  · convert hdiffk.hasDerivAt using 1
    apply mul_right_cancel₀ hrate_ne
    rw [heqk, hrpow]
    field_simp [hAd, hkδ.ne', hnδ.ne', hsqrt_ne]
    ring

/-- Erratum witness for the exponent discrepancy between Eq. `(11b)` (`dk_δ/dz = A_d n_δ^{3/2}/
(2k_δ)`) and Eqs. `(12)`–`(13)` (`dΔξ/dz, dΔk/dz ∝ n_δ`): on an open interval `s = (-ε, ε)`
around `z = 0` with `A_d = 24`, `k_δ(z) = e^{3z/2}`, `n_δ(z) = (1/4) e^{2z}`, and
`ξ_δ(z) = (1/8) e^{-z}`, both `IsWakePhaseMatched` and `IsLinearizedWakeRayZ` hold, yet at
`z = 0` (`k_δ(0) = 1`, `n_δ(0) = 1/4`, `Δξ(0) = 1`, `Δk(0) = 0`) the chain-rule derivative
`dΔξ/dk_δ` equals `2 ≠ 1`, disagreeing with Eq. `(14)`. -/
theorem linWakeRayZ_phasematching_counterexample :
    ∃ (s : Set ℝ) (Ad z : ℝ) (ξ_of_n ξδ kδ nδ Δξz Δkz Δξk Δkk : ℝ → ℝ),
      IsOpen s ∧ z ∈ s ∧ 0 < Ad ∧ 0 < kδ z ∧ 0 < nδ z ∧
      IsWakePhaseMatched s Ad ξ_of_n ξδ kδ nδ ∧
      IsLinearizedWakeRayZ s Ad kδ nδ Δξz Δkz ∧
      (∀ u ∈ s, Δξz u = Δξk (kδ u)) ∧
      (∀ u ∈ s, Δkz u = Δkk (kδ u)) ∧
      DifferentiableAt ℝ Δξk (kδ z) ∧
      deriv Δξk (kδ z) ≠
        (1 / kδ z) * Δξk (kδ z) + (2 / (Ad * kδ z ^ 2)) * Δkk (kδ z) := by
  let Ad : ℝ := 24
  let kδ : ℝ → ℝ := fun u ↦ Real.exp ((3 / 2 : ℝ) * u)
  let nδ : ℝ → ℝ := fun u ↦ (1 / 4 : ℝ) * Real.exp (2 * u)
  let ξδ : ℝ → ℝ := fun u ↦ (1 / 8 : ℝ) * Real.exp (-u)
  let ξ_of_n : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) / Real.sqrt x
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
    ((1 : ℝ),
      -(1 / (2 * kδ p.1 ^ 2)) * (-Ad * nδ p.1) * p.2.1 + (nδ p.1 / kδ p.1 ^ 3) * p.2.2,
      -(1 / (2 * kδ p.1)) * (2 * Ad ^ 2 * nδ p.1) * p.2.1 +
        (1 / (2 * kδ p.1 ^ 2)) * (-Ad * nδ p.1) * p.2.2)
  have hf_cd : ContDiff ℝ 1 f := by
    have hkδ_cd : ContDiff ℝ 1 kδ :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hnδ_cd : ContDiff ℝ 1 nδ :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ -(1 / (2 * kδ p.1 ^ 2)) * (-Ad * nδ p.1)) :=
      ((contDiff_const.div (contDiff_const.mul ((hkδ_cd.comp contDiff_fst).pow 2))
        fun p ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (Real.exp_pos _).ne')).neg).mul
        (contDiff_const.mul (hnδ_cd.comp contDiff_fst))
    have hc2 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ nδ p.1 / kδ p.1 ^ 3) :=
      (hnδ_cd.comp contDiff_fst).div ((hkδ_cd.comp contDiff_fst).pow 3)
        fun p ↦ pow_ne_zero 3 (Real.exp_pos _).ne'
    have hc3 : ContDiff ℝ 1
        (fun p : ℝ × ℝ × ℝ ↦ -(1 / (2 * kδ p.1)) * (2 * Ad ^ 2 * nδ p.1)) :=
      ((contDiff_const.div (contDiff_const.mul (hkδ_cd.comp contDiff_fst))
        fun p ↦ mul_ne_zero two_ne_zero (Real.exp_pos _).ne').neg).mul
        (contDiff_const.mul (hnδ_cd.comp contDiff_fst))
    have hc4 : ContDiff ℝ 1
        (fun p : ℝ × ℝ × ℝ ↦ (1 / (2 * kδ p.1 ^ 2)) * (-Ad * nδ p.1)) :=
      (contDiff_const.div (contDiff_const.mul ((hkδ_cd.comp contDiff_fst).pow 2))
        fun p ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (Real.exp_pos _).ne')).mul
        (contDiff_const.mul (hnδ_cd.comp contDiff_fst))
    have hx_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hy_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
      contDiff_snd.comp contDiff_snd
    exact contDiff_const.prodMk ((hc1.mul hx_cd |>.add (hc2.mul hy_cd)).prodMk
      (hc3.mul hx_cd |>.add (hc4.mul hy_cd)))
  have hcd0 : ContDiffAt ℝ 1 f ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := hf_cd.contDiffAt
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hcd0.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (0 : ℝ)
  have hα0_fst : (α 0).1 = 0 := congrArg (fun p ↦ p.1) hα0
  have hα0_1 : (α 0).2.1 = 1 := congrArg (fun p ↦ p.2.1) hα0
  have hα0_2 : (α 0).2.2 = 0 := congrArg (fun p ↦ p.2.2) hα0
  let s : Set ℝ := Set.Ioo (-ε) ε
  have hα_fst : ∀ u ∈ s, (α u).1 = u := by
    have hopen : IsOpen s := isOpen_Ioo
    have hconn : IsPreconnected s := isPreconnected_Ioo
    let g : ℝ → ℝ := fun u ↦ (α u).1 - u
    have hdg : ∀ u ∈ s, HasDerivAt g 0 u := by
      intro u hu
      have hu' : u ∈ Set.Ioo ((0 : ℝ) - ε) ((0 : ℝ) + ε) := by simpa [s] using hu
      have hd1 : HasDerivAt (fun t ↦ (α t).1) 1 u := by
        have h : HasDerivAt (fun t ↦ (α t).1)
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (f (α u))) u :=
          (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt u (hα u hu')
        exact h
      have hsub : HasDerivAt g (1 - 1) u := hd1.sub (hasDerivAt_id u)
      simpa only [sub_self] using hsub
    have hdiff_g : DifferentiableOn ℝ g s :=
      fun u hu ↦ (hdg u hu).differentiableAt.differentiableWithinAt
    have hderiv_g : s.EqOn (deriv g) 0 := fun u hu ↦ (hdg u hu).deriv
    have h0mem : (0 : ℝ) ∈ s := ⟨by linarith, hε⟩
    intro u hu
    have hconst := hopen.is_const_of_deriv_eq_zero hconn hdiff_g hderiv_g hu h0mem
    have hg0 : g 0 = 0 := by simp [g, hα0_fst]
    linarith [show g u = 0 from hconst.trans hg0]
  let Δξz : ℝ → ℝ := fun u ↦ (α u).2.1
  let Δkz : ℝ → ℝ := fun u ↦ (α u).2.2
  let Δξk : ℝ → ℝ := fun w ↦ Δξz ((2 / 3 : ℝ) * Real.log w)
  let Δkk : ℝ → ℝ := fun w ↦ Δkz ((2 / 3 : ℝ) * Real.log w)
  have h0mem : (0 : ℝ) ∈ s := ⟨by linarith, hε⟩
  have hpm : IsWakePhaseMatched s Ad ξ_of_n ξδ kδ nδ := by
    rw [isWakePhaseMatched_iff]
    intro u _
    have hn_pos : 0 < nδ u := mul_pos (by norm_num) (Real.exp_pos _)
    have hexp2u : Real.exp (2 * u) = Real.exp u ^ 2 := by
      rw [show (2 : ℝ) * u = u + u by ring, Real.exp_add]; ring
    have hexp3u : Real.exp (3 * u) = Real.exp u ^ 3 := by
      rw [show (3 : ℝ) * u = u + u + u by ring, Real.exp_add, Real.exp_add]; ring
    have hexp3u_half : Real.exp (3 * u) = Real.exp ((3 / 2 : ℝ) * u) ^ 2 := by
      rw [show (3 : ℝ) * u = (3 / 2 : ℝ) * u + (3 / 2 : ℝ) * u by ring, Real.exp_add]; ring
    have hn_sq : nδ u = ((1 / 2 : ℝ) * Real.exp u) ^ (2 : ℕ) := by
      dsimp [nδ]
      rw [hexp2u]
      ring
    have hsqrt_n : Real.sqrt (nδ u) = (1 / 2 : ℝ) * Real.exp u := by
      rw [hn_sq, Real.sqrt_sq (by positivity)]
    have hrpow_eq : ((1 / 4 : ℝ) * Real.exp (2 * u)) ^ (-((3 : ℝ) / 2)) =
        8 * (Real.exp u)⁻¹ ^ 3 := by
      have hbase : (1 / 4 : ℝ) * Real.exp (2 * u) = ((1 / 2 : ℝ) * Real.exp u) ^ (2 : ℕ) := by
        rw [hexp2u]; ring
      rw [hbase, ← Real.rpow_natCast ((1 / 2 : ℝ) * Real.exp u) 2,
        ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (-((3 : ℝ) / 2)) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, inv_pow]
      norm_num
    let dξ_dn : ℝ := -(1 / 32 : ℝ) * (nδ u) ^ (-((3 : ℝ) / 2))
    refine ⟨dξ_dn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne'
    · have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (nδ u))) (nδ u) :=
        Real.hasDerivAt_sqrt hn_pos.ne'
      have hinv_d : HasDerivAt (fun x : ℝ ↦ (1 / 16 : ℝ) / Real.sqrt x)
          (-(1 / 16 : ℝ) * (1 / (2 * Real.sqrt (nδ u))) / (Real.sqrt (nδ u)) ^ 2) (nδ u) := by
        have h1 := (hasDerivAt_const (nδ u) (1 / 16 : ℝ)).div hsqrt_d
          (Real.sqrt_pos.mpr hn_pos).ne'
        convert h1 using 1
        ring
      convert hinv_d using 1
      dsimp [dξ_dn, nδ]
      rw [show (1 / 4 : ℝ) * Real.exp (2 * u) = nδ u from rfl, hsqrt_n]
      dsimp [nδ]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      rw [hrpow_eq]
      field_simp [hexp_ne]
      ring
    · dsimp [ξδ, ξ_of_n]
      rw [hsqrt_n]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      rw [Real.exp_neg]
      field_simp [hexp_ne]
      ring
    · have hd : HasDerivAt ξδ (-(1 / 8 : ℝ) * Real.exp (-u)) u := by
        have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) u := (hasDerivAt_id u).neg
        convert ((Real.hasDerivAt_exp (-u)).comp u hneg).const_mul (1 / 8 : ℝ) using 1
        · ext t; dsimp [ξδ]
        · ring
      convert hd using 1
      dsimp [nδ, kδ]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      rw [Real.exp_neg, ← hexp3u_half, hexp2u, hexp3u]
      field_simp [hexp_ne]
      ring
    · have hd : HasDerivAt kδ ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * u)) u := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t) (3 / 2 : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (3 / 2 : ℝ)
        convert (Real.hasDerivAt_exp ((3 / 2 : ℝ) * u)).comp u hlin using 1
        · ext t; rfl
        · ring
      convert hd using 1
      have hrpow3 : nδ u ^ ((3 : ℝ) / 2) = (1 / 8 : ℝ) * Real.exp (3 * u) := by
        rw [hn_sq, ← Real.rpow_natCast ((1 / 2 : ℝ) * Real.exp u) 2,
          ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_pow, ← hexp3u]
        norm_num
      rw [hrpow3]
      dsimp [Ad, kδ]
      have hexp_ne : Real.exp ((3 / 2 : ℝ) * u) ≠ 0 := (Real.exp_pos _).ne'
      rw [hexp3u_half]
      field_simp [hexp_ne]
      ring
    · have hd : HasDerivAt nδ ((1 / 2 : ℝ) * Real.exp (2 * u)) u := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        convert ((Real.hasDerivAt_exp (2 * u)).comp u hlin).const_mul (1 / 4 : ℝ) using 1
        · ext t; dsimp [nδ]
        · ring
      convert hd using 1
      dsimp [dξ_dn, nδ, kδ]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      rw [hrpow_eq, ← hexp3u_half, hexp2u, hexp3u]
      field_simp [hexp_ne]
      ring
  have hrayZ : IsLinearizedWakeRayZ s Ad kδ nδ Δξz Δkz := by
    intro u hu
    have hu' : u ∈ Set.Ioo ((0 : ℝ) - ε) ((0 : ℝ) + ε) := by simpa [s] using hu
    have hαu := hα u hu'
    have hfst_u : (α u).1 = u := hα_fst u hu
    have hd1 : HasDerivAt Δξz
        ((ContinuousLinearMap.fst ℝ ℝ ℝ) ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (f (α u)))) u :=
      (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt u
        ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt u hαu)
    have hd2 : HasDerivAt Δkz
        ((ContinuousLinearMap.snd ℝ ℝ ℝ) ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (f (α u)))) u :=
      (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt u
        ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt u hαu)
    refine ⟨?_, ?_⟩
    · convert hd1 using 1
      dsimp [f, Δξz, Δkz]
      rw [hfst_u]
    · convert hd2 using 1
      dsimp [f, Δξz, Δkz]
      rw [hfst_u]
  have hcompξ : ∀ u ∈ s, Δξz u = Δξk (kδ u) := by
    intro u _
    dsimp only [Δξk, kδ]
    rw [Real.log_exp]
    have harg : (2 / 3 : ℝ) * ((3 / 2 : ℝ) * u) = u := by ring
    rw [harg]
  have hcompk : ∀ u ∈ s, Δkz u = Δkk (kδ u) := by
    intro u _
    dsimp only [Δkk, kδ]
    rw [Real.log_exp]
    have harg : (2 / 3 : ℝ) * ((3 / 2 : ℝ) * u) = u := by ring
    rw [harg]
  have hξz_0 : HasDerivAt Δξz 3 0 := by
    have h := (hrayZ 0 h0mem).1
    convert h using 1
    dsimp only [Δξz, Δkz, Ad, kδ, nδ]
    rw [hα0_1, hα0_2]
    norm_num
  have hlog_0 : HasDerivAt (fun w : ℝ ↦ (2 / 3 : ℝ) * Real.log w) (2 / 3 : ℝ) 1 := by
    convert (Real.hasDerivAt_log one_ne_zero).const_mul (2 / 3 : ℝ) using 1
    norm_num
  have hξk_0 : HasDerivAt Δξk 2 (kδ 0) := by
    have hk0 : kδ 0 = 1 := by simp [kδ]
    rw [hk0]
    have hc : HasDerivAt (fun w : ℝ ↦ Δξz ((2 / 3 : ℝ) * Real.log w)) (3 * (2 / 3 : ℝ)) 1 := by
      have h0' : HasDerivAt Δξz 3 ((2 / 3 : ℝ) * Real.log 1) := by simpa using hξz_0
      exact h0'.comp (1 : ℝ) hlog_0
    convert hc using 1
    norm_num
  refine ⟨s, Ad, 0, ξ_of_n, ξδ, kδ, nδ, Δξz, Δkz, Δξk, Δkk,
    isOpen_Ioo, h0mem, by norm_num [Ad], by norm_num [kδ], by norm_num [nδ],
    hpm, hrayZ, hcompξ, hcompk, hξk_0.differentiableAt, ?_⟩
  rw [hξk_0.deriv]
  have hk0 : kδ 0 = 1 := by simp [kδ]
  have hξ0 : Δξk (kδ 0) = 1 := by
    rw [← hcompξ 0 h0mem]
    exact hα0_1
  have hkk0 : Δkk (kδ 0) = 0 := by
    rw [← hcompk 0 h0mem]
    exact hα0_2
  rw [hk0] at hξ0 hkk0 ⊢
  rw [hξ0, hkk0]
  norm_num [Ad]

/-- Linearized ray equations parameterized by the central wavenumber `k_δ`. -/
def IsLinearizedWakeRayKDelta (Ad : ℝ) (Δξ Δk : ℝ → ℝ) : Prop :=
  ∀ kδ, 0 < kδ →
    HasDerivAt Δξ ((1 / kδ) * Δξ kδ + (2 / (Ad * kδ ^ 2)) * Δk kδ) kδ ∧
    HasDerivAt Δk (-2 * Ad * Δξ kδ - (1 / kδ) * Δk kδ) kδ

/-- Constant-coefficient linearized system in logarithmic shift `θ`. -/
def IsLinearizedWakeRayTheta (Ad : ℝ) (x1 x2 : ℝ → ℝ) : Prop :=
  ∀ θ,
    HasDerivAt x1 (x1 θ + (2 / Ad) * x2 θ) θ ∧
    HasDerivAt x2 (-2 * Ad * x1 θ - 2 * x2 θ) θ

/-- Equivalence between the `k_δ`-parameterized system on `(0, ∞)`
and the constant-coefficient `θ`-system on `ℝ` under
`x_1(θ) = Δξ(k_{δ0} e^θ)` and `x_2(θ) = Δk(k_{δ0} e^θ) / (k_{δ0} e^θ)`. -/
theorem linWakeRay_kdelta_iff_theta {Ad kδ0 : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    {Δξ Δk : ℝ → ℝ} :
    IsLinearizedWakeRayKDelta Ad Δξ Δk ↔
      IsLinearizedWakeRayTheta Ad
        (fun θ ↦ Δξ (kδ0 * Real.exp θ))
        (fun θ ↦ Δk (kδ0 * Real.exp θ) / (kδ0 * Real.exp θ)) := by
  constructor
  · intro hkd θ
    have hexp_pos : 0 < kδ0 * Real.exp θ := mul_pos hk0 (Real.exp_pos θ)
    obtain ⟨hξ, hk⟩ := hkd (kδ0 * Real.exp θ) hexp_pos
    have harg : HasDerivAt (fun t ↦ kδ0 * Real.exp t) (kδ0 * Real.exp θ) θ := by
      simpa using (Real.hasDerivAt_exp θ).const_mul kδ0
    have hx1 : HasDerivAt (fun t ↦ Δξ (kδ0 * Real.exp t))
        (((1 / (kδ0 * Real.exp θ)) * Δξ (kδ0 * Real.exp θ) +
          (2 / (Ad * (kδ0 * Real.exp θ) ^ 2)) * Δk (kδ0 * Real.exp θ)) * (kδ0 * Real.exp θ)) θ :=
      hξ.comp θ harg
    have hnum : HasDerivAt (fun t ↦ Δk (kδ0 * Real.exp t))
        ((-2 * Ad * Δξ (kδ0 * Real.exp θ) -
          (1 / (kδ0 * Real.exp θ)) * Δk (kδ0 * Real.exp θ)) * (kδ0 * Real.exp θ)) θ :=
      hk.comp θ harg
    have hx2 : HasDerivAt (fun t ↦ Δk (kδ0 * Real.exp t) / (kδ0 * Real.exp t))
        (((-2 * Ad * Δξ (kδ0 * Real.exp θ) -
            (1 / (kδ0 * Real.exp θ)) * Δk (kδ0 * Real.exp θ)) * (kδ0 * Real.exp θ) *
            (kδ0 * Real.exp θ) -
          Δk (kδ0 * Real.exp θ) * (kδ0 * Real.exp θ)) / (kδ0 * Real.exp θ) ^ 2) θ :=
      hnum.div harg hexp_pos.ne'
    refine ⟨?_, ?_⟩
    · convert hx1 using 1
      field_simp [hAd, hexp_pos.ne']
    · convert hx2 using 1
      field_simp [hexp_pos.ne']
      ring
  · intro hth kδ hkpos
    have hk_eq : kδ0 * Real.exp (logShift kδ0 kδ) = kδ := by
      rw [logShift_def, Real.exp_log (div_pos hkpos hk0)]
      field_simp [hk0.ne']
    obtain ⟨hx1, hx2⟩ := hth (logShift kδ0 kδ)
    have hlog := hasDerivAt_logShift hk0 hkpos
    have hc1 := hx1.comp kδ hlog
    have hc2 := hx2.comp kδ hlog
    have hfun1 :
        ((fun θ ↦ Δξ (kδ0 * Real.exp θ)) ∘ logShift kδ0) =ᶠ[nhds kδ] Δξ := by
      filter_upwards [eventually_gt_nhds hkpos] with s hs
      simp only [Function.comp_apply]
      rw [logShift_def, Real.exp_log (div_pos hs hk0)]
      field_simp [hk0.ne']
    have hfun2 :
        (((fun θ ↦ Δk (kδ0 * Real.exp θ) / (kδ0 * Real.exp θ)) ∘ logShift kδ0) * id) =ᶠ[nhds kδ]
          Δk := by
      filter_upwards [eventually_gt_nhds hkpos] with s hs
      simp only [Pi.mul_apply, Function.comp_apply, id_eq]
      have hs_eq : kδ0 * Real.exp (logShift kδ0 s) = s := by
        rw [logShift_def, Real.exp_log (div_pos hs hk0)]
        field_simp [hk0.ne']
      rw [hs_eq, div_mul_cancel₀ _ hs.ne']
    refine ⟨?_, ?_⟩
    · have hc1' := hc1.congr_of_eventuallyEq hfun1.symm
      convert hc1' using 1
      dsimp only [Function.comp_apply]
      rw [hk_eq]
      field_simp [hAd, hkpos.ne']
    · have hc2_mul := hc2.mul (hasDerivAt_id kδ)
      have hc2' := hc2_mul.congr_of_eventuallyEq hfun2.symm
      convert hc2' using 1
      dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
      rw [hk_eq]
      field_simp [hkpos.ne']
      ring

/-! ### Phase Offset, Invariant Amplitude, and Exact Closed-Form Trajectories -/

/-- Characteristic phase offset `ψ = arctan(3 / √7)`. -/
noncomputable def phaseOffset : ℝ :=
  Real.arctan (3 / Real.sqrt 7)

/-- Definitional expansion of `phaseOffset`. -/
theorem phaseOffset_def :
    phaseOffset = Real.arctan (3 / Real.sqrt 7) := by rfl

@[simp]
theorem tan_phaseOffset : Real.tan phaseOffset = 3 / Real.sqrt 7 := by
  rw [phaseOffset_def, Real.tan_arctan]

@[simp]
theorem sin_phaseOffset : Real.sin phaseOffset = 3 / 4 := by
  rw [phaseOffset_def, Real.sin_arctan]
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (1 + (3 / Real.sqrt 7) ^ 2) = 4 / Real.sqrt 7 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp [hpos.ne']
    nlinarith [h7]
  rw [hsq]
  field_simp [hpos.ne']

@[simp]
theorem cos_phaseOffset : Real.cos phaseOffset = Real.sqrt 7 / 4 := by
  rw [phaseOffset_def, Real.cos_arctan]
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (1 + (3 / Real.sqrt 7) ^ 2) = 4 / Real.sqrt 7 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp [hpos.ne']
    nlinarith [h7]
  rw [hsq]
  field_simp [hpos.ne']

/-- Invariant squared oscillation amplitude
`R^2 = (16 / 7) ((A_d Δξ_0)^2 + (3 / 2) A_d Δξ_0 (Δk_0 / k_{δ0}) + (Δk_0 / k_{δ0})^2)`. -/
noncomputable def amplitudeSq (Ad kδ0 Δξ0 Δk0 : ℝ) : ℝ :=
  (16 / 7) * ((Ad * Δξ0) ^ 2 + (3 / 2) * (Ad * Δξ0) * (Δk0 / kδ0) + (Δk0 / kδ0) ^ 2)

/-- Definitional expansion of `amplitudeSq`. -/
theorem amplitudeSq_def (Ad kδ0 Δξ0 Δk0 : ℝ) :
    amplitudeSq Ad kδ0 Δξ0 Δk0 =
      (16 / 7) * ((Ad * Δξ0) ^ 2 + (3 / 2) * (Ad * Δξ0) * (Δk0 / kδ0) + (Δk0 / kδ0) ^ 2) := by
  rfl

/-- Exact sum-of-squares decomposition of `R^2`. -/
theorem amplitudeSq_eq_sum_squares (Ad kδ0 Δξ0 Δk0 : ℝ) :
    amplitudeSq Ad kδ0 Δξ0 Δk0 =
      (Ad * Δξ0) ^ 2 +
        ((3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0)) ^ 2 := by
  rw [amplitudeSq_def]
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']
  rw [show Real.sqrt 7 ^ 2 = 7 from h7]
  ring

/-- Nonnegativity of the squared amplitude `R^2`. -/
theorem amplitudeSq_nonneg (Ad kδ0 Δξ0 Δk0 : ℝ) :
    0 ≤ amplitudeSq Ad kδ0 Δξ0 Δk0 := by
  rw [amplitudeSq_eq_sum_squares]
  positivity

/-- Vanishing characterization of `R^2` for `A_d ≠ 0` and `k_{δ0} ≠ 0`. -/
theorem amplitudeSq_eq_zero_iff {Ad kδ0 Δξ0 Δk0 : ℝ} (hAd : Ad ≠ 0) (hk0 : kδ0 ≠ 0) :
    amplitudeSq Ad kδ0 Δξ0 Δk0 = 0 ↔ Δξ0 = 0 ∧ Δk0 = 0 := by
  rw [amplitudeSq_eq_sum_squares]
  have h7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have ha : Ad * Δξ0 = 0 := by
      have h1 : (Ad * Δξ0) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0))]
      exact sq_eq_zero_iff.mp h1
    have hb : (3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0) = 0 := by
      have h2 : ((3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (Ad * Δξ0)]
      exact sq_eq_zero_iff.mp h2
    rw [ha, mul_zero, zero_add] at hb
    have hξ : Δξ0 = 0 := (mul_eq_zero.mp ha).resolve_left hAd
    have hkdiv : Δk0 / kδ0 = 0 := (mul_eq_zero.mp hb).resolve_left (by positivity)
    exact ⟨hξ, (div_eq_zero_iff.mp hkdiv).resolve_right hk0⟩
  · rintro ⟨rfl, rfl⟩
    simp

private noncomputable def initialPhasor (Ad kδ0 Δξ0 Δk0 : ℝ) : ℂ :=
  (Ad * Δξ0 : ℂ) +
    (((3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0) : ℝ) : ℂ) * Complex.I

/-- Initial trajectory phase angle `φ` defined globally via `Complex.arg` so that
`R cos φ = A_d Δξ_0` and `R sin φ = (3/√7) A_d Δξ_0 + (4/√7) (Δk_0 / k_{δ0})`. -/
noncomputable def initialPhase (Ad kδ0 Δξ0 Δk0 : ℝ) : ℝ :=
  Complex.arg (initialPhasor Ad kδ0 Δξ0 Δk0)

private theorem norm_initialPhasor (Ad kδ0 Δξ0 Δk0 : ℝ) :
    ‖initialPhasor Ad kδ0 Δξ0 Δk0‖ = Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) := by
  have hnormSq : Complex.normSq (initialPhasor Ad kδ0 Δξ0 Δk0) = amplitudeSq Ad kδ0 Δξ0 Δk0 := by
    rw [amplitudeSq_eq_sum_squares]
    simp [initialPhasor, Complex.normSq_apply, sq]
  rw [← Real.sqrt_sq (norm_nonneg (initialPhasor Ad kδ0 Δξ0 Δk0)),
    ← Complex.normSq_eq_norm_sq, hnormSq]

/-- Cosine projection identity `√(R^2) cos φ = A_d Δξ_0` for all initial conditions. -/
theorem sqrt_amplitudeSq_mul_cos_initialPhase (Ad kδ0 Δξ0 Δk0 : ℝ) :
    Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.cos (initialPhase Ad kδ0 Δξ0 Δk0) =
      Ad * Δξ0 := by
  rw [← norm_initialPhasor, initialPhase]
  by_cases hz : initialPhasor Ad kδ0 Δξ0 Δk0 = 0
  · have hre : (initialPhasor Ad kδ0 Δξ0 Δk0).re = 0 := by rw [hz]; simp
    simp only [initialPhasor, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero] at hre
    rw [hz, norm_zero, zero_mul]
    linarith
  · rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    simp [initialPhasor]

/-- Sine projection identity
`√(R^2) sin φ = (3 / √7) A_d Δξ_0 + (4 / √7) (Δk_0 / k_{δ0})`. -/
theorem sqrt_amplitudeSq_mul_sin_initialPhase (Ad kδ0 Δξ0 Δk0 : ℝ) :
    Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sin (initialPhase Ad kδ0 Δξ0 Δk0) =
      (3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0) := by
  rw [← norm_initialPhasor, initialPhase]
  by_cases hz : initialPhasor Ad kδ0 Δξ0 Δk0 = 0
  · have him : (initialPhasor Ad kδ0 Δξ0 Δk0).im = 0 := by rw [hz]; simp
    simp only [initialPhasor, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add] at him
    rw [hz, norm_zero, zero_mul]
    linarith
  · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    simp [initialPhasor]

/-- Tangent formula  whenever `A_d Δξ_0 ≠ 0`. -/
theorem tan_initialPhase {Ad kδ0 Δξ0 Δk0 : ℝ} (hξ : Ad * Δξ0 ≠ 0) :
    Real.tan (initialPhase Ad kδ0 Δξ0 Δk0) =
      ((3 / Real.sqrt 7) * (Ad * Δξ0) + (4 / Real.sqrt 7) * (Δk0 / kδ0)) / (Ad * Δξ0) := by
  have hR_ne : Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) ≠ 0 := by
    intro hR
    have h := sqrt_amplitudeSq_mul_cos_initialPhase Ad kδ0 Δξ0 Δk0
    rw [hR, zero_mul] at h
    exact hξ h.symm
  rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_left _ _ hR_ne,
    sqrt_amplitudeSq_mul_sin_initialPhase, sqrt_amplitudeSq_mul_cos_initialPhase]

/-- Oscillation phase `Θ(k_δ) = (√7 / 2) ln(k_δ / k_{δ0}) - φ`. -/
noncomputable def oscillationPhase (Ad kδ0 Δξ0 Δk0 kδ : ℝ) : ℝ :=
  (Real.sqrt 7 / 2) * logShift kδ0 kδ - initialPhase Ad kδ0 Δξ0 Δk0

/-- Definitional expansion of `oscillationPhase`. -/
theorem oscillationPhase_def (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    oscillationPhase Ad kδ0 Δξ0 Δk0 kδ =
      (Real.sqrt 7 / 2) * logShift kδ0 kδ - initialPhase Ad kδ0 Δξ0 Δk0 := by rfl

/-- Exact linearized spatial displacement trajectory `Δξ(k_δ)`. -/
noncomputable def linDeltaXi (Ad kδ0 Δξ0 Δk0 kδ : ℝ) : ℝ :=
  (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / Ad) *
    Real.sqrt (kδ0 / kδ) * Real.cos (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ)

/-- Exact linearized wavenumber displacement trajectory `Δk(k_δ)`. -/
noncomputable def linDeltaK (Ad kδ0 Δξ0 Δk0 kδ : ℝ) : ℝ :=
  -kδ0 * Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
    Real.sqrt (kδ / kδ0) * Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)

/-- Definitional expansion of `linDeltaXi`. -/
theorem linDeltaXi_def (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    linDeltaXi Ad kδ0 Δξ0 Δk0 kδ =
      (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / Ad) *
        Real.sqrt (kδ0 / kδ) * Real.cos (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ) := by rfl

/-- Definitional expansion of `linDeltaK`. -/
theorem linDeltaK_def (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    linDeltaK Ad kδ0 Δξ0 Δk0 kδ =
      -kδ0 * Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
        Real.sqrt (kδ / kδ0) *
          Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset) := by rfl

/-- Exact expansion of `linDeltaXi` in terms of `α = (√7 / 2) θ`. -/
theorem linDeltaXi_eq_expand {Ad kδ0 Δξ0 Δk0 kδ : ℝ} (hAd : Ad ≠ 0) :
    let α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
    linDeltaXi Ad kδ0 Δξ0 Δk0 kδ =
      Real.sqrt (kδ0 / kδ) *
        (Δξ0 * Real.cos α +
          ((3 / Real.sqrt 7) * Δξ0 + (4 / (Ad * Real.sqrt 7)) * (Δk0 / kδ0)) * Real.sin α) := by
  intro α
  rw [linDeltaXi_def, oscillationPhase_def]
  change (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / Ad) * Real.sqrt (kδ0 / kδ) *
      Real.cos (α - initialPhase Ad kδ0 Δξ0 Δk0) = _
  rw [Real.cos_sub]
  have hRcos := sqrt_amplitudeSq_mul_cos_initialPhase Ad kδ0 Δξ0 Δk0
  have hRsin := sqrt_amplitudeSq_mul_sin_initialPhase Ad kδ0 Δξ0 Δk0
  set R := Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0)
  set φ := initialPhase Ad kδ0 Δξ0 Δk0
  have h1 : (R / Ad) * Real.sqrt (kδ0 / kδ) *
      (Real.cos α * Real.cos φ + Real.sin α * Real.sin φ) =
      Real.sqrt (kδ0 / kδ) * ((R * Real.cos φ) / Ad * Real.cos α +
        (R * Real.sin φ) / Ad * Real.sin α) := by ring
  rw [h1, hRcos, hRsin]
  have h7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hAd, h7]

/-- Exact expansion of `linDeltaK` in terms of `α = (√7 / 2) θ`. -/
theorem linDeltaK_eq_expand (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    let α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
    linDeltaK Ad kδ0 Δξ0 Δk0 kδ =
      Real.sqrt (kδ / kδ0) *
        (Δk0 * Real.cos α -
          ((4 * Ad * kδ0 / Real.sqrt 7) * Δξ0 + (3 / Real.sqrt 7) * Δk0) * Real.sin α) := by
  intro α
  rw [linDeltaK_def, oscillationPhase_def]
  change -kδ0 * Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ / kδ0) *
      Real.sin (α - initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset) = _
  have harg : α - initialPhase Ad kδ0 Δξ0 Δk0 + phaseOffset =
      α - (initialPhase Ad kδ0 Δξ0 Δk0 - phaseOffset) := by ring
  rw [harg, Real.sin_sub]
  have hsin_diff : Real.sin (initialPhase Ad kδ0 Δξ0 Δk0 - phaseOffset) =
      Real.sin (initialPhase Ad kδ0 Δξ0 Δk0) * (Real.sqrt 7 / 4) -
        Real.cos (initialPhase Ad kδ0 Δξ0 Δk0) * (3 / 4) := by
    rw [Real.sin_sub, cos_phaseOffset, sin_phaseOffset]
  have hcos_diff : Real.cos (initialPhase Ad kδ0 Δξ0 Δk0 - phaseOffset) =
      Real.cos (initialPhase Ad kδ0 Δξ0 Δk0) * (Real.sqrt 7 / 4) +
        Real.sin (initialPhase Ad kδ0 Δξ0 Δk0) * (3 / 4) := by
    rw [Real.cos_sub, cos_phaseOffset, sin_phaseOffset]
  rw [hsin_diff, hcos_diff]
  have hRcos := sqrt_amplitudeSq_mul_cos_initialPhase Ad kδ0 Δξ0 Δk0
  have hRsin := sqrt_amplitudeSq_mul_sin_initialPhase Ad kδ0 Δξ0 Δk0
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  set R := Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0)
  set φ := initialPhase Ad kδ0 Δξ0 Δk0
  have hstep : -kδ0 * R * Real.sqrt (kδ / kδ0) *
      (Real.sin α * (Real.cos φ * (Real.sqrt 7 / 4) + Real.sin φ * (3 / 4)) -
        Real.cos α * (Real.sin φ * (Real.sqrt 7 / 4) - Real.cos φ * (3 / 4))) =
      Real.sqrt (kδ / kδ0) * kδ0 *
        (((R * Real.sin φ) * (Real.sqrt 7 / 4) - (R * Real.cos φ) * (3 / 4)) * Real.cos α -
          ((R * Real.cos φ) * (Real.sqrt 7 / 4) + (R * Real.sin φ) * (3 / 4)) * Real.sin α) := by
    ring
  rw [hstep, hRcos, hRsin]
  by_cases hk0 : kδ0 = 0
  · simp [hk0]
  · field_simp [hk0, h7_ne]
    rw [show Real.sqrt 7 ^ 2 = 7 from h7]
    ring

/-- Initial condition `Δξ(k_{δ0}) = Δξ_0` for `A_d ≠ 0` and `k_{δ0} > 0`. -/
@[simp]
theorem linDeltaXi_self {Ad kδ0 : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (Δξ0 Δk0 : ℝ) :
    linDeltaXi Ad kδ0 Δξ0 Δk0 kδ0 = Δξ0 := by
  rw [linDeltaXi_eq_expand hAd]
  simp [hk0.ne']

/-- Initial condition `Δk(k_{δ0}) = Δk_0` for `k_{δ0} > 0`. -/
@[simp]
theorem linDeltaK_self {kδ0 : ℝ} (hk0 : 0 < kδ0) (Ad Δξ0 Δk0 : ℝ) :
    linDeltaK Ad kδ0 Δξ0 Δk0 kδ0 = Δk0 := by
  rw [linDeltaK_eq_expand]
  simp [hk0.ne']

/-- `linDeltaXi` satisfies the exact linearized ODE  with respect to
`k_δ`. -/
theorem hasDerivAt_linDeltaXi_kdelta {Ad kδ0 kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ) (Δξ0 Δk0 : ℝ) :
    HasDerivAt (linDeltaXi Ad kδ0 Δξ0 Δk0)
      ((1 / kδ) * linDeltaXi Ad kδ0 Δξ0 Δk0 kδ +
        (2 / (Ad * kδ ^ 2)) * linDeltaK Ad kδ0 Δξ0 Δk0 kδ) kδ := by
  have hfun : linDeltaXi Ad kδ0 Δξ0 Δk0 = fun w ↦
      Real.sqrt (kδ0 / w) *
        (Δξ0 * Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 w) +
          ((3 / Real.sqrt 7) * Δξ0 + (4 / (Ad * Real.sqrt 7)) * (Δk0 / kδ0)) *
            Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 w)) := by
    ext w; exact linDeltaXi_eq_expand hAd
  rw [hfun]
  have hdiv : HasDerivAt (fun w ↦ kδ0 / w) (-kδ0 / kδ ^ 2) kδ := by
    convert (hasDerivAt_inv hk.ne').const_mul kδ0 using 1
    · ext w; simp [div_eq_mul_inv]
    · ring
  have hsqrt : HasDerivAt (fun w ↦ Real.sqrt (kδ0 / w))
      ((-kδ0 / kδ ^ 2) / (2 * Real.sqrt (kδ0 / kδ))) kδ :=
    hdiv.sqrt (div_pos hk0 hk).ne'
  have hα : HasDerivAt (fun w ↦ (Real.sqrt 7 / 2) * logShift kδ0 w)
      ((Real.sqrt 7 / 2) * (1 / kδ)) kδ :=
    (hasDerivAt_logShift hk0 hk).const_mul (Real.sqrt 7 / 2)
  have hcos : HasDerivAt (fun w ↦ Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 w))
      (-Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 kδ) * ((Real.sqrt 7 / 2) * (1 / kδ))) kδ :=
    (Real.hasDerivAt_cos _).comp kδ hα
  have hsin : HasDerivAt (fun w ↦ Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 w))
      (Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 kδ) * ((Real.sqrt 7 / 2) * (1 / kδ))) kδ :=
    (Real.hasDerivAt_sin _).comp kδ hα
  have hbracket := (hcos.const_mul Δξ0).add
    (hsin.const_mul ((3 / Real.sqrt 7) * Δξ0 + (4 / (Ad * Real.sqrt 7)) * (Δk0 / kδ0)))
  have hprod := hsqrt.mul hbracket
  convert hprod using 1
  simp only [Pi.add_apply]
  rw [← linDeltaXi_eq_expand hAd, linDeltaXi_eq_expand hAd, linDeltaK_eq_expand]
  have hs1 : Real.sqrt (kδ0 / kδ) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk0 hk)).ne'
  have h7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt_rel : Real.sqrt (kδ / kδ0) = (kδ / kδ0) * Real.sqrt (kδ0 / kδ) := by
    have hprod_s : Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ) = 1 := by
      rw [← Real.sqrt_mul (div_pos hk hk0).le, div_mul_div_cancel₀ hk0.ne', div_self hk.ne',
        Real.sqrt_one]
    have hsq1 : Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ0 / kδ) = kδ0 / kδ :=
      Real.mul_self_sqrt (div_pos hk0 hk).le
    calc Real.sqrt (kδ / kδ0)
        = (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * Real.sqrt (kδ0 / kδ) /
            (kδ0 / kδ) := by
          rw [mul_assoc, hsq1]; field_simp [hk0.ne', hk.ne']
      _ = (kδ / kδ0) * Real.sqrt (kδ0 / kδ) := by
          rw [hprod_s]; field_simp [hk0.ne', hk.ne']
  have hsq1' : Real.sqrt (kδ0 / kδ) ^ 2 = kδ0 / kδ := Real.sq_sqrt (div_pos hk0 hk).le
  have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [hsqrt_rel]
  field_simp [hAd, hk0.ne', hk.ne', hs1, h7_ne]
  rw [hsq1']
  field_simp [hk.ne']
  ring_nf
  rw [h7sq]
  ring

/-- `linDeltaK` satisfies the exact linearized ODE  with respect to
`k_δ`. -/
theorem hasDerivAt_linDeltaK_kdelta {Ad kδ0 kδ : ℝ}
    (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ) (Δξ0 Δk0 : ℝ) :
    HasDerivAt (linDeltaK Ad kδ0 Δξ0 Δk0)
      (-2 * Ad * linDeltaXi Ad kδ0 Δξ0 Δk0 kδ -
        (1 / kδ) * linDeltaK Ad kδ0 Δξ0 Δk0 kδ) kδ := by
  have hfun : linDeltaK Ad kδ0 Δξ0 Δk0 = fun w ↦
      Real.sqrt (w / kδ0) *
        (Δk0 * Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 w) -
          ((4 * Ad * kδ0 / Real.sqrt 7) * Δξ0 + (3 / Real.sqrt 7) * Δk0) *
            Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 w)) := by
    ext w; exact linDeltaK_eq_expand Ad kδ0 Δξ0 Δk0 w
  rw [hfun]
  have hdiv : HasDerivAt (fun w ↦ w / kδ0) (1 / kδ0) kδ := by
    convert (hasDerivAt_id kδ).mul_const kδ0⁻¹ using 1
    · ext w; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hsqrt : HasDerivAt (fun w ↦ Real.sqrt (w / kδ0))
      ((1 / kδ0) / (2 * Real.sqrt (kδ / kδ0))) kδ :=
    hdiv.sqrt (div_pos hk hk0).ne'
  have hα : HasDerivAt (fun w ↦ (Real.sqrt 7 / 2) * logShift kδ0 w)
      ((Real.sqrt 7 / 2) * (1 / kδ)) kδ :=
    (hasDerivAt_logShift hk0 hk).const_mul (Real.sqrt 7 / 2)
  have hcos : HasDerivAt (fun w ↦ Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 w))
      (-Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 kδ) * ((Real.sqrt 7 / 2) * (1 / kδ))) kδ :=
    (Real.hasDerivAt_cos _).comp kδ hα
  have hsin : HasDerivAt (fun w ↦ Real.sin ((Real.sqrt 7 / 2) * logShift kδ0 w))
      (Real.cos ((Real.sqrt 7 / 2) * logShift kδ0 kδ) * ((Real.sqrt 7 / 2) * (1 / kδ))) kδ :=
    (Real.hasDerivAt_sin _).comp kδ hα
  have hbracket := (hcos.const_mul Δk0).sub
    (hsin.const_mul ((4 * Ad * kδ0 / Real.sqrt 7) * Δξ0 + (3 / Real.sqrt 7) * Δk0))
  have hprod := hsqrt.mul hbracket
  convert hprod using 1
  simp only [Pi.sub_apply]
  rw [linDeltaXi_eq_expand hAd, ← linDeltaK_eq_expand, linDeltaK_eq_expand]
  have hs2 : Real.sqrt (kδ / kδ0) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hk0)).ne'
  have h7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt_rel : Real.sqrt (kδ0 / kδ) = (kδ0 / kδ) * Real.sqrt (kδ / kδ0) := by
    have hprod_s : Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0) = 1 := by
      rw [← Real.sqrt_mul (div_pos hk0 hk).le, div_mul_div_cancel₀ hk.ne', div_self hk0.ne',
        Real.sqrt_one]
    have hsq2 : Real.sqrt (kδ / kδ0) * Real.sqrt (kδ / kδ0) = kδ / kδ0 :=
      Real.mul_self_sqrt (div_pos hk hk0).le
    calc Real.sqrt (kδ0 / kδ)
        = (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) * Real.sqrt (kδ / kδ0) /
            (kδ / kδ0) := by
          rw [mul_assoc, hsq2]; field_simp [hk0.ne', hk.ne']
      _ = (kδ0 / kδ) * Real.sqrt (kδ / kδ0) := by
          rw [hprod_s]; field_simp [hk0.ne', hk.ne']
  have hsq2' : Real.sqrt (kδ / kδ0) ^ 2 = kδ / kδ0 := Real.sq_sqrt (div_pos hk hk0).le
  have h7sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [hsqrt_rel]
  field_simp [hAd, hk0.ne', hk.ne', hs2, h7_ne]
  rw [hsq2']
  field_simp [hk0.ne']
  ring_nf
  rw [h7sq]
  ring

/-- The closed-form solution `(linDeltaXi, linDeltaK)` satisfies `IsLinearizedWakeRayKDelta`
for all `A_d ≠ 0`, `k_{δ0} > 0`, and initial data `(Δξ_0, Δk_0)`. -/
theorem linDelta_isLinearizedWakeRayKDelta {Ad kδ0 : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (Δξ0 Δk0 : ℝ) :
    IsLinearizedWakeRayKDelta Ad (linDeltaXi Ad kδ0 Δξ0 Δk0) (linDeltaK Ad kδ0 Δξ0 Δk0) := by
  intro kδ hk
  exact ⟨hasDerivAt_linDeltaXi_kdelta hAd hk0 hk Δξ0 Δk0,
    hasDerivAt_linDeltaK_kdelta hAd hk0 hk Δξ0 Δk0⟩

/-! ### Area-Preserving Characteristic Flow and Attractor Stability -/

/-- Forward linearized characteristic flow map `(Δξ_0, Δk_0) ↦ (Δξ(k_δ), Δk(k_δ))`. -/
noncomputable def linFlowMap (Ad kδ0 kδ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (linDeltaXi Ad kδ0 p.1 p.2 kδ, linDeltaK Ad kδ0 p.1 p.2 kδ)

/-- Backward linearized characteristic flow map `(Δξ, Δk) ↦ (Δξ_0, Δk_0)` obtained by
evaluating the flow from `k_δ` back to `k_{δ0}`. -/
noncomputable def linInvFlowMap (Ad kδ0 kδ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  linFlowMap Ad kδ kδ0 p

/-- Definitional expansion of `linFlowMap`. -/
theorem linFlowMap_def (Ad kδ0 kδ : ℝ) (p : ℝ × ℝ) :
    linFlowMap Ad kδ0 kδ p =
      (linDeltaXi Ad kδ0 p.1 p.2 kδ, linDeltaK Ad kδ0 p.1 p.2 kδ) := by rfl

/-- Definitional expansion of `linInvFlowMap`. -/
theorem linInvFlowMap_def (Ad kδ0 kδ : ℝ) (p : ℝ × ℝ) :
    linInvFlowMap Ad kδ0 kδ p = linFlowMap Ad kδ kδ0 p := by rfl

/-- The forward and backward linearized flows are mutually inverse on `ℝ × ℝ` for
`A_d ≠ 0`, `k_{δ0} > 0`, `k_δ > 0`. -/
theorem linInvFlowMap_linFlowMap {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (p : ℝ × ℝ) :
    linInvFlowMap Ad kδ0 kδ (linFlowMap Ad kδ0 kδ p) = p := by
  rcases p with ⟨Δξ0, Δk0⟩
  have hlog : logShift kδ kδ0 = -logShift kδ0 kδ := by
    rw [logShift_def, logShift_def, ← Real.log_inv, inv_div]
  have hs1 : Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ) = 1 := by
    rw [← Real.sqrt_mul (div_pos hk hk0).le, div_mul_div_cancel₀ hk0.ne', div_self hk.ne',
      Real.sqrt_one]
  have hs2 : Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0) = 1 := by rw [mul_comm, hs1]
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  set α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
  have hsin2 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  rw [linInvFlowMap_def, linFlowMap_def, linFlowMap_def, Prod.mk.injEq]
  have hα' : (Real.sqrt 7 / 2) * logShift kδ kδ0 = -α := by rw [hlog]; ring
  constructor
  · rw [linDeltaXi_eq_expand hAd, linDeltaXi_eq_expand hAd, linDeltaK_eq_expand]
    simp only [hα', Real.cos_neg, Real.sin_neg]
    have hsq : Real.sqrt (kδ / kδ0) ^ 2 = kδ / kδ0 := Real.sq_sqrt (div_pos hk hk0).le
    have hsplit : Real.sqrt (kδ / kδ0) *
        (Real.sqrt (kδ0 / kδ) * (Δξ0 * Real.cos α +
            (3 / Real.sqrt 7 * Δξ0 + 4 / (Ad * Real.sqrt 7) * (Δk0 / kδ0)) * Real.sin α) *
          Real.cos α +
          (3 / Real.sqrt 7 * (Real.sqrt (kδ0 / kδ) * (Δξ0 * Real.cos α +
              (3 / Real.sqrt 7 * Δξ0 + 4 / (Ad * Real.sqrt 7) * (Δk0 / kδ0)) * Real.sin α)) +
            4 / (Ad * Real.sqrt 7) * (Real.sqrt (kδ / kδ0) * (Δk0 * Real.cos α -
              (4 * Ad * kδ0 / Real.sqrt 7 * Δξ0 + 3 / Real.sqrt 7 * Δk0) * Real.sin α) / kδ)) *
            -Real.sin α) =
        (Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) *
          ((Δξ0 * Real.cos α +
              (3 / Real.sqrt 7 * Δξ0 + 4 / (Ad * Real.sqrt 7) * (Δk0 / kδ0)) * Real.sin α) *
            (Real.cos α - (3 / Real.sqrt 7) * Real.sin α)) -
        Real.sqrt (kδ / kδ0) ^ 2 * (4 / (Ad * Real.sqrt 7 * kδ)) *
          (Δk0 * Real.cos α -
            (4 * Ad * kδ0 / Real.sqrt 7 * Δξ0 + 3 / Real.sqrt 7 * Δk0) * Real.sin α) *
          Real.sin α := by ring
    rw [hsplit, hs1, hsq]
    field_simp [hAd, hk0.ne', hk.ne', h7_ne]
    ring_nf
    rw [h7, hsin2]
    ring
  · rw [linDeltaK_eq_expand, linDeltaXi_eq_expand hAd, linDeltaK_eq_expand]
    simp only [hα', Real.cos_neg, Real.sin_neg]
    have hsq : Real.sqrt (kδ0 / kδ) ^ 2 = kδ0 / kδ := Real.sq_sqrt (div_pos hk0 hk).le
    have hsplit : Real.sqrt (kδ0 / kδ) *
        (Real.sqrt (kδ / kδ0) * (Δk0 * Real.cos α -
            (4 * Ad * kδ0 / Real.sqrt 7 * Δξ0 + 3 / Real.sqrt 7 * Δk0) * Real.sin α) *
          Real.cos α -
          (4 * Ad * kδ / Real.sqrt 7 * (Real.sqrt (kδ0 / kδ) * (Δξ0 * Real.cos α +
              (3 / Real.sqrt 7 * Δξ0 + 4 / (Ad * Real.sqrt 7) * (Δk0 / kδ0)) * Real.sin α)) +
            3 / Real.sqrt 7 * (Real.sqrt (kδ / kδ0) * (Δk0 * Real.cos α -
              (4 * Ad * kδ0 / Real.sqrt 7 * Δξ0 + 3 / Real.sqrt 7 * Δk0) * Real.sin α))) *
            -Real.sin α) =
        (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) *
          ((Δk0 * Real.cos α -
              (4 * Ad * kδ0 / Real.sqrt 7 * Δξ0 + 3 / Real.sqrt 7 * Δk0) * Real.sin α) *
            (Real.cos α + (3 / Real.sqrt 7) * Real.sin α)) +
        Real.sqrt (kδ0 / kδ) ^ 2 * (4 * Ad * kδ / Real.sqrt 7) *
          (Δξ0 * Real.cos α +
            (3 / Real.sqrt 7 * Δξ0 + 4 / (Ad * Real.sqrt 7) * (Δk0 / kδ0)) * Real.sin α) *
          Real.sin α := by ring
    rw [hsplit, hs2, hsq]
    field_simp [hAd, hk0.ne', hk.ne', h7_ne]
    ring_nf
    rw [h7, hsin2]
    ring

/-- Right-inverse property of `linFlowMap` and `linInvFlowMap`. -/
theorem linFlowMap_linInvFlowMap {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (p : ℝ × ℝ) :
    linFlowMap Ad kδ0 kδ (linInvFlowMap Ad kδ0 kδ p) = p :=
  linInvFlowMap_linFlowMap hAd hk hk0 p

/-- Liouville phase-space volume preservation: the Jacobian determinant of the linearized flow
`(Δξ_0, Δk_0) ↦ (Δξ(k_δ), Δk(k_δ))` equals `1`. -/
theorem linFlowMap_jacobian_det {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0) (hk : 0 < kδ) :
    let j11 := linDeltaXi Ad kδ0 1 0 kδ
    let j12 := linDeltaXi Ad kδ0 0 1 kδ
    let j21 := linDeltaK Ad kδ0 1 0 kδ
    let j22 := linDeltaK Ad kδ0 0 1 kδ
    j11 * j22 - j12 * j21 = 1 := by
  intro j11 j12 j21 j22
  dsimp only [j11, j12, j21, j22]
  rw [linDeltaXi_eq_expand hAd, linDeltaXi_eq_expand hAd, linDeltaK_eq_expand, linDeltaK_eq_expand]
  have hs : Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0) = 1 := by
    rw [← Real.sqrt_mul (div_pos hk0 hk).le, div_mul_div_cancel₀ hk.ne', div_self hk0.ne',
      Real.sqrt_one]
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7_ne : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  set α := (Real.sqrt 7 / 2) * logShift kδ0 kδ
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hfac :
      Real.sqrt (kδ0 / kδ) *
          (1 * Real.cos α + (3 / Real.sqrt 7 * 1 + 4 / (Ad * Real.sqrt 7) * (0 / kδ0)) *
            Real.sin α) *
          (Real.sqrt (kδ / kδ0) * (1 * Real.cos α -
            (4 * Ad * kδ0 / Real.sqrt 7 * 0 + 3 / Real.sqrt 7 * 1) * Real.sin α)) -
        Real.sqrt (kδ0 / kδ) *
          (0 * Real.cos α + (3 / Real.sqrt 7 * 0 + 4 / (Ad * Real.sqrt 7) * (1 / kδ0)) *
            Real.sin α) *
          (Real.sqrt (kδ / kδ0) * (0 * Real.cos α -
            (4 * Ad * kδ0 / Real.sqrt 7 * 1 + 3 / Real.sqrt 7 * 0) * Real.sin α)) =
        (Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ / kδ0)) *
          ((Real.cos α + (3 / Real.sqrt 7) * Real.sin α) *
              (Real.cos α - (3 / Real.sqrt 7) * Real.sin α) +
            (4 / (Ad * Real.sqrt 7 * kδ0)) * (4 * Ad * kδ0 / Real.sqrt 7) * Real.sin α ^ 2) := by
    ring
  rw [hfac, hs]
  field_simp [hAd, hk0.ne', h7_ne]
  rw [show Real.sqrt 7 ^ 2 = 7 from h7]
  nlinarith [hsc]

/-- Linear-map representation of `linFlowMap Ad kδ0 kδ` on `ℝ × ℝ`. -/
noncomputable def linFlowLinearMap {Ad kδ0 : ℝ} (hAd : Ad ≠ 0) (kδ : ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := linFlowMap Ad kδ0 kδ
  map_add' p q := by
    rcases p with ⟨x1, y1⟩
    rcases q with ⟨x2, y2⟩
    simp only [linFlowMap_def, Prod.mk_add_mk, Prod.mk.injEq]
    rw [linDeltaXi_eq_expand hAd, linDeltaXi_eq_expand hAd, linDeltaXi_eq_expand hAd,
      linDeltaK_eq_expand, linDeltaK_eq_expand, linDeltaK_eq_expand]
    constructor <;> ring
  map_smul' c p := by
    rcases p with ⟨x, y⟩
    simp only [linFlowMap_def, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq]
    rw [linDeltaXi_eq_expand hAd, linDeltaXi_eq_expand hAd,
      linDeltaK_eq_expand, linDeltaK_eq_expand]
    constructor <;> ring

/-- Linear equivalence `linFlowLinearEquiv` for the area-preserving characteristic flow. -/
noncomputable def linFlowLinearEquiv {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toLinearMap := linFlowLinearMap hAd kδ
  invFun := linInvFlowMap Ad kδ0 kδ
  left_inv := linInvFlowMap_linFlowMap hAd hk0 hk
  right_inv := linFlowMap_linInvFlowMap hAd hk0 hk

/-- `linFlowMap` preserves Lebesgue measure on `ℝ × ℝ`. -/
theorem linFlowMap_measurePreserving {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    MeasureTheory.MeasurePreserving (linFlowMap Ad kδ0 kδ)
      MeasureTheory.volume MeasureTheory.volume := by
  let L := linFlowLinearMap (kδ0 := kδ0) hAd kδ
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  have hdetT : LinearMap.det T = 1 := by
    have hmat :
        (LinearMap.toMatrix' T) 0 0 * (LinearMap.toMatrix' T) 1 1 -
          (LinearMap.toMatrix' T) 0 1 * (LinearMap.toMatrix' T) 1 0 =
        linDeltaXi Ad kδ0 1 0 kδ * linDeltaK Ad kδ0 0 1 kδ -
          linDeltaXi Ad kδ0 0 1 kδ * linDeltaK Ad kδ0 1 0 kδ := by
      simp [T, LinearMap.toMatrix'_apply, e, L, linFlowLinearMap, linFlowMap_def]
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_two, hmat]
    exact linFlowMap_jacobian_det hAd hk0 hk
  have hmpT : MeasureTheory.MeasurePreserving T MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨(T.continuous_of_finiteDimensional).measurable, ?_⟩
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (by rw [hdetT]; exact one_ne_zero)]
    simp [hdetT]
  let earrow := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hcomp_eq :
      (@MeasurableEquiv.finTwoArrow ℝ _) ∘ T ∘ (@MeasurableEquiv.finTwoArrow ℝ _).symm =
        linFlowMap Ad kδ0 kδ := by
    ext p <;> rfl
  rw [← hcomp_eq]
  exact (earrow.comp hmpT).comp earrow.symm

/-- `linInvFlowMap` preserves Lebesgue measure on `ℝ × ℝ`. -/
theorem linInvFlowMap_measurePreserving {Ad kδ0 kδ : ℝ} (hAd : Ad ≠ 0) (hk0 : 0 < kδ0)
    (hk : 0 < kδ) :
    MeasureTheory.MeasurePreserving (linInvFlowMap Ad kδ0 kδ)
      MeasureTheory.volume MeasureTheory.volume :=
  linFlowMap_measurePreserving hAd hk hk0

/-- Spatial oscillation envelope bound `|Δξ(k_δ)| ≤ (√(R^2) / |A_d|) √(k_{δ0} / k_δ)`. -/
theorem abs_linDeltaXi_le (Ad kδ0 Δξ0 Δk0 kδ : ℝ) :
    |linDeltaXi Ad kδ0 Δξ0 Δk0 kδ| ≤
      (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / |Ad|) * Real.sqrt (kδ0 / kδ) := by
  rw [linDeltaXi_def, abs_mul, abs_mul, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Relative frequency deviation envelope bound
`|Δk(k_δ) / k_δ| ≤ √(R^2) √(k_{δ0} / k_δ)` for `k_{δ0} > 0` and `k_δ > 0`. -/
theorem abs_linDeltaK_div_le {kδ0 kδ : ℝ} (hk0 : 0 < kδ0) (hk : 0 < kδ)
    (Ad Δξ0 Δk0 : ℝ) :
    |linDeltaK Ad kδ0 Δξ0 Δk0 kδ / kδ| ≤
      Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ0 / kδ) := by
  rw [linDeltaK_def, abs_div, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos hk0, abs_of_pos hk, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hrel : kδ0 * Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ / kδ0) *
      |Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)| / kδ =
      (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ0 / kδ)) *
        |Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)| := by
    have hprod_s : Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ) = 1 := by
      rw [← Real.sqrt_mul (div_pos hk hk0).le, div_mul_div_cancel₀ hk0.ne', div_self hk.ne',
        Real.sqrt_one]
    have hsq : Real.sqrt (kδ0 / kδ) * Real.sqrt (kδ0 / kδ) = kδ0 / kδ :=
      Real.mul_self_sqrt (div_pos hk0 hk).le
    calc kδ0 * Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ / kδ0) *
          |Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)| / kδ
        = Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) *
            ((Real.sqrt (kδ / kδ0) * Real.sqrt (kδ0 / kδ)) * Real.sqrt (kδ0 / kδ) /
              (kδ0 / kδ)) * (kδ0 / kδ) *
            |Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)| := by
          rw [mul_assoc (Real.sqrt (kδ / kδ0)), hsq]
          field_simp [hk0.ne', hk.ne']
      _ = (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ0 / kδ)) *
            |Real.sin (oscillationPhase Ad kδ0 Δξ0 Δk0 kδ + phaseOffset)| := by
          rw [hprod_s]
          field_simp [hk0.ne', hk.ne']
  rw [hrel]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Invariance of the small-perturbation regime: if `√(R^2) ≤ ε`, then for every
`k_δ ≥ k_{δ0} > 0`, both `|A_d Δξ(k_δ)| ≤ ε` and `|Δk(k_δ) / k_δ| ≤ ε` remain bounded
throughout acceleration. -/
theorem perturbation_regime_invariant {Ad kδ0 kδ ε : ℝ} (hAd : Ad ≠ 0)
    (hk0 : 0 < kδ0) (hk : kδ0 ≤ kδ) (Δξ0 Δk0 : ℝ)
    (hR : Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) ≤ ε) :
    |Ad * linDeltaXi Ad kδ0 Δξ0 Δk0 kδ| ≤ ε ∧
    |linDeltaK Ad kδ0 Δξ0 Δk0 kδ / kδ| ≤ ε := by
  have hkpos : 0 < kδ := lt_of_lt_of_le hk0 hk
  have hratio : Real.sqrt (kδ0 / kδ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hkpos).mpr hk
  have h1 : |Ad * linDeltaXi Ad kδ0 Δξ0 Δk0 kδ| ≤ ε := by
    rw [abs_mul]
    have hxi := abs_linDeltaXi_le Ad kδ0 Δξ0 Δk0 kδ
    have hAd_pos : 0 < |Ad| := abs_pos.mpr hAd
    calc |Ad| * |linDeltaXi Ad kδ0 Δξ0 Δk0 kδ|
        ≤ |Ad| * ((Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / |Ad|) * Real.sqrt (kδ0 / kδ)) :=
          mul_le_mul_of_nonneg_left hxi hAd_pos.le
      _ = Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ0 / kδ) := by
          field_simp [hAd_pos.ne']
      _ ≤ Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * 1 :=
          mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)
      _ ≤ ε := by linarith
  have h2 : |linDeltaK Ad kδ0 Δξ0 Δk0 kδ / kδ| ≤ ε := by
    calc |linDeltaK Ad kδ0 Δξ0 Δk0 kδ / kδ|
        ≤ Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ0 / kδ) :=
          abs_linDeltaK_div_le hk0 hkpos Ad Δξ0 Δk0
      _ ≤ Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * 1 :=
          mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)
      _ ≤ ε := by linarith
  exact ⟨h1, h2⟩

/-- Attractor stability in real space: `Δξ(k_δ) → 0` as `k_δ → ∞`. -/
theorem tendsto_linDeltaXi_atTop (Ad kδ0 Δξ0 Δk0 : ℝ) :
    Filter.Tendsto (linDeltaXi Ad kδ0 Δξ0 Δk0) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt0 : Filter.Tendsto (fun kδ ↦
      (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / |Ad|) * Real.sqrt (kδ0 / kδ))
      Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun kδ ↦ kδ0 / kδ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hrt : Filter.Tendsto (fun kδ ↦ Real.sqrt (kδ0 / kδ)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa using hrt.const_mul (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) / |Ad|)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun kδ ↦ ?_) hsqrt0
  simpa only [Real.norm_eq_abs] using abs_linDeltaXi_le Ad kδ0 Δξ0 Δk0 kδ

/-- Attractor stability in relative frequency space: `Δk(k_δ) / k_δ → 0` as `k_δ → ∞`. -/
theorem tendsto_linDeltaK_div_atTop {kδ0 : ℝ} (hk0 : 0 < kδ0) (Ad Δξ0 Δk0 : ℝ) :
    Filter.Tendsto (fun kδ ↦ linDeltaK Ad kδ0 Δξ0 Δk0 kδ / kδ) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt0 : Filter.Tendsto (fun kδ ↦
      Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0) * Real.sqrt (kδ0 / kδ))
      Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun kδ ↦ kδ0 / kδ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hrt : Filter.Tendsto (fun kδ ↦ Real.sqrt (kδ0 / kδ)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa using hrt.const_mul (Real.sqrt (amplitudeSq Ad kδ0 Δξ0 Δk0))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt0
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with kδ hk
  simpa only [Real.norm_eq_abs] using abs_linDeltaK_div_le hk0 hk Ad Δξ0 Δk0

end

end Papers.arxiv_2512_08295
