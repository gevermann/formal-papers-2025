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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Photon Kinetic Theory in a Plasma Wakefield Photon Accelerator

Formalizes Section 2.1 of Beri et al., "Photon Phase-Space Dynamics in a Plasma Wakefield
Accelerator" (`arXiv:2512.08295v1`), covering the relativistic unmagnetized plasma dispersion
relation, effective quasi-photon Hamiltonian and underdense approximation in 1D and 3D
(`EuclideanSpace ℝ (Fin 3)`), geometric-optics ray-tracing equations, Liouville phase-space
incompressibility, Vlasov transport along characteristics, geometric-optics validity condition,
Wigner phase-space density and Hermitian real-valuedness, 1D and 3D envelope and spectrum
marginals, total electromagnetic pulse energy, comoving wakefield coordinates, and plasma
wake-phase matching equations.

## Main declarations

- `Papers.arxiv_2512_08295.plasmaDispersion`: Plasma dispersion function
  `D = 1 - k^2 / ω^2 - ω_p^2 / ω^2`.
- `Papers.arxiv_2512_08295.photonHamiltonian1D` / `underdenseHamiltonian1D`: 1D effective
  quasi-photon Hamiltonian `ω = √(k^2 + ω_p^2)` and underdense approximation.
- `Papers.arxiv_2512_08295.photonHamiltonian3D` / `underdenseHamiltonian3D`: 3D effective
  quasi-photon Hamiltonian on `EuclideanSpace ℝ (Fin 3)` and underdense approximation.
- `Papers.arxiv_2512_08295.IsRayTrajectory3D` / `IsRayTrajectory1D`: Geometric-optics
  Hamiltonian ray-tracing equations, frequency conservation, and Liouville incompressibility.
- `Papers.arxiv_2512_08295.refractiveIndex` / `geomOpticsParam`: Local refractive index
  and geometric-optics validity parameter.
- `Papers.arxiv_2512_08295.IsVlasovSolution3D` / `IsVlasovSolution1D`: Collisionless Vlasov
  transport equation and equivalence with constancy along characteristics.
- `Papers.arxiv_2512_08295.wignerDist1D` / `wignerDist3D` / `photonDensity1D` /
  `photonDensity3D`: Wigner distributions, photon phase-space densities, 1D/3D intensity marginals
  (`pulseEnvelopeSq1D`, `pulseSpectrumSq1D`, `pulseEnvelopeSq3D`, `pulseSpectrumSq3D`), and pulse
  energy (`totalPulseEnergy1D`, `totalPulseEnergy3D`).
- `Papers.arxiv_2512_08295.IsComovingRay1D` / `IsWakePhaseMatched` / `maxWakeLorentzFactor`:
  Comoving wakefield ray equations (`ξ = z - t`) and plasma wake-phase matching ODEs.

## Source correspondence

- `plasmaDispersion`, `plasmaDispersion_eq_zero_iff`, `hasDerivAt_plasmaDispersion_on_shell`:
  Section 2.1.
- `photonHamiltonian1D`, `underdenseHamiltonian1D`, `photonHamiltonian3D`,
  `underdenseHamiltonian3D`, `sub_photonHamiltonian1D_le`, `sub_photonHamiltonian3D_le`:
  Section 2.1.
- `IsRayTrajectory3D`, `IsRayTrajectory1D`, `hamiltonian_const_along_autonomous_ray3D`,
  `hamiltonian_flow_div_free3D`, `hamiltonian_flow_div_free1D`:
  Section 2.1.
- `refractiveIndex`, `geomOpticsParam`, `IsVlasovSolution3D`, `IsVlasovSolution1D`,
  `vlasov3D_iff_const_along_characteristic`, `vlasov1D_iff_const_along_characteristic`:
  Section 2.1.
- `wignerDist1D`, `wignerDist3D`, `wignerDist1D_im_eq_zero`, `wignerDist3D_im_eq_zero`,
  `photonDensity1D`, `photonDensity3D`, `pulseEnvelopeSq1D_eq_normSq`,
  `pulseSpectrumSq1D_eq_normSq_fourier`, `pulseEnvelopeSq3D_eq_normSq`,
  `pulseSpectrumSq3D_eq_normSq_fourier`, `totalPulseEnergy1D`, `totalPulseEnergy3D`:
  Section 2.1.
- `IsComovingRay1D`, `comovingRay1D_of_underdense_ray`, `IsWakePhaseMatched`,
  `maxWakeLorentzFactor`: Section 2.1.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in
Sections 2.2.1–2.2.2).
-/

namespace Papers.arxiv_2512_08295

public section

open scoped RealInnerProductSpace FourierTransform

/-! ### Dispersion Relation and Quasi-Photon Hamiltonians -/

/-- Relativistic unmagnetized plasma dispersion function `D = 1 - k^2 / ω^2 - ω_p^2 / ω^2`. -/
noncomputable def plasmaDispersion (ωp k ω : ℝ) : ℝ :=
  1 - k ^ 2 / ω ^ 2 - ωp ^ 2 / ω ^ 2

/-- Definitional expansion of `plasmaDispersion`. -/
theorem plasmaDispersion_def (ωp k ω : ℝ) :
    plasmaDispersion ωp k ω = 1 - k ^ 2 / ω ^ 2 - ωp ^ 2 / ω ^ 2 := by rfl

/-- On-shell characterization of the plasma dispersion relation `D = 0` for `ω ≠ 0`. -/
theorem plasmaDispersion_eq_zero_iff {ωp k ω : ℝ} (hω : ω ≠ 0) :
    plasmaDispersion ωp k ω = 0 ↔ ω ^ 2 = k ^ 2 + ωp ^ 2 := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rw [plasmaDispersion_def]
  constructor
  · intro h
    have hmul : (1 - k ^ 2 / ω ^ 2 - ωp ^ 2 / ω ^ 2) * ω ^ 2 = 0 := by rw [h, zero_mul]
    field_simp [hω2] at hmul
    linarith
  · intro h
    field_simp [hω2]
    linarith

/-- Frequency derivative `∂D / ∂ω = 2 (k^2 + ω_p^2) / ω^3` for `ω ≠ 0`. -/
theorem hasDerivAt_plasmaDispersion (ωp k : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (fun w ↦ plasmaDispersion ωp k w) (2 * (k ^ 2 + ωp ^ 2) / ω ^ 3) ω := by
  have hfun : (fun w ↦ plasmaDispersion ωp k w) =
      fun w ↦ 1 - (k ^ 2 + ωp ^ 2) * (w ^ 2)⁻¹ := by
    ext w
    rw [plasmaDispersion_def]
    ring
  rw [hfun]
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ω) ω := by
    simpa using (hasDerivAt_pow 2 ω)
  have hinv : HasDerivAt (fun w : ℝ ↦ (w ^ 2)⁻¹) (-(2 * ω) / (ω ^ 2) ^ 2) ω :=
    hpow.inv (pow_ne_zero 2 hω)
  have hsub := (hasDerivAt_const ω (1 : ℝ)).sub (hinv.const_mul (k ^ 2 + ωp ^ 2))
  convert hsub using 1
  field_simp [hω]
  ring

/-- Along the positive dispersion branch `ω > 0`, `ω^2 = k^2 + ω_p^2`, the frequency derivative
satisfies `∂D / ∂ω = 2 / ω`. -/
theorem hasDerivAt_plasmaDispersion_on_shell {ωp k ω : ℝ} (hω : 0 < ω)
    (hdisp : plasmaDispersion ωp k ω = 0) :
    HasDerivAt (fun w ↦ plasmaDispersion ωp k w) (2 / ω) ω := by
  have hω0 : ω ≠ 0 := hω.ne'
  have hshell : ω ^ 2 = k ^ 2 + ωp ^ 2 := (plasmaDispersion_eq_zero_iff hω0).mp hdisp
  have hd := hasDerivAt_plasmaDispersion ωp k hω0
  convert hd using 1
  rw [← hshell]
  field_simp [hω0]

/-- 1D quasi-photon dispersion Hamiltonian `ω(k) = √(k^2 + ω_p^2)`. -/
noncomputable def photonHamiltonian1D (ωp k : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 + ωp ^ 2)

/-- Definitional expansion of `photonHamiltonian1D`. -/
theorem photonHamiltonian1D_def (ωp k : ℝ) :
    photonHamiltonian1D ωp k = Real.sqrt (k ^ 2 + ωp ^ 2) := by rfl

/-- Underdense approximation `ω_approx(k) = |k| + ω_p^2 / (2 |k|)` to the 1D photon
Hamiltonian. -/
noncomputable def underdenseHamiltonian1D (ωp k : ℝ) : ℝ :=
  |k| + ωp ^ 2 / (2 * |k|)

/-- Definitional expansion of `underdenseHamiltonian1D`. -/
theorem underdenseHamiltonian1D_def (ωp k : ℝ) :
    underdenseHamiltonian1D ωp k = |k| + ωp ^ 2 / (2 * |k|) := by rfl

private theorem sqrt_add_sq_le_underdense {a ωp : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + ωp ^ 2) ≤ a + ωp ^ 2 / (2 * a) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hrem : 0 ≤ (ωp ^ 2 / (2 * a)) ^ 2 := sq_nonneg _
  have hmul : 2 * a * (ωp ^ 2 / (2 * a)) = ωp ^ 2 := mul_div_cancel₀ _ (by positivity)
  nlinarith

private theorem underdense_sub_sqrt_le {a ωp : ℝ} (ha : 0 < a) :
    a + ωp ^ 2 / (2 * a) - Real.sqrt (a ^ 2 + ωp ^ 2) ≤ ωp ^ 4 / (8 * a ^ 3) := by
  have hk2 : 0 < a ^ 2 + ωp ^ 2 := by positivity
  have hlower : a ≤ Real.sqrt (a ^ 2 + ωp ^ 2) := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ ≤ Real.sqrt (a ^ 2 + ωp ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ωp))
  have hsum : 2 * a ≤ a + ωp ^ 2 / (2 * a) + Real.sqrt (a ^ 2 + ωp ^ 2) := by
    have h1 : a ≤ a + ωp ^ 2 / (2 * a) := le_add_of_nonneg_right (by positivity)
    linarith
  have hdiff_sq :
      (a + ωp ^ 2 / (2 * a)) ^ 2 - (Real.sqrt (a ^ 2 + ωp ^ 2)) ^ 2 =
        ωp ^ 4 / (4 * a ^ 2) := by
    rw [Real.sq_sqrt hk2.le]
    field_simp [ha.ne']
    ring
  have hnonneg : 0 ≤ a + ωp ^ 2 / (2 * a) - Real.sqrt (a ^ 2 + ωp ^ 2) :=
    sub_nonneg.mpr (sqrt_add_sq_le_underdense ha)
  have hprod :
      (a + ωp ^ 2 / (2 * a) - Real.sqrt (a ^ 2 + ωp ^ 2)) *
        (a + ωp ^ 2 / (2 * a) + Real.sqrt (a ^ 2 + ωp ^ 2)) = ωp ^ 4 / (4 * a ^ 2) := by
    linarith [hdiff_sq]
  rw [le_div_iff₀ (by positivity)]
  have h1 : (a + ωp ^ 2 / (2 * a) - Real.sqrt (a ^ 2 + ωp ^ 2)) * (2 * a) ≤
      ωp ^ 4 / (4 * a ^ 2) := by
    calc (a + ωp ^ 2 / (2 * a) - Real.sqrt (a ^ 2 + ωp ^ 2)) * (2 * a)
        ≤ (a + ωp ^ 2 / (2 * a) - Real.sqrt (a ^ 2 + ωp ^ 2)) *
            (a + ωp ^ 2 / (2 * a) + Real.sqrt (a ^ 2 + ωp ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hnonneg
      _ = ωp ^ 4 / (4 * a ^ 2) := hprod
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * a ^ 2)
  rw [div_mul_cancel₀ _ (by positivity)] at h2
  linarith

/-- The underdense approximation upper-bounds the exact dispersion frequency `√(k^2 + ω_p^2)`. -/
theorem sub_photonHamiltonian1D_nonneg (ωp : ℝ) {k : ℝ} (hk : k ≠ 0) :
    0 ≤ underdenseHamiltonian1D ωp k - photonHamiltonian1D ωp k := by
  rw [underdenseHamiltonian1D_def, photonHamiltonian1D_def, sub_nonneg]
  have hkpos : 0 < |k| := abs_pos.mpr hk
  simpa [sq_abs] using sqrt_add_sq_le_underdense (ωp := ωp) hkpos

/-- Fourth-order error bound `ω_approx(k) - ω(k) ≤ ω_p^4 / (8 |k|^3)` in the underdense
regime. -/
theorem sub_photonHamiltonian1D_le (ωp : ℝ) {k : ℝ} (hk : k ≠ 0) :
    underdenseHamiltonian1D ωp k - photonHamiltonian1D ωp k ≤ ωp ^ 4 / (8 * |k| ^ 3) := by
  rw [underdenseHamiltonian1D_def, photonHamiltonian1D_def]
  have hkpos : 0 < |k| := abs_pos.mpr hk
  simpa [sq_abs] using underdense_sub_sqrt_le (ωp := ωp) hkpos

/-- Group velocity `∂ω / ∂k = k / ω` for the 1D quasi-photon Hamiltonian. -/
theorem hasDerivAt_photonHamiltonian1D_k {ωp k : ℝ} (hpos : 0 < k ^ 2 + ωp ^ 2) :
    HasDerivAt (fun q ↦ photonHamiltonian1D ωp q) (k / photonHamiltonian1D ωp k) k := by
  have hfun : (fun q ↦ photonHamiltonian1D ωp q) = fun q ↦ Real.sqrt (q ^ 2 + ωp ^ 2) := by
    ext q; exact photonHamiltonian1D_def ωp q
  rw [hfun]
  have hinner : HasDerivAt (fun q : ℝ ↦ q ^ 2 + ωp ^ 2) (2 * k) k := by
    simpa using (hasDerivAt_pow 2 k).add_const (ωp ^ 2)
  have hsqrt := hinner.sqrt hpos.ne'
  convert hsqrt using 1
  rw [photonHamiltonian1D_def]
  field_simp [Real.sqrt_pos.mpr hpos]

/-- 3D quasi-photon Hamiltonian `ω(r, k, t) = √(‖k‖^2 + ω_p(r, t)^2)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def photonHamiltonian3D (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.sqrt (‖k‖ ^ 2 + (ωp r t) ^ 2)

/-- Definitional expansion of `photonHamiltonian3D`. -/
theorem photonHamiltonian3D_def (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    photonHamiltonian3D ωp r k t = Real.sqrt (‖k‖ ^ 2 + (ωp r t) ^ 2) := by rfl

/-- 3D underdense approximation `‖k‖ + ω_p(r, t)^2 / (2 ‖k‖)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def underdenseHamiltonian3D (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ‖k‖ + (ωp r t) ^ 2 / (2 * ‖k‖)

/-- Definitional expansion of `underdenseHamiltonian3D`. -/
theorem underdenseHamiltonian3D_def (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    underdenseHamiltonian3D ωp r k t = ‖k‖ + (ωp r t) ^ 2 / (2 * ‖k‖) := by rfl

/-- Nonnegativity of the 3D underdense approximation error. -/
theorem sub_photonHamiltonian3D_nonneg (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) {k : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) (t : ℝ) :
    0 ≤ underdenseHamiltonian3D ωp r k t - photonHamiltonian3D ωp r k t := by
  rw [underdenseHamiltonian3D_def, photonHamiltonian3D_def, sub_nonneg]
  exact sqrt_add_sq_le_underdense (norm_pos_iff.mpr hk)

/-- Fourth-order error bound for the 3D underdense approximation on `EuclideanSpace ℝ (Fin 3)`. -/
theorem sub_photonHamiltonian3D_le (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) {k : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) (t : ℝ) :
    underdenseHamiltonian3D ωp r k t - photonHamiltonian3D ωp r k t ≤
      (ωp r t) ^ 4 / (8 * ‖k‖ ^ 3) := by
  rw [underdenseHamiltonian3D_def, photonHamiltonian3D_def]
  exact underdense_sub_sqrt_le (norm_pos_iff.mpr hk)

/-- Fréchet derivative of the 3D quasi-photon Hamiltonian with respect to wavevector `k`:
`D_k ω(r, k, t) = (1 / ω) k·`. -/
theorem hasFDerivAt_photonHamiltonian3D_k (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hpos : 0 < ‖k‖ ^ 2 + (ωp r t) ^ 2) :
    HasFDerivAt (fun q ↦ photonHamiltonian3D ωp r q t)
      ((1 / photonHamiltonian3D ωp r k t) • innerSL ℝ k) k := by
  have hfun : (fun q ↦ photonHamiltonian3D ωp r q t) =
      fun q ↦ Real.sqrt (‖q‖ ^ 2 + (ωp r t) ^ 2) := by
    ext q; exact photonHamiltonian3D_def ωp r q t
  rw [hfun]
  have hnormSq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖q‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ k) k := by
    convert (hasStrictFDerivAt_norm_sq k).hasFDerivAt using 1
    simp [two_smul]
  have hadd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ ‖q‖ ^ 2 + (ωp r t) ^ 2)
      ((2 : ℝ) • innerSL ℝ k) k :=
    hnormSq.add_const ((ωp r t) ^ 2)
  have hsqrt := hadd.sqrt hpos.ne'
  convert hsqrt using 1
  ext v
  rw [photonHamiltonian3D_def]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [Real.sqrt_pos.mpr hpos]

/-! ### Ray-Tracing Equations, Conservation, Liouville Flow, and Vlasov Transport -/

/-- Geometric-optics Hamiltonian ray-tracing equations in 3D phase space on
`EuclideanSpace ℝ (Fin 3)`: `dr/dt = k / ω` and `dk/dt = -(ω_p / ω) ∇_r ω_p`. -/
def IsRayTrajectory3D (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t, ∃ grad_ωp : EuclideanSpace ℝ (Fin 3),
    HasFDerivAt (fun x ↦ ωp x t) (innerSL ℝ grad_ωp) (r t) ∧
    HasDerivAt r ((1 / photonHamiltonian3D ωp (r t) (k t) t) • k t) t ∧
    HasDerivAt k (-(ωp (r t) t / photonHamiltonian3D ωp (r t) (k t) t) • grad_ωp) t

/-- Definitional characterization of `IsRayTrajectory3D`. -/
theorem isRayTrajectory3D_iff (ωp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r k : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRayTrajectory3D ωp r k ↔
      ∀ t, ∃ grad_ωp : EuclideanSpace ℝ (Fin 3),
        HasFDerivAt (fun x ↦ ωp x t) (innerSL ℝ grad_ωp) (r t) ∧
        HasDerivAt r ((1 / photonHamiltonian3D ωp (r t) (k t) t) • k t) t ∧
        HasDerivAt k (-(ωp (r t) t / photonHamiltonian3D ωp (r t) (k t) t) • grad_ωp) t := by
  rfl

/-- Geometric-optics Hamiltonian ray-tracing equations in 1D phase space. -/
def IsRayTrajectory1D (ωp : ℝ → ℝ → ℝ) (z k : ℝ → ℝ) : Prop :=
  ∀ t, ∃ dωp_dz : ℝ,
    HasDerivAt (fun x ↦ ωp x t) dωp_dz (z t) ∧
    HasDerivAt z (k t / photonHamiltonian1D (ωp (z t) t) (k t)) t ∧
    HasDerivAt k (-(ωp (z t) t * dωp_dz) / photonHamiltonian1D (ωp (z t) t) (k t)) t

/-- In a stationary 3D medium (`∂_t ω_p = 0`), the quasi-photon frequency `ω(r(t), k(t))` is
strictly conserved along every geometric-optics ray trajectory. -/
theorem hamiltonian_const_along_autonomous_ray3D
    {ωp : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hray : IsRayTrajectory3D (fun x _ ↦ ωp x) r k)
    (hpos : ∀ t, 0 < ‖k t‖ ^ 2 + (ωp (r t)) ^ 2) :
    ∀ t, HasDerivAt (fun s ↦ photonHamiltonian3D (fun x _ ↦ ωp x) (r s) (k s) s) 0 t := by
  intro t
  obtain ⟨grad_ωp, hωp, hr, hk⟩ := hray t
  have hfun : (fun s ↦ photonHamiltonian3D (fun x _ ↦ ωp x) (r s) (k s) s) =
      fun s ↦ Real.sqrt (‖k s‖ ^ 2 + (ωp (r s)) ^ 2) := by
    ext s; exact photonHamiltonian3D_def (fun x _ ↦ ωp x) (r s) (k s) s
  rw [hfun]
  have hωp_t : HasDerivAt (fun s ↦ ωp (r s))
      ⟪grad_ωp, (1 / photonHamiltonian3D (fun x _ ↦ ωp x) (r t) (k t) t) • k t⟫ t := by
    have hd : HasDerivAt (fun s ↦ ωp (r s))
        ((innerSL ℝ grad_ωp)
          ((1 / photonHamiltonian3D (fun x _ ↦ ωp x) (r t) (k t) t) • k t)) t :=
      hωp.comp_hasDerivAt t hr
    rwa [innerSL_apply_apply] at hd
  have hk2 : HasDerivAt (fun s ↦ ‖k s‖ ^ 2)
      ((2 : ℝ) * ⟪k t, -(ωp (r t) / photonHamiltonian3D (fun x _ ↦ ωp x) (r t) (k t) t) •
        grad_ωp⟫) t :=
    hk.norm_sq
  have hω2 : HasDerivAt (fun s ↦ (ωp (r s)) ^ 2)
      (2 * ωp (r t) *
        ⟪grad_ωp, (1 / photonHamiltonian3D (fun x _ ↦ ωp x) (r t) (k t) t) • k t⟫) t := by
    have hsq : (fun s ↦ (ωp (r s)) ^ 2) = fun s ↦ ωp (r s) * ωp (r s) := by
      ext s; ring
    rw [hsq]
    convert hωp_t.mul hωp_t using 1
    ring
  have hsum := hk2.add hω2
  have hzero :
      (2 : ℝ) * ⟪k t, -(ωp (r t) / photonHamiltonian3D (fun x _ ↦ ωp x) (r t) (k t) t) •
        grad_ωp⟫ +
      2 * ωp (r t) *
        ⟪grad_ωp, (1 / photonHamiltonian3D (fun x _ ↦ ωp x) (r t) (k t) t) • k t⟫ = 0 := by
    rw [inner_smul_right, inner_smul_right, real_inner_comm (k t) grad_ωp]
    ring
  rw [hzero] at hsum
  have hsqrt := hsum.sqrt (hpos t).ne'
  convert hsqrt using 1
  simp

/-- In a stationary 1D medium (`∂_t ω_p = 0`), the quasi-photon frequency `ω(z(t), k(t))` is
strictly conserved along every geometric-optics ray trajectory. -/
theorem hamiltonian_const_along_autonomous_ray1D
    {ωp : ℝ → ℝ} {z k : ℝ → ℝ}
    (hray : IsRayTrajectory1D (fun x _ ↦ ωp x) z k)
    (hpos : ∀ t, 0 < k t ^ 2 + (ωp (z t)) ^ 2) :
    ∀ t, HasDerivAt (fun s ↦ photonHamiltonian1D (ωp (z s)) (k s)) 0 t := by
  intro t
  obtain ⟨dωp_dz, hωp, hz, hk⟩ := hray t
  have hfun : (fun s ↦ photonHamiltonian1D (ωp (z s)) (k s)) =
      fun s ↦ Real.sqrt (k s ^ 2 + (ωp (z s)) ^ 2) := by
    ext s; exact photonHamiltonian1D_def (ωp (z s)) (k s)
  rw [hfun]
  have hωp_t : HasDerivAt (fun s ↦ ωp (z s))
      (dωp_dz * (k t / photonHamiltonian1D (ωp (z t)) (k t))) t :=
    hωp.comp t hz
  have hk2 : HasDerivAt (fun s ↦ k s ^ 2)
      (2 * k t * (-(ωp (z t) * dωp_dz) / photonHamiltonian1D (ωp (z t)) (k t))) t := by
    have hsq : (fun s ↦ k s ^ 2) = fun s ↦ k s * k s := by ext s; ring
    rw [hsq]
    convert hk.mul hk using 1
    ring
  have hω2 : HasDerivAt (fun s ↦ (ωp (z s)) ^ 2)
      (2 * ωp (z t) * (dωp_dz * (k t / photonHamiltonian1D (ωp (z t)) (k t)))) t := by
    have hsq : (fun s ↦ (ωp (z s)) ^ 2) = fun s ↦ ωp (z s) * ωp (z s) := by ext s; ring
    rw [hsq]
    convert hωp_t.mul hωp_t using 1
    ring
  have hsum := hk2.add hω2
  have hzero : 2 * k t * (-(ωp (z t) * dωp_dz) / photonHamiltonian1D (ωp (z t)) (k t)) +
      2 * ωp (z t) * (dωp_dz * (k t / photonHamiltonian1D (ωp (z t)) (k t))) = 0 := by
    ring
  rw [hzero] at hsum
  have hsqrt := hsum.sqrt (hpos t).ne'
  convert hsqrt using 1
  simp

/-- Liouville phase-space incompressibility in 1D: for `ω(z, k) = √(k^2 + ω_p(z)^2)`, the
phase-space velocity `(v_z, v_k) = (∂_k ω, -∂_z ω)` satisfies `∂_z v_z + ∂_k v_k = 0`. -/
theorem hamiltonian_flow_div_free1D
    {ωp dωp_dz : ℝ → ℝ} {z k : ℝ}
    (hωp : HasDerivAt ωp (dωp_dz z) z)
    (hpos : 0 < k ^ 2 + (ωp z) ^ 2) :
    let vz : ℝ → ℝ → ℝ := fun x q ↦ q / photonHamiltonian1D (ωp x) q
    let vk : ℝ → ℝ → ℝ := fun x q ↦ -(ωp x * dωp_dz x) / photonHamiltonian1D (ωp x) q
    let div_term : ℝ := -(k * ωp z * dωp_dz z) / (photonHamiltonian1D (ωp z) k) ^ 3
    HasDerivAt (fun x ↦ vz x k) div_term z ∧
    HasDerivAt (fun q ↦ vk z q) (-div_term) k := by
  intro vz vk div_term
  have hωpos : 0 < photonHamiltonian1D (ωp z) k := by
    rw [photonHamiltonian1D_def]; exact Real.sqrt_pos.mpr hpos
  have hω_ne : photonHamiltonian1D (ωp z) k ≠ 0 := hωpos.ne'
  have hωx : HasDerivAt (fun x ↦ photonHamiltonian1D (ωp x) k)
      (ωp z * dωp_dz z / photonHamiltonian1D (ωp z) k) z := by
    have hfun : (fun x ↦ photonHamiltonian1D (ωp x) k) =
        fun x ↦ Real.sqrt (k ^ 2 + (ωp x) ^ 2) := by
      ext x; exact photonHamiltonian1D_def (ωp x) k
    rw [hfun]
    have hinner : HasDerivAt (fun x ↦ k ^ 2 + (ωp x) ^ 2) (2 * ωp z * dωp_dz z) z := by
      have hsq : (fun x ↦ k ^ 2 + (ωp x) ^ 2) = fun x ↦ k ^ 2 + ωp x * ωp x := by
        ext x; ring
      rw [hsq]
      convert (hωp.mul hωp).const_add (k ^ 2) using 1
      ring
    convert hinner.sqrt hpos.ne' using 1
    rw [photonHamiltonian1D_def]
    field_simp [Real.sqrt_pos.mpr hpos]
  have hvz : HasDerivAt (fun x ↦ vz x k) div_term z := by
    have hdiv := (hasDerivAt_const z k).div hωx hω_ne
    convert hdiv using 1
    dsimp [div_term]
    field_simp [hω_ne]
    ring
  have hωk : HasDerivAt (fun q ↦ photonHamiltonian1D (ωp z) q)
      (k / photonHamiltonian1D (ωp z) k) k := hasDerivAt_photonHamiltonian1D_k hpos
  have hvk : HasDerivAt (fun q ↦ vk z q) (-div_term) k := by
    have hdiv := (hasDerivAt_const k (-(ωp z * dωp_dz z))).div hωk hω_ne
    convert hdiv using 1
    dsimp [div_term]
    field_simp [hω_ne]
    ring
  exact ⟨hvz, hvk⟩

/-- Liouville phase-space incompressibility in 3D: for each coordinate `i : Fin 3`, the mixed
partials `∂_{r_i} (v_r)_i` and `∂_{k_i} (v_k)_i` of `(∂_k ω, -∇_r ω)` cancel identically. -/
theorem hamiltonian_flow_div_free3D
    {ωp : EuclideanSpace ℝ (Fin 3) → ℝ}
    {grad_ωp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r k : EuclideanSpace ℝ (Fin 3)}
    (hωp : HasFDerivAt ωp (innerSL ℝ (grad_ωp r)) r)
    (hpos : 0 < ‖k‖ ^ 2 + (ωp r) ^ 2) (i : Fin 3) :
    let e_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    let vr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x q ↦ (1 / photonHamiltonian3D (fun p _ ↦ ωp p) x q 0) • q
    let vk : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x q ↦ -(ωp x / photonHamiltonian3D (fun p _ ↦ ωp p) x q 0) • grad_ωp x
    let c_i : ℝ := -(k i * ωp r * grad_ωp r i) /
      (photonHamiltonian3D (fun p _ ↦ ωp p) r k 0) ^ 3
    HasDerivAt (fun s : ℝ ↦ (vr (r + s • e_i) k) i) c_i 0 ∧
    HasDerivAt (fun s : ℝ ↦ (vk r (k + s • e_i)) i) (-c_i) 0 := by
  intro e_i vr vk c_i
  have hωpos : 0 < photonHamiltonian3D (fun p _ ↦ ωp p) r k 0 := by
    rw [photonHamiltonian3D_def]; exact Real.sqrt_pos.mpr hpos
  have hω_ne : photonHamiltonian3D (fun p _ ↦ ωp p) r k 0 ≠ 0 := hωpos.ne'
  have hline_r : HasDerivAt (fun s : ℝ ↦ r + s • e_i) e_i 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add r
  have hωp_r : HasDerivAt (fun s : ℝ ↦ ωp (r + s • e_i)) (grad_ωp r i) 0 := by
    have hωp' : HasFDerivAt ωp (innerSL ℝ (grad_ωp r)) (r + (0 : ℝ) • e_i) := by
      simpa using hωp
    have hd := hωp'.comp_hasDerivAt (0 : ℝ) hline_r
    change HasDerivAt (fun s ↦ ωp (r + s • e_i)) ((innerSL ℝ (grad_ωp r)) e_i) 0 at hd
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul] at hd
    simpa using hd
  have hω_r : HasDerivAt
      (fun s : ℝ ↦ photonHamiltonian3D (fun p _ ↦ ωp p) (r + s • e_i) k 0)
      (ωp r * grad_ωp r i / photonHamiltonian3D (fun p _ ↦ ωp p) r k 0) 0 := by
    have hfun : (fun s : ℝ ↦ photonHamiltonian3D (fun p _ ↦ ωp p) (r + s • e_i) k 0) =
        fun s : ℝ ↦ Real.sqrt (‖k‖ ^ 2 + (ωp (r + s • e_i)) ^ 2) := by
      ext s; exact photonHamiltonian3D_def (fun p _ ↦ ωp p) (r + s • e_i) k 0
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ ↦ ‖k‖ ^ 2 + (ωp (r + s • e_i)) ^ 2)
        (2 * ωp r * grad_ωp r i) 0 := by
      have hsq : (fun s : ℝ ↦ ‖k‖ ^ 2 + (ωp (r + s • e_i)) ^ 2) =
          fun s : ℝ ↦ ‖k‖ ^ 2 + ωp (r + s • e_i) * ωp (r + s • e_i) := by
        ext s; ring
      rw [hsq]
      convert (hωp_r.mul hωp_r).const_add (‖k‖ ^ 2) using 1
      simp only [zero_smul, add_zero]
      ring
    have hpos0 : ‖k‖ ^ 2 + ωp (r + (0 : ℝ) • e_i) ^ 2 ≠ 0 := by simpa using hpos.ne'
    convert hinner.sqrt hpos0 using 1
    rw [photonHamiltonian3D_def]
    simp only [zero_smul, add_zero]
    field_simp [Real.sqrt_pos.mpr hpos]
  have hvr_i : HasDerivAt (fun s : ℝ ↦ (vr (r + s • e_i) k) i) c_i 0 := by
    have hfun : (fun s : ℝ ↦ (vr (r + s • e_i) k) i) =
        fun s : ℝ ↦ k i / photonHamiltonian3D (fun p _ ↦ ωp p) (r + s • e_i) k 0 := by
      ext s; simp [vr, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hfun]
    convert (hasDerivAt_const (0 : ℝ) (k i)).div hω_r (by simpa using hω_ne) using 1
    dsimp [c_i]; simp only [zero_smul, add_zero]; field_simp [hω_ne]; ring
  have hline_k : HasDerivAt (fun s : ℝ ↦ k + s • e_i) e_i 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add k
  have hω_k : HasDerivAt
      (fun s : ℝ ↦ photonHamiltonian3D (fun p _ ↦ ωp p) r (k + s • e_i) 0)
      (k i / photonHamiltonian3D (fun p _ ↦ ωp p) r k 0) 0 := by
    have hfk0 := hasFDerivAt_photonHamiltonian3D_k (fun p _ ↦ ωp p) r k (0 : ℝ) hpos
    have hfk : HasFDerivAt (fun q ↦ photonHamiltonian3D (fun p _ ↦ ωp p) r q 0)
        ((1 / photonHamiltonian3D (fun p _ ↦ ωp p) r k 0) • innerSL ℝ k)
        (k + (0 : ℝ) • e_i) := by
      simpa using hfk0
    have hd := hfk.comp_hasDerivAt (0 : ℝ) hline_k
    change HasDerivAt (fun s ↦ photonHamiltonian3D (fun p _ ↦ ωp p) r (k + s • e_i) 0)
      (((1 / photonHamiltonian3D (fun p _ ↦ ωp p) r k 0) • innerSL ℝ k) e_i) 0 at hd
    rw [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      one_mul, smul_eq_mul, one_div, inv_mul_eq_div] at hd
    simpa using hd
  have hvk_i : HasDerivAt (fun s : ℝ ↦ (vk r (k + s • e_i)) i) (-c_i) 0 := by
    have hfun : (fun s : ℝ ↦ (vk r (k + s • e_i)) i) =
        fun s : ℝ ↦ -(ωp r * grad_ωp r i) /
          photonHamiltonian3D (fun p _ ↦ ωp p) r (k + s • e_i) 0 := by
      ext s
      simp only [vk, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    convert (hasDerivAt_const (0 : ℝ) (-(ωp r * grad_ωp r i))).div hω_k
      (by simpa using hω_ne) using 1
    dsimp [c_i]; simp only [zero_smul, add_zero]; field_simp [hω_ne]; ring
  exact ⟨hvr_i, hvk_i⟩

/-- Local refractive index `η = √(1 - ω_p^2 / ω^2)` of an unmagnetized plasma. -/
noncomputable def refractiveIndex (ωp ω : ℝ) : ℝ :=
  Real.sqrt (1 - ωp ^ 2 / ω ^ 2)

/-- Definitional expansion of `refractiveIndex`. -/
theorem refractiveIndex_def (ωp ω : ℝ) :
    refractiveIndex ωp ω = Real.sqrt (1 - ωp ^ 2 / ω ^ 2) := by rfl

/-- On-shell relation `η = k / ω` for `0 < ω` and `0 ≤ k` satisfying `ω^2 = k^2 + ω_p^2`. -/
theorem refractiveIndex_on_shell {ωp k ω : ℝ} (hω : 0 < ω) (hk : 0 ≤ k)
    (hshell : ω ^ 2 = k ^ 2 + ωp ^ 2) :
    refractiveIndex ωp ω = k / ω := by
  have hnonneg : 0 ≤ 1 - ωp ^ 2 / ω ^ 2 := by
    rw [sub_nonneg, div_le_one (pow_pos hω 2)]
    nlinarith [sq_nonneg k]
  rw [refractiveIndex_def, Real.sqrt_eq_iff_eq_sq hnonneg (div_nonneg hk hω.le)]
  have hω2 : ω ^ 2 ≠ 0 := (pow_pos hω 2).ne'
  field_simp [hω.ne']
  linarith [hshell]

/-- Geometric-optics adiabaticity parameter `(2π / ω)|∂_t ln η| + (2π / k)‖∇ ln η‖`. -/
noncomputable def geomOpticsParam (ω k dt_log_η : ℝ)
    (grad_log_η : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi / ω) * |dt_log_η| + (2 * Real.pi / k) * ‖grad_log_η‖

/-- Definitional expansion of `geomOpticsParam`. -/
theorem geomOpticsParam_def (ω k dt_log_η : ℝ) (grad_log_η : EuclideanSpace ℝ (Fin 3)) :
    geomOpticsParam ω k dt_log_η grad_log_η =
      (2 * Real.pi / ω) * |dt_log_η| + (2 * Real.pi / k) * ‖grad_log_η‖ := by rfl

/-- Collisionless Vlasov / Liouville transport equation in 3D phase space `(r, k, t)` along the
velocity field `(v_r, v_k)`: `∂_t N + v_r · ∇_r N + v_k · ∇_k N = 0`. -/
def IsVlasovSolution3D
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (vr vk : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∀ r k t,
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        N p.1 p.2.1 p.2.2) (r, k, t) ∧
    deriv (fun s ↦ N r k s) t +
      fderiv ℝ (fun x ↦ N x k t) r (vr r k t) +
      fderiv ℝ (fun q ↦ N r q t) k (vk r k t) = 0

private theorem phase3D_directional
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r k dr dk : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hdiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        N p.1 p.2.1 p.2.2) (r, k, t)) :
    fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          N p.1 p.2.1 p.2.2) (r, k, t) (dr, dk, 1) =
      deriv (fun s ↦ N r k s) t +
        fderiv ℝ (fun x ↦ N x k t) r dr +
        fderiv ℝ (fun q ↦ N r q t) k dk := by
  let F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ → ℝ :=
    fun p ↦ N p.1 p.2.1 p.2.2
  let L := fderiv ℝ F (r, k, t)
  have hF : HasFDerivAt F L (r, k, t) := hdiff.hasFDerivAt
  have harg1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x, k, t))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
        ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) r :=
    (hasFDerivAt_id r).prodMk ((hasFDerivAt_const k r).prodMk (hasFDerivAt_const t r))
  have h1 : fderiv ℝ (fun x ↦ N x k t) r dr = L (dr, 0, 0) := by
    have hfx := hF.comp r harg1
    change HasFDerivAt (fun x ↦ N x k t) (L.comp _) r at hfx
    rw [hfx.fderiv]
    simp
  have harg2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ (r, q, t))
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) k :=
    (hasFDerivAt_const r k).prodMk ((hasFDerivAt_id k).prodMk (hasFDerivAt_const t k))
  have h2 : fderiv ℝ (fun q ↦ N r q t) k dk = L (0, dk, 0) := by
    have hfq := hF.comp k harg2
    change HasFDerivAt (fun q ↦ N r q t) (L.comp _) k at hfq
    rw [hfq.fderiv]
    simp
  have h3 : deriv (fun s ↦ N r k s) t = L (0, 0, 1) := by
    have harg3 : HasDerivAt (fun s : ℝ ↦ (r, k, s)) ((0, 0, 1) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ) t :=
      (hasDerivAt_const t r).prodMk ((hasDerivAt_const t k).prodMk (hasDerivAt_id t))
    exact (hF.comp_hasDerivAt t harg3).deriv
  have hvec : (dr, dk, (1 : ℝ)) =
      ((0, 0, 1) + (dr, 0, 0) + (0, dk, 0) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ) := by
    ext <;> simp
  change L (dr, dk, 1) = _
  rw [hvec, map_add, map_add, h1, h2, h3]

private theorem hasDerivAt_phase3D
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {r k : ℝ → EuclideanSpace ℝ (Fin 3)} {dr dk : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r dr t) (hk : HasDerivAt k dk t)
    (hdiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        N p.1 p.2.1 p.2.2) (r t, k t, t)) :
    HasDerivAt (fun s ↦ N (r s) (k s) s)
      (deriv (fun s ↦ N (r t) (k t) s) t +
        fderiv ℝ (fun x ↦ N x (k t) t) (r t) dr +
        fderiv ℝ (fun q ↦ N (r t) q t) (k t) dk) t := by
  have hpath : HasDerivAt (fun s ↦ (r s, k s, s)) (dr, dk, (1 : ℝ)) t :=
    hr.prodMk (hk.prodMk (hasDerivAt_id t))
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hpath
  change HasDerivAt (fun s ↦ N (r s) (k s) s) _ t at hcomp
  rwa [phase3D_directional hdiff] at hcomp

/-- Conservation of a 3D Vlasov solution along every integral curve of `(v_r, v_k)`. -/
theorem hasDerivAt_along_characteristic_of_isVlasovSolution3D
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {vr vk :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {r k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hvlasov : IsVlasovSolution3D N vr vk)
    (hchar : ∀ t, HasDerivAt r (vr (r t) (k t) t) t ∧ HasDerivAt k (vk (r t) (k t) t) t) :
    ∀ t, HasDerivAt (fun s ↦ N (r s) (k s) s) 0 t := by
  intro t
  obtain ⟨hdiff, hpde⟩ := hvlasov (r t) (k t) t
  obtain ⟨hr, hk⟩ := hchar t
  have hd := hasDerivAt_phase3D hr hk hdiff
  rwa [hpde] at hd

/-- Equivalence between the 3D Vlasov PDE and conservation of `N(r(t), k(t), t)` along
local linear characteristics. -/
theorem vlasov3D_iff_const_along_characteristic
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {vr vk :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hdiff : ∀ r k t,
      DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          N p.1 p.2.1 p.2.2) (r, k, t)) :
    IsVlasovSolution3D N vr vk ↔
      ∀ r k t,
        HasDerivAt (fun s ↦ N (r + s • vr r k t) (k + s • vk r k t) (t + s)) 0 0 := by
  have hlin : ∀ r k t,
      HasDerivAt (fun s ↦ N (r + s • vr r k t) (k + s • vk r k t) (t + s))
        (deriv (fun s ↦ N r k s) t +
          fderiv ℝ (fun x ↦ N x k t) r (vr r k t) +
          fderiv ℝ (fun q ↦ N r q t) k (vk r k t)) 0 := by
    intro r k t
    have hr : HasDerivAt (fun s : ℝ ↦ r + s • vr r k t) (vr r k t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vr r k t)).const_add r
    have hk : HasDerivAt (fun s : ℝ ↦ k + s • vk r k t) (vk r k t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vk r k t)).const_add k
    have hpath : HasDerivAt (fun s : ℝ ↦ (r + s • vr r k t, k + s • vk r k t, t + s))
        (vr r k t, vk r k t, (1 : ℝ)) 0 :=
      hr.prodMk (hk.prodMk ((hasDerivAt_id (0 : ℝ)).const_add t))
    have hF : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
        N p.1 p.2.1 p.2.2)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ ↦
          N p.1 p.2.1 p.2.2) (r, k, t))
        (r + (0 : ℝ) • vr r k t, k + (0 : ℝ) • vk r k t, t + (0 : ℝ)) := by
      simpa using (hdiff r k t).hasFDerivAt
    have hcomp := hF.comp_hasDerivAt (0 : ℝ) hpath
    change HasDerivAt (fun s ↦ N (r + s • vr r k t) (k + s • vk r k t) (t + s)) _ 0 at hcomp
    rwa [phase3D_directional (hdiff r k t)] at hcomp
  constructor
  · intro hvlasov r k t
    obtain ⟨_, hpde⟩ := hvlasov r k t
    have h := hlin r k t
    rwa [hpde] at h
  · intro hconst r k t
    exact ⟨hdiff r k t, (hlin r k t).unique (hconst r k t)⟩

/-- Collisionless Vlasov / Liouville transport equation in 1D phase space `(z, k, t)` along the
velocity field `(v_z, v_k)`: `∂_t N + v_z ∂_z N + v_k ∂_k N = 0`. -/
def IsVlasovSolution1D (N vz vk : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ z k t,
    DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ N p.1 p.2.1 p.2.2) (z, k, t) ∧
    deriv (fun s ↦ N z k s) t +
      vz z k t * deriv (fun x ↦ N x k t) z +
      vk z k t * deriv (fun q ↦ N z q t) k = 0

/-- Equivalence between the 1D Vlasov PDE and conservation of `N(z(t), k(t), t)` along
local linear characteristics. -/
theorem vlasov1D_iff_const_along_characteristic
    {N vz vk : ℝ → ℝ → ℝ → ℝ}
    (hdiff : ∀ z k t,
      DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ N p.1 p.2.1 p.2.2) (z, k, t)) :
    IsVlasovSolution1D N vz vk ↔
      ∀ z k t,
        HasDerivAt (fun s ↦ N (z + s * vz z k t) (k + s * vk z k t) (t + s)) 0 0 := by
  have hcomp_deriv : ∀ z k t dz dk,
      HasDerivAt (fun s ↦ N (z + s * dz) (k + s * dk) (t + s))
        (deriv (fun s ↦ N z k s) t +
          dz * deriv (fun x ↦ N x k t) z +
          dk * deriv (fun q ↦ N z q t) k) 0 := by
    intro z k t dz dk
    let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ N p.1 p.2.1 p.2.2
    let L := fderiv ℝ F (z, k, t)
    have hF0 : HasFDerivAt F L (z, k, t) := (hdiff z k t).hasFDerivAt
    have hF : HasFDerivAt F L (z + (0 : ℝ) * dz, k + (0 : ℝ) * dk, t + (0 : ℝ)) := by
      simpa using hF0
    have hz : HasDerivAt (fun s : ℝ ↦ z + s * dz) dz 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dz).const_add z
    have hk : HasDerivAt (fun s : ℝ ↦ k + s * dk) dk 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dk).const_add k
    have ht : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add t
    have hpath : HasDerivAt (fun s : ℝ ↦ (z + s * dz, k + s * dk, t + s))
        (dz, dk, (1 : ℝ)) 0 :=
      hz.prodMk (hk.prodMk ht)
    have hcomp := hF.comp_hasDerivAt (0 : ℝ) hpath
    change HasDerivAt (fun s ↦ N (z + s * dz) (k + s * dk) (t + s)) (L (dz, dk, 1)) 0 at hcomp
    have h1 : deriv (fun x ↦ N x k t) z = L (1, 0, 0) := by
      have ha : HasDerivAt (fun x : ℝ ↦ (x, k, t)) ((1, 0, 0) : ℝ × ℝ × ℝ) z :=
        (hasDerivAt_id z).prodMk ((hasDerivAt_const z k).prodMk (hasDerivAt_const z t))
      exact (hF0.comp_hasDerivAt z ha).deriv
    have h2 : deriv (fun q ↦ N z q t) k = L (0, 1, 0) := by
      have ha : HasDerivAt (fun q : ℝ ↦ (z, q, t)) ((0, 1, 0) : ℝ × ℝ × ℝ) k :=
        (hasDerivAt_const k z).prodMk ((hasDerivAt_id k).prodMk (hasDerivAt_const k t))
      exact (hF0.comp_hasDerivAt k ha).deriv
    have h3 : deriv (fun s ↦ N z k s) t = L (0, 0, 1) := by
      have ha : HasDerivAt (fun s : ℝ ↦ (z, k, s)) ((0, 0, 1) : ℝ × ℝ × ℝ) t :=
        (hasDerivAt_const t z).prodMk ((hasDerivAt_const t k).prodMk (hasDerivAt_id t))
      exact (hF0.comp_hasDerivAt t ha).deriv
    have hvec : (dz, dk, (1 : ℝ)) =
        (0, 0, 1) + dz • (1, 0, 0) + dk • (0, 1, 0) := by
      ext <;> simp
    have heq : L (dz, dk, 1) =
        deriv (fun s ↦ N z k s) t +
          dz * deriv (fun x ↦ N x k t) z +
          dk * deriv (fun q ↦ N z q t) k := by
      rw [hvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2, h3]
    rwa [heq] at hcomp
  constructor
  · intro hvlasov z k t
    obtain ⟨_, hpde⟩ := hvlasov z k t
    have h := hcomp_deriv z k t (vz z k t) (vk z k t)
    rwa [hpde] at h
  · intro hconst z k t
    refine ⟨hdiff z k t, ?_⟩
    exact (hcomp_deriv z k t (vz z k t) (vk z k t)).unique (hconst z k t)

/-! ### Wigner Distribution, Photon Phase-Space Density, Marginals, and Energy -/

/-- 1D Wigner distribution `ℱ(x, k) = ∫ E(x - s/2) E*(x + s/2) e^{i k s} ds`. -/
noncomputable def wignerDist1D (E : ℝ → ℂ) (x k : ℝ) : ℂ :=
  ∫ s : ℝ, E (x - s / 2) * star (E (x + s / 2)) * Complex.exp (Complex.I * k * s)

/-- Definitional expansion of `wignerDist1D`. -/
theorem wignerDist1D_def (E : ℝ → ℂ) (x k : ℝ) :
    wignerDist1D E x k =
      ∫ s : ℝ, E (x - s / 2) * star (E (x + s / 2)) * Complex.exp (Complex.I * k * s) := by
  rfl

/-- Hermitian conjugate symmetry of the 1D Wigner integrand under `s ↦ -s`. -/
theorem wignerKernel1D_neg (E : ℝ → ℂ) (x k s : ℝ) :
    E (x - (-s) / 2) * star (E (x + (-s) / 2)) * Complex.exp (Complex.I * k * (-s : ℝ)) =
      star (E (x - s / 2) * star (E (x + s / 2)) * Complex.exp (Complex.I * k * s)) := by
  have h1 : x - (-s) / 2 = x + s / 2 := by ring
  have h2 : x + (-s) / 2 = x - s / 2 := by ring
  rw [h1, h2]
  simp only [star_mul, Complex.star_def, starRingEnd_self_apply, ← Complex.exp_conj]
  have hexp : starRingEnd ℂ (Complex.I * (k : ℂ) * (s : ℂ)) =
      Complex.I * (k : ℂ) * ((-s : ℝ) : ℂ) := by
    simp [mul_comm, mul_left_comm]
  rw [hexp]
  ring

/-- The 1D Wigner distribution `wignerDist1D E x k` is purely real (`Im ℱ = 0`). -/
theorem wignerDist1D_im_eq_zero (E : ℝ → ℂ) (x k : ℝ) :
    (wignerDist1D E x k).im = 0 := by
  rw [wignerDist1D_def]
  set f : ℝ → ℂ := fun s ↦ E (x - s / 2) * star (E (x + s / 2)) * Complex.exp (Complex.I * k * s)
  have hneg : (∫ s : ℝ, f (-s)) = ∫ s : ℝ, f s := MeasureTheory.integral_neg_eq_self f _
  have hconj : (∫ s : ℝ, f s) = starRingEnd ℂ (∫ s : ℝ, f s) := by
    calc ∫ s : ℝ, f s
        = ∫ s : ℝ, f (-s) := hneg.symm
      _ = ∫ s : ℝ, starRingEnd ℂ (f s) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          exact wignerKernel1D_neg E x k s
      _ = starRingEnd ℂ (∫ s : ℝ, f s) := by simpa using integral_conj (f := f)
  have him : (∫ s : ℝ, f s).im = -(∫ s : ℝ, f s).im := by
    conv_lhs => rw [hconj]
    simp
  linarith

/-- 3D Wigner distribution `ℱ(r, k) = ∫ (E(r - s/2) · E*(r + s/2)) e^{i k · s} d^3s` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def wignerDist3D (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (r k : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ s : EuclideanSpace ℝ (Fin 3),
    (∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)) *
      Complex.exp (Complex.I * (⟪k, s⟫ : ℂ))

/-- Definitional expansion of `wignerDist3D`. -/
theorem wignerDist3D_def (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (r k : EuclideanSpace ℝ (Fin 3)) :
    wignerDist3D E r k =
      ∫ s : EuclideanSpace ℝ (Fin 3),
        (∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)) *
          Complex.exp (Complex.I * (⟪k, s⟫ : ℂ)) := by rfl

/-- The 3D Wigner distribution `wignerDist3D E r k` is purely real (`Im ℱ = 0`). -/
theorem wignerDist3D_im_eq_zero (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (r k : EuclideanSpace ℝ (Fin 3)) :
    (wignerDist3D E r k).im = 0 := by
  rw [wignerDist3D_def]
  set f : EuclideanSpace ℝ (Fin 3) → ℂ := fun s ↦
    (∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)) *
      Complex.exp (Complex.I * (⟪k, s⟫ : ℂ))
  have hneg : (∫ s : EuclideanSpace ℝ (Fin 3), f (-s)) =
      ∫ s : EuclideanSpace ℝ (Fin 3), f s :=
    MeasureTheory.integral_neg_eq_self f _
  have hconj : (∫ s, f s) = starRingEnd ℂ (∫ s, f s) := by
    calc ∫ s, f s
        = ∫ s, f (-s) := hneg.symm
      _ = ∫ s, starRingEnd ℂ (f s) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp [f]
          have h1 : r - (1 / 2 : ℝ) • (-s) = r + (1 / 2 : ℝ) • s := by
            rw [smul_neg, sub_neg_eq_add]
          have h2 : r + (1 / 2 : ℝ) • (-s) = r - (1 / 2 : ℝ) • s := by
            rw [smul_neg, ← sub_eq_add_neg]
          rw [h1, h2]
          simp only [map_mul, map_sum, starRingEnd_self_apply,
            ← Complex.exp_conj, inner_neg_right, Complex.ofReal_neg]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          · congr 1
            simp
      _ = starRingEnd ℂ (∫ s, f s) := by simpa using integral_conj (f := f)
  have him : (∫ s, f s).im = -(∫ s, f s).im := by
    conv_lhs => rw [hconj]
    simp
  linarith

/-- 1D photon phase-space density `N(x, k) = (1 / (8 ℏ)) (∂D/∂ω) Re ℱ(x, k)`. -/
noncomputable def photonDensity1D (hbar dD_dω : ℝ) (E : ℝ → ℂ) (x k : ℝ) : ℝ :=
  (1 / (8 * hbar)) * dD_dω * (wignerDist1D E x k).re

/-- Definitional expansion of `photonDensity1D`. -/
theorem photonDensity1D_def (hbar dD_dω : ℝ) (E : ℝ → ℂ) (x k : ℝ) :
    photonDensity1D hbar dD_dω E x k =
      (1 / (8 * hbar)) * dD_dω * (wignerDist1D E x k).re := by rfl

/-- 3D photon phase-space density `N(r, k) = (1 / (8 ℏ)) (∂D/∂ω) Re ℱ(r, k)`. -/
noncomputable def photonDensity3D (hbar dD_dω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (r k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (8 * hbar)) * dD_dω * (wignerDist3D E r k).re

/-- Definitional expansion of `photonDensity3D`. -/
theorem photonDensity3D_def (hbar dD_dω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (r k : EuclideanSpace ℝ (Fin 3)) :
    photonDensity3D hbar dD_dω E r k =
      (1 / (8 * hbar)) * dD_dω * (wignerDist3D E r k).re := by rfl

/-- 1D spatial intensity marginal `|E(x)|^2 = [(1 / (8 ℏ)) (∂D/∂ω)]⁻¹ ∫ N(x, k) dk / (2π)`. -/
noncomputable def pulseEnvelopeSq1D (hbar dD_dω : ℝ) (N : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ k : ℝ, N x k / (2 * Real.pi)

/-- 1D spectral intensity marginal
`|Ê(k)|^2 = [(1 / (8 ℏ)) (∂D/∂ω)]⁻¹ ∫ N(x, k) dx / (2π)`. -/
noncomputable def pulseSpectrumSq1D (hbar dD_dω : ℝ) (N : ℝ → ℝ → ℝ) (k : ℝ) : ℝ :=
  ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ x : ℝ, N x k / (2 * Real.pi)

/-- Definitional expansion of `pulseEnvelopeSq1D`. -/
theorem pulseEnvelopeSq1D_def (hbar dD_dω : ℝ) (N : ℝ → ℝ → ℝ) (x : ℝ) :
    pulseEnvelopeSq1D hbar dD_dω N x =
      ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ k : ℝ, N x k / (2 * Real.pi) := by rfl

/-- Definitional expansion of `pulseSpectrumSq1D`. -/
theorem pulseSpectrumSq1D_def (hbar dD_dω : ℝ) (N : ℝ → ℝ → ℝ) (k : ℝ) :
    pulseSpectrumSq1D hbar dD_dω N k =
      ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ x : ℝ, N x k / (2 * Real.pi) := by rfl

private theorem marginal_integral_re_eq {E : Type*} [MeasurableSpace E]
    {μ : MeasureTheory.Measure E} {hbar dD_dω D r : ℝ} (hh : hbar ≠ 0) (hd : dD_dω ≠ 0)
    (hD : D ≠ 0) {w : E → ℂ} (hw : MeasureTheory.Integrable w μ)
    (hc : (∫ p, w p ∂μ) = (r : ℂ)) :
    ((1 / (8 * hbar)) * dD_dω)⁻¹ *
        ∫ p, ((1 / (8 * hbar)) * dD_dω * (w p).re) / D ∂μ = D⁻¹ * r := by
  have hre : (∫ p, (w p).re ∂μ) = r := by
    have h1 := congrArg Complex.re hc
    change Complex.reCLM (∫ p, w p ∂μ) = (r : ℂ).re at h1
    rw [← Complex.reCLM.integral_comp_comm hw] at h1
    simpa using h1
  have hfac : (1 / (8 * hbar)) * dD_dω ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (mul_ne_zero (by norm_num) hh)) hd
  calc ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ p, ((1 / (8 * hbar)) * dD_dω * (w p).re) / D ∂μ
      = ((1 / (8 * hbar)) * dD_dω)⁻¹ *
          ∫ p, ((1 / (8 * hbar)) * dD_dω / D) * (w p).re ∂μ := by
        refine congrArg _ (MeasureTheory.integral_congr_ae
          (Filter.Eventually.of_forall fun p ↦ ?_))
        ring
    _ = ((1 / (8 * hbar)) * dD_dω)⁻¹ *
          (((1 / (8 * hbar)) * dD_dω / D) * ∫ p, (w p).re ∂μ) := by
        rw [MeasureTheory.integral_const_mul]
    _ = D⁻¹ * r := by rw [hre]; field_simp [hfac, hD]

private theorem norm_inv_sqrt_mul_sq {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    ‖(1 / Real.sqrt a : ℂ) * z‖ ^ 2 = a⁻¹ * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow _ _ 2, Complex.norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div, inv_pow, Real.sq_sqrt ha]

/-- Exact 1D spatial intensity marginal identity: integrating
`photonDensity1D` over `dk / (2π)` recovers `‖E x‖^2`. -/
theorem pulseEnvelopeSq1D_eq_normSq {hbar dD_dω : ℝ} (hh : hbar ≠ 0) (hd : dD_dω ≠ 0)
    (E : ℝ → ℂ) (x : ℝ)
    (hg_int : MeasureTheory.Integrable (fun s : ℝ ↦ E (x - s / 2) * star (E (x + s / 2))))
    (hFg_int : MeasureTheory.Integrable
      (𝓕 (fun s : ℝ ↦ E (x - s / 2) * star (E (x + s / 2)))))
    (hg_cont : ContinuousAt (fun s : ℝ ↦ E (x - s / 2) * star (E (x + s / 2))) 0) :
    pulseEnvelopeSq1D hbar dD_dω (photonDensity1D hbar dD_dω E) x = ‖E x‖ ^ 2 := by
  set g : ℝ → ℂ := fun s ↦ E (x - s / 2) * star (E (x + s / 2))
  have hinv := hg_int.fourierInv_fourier_eq hFg_int hg_cont
  have hg0 : g 0 = ((‖E x‖ ^ 2 : ℝ) : ℂ) := by
    simp [g, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hw_eq : ∀ u : ℝ, wignerDist1D E x ((-2 * Real.pi) * u) = 𝓕 g u := by
    intro u
    rw [wignerDist1D_def, Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [g, smul_eq_mul, mul_comm (Complex.exp _)]
    congr 2; push_cast; ring
  have hw_fun : (fun u ↦ wignerDist1D E x ((-2 * Real.pi) * u)) = fun u ↦ 𝓕 g u := funext hw_eq
  have hint_c : ∫ k : ℝ, wignerDist1D E x k =
      ((2 * Real.pi * ‖E x‖ ^ 2 : ℝ) : ℂ) := by
    have hscale :
        ∫ u : ℝ, wignerDist1D E x ((-2 * Real.pi) * u) =
          |(-2 * Real.pi)⁻¹| • ∫ k : ℝ, wignerDist1D E x k :=
      MeasureTheory.Measure.integral_comp_mul_left (fun k ↦ wignerDist1D E x k) (-2 * Real.pi)
    have hlhs : ∫ u : ℝ, wignerDist1D E x ((-2 * Real.pi) * u) = ((‖E x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw_fun]
      have h' := hinv; rw [Real.fourierInv_eq', hg0] at h'; simpa using h'
    rw [hlhs] at hscale
    have hpi : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, abs_of_neg (by linarith [Real.pi_pos])]; ring
    have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; ring
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hpi, Complex.real_smul, hcast] at hscale
    calc ∫ k : ℝ, wignerDist1D E x k
        = (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ k : ℝ, wignerDist1D E x k) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
      _ = ((2 * Real.pi * ‖E x‖ ^ 2 : ℝ) : ℂ) := by rw [← hscale]; push_cast; ring
  have hint_int : MeasureTheory.Integrable (fun k : ℝ ↦ wignerDist1D E x k) :=
    (MeasureTheory.integrable_comp_mul_left_iff (fun k ↦ wignerDist1D E x k)
      (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Real.pi_ne_zero)).mp (hw_fun ▸ hFg_int)
  rw [pulseEnvelopeSq1D_def]
  simp_rw [photonDensity1D_def]
  rw [marginal_integral_re_eq hh hd (by positivity) hint_int hint_c,
    inv_mul_cancel_left₀ (by positivity)]

/-- Exact 1D spectral intensity marginal identity: under the unitary
Fourier convention `Ê(k) = (2π)^{-1/2} ∫ E(x) e^{-i k x} dx`, integrating `photonDensity1D` over
`dx / (2π)` recovers `‖Ê(k)‖^2`. -/
theorem pulseSpectrumSq1D_eq_normSq_fourier {hbar dD_dω : ℝ} (hh : hbar ≠ 0) (hd : dD_dω ≠ 0)
    (E : ℝ → ℂ) (k : ℝ) (hE : MeasureTheory.Integrable E) :
    pulseSpectrumSq1D hbar dD_dω (photonDensity1D hbar dD_dω E) k =
      ‖(1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ x : ℝ, E x * Complex.exp (-Complex.I * k * x)‖ ^ 2 := by
  let Teq : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0 - v 1 / 2, v 0 + v 1 / 2]
      invFun := fun u ↦ ![(u 0 + u 1) / 2, u 1 - u 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Teq.toLinearMap
  have hdetT : LinearMap.det T = 1 := by
    rw [← LinearMap.det_toMatrix' T, Matrix.det_fin_two]; simp [T, Teq]; ring
  have hmpT : MeasureTheory.MeasurePreserving T MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨(T.continuous_of_finiteDimensional).measurable, ?_⟩
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (by rw [hdetT]; exact one_ne_zero)]
    simp [hdetT]
  let e := MeasureTheory.volume_preserving_finTwoArrow ℝ
  let Φ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    Teq.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
      (@MeasurableEquiv.finTwoArrow ℝ _)
  have hmp : MeasureTheory.MeasurePreserving Φ MeasureTheory.volume MeasureTheory.volume :=
    e.comp hmpT
  have hΦ : ∀ v : Fin 2 → ℝ, Φ v = (v 0 - v 1 / 2, v 0 + v 1 / 2) := fun _ ↦ rfl
  let φ : ℝ × ℝ → ℂ := fun q ↦
    (E q.1 * Complex.exp (-Complex.I * k * q.1)) *
      star (E q.2 * Complex.exp (-Complex.I * k * q.2))
  have hE1 : MeasureTheory.Integrable (fun u : ℝ ↦ E u * Complex.exp (-Complex.I * k * u)) := by
    have hmul : (fun u : ℝ ↦ E u * Complex.exp (-Complex.I * k * u)) =
        fun u : ℝ ↦ Complex.exp (-Complex.I * k * u) * E u := by ext u; ring
    rw [hmul]
    refine hE.bdd_mul (c := 1) (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [show (-Complex.I * (k : ℂ) * (u : ℂ)) = (-(k * u) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hE1_star : MeasureTheory.Integrable
      (fun v : ℝ ↦ star (E v * Complex.exp (-Complex.I * k * v))) := by
    simpa [Complex.star_def, Complex.conjCLE_apply] using
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hE1
  have hφ_int : MeasureTheory.Integrable φ := hE1.mul_prod hE1_star
  have hprod_eq :
      (∫ q : ℝ × ℝ, φ q) =
        (∫ u : ℝ, E u * Complex.exp (-Complex.I * k * u)) *
          star (∫ v : ℝ, E v * Complex.exp (-Complex.I * k * v)) := by
    have h1 := MeasureTheory.integral_prod_mul (μ := MeasureTheory.volume)
      (ν := MeasureTheory.volume) (fun u : ℝ ↦ E u * Complex.exp (-Complex.I * k * u))
      (fun v : ℝ ↦ star (E v * Complex.exp (-Complex.I * k * v)))
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    dsimp only [φ]; rw [h1]; congr 1; simp only [Complex.star_def, integral_conj]
  have hker : ∀ v : Fin 2 → ℝ,
      E (v 0 - v 1 / 2) * star (E (v 0 + v 1 / 2)) * Complex.exp (Complex.I * k * v 1) =
        φ (Φ v) := by
    intro v
    rw [hΦ v]
    dsimp only [φ]
    simp only [star_mul, ← Complex.exp_conj, Complex.star_def]
    have hconj : starRingEnd ℂ (-Complex.I * (k : ℂ) * ((v 0 + v 1 / 2 : ℝ) : ℂ)) =
        Complex.I * (k : ℂ) * ((v 0 + v 1 / 2 : ℝ) : ℂ) := by
      rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hconj]
    calc E (v 0 - v 1 / 2) * starRingEnd ℂ (E (v 0 + v 1 / 2)) *
          Complex.exp (Complex.I * k * v 1)
        = (E (v 0 - v 1 / 2) * starRingEnd ℂ (E (v 0 + v 1 / 2))) *
            (Complex.exp (-Complex.I * k * (v 0 - v 1 / 2 : ℝ)) *
              Complex.exp (Complex.I * k * (v 0 + v 1 / 2 : ℝ))) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = (E (v 0 - v 1 / 2) * Complex.exp (-Complex.I * k * (v 0 - v 1 / 2 : ℝ))) *
            (Complex.exp (Complex.I * k * (v 0 + v 1 / 2 : ℝ)) *
              starRingEnd ℂ (E (v 0 + v 1 / 2))) := by ring
  have hint_fin :
      (∫ v : Fin 2 → ℝ,
        E (v 0 - v 1 / 2) * star (E (v 0 + v 1 / 2)) * Complex.exp (Complex.I * k * v 1)) =
        ∫ q : ℝ × ℝ, φ q := by
    simp_rw [hker]; exact hmp.integral_comp' φ
  have hcomp_fin_int :
      MeasureTheory.Integrable (fun v : Fin 2 → ℝ ↦
        E (v 0 - v 1 / 2) * star (E (v 0 + v 1 / 2)) * Complex.exp (Complex.I * k * v 1)) := by
    simp_rw [hker]; exact (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hφ_int
  have hcomp_prod_int :
      MeasureTheory.Integrable (fun p : ℝ × ℝ ↦
        E (p.1 - p.2 / 2) * star (E (p.1 + p.2 / 2)) * Complex.exp (Complex.I * k * p.2)) := by
    refine (e.integrable_comp_emb (@MeasurableEquiv.finTwoArrow ℝ _).measurableEmbedding).mp ?_
    simpa [Function.comp_def, MeasurableEquiv.finTwoArrow_apply] using hcomp_fin_int
  have hint_prod :
      (∫ p : ℝ × ℝ, E (p.1 - p.2 / 2) * star (E (p.1 + p.2 / 2)) *
        Complex.exp (Complex.I * k * p.2)) = ∫ q : ℝ × ℝ, φ q := by
    rw [← hint_fin]
    exact (e.integral_comp' (fun p : ℝ × ℝ ↦
      E (p.1 - p.2 / 2) * star (E (p.1 + p.2 / 2)) * Complex.exp (Complex.I * k * p.2))).symm
  have houter_int : MeasureTheory.Integrable (fun x : ℝ ↦ wignerDist1D E x k) := by
    simpa [wignerDist1D_def] using hcomp_prod_int.integral_prod_left
  have hfub : (∫ x : ℝ, wignerDist1D E x k) =
      ∫ p : ℝ × ℝ, E (p.1 - p.2 / 2) * star (E (p.1 + p.2 / 2)) *
        Complex.exp (Complex.I * k * p.2) := by
    simp_rw [wignerDist1D_def]; exact (MeasureTheory.integral_prod _ hcomp_prod_int).symm
  have hint_c :
      (∫ x : ℝ, wignerDist1D E x k) =
        ((‖∫ u : ℝ, E u * Complex.exp (-Complex.I * k * u)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hfub, hint_prod, hprod_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [pulseSpectrumSq1D_def, norm_inv_sqrt_mul_sq (by positivity)]
  simp_rw [photonDensity1D_def]
  exact marginal_integral_re_eq hh hd (by positivity) houter_int hint_c

/-- 3D spatial intensity marginal
`|E(r)|^2 = [(1 / (8 ℏ)) (∂D/∂ω)]⁻¹ ∫ N(r, k) d^3k / (2π)^3`. -/
noncomputable def pulseEnvelopeSq3D (hbar dD_dω : ℝ)
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ k : EuclideanSpace ℝ (Fin 3), N r k / (2 * Real.pi) ^ 3

/-- 3D spectral intensity marginal
`|Ê(k)|^2 = [(1 / (8 ℏ)) (∂D/∂ω)]⁻¹ ∫ N(r, k) d^3r / (2π)^3`. -/
noncomputable def pulseSpectrumSq3D (hbar dD_dω : ℝ)
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((1 / (8 * hbar)) * dD_dω)⁻¹ * ∫ r : EuclideanSpace ℝ (Fin 3), N r k / (2 * Real.pi) ^ 3

/-- Definitional expansion of `pulseEnvelopeSq3D`. -/
theorem pulseEnvelopeSq3D_def (hbar dD_dω : ℝ)
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    pulseEnvelopeSq3D hbar dD_dω N r =
      ((1 / (8 * hbar)) * dD_dω)⁻¹ *
        ∫ k : EuclideanSpace ℝ (Fin 3), N r k / (2 * Real.pi) ^ 3 := by rfl

/-- Definitional expansion of `pulseSpectrumSq3D`. -/
theorem pulseSpectrumSq3D_def (hbar dD_dω : ℝ)
    (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) :
    pulseSpectrumSq3D hbar dD_dω N k =
      ((1 / (8 * hbar)) * dD_dω)⁻¹ *
        ∫ r : EuclideanSpace ℝ (Fin 3), N r k / (2 * Real.pi) ^ 3 := by rfl

/-- Exact 3D spatial intensity marginal identity: integrating
`photonDensity3D` over `d^3k / (2π)^3` recovers `∑ i, ‖E r i‖^2`. -/
theorem pulseEnvelopeSq3D_eq_normSq {hbar dD_dω : ℝ} (hh : hbar ≠ 0) (hd : dD_dω ≠ 0)
    (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (r : EuclideanSpace ℝ (Fin 3))
    (hg_int : MeasureTheory.Integrable (fun s : EuclideanSpace ℝ (Fin 3) ↦
      ∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)))
    (hFg_int : MeasureTheory.Integrable (𝓕 (fun s : EuclideanSpace ℝ (Fin 3) ↦
      ∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i))))
    (hg_cont : ContinuousAt (fun s : EuclideanSpace ℝ (Fin 3) ↦
      ∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)) 0) :
    pulseEnvelopeSq3D hbar dD_dω (photonDensity3D hbar dD_dω E) r =
      ∑ i : Fin 3, ‖E r i‖ ^ 2 := by
  set g : EuclideanSpace ℝ (Fin 3) → ℂ := fun s ↦
    ∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)
  have hinv := hg_int.fourierInv_fourier_eq hFg_int hg_cont
  have hg0 : g 0 = ((∑ i : Fin 3, ‖E r i‖ ^ 2 : ℝ) : ℂ) := by
    simp [g, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hw_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
      wignerDist3D E r ((-2 * Real.pi) • u) = 𝓕 g u := by
    intro u
    rw [wignerDist3D_def, Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [g, smul_eq_mul, mul_comm (Complex.exp _)]
    congr 2
    rw [real_inner_smul_left, real_inner_comm u s]
    push_cast; ring
  have hw_fun : (fun u ↦ wignerDist3D E r ((-2 * Real.pi) • u)) = fun u ↦ 𝓕 g u := funext hw_eq
  have hint_c : ∫ k : EuclideanSpace ℝ (Fin 3), wignerDist3D E r k =
      (((2 * Real.pi) ^ 3 * ∑ i : Fin 3, ‖E r i‖ ^ 2 : ℝ) : ℂ) := by
    have hscale :
        ∫ u : EuclideanSpace ℝ (Fin 3), wignerDist3D E r ((-2 * Real.pi) • u) =
          |((-2 * Real.pi) ^ 3)⁻¹| • ∫ k : EuclideanSpace ℝ (Fin 3), wignerDist3D E r k := by
      simpa [finrank_euclideanSpace_fin] using
        MeasureTheory.Measure.integral_comp_smul
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
          (fun k ↦ wignerDist3D E r k) (-2 * Real.pi)
    have hlhs : ∫ u : EuclideanSpace ℝ (Fin 3), wignerDist3D E r ((-2 * Real.pi) • u) =
        ((∑ i : Fin 3, ‖E r i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw_fun]
      have h' := hinv; rw [Real.fourierInv_eq', hg0] at h'; simpa using h'
    rw [hlhs] at hscale
    have hpi : |((-2 * Real.pi) ^ 3)⁻¹| = ((2 * Real.pi) ^ 3)⁻¹ := by
      rw [abs_inv, show (-2 * Real.pi) ^ 3 = -(2 * Real.pi) ^ 3 by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hcast : ((((2 * Real.pi) ^ 3)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi) ^ 3 : ℂ)⁻¹ := by
      push_cast; rfl
    have h2pi3 : ((2 * Real.pi) ^ 3 : ℂ) ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [hpi, Complex.real_smul, hcast] at hscale
    calc ∫ k : EuclideanSpace ℝ (Fin 3), wignerDist3D E r k
        = ((2 * Real.pi) ^ 3 : ℂ) *
            (((2 * Real.pi) ^ 3 : ℂ)⁻¹ * ∫ k : EuclideanSpace ℝ (Fin 3), wignerDist3D E r k) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2pi3, one_mul]
      _ = (((2 * Real.pi) ^ 3 * ∑ i : Fin 3, ‖E r i‖ ^ 2 : ℝ) : ℂ) := by
          rw [← hscale]; push_cast; ring
  have hint_int : MeasureTheory.Integrable (fun k : EuclideanSpace ℝ (Fin 3) ↦
      wignerDist3D E r k) :=
    (MeasureTheory.integrable_comp_smul_iff MeasureTheory.volume (fun k ↦ wignerDist3D E r k)
      (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Real.pi_ne_zero)).mp (hw_fun ▸ hFg_int)
  rw [pulseEnvelopeSq3D_def]
  simp_rw [photonDensity3D_def]
  rw [marginal_integral_re_eq hh hd (by positivity) hint_int hint_c,
    inv_mul_cancel_left₀ (by positivity)]

private theorem measurePreserving_prod_shear_snd {E : Type*} [MeasurableSpace E] [AddGroup E]
    [MeasurableAdd₂ E] (μ : MeasureTheory.Measure E) [μ.IsAddLeftInvariant]
    [MeasureTheory.SFinite μ] {f : E → E} (hf : Measurable f) :
    MeasureTheory.MeasurePreserving (fun p : E × E ↦ (p.1, f p.1 + p.2))
      (μ.prod μ) (μ.prod μ) := by
  have hm : Measurable (fun p : E × E ↦ (p.1, f p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  refine ⟨hm, MeasureTheory.Measure.ext fun S hS ↦ ?_⟩
  rw [MeasureTheory.Measure.map_apply hm hS, MeasureTheory.Measure.prod_apply (hm hS),
    MeasureTheory.Measure.prod_apply hS]
  refine MeasureTheory.lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' ((fun p : E × E ↦ (p.1, f p.1 + p.2)) ⁻¹' S) =
      (fun y ↦ f x + y) ⁻¹' (Prod.mk x ⁻¹' S) := by ext y; rfl
  rw [hpre]
  exact (MeasureTheory.measurePreserving_add_left μ (f x)).measure_preimage
    (measurable_prodMk_left hS).nullMeasurableSet

private theorem wignerDist3D_component_integral
    (g : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 3))
    (hg : MeasureTheory.Integrable g) :
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ := fun r s ↦
      g (r - (1 / 2 : ℝ) • s) * star (g (r + (1 / 2 : ℝ) • s)) *
        Complex.exp (Complex.I * (⟪k, s⟫ : ℂ))
    (∀ᵐ r : EuclideanSpace ℝ (Fin 3), MeasureTheory.Integrable (F r)) ∧
    MeasureTheory.Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ ∫ s, F r s) ∧
    (∫ r : EuclideanSpace ℝ (Fin 3), ∫ s : EuclideanSpace ℝ (Fin 3), F r s) =
      ((‖∫ u : EuclideanSpace ℝ (Fin 3),
        g u * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  intro F
  let V := EuclideanSpace ℝ (Fin 3)
  let S₁ : V × V → V × V := fun p ↦ (p.1 - (1 / 2 : ℝ) • p.2, p.2)
  let S₂ : V × V → V × V := fun p ↦ (p.1, p.1 + p.2)
  let hswap := MeasureTheory.Measure.measurePreserving_swap
    (μ := (MeasureTheory.volume : MeasureTheory.Measure V))
    (ν := (MeasureTheory.volume : MeasureTheory.Measure V))
  have hS1_eq : S₁ = Prod.swap ∘ (fun q : V × V ↦ (q.1, (-(1 / 2 : ℝ) • q.1) + q.2)) ∘
      Prod.swap := by
    funext p; exact Prod.ext (by dsimp [S₁]; module) rfl
  have hmp1 : MeasureTheory.MeasurePreserving S₁ (MeasureTheory.volume.prod MeasureTheory.volume)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [hS1_eq]
    exact (hswap.comp (measurePreserving_prod_shear_snd MeasureTheory.volume
      (by fun_prop : Measurable fun x : V ↦ -(1 / 2 : ℝ) • x))).comp hswap
  have hmp2 : MeasureTheory.MeasurePreserving S₂ (MeasureTheory.volume.prod MeasureTheory.volume)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    measurePreserving_prod_shear_snd MeasureTheory.volume measurable_id
  let Φ : (V × V) ≃ᵐ (V × V) :=
    (Homeomorph.mk
      ⟨fun p : V × V ↦ (p.1 - (1 / 2 : ℝ) • p.2, p.1 + (1 / 2 : ℝ) • p.2),
       fun q : V × V ↦ ((1 / 2 : ℝ) • (q.1 + q.2), q.2 - q.1),
       fun p ↦ Prod.ext (by dsimp; module) (by dsimp; module),
       fun q ↦ Prod.ext (by dsimp; module) (by dsimp; module)⟩
      (by fun_prop) (by fun_prop)).toMeasurableEquiv
  have hΦ_eq : (Φ : V × V → V × V) = S₂ ∘ S₁ := by
    funext p; exact Prod.ext rfl (by dsimp [Φ, S₁, S₂]; module)
  have hmp : MeasureTheory.MeasurePreserving Φ (MeasureTheory.volume.prod MeasureTheory.volume)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    change MeasureTheory.MeasurePreserving (Φ : V × V → V × V) _ _
    rw [hΦ_eq]; exact hmp2.comp hmp1
  let φ : V × V → ℂ := fun q ↦
    (g q.1 * Complex.exp (-Complex.I * (⟪k, q.1⟫ : ℂ))) *
      star (g q.2 * Complex.exp (-Complex.I * (⟪k, q.2⟫ : ℂ)))
  have hg1 : MeasureTheory.Integrable (fun u : V ↦
      g u * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ))) := by
    have hmul : (fun u : V ↦ g u * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ))) =
        fun u : V ↦ Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ)) * g u := by ext u; ring
    rw [hmul]
    refine hg.bdd_mul (c := 1) (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [show (-Complex.I * (⟪k, u⟫ : ℂ)) = (-(⟪k, u⟫) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hg1_star : MeasureTheory.Integrable
      (fun v : V ↦ star (g v * Complex.exp (-Complex.I * (⟪k, v⟫ : ℂ)))) := by
    simpa [Complex.star_def, Complex.conjCLE_apply] using
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg1
  have hφ_int : MeasureTheory.Integrable φ := hg1.mul_prod hg1_star
  have hker : ∀ p : V × V, F p.1 p.2 = φ (Φ p) := by
    intro p
    have hΦ1 : (Φ p).1 = p.1 - (1 / 2 : ℝ) • p.2 := rfl
    have hΦ2 : (Φ p).2 = p.1 + (1 / 2 : ℝ) • p.2 := rfl
    dsimp only [F, φ]; rw [hΦ1, hΦ2]
    simp only [star_mul, ← Complex.exp_conj, Complex.star_def]
    have hconj : starRingEnd ℂ (-Complex.I * (⟪k, p.1 + (1 / 2 : ℝ) • p.2⟫ : ℂ)) =
        Complex.I * (⟪k, p.1 + (1 / 2 : ℝ) • p.2⟫ : ℂ) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    have hdiff : (p.1 + (1 / 2 : ℝ) • p.2) - (p.1 - (1 / 2 : ℝ) • p.2) = p.2 := by module
    have hexp_eq : Complex.exp (Complex.I * (⟪k, p.2⟫ : ℂ)) =
        Complex.exp (-Complex.I * (⟪k, p.1 - (1 / 2 : ℝ) • p.2⟫ : ℂ)) *
          Complex.exp (Complex.I * (⟪k, p.1 + (1 / 2 : ℝ) • p.2⟫ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have hin := inner_sub_right (𝕜 := ℝ) k
        (p.1 + (1 / 2 : ℝ) • p.2) (p.1 - (1 / 2 : ℝ) • p.2)
      rw [hdiff] at hin; rw [hin]; push_cast; ring
    rw [hconj, hexp_eq]; ring
  have hF_int : MeasureTheory.Integrable (fun p : V × V ↦ F p.1 p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hcomp : (fun p : V × V ↦ F p.1 p.2) = fun p ↦ φ (Φ p) := funext hker
    rw [hcomp]; exact (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hφ_int
  have hprod_eq :
      (∫ q : V × V, φ q) =
        (∫ u : V, g u * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ))) *
          star (∫ v : V, g v * Complex.exp (-Complex.I * (⟪k, v⟫ : ℂ))) := by
    have h1 :=
      MeasureTheory.integral_prod_mul (μ := (MeasureTheory.volume : MeasureTheory.Measure V))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure V))
      (fun u : V ↦ g u * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ)))
      (fun v : V ↦ star (g v * Complex.exp (-Complex.I * (⟪k, v⟫ : ℂ))))
    rw [MeasureTheory.Measure.volume_eq_prod V V]
    dsimp only [φ]; rw [h1]; congr 1; simp only [Complex.star_def, integral_conj]
  refine ⟨hF_int.prod_right_ae, hF_int.integral_prod_left, ?_⟩
  calc (∫ r : V, ∫ s : V, F r s)
      = ∫ p : V × V, F p.1 p.2 := (MeasureTheory.integral_prod (fun p : V × V ↦ F p.1 p.2)
          hF_int).symm
    _ = ∫ p : V × V, φ (Φ p) := by simp_rw [hker]
    _ = ∫ q : V × V, φ q := hmp.integral_comp' φ
    _ = _ := by rw [hprod_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact 3D spectral intensity marginal identity: under the unitary
Fourier convention `Ê(k) = (2π)^{-3/2} ∫ E(r) e^{-i k · r} d^3r`, integrating `photonDensity3D`
over `d^3r / (2π)^3` recovers `∑ i, ‖Ê_i(k)‖^2`. -/
theorem pulseSpectrumSq3D_eq_normSq_fourier {hbar dD_dω : ℝ} (hh : hbar ≠ 0) (hd : dD_dω ≠ 0)
    (E : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) (k : EuclideanSpace ℝ (Fin 3))
    (hE : ∀ i : Fin 3, MeasureTheory.Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ E r i)) :
    pulseSpectrumSq3D hbar dD_dω (photonDensity3D hbar dD_dω E) k =
      ∑ i : Fin 3, ‖(1 / Real.sqrt ((2 * Real.pi) ^ 3) : ℂ) *
        ∫ r : EuclideanSpace ℝ (Fin 3), E r i * Complex.exp (-Complex.I * (⟪k, r⟫ : ℂ))‖ ^ 2 := by
  let V := EuclideanSpace ℝ (Fin 3)
  let F : Fin 3 → V → V → ℂ := fun i r s ↦
    E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i) *
      Complex.exp (Complex.I * (⟪k, s⟫ : ℂ))
  have hcomp : ∀ i : Fin 3,
      (∀ᵐ r : V, MeasureTheory.Integrable (F i r)) ∧
      MeasureTheory.Integrable (fun r : V ↦ ∫ s : V, F i r s) ∧
      (∫ r : V, ∫ s : V, F i r s) =
        ((‖∫ u : V, E u i * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) :=
    fun i ↦ wignerDist3D_component_integral (fun r ↦ E r i) k (hE i)
  let G : Fin 3 → V → ℂ := fun i r ↦ ∫ s : V, F i r s
  have hae : (fun r : V ↦ wignerDist3D E r k) =ᵐ[MeasureTheory.volume] G 0 + G 1 + G 2 := by
    filter_upwards [(hcomp 0).1, (hcomp 1).1, (hcomp 2).1] with r h0 h1 h2
    rw [wignerDist3D_def]
    have hsum : (fun s : V ↦
        (∑ i : Fin 3, E (r - (1 / 2 : ℝ) • s) i * star (E (r + (1 / 2 : ℝ) • s) i)) *
          Complex.exp (Complex.I * (⟪k, s⟫ : ℂ))) =
        fun s : V ↦ F 0 r s + F 1 r s + F 2 r s := by
      ext s; rw [Fin.sum_univ_three]; dsimp only [F]; ring
    rw [hsum]
    exact (MeasureTheory.integral_add (h0.add h1) h2).trans
      (congrArg (· + G 2 r) (MeasureTheory.integral_add h0 h1))
  have hG : ∀ i : Fin 3, MeasureTheory.Integrable (G i) := fun i ↦ (hcomp i).2.1
  have hw_int : MeasureTheory.Integrable (fun r : V ↦ wignerDist3D E r k) :=
    (((hG 0).add (hG 1)).add (hG 2)).congr hae.symm
  have hint_c : (∫ r : V, wignerDist3D E r k) =
      ((∑ i : Fin 3,
        ‖∫ u : V, E u i * Complex.exp (-Complex.I * (⟪k, u⟫ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := MeasureTheory.integral_add ((hG 0).add (hG 1)) (hG 2)
    have h2 := MeasureTheory.integral_add (hG 0) (hG 1)
    have hsum_int : (∫ r : V, (G 0 + G 1 + G 2) r) =
        (∫ r : V, G 0 r) + (∫ r : V, G 1 r) + ∫ r : V, G 2 r := by
      simpa only [Pi.add_apply] using h1.trans (congrArg (· + ∫ r : V, G 2 r) h2)
    rw [MeasureTheory.integral_congr_ae hae, hsum_int]
    dsimp only [G]
    rw [(hcomp 0).2.2, (hcomp 1).2.2, (hcomp 2).2.2, Fin.sum_univ_three]
    push_cast; ring
  rw [pulseSpectrumSq3D_def]
  simp_rw [norm_inv_sqrt_mul_sq (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 3)]
  rw [← Finset.mul_sum]
  simp_rw [photonDensity3D_def]
  exact marginal_integral_re_eq hh hd (by positivity) hw_int hint_c

/-- Total 1D electromagnetic pulse energy `U = 2 ℏ ∬ ω(x, k) N(x, k) dk/(2π) dx`. -/
noncomputable def totalPulseEnergy1D (hbar : ℝ) (ω N : ℝ → ℝ → ℝ) : ℝ :=
  2 * hbar * ∫ x : ℝ, ∫ k : ℝ, ω x k * N x k / (2 * Real.pi)

/-- Definitional expansion of `totalPulseEnergy1D`. -/
theorem totalPulseEnergy1D_def (hbar : ℝ) (ω N : ℝ → ℝ → ℝ) :
    totalPulseEnergy1D hbar ω N =
      2 * hbar * ∫ x : ℝ, ∫ k : ℝ, ω x k * N x k / (2 * Real.pi) := by rfl

/-- Total 3D electromagnetic pulse energy `U = 2 ℏ ∬ ω(r, k) N(r, k) d^3k/(2π)^3 d^3r`. -/
noncomputable def totalPulseEnergy3D (hbar : ℝ)
    (ω N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  2 * hbar * ∫ r : EuclideanSpace ℝ (Fin 3),
    ∫ k : EuclideanSpace ℝ (Fin 3), ω r k * N r k / (2 * Real.pi) ^ 3

/-- Definitional expansion of `totalPulseEnergy3D`. -/
theorem totalPulseEnergy3D_def (hbar : ℝ)
    (ω N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalPulseEnergy3D hbar ω N =
      2 * hbar * ∫ r : EuclideanSpace ℝ (Fin 3),
        ∫ k : EuclideanSpace ℝ (Fin 3), ω r k * N r k / (2 * Real.pi) ^ 3 := by rfl

/-! ### Comoving Coordinates and Plasma Wake-Phase Matching -/

/-- Comoving 1D photon equations of motion in `ξ = z - t` parameterized by driver coordinate
`z`: `dξ/dz = -n / (2 k^2)` and `dk/dz = -(1 / (2 k)) ∂n/∂ξ`. -/
def IsComovingRay1D (n : ℝ → ℝ → ℝ) (ξ k : ℝ → ℝ) : Prop :=
  ∀ z, ∃ dn_dξ : ℝ,
    HasDerivAt (fun x ↦ n x z) dn_dξ (ξ z) ∧
    HasDerivAt ξ (-n (ξ z) z / (2 * k z ^ 2)) z ∧
    HasDerivAt k (-dn_dξ / (2 * k z)) z

/-- Derivation of the comoving equations  from the 1D underdense Hamiltonian
`ω_approx(k, n) = k + n / (2 k)` (`k > 0`) under the ultrarelativistic change of coordinates
`ξ(t) = z(t) - t`. -/
theorem comovingRay1D_of_underdense_ray {n : ℝ → ℝ → ℝ} {z k : ℝ → ℝ}
    (hray : ∀ t, ∃ dn_dξ : ℝ,
      HasDerivAt (fun x ↦ n x t) dn_dξ (z t - t) ∧
      HasDerivAt z (1 - n (z t - t) t / (2 * k t ^ 2)) t ∧
      HasDerivAt k (-dn_dξ / (2 * k t)) t) :
    IsComovingRay1D n (fun t ↦ z t - t) k := by
  intro t
  obtain ⟨dn_dξ, hdn, hz, hk'⟩ := hray t
  refine ⟨dn_dξ, hdn, ?_, hk'⟩
  have hsub : HasDerivAt (fun s ↦ z s - s) (1 - n (z t - t) t / (2 * k t ^ 2) - 1) t :=
    hz.sub (hasDerivAt_id t)
  convert hsub using 1
  ring

/-- Plasma wake-phase matching ODEs on domain `s ⊆ ℝ` for the
central photon trajectory `(ξ_δ(z), k_δ(z), n_δ(z))` parameterized by `ξ_δ = ξ_of_n ∘ n_δ`
in an ultrarelativistic beam-driven wakefield with areal drive density `A_d`. -/
def IsWakePhaseMatched (s : Set ℝ) (Ad : ℝ) (ξ_of_n ξδ kδ nδ : ℝ → ℝ) : Prop :=
  ∀ z ∈ s, ∃ dξ_dn : ℝ,
    dξ_dn ≠ 0 ∧
    HasDerivAt ξ_of_n dξ_dn (nδ z) ∧
    ξδ z = ξ_of_n (nδ z) ∧
    HasDerivAt ξδ (-nδ z / (2 * kδ z ^ 2)) z ∧
    HasDerivAt kδ (Ad * nδ z ^ ((3 : ℝ) / 2) / (2 * kδ z)) z ∧
    HasDerivAt nδ (-(nδ z / (2 * kδ z ^ 2)) * dξ_dn⁻¹) z

/-- Definitional characterization of `IsWakePhaseMatched`. -/
theorem isWakePhaseMatched_iff (s : Set ℝ) (Ad : ℝ) (ξ_of_n ξδ kδ nδ : ℝ → ℝ) :
    IsWakePhaseMatched s Ad ξ_of_n ξδ kδ nδ ↔
      ∀ z ∈ s, ∃ dξ_dn : ℝ,
        dξ_dn ≠ 0 ∧
        HasDerivAt ξ_of_n dξ_dn (nδ z) ∧
        ξδ z = ξ_of_n (nδ z) ∧
        HasDerivAt ξδ (-nδ z / (2 * kδ z ^ 2)) z ∧
        HasDerivAt kδ (Ad * nδ z ^ ((3 : ℝ) / 2) / (2 * kδ z)) z ∧
        HasDerivAt nδ (-(nδ z / (2 * kδ z ^ 2)) * dξ_dn⁻¹) z := by
  rfl

/-- Maximum electron Lorentz factor `γ_m = 1 + A_d^2 / (2 n_δ)` in the short/high-density
wakefield limit. -/
noncomputable def maxWakeLorentzFactor (Ad nδ : ℝ) : ℝ :=
  1 + Ad ^ 2 / (2 * nδ)

/-- Definitional expansion of `maxWakeLorentzFactor`. -/
theorem maxWakeLorentzFactor_def (Ad nδ : ℝ) :
    maxWakeLorentzFactor Ad nδ = 1 + Ad ^ 2 / (2 * nδ) := by rfl

end

end Papers.arxiv_2512_08295
