module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18486.MultipoleEquivalence

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.HankelNonvanishing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Half-Wave Dipole, Electromagnetic Duality, and Source Discrepancy Counterexamples

Formalizes Section 6 of `arXiv:2512.18486v1`: the half-wave electric dipole multipole coefficients
$(a_E(1,0), a_E(3,0), a_E(5,0))$, Maxwell verification, exact recovery from $\hat{r} \cdot E$ on
$r_0 = \lambda/4$, radial source $r \cdot E$ and figures (`rE_Dipole_Coeff.png`,
`Dipole_Comparision.png`) symmetries/polarization/decay ($O(r^{-2})$ vs. $O(r^{-1})$),
electromagnetic duality with the repaired magnetic dipole, and genuine-carrier counterexamples for
all five compiled source discrepancies.

## Main declarations

* Half-wave electric dipole and recovery: `halfWaveDipoleAE`, `halfWaveDipoleElectric`,
  `halfWaveDipoleMagnetic`, `halfWaveDipole_isOutgoingMultipoleOnExterior`,
  `halfWaveDipole_satisfiesMaxwell_medium`, `halfWaveDipole_satisfiesFreeSpaceMaxwell`,
  `halfWaveDipoleAE_eq_radial_integral`, `halfWaveDipole_eqOn_exterior_of_matchesRadial`.
* Radial source, angular structure, polarization, and decay: `halfWaveDipole_radial_eq`,
  `halfWaveDipole_r_dot_E_eq_on_quarterWave`, `halfWaveDipole_radial_phi_indep`,
  `halfWaveDipole_radial_odd_theta`, `halfWaveDipole_radial_equator_eq_zero`,
  `halfWaveDipole_phi_component_eq_zero`, `dipoleThetaFactor`,
  `halfWaveDipole_theta_component_factor_sin`, `halfWaveDipole_theta_tendsto_zero_axis`,
  `norm_sphericalHankel1_mul_ofReal_le`, `norm_sphericalHankel1_div_mul_le`,
  `norm_riccatiHankel1_div_mul_le`, `tendsto_norm_mul_riccatiHankel1_one_div`,
  `halfWaveDipole_radial_decay`, `halfWaveDipole_theta_decay`.
* Electromagnetic duality and repaired magnetic dipole: `emDualElectric`, `emDualMagneticField`,
  `satisfiesMaxwellEquations_emDual`, `emDual_multipoleSum`, `emDual_jackson_magneticDipole_eq`,
  `halfWaveMagDipoleElectric`, `halfWaveMagDipoleMagnetic`,
  `halfWaveMagDipole_satisfiesMaxwell_medium`, `halfWaveMagDipole_radial_eq_inv_mul`,
  `halfWaveMagDipole_polarization`.
* Source discrepancy counterexamples: `erratum_Xlm_cross_grad_sign_counterexample`,
  `erratum_orthonormal_l0_and_delta_counterexample`,
  `erratum_coeffAE_tangential_electric_counterexample`,
  `erratum_coeffAM_tangential_magnetic_counterexample`,
  `erratum_magnetic_dipole_impedance_counterexample`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
Section 6 (lines 359--438), `Dipole_Comparision.png`, and `rE_Dipole_Coeff.png`, together with
counterexamples for `\label{eq:Xlm}`, and lines 425--430.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter MeasureTheory Metric Set SphericalHarmonic
open scoped ContDiff Matrix Real Topology

/-! ### Half-Wave Dipole Coefficients, Fields, and Radial Recovery -/

/-- Half-wave electric dipole multipole coefficients $a_E(l, m)$ from Section 6 (lines 371--375):
nonzero only at $(1, 0)$, $(3, 0)$, and $(5, 0)$. -/
def halfWaveDipoleAE (I lam : ℝ) (l : ℕ) (m : ℤ) : ℂ :=
  let a₁ : ℂ := ((Real.sqrt (6 / π) * (I / (lam / 2)) : ℝ) : ℂ)
  if l = 1 ∧ m = 0 then a₁
  else if l = 3 ∧ m = 0 then ((49.5e-3 : ℝ) : ℂ) * a₁
  else if l = 5 ∧ m = 0 then ((1.02e-3 : ℝ) : ℂ) * a₁
  else 0

lemma halfWaveDipoleAE_def (I lam : ℝ) :
    halfWaveDipoleAE I lam = fun l m ↦
      let a₁ : ℂ := ((Real.sqrt (6 / π) * (I / (lam / 2)) : ℝ) : ℂ)
      if l = 1 ∧ m = 0 then a₁
      else if l = 3 ∧ m = 0 then ((49.5e-3 : ℝ) : ℂ) * a₁
      else if l = 5 ∧ m = 0 then ((1.02e-3 : ℝ) : ℂ) * a₁
      else 0 := by rfl

@[simp] lemma halfWaveDipoleAE_apply (I lam : ℝ) (l : ℕ) (m : ℤ) :
    halfWaveDipoleAE I lam l m =
      let a₁ : ℂ := ((Real.sqrt (6 / π) * (I / (lam / 2)) : ℝ) : ℂ)
      if l = 1 ∧ m = 0 then a₁
      else if l = 3 ∧ m = 0 then ((49.5e-3 : ℝ) : ℂ) * a₁
      else if l = 5 ∧ m = 0 then ((1.02e-3 : ℝ) : ℂ) * a₁
      else 0 := by rfl

lemma halfWaveDipoleAE_eq_zero_of_ne_zero (I lam : ℝ) (l : ℕ) {m : ℤ} (hm : m ≠ 0) :
    halfWaveDipoleAE I lam l m = 0 := by simp [hm]

lemma halfWaveDipoleAE_eq_zero_of_gt_five (I lam : ℝ) {l : ℕ} (hl : 5 < l) (m : ℤ) :
    halfWaveDipoleAE I lam l m = 0 := by
  have h1 : l ≠ 1 := by omega
  have h3 : l ≠ 3 := by omega
  have h5 : l ≠ 5 := by omega
  simp [h1, h3, h5]

/-- Outgoing electric field of the half-wave dipole ($k = 2\pi/\lambda$, $a_M = 0$). -/
def halfWaveDipoleElectric (Z₀ I lam : ℝ) : Vec3R → Vec3C :=
  multipoleElectricSum 5 (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) (halfWaveDipoleAE I lam) 0

lemma halfWaveDipoleElectric_def (Z₀ I lam : ℝ) :
    halfWaveDipoleElectric Z₀ I lam =
      multipoleElectricSum 5 (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) (halfWaveDipoleAE I lam) 0 := by
  rfl

@[simp] lemma halfWaveDipoleElectric_apply (Z₀ I lam : ℝ) (x : Vec3R) :
    halfWaveDipoleElectric Z₀ I lam x = multipoleElectricSum 5 (Z₀ : ℂ)
      ((2 * π / lam : ℝ) : ℂ) (halfWaveDipoleAE I lam) 0 x := by rfl

/-- Outgoing magnetic field of the half-wave dipole ($k = 2\pi/\lambda$, $a_M = 0$). -/
def halfWaveDipoleMagnetic (I lam : ℝ) : Vec3R → Vec3C :=
  multipoleMagneticSum 5 ((2 * π / lam : ℝ) : ℂ) (halfWaveDipoleAE I lam) 0

lemma halfWaveDipoleMagnetic_def (I lam : ℝ) :
    halfWaveDipoleMagnetic I lam =
      multipoleMagneticSum 5 ((2 * π / lam : ℝ) : ℂ) (halfWaveDipoleAE I lam) 0 := by rfl

@[simp] lemma halfWaveDipoleMagnetic_apply (I lam : ℝ) (x : Vec3R) :
    halfWaveDipoleMagnetic I lam x =
      multipoleMagneticSum 5 ((2 * π / lam : ℝ) : ℂ) (halfWaveDipoleAE I lam) 0 x := by rfl

private lemma wavenumber_ne_zero {lam : ℝ} (hlam : lam ≠ 0) : ((2 * π / lam : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam)

/-- The half-wave dipole fields form an outgoing multipole expansion on
$\{x \in \mathbb{R}^3 : \lambda/4 \le \|x\|_2\}$. -/
theorem halfWaveDipole_isOutgoingMultipoleOnExterior {Z₀ lam : ℝ} (hZ₀ : 0 < Z₀)
    (hlam : 0 < lam) (I : ℝ) :
    IsOutgoingMultipoleExpansionOnExterior (lam / 4) (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ)
      (halfWaveDipoleAE I lam) 0
      (halfWaveDipoleElectric Z₀ I lam) (halfWaveDipoleMagnetic I lam) :=
  isOutgoingMultipoleExpansionOnExterior_finite (by positivity)
    (Complex.ofReal_ne_zero.mpr hZ₀.ne') (wavenumber_ne_zero hlam.ne') 5
    fun _ hl m ↦ ⟨halfWaveDipoleAE_eq_zero_of_gt_five I lam hl m, rfl⟩

/-- The half-wave dipole fields satisfy source-free homogeneous lossless Maxwell equations away
from the origin when $Z_0 = \sqrt{\mu_0/\varepsilon_0}$ and
$\omega \sqrt{\mu_0\varepsilon_0} = 2\pi/\lambda$. -/
theorem halfWaveDipole_satisfiesMaxwell_medium {ε₀ μ₀ angFreq lam : ℝ} (hε₀ : 0 < ε₀)
    (hμ₀ : 0 < μ₀) (hlam : 0 < lam) (hk : angFreq * Real.sqrt (μ₀ * ε₀) = 2 * π / lam)
    (I : ℝ) :
    SatisfiesMaxwellEquations {x : Vec3R | x ≠ 0} (simpleScalarTensor ε₀)
      (simpleScalarTensor μ₀) (fun _ ↦ 0) 0 angFreq
      (halfWaveDipoleElectric (Real.sqrt (μ₀ / ε₀)) I lam) (halfWaveDipoleMagnetic I lam) := by
  have hangFreq : angFreq ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hk
    exact (div_pos (mul_pos two_pos Real.pi_pos) hlam).ne' hk.symm
  simpa [halfWaveDipoleElectric_def, halfWaveDipoleMagnetic_def, hk] using
    satisfiesMaxwellEquations_multipoleSum_medium (Ω := {x : Vec3R | x ≠ 0})
      (fun _ hx ↦ hx) 5 hε₀ hμ₀ hangFreq (halfWaveDipoleAE I lam) 0

/-- Free-space Maxwell verification for the half-wave dipole away from the origin. -/
theorem halfWaveDipole_satisfiesFreeSpaceMaxwell {lam : ℝ} (hlam : 0 < lam) (I : ℝ) :
    SatisfiesFreeSpaceMaxwell {x : Vec3R | x ≠ 0} (2 * π / lam)
      (halfWaveDipoleElectric 1 I lam) (halfWaveDipoleMagnetic I lam) :=
  satisfiesMaxwellEquations_multipoleSum_freeSpace (fun _ hx ↦ hx) 5
    (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hlam.ne') (halfWaveDipoleAE I lam) 0

/-- Exact recovery of every multipole coefficient $a_E(l, m)$ ($1 \le l$, $|m| \le l$) from
$\hat{r} \cdot \mathbf{E}$ on the $r_0 = \lambda/4$ sphere ($k r_0 = \pi/2$), validating
`Dipole_Comparision.png`. -/
theorem halfWaveDipoleAE_eq_radial_integral {Z₀ lam : ℝ} (hZ₀ : 0 < Z₀) (hlam : 0 < lam)
    (I : ℝ) {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) :
    halfWaveDipoleAE I lam l m =
      (1 / (Z₀ : ℂ)) * (1 / Complex.sphericalHankel1 l ((π / 2 : ℝ) : ℂ)) *
        (((π / 2 : ℝ) : ℂ) / (degreeFactor l : ℂ)) *
        vectorSphericalInner (paperVectorHarmonicY l m)
          (fun u ↦ halfWaveDipoleElectric Z₀ I lam ((lam / 4) • u)) := by
  have hexp := (isOutgoingMultipoleExpansionOnExterior_def _ _ _ _ _ _ _).mp
    (halfWaveDipole_isOutgoingMultipoleOnExterior hZ₀ hlam I)
  have hkr : ((2 * π / lam : ℝ) : ℂ) * ((lam / 4 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hlam.ne']; ring
  have hh : Complex.sphericalHankel1 l (((2 * π / lam : ℝ) : ℂ) * ((lam / 4 : ℝ) : ℂ)) ≠ 0 := by
    rw [hkr]; exact Complex.sphericalHankel1_ofReal_ne_zero l (by positivity)
  simpa only [hkr] using coeffAE_eq_radial_integral (hexp.2 (lam / 4) le_rfl) hl hm hh

/-- Exterior uniqueness from the $\lambda/4$-sphere radial field: any outgoing multipole field
matching the radial half-wave dipole fields on $\partial B(0, \lambda/4)$ recovers
`(halfWaveDipoleAE I lam, 0)` and agrees everywhere on $\{y : \lambda/4 \le \|y\|_2\}$. -/
theorem halfWaveDipole_eqOn_exterior_of_matchesRadial {Z₀ μ₀ lam : ℝ} (hZ₀ : 0 < Z₀)
    (hμ₀ : μ₀ ≠ 0) (hlam : 0 < lam) (I : ℝ) {aE aM : ℕ → ℤ → ℂ} {E H : Vec3R → Vec3C}
    (hexp : IsOutgoingMultipoleExpansionOnExterior (lam / 4) (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ)
      aE aM E H)
    (hrad : MatchesRadialOnSphere (lam / 4) E (magneticInductionOf μ₀ H)
      (halfWaveDipoleElectric Z₀ I lam) (magneticInductionOf μ₀ (halfWaveDipoleMagnetic I lam))) :
    (∀ l m, 1 ≤ l → m.natAbs ≤ l → aE l m = halfWaveDipoleAE I lam l m ∧ aM l m = 0) ∧
      (∀ y : Vec3R, lam / 4 ≤ euclidNormR y →
        E y = halfWaveDipoleElectric Z₀ I lam y ∧ H y = halfWaveDipoleMagnetic I lam y) := by
  have hkR : 2 * π / lam ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam.ne'
  have ht := tfae_exteriorCharacterization_of_isOutgoingMultipoleOnExterior hμ₀ hkR hexp
    (halfWaveDipole_isOutgoingMultipoleOnExterior hZ₀ hlam I)
  have h5 := (ht.out 1 5).mp hrad
  exact ⟨(ht.out 1 4).mp hrad, fun y hy ↦ ⟨(h5 y hy).1, (h5 y hy).2.1⟩⟩

/-! ### Radial Source, Angular Symmetries, Polarization, and Decay -/

private lemma smul_sphericalUnitR_ne_zero {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    r • sphericalUnitR θ φ ≠ 0 := fun h0 ↦ by
  have h2 := congrArg normSqR h0
  rw [normSqR_smul, normSqR_sphericalUnitR, mul_one, normSqR_zero] at h2
  exact hr.ne' (sq_eq_zero_iff.mp h2)

private lemma euclidNormR_smul_sphericalUnitR {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    euclidNormR (r • sphericalUnitR θ φ) = r := by
  rw [euclidNormR_smul_nonneg hr.le, euclidNormR_def, normSqR_sphericalUnitR,
    Real.sqrt_one, mul_one]

private lemma deriv_sphericalHarmonic_zero_right (l : ℕ) (φ θ : ℝ) :
    deriv (fun t ↦ sphericalHarmonic l 0 φ t) θ =
      -(Real.sin θ : ℂ) * ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
        (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ) := by
  have hd := (((Polynomial.legendre l).hasDerivAt (Real.cos θ)).comp θ
    (Real.hasDerivAt_cos θ)).const_mul (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)))
  have hfn : (fun t ↦ sphericalHarmonic l 0 φ t) = fun t ↦
      ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
        ((fun x ↦ (Polynomial.legendre l).eval x) ∘ Real.cos) t : ℝ) : ℂ) :=
    funext fun t ↦ sphericalHarmonic_zero_right l φ t
  rw [hfn, hd.ofReal_comp.deriv]; push_cast; ring

private lemma sum_Icc_one_five {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ l ∈ Finset.Icc 1 5, f l = f 1 + f 2 + f 3 + f 4 + f 5 := by
  have hset : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hset]; simp [add_assoc]

/-- Exact closed form of the radial component $\hat{r} \cdot \mathbf{E}$ of the half-wave dipole
for $r > 0$ and $\theta \in [0, \pi]$: only $(1, 0)$, $(3, 0)$, and $(5, 0)$ contribute. -/
theorem halfWaveDipole_radial_eq (Z₀ I : ℝ) {lam r θ : ℝ} (hlam : lam ≠ 0) (hr : 0 < r)
    (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) =
      let k : ℂ := ((2 * π / lam : ℝ) : ℂ)
      let kr : ℂ := k * (r : ℂ)
      (Z₀ : ℂ) / kr *
        (halfWaveDipoleAE I lam 1 0 * (degreeFactor 1 : ℂ) *
            Complex.sphericalHankel1 1 kr * sphericalHarmonic 1 0 φ θ +
          halfWaveDipoleAE I lam 3 0 * (degreeFactor 3 : ℂ) *
            Complex.sphericalHankel1 3 kr * sphericalHarmonic 3 0 φ θ +
          halfWaveDipoleAE I lam 5 0 * (degreeFactor 5 : ℂ) *
            Complex.sphericalHankel1 5 kr * sphericalHarmonic 5 0 φ θ) := by
  have hx := smul_sphericalUnitR_ne_zero hr θ φ
  have hk := wavenumber_ne_zero hlam
  have hnorm := euclidNormR_smul_sphericalUnitR hr θ φ
  have hrr : realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
      realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_unitRadialNormal hx,
      Complex.ofReal_one]
  rw [halfWaveDipoleElectric_apply, multipoleElectricSum_apply, dotProduct_sum]
  have hmode (l : ℕ) (m : ℤ) :
      realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
          expandedElectricMode (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) l m
            (halfWaveDipoleAE I lam l m) 0 (r • sphericalUnitR θ φ) =
        (Z₀ : ℂ) * (halfWaveDipoleAE I lam l m * (1 / (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) *
          (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)))) *
          sphericalHarmonic l m φ θ := by
    rw [expandedElectricMode_eq_riccati (Z₀ : ℂ) hk l m _ _ hx, hnorm, dotProduct_smul,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dot_unitRadialNormal_paperVectorHarmonicZ, dot_unitRadialNormal_paperVectorHarmonicX,
      paperVectorHarmonicY_eq_smul_unitRadialNormal, dotProduct_smul, hrr,
      paperHarmonicY_polar l m hr hθ φ]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]; ring
  have hinner (l : ℕ) :
      (∑ m ∈ azimuthalRange l, realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
          expandedElectricMode (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) l m
            (halfWaveDipoleAE I lam l m) ((0 : ℕ → ℤ → ℂ) l m) (r • sphericalUnitR θ φ)) =
        realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
          expandedElectricMode (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) l 0
            (halfWaveDipoleAE I lam l 0) 0 (r • sphericalUnitR θ φ) := by
    refine Finset.sum_eq_single (0 : ℤ) (fun m _ hm0 ↦ ?_) (fun h0 ↦ ?_)
    · change realToComplexVec _ ⬝ᵥ expandedElectricMode _ _ l m _ 0 _ = 0
      rw [hmode, halfWaveDipoleAE_eq_zero_of_ne_zero I lam l hm0]; simp
    · exact absurd (order_mem_azimuthalRange.mpr (by simp)) h0
  simp_rw [dotProduct_sum, hinner, sum_Icc_one_five, hmode]
  have ha2 : halfWaveDipoleAE I lam 2 0 = 0 := by simp
  have ha4 : halfWaveDipoleAE I lam 4 0 = 0 := by simp
  rw [ha2, ha4]; simp only [zero_mul, mul_zero, add_zero]; ring

/-- Exact closed form of $\mathbf{r} \cdot \mathbf{E}$ on the $r_0 = \lambda/4$ sphere
($k r_0 = \pi/2$), matching `rE_Dipole_Coeff.png`. -/
theorem halfWaveDipole_r_dot_E_eq_on_quarterWave (Z₀ I : ℝ) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    realToComplexVec ((lam / 4) • sphericalUnitR θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam ((lam / 4) • sphericalUnitR θ φ) =
      (Z₀ : ℂ) / ((2 * π / lam : ℝ) : ℂ) *
        (halfWaveDipoleAE I lam 1 0 * (degreeFactor 1 : ℂ) *
            Complex.sphericalHankel1 1 ((π / 2 : ℝ) : ℂ) * sphericalHarmonic 1 0 φ θ +
          halfWaveDipoleAE I lam 3 0 * (degreeFactor 3 : ℂ) *
            Complex.sphericalHankel1 3 ((π / 2 : ℝ) : ℂ) * sphericalHarmonic 3 0 φ θ +
          halfWaveDipoleAE I lam 5 0 * (degreeFactor 5 : ℂ) *
            Complex.sphericalHankel1 5 ((π / 2 : ℝ) : ℂ) * sphericalHarmonic 5 0 φ θ) := by
  have hr : 0 < lam / 4 := by positivity
  have hkr : ((2 * π / lam : ℝ) : ℂ) * ((lam / 4 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hlam.ne']; ring
  have hcoeff : ((lam / 4 : ℝ) : ℂ) * ((Z₀ : ℂ) / ((π / 2 : ℝ) : ℂ)) =
      (Z₀ : ℂ) / ((2 * π / lam : ℝ) : ℂ) := by
    push_cast; field_simp [hlam.ne', Real.pi_ne_zero]; ring
  have hnorm : realToComplexVec ((lam / 4) • sphericalUnitR θ φ) = ((lam / 4 : ℝ) : ℂ) •
      realToComplexVec (unitRadialNormal ((lam / 4) • sphericalUnitR θ φ)) := by
    rw [unitRadialNormal_smul_sphericalUnitR hr, realToComplexVec_smul]
  rw [hnorm, smul_dotProduct, halfWaveDipole_radial_eq Z₀ I hlam.ne' hr hθ φ]
  dsimp only; rw [hkr, smul_eq_mul, ← mul_assoc, hcoeff]

/-- Azimuthal ($\varphi$) independence of the radial dipole field (`rE_Dipole_Coeff.png`). -/
theorem halfWaveDipole_radial_phi_indep (Z₀ I : ℝ) {lam r θ : ℝ} (hlam : lam ≠ 0) (hr : 0 < r)
    (hθ : θ ∈ Icc 0 π) (φ₁ φ₂ : ℝ) :
    realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ₁)) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ₁) =
      realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ₂)) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ₂) := by
  rw [halfWaveDipole_radial_eq Z₀ I hlam hr hθ φ₁, halfWaveDipole_radial_eq Z₀ I hlam hr hθ φ₂]
  simp only [sphericalHarmonic_zero_right]

/-- Equatorial reflection oddness $\theta \mapsto \pi - \theta$ of the radial dipole field. -/
theorem halfWaveDipole_radial_odd_theta (Z₀ I : ℝ) {lam r θ : ℝ} (hlam : lam ≠ 0) (hr : 0 < r)
    (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    realToComplexVec (unitRadialNormal (r • sphericalUnitR (π - θ) φ)) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR (π - θ) φ) =
      -(realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) := by
  have hθ' : π - θ ∈ Icc 0 π := ⟨sub_nonneg.mpr hθ.2, sub_le_self π hθ.1⟩
  have hodd (l : ℕ) (hl : l % 2 = 1) :
      sphericalHarmonic l 0 φ (π - θ) = -sphericalHarmonic l 0 φ θ := by
    simp only [sphericalHarmonic_zero_right, Real.cos_pi_sub, Polynomial.legendre_eval_neg,
      Odd.neg_one_pow (Nat.odd_iff.mpr hl)]
    push_cast; ring
  rw [halfWaveDipole_radial_eq Z₀ I hlam hr hθ' φ, halfWaveDipole_radial_eq Z₀ I hlam hr hθ φ,
    hodd 1 (by decide), hodd 3 (by decide), hodd 5 (by decide)]
  ring

/-- Vanishing of the radial half-wave dipole field on the equatorial plane $\theta = \pi / 2$. -/
theorem halfWaveDipole_radial_equator_eq_zero (Z₀ I : ℝ) {lam r : ℝ} (hlam : lam ≠ 0)
    (hr : 0 < r) (φ : ℝ) :
    realToComplexVec (unitRadialNormal (r • sphericalUnitR (π / 2) φ)) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR (π / 2) φ) = 0 := by
  have hodd := halfWaveDipole_radial_odd_theta Z₀ I hlam hr (θ := π / 2)
    ⟨by positivity, by linarith [Real.pi_pos]⟩ φ
  rw [show π - π / 2 = π / 2 by ring] at hodd
  have h2 : (2 : ℂ) * (realToComplexVec (unitRadialNormal (r • sphericalUnitR (π / 2) φ)) ⬝ᵥ
      halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR (π / 2) φ)) = 0 := by
    linear_combination hodd
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Vanishing of the azimuthal $\hat{\varphi}$-component of the half-wave dipole electric field
for $r > 0$ and $\theta \in (0, \pi)$. -/
theorem halfWaveDipole_phi_component_eq_zero (Z₀ I : ℝ) {lam r θ : ℝ} (hlam : lam ≠ 0)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) = 0 := by
  have hx := smul_sphericalUnitR_ne_zero hr θ φ
  have hk := wavenumber_ne_zero hlam
  rw [halfWaveDipoleElectric_apply, multipoleElectricSum_apply, dotProduct_sum]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : m = 0
  · subst hm
    have hZ0 : realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
        paperVectorHarmonicZ l 0 (r • sphericalUnitR θ φ) = 0 := by
      rw [paperVectorHarmonicZ_polar (Finset.mem_Icc.mp hl).1 (by omega) hr hθ φ,
        deriv_sphericalHarmonic_theta l 0 φ θ]
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_smul, add_zero, dotProduct_smul,
        realToComplexVec_dotProduct, smul_eq_mul]
      rw [dotProduct_comm, dot_sphericalUnitTheta_sphericalUnitPhi]; simp
    rw [expandedElectricMode_eq_riccati (Z₀ : ℂ) hk l 0 _ _ hx, dotProduct_smul, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul,
      paperVectorHarmonicY_eq_smul_unitRadialNormal, unitRadialNormal_smul_sphericalUnitR hr,
      dotProduct_smul, realToComplexVec_dotProduct, dotProduct_comm,
      dot_sphericalUnitR_sphericalUnitPhi, hZ0]
    simp
  · rw [halfWaveDipoleAE_eq_zero_of_ne_zero I lam l hm]; simp [expandedElectricMode_apply]

/-- Angular factor multiplying $\sin\theta$ in the $\hat{\theta}$-component of the half-wave
dipole electric field. -/
def dipoleThetaFactor (Z₀ I lam r θ : ℝ) : ℂ :=
  -(Z₀ : ℂ) / (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) *
    ∑ l ∈ ({1, 3, 5} : Finset ℕ),
      halfWaveDipoleAE I lam l 0 *
        Complex.riccatiHankel1 l (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) / (degreeFactor l : ℂ) *
        ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
          (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ)

lemma dipoleThetaFactor_def (Z₀ I lam r : ℝ) :
    dipoleThetaFactor Z₀ I lam r = fun θ ↦
      -(Z₀ : ℂ) / (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) *
        ∑ l ∈ ({1, 3, 5} : Finset ℕ),
          halfWaveDipoleAE I lam l 0 *
            Complex.riccatiHankel1 l (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) /
            (degreeFactor l : ℂ) * ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
              (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ) := by
  rfl

@[simp] lemma dipoleThetaFactor_apply (Z₀ I lam r θ : ℝ) :
    dipoleThetaFactor Z₀ I lam r θ =
      -(Z₀ : ℂ) / (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) *
        ∑ l ∈ ({1, 3, 5} : Finset ℕ),
          halfWaveDipoleAE I lam l 0 *
            Complex.riccatiHankel1 l (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) /
            (degreeFactor l : ℂ) * ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
              (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ) := by
  rfl

/-- Explicit $\sin \theta$ factorization of the colatitude $\hat{\theta}$-component of the
half-wave dipole electric field for $r > 0$ and $\theta \in (0, \pi)$ (axis nulls at
$0^\circ, 180^\circ$ in `Dipole_Comparision.png`). -/
theorem halfWaveDipole_theta_component_factor_sin (Z₀ I : ℝ) {lam r θ : ℝ} (hlam : lam ≠ 0)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) =
      (Real.sin θ : ℂ) * dipoleThetaFactor Z₀ I lam r θ := by
  have hx := smul_sphericalUnitR_ne_zero hr θ φ
  have hk := wavenumber_ne_zero hlam
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsin : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hnorm := euclidNormR_smul_sphericalUnitR hr θ φ
  have hthR : realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
      realToComplexVec (sphericalUnitR θ φ) = 0 := by
    rw [realToComplexVec_dotProduct, dotProduct_comm, dot_sphericalUnitR_sphericalUnitTheta,
      Complex.ofReal_zero]
  have hthT : realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
      realToComplexVec (sphericalUnitTheta θ φ) = 1 := by
    rw [realToComplexVec_dotProduct, ← normSqR_def, normSqR_sphericalUnitTheta,
      Complex.ofReal_one]
  have hmode (l : ℕ) (hl : 1 ≤ l) :
      realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
          expandedElectricMode (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) l 0
            (halfWaveDipoleAE I lam l 0) 0 (r • sphericalUnitR θ φ) =
        (Real.sin θ : ℂ) * (-(Z₀ : ℂ) / (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) *
          (halfWaveDipoleAE I lam l 0 *
            Complex.riccatiHankel1 l (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) /
            (degreeFactor l : ℂ) * ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
              (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ))) := by
    have hdeg := degreeFactor_cast_ne_zero hl
    rw [expandedElectricMode_eq_riccati (Z₀ : ℂ) hk l 0 _ _ hx, hnorm,
      paperVectorHarmonicY_eq_smul_unitRadialNormal, unitRadialNormal_smul_sphericalUnitR hr,
      paperVectorHarmonicZ_polar hl (by omega) hr hθ φ,
      deriv_sphericalHarmonic_theta l 0 φ θ, deriv_sphericalHarmonic_zero_right]
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_smul, add_zero, dotProduct_smul,
      dotProduct_add, hthR, hthT, smul_eq_mul, mul_one]
    field_simp [hk, hrC, hdeg, hsin, Complex.I_ne_zero]; ring
  rw [halfWaveDipoleElectric_apply, multipoleElectricSum_apply, dotProduct_sum]
  have hinner (l : ℕ) :
      (∑ m ∈ azimuthalRange l, realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
          expandedElectricMode (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) l m
            (halfWaveDipoleAE I lam l m) ((0 : ℕ → ℤ → ℂ) l m) (r • sphericalUnitR θ φ)) =
        realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
          expandedElectricMode (Z₀ : ℂ) ((2 * π / lam : ℝ) : ℂ) l 0
            (halfWaveDipoleAE I lam l 0) 0 (r • sphericalUnitR θ φ) := by
    refine Finset.sum_eq_single (0 : ℤ) (fun m _ hm0 ↦ ?_) (fun h0 ↦ ?_)
    · rw [halfWaveDipoleAE_eq_zero_of_ne_zero I lam l hm0]; simp [expandedElectricMode_apply]
    · exact absurd (order_mem_azimuthalRange.mpr (by simp)) h0
  simp_rw [dotProduct_sum, hinner]
  rw [sum_Icc_one_five, hmode 1 (by decide), hmode 2 (by decide), hmode 3 (by decide),
    hmode 4 (by decide), hmode 5 (by decide)]
  have ha2 : halfWaveDipoleAE I lam 2 0 = 0 := by simp
  have ha4 : halfWaveDipoleAE I lam 4 0 = 0 := by simp
  rw [ha2, ha4]; simp only [zero_mul, zero_div, mul_zero, add_zero]
  rw [dipoleThetaFactor_apply, Finset.mul_sum, Finset.mul_sum]
  have h13 : (1 : ℕ) ∉ ({3, 5} : Finset ℕ) := by decide
  have h35 : (3 : ℕ) ∉ ({5} : Finset ℕ) := by decide
  rw [Finset.sum_insert h13, Finset.sum_insert h35, Finset.sum_singleton]; ring

/-- Vanishing of the $\hat{\theta}$-component of the half-wave dipole electric field at both
axis endpoints $\theta \to 0^+$ and $\theta \to \pi^-$. -/
theorem halfWaveDipole_theta_tendsto_zero_axis (Z₀ I : ℝ) {lam r : ℝ} (hlam : lam ≠ 0)
    (hr : 0 < r) (φ : ℝ) :
    Tendsto (fun θ ↦ realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun θ ↦ realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) (𝓝[<] π) (𝓝 0) := by
  have hfac : Continuous (fun θ : ℝ ↦ dipoleThetaFactor Z₀ I lam r θ) := by
    rw [dipoleThetaFactor_def]
    have h13 : (1 : ℕ) ∉ ({3, 5} : Finset ℕ) := by decide
    have h35 : (3 : ℕ) ∉ ({5} : Finset ℕ) := by decide
    simp_rw [Finset.sum_insert h13, Finset.sum_insert h35, Finset.sum_singleton]
    have ht (l : ℕ) : Continuous (fun θ : ℝ ↦
        halfWaveDipoleAE I lam l 0 *
          Complex.riccatiHankel1 l (((2 * π / lam : ℝ) : ℂ) * (r : ℂ)) / (degreeFactor l : ℂ) *
          ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
            (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
        ((Polynomial.derivative (Polynomial.legendre l)).continuous.comp Real.continuous_cos)))
    exact continuous_const.mul ((ht 1).add ((ht 3).add (ht 5)))
  have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ : ℂ) * dipoleThetaFactor Z₀ I lam r θ) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).mul hfac
  have hev0 : (fun θ ↦ realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) =ᶠ[𝓝[>] 0]
      fun θ ↦ (Real.sin θ : ℂ) * dipoleThetaFactor Z₀ I lam r θ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun θ hθ ↦
      halfWaveDipole_theta_component_factor_sin Z₀ I hlam hr hθ φ
  have hevPi : (fun θ ↦ realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) =ᶠ[𝓝[<] π]
      fun θ ↦ (Real.sin θ : ℂ) * dipoleThetaFactor Z₀ I lam r θ :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT Real.pi_pos) fun θ hθ ↦
      halfWaveDipole_theta_component_factor_sin Z₀ I hlam hr hθ φ
  refine ⟨Tendsto.congr' hev0.symm ?_, Tendsto.congr' hevPi.symm ?_⟩
  · simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · simpa using (hcont.tendsto π).mono_left nhdsWithin_le_nhds

/-! ### Radial $O(r^{-2})$ vs. Transverse $O(r^{-1})$ Decay -/

/-- Exact $O(r^{-1})$ upper bound on `Complex.sphericalHankel1 l (k * r)` for $k \ne 0$ and
$r \ge 1$. -/
theorem norm_sphericalHankel1_mul_ofReal_le (l : ℕ) {k : ℝ} (hk : k ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → ‖Complex.sphericalHankel1 l ((k * r : ℝ) : ℂ)‖ ≤ C / r := by
  let c : ℝ := min 1 |k|
  have hc_pos : 0 < c := lt_min one_pos (abs_pos.mpr hk)
  let A : ℝ := ∑ m ∈ Finset.range (l + 1), (Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m
  have hA_pos : 0 < A := by
    have h0 : (1 : ℝ) = (Complex.hankelCoeff l 0 : ℝ) / (2 : ℝ) ^ 0 := by
      simp [Complex.hankelCoeff_zero_right]
    have h1 : (1 : ℝ) ≤ A := h0 ▸ Finset.single_le_sum
      (f := fun m ↦ (Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m)
      (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos l))
    linarith
  refine ⟨A / (c ^ l * |k|), by positivity, fun r hr ↦ ?_⟩
  have hkr_ne : k * r ≠ 0 := mul_ne_zero hk (by linarith)
  have habs : c ≤ |k * r| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < r by linarith)]
    exact (min_le_right 1 |k|).trans (le_mul_of_one_le_right (abs_nonneg k) hr)
  have hpoly : ‖Complex.hankelPolyFactor l ((k * r : ℝ) : ℂ)‖ ≤
      ∑ m ∈ Finset.range (l + 1),
        ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) * |k * r| ^ (l - m) := by
    rw [Complex.hankelPolyFactor_def, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I,
      one_pow, one_mul,
      show Complex.I * ((k * r : ℝ) : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_div, norm_natCast, norm_pow, Complex.norm_ofNat, norm_pow,
      Complex.norm_I, one_pow, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.sphericalHankel1_eq_hankelPolyFactor_div l (Complex.ofReal_ne_zero.mpr hkr_ne),
    norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right hpoly (by positivity)).trans ?_
  rw [Finset.sum_div]
  calc ∑ m ∈ Finset.range (l + 1),
        ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) * |k * r| ^ (l - m) / |k * r| ^ (l + 1)
      ≤ ∑ m ∈ Finset.range (l + 1),
        ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) / (c ^ l * |k|) / r := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hz_pos : 0 < |k * r| := abs_pos.mpr hkr_ne
        have hpow_eq : |k * r| ^ (l + 1) = |k * r| ^ (l - m) * |k * r| ^ m * |k * r| := by
          calc |k * r| ^ (l + 1) = |k * r| ^ ((l - m) + m + 1) := by rw [Nat.sub_add_cancel hm_le]
            _ = |k * r| ^ (l - m) * |k * r| ^ m * |k * r| := by rw [pow_add, pow_add, pow_one]
        have hmul_le : c ^ l * (|k| * r) ≤ |k * r| ^ m * |k * r| := by
          have hkr_abs : |k| * r = |k * r| := by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < r by linarith)]
          rw [hkr_abs]
          exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one hc_pos.le (min_le_left 1 |k|)
            hm_le).trans (pow_le_pow_left₀ hc_pos.le habs m)) (abs_nonneg _)
        have hdiv : |k * r| ^ (l - m) / |k * r| ^ (l + 1) ≤ 1 / (c ^ l * (|k| * r)) := by
          have hdiv_eq : |k * r| ^ (l - m) / |k * r| ^ (l + 1) = 1 / (|k * r| ^ m * |k * r|) := by
            rw [hpow_eq]; field_simp [hz_pos.ne']
          exact hdiv_eq.le.trans (one_div_le_one_div_of_le (by positivity) hmul_le)
        calc ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) * |k * r| ^ (l - m) / |k * r| ^ (l + 1)
            = ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) *
                (|k * r| ^ (l - m) / |k * r| ^ (l + 1)) := by ring
          _ ≤ ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) * (1 / (c ^ l * (|k| * r))) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = ((Complex.hankelCoeff l m : ℝ) / (2 : ℝ) ^ m) / (c ^ l * |k|) / r := by ring
    _ = A / (c ^ l * |k|) / r := by simp only [A, Finset.sum_div]

/-- Radial $O(r^{-2})$ decay bound on $h_l^{(1)}(kr) / (kr)$ for $k \ne 0$ and $r \ge 1$. -/
theorem norm_sphericalHankel1_div_mul_le (l : ℕ) {k : ℝ} (hk : k ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖Complex.sphericalHankel1 l ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ))‖ ≤ C / r ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := norm_sphericalHankel1_mul_ofReal_le l hk
  refine ⟨C / |k|, by positivity, fun r hr ↦ ?_⟩
  rw [← Complex.ofReal_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < r by linarith)]
  calc ‖Complex.sphericalHankel1 l ((k * r : ℝ) : ℂ)‖ / (|k| * r)
      ≤ (C / r) / (|k| * r) := div_le_div_of_nonneg_right (hbd r hr) (by positivity)
    _ = (C / |k|) / r ^ 2 := by ring

/-- Transverse $O(r^{-1})$ decay bound on $\mathcal{H}_l(kr) / (kr)$ for $k \ne 0$ and
$r \ge 1$. -/
theorem norm_riccatiHankel1_div_mul_le (l : ℕ) {k : ℝ} (hk : k ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
      ‖Complex.riccatiHankel1 l ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ))‖ ≤ C / r := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_sphericalHankel1_div_mul_le l hk
  obtain ⟨C₂, hC₂, hbd₂⟩ := norm_sphericalHankel1_mul_ofReal_le (l + 1) hk
  refine ⟨((l : ℝ) + 1) * C₁ + C₂, by positivity, fun r hr ↦ ?_⟩
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hkr : (k : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero hkC hrC
  have heq : Complex.riccatiHankel1 l ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ)) =
      ((l : ℂ) + 1) * (Complex.sphericalHankel1 l ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ))) -
        Complex.sphericalHankel1 (l + 1) ((k : ℂ) * (r : ℂ)) := by
    rw [Complex.riccatiHankel1_eq l hkr]; field_simp [hkC, hrC]
  have h1 : ‖((l : ℂ) + 1) *
      (Complex.sphericalHankel1 l ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ)))‖ ≤
      ((l : ℝ) + 1) * C₁ / r := by
    rw [norm_mul, show ((l : ℂ) + 1) = (((l : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
    have hsq : C₁ / r ^ 2 ≤ C₁ / r :=
      div_le_div_of_nonneg_left hC₁.le (by linarith) (by nlinarith)
    exact (mul_le_mul_of_nonneg_left ((hbd₁ r hr).trans hsq) (by positivity)).trans_eq (by ring)
  have h2 := hbd₂ r hr; rw [Complex.ofReal_mul] at h2
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Exact leading far-field asymptotics of the dominant dipole Riccati--Hankel mode:
$|k r| \, |\mathcal{H}_1(k r) / (k r)| \to 1$ as $r \to +\infty$ for nonzero real $k$. -/
theorem tendsto_norm_mul_riccatiHankel1_one_div {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun r : ℝ ↦
      |k * r| * ‖Complex.riccatiHankel1 1 ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ))‖)
      atTop (𝓝 1) := by
  have heq : ∀ z : ℂ, z ≠ 0 → Complex.riccatiHankel1 1 z =
      Complex.exp (Complex.I * z) * (-Complex.I + 1 / z + Complex.I / z ^ 2) := fun z hz ↦ by
    rw [Complex.riccatiHankel1_eq 1 hz, Complex.sphericalHankel1_add_two 0 hz,
      Complex.sphericalHankel1_zero_eq hz, Complex.sphericalHankel1_one_eq hz]
    norm_num; field_simp [hz, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
  have hev : (fun r : ℝ ↦
      |k * r| * ‖Complex.riccatiHankel1 1 ((k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ))‖) =ᶠ[atTop]
      fun r : ℝ ↦
        ‖-Complex.I + 1 / ((k : ℂ) * (r : ℂ)) + Complex.I / ((k : ℂ) * (r : ℂ)) ^ 2‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hkr_ne : k * r ≠ 0 := mul_ne_zero hk (by linarith)
    have hkr_C : (k : ℂ) * (r : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul]; exact Complex.ofReal_ne_zero.mpr hkr_ne
    rw [norm_div, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (abs_ne_zero.mpr hkr_ne), Complex.ofReal_mul, heq _ hkr_C, norm_mul,
      show Complex.I * ((k : ℂ) * (r : ℂ)) = ((k * r : ℝ) : ℂ) * Complex.I by
        rw [Complex.ofReal_mul]; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hinv0 : Tendsto (fun r : ℝ ↦ ((k : ℂ) * (r : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop (abs_pos.mpr hk) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simp [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < r by linarith)]
  have hsum : Tendsto (fun r : ℝ ↦
      -Complex.I + 1 / ((k : ℂ) * (r : ℂ)) + Complex.I / ((k : ℂ) * (r : ℂ)) ^ 2)
      atTop (𝓝 (-Complex.I)) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 / ((k : ℂ) * (r : ℂ))) atTop (𝓝 0) := by
      simpa [one_div] using hinv0
    have h2 : Tendsto (fun r : ℝ ↦ Complex.I / ((k : ℂ) * (r : ℂ)) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, pow_two] using
        (tendsto_const_nhds (x := Complex.I)).mul (hinv0.mul hinv0)
    simpa using (tendsto_const_nhds.add h1).add h2
  exact Tendsto.congr' hev.symm (by simpa [norm_neg, Complex.norm_I] using hsum.norm)

private lemma norm_poly_cos_le (p : Polynomial ℝ) (θ : ℝ) :
    |p.eval (Real.cos θ)| ≤ ∑ i ∈ p.support, |p.coeff i| := by
  rw [Polynomial.eval_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))

/-- Uniform radial $O(r^{-2})$ decay of the half-wave dipole radial field $\hat{r} \cdot E$
for $r \ge 1$. -/
theorem halfWaveDipole_radial_decay (Z₀ I : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → ∀ θ ∈ Icc 0 π, ∀ φ : ℝ,
      ‖realToComplexVec (unitRadialNormal (r • sphericalUnitR θ φ)) ⬝ᵥ
          halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)‖ ≤ C / r ^ 2 := by
  let kR : ℝ := 2 * π / lam
  have hkR : kR ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_sphericalHankel1_div_mul_le 1 hkR
  obtain ⟨C₃, hC₃, hbd₃⟩ := norm_sphericalHankel1_div_mul_le 3 hkR
  obtain ⟨C₅, hC₅, hbd₅⟩ := norm_sphericalHankel1_div_mul_le 5 hkR
  let M (l : ℕ) : ℝ := Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
    ∑ i ∈ (Polynomial.legendre l).support, |(Polynomial.legendre l).coeff i|
  let B : ℝ := |Z₀| * (‖halfWaveDipoleAE I lam 1 0‖ * degreeFactor 1 * M 1 * C₁ +
    ‖halfWaveDipoleAE I lam 3 0‖ * degreeFactor 3 * M 3 * C₃ +
    ‖halfWaveDipoleAE I lam 5 0‖ * degreeFactor 5 * M 5 * C₅) + 1
  have hMnn (l : ℕ) : 0 ≤ M l :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hBpos : 0 < B := by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (halfWaveDipoleAE I lam 1 0))
      (degreeFactor_nonneg 1)) (hMnn 1)) hC₁.le
    have h3 := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (halfWaveDipoleAE I lam 3 0))
      (degreeFactor_nonneg 3)) (hMnn 3)) hC₃.le
    have h5 := mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (halfWaveDipoleAE I lam 5 0))
      (degreeFactor_nonneg 5)) (hMnn 5)) hC₅.le
    dsimp only [B]; linarith [mul_nonneg (abs_nonneg Z₀) (add_nonneg (add_nonneg h1 h3) h5)]
  refine ⟨B, hBpos, fun r hr θ hθ φ ↦ ?_⟩
  rw [halfWaveDipole_radial_eq Z₀ I hlam (by linarith) hθ φ]; dsimp only
  have hterm (l : ℕ) (Cl : ℝ) (hbd :
      ‖Complex.sphericalHankel1 l ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))‖ ≤ Cl / r ^ 2) :
      ‖halfWaveDipoleAE I lam l 0 * (degreeFactor l : ℂ) * sphericalHarmonic l 0 φ θ *
          (Complex.sphericalHankel1 l ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ)))‖ ≤
        ‖halfWaveDipoleAE I lam l 0‖ * degreeFactor l * M l * Cl / r ^ 2 := by
    have hY : ‖sphericalHarmonic l 0 φ θ‖ ≤ M l := by
      rw [sphericalHarmonic_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_poly_cos_le (Polynomial.legendre l) θ)
        (Real.sqrt_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, norm_degreeFactor_cast]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hY (mul_nonneg (norm_nonneg _)
      (degreeFactor_nonneg l))) hbd (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _)
      (degreeFactor_nonneg l)) (hMnn l))).trans_eq (by ring)
  rw [show (Z₀ : ℂ) / ((kR : ℂ) * (r : ℂ)) *
      (halfWaveDipoleAE I lam 1 0 * (degreeFactor 1 : ℂ) *
          Complex.sphericalHankel1 1 ((kR : ℂ) * (r : ℂ)) * sphericalHarmonic 1 0 φ θ +
        halfWaveDipoleAE I lam 3 0 * (degreeFactor 3 : ℂ) *
          Complex.sphericalHankel1 3 ((kR : ℂ) * (r : ℂ)) * sphericalHarmonic 3 0 φ θ +
        halfWaveDipoleAE I lam 5 0 * (degreeFactor 5 : ℂ) *
          Complex.sphericalHankel1 5 ((kR : ℂ) * (r : ℂ)) * sphericalHarmonic 5 0 φ θ) =
      (Z₀ : ℂ) * (halfWaveDipoleAE I lam 1 0 * (degreeFactor 1 : ℂ) * sphericalHarmonic 1 0 φ θ *
          (Complex.sphericalHankel1 1 ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))) +
        halfWaveDipoleAE I lam 3 0 * (degreeFactor 3 : ℂ) * sphericalHarmonic 3 0 φ θ *
          (Complex.sphericalHankel1 3 ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))) +
        halfWaveDipoleAE I lam 5 0 * (degreeFactor 5 : ℂ) * sphericalHarmonic 5 0 φ θ *
          (Complex.sphericalHankel1 5 ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ)))) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hB_le : |Z₀| * (‖halfWaveDipoleAE I lam 1 0‖ * degreeFactor 1 * M 1 * C₁ / r ^ 2 +
      ‖halfWaveDipoleAE I lam 3 0‖ * degreeFactor 3 * M 3 * C₃ / r ^ 2 +
      ‖halfWaveDipoleAE I lam 5 0‖ * degreeFactor 5 * M 5 * C₅ / r ^ 2) ≤ B / r ^ 2 := by
    calc |Z₀| * (‖halfWaveDipoleAE I lam 1 0‖ * degreeFactor 1 * M 1 * C₁ / r ^ 2 +
          ‖halfWaveDipoleAE I lam 3 0‖ * degreeFactor 3 * M 3 * C₃ / r ^ 2 +
          ‖halfWaveDipoleAE I lam 5 0‖ * degreeFactor 5 * M 5 * C₅ / r ^ 2)
        = (B - 1) / r ^ 2 := by dsimp only [B]; ring
      _ ≤ B / r ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hterm 1 C₁ (hbd₁ r hr)) (hterm 3 C₃ (hbd₃ r hr)))) (hterm 5 C₅ (hbd₅ r hr))))
    (abs_nonneg _)).trans hB_le

/-- Uniform transverse $O(r^{-1})$ decay of the half-wave dipole $\hat{\theta}$-component for
$r \ge 1$ and $\theta \in (0, \pi)$. -/
theorem halfWaveDipole_theta_decay (Z₀ I : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      ‖realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
          halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)‖ ≤ C / r := by
  let kR : ℝ := 2 * π / lam
  have hkR : kR ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_riccatiHankel1_div_mul_le 1 hkR
  obtain ⟨C₃, hC₃, hbd₃⟩ := norm_riccatiHankel1_div_mul_le 3 hkR
  obtain ⟨C₅, hC₅, hbd₅⟩ := norm_riccatiHankel1_div_mul_le 5 hkR
  let Cmax : ℝ := max C₁ (max C₃ C₅)
  let D (l : ℕ) : ℝ := Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
    ∑ i ∈ (Polynomial.derivative (Polynomial.legendre l)).support,
      |(Polynomial.derivative (Polynomial.legendre l)).coeff i|
  let B : ℝ := |Z₀| * (∑ l ∈ ({1, 3, 5} : Finset ℕ),
    ‖halfWaveDipoleAE I lam l 0‖ * (degreeFactor l)⁻¹ * D l * Cmax) + 1
  have hCpos : 0 < Cmax := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hDnn (l : ℕ) : 0 ≤ D l :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hBpos : 0 < B := by
    have hs : 0 ≤ ∑ l ∈ ({1, 3, 5} : Finset ℕ),
        ‖halfWaveDipoleAE I lam l 0‖ * (degreeFactor l)⁻¹ * D l * Cmax :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
        (inv_nonneg.mpr (degreeFactor_nonneg l))) (hDnn l)) hCpos.le
    dsimp only [B]; linarith [mul_nonneg (abs_nonneg Z₀) hs]
  refine ⟨B, hBpos, fun r hr θ hθ φ ↦ ?_⟩
  rw [halfWaveDipole_theta_component_factor_sin Z₀ I hlam (by linarith) hθ φ, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, dipoleThetaFactor_apply,
    show -(Z₀ : ℂ) / ((kR : ℂ) * (r : ℂ)) * ∑ l ∈ ({1, 3, 5} : Finset ℕ),
        halfWaveDipoleAE I lam l 0 * Complex.riccatiHankel1 l ((kR : ℂ) * (r : ℂ)) /
          (degreeFactor l : ℂ) * _ =
      -(Z₀ : ℂ) * ∑ l ∈ ({1, 3, 5} : Finset ℕ),
        halfWaveDipoleAE I lam l 0 *
          (Complex.riccatiHankel1 l ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))) *
          (degreeFactor l : ℂ)⁻¹ *
          ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
            (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ) by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ‖∑ l ∈ ({1, 3, 5} : Finset ℕ),
      halfWaveDipoleAE I lam l 0 *
        (Complex.riccatiHankel1 l ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))) *
        (degreeFactor l : ℂ)⁻¹ *
        ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
          (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ)‖ ≤
      (∑ l ∈ ({1, 3, 5} : Finset ℕ),
        ‖halfWaveDipoleAE I lam l 0‖ * (degreeFactor l)⁻¹ * D l * Cmax) / r := by
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
    have hbdl : ‖Complex.riccatiHankel1 l ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))‖ ≤
        Cmax / r := by
      rcases (by simpa using hl : l = 1 ∨ l = 3 ∨ l = 5) with rfl | rfl | rfl
      · exact (hbd₁ r hr).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))
      · exact (hbd₃ r hr).trans
          (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by linarith))
      · exact (hbd₅ r hr).trans
          (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by linarith))
    have hD : ‖((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
        (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ)‖ ≤ D l := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (norm_poly_cos_le (Polynomial.derivative (Polynomial.legendre l)) θ) (Real.sqrt_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_degreeFactor_cast]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbdl (norm_nonneg (halfWaveDipoleAE I lam l 0)))
      (inv_nonneg.mpr (degreeFactor_nonneg l))
    exact (mul_le_mul h1 hD (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _)
      (div_nonneg hCpos.le (by linarith))) (inv_nonneg.mpr (degreeFactor_nonneg l)))).trans_eq
      (by ring)
  have hfac_bd : |Z₀| * ‖∑ l ∈ ({1, 3, 5} : Finset ℕ),
      halfWaveDipoleAE I lam l 0 *
        (Complex.riccatiHankel1 l ((kR : ℂ) * (r : ℂ)) / ((kR : ℂ) * (r : ℂ))) *
        (degreeFactor l : ℂ)⁻¹ *
        ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
          (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) : ℝ) : ℂ)‖ ≤
      B / r := by
    calc |Z₀| * _ ≤ |Z₀| * ((∑ l ∈ ({1, 3, 5} : Finset ℕ),
          ‖halfWaveDipoleAE I lam l 0‖ * (degreeFactor l)⁻¹ * D l * Cmax) / r) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = (B - 1) / r := by dsimp only [B]; ring
      _ ≤ B / r := div_le_div_of_nonneg_right (by linarith) (by linarith : (0 : ℝ) ≤ r)
  exact (mul_le_mul (Real.abs_sin_le_one θ) hfac_bd (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    zero_le_one).trans_eq (one_mul _)

/-! ### Electromagnetic Duality and Repaired Magnetic Dipole -/

/-- Electromagnetic duality electric field $\mathbf{E}_{\mathrm{dual}} = -Z_0 \mathbf{H}$
(Section 6, line 416). -/
def emDualElectric (Z₀ : ℂ) (H : Vec3R → Vec3C) (x : Vec3R) : Vec3C := (-Z₀) • H x
lemma emDualElectric_def (Z₀ : ℂ) (H : Vec3R → Vec3C) :
    emDualElectric Z₀ H = fun x ↦ (-Z₀) • H x := by rfl
@[simp] lemma emDualElectric_apply (Z₀ : ℂ) (H : Vec3R → Vec3C) (x : Vec3R) :
    emDualElectric Z₀ H x = (-Z₀) • H x := by rfl

/-- Electromagnetic duality magnetic field $\mathbf{H}_{\mathrm{dual}} = Z_0^{-1} \mathbf{E}$
(Section 6, line 419). -/
def emDualMagneticField (Z₀ : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) : Vec3C := Z₀⁻¹ • E x
lemma emDualMagneticField_def (Z₀ : ℂ) (E : Vec3R → Vec3C) :
    emDualMagneticField Z₀ E = fun x ↦ Z₀⁻¹ • E x := by rfl
@[simp] lemma emDualMagneticField_apply (Z₀ : ℂ) (E : Vec3R → Vec3C) (x : Vec3R) :
    emDualMagneticField Z₀ E x = Z₀⁻¹ • E x := by rfl

/-- Electromagnetic duality invariance of the source-free homogeneous lossless Maxwell
equations: if $(E, H)$ solves Maxwell's equations with $(\varepsilon_0, \mu_0)$ and
$Z_0^2 = \mu_0/\varepsilon_0$, then $(-Z_0 H, Z_0^{-1} E)$ also solves them. -/
theorem satisfiesMaxwellEquations_emDual {Ω : Set Vec3R} {ε₀ μ₀ angFreq : ℝ} (hε₀ : ε₀ ≠ 0)
    {Z₀ : ℂ} (hZ : Z₀ ≠ 0) (hZsq : Z₀ ^ 2 = (μ₀ : ℂ) / (ε₀ : ℂ)) {E H : Vec3R → Vec3C}
    (hE : ∀ x ∈ Ω, DifferentiableAt ℝ E x) (hH : ∀ x ∈ Ω, DifferentiableAt ℝ H x)
    (hMax : SatisfiesMaxwellEquations Ω (simpleScalarTensor ε₀) (simpleScalarTensor μ₀)
      (fun _ ↦ 0) 0 angFreq E H) :
    SatisfiesMaxwellEquations Ω (simpleScalarTensor ε₀) (simpleScalarTensor μ₀)
      (fun _ ↦ 0) 0 angFreq (emDualElectric Z₀ H) (emDualMagneticField Z₀ E) := by
  have hμ_eq : (μ₀ : ℂ) = Z₀ ^ 2 * (ε₀ : ℂ) := by
    rw [hZsq]; field_simp [Complex.ofReal_ne_zero.mpr hε₀]
  rw [satisfiesMaxwellEquations_iff] at hMax ⊢
  intro x hx
  rcases hMax x hx with ⟨hFar, hAmp⟩
  simp only [simpleScalarTensor_apply, realToComplexMat_smul, realToComplexMat_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.zero_apply, add_zero,
    relPermittivity_zero_conductivity] at hFar hAmp ⊢
  refine ⟨?_, ?_⟩
  · rw [emDualElectric_def, curl3DC_smul (-Z₀) (hH x hx), hAmp, emDualMagneticField_apply]
    simp_rw [smul_smul]; congr 1; rw [hμ_eq]; field_simp [hZ]
  · rw [emDualMagneticField_def, curl3DC_smul Z₀⁻¹ (hE x hx), hFar, emDualElectric_apply]
    simp_rw [smul_smul]; congr 1; rw [hμ_eq]; field_simp [hZ]

/-- Electromagnetic duality on finite multipole sums sends $(a_E, a_M) \mapsto (a_M, -a_E)$. -/
theorem emDual_multipoleSum (N : ℕ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) :
    emDualElectric Z₀ (multipoleMagneticSum N k aE aM) x =
      multipoleElectricSum N Z₀ k aM (-aE) x ∧
    (Z₀ ≠ 0 → emDualMagneticField Z₀ (multipoleElectricSum N Z₀ k aE aM) x =
      multipoleMagneticSum N k aM (-aE) x) := by
  refine ⟨?_, fun hZ ↦ ?_⟩
  · simp only [emDualElectric_apply, multipoleMagneticSum_apply, multipoleElectricSum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [expandedMagneticFieldMode_apply, expandedElectricMode_apply, smul_sub, smul_add,
      smul_smul]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring
  · simp only [emDualMagneticField_apply, multipoleElectricSum_apply, multipoleMagneticSum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [expandedElectricMode_apply, expandedMagneticFieldMode_apply, smul_smul,
      inv_mul_cancel₀ hZ, one_smul]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring

/-- Repaired Jackson-form magnetic dipole expansion from electric coefficients $(a_E, 0)$ via
duality: $\mathbf{H}_{\mathrm{mag}}$ carries NO factor $1/Z_0$ in front of
$\nabla \times (h_l^{(1)}(kr)\mathbf{X}_{lm})$. -/
theorem emDual_jackson_magneticDipole_eq (N : ℕ) {Z₀ k : ℂ} (hZ : Z₀ ≠ 0) (hk : k ≠ 0)
    (aE : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    emDualElectric Z₀ (multipoleMagneticSum N k aE 0) x =
      (-Z₀) • ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        aE l m • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) •
          paperVectorHarmonicX l m x) ∧
    emDualMagneticField Z₀ (multipoleElectricSum N Z₀ k aE 0) x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        (Complex.I / k * aE l m) • curl3DC (fun y ↦
          Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) •
            paperVectorHarmonicX l m y) x := by
  refine ⟨?_, ?_⟩
  · rw [emDualElectric_apply, ← jacksonMagneticSum_eq_multipoleMagneticSum N hk aE 0 hx]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [jacksonMagneticFieldMode_apply]
  · rw [emDualMagneticField_apply, ← jacksonElectricSum_eq_multipoleElectricSum N Z₀ hk aE 0 hx,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [jacksonElectricMode_apply, Pi.zero_apply, zero_mul, zero_smul, add_zero, smul_smul,
      inv_mul_cancel_left₀ hZ]

/-- Dual magnetic half-wave dipole electric field
$\mathbf{E}_{\mathrm{mag}} = -Z_0 \mathbf{H}_{\mathrm{elec}}$. -/
def halfWaveMagDipoleElectric (Z₀ I lam : ℝ) : Vec3R → Vec3C :=
  emDualElectric (Z₀ : ℂ) (halfWaveDipoleMagnetic I lam)
lemma halfWaveMagDipoleElectric_def (Z₀ I lam : ℝ) :
    halfWaveMagDipoleElectric Z₀ I lam =
      emDualElectric (Z₀ : ℂ) (halfWaveDipoleMagnetic I lam) := by rfl
@[simp] lemma halfWaveMagDipoleElectric_apply (Z₀ I lam : ℝ) (x : Vec3R) :
    halfWaveMagDipoleElectric Z₀ I lam x = (-Z₀ : ℂ) • halfWaveDipoleMagnetic I lam x := by rfl

/-- Dual magnetic half-wave dipole magnetic field
$\mathbf{H}_{\mathrm{mag}} = Z_0^{-1} \mathbf{E}_{\mathrm{elec}}$. -/
def halfWaveMagDipoleMagnetic (Z₀ I lam : ℝ) : Vec3R → Vec3C :=
  emDualMagneticField (Z₀ : ℂ) (halfWaveDipoleElectric Z₀ I lam)
lemma halfWaveMagDipoleMagnetic_def (Z₀ I lam : ℝ) :
    halfWaveMagDipoleMagnetic Z₀ I lam =
      emDualMagneticField (Z₀ : ℂ) (halfWaveDipoleElectric Z₀ I lam) := by rfl
@[simp] lemma halfWaveMagDipoleMagnetic_apply (Z₀ I lam : ℝ) (x : Vec3R) :
    halfWaveMagDipoleMagnetic Z₀ I lam x = (Z₀ : ℂ)⁻¹ • halfWaveDipoleElectric Z₀ I lam x := by
  rfl

/-- Maxwell verification for the dual magnetic half-wave dipole away from the origin. -/
theorem halfWaveMagDipole_satisfiesMaxwell_medium {ε₀ μ₀ angFreq lam : ℝ} (hε₀ : 0 < ε₀)
    (hμ₀ : 0 < μ₀) (hlam : 0 < lam)
    (hk : angFreq * Real.sqrt (μ₀ * ε₀) = 2 * π / lam) (I : ℝ) :
    let Z₀ : ℝ := Real.sqrt (μ₀ / ε₀)
    SatisfiesMaxwellEquations {x : Vec3R | x ≠ 0} (simpleScalarTensor ε₀)
      (simpleScalarTensor μ₀) (fun _ ↦ 0) 0 angFreq
      (halfWaveMagDipoleElectric Z₀ I lam) (halfWaveMagDipoleMagnetic Z₀ I lam) := by
  intro Z₀
  have hkC := wavenumber_ne_zero hlam.ne'
  have hZsq : (Z₀ : ℂ) ^ 2 = (μ₀ : ℂ) / (ε₀ : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact congrArg Complex.ofReal (Real.sq_sqrt (div_pos hμ₀ hε₀).le)
  exact satisfiesMaxwellEquations_emDual hε₀.ne'
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hμ₀ hε₀)).ne') hZsq
    (fun _ hx ↦
      (contDiffAt_multipoleElectricSum 5 (Z₀ : ℂ) hkC _ _ hx).differentiableAt (by simp))
    (fun _ hx ↦
      (contDiffAt_multipoleMagneticSum 5 hkC _ _ hx).differentiableAt (by simp))
    (halfWaveDipole_satisfiesMaxwell_medium hε₀ hμ₀ hlam hk I)

/-- Radial magnetic field identity for the dual magnetic dipole (line 432):
$\hat{r} \cdot \mathbf{H}_{\mathrm{mag}} = Z_0^{-1} (\hat{r} \cdot \mathbf{E}_{\mathrm{elec}})$
and $\hat{r} \cdot \mathbf{E}_{\mathrm{mag}} = 0$. -/
theorem halfWaveMagDipole_radial_eq_inv_mul (Z₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (I : ℝ) {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ halfWaveMagDipoleMagnetic Z₀ I lam x =
      (Z₀ : ℂ)⁻¹ *
        (realToComplexVec (unitRadialNormal x) ⬝ᵥ halfWaveDipoleElectric Z₀ I lam x) ∧
    realToComplexVec (unitRadialNormal x) ⬝ᵥ halfWaveMagDipoleElectric Z₀ I lam x = 0 := by
  have hk := wavenumber_ne_zero hlam
  refine ⟨by simp [dotProduct_smul], ?_⟩
  rw [halfWaveMagDipoleElectric_apply, dotProduct_smul, halfWaveDipoleMagnetic_apply,
    multipoleMagneticSum_apply]
  simp_rw [dotProduct_sum]
  rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_, smul_zero]
  rw [expandedMagneticFieldMode_eq_riccati hk l m _ _ hx]
  simp only [Pi.zero_apply, zero_mul, zero_smul, zero_add, sub_zero, dotProduct_smul,
    dot_unitRadialNormal_paperVectorHarmonicX, smul_eq_mul, mul_zero]

/-- Pure $\hat{\varphi}$-polarization of $\mathbf{E}_{\mathrm{mag}}$ and vanishing
$\hat{\varphi}$-component of $\mathbf{H}_{\mathrm{mag}}$ on $\theta \in (0, \pi)$ (line 434). -/
theorem halfWaveMagDipole_polarization (Z₀ : ℝ) {lam r θ : ℝ} (hlam : lam ≠ 0)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (I φ : ℝ) :
    realToComplexVec (sphericalUnitR θ φ) ⬝ᵥ
        halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) = 0 ∧
    realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) = 0 ∧
    halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) =
      (realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
        halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) •
        realToComplexVec (sphericalUnitPhi θ φ) ∧
    realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
        halfWaveMagDipoleMagnetic Z₀ I lam (r • sphericalUnitR θ φ) = 0 ∧
    realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveMagDipoleMagnetic Z₀ I lam (r • sphericalUnitR θ φ) =
      (Z₀ : ℂ)⁻¹ * (realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
        halfWaveDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) := by
  have hx := smul_sphericalUnitR_ne_zero hr θ φ
  have hk := wavenumber_ne_zero hlam
  have hR0 : realToComplexVec (sphericalUnitR θ φ) ⬝ᵥ
      halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) = 0 := by
    have hrad := (halfWaveMagDipole_radial_eq_inv_mul Z₀ hlam I hx).2
    rwa [unitRadialNormal_smul_sphericalUnitR hr] at hrad
  have hT0 : realToComplexVec (sphericalUnitTheta θ φ) ⬝ᵥ
      halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) = 0 := by
    rw [halfWaveMagDipoleElectric_apply, dotProduct_smul, halfWaveDipoleMagnetic_apply,
      multipoleMagneticSum_apply]
    simp_rw [dotProduct_sum]
    rw [Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_, smul_zero]
    by_cases hm : m = 0
    · subst hm
      rw [expandedMagneticFieldMode_eq_riccati hk l 0 _ _ hx,
        paperVectorHarmonicX_polar l 0 hr hθ φ, deriv_sphericalHarmonic_theta l 0 φ θ]
      simp only [Pi.zero_apply, zero_mul, zero_smul, zero_add, sub_zero, Int.cast_zero,
        mul_zero, add_zero, dotProduct_smul, realToComplexVec_dotProduct, smul_eq_mul]
      rw [dot_sphericalUnitTheta_sphericalUnitPhi]; simp
    · rw [halfWaveDipoleAE_eq_zero_of_ne_zero I lam l hm]; simp [expandedMagneticFieldMode_apply]
  have hEeq : halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ) =
      (realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
        halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ)) •
        realToComplexVec (sphericalUnitPhi θ φ) := by
    conv_lhs => rw [vec3C_eq_sphericalTriad θ φ
      (halfWaveMagDipoleElectric Z₀ I lam (r • sphericalUnitR θ φ))]
    rw [hR0, hT0, zero_smul, zero_smul, zero_add, zero_add]
  have hP0 : realToComplexVec (sphericalUnitPhi θ φ) ⬝ᵥ
      halfWaveMagDipoleMagnetic Z₀ I lam (r • sphericalUnitR θ φ) = 0 := by
    rw [halfWaveMagDipoleMagnetic_apply, dotProduct_smul,
      halfWaveDipole_phi_component_eq_zero Z₀ I hlam hr hθ φ, smul_zero]
  exact ⟨hR0, hT0, hEeq, hP0, by simp [dotProduct_smul]⟩

/-! ### Verified Counterexamples for All Five Compiled Source Discrepancies -/

private lemma stdBasisR_zero_eq_sphericalUnitR :
    stdBasisR 0 = (1 : ℝ) • sphericalUnitR (π / 2) 0 := by
  rw [one_smul]; ext i; fin_cases i <;> simp [stdBasisR_apply]

private lemma paperVectorHarmonicZ_one_zero_at_basis0 :
    paperVectorHarmonicZ 1 0 (stdBasisR 0) 2 ≠ 0 := by
  have hθ : (π / 2 : ℝ) ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [stdBasisR_zero_eq_sphericalUnitR,
    paperVectorHarmonicZ_polar (l := 1) (m := 0) le_rfl (by omega) one_pos hθ 0,
    deriv_sphericalHarmonic_theta 1 0 0 (π / 2), deriv_sphericalHarmonic_zero_right]
  suffices degreeFactor 1 ≠ 0 ∧ Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * π)) ≠ 0 by
    simpa [sphericalUnitTheta_two]
  exact ⟨degreeFactor_ne_zero le_rfl, (Real.sqrt_pos.mpr (by positivity)).ne'⟩

/-- **Erratum 1** (`\label{eq:Xlm}`, lines 161--168): Eq. (3) equates
$\frac{1}{\sqrt{l(l+1)} i}(\mathbf{r} \times \nabla)Y_{lm}$ with its negative; at
$(l, m, x) = (1, 0, e_0)$ both sides are nonzero and opposite. -/
theorem erratum_Xlm_cross_grad_sign_counterexample :
    let x : Vec3R := stdBasisR 0
    x ≠ 0 ∧
      ((degreeFactor 1 : ℂ)⁻¹ * (Complex.I)⁻¹) •
          (realToComplexVec x ⨯₃ grad3DC (paperHarmonicY 1 0) x) ≠
        paperVectorHarmonicX 1 0 x := by
  intro x
  have hx0 : x ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [x] at this
  have hθ : (π / 2 : ℝ) ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hX_ne : paperVectorHarmonicX 1 0 x ≠ 0 := fun h0 ↦ by
    have h1 : paperVectorHarmonicX 1 0 x 1 = 0 := congr_fun h0 1
    dsimp only [x] at h1
    rw [stdBasisR_zero_eq_sphericalUnitR, paperVectorHarmonicX_polar 1 0 one_pos hθ 0,
      deriv_sphericalHarmonic_theta 1 0 0 (π / 2), deriv_sphericalHarmonic_zero_right] at h1
    have h1' : Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * π)) = 0 := by
      simpa [sphericalUnitPhi_one, degreeFactor_ne_zero le_rfl] using h1
    exact (Real.sqrt_pos.mpr (by positivity)).ne' h1'
  refine ⟨hx0, fun heq ↦ ?_⟩
  rw [paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY 1 0 hx0] at heq
  have h2 : (2 : ℂ) • paperVectorHarmonicX 1 0 x = 0 := by
    rw [two_smul]; linear_combination -heq
  exact hX_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- **Erratum 2** (`\label{eq:Orthonormal-Y-X-Z}`, lines 218--230): $\mathbf{X}_{00}$ and
$\mathbf{Z}_{00}$ have self-inner products $0 \ne 1$, and $\delta_{1,0}\delta_{1,0} = 0 \ne 1$. -/
theorem erratum_orthonormal_l0_and_delta_counterexample :
    vectorSphericalInner (paperVectorHarmonicX 0 0) (paperVectorHarmonicX 0 0) ≠ 1 ∧
      vectorSphericalInner (paperVectorHarmonicZ 0 0) (paperVectorHarmonicZ 0 0) ≠ 1 ∧
      vectorSphericalInner (paperVectorHarmonicY 1 0) (paperVectorHarmonicY 1 0) ≠
        (if (1 : ℤ) = 0 then (1 : ℂ) else 0) * (if (1 : ℤ) = 0 then (1 : ℂ) else 0) := by
  have hz := vectorSphericalInner_paperVectorHarmonicX_Z_zero 0 0
  have hy := vectorSphericalInner_paperVectorHarmonicY (l := 1) (l' := 1) (m := 0) (m' := 0)
    (by norm_num) (by norm_num)
  rw [hz.1, hz.2, hy]
  exact ⟨zero_ne_one, zero_ne_one, by simp⟩

/-- **Erratum 3** (`\label{eq:Coeff_Electric}`, line 259): omitting $-i k$ evaluates to
$i \ne 1 = a_E(1, 0)$ for the unit-sphere $(1, 0)$ electric dipole mode. -/
theorem erratum_coeffAE_tangential_electric_counterexample :
    let r₀ : ℝ := 1
    let Z₀ : ℂ := 1
    let k : ℂ := 1
    let aE : ℕ → ℤ → ℂ := fun l m ↦ if l = 1 ∧ m = 0 then 1 else 0
    let E : Vec3R → Vec3C := multipoleElectricSum 1 Z₀ k aE 0
    let H : Vec3R → Vec3C := multipoleMagneticSum 1 k aE 0
    IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE 0 E H ∧
      SatisfiesFreeSpaceMaxwell {x : Vec3R | x ≠ 0} 1 E H ∧
      ((r₀ : ℂ) / Z₀) *
          (deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 1 (k * (s : ℂ))) r₀)⁻¹ *
          vectorSphericalInner (paperVectorHarmonicZ 1 0) (fun u ↦ E (r₀ • u)) ≠ aE 1 0 := by
  intro r₀ Z₀ k aE E H
  have hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k aE 0 E H :=
    isOutgoingMultipoleExpansionOnSphere_finite one_pos one_ne_zero one_ne_zero 1
      fun l hl m ↦ ⟨by simp [aE, show l ≠ 1 by omega], rfl⟩
  have hmax : SatisfiesFreeSpaceMaxwell {x : Vec3R | x ≠ 0} 1 E H :=
    satisfiesMaxwellEquations_multipoleSum_freeSpace (fun _ hx ↦ hx) 1 one_ne_zero aE 0
  have hric : Complex.riccatiHankel1 1 (k * (r₀ : ℂ)) ≠ 0 := by
    simpa [k, r₀] using Complex.riccatiHankel1_ofReal_ne_zero 1 one_ne_zero
  have hrec :=
    coeffAE_eq_tangential_electric_integral hexp (l := 1) (m := 0) le_rfl (by omega) hric
  refine ⟨hexp, hmax, fun hbad ↦ ?_⟩
  have haE1 : aE 1 0 = 1 := by simp [aE]
  simp only [r₀, Z₀, k, Complex.ofReal_one, mul_one, div_one, one_mul] at hrec hbad
  rw [haE1, mul_assoc, hbad] at hrec
  have hIm := congrArg Complex.im hrec.symm
  norm_num [haE1] at hIm

/-- **Erratum 4** (`\label{eq:Coeff_Magnetic}`, line 278): omitting $i k$ evaluates to
$-i \ne 1 = a_M(1, 0)$ for the unit-sphere $(1, 0)$ magnetic dipole mode. -/
theorem erratum_coeffAM_tangential_magnetic_counterexample :
    let r₀ : ℝ := 1
    let Z₀ : ℂ := 1
    let k : ℂ := 1
    let aM : ℕ → ℤ → ℂ := fun l m ↦ if l = 1 ∧ m = 0 then 1 else 0
    let E : Vec3R → Vec3C := multipoleElectricSum 1 Z₀ k 0 aM
    let H : Vec3R → Vec3C := multipoleMagneticSum 1 k 0 aM
    IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k 0 aM E H ∧
      SatisfiesFreeSpaceMaxwell {x : Vec3R | x ≠ 0} 1 E H ∧
      (r₀ : ℂ) *
          (deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 1 (k * (s : ℂ))) r₀)⁻¹ *
          vectorSphericalInner (paperVectorHarmonicZ 1 0) (fun u ↦ H (r₀ • u)) ≠ aM 1 0 := by
  intro r₀ Z₀ k aM E H
  have hexp : IsOutgoingMultipoleExpansionOnSphere r₀ Z₀ k 0 aM E H :=
    isOutgoingMultipoleExpansionOnSphere_finite one_pos one_ne_zero one_ne_zero 1
      fun l hl m ↦ ⟨rfl, by simp [aM, show l ≠ 1 by omega]⟩
  have hmax : SatisfiesFreeSpaceMaxwell {x : Vec3R | x ≠ 0} 1 E H :=
    satisfiesMaxwellEquations_multipoleSum_freeSpace (fun _ hx ↦ hx) 1 one_ne_zero 0 aM
  have hric : Complex.riccatiHankel1 1 (k * (r₀ : ℂ)) ≠ 0 := by
    simpa [k, r₀] using Complex.riccatiHankel1_ofReal_ne_zero 1 one_ne_zero
  have hrec :=
    coeffAM_eq_tangential_magnetic_integral hexp (l := 1) (m := 0) le_rfl (by omega) hric
  refine ⟨hexp, hmax, fun hbad ↦ ?_⟩
  have haM1 : aM 1 0 = 1 := by simp [aM]
  simp only [r₀, k, Complex.ofReal_one, mul_one, one_mul] at hrec hbad
  rw [haM1, mul_assoc, hbad] at hrec
  have hIm := congrArg Complex.im hrec.symm
  norm_num [haM1] at hIm

/-- **Erratum 5** (lines 425--430): the source's magnetic dipole formula carries a spurious
$1 / Z_0$ factor in $\mathbf{H}$, violating Faraday's law for $Z_0 = 2$ ($\varepsilon_0 = 1$,
$\mu_0 = 4$, $\omega = 1/2$), whereas the dual magnetic field without $1 / Z_0$ solves Maxwell. -/
theorem erratum_magnetic_dipole_impedance_counterexample :
    let ε₀ : ℝ := 1
    let μ₀ : ℝ := 4
    let angFreq : ℝ := 1 / 2
    let Z₀ : ℂ := 2
    let k : ℂ := 1
    let U : Vec3R → Vec3C := fun y ↦
      Complex.sphericalHankel1 1 (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX 1 0 y
    let E_src : Vec3R → Vec3C := fun y ↦ (-Z₀) • U y
    let H_src : Vec3R → Vec3C := fun y ↦ Z₀⁻¹ • ((Complex.I / k) • curl3DC U y)
    let H_dual : Vec3R → Vec3C := fun y ↦ (Complex.I / k) • curl3DC U y
    SatisfiesMaxwellEquations {x : Vec3R | x ≠ 0} (simpleScalarTensor ε₀)
      (simpleScalarTensor μ₀) (fun _ ↦ 0) 0 angFreq E_src H_dual ∧
    ¬ SatisfiesMaxwellEquations {x : Vec3R | x ≠ 0} (simpleScalarTensor ε₀)
      (simpleScalarTensor μ₀) (fun _ ↦ 0) 0 angFreq E_src H_src := by
  intro ε₀ μ₀ angFreq Z₀ k U E_src H_src H_dual
  let aE : ℕ → ℤ → ℂ := fun l m ↦ if l = 1 ∧ m = 0 then 1 else 0
  let E_elec := multipoleElectricSum 1 Z₀ k aE 0
  let H_elec := multipoleMagneticSum 1 k aE 0
  have hMax_elec : SatisfiesMaxwellEquations {x : Vec3R | x ≠ 0} (simpleScalarTensor ε₀)
      (simpleScalarTensor μ₀) (fun _ ↦ 0) 0 angFreq E_elec H_elec :=
    satisfiesMaxwellEquations_multipoleSum (fun _ hx ↦ hx) 1 ε₀ μ₀ angFreq
      (by norm_num [Z₀]) one_ne_zero (by norm_num [k, Z₀, angFreq, μ₀])
      (by norm_num [k, Z₀, angFreq, ε₀]) aE 0
  have hDual := satisfiesMaxwellEquations_emDual (ε₀ := ε₀) (μ₀ := μ₀) (angFreq := angFreq)
    (Z₀ := Z₀) one_ne_zero (by norm_num [Z₀]) (by norm_num [Z₀, μ₀, ε₀])
    (fun x hx ↦ (contDiffAt_multipoleElectricSum 1 Z₀ one_ne_zero aE 0 hx).differentiableAt
      (by simp))
    (fun x hx ↦
      (contDiffAt_multipoleMagneticSum 1 one_ne_zero aE 0 hx).differentiableAt (by simp))
    hMax_elec
  have hE_eq : ∀ y : Vec3R, y ≠ 0 → emDualElectric Z₀ H_elec y = E_src y := fun y hy ↦ by
    dsimp only [H_elec, k]
    rw [emDualElectric_apply, ← jacksonMagneticSum_eq_multipoleMagneticSum 1 one_ne_zero aE 0 hy]
    have h0 : azimuthalRange 1 = {-1, 0, 1} := by decide
    simp [E_src, U, k, h0, jacksonMagneticFieldMode_apply, aE]
  have hH_eq : ∀ y : Vec3R, y ≠ 0 → emDualMagneticField Z₀ E_elec y = H_dual y := fun y hy ↦ by
    dsimp only [E_elec, k]
    rw [emDualMagneticField_apply, ← jacksonElectricSum_eq_multipoleElectricSum 1 Z₀ one_ne_zero
      aE 0 hy]
    have h0 : azimuthalRange 1 = {-1, 0, 1} := by decide
    simp [H_dual, U, k, h0, jacksonElectricMode_apply, aE, smul_smul, Z₀]
  have hDual_src : SatisfiesMaxwellEquations {x : Vec3R | x ≠ 0} (simpleScalarTensor ε₀)
      (simpleScalarTensor μ₀) (fun _ ↦ 0) 0 angFreq E_src H_dual := by
    rw [satisfiesMaxwellEquations_iff] at hDual ⊢
    intro x hx; have hD := hDual x hx
    rw [curl3DC_congr_nhds (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) hE_eq),
      curl3DC_congr_nhds (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) hH_eq),
      hE_eq x hx, hH_eq x hx] at hD
    exact hD
  refine ⟨hDual_src, fun hBad ↦ ?_⟩
  have hx0 : stdBasisR 0 ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp at this
  have hFar_good := (satisfiesMaxwellEquations_iff.mp hDual_src (stdBasisR 0) hx0).1
  have hFar_bad := (satisfiesMaxwellEquations_iff.mp hBad (stdBasisR 0) hx0).1
  simp only [simpleScalarTensor_apply, realToComplexMat_smul, realToComplexMat_one,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hFar_good hFar_bad
  have hHnz : H_dual (stdBasisR 0) ≠ 0 := fun h0 ↦ by
    have h2 : H_dual (stdBasisR 0) 2 = 0 := congr_fun h0 2
    have hnorm : euclidNormR (stdBasisR 0) = 1 := by
      rw [euclidNormR_def, normSqR_eq_sum_sq]; simp
    have hcurl := curl3DC_sphericalHankel1_paperVectorHarmonicX (l := 1) (m := 0) le_rfl
      (by omega) one_ne_zero hx0 (k := k)
    have hY2 : paperVectorHarmonicY 1 0 (stdBasisR 0) 2 = 0 := by
      have hθ : (π / 2 : ℝ) ∈ Icc 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
      rw [stdBasisR_zero_eq_sphericalUnitR, paperVectorHarmonicY_polar 1 0 one_pos hθ 0]
      simp [sphericalHarmonic_zero_right]
    dsimp only [H_dual, U] at h2
    rw [hcurl, hnorm, Complex.ofReal_one, one_mul, inv_one, one_mul] at h2
    simp only [k, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hY2, mul_zero, sub_zero] at h2
    have h2' := (mul_eq_zero.mp h2).resolve_left (by norm_num [k])
    rcases mul_eq_zero.mp h2' with hric0 | hz2
    · exact Complex.riccatiHankel1_ofReal_ne_zero 1 one_ne_zero (by simpa using hric0)
    · exact paperVectorHarmonicZ_one_zero_at_basis0 hz2
  have hH_src_eq : H_src (stdBasisR 0) = Z₀⁻¹ • H_dual (stdBasisR 0) := rfl
  rw [hH_src_eq] at hFar_bad
  have hHdiff : (Complex.I * ((angFreq : ℂ) * (μ₀ : ℂ))) • H_dual (stdBasisR 0) =
      (Complex.I * ((angFreq : ℂ) * ((μ₀ : ℂ) * Z₀⁻¹))) • H_dual (stdBasisR 0) := by
    simpa only [smul_smul, mul_assoc] using hFar_good.symm.trans hFar_bad
  have hcoef : Complex.I * ((angFreq : ℂ) * (μ₀ : ℂ)) ≠
      Complex.I * ((angFreq : ℂ) * ((μ₀ : ℂ) * Z₀⁻¹)) := fun heq ↦ by
    have hval := congrArg Complex.im heq; norm_num [angFreq, μ₀, Z₀] at hval
  exact hHnz ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hHdiff)).resolve_left
    (sub_ne_zero.mpr hcoef))

end Papers.arxiv_2512_18486

end
