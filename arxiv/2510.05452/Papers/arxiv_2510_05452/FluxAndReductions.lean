module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Plumridge, Cory Hauck, Steffen
   Schotthofer, "Data-Driven Filtering of the Spherical Harmonics Method", arXiv:2510.05452,
   https://arxiv.org/abs/2510.05452. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05452.Defs

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Spherical Harmonic Flux Recurrences and Flux Matrix Sparsity

This module formalizes Appendix A (`\label{sec:flux_matrices}`) and Section 2.2 flux-matrix
symmetry and banded sparsity of Benjamin Plumridge, Cory Hauck, and Steffen Schotthofer,
*Data-Driven Filtering of the Spherical Harmonics Method* (`arXiv:2510.05452v1`) under standard
Lean axioms:

* Recursion coefficients `recCoeffA`–`recCoeffF` and `tildeCoeffC`–`tildeCoeffF`, modified sign
  and ladder indices `harmonicSgn`, `harmonicOrderPlus`, and `harmonicOrderMinus`, and
  degree-extended harmonics `sphereHarmonic3DZ` and `realSphereHarmonicZ`.
* Associated Legendre three-term recurrences (`assocLegendre_mul_self_recurrence`,
  `assocLegendre_sqrt_recurrence`, `assocLegendre_sqrt_sub_one_recurrence`) proved from iterated
  derivatives of Legendre's differential equation and three-term polynomial recurrence.
* Repaired complex spherical harmonic coordinate recurrences (`mul_star_sphereHarmonic3D_zero`,
  `mul_star_sphereHarmonic3D_one`, `mul_star_sphereHarmonic3D_two`, `\label{eq:recursion_complex}`)
  and repaired real spherical harmonic coordinate recurrences (`mul_realSphereHarmonic_zero`,
  `mul_realSphereHarmonic_one`, `mul_realSphereHarmonic_two`, `\label{eq:recursion_real}`)
  expressing $\Omega^{(k)} \overline{Y}_\ell^m(\bm{\Omega})$ and
  $\Omega^{(k)} r_\ell^m(\bm{\Omega})$ as linear combinations of degree $\ell - 1$ and $\ell + 1$
  harmonics.
* Symmetry (`fluxMatrix_transpose`, `isHermitian_fluxMatrix`) and $|\ell - \ell'| = 1$ banded
  sparsity (`fluxMatrix_eq_zero_of_deg_diff_ne_one`) of the three-dimensional flux matrices
  $\mathbf{A}^{(k)}$.

## Main declarations

* `Papers.«arxiv-2510.05452».recCoeffA`, `Papers.«arxiv-2510.05452».recCoeffB`,
  `Papers.«arxiv-2510.05452».recCoeffC`, `Papers.«arxiv-2510.05452».recCoeffD`,
  `Papers.«arxiv-2510.05452».recCoeffE`, `Papers.«arxiv-2510.05452».recCoeffF`
* `Papers.«arxiv-2510.05452».tildeCoeffC`, `Papers.«arxiv-2510.05452».tildeCoeffD`,
  `Papers.«arxiv-2510.05452».tildeCoeffE`, `Papers.«arxiv-2510.05452».tildeCoeffF`
* `Papers.«arxiv-2510.05452».harmonicSgn`, `Papers.«arxiv-2510.05452».harmonicOrderPlus`,
  `Papers.«arxiv-2510.05452».harmonicOrderMinus`
* `Papers.«arxiv-2510.05452».sphereHarmonic3DZ`, `Papers.«arxiv-2510.05452».realSphereHarmonicZ`
* `Papers.«arxiv-2510.05452».assocLegendre_mul_self_recurrence`,
  `Papers.«arxiv-2510.05452».assocLegendre_sqrt_recurrence`,
  `Papers.«arxiv-2510.05452».assocLegendre_sqrt_sub_one_recurrence`
* `Papers.«arxiv-2510.05452».mul_star_sphereHarmonic3D_zero`,
  `Papers.«arxiv-2510.05452».mul_star_sphereHarmonic3D_one`,
  `Papers.«arxiv-2510.05452».mul_star_sphereHarmonic3D_two`
* `Papers.«arxiv-2510.05452».mul_realSphereHarmonic_zero`,
  `Papers.«arxiv-2510.05452».mul_realSphereHarmonic_one`,
  `Papers.«arxiv-2510.05452».mul_realSphereHarmonic_two`
* `Papers.«arxiv-2510.05452».fluxMatrix_transpose`,
  `Papers.«arxiv-2510.05452».isHermitian_fluxMatrix`,
  `Papers.«arxiv-2510.05452».fluxMatrix_eq_zero_of_deg_diff_ne_one`

## Source correspondence

* `NN_FPN.tex` (`arXiv:2510.05452v1`), Section 2.2 (line 276, flux
  matrix symmetry and sparsity) and Appendix A (`\label{sec:flux_matrices}`,
  `\label{eq:recursion_complex}`, `\label{eq:recursion_real}`, line 1700).

Appendix A contains typographical discrepancies in `\label{eq:recursion_complex}` (Eq. (72))
and `\label{eq:recursion_real}` (Eq. (75)); the mathematically sound repaired recurrences are proved
here from first principles, and the literal printed formulas are refuted by explicit
counterexamples in `Papers/arxiv-2510.05452/Errata.lean` and documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real SphericalHarmonic
open scoped Matrix RealInnerProductSpace Topology

/-! ### Appendix A: Recursion coefficients and degree-extended spherical harmonics -/

/-- Spherical harmonic recursion coefficient $a_\ell^m$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def recCoeffA (ℓ m : ℤ) : ℝ :=
  if 0 ≤ ℓ ∧ |m| ≤ ℓ + 1 then
    Real.sqrt (((ℓ - m + 1) * (ℓ + m + 1) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) else 0

lemma recCoeffA_def (ℓ m : ℤ) : recCoeffA ℓ m = if 0 ≤ ℓ ∧ |m| ≤ ℓ + 1 then
    Real.sqrt (((ℓ - m + 1) * (ℓ + m + 1) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) else 0 := by rfl

@[simp, grind =]
theorem recCoeffA_apply_of_abs_le {ℓ m : ℤ} (hℓ : 0 ≤ ℓ) (hm : |m| ≤ ℓ) : recCoeffA ℓ m =
    Real.sqrt (((ℓ - m + 1) * (ℓ + m + 1) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) := by
  rw [recCoeffA_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hℓ, by linarith⟩ h]

/-- Spherical harmonic recursion coefficient $b_\ell^m$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def recCoeffB (ℓ m : ℤ) : ℝ :=
  if 1 ≤ ℓ ∧ |m| ≤ ℓ - 1 then
    Real.sqrt (((ℓ - m) * (ℓ + m) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) else 0

lemma recCoeffB_def (ℓ m : ℤ) : recCoeffB ℓ m = if 1 ≤ ℓ ∧ |m| ≤ ℓ - 1 then
    Real.sqrt (((ℓ - m) * (ℓ + m) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) else 0 := by rfl

@[simp, grind =]
theorem recCoeffB_apply_of_abs_le {ℓ m : ℤ} (hℓ : 1 ≤ ℓ) (hm : |m| ≤ ℓ) : recCoeffB ℓ m =
    Real.sqrt (((ℓ - m) * (ℓ + m) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) := by
  rw [recCoeffB_def]
  by_cases hm' : |m| ≤ ℓ - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hℓ, hm'⟩ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hm']
    have h0 : ((ℓ : ℝ) - m) * ((ℓ : ℝ) + m) = 0 := by
      have habs := abs_le.mp hm
      have hcases : m = ℓ ∨ m = -ℓ := by
        by_cases h0 : 0 ≤ m
        · rw [abs_of_nonneg h0] at hm'; omega
        · rw [abs_of_neg (not_le.mp h0)] at hm'; omega
      rcases hcases with hm_eq | hm_eq <;> rw [hm_eq] <;> push_cast <;> ring
    rw [h0, zero_div, Real.sqrt_zero]

/-- Spherical harmonic recursion coefficient $c_\ell^m$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def recCoeffC (ℓ m : ℤ) : ℝ :=
  if 0 ≤ ℓ ∧ -(ℓ + 2) ≤ m ∧ m ≤ ℓ then
    Real.sqrt (((ℓ + m + 1) * (ℓ + m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) else 0

lemma recCoeffC_def (ℓ m : ℤ) : recCoeffC ℓ m = if 0 ≤ ℓ ∧ -(ℓ + 2) ≤ m ∧ m ≤ ℓ then
    Real.sqrt (((ℓ + m + 1) * (ℓ + m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) else 0 := by rfl

@[simp, grind =]
theorem recCoeffC_apply_of_abs_le {ℓ m : ℤ} (hℓ : 0 ≤ ℓ) (hm : |m| ≤ ℓ) : recCoeffC ℓ m =
    Real.sqrt (((ℓ + m + 1) * (ℓ + m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) := by
  have habs := abs_le.mp hm
  rw [recCoeffC_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hℓ, by omega, habs.2⟩ h]

/-- Spherical harmonic recursion coefficient $d_\ell^m$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def recCoeffD (ℓ m : ℤ) : ℝ :=
  if 1 ≤ ℓ ∧ -ℓ ≤ m ∧ m ≤ ℓ - 2 then
    Real.sqrt (((ℓ - m) * (ℓ - m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) else 0

lemma recCoeffD_def (ℓ m : ℤ) : recCoeffD ℓ m = if 1 ≤ ℓ ∧ -ℓ ≤ m ∧ m ≤ ℓ - 2 then
    Real.sqrt (((ℓ - m) * (ℓ - m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) else 0 := by rfl

@[simp, grind =]
theorem recCoeffD_apply_of_abs_le {ℓ m : ℤ} (hℓ : 1 ≤ ℓ) (hm : |m| ≤ ℓ) : recCoeffD ℓ m =
    Real.sqrt (((ℓ - m) * (ℓ - m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) := by
  have habs := abs_le.mp hm
  rw [recCoeffD_def]
  by_cases hm' : m ≤ ℓ - 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hℓ, habs.1, hm'⟩ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hm']
    have h0 : ((ℓ : ℝ) - m) * ((ℓ : ℝ) - m - 1) = 0 := by
      have hcases : m = ℓ - 1 ∨ m = ℓ := by omega
      rcases hcases with hm_eq | hm_eq <;> rw [hm_eq] <;> push_cast <;> ring
    rw [h0, zero_div, Real.sqrt_zero]

/-- Spherical harmonic recursion coefficient $e_\ell^m$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def recCoeffE (ℓ m : ℤ) : ℝ :=
  if 0 ≤ ℓ ∧ -ℓ ≤ m ∧ m ≤ ℓ + 2 then
    Real.sqrt (((ℓ - m + 1) * (ℓ - m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) else 0

lemma recCoeffE_def (ℓ m : ℤ) : recCoeffE ℓ m = if 0 ≤ ℓ ∧ -ℓ ≤ m ∧ m ≤ ℓ + 2 then
    Real.sqrt (((ℓ - m + 1) * (ℓ - m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) else 0 := by rfl

@[simp, grind =]
theorem recCoeffE_apply_of_abs_le {ℓ m : ℤ} (hℓ : 0 ≤ ℓ) (hm : |m| ≤ ℓ) : recCoeffE ℓ m =
    Real.sqrt (((ℓ - m + 1) * (ℓ - m + 2) : ℝ) / ((2 * ℓ + 3) * (2 * ℓ + 1))) := by
  have habs := abs_le.mp hm
  rw [recCoeffE_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hℓ, habs.1, by omega⟩ h]

/-- Spherical harmonic recursion coefficient $f_\ell^m$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def recCoeffF (ℓ m : ℤ) : ℝ :=
  if 1 ≤ ℓ ∧ -(ℓ - 2) ≤ m ∧ m ≤ ℓ then
    Real.sqrt (((ℓ + m) * (ℓ + m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) else 0

lemma recCoeffF_def (ℓ m : ℤ) : recCoeffF ℓ m = if 1 ≤ ℓ ∧ -(ℓ - 2) ≤ m ∧ m ≤ ℓ then
    Real.sqrt (((ℓ + m) * (ℓ + m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) else 0 := by rfl

@[simp, grind =]
theorem recCoeffF_apply_of_abs_le {ℓ m : ℤ} (hℓ : 1 ≤ ℓ) (hm : |m| ≤ ℓ) : recCoeffF ℓ m =
    Real.sqrt (((ℓ + m) * (ℓ + m - 1) : ℝ) / ((2 * ℓ + 1) * (2 * ℓ - 1))) := by
  have habs := abs_le.mp hm
  rw [recCoeffF_def]
  by_cases hm' : -(ℓ - 2) ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hℓ, hm', habs.2⟩ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hm']
    have h0 : ((ℓ : ℝ) + m) * ((ℓ : ℝ) + m - 1) = 0 := by
      have hcases : m = -ℓ ∨ m = -(ℓ - 1) := by omega
      rcases hcases with hm_eq | hm_eq <;> rw [hm_eq] <;> push_cast <;> ring
    rw [h0, zero_div, Real.sqrt_zero]

@[simp, grind =]
theorem recCoeffA_neg (ℓ m : ℤ) : recCoeffA ℓ (-m) = recCoeffA ℓ m := by
  rw [recCoeffA_def, recCoeffA_def, abs_neg]; split_ifs <;> [ (congr 1; push_cast; ring); rfl]

@[simp, grind =]
theorem recCoeffB_neg (ℓ m : ℤ) : recCoeffB ℓ (-m) = recCoeffB ℓ m := by
  rw [recCoeffB_def, recCoeffB_def, abs_neg]; split_ifs <;> [ (congr 1; push_cast; ring); rfl]

theorem recCoeffC_neg (ℓ m : ℤ) : recCoeffC ℓ (-m) = recCoeffE ℓ m := by
  rw [recCoeffC_def, recCoeffE_def]
  have hiff : (0 ≤ ℓ ∧ -(ℓ + 2) ≤ -m ∧ -m ≤ ℓ) ↔ (0 ≤ ℓ ∧ -ℓ ≤ m ∧ m ≤ ℓ + 2) := by omega
  simp only [hiff]; split_ifs <;> [ (congr 1; push_cast; ring); rfl]

theorem recCoeffE_neg (ℓ m : ℤ) : recCoeffE ℓ (-m) = recCoeffC ℓ m := by
  simpa using (recCoeffC_neg ℓ (-m)).symm

theorem recCoeffD_neg (ℓ m : ℤ) : recCoeffD ℓ (-m) = recCoeffF ℓ m := by
  rw [recCoeffD_def, recCoeffF_def]
  have hiff : (1 ≤ ℓ ∧ -ℓ ≤ -m ∧ -m ≤ ℓ - 2) ↔ (1 ≤ ℓ ∧ -(ℓ - 2) ≤ m ∧ m ≤ ℓ) := by omega
  simp only [hiff]; split_ifs <;> [ (congr 1; push_cast; ring); rfl]

theorem recCoeffF_neg (ℓ m : ℤ) : recCoeffF ℓ (-m) = recCoeffD ℓ m := by
  simpa using (recCoeffD_neg ℓ (-m)).symm

/-- Real spherical harmonic recursion coefficient $\tilde{c}_\ell^m$. -/
def tildeCoeffC (ℓ m : ℤ) : ℝ :=
  if m < 0 then 0 else if m = 0 then Real.sqrt 2 * recCoeffC ℓ m else recCoeffC ℓ m

@[simp, grind =]
theorem tildeCoeffC_apply (ℓ m : ℤ) :
    tildeCoeffC ℓ m =
      if m < 0 then 0 else if m = 0 then Real.sqrt 2 * recCoeffC ℓ m else recCoeffC ℓ m := by rfl

/-- Real spherical harmonic recursion coefficient $\tilde{d}_\ell^m$. -/
def tildeCoeffD (ℓ m : ℤ) : ℝ :=
  if m < 0 then 0 else if m = 0 then Real.sqrt 2 * recCoeffD ℓ m else recCoeffD ℓ m

@[simp, grind =]
theorem tildeCoeffD_apply (ℓ m : ℤ) :
    tildeCoeffD ℓ m =
      if m < 0 then 0 else if m = 0 then Real.sqrt 2 * recCoeffD ℓ m else recCoeffD ℓ m := by rfl

/-- Real spherical harmonic recursion coefficient $\tilde{e}_\ell^m$. -/
def tildeCoeffE (ℓ m : ℤ) : ℝ :=
  if m < 1 then 0 else if m = 1 then Real.sqrt 2 * recCoeffE ℓ m else recCoeffE ℓ m

@[simp, grind =]
theorem tildeCoeffE_apply (ℓ m : ℤ) :
    tildeCoeffE ℓ m =
      if m < 1 then 0 else if m = 1 then Real.sqrt 2 * recCoeffE ℓ m else recCoeffE ℓ m := by rfl

/-- Real spherical harmonic recursion coefficient $\tilde{f}_\ell^m$. -/
def tildeCoeffF (ℓ m : ℤ) : ℝ :=
  if m < 1 then 0 else if m = 1 then Real.sqrt 2 * recCoeffF ℓ m else recCoeffF ℓ m

@[simp, grind =]
theorem tildeCoeffF_apply (ℓ m : ℤ) :
    tildeCoeffF ℓ m =
      if m < 1 then 0 else if m = 1 then Real.sqrt 2 * recCoeffF ℓ m else recCoeffF ℓ m := by rfl

/-- Modified sign convention $\mathrm{sgn}(m) \in \{-1, 1\}$ with $\mathrm{sgn}(0) = 1$. -/
def harmonicSgn (m : ℤ) : ℝ := if 0 ≤ m then 1 else -1

@[simp, grind =]
theorem harmonicSgn_apply (m : ℤ) : harmonicSgn m = if 0 ≤ m then 1 else -1 := by rfl

/-- Raised magnetic index $m^+ = m + \mathrm{sgn}(m)$. -/
def harmonicOrderPlus (m : ℤ) : ℤ := if 0 ≤ m then m + 1 else m - 1

@[simp, grind =]
theorem harmonicOrderPlus_apply (m : ℤ) :
    harmonicOrderPlus m = if 0 ≤ m then m + 1 else m - 1 := by rfl

/-- Lowered magnetic index $m^- = m - \mathrm{sgn}(m)$. -/
def harmonicOrderMinus (m : ℤ) : ℤ := if 0 ≤ m then m - 1 else m + 1

@[simp, grind =]
theorem harmonicOrderMinus_apply (m : ℤ) :
    harmonicOrderMinus m = if 0 ≤ m then m - 1 else m + 1 := by rfl

/-- Integer-degree extension of `SphericalHarmonic.sphereHarmonic3D`, vanishing for $\ell < 0$. -/
def sphereHarmonic3DZ (ℓ m : ℤ) (ω : Sphere2) : ℂ :=
  if 0 ≤ ℓ then sphereHarmonic3D ℓ.toNat m ω else 0

lemma sphereHarmonic3DZ_def (ℓ m : ℤ) (ω : Sphere2) :
    sphereHarmonic3DZ ℓ m ω = if 0 ≤ ℓ then sphereHarmonic3D ℓ.toNat m ω else 0 := by rfl

theorem sphereHarmonic3DZ_apply (ℓ m : ℤ) (ω : Sphere2) :
    sphereHarmonic3DZ ℓ m ω = if 0 ≤ ℓ then sphereHarmonic3D ℓ.toNat m ω else 0 := by rfl

@[simp, grind =]
theorem sphereHarmonic3DZ_natCast (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    sphereHarmonic3DZ (ℓ : ℤ) m ω = sphereHarmonic3D ℓ m ω := by
  simp [sphereHarmonic3DZ_def]

@[simp, grind =]
theorem sphereHarmonic3DZ_of_neg {ℓ : ℤ} (hℓ : ℓ < 0) (m : ℤ) (ω : Sphere2) :
    sphereHarmonic3DZ ℓ m ω = 0 := by
  rw [sphereHarmonic3DZ_def, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ.not_ge]

/-- Integer-degree extension of `realSphereHarmonic`, vanishing for $\ell < 0$. -/
def realSphereHarmonicZ (ℓ m : ℤ) (ω : Sphere2) : ℝ :=
  if 0 ≤ ℓ then realSphereHarmonic ℓ.toNat m ω else 0

lemma realSphereHarmonicZ_def (ℓ m : ℤ) (ω : Sphere2) :
    realSphereHarmonicZ ℓ m ω = if 0 ≤ ℓ then realSphereHarmonic ℓ.toNat m ω else 0 := by rfl

theorem realSphereHarmonicZ_apply (ℓ m : ℤ) (ω : Sphere2) :
    realSphereHarmonicZ ℓ m ω = if 0 ≤ ℓ then realSphereHarmonic ℓ.toNat m ω else 0 := by rfl

@[simp, grind =]
theorem realSphereHarmonicZ_natCast (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    realSphereHarmonicZ (ℓ : ℤ) m ω = realSphereHarmonic ℓ m ω := by
  simp [realSphereHarmonicZ_def]

@[simp, grind =]
theorem realSphereHarmonicZ_of_neg {ℓ : ℤ} (hℓ : ℓ < 0) (m : ℤ) (ω : Sphere2) :
    realSphereHarmonicZ ℓ m ω = 0 := by
  rw [realSphereHarmonicZ_def, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ.not_ge]

/-! ### Associated Legendre three-term recurrences and complex harmonic recurrences -/

private lemma iterate_derivative_sub_poly (p q : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k]) (p - q) =
      (Polynomial.derivative^[k]) p - (Polynomial.derivative^[k]) q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]

private lemma iterate_derivative_C_mul_poly (c : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k]) (Polynomial.C c * p) =
      Polynomial.C c * (Polynomial.derivative^[k]) p := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Polynomial.derivative_C_mul]

private lemma iterate_derivative_X_mul_poly_succ (p : Polynomial ℝ) (r : ℕ) :
    (Polynomial.derivative^[r + 1]) (Polynomial.X * p) =
      Polynomial.X * (Polynomial.derivative^[r + 1]) p +
        Polynomial.C ((r + 1 : ℕ) : ℝ) * (Polynomial.derivative^[r]) p := by
  induction r with
  | zero => simp [Polynomial.derivative_mul]; ring
  | succ r ih =>
      rw [Function.iterate_succ_apply' Polynomial.derivative (r + 1), ih, map_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul,
        ← Function.iterate_succ_apply' Polynomial.derivative (r + 1),
        ← Function.iterate_succ_apply' Polynomial.derivative r,
        show Polynomial.C ((r + 1 + 1 : ℕ) : ℝ) = Polynomial.C ((r + 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_add, Nat.cast_one, map_add, map_one]]
      ring

private lemma iterate_derivative_legendre_succ_two_sub (n k : ℕ) :
    (Polynomial.derivative^[k + 1]) (Polynomial.legendre (n + 2)) -
      (Polynomial.derivative^[k + 1]) (Polynomial.legendre n) =
        Polynomial.C (2 * (n : ℝ) + 3) *
          (Polynomial.derivative^[k]) (Polynomial.legendre (n + 1)) := by
  have h := congrArg (Polynomial.derivative^[k]) (Polynomial.derivative_legendre_succ_two_sub n)
  rwa [iterate_derivative_sub_poly, iterate_derivative_C_mul_poly,
    ← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at h

private lemma iterate_derivative_zero_poly (k : ℕ) :
    (Polynomial.derivative^[k]) (0 : Polynomial ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_derivative_legendre_three_term (n k : ℕ) :
    Polynomial.C ((n : ℝ) + 2 - k) * (Polynomial.derivative^[k]) (Polynomial.legendre (n + 2)) -
      Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X *
        (Polynomial.derivative^[k]) (Polynomial.legendre (n + 1)) +
      Polynomial.C ((n : ℝ) + 1 + k) * (Polynomial.derivative^[k]) (Polynomial.legendre n) = 0 := by
  have hlin : (Polynomial.derivative^[k])
      (Polynomial.C ((n : ℝ) + 2) * Polynomial.legendre (n + 2) -
        Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X * Polynomial.legendre (n + 1) +
        Polynomial.C ((n : ℝ) + 1) * Polynomial.legendre n) =
      Polynomial.C ((n : ℝ) + 2) * (Polynomial.derivative^[k]) (Polynomial.legendre (n + 2)) -
        Polynomial.C (2 * (n : ℝ) + 3) *
          (Polynomial.derivative^[k]) (Polynomial.X * Polynomial.legendre (n + 1)) +
        Polynomial.C ((n : ℝ) + 1) * (Polynomial.derivative^[k]) (Polynomial.legendre n) := by
    induction k with
    | zero => simp [mul_assoc]
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add, map_sub,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have h := congrArg (Polynomial.derivative^[k]) (Polynomial.legendre_three_term_recurrence n)
  rw [hlin, iterate_derivative_zero_poly] at h
  rcases k with _ | r
  · simpa [mul_assoc] using h
  · rw [iterate_derivative_X_mul_poly_succ] at h
    have hsub := iterate_derivative_legendre_succ_two_sub n r
    rw [show Polynomial.C ((n : ℝ) + 2 - ((r + 1 : ℕ) : ℝ)) =
          Polynomial.C ((n : ℝ) + 2) - Polynomial.C ((r + 1 : ℕ) : ℝ) by rw [Polynomial.C_sub],
      show Polynomial.C ((n : ℝ) + 1 + ((r + 1 : ℕ) : ℝ)) =
          Polynomial.C ((n : ℝ) + 1) + Polynomial.C ((r + 1 : ℕ) : ℝ) by rw [Polynomial.C_add]]
    linear_combination h - Polynomial.C ((r + 1 : ℕ) : ℝ) * hsub

private lemma sqrt_mul_rpow_half {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt a * a ^ ((k : ℝ) / 2) = a ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add' ha (by positivity)]
  congr 1; push_cast; ring

/-- First associated Legendre three-term recurrence:
$(2\ell + 1) x P_\ell^m(x) = (\ell - m + 1) P_{\ell+1}^m(x) + (\ell + m) P_{\ell-1}^m(x)$
for $|m| \le \ell$ and $x \in [-1, 1]$. -/
theorem assocLegendre_mul_self_recurrence {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ))
    {x : ℝ} (_hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * (ℓ : ℝ) + 1) * x * Real.assocLegendre ℓ m x =
      ((ℓ : ℝ) - m + 1) * Real.assocLegendre (ℓ + 1) m x +
        ((ℓ : ℝ) + m) * (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) m x else 0) := by
  have hpos (k : ℕ) (hk : k ≤ ℓ) :
      (2 * (ℓ : ℝ) + 1) * x * Real.assocLegendre ℓ (k : ℤ) x =
        ((ℓ : ℝ) - (k : ℝ) + 1) * Real.assocLegendre (ℓ + 1) (k : ℤ) x +
          ((ℓ : ℝ) + (k : ℝ)) * (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) (k : ℤ) x else 0) := by
    rcases ℓ with _ | n
    · obtain rfl : k = 0 := by omega
      simp [Real.assocLegendre_zero_right, Polynomial.legendre_zero, Polynomial.legendre_one]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Real.assocLegendre_natCast]
      have hpol := congrArg (Polynomial.eval x) (iterate_derivative_legendre_three_term n k)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero] at hpol
      push_cast
      linear_combination -((-1 : ℝ) ^ k * (1 - x ^ 2) ^ ((k : ℝ) / 2)) * hpol
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    exact_mod_cast hpos k (by rw [abs_of_nonneg hm0] at hm; omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hk : k ≤ ℓ := by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)] at hm; omega
    have hℓpos : 1 ≤ ℓ := by omega
    have hp := hpos k hk
    simp only [hℓpos, ↓reduceIte] at hp ⊢
    simp only [Real.assocLegendre_neg_order, Int.cast_neg, Int.cast_natCast]
    set r0 : ℝ := ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)
    have hr1 : ((ℓ : ℝ) - -(k : ℝ) + 1) *
        ((((ℓ + 1) - k).factorial : ℝ) / (((ℓ + 1) + k).factorial : ℝ)) =
        ((ℓ : ℝ) - k + 1) * r0 := by
      dsimp only [r0]
      rw [show (ℓ + 1) - k = (ℓ - k) + 1 by omega, show (ℓ + 1) + k = (ℓ + k) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      have hf : ((ℓ + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast [Nat.cast_sub hk]; field_simp [hf]; ring
    have hr2 : ((ℓ : ℝ) + -(k : ℝ)) *
        ((-1 : ℝ) ^ k * ((((ℓ - 1) - k).factorial : ℝ) / (((ℓ - 1) + k).factorial : ℝ)) *
          Real.assocLegendre (ℓ - 1) (k : ℤ) x) =
        ((ℓ : ℝ) + k) * ((-1 : ℝ) ^ k * r0 * Real.assocLegendre (ℓ - 1) (k : ℤ) x) := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [Real.assocLegendre_eq_zero_of_gt (n := k - 1) (m := (k : ℤ)) (by omega)]; ring
      · have hratio : ((((ℓ - 1) - k).factorial : ℝ) / (((ℓ - 1) + k).factorial : ℝ)) *
            ((ℓ : ℝ) - k) = ((ℓ : ℝ) + k) * r0 := by
          dsimp only [r0]
          have hfac : ((ℓ + k).factorial : ℝ) =
              ((ℓ : ℝ) + k) * (((ℓ - 1) + k).factorial : ℝ) := by
            rw [show ℓ + k = ((ℓ - 1) + k) + 1 by omega, Nat.factorial_succ]
            push_cast [Nat.cast_sub hℓpos]; ring
          have hf : (((ℓ - 1) + k).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hlk : ((ℓ : ℝ) + k) ≠ 0 := by positivity
          rw [show ℓ - k = ((ℓ - 1) - k) + 1 by omega, Nat.factorial_succ, hfac]
          push_cast [Nat.cast_sub (by omega : k ≤ ℓ - 1), Nat.cast_sub hℓpos]
          field_simp [hf, hlk]; ring
        linear_combination (-1 : ℝ) ^ k * Real.assocLegendre (ℓ - 1) (k : ℤ) x * hratio
    linear_combination ((-1 : ℝ) ^ k * r0) * hp -
      ((-1 : ℝ) ^ k * Real.assocLegendre (ℓ + 1) (k : ℤ) x) * hr1 - hr2

private lemma assocLegendre_sqrt_sub_one_pos {ℓ k : ℕ} (hk1 : 1 ≤ k) (_hk : k ≤ ℓ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * (ℓ : ℝ) + 1) * Real.sqrt (1 - x ^ 2) * Real.assocLegendre ℓ (k : ℤ) x =
      ((ℓ : ℝ) - k + 1) * ((ℓ : ℝ) - k + 2) * Real.assocLegendre (ℓ + 1) ((k : ℤ) - 1) x -
        ((ℓ : ℝ) + k) * ((ℓ : ℝ) + k - 1) *
          (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) ((k : ℤ) - 1) x else 0) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
    show (((r + 1 : ℕ) : ℤ) - 1 : ℤ) = (r : ℤ) by omega, Real.assocLegendre_natCast]
  have hpow : Real.sqrt (1 - x ^ 2) * (1 - x ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) =
      (1 - x ^ 2) * (1 - x ^ 2) ^ ((r : ℝ) / 2) := by
    rw [sqrt_mul_rpow_half hnn (r + 1),
      show (((r + 1 + 1 : ℕ) : ℝ) / 2) = (r : ℝ) / 2 + 1 by push_cast; ring,
      Real.rpow_add' hnn (by positivity), Real.rpow_one, mul_comm]
  have hsub1 := congrArg (Polynomial.eval x) (iterate_derivative_legendre_succ_two_sub n (r + 1))
  have hsub0 := congrArg (Polynomial.eval x) (iterate_derivative_legendre_succ_two_sub n r)
  have hbon := congrArg (Polynomial.eval x) (iterate_derivative_legendre_three_term n r)
  have hode2 := Polynomial.iterate_derivative_legendre_eval_ode (n + 2) r x
  have hode0 := Polynomial.iterate_derivative_legendre_eval_ode n r x
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hsub1 hsub0 hbon
  have hpoly : (2 * ((n + 1 : ℕ) : ℝ) + 1) * (1 - x ^ 2) *
      ((Polynomial.derivative^[r + 1]) (Polynomial.legendre (n + 1))).eval x =
      -(((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) + 1) *
          (((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) + 2) *
          ((Polynomial.derivative^[r]) (Polynomial.legendre (n + 2))).eval x +
        (((n + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) *
          (((n + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) - 1) *
          ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval x := by
    push_cast at hsub1 hsub0 hbon hode2 hode0 ⊢
    linear_combination -(1 - x ^ 2) * hsub1 + hode2 - hode0 +
      2 * ((r : ℝ) + 1) * x * hsub0 - 2 * ((r : ℝ) + 1) * hbon
  calc (2 * ((n + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 - x ^ 2) *
        ((-1 : ℝ) ^ (r + 1) * (1 - x ^ 2) ^ (((r + 1 : ℕ) : ℝ) / 2) *
          ((Polynomial.derivative^[r + 1]) (Polynomial.legendre (n + 1))).eval x)
      = (-1 : ℝ) ^ (r + 1) * (1 - x ^ 2) ^ ((r : ℝ) / 2) *
          ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (1 - x ^ 2) *
            ((Polynomial.derivative^[r + 1]) (Polynomial.legendre (n + 1))).eval x) := by
          linear_combination (-1 : ℝ) ^ (r + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 1) *
            ((Polynomial.derivative^[r + 1]) (Polynomial.legendre (n + 1))).eval x * hpow
    _ = _ := by rw [hpoly, pow_succ (-1 : ℝ) r]; ring

/-- Second associated Legendre three-term recurrence:
$(2\ell + 1) \sqrt{1 - x^2}\, P_\ell^m(x) = P_{\ell-1}^{m+1}(x) - P_{\ell+1}^{m+1}(x)$
for $|m| \le \ell$ and $x \in [-1, 1]$. -/
theorem assocLegendre_sqrt_recurrence {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * (ℓ : ℝ) + 1) * Real.sqrt (1 - x ^ 2) * Real.assocLegendre ℓ m x =
      (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) (m + 1) x else 0) -
        Real.assocLegendre (ℓ + 1) (m + 1) x := by
  have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hk : k ≤ ℓ := by rw [abs_of_nonneg hm0] at hm; omega
    rw [show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]
    rcases ℓ with _ | n
    · obtain rfl : k = 0 := by omega
      simp [Real.assocLegendre_zero_right, Real.assocLegendre_one_one, Real.sqrt_eq_rpow]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Real.assocLegendre_natCast,
        show n + 1 + 1 = n + 2 from rfl]
      have hsub := congrArg (Polynomial.eval x) (iterate_derivative_legendre_succ_two_sub n k)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hsub
      have hpow := sqrt_mul_rpow_half hnn k
      rw [pow_succ (-1 : ℝ) k]
      push_cast at hsub hpow ⊢
      linear_combination (-1 : ℝ) ^ k * (2 * ((n : ℝ) + 1) + 1) *
          ((Polynomial.derivative^[k]) (Polynomial.legendre (n + 1))).eval x * hpow -
        (-1 : ℝ) ^ k * (1 - x ^ 2) ^ (((k : ℝ) + 1) / 2) * hsub
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hk : k ≤ ℓ := by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)] at hm; omega
    have hk1 : 1 ≤ k := by omega
    have hℓ1 : 1 ≤ ℓ := by omega
    have hdual := assocLegendre_sqrt_sub_one_pos hk1 hk hx
    simp only [hℓ1, ↓reduceIte] at hdual ⊢
    rw [show ((k : ℤ) - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) by omega] at hdual
    rw [show (-(k : ℤ) + 1 : ℤ) = -(((k - 1 : ℕ) : ℤ)) by omega]
    simp only [Real.assocLegendre_neg_order]
    set r0 : ℝ := ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)
    have hpow_neg : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have hr1 : (((ℓ + 1) - (k - 1)).factorial : ℝ) / (((ℓ + 1) + (k - 1)).factorial : ℝ) =
        ((ℓ : ℝ) - k + 1) * ((ℓ : ℝ) - k + 2) * r0 := by
      dsimp only [r0]
      rw [show (ℓ + 1) - (k - 1) = (ℓ - k) + 2 by omega,
        show (ℓ + 1) + (k - 1) = ℓ + k by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hf : ((ℓ + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast [Nat.cast_sub hk]; field_simp [hf]; ring
    have hr2 : (-1 : ℝ) ^ (k - 1) *
          ((((ℓ - 1) - (k - 1)).factorial : ℝ) / (((ℓ - 1) + (k - 1)).factorial : ℝ)) *
          Real.assocLegendre (ℓ - 1) ((k - 1 : ℕ) : ℤ) x =
        -((-1 : ℝ) ^ k * r0 * (((ℓ : ℝ) + k) * ((ℓ : ℝ) + k - 1) *
          Real.assocLegendre (ℓ - 1) ((k - 1 : ℕ) : ℤ) x)) := by
      by_cases hlt : k - 1 ≤ ℓ - 1
      · have hrat : ((((ℓ - 1) - (k - 1)).factorial : ℝ) /
            (((ℓ - 1) + (k - 1)).factorial : ℝ)) =
            ((ℓ : ℝ) + k) * ((ℓ : ℝ) + k - 1) * r0 := by
          dsimp only [r0]
          have hfac : ((ℓ + k).factorial : ℝ) =
              ((ℓ : ℝ) + k) * ((ℓ : ℝ) + k - 1) * (((ℓ - 1) + (k - 1)).factorial : ℝ) := by
            rw [show ℓ + k = ((ℓ - 1) + (k - 1)) + 2 by omega,
              Nat.factorial_succ, Nat.factorial_succ]
            push_cast [Nat.cast_sub hℓ1, Nat.cast_sub hk1]; ring
          have hf : (((ℓ - 1) + (k - 1)).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hd1 : ((ℓ : ℝ) + k) ≠ 0 := by positivity
          have hd2 : ((ℓ : ℝ) + k - 1) ≠ 0 := by
            have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hℓ_pos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
            linarith
          rw [show (ℓ - 1) - (k - 1) = ℓ - k by omega, hfac]
          field_simp [hf, hd1, hd2]
        rw [hpow_neg, hrat]; ring
      · rw [Real.assocLegendre_eq_zero_of_gt (n := ℓ - 1) (m := ((k - 1 : ℕ) : ℤ)) (by omega)]
        ring
    rw [hr2, hpow_neg, hr1]
    linear_combination ((-1 : ℝ) ^ k * r0) * hdual

/-- Dual lowering associated Legendre three-term recurrence:
$(2\ell + 1) \sqrt{1 - x^2}\, P_\ell^m(x) =
(\ell - m + 1)(\ell - m + 2) P_{\ell+1}^{m-1}(x) - (\ell + m)(\ell + m - 1) P_{\ell-1}^{m-1}(x)$
for $|m| \le \ell$ and $x \in [-1, 1]$. -/
theorem assocLegendre_sqrt_sub_one_recurrence {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * (ℓ : ℝ) + 1) * Real.sqrt (1 - x ^ 2) * Real.assocLegendre ℓ m x =
      ((ℓ : ℝ) - m + 1) * ((ℓ : ℝ) - m + 2) * Real.assocLegendre (ℓ + 1) (m - 1) x -
        ((ℓ : ℝ) + m) * ((ℓ : ℝ) + m - 1) *
          (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) (m - 1) x else 0) := by
  rcases lt_or_ge 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
    exact_mod_cast assocLegendre_sqrt_sub_one_pos (by omega)
      (by rw [abs_of_nonneg hm0.le] at hm; omega) hx
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hk : k ≤ ℓ := by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)] at hm; omega
    have hrec := assocLegendre_sqrt_recurrence (ℓ := ℓ) (m := (k : ℤ))
      (by rw [abs_of_nonneg (Int.natCast_nonneg k)]; omega) hx
    rw [show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl] at hrec
    rw [show (-(k : ℤ) - 1 : ℤ) = -(((k + 1 : ℕ) : ℤ)) by omega]
    simp only [Real.assocLegendre_neg_order, Int.cast_neg, Int.cast_natCast]
    set r0 : ℝ := ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)
    have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    have hr1 : ((ℓ : ℝ) - -(k : ℝ) + 1) * ((ℓ : ℝ) - -(k : ℝ) + 2) *
        ((((ℓ + 1) - (k + 1)).factorial : ℝ) / (((ℓ + 1) + (k + 1)).factorial : ℝ)) = r0 := by
      dsimp only [r0]
      rw [show (ℓ + 1) - (k + 1) = ℓ - k by omega,
        show (ℓ + 1) + (k + 1) = (ℓ + k) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hf : ((ℓ + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have d1 : ((ℓ : ℝ) + k + 1) ≠ 0 := by positivity
      have d2 : ((ℓ : ℝ) + k + 2) ≠ 0 := by positivity
      push_cast; field_simp [hf, d1, d2]; ring
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
    · obtain rfl : k = 0 := by omega
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, sub_zero] at hrec ⊢
      rw [hpow]
      linear_combination ((-1 : ℝ) ^ 0 * r0) * hrec +
        ((-1 : ℝ) ^ 0 * Real.assocLegendre 1 ((0 + 1 : ℕ) : ℤ) x) * hr1
    · simp only [show 1 ≤ ℓ from hℓ1, ↓reduceIte] at hrec ⊢
      have hr2 : ((ℓ : ℝ) + -(k : ℝ)) * ((ℓ : ℝ) + -(k : ℝ) - 1) *
          ((-1 : ℝ) ^ (k + 1) *
            ((((ℓ - 1) - (k + 1)).factorial : ℝ) / (((ℓ - 1) + (k + 1)).factorial : ℝ)) *
            Real.assocLegendre (ℓ - 1) ((k + 1 : ℕ) : ℤ) x) =
          -((-1 : ℝ) ^ k * r0 * Real.assocLegendre (ℓ - 1) ((k + 1 : ℕ) : ℤ) x) := by
        by_cases hle : k + 1 ≤ ℓ - 1
        · have hrat : ((ℓ : ℝ) - k) * ((ℓ : ℝ) - k - 1) *
              ((((ℓ - 1) - (k + 1)).factorial : ℝ) / (((ℓ - 1) + (k + 1)).factorial : ℝ)) =
              r0 := by
            dsimp only [r0]
            rw [show ℓ - k = (((ℓ - 1) - (k + 1)) + 2) by omega,
              show (ℓ - 1) + (k + 1) = ℓ + k by omega, Nat.factorial_succ, Nat.factorial_succ]
            have hf : ((ℓ + k).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            push_cast [Nat.cast_sub hle, Nat.cast_sub hℓ1]; field_simp [hf]; ring
          rw [hpow]
          linear_combination (-((-1 : ℝ) ^ k * Real.assocLegendre (ℓ - 1) ((k + 1 : ℕ) : ℤ) x)) *
            (by linear_combination hrat : ((ℓ : ℝ) + -(k : ℝ)) * ((ℓ : ℝ) + -(k : ℝ) - 1) *
              ((((ℓ - 1) - (k + 1)).factorial : ℝ) / (((ℓ - 1) + (k + 1)).factorial : ℝ)) = r0)
        · rw [Real.assocLegendre_eq_zero_of_gt (n := ℓ - 1) (m := ((k + 1 : ℕ) : ℤ)) (by omega)]
          ring
      rw [hr2, hpow]
      linear_combination ((-1 : ℝ) ^ k * r0) * hrec +
        ((-1 : ℝ) ^ k * Real.assocLegendre (ℓ + 1) ((k + 1 : ℕ) : ℤ) x) * hr1

private lemma toNat_factorial_succ_cast {z : ℤ} (hz : 0 ≤ z) :
    (((z + 1).toNat.factorial : ℝ)) = ((z : ℝ) + 1) * (z.toNat.factorial : ℝ) := by
  rw [show (z + 1).toNat = z.toNat + 1 by omega, Nat.factorial_succ]
  have hc : ((z.toNat : ℝ) + 1) = (z : ℝ) + 1 := by
    exact_mod_cast (show (z.toNat : ℤ) + 1 = z + 1 by omega)
  push_cast; rw [hc]

private lemma toNat_factorial_add_two_cast {z : ℤ} (hz : 0 ≤ z) :
    (((z + 2).toNat.factorial : ℝ)) = ((z : ℝ) + 2) * ((z : ℝ) + 1) * (z.toNat.factorial : ℝ) := by
  rw [show z + 2 = (z + 1) + 1 by ring, toNat_factorial_succ_cast (by omega),
    toNat_factorial_succ_cast hz]
  push_cast; ring

private lemma normFactor_mul_eq_of_sq_eq {n₁ n₂ : ℕ} {m₁ m₂ : ℤ} {c₁ d₂ : ℝ}
    (hm₁ : |m₁| ≤ (n₁ : ℤ)) (hm₂ : |m₂| ≤ (n₂ : ℤ)) (hc₁ : 0 ≤ c₁) (hd₂ : 0 ≤ d₂)
    (h : (2 * (n₁ : ℝ) + 1) * (((n₁ : ℤ) - m₁).toNat.factorial : ℝ) *
          (((n₂ : ℤ) + m₂).toNat.factorial : ℝ) * c₁ ^ 2 =
        (2 * (n₂ : ℝ) + 1) * (((n₂ : ℤ) - m₂).toNat.factorial : ℝ) *
          (((n₁ : ℤ) + m₁).toNat.factorial : ℝ) * d₂) :
    normFactor n₁ m₁ * c₁ = Real.sqrt d₂ * normFactor n₂ m₂ := by
  have hf₁ : (((n₁ : ℤ) + m₁).toNat.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₂ : (((n₂ : ℤ) + m₂).toNat.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  rw [normFactor_of_abs_le hm₁, normFactor_of_abs_le hm₂, ← Real.sqrt_sq hc₁,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hd₂]
  congr 1
  field_simp [hf₁, hf₂, hpi]
  linear_combination h

private lemma normFactor_mul_recB {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) :
    normFactor ℓ m * (((ℓ : ℝ) - m + 1) / (2 * (ℓ : ℝ) + 1)) =
      recCoeffB ((ℓ : ℤ) + 1) m * normFactor (ℓ + 1) m := by
  have habs := abs_le.mp hm
  have hlm : -(ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast habs.1
  have hml : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast habs.2
  rw [recCoeffB_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]
  refine normFactor_mul_eq_of_sq_eq hm (by rw [abs_le]; push_cast; omega)
    (div_nonneg (by linarith) (by positivity))
    (div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
      (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))) ?_
  rw [show ((ℓ + 1 : ℕ) : ℤ) - m = ((ℓ : ℤ) - m) + 1 by omega,
    show ((ℓ + 1 : ℕ) : ℤ) + m = ((ℓ : ℤ) + m) + 1 by omega,
    toNat_factorial_succ_cast (by omega), toNat_factorial_succ_cast (by omega)]
  have hd1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((ℓ : ℝ) + 1) + 1) ≠ 0 := by positivity
  have hd3 : (2 * ((ℓ : ℝ) + 1) - 1) ≠ 0 := by linarith
  push_cast; field_simp [hd1, hd2, hd3]; ring

private lemma normFactor_mul_recA {ℓ : ℕ} {m : ℤ} (hℓ : 1 ≤ ℓ) (hm : |m| ≤ ((ℓ - 1 : ℕ) : ℤ)) :
    normFactor ℓ m * (((ℓ : ℝ) + m) / (2 * (ℓ : ℝ) + 1)) =
      recCoeffA ((ℓ : ℤ) - 1) m * normFactor (ℓ - 1) m := by
  have habs := abs_le.mp hm
  have hℓr : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  have hlm : -((ℓ : ℝ) - 1) ≤ (m : ℝ) := by
    have : -((ℓ - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast habs.1
    linarith
  have hml : (m : ℝ) ≤ (ℓ : ℝ) - 1 := by
    have : (m : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast habs.2
    linarith
  rw [recCoeffA_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h]
  refine normFactor_mul_eq_of_sq_eq (by rw [abs_le]; omega) hm
    (div_nonneg (by linarith) (by positivity))
    (div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
      (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))) ?_
  rw [show (ℓ : ℤ) - m = (((ℓ - 1 : ℕ) : ℤ) - m) + 1 by omega,
    show (ℓ : ℤ) + m = (((ℓ - 1 : ℕ) : ℤ) + m) + 1 by omega,
    toNat_factorial_succ_cast (by omega), toNat_factorial_succ_cast (by omega)]
  have hd1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((ℓ : ℝ) - 1) + 3) ≠ 0 := by linarith
  have hd3 : (2 * ((ℓ : ℝ) - 1) + 1) ≠ 0 := by linarith
  push_cast; rw [hℓr]; field_simp [hd1, hd2, hd3]; ring

private lemma normFactor_mul_recF {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) :
    normFactor ℓ m / (2 * (ℓ : ℝ) + 1) =
      recCoeffF ((ℓ : ℤ) + 1) (m + 1) * normFactor (ℓ + 1) (m + 1) := by
  have habs := abs_le.mp hm
  have hlm : -(ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast habs.1
  rw [div_eq_mul_one_div, recCoeffF_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega, by omega⟩ h]
  refine normFactor_mul_eq_of_sq_eq hm (by rw [abs_le]; push_cast; omega) (by positivity)
    (div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
      (mul_nonneg (by push_cast; positivity) (by push_cast; linarith))) ?_
  rw [show (((ℓ + 1 : ℕ) : ℤ) - (m + 1)).toNat = ((ℓ : ℤ) - m).toNat by omega,
    show ((ℓ + 1 : ℕ) : ℤ) + (m + 1) = ((ℓ : ℤ) + m) + 2 by omega,
    toNat_factorial_add_two_cast (by omega)]
  have hd1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((ℓ : ℝ) + 1) + 1) ≠ 0 := by positivity
  have hd3 : (2 * ((ℓ : ℝ) + 1) - 1) ≠ 0 := by linarith
  push_cast; field_simp [hd1, hd2, hd3]; ring

private lemma normFactor_mul_recE {ℓ : ℕ} {m : ℤ} (hℓ : 1 ≤ ℓ)
    (hm1 : |m + 1| ≤ ((ℓ - 1 : ℕ) : ℤ)) :
    normFactor ℓ m / (2 * (ℓ : ℝ) + 1) =
      recCoeffE ((ℓ : ℤ) - 1) (m + 1) * normFactor (ℓ - 1) (m + 1) := by
  have habs1 := abs_le.mp hm1
  have hℓr : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  have hml : (m : ℝ) + 1 ≤ (ℓ : ℝ) - 1 := by
    have : (m : ℝ) + 1 ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast habs1.2
    linarith
  rw [div_eq_mul_one_div, recCoeffE_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega, by omega⟩ h]
  refine normFactor_mul_eq_of_sq_eq (by rw [abs_le]; omega) hm1 (by positivity)
    (div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
      (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))) ?_
  rw [show (ℓ : ℤ) - m = (((ℓ - 1 : ℕ) : ℤ) - (m + 1)) + 2 by omega,
    show ((ℓ : ℤ) + m).toNat = (((ℓ - 1 : ℕ) : ℤ) + (m + 1)).toNat by omega,
    toNat_factorial_add_two_cast (by omega)]
  have hd1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((ℓ : ℝ) - 1) + 3) ≠ 0 := by linarith
  have hd3 : (2 * ((ℓ : ℝ) - 1) + 1) ≠ 0 := by linarith
  push_cast; rw [hℓr]; field_simp [hd1, hd2, hd3]; ring

private lemma normFactor_mul_recD {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) :
    normFactor ℓ m * (((ℓ : ℝ) - m + 1) * ((ℓ : ℝ) - m + 2) / (2 * (ℓ : ℝ) + 1)) =
      recCoeffD ((ℓ : ℤ) + 1) (m - 1) * normFactor (ℓ + 1) (m - 1) := by
  have habs := abs_le.mp hm
  have hml : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast habs.2
  rw [recCoeffD_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega, by omega⟩ h]
  refine normFactor_mul_eq_of_sq_eq hm (by rw [abs_le]; push_cast; omega)
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
    (div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
      (mul_nonneg (by push_cast; positivity) (by push_cast; linarith))) ?_
  rw [show ((ℓ + 1 : ℕ) : ℤ) - (m - 1) = ((ℓ : ℤ) - m) + 2 by omega,
    show (((ℓ + 1 : ℕ) : ℤ) + (m - 1)).toNat = ((ℓ : ℤ) + m).toNat by omega,
    toNat_factorial_add_two_cast (by omega)]
  have hd1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((ℓ : ℝ) + 1) + 1) ≠ 0 := by positivity
  have hd3 : (2 * ((ℓ : ℝ) + 1) - 1) ≠ 0 := by linarith
  push_cast; field_simp [hd1, hd2, hd3]; ring

private lemma normFactor_mul_recC {ℓ : ℕ} {m : ℤ} (hℓ : 1 ≤ ℓ)
    (hm1 : |m - 1| ≤ ((ℓ - 1 : ℕ) : ℤ)) :
    normFactor ℓ m * (((ℓ : ℝ) + m) * ((ℓ : ℝ) + m - 1) / (2 * (ℓ : ℝ) + 1)) =
      recCoeffC ((ℓ : ℤ) - 1) (m - 1) * normFactor (ℓ - 1) (m - 1) := by
  have habs1 := abs_le.mp hm1
  have hℓr : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  have hlm : -((ℓ : ℝ) - 1) ≤ (m : ℝ) - 1 := by
    have : -((ℓ - 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast habs1.1
    linarith
  rw [recCoeffC_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega, by omega⟩ h]
  refine normFactor_mul_eq_of_sq_eq (by rw [abs_le]; omega) hm1
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
    (div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
      (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))) ?_
  rw [show ((ℓ : ℤ) - m).toNat = (((ℓ - 1 : ℕ) : ℤ) - (m - 1)).toNat by omega,
    show (ℓ : ℤ) + m = (((ℓ - 1 : ℕ) : ℤ) + (m - 1)) + 2 by omega,
    toNat_factorial_add_two_cast (by omega)]
  have hd1 : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((ℓ : ℝ) - 1) + 3) ≠ 0 := by linarith
  have hd3 : (2 * ((ℓ : ℝ) - 1) + 1) ≠ 0 := by linarith
  push_cast; rw [hℓr]; field_simp [hd1, hd2, hd3]; ring

private lemma star_sphereHarmonic3D_colat (n : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    star (sphereHarmonic3D n m (colatSpherePoint θ φ)) =
      ((normFactor n m * Real.assocLegendre n m (Real.cos θ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rw [sphereHarmonic3D_colatSpherePoint n m hθ φ, sphericalHarmonic_def,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1; congr 1
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]

private lemma star_sphereHarmonic3DZ_pred_colat (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) m (colatSpherePoint θ φ)) =
      (((if 1 ≤ ℓ then normFactor (ℓ - 1) m * Real.assocLegendre (ℓ - 1) m (Real.cos θ)
          else 0) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
  · simp
  · simp only [show 1 ≤ ℓ from hℓ1, ↓reduceIte]
    rw [sphereHarmonic3DZ_def, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      show ((ℓ : ℤ) - 1).toNat = ℓ - 1 by omega, star_sphereHarmonic3D_colat (ℓ - 1) m hθ φ]

private lemma mul_star_sphereHarmonic3D_plus {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    (((ω : Space3) 0 : ℂ) + Complex.I * ((ω : Space3) 1 : ℂ)) * star (sphereHarmonic3D ℓ m ω) =
      -(recCoeffC ((ℓ : ℤ) - 1) (m - 1) : ℂ) *
          star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m - 1) ω) +
        (recCoeffD ((ℓ : ℤ) + 1) (m - 1) : ℂ) * star (sphereHarmonic3D (ℓ + 1) (m - 1) ω) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  have hcos : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  have hexp : (((colatSpherePoint θ φ : Space3) 0 : ℂ) +
      Complex.I * ((colatSpherePoint θ φ : Space3) 1 : ℂ)) *
      Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) =
      (Real.sin θ : ℂ) * Complex.exp (-Complex.I * ((m - 1 : ℤ) : ℂ) * (φ : ℂ)) := by
    rw [coe_colatSpherePoint, polarPoint3D_zero, polarPoint3D_one]
    have he1 : ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]; ring
    simp only [one_mul, Complex.ofReal_mul]
    rw [show (Real.sin θ : ℂ) * (Real.cos φ : ℂ) +
          Complex.I * ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) =
        (Real.sin θ : ℂ) * ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) by ring,
      he1, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hrec := assocLegendre_sqrt_sub_one_recurrence hm hcos
  rw [hsqrt] at hrec
  have hden : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hrad : Real.sin θ * (normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) =
      -(recCoeffC ((ℓ : ℤ) - 1) (m - 1) *
          (if 1 ≤ ℓ then
            normFactor (ℓ - 1) (m - 1) * Real.assocLegendre (ℓ - 1) (m - 1) (Real.cos θ)
          else 0)) +
        recCoeffD ((ℓ : ℤ) + 1) (m - 1) *
          (normFactor (ℓ + 1) (m - 1) * Real.assocLegendre (ℓ + 1) (m - 1) (Real.cos θ)) := by
    have hd := normFactor_mul_recD hm
    have hc_term : normFactor ℓ m * (((ℓ : ℝ) + m) * ((ℓ : ℝ) + m - 1) / (2 * (ℓ : ℝ) + 1)) *
        (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) (m - 1) (Real.cos θ) else 0) =
        recCoeffC ((ℓ : ℤ) - 1) (m - 1) *
          (if 1 ≤ ℓ then
            normFactor (ℓ - 1) (m - 1) * Real.assocLegendre (ℓ - 1) (m - 1) (Real.cos θ)
          else 0) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
      · simp
      · simp only [show 1 ≤ ℓ from hℓ1, ↓reduceIte]
        by_cases hm1 : |m - 1| ≤ ((ℓ - 1 : ℕ) : ℤ)
        · rw [normFactor_mul_recC hℓ1 hm1, mul_assoc]
        · rcases lt_abs.mp (not_le.mp hm1) with hgt | hlt
          · rw [Real.assocLegendre_eq_zero_of_gt hgt, mul_zero, mul_zero, mul_zero]
          · rw [Real.assocLegendre_eq_zero_of_lt (by omega), mul_zero, mul_zero, mul_zero]
    have hmul := congrArg (fun t ↦ (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) * t) hrec
    have hlhs : (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) *
        ((2 * (ℓ : ℝ) + 1) * Real.sin θ * Real.assocLegendre ℓ m (Real.cos θ)) =
        Real.sin θ * (normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) := by field_simp [hden]
    linear_combination -hlhs + hmul - hc_term +
      Real.assocLegendre (ℓ + 1) (m - 1) (Real.cos θ) * hd
  rw [star_sphereHarmonic3D_colat ℓ m hθ φ, star_sphereHarmonic3D_colat (ℓ + 1) (m - 1) hθ φ,
    star_sphereHarmonic3DZ_pred_colat ℓ (m - 1) hθ φ,
    show (((colatSpherePoint θ φ : Space3) 0 : ℂ) +
        Complex.I * ((colatSpherePoint θ φ : Space3) 1 : ℂ)) *
        (((normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) =
      ((normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ) *
        ((((colatSpherePoint θ φ : Space3) 0 : ℂ) +
          Complex.I * ((colatSpherePoint θ φ : Space3) 1 : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) by ring, hexp]
  have hradC := congrArg Complex.ofReal hrad
  simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul] at hradC ⊢
  linear_combination Complex.exp (-Complex.I * ((m - 1 : ℤ) : ℂ) * (φ : ℂ)) * hradC

private lemma mul_star_sphereHarmonic3D_minus {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    (((ω : Space3) 0 : ℂ) - Complex.I * ((ω : Space3) 1 : ℂ)) * star (sphereHarmonic3D ℓ m ω) =
      (recCoeffE ((ℓ : ℤ) - 1) (m + 1) : ℂ) *
          star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m + 1) ω) -
        (recCoeffF ((ℓ : ℤ) + 1) (m + 1) : ℂ) * star (sphereHarmonic3D (ℓ + 1) (m + 1) ω) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  have hcos : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
  have hexp : (((colatSpherePoint θ φ : Space3) 0 : ℂ) -
      Complex.I * ((colatSpherePoint θ φ : Space3) 1 : ℂ)) *
      Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) =
      (Real.sin θ : ℂ) * Complex.exp (-Complex.I * ((m + 1 : ℤ) : ℂ) * (φ : ℂ)) := by
    rw [coe_colatSpherePoint, polarPoint3D_zero, polarPoint3D_one]
    have he1 : ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) := by
      rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_neg]; ring
    simp only [one_mul, Complex.ofReal_mul]
    rw [show (Real.sin θ : ℂ) * (Real.cos φ : ℂ) -
          Complex.I * ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) =
        (Real.sin θ : ℂ) * ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) by ring,
      he1, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hrec := assocLegendre_sqrt_recurrence hm hcos
  rw [hsqrt] at hrec
  have hden : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hrad : Real.sin θ * (normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) =
      recCoeffE ((ℓ : ℤ) - 1) (m + 1) *
          (if 1 ≤ ℓ then
            normFactor (ℓ - 1) (m + 1) * Real.assocLegendre (ℓ - 1) (m + 1) (Real.cos θ)
          else 0) -
        recCoeffF ((ℓ : ℤ) + 1) (m + 1) *
          (normFactor (ℓ + 1) (m + 1) * Real.assocLegendre (ℓ + 1) (m + 1) (Real.cos θ)) := by
    have hf := normFactor_mul_recF hm
    have he_term : (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) *
        (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) (m + 1) (Real.cos θ) else 0) =
        recCoeffE ((ℓ : ℤ) - 1) (m + 1) *
          (if 1 ≤ ℓ then
            normFactor (ℓ - 1) (m + 1) * Real.assocLegendre (ℓ - 1) (m + 1) (Real.cos θ)
          else 0) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
      · simp
      · simp only [show 1 ≤ ℓ from hℓ1, ↓reduceIte]
        by_cases hm1 : |m + 1| ≤ ((ℓ - 1 : ℕ) : ℤ)
        · rw [normFactor_mul_recE hℓ1 hm1, mul_assoc]
        · rcases lt_abs.mp (not_le.mp hm1) with hgt | hlt
          · rw [Real.assocLegendre_eq_zero_of_gt hgt, mul_zero, mul_zero, mul_zero]
          · rw [Real.assocLegendre_eq_zero_of_lt (by omega), mul_zero, mul_zero, mul_zero]
    have hmul := congrArg (fun t ↦ (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) * t) hrec
    have hlhs : (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) *
        ((2 * (ℓ : ℝ) + 1) * Real.sin θ * Real.assocLegendre ℓ m (Real.cos θ)) =
        Real.sin θ * (normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) := by field_simp [hden]
    linear_combination -hlhs + hmul + he_term -
      Real.assocLegendre (ℓ + 1) (m + 1) (Real.cos θ) * hf
  rw [star_sphereHarmonic3D_colat ℓ m hθ φ, star_sphereHarmonic3D_colat (ℓ + 1) (m + 1) hθ φ,
    star_sphereHarmonic3DZ_pred_colat ℓ (m + 1) hθ φ,
    show (((colatSpherePoint θ φ : Space3) 0 : ℂ) -
        Complex.I * ((colatSpherePoint θ φ : Space3) 1 : ℂ)) *
        (((normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) =
      ((normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ) : ℝ) : ℂ) *
        ((((colatSpherePoint θ φ : Space3) 0 : ℂ) -
          Complex.I * ((colatSpherePoint θ φ : Space3) 1 : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) by ring, hexp]
  have hradC := congrArg Complex.ofReal hrad
  simp only [Complex.ofReal_sub, Complex.ofReal_mul] at hradC ⊢
  linear_combination Complex.exp (-Complex.I * ((m + 1 : ℤ) : ℂ) * (φ : ℂ)) * hradC

/-- Repaired first-coordinate complex spherical harmonic recursion (`\label{eq:recursion_complex}`,
row 1): $\Omega^{(0)} \overline{Y}_\ell^m = \frac{1}{2}(-c_{\ell-1}^{m-1}
\overline{Y}_{\ell-1}^{m-1} + d_{\ell+1}^{m-1} \overline{Y}_{\ell+1}^{m-1} + e_{\ell-1}^{m+1}
\overline{Y}_{\ell-1}^{m+1} - f_{\ell+1}^{m+1} \overline{Y}_{\ell+1}^{m+1})$. -/
theorem mul_star_sphereHarmonic3D_zero {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    ((ω : Space3) 0 : ℂ) * star (sphereHarmonic3D ℓ m ω) =
      (1 / 2 : ℂ) *
        (-(recCoeffC ((ℓ : ℤ) - 1) (m - 1) : ℂ) *
            star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m - 1) ω) +
          (recCoeffD ((ℓ : ℤ) + 1) (m - 1) : ℂ) * star (sphereHarmonic3D (ℓ + 1) (m - 1) ω) +
          (recCoeffE ((ℓ : ℤ) - 1) (m + 1) : ℂ) *
            star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m + 1) ω) -
          (recCoeffF ((ℓ : ℤ) + 1) (m + 1) : ℂ) *
            star (sphereHarmonic3D (ℓ + 1) (m + 1) ω)) := by
  linear_combination (1 / 2 : ℂ) * mul_star_sphereHarmonic3D_plus hm ω +
    (1 / 2 : ℂ) * mul_star_sphereHarmonic3D_minus hm ω

/-- Repaired second-coordinate complex spherical harmonic recursion
(`\label{eq:recursion_complex}`, row 2): $\Omega^{(1)} \overline{Y}_\ell^m = \frac{i}{2}
(c_{\ell-1}^{m-1} \overline{Y}_{\ell-1}^{m-1} - d_{\ell+1}^{m-1} \overline{Y}_{\ell+1}^{m-1} +
e_{\ell-1}^{m+1} \overline{Y}_{\ell-1}^{m+1} - f_{\ell+1}^{m+1}
\overline{Y}_{\ell+1}^{m+1})$. -/
theorem mul_star_sphereHarmonic3D_one {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D ℓ m ω) =
      (Complex.I / 2) *
        ((recCoeffC ((ℓ : ℤ) - 1) (m - 1) : ℂ) *
            star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m - 1) ω) -
          (recCoeffD ((ℓ : ℤ) + 1) (m - 1) : ℂ) * star (sphereHarmonic3D (ℓ + 1) (m - 1) ω) +
          (recCoeffE ((ℓ : ℤ) - 1) (m + 1) : ℂ) *
            star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (m + 1) ω) -
          (recCoeffF ((ℓ : ℤ) + 1) (m + 1) : ℂ) *
            star (sphereHarmonic3D (ℓ + 1) (m + 1) ω)) := by
  have hp := mul_star_sphereHarmonic3D_plus hm ω
  have hm' := mul_star_sphereHarmonic3D_minus hm ω
  have hdiff : ((ω : Space3) 1 : ℂ) * star (sphereHarmonic3D ℓ m ω) =
      -(Complex.I / 2) *
        ((((ω : Space3) 0 : ℂ) + Complex.I * ((ω : Space3) 1 : ℂ)) *
            star (sphereHarmonic3D ℓ m ω) -
          (((ω : Space3) 0 : ℂ) - Complex.I * ((ω : Space3) 1 : ℂ)) *
            star (sphereHarmonic3D ℓ m ω)) := by ring_nf; rw [Complex.I_sq]; ring
  rw [hdiff, hp, hm']; ring

/-- Repaired third-coordinate complex spherical harmonic recursion (`\label{eq:recursion_complex}`,
row 3): $\Omega^{(2)} \overline{Y}_\ell^m = a_{\ell-1}^m \overline{Y}_{\ell-1}^m + b_{\ell+1}^m
\overline{Y}_{\ell+1}^m$. -/
theorem mul_star_sphereHarmonic3D_two {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    ((ω : Space3) 2 : ℂ) * star (sphereHarmonic3D ℓ m ω) =
      (recCoeffA ((ℓ : ℤ) - 1) m : ℂ) * star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) m ω) +
        (recCoeffB ((ℓ : ℤ) + 1) m : ℂ) * star (sphereHarmonic3D (ℓ + 1) m ω) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  have hcos : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hrec := assocLegendre_mul_self_recurrence hm hcos
  have hden : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hrad : Real.cos θ * (normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) =
      recCoeffA ((ℓ : ℤ) - 1) m *
          (if 1 ≤ ℓ then
            normFactor (ℓ - 1) m * Real.assocLegendre (ℓ - 1) m (Real.cos θ)
          else 0) +
        recCoeffB ((ℓ : ℤ) + 1) m *
          (normFactor (ℓ + 1) m * Real.assocLegendre (ℓ + 1) m (Real.cos θ)) := by
    have hb := normFactor_mul_recB hm
    have ha_term : normFactor ℓ m * (((ℓ : ℝ) + m) / (2 * (ℓ : ℝ) + 1)) *
        (if 1 ≤ ℓ then Real.assocLegendre (ℓ - 1) m (Real.cos θ) else 0) =
        recCoeffA ((ℓ : ℤ) - 1) m *
          (if 1 ≤ ℓ then
            normFactor (ℓ - 1) m * Real.assocLegendre (ℓ - 1) m (Real.cos θ)
          else 0) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
      · simp
      · simp only [show 1 ≤ ℓ from hℓ1, ↓reduceIte]
        by_cases hm1 : |m| ≤ ((ℓ - 1 : ℕ) : ℤ)
        · rw [normFactor_mul_recA hℓ1 hm1, mul_assoc]
        · rcases lt_abs.mp (not_le.mp hm1) with hgt | hlt
          · rw [Real.assocLegendre_eq_zero_of_gt hgt, mul_zero, mul_zero, mul_zero]
          · rw [Real.assocLegendre_eq_zero_of_lt (by omega), mul_zero, mul_zero, mul_zero]
    have hmul := congrArg (fun t ↦ (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) * t) hrec
    have hlhs : (normFactor ℓ m / (2 * (ℓ : ℝ) + 1)) *
        ((2 * (ℓ : ℝ) + 1) * Real.cos θ * Real.assocLegendre ℓ m (Real.cos θ)) =
        Real.cos θ * (normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) := by field_simp [hden]
    linear_combination -hlhs + hmul + ha_term +
      Real.assocLegendre (ℓ + 1) m (Real.cos θ) * hb
  rw [coe_colatSpherePoint, polarPoint3D_two, star_sphereHarmonic3D_colat ℓ m hθ φ,
    star_sphereHarmonic3D_colat (ℓ + 1) m hθ φ, star_sphereHarmonic3DZ_pred_colat ℓ m hθ φ]
  have hradC := congrArg Complex.ofReal hrad
  simp only [one_mul, Complex.ofReal_add, Complex.ofReal_mul] at hradC ⊢
  linear_combination Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * hradC

/-! ### Repaired real spherical harmonic coordinate recurrences (`\label{eq:recursion_real}`) -/

private lemma neg_one_zpow_sq_real (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

private lemma neg_one_zpow_sub_one (m : ℤ) : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; norm_num

private lemma neg_one_zpow_add_one (m : ℤ) : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
  rw [zpow_add₀ (by norm_num)]; norm_num

private lemma re_star_sphereHarmonic3D_pos (n : ℕ) {k : ℤ} (hk : 0 < k) (ω : Sphere2) :
    (star (sphereHarmonic3D n k ω)).re =
      ((-1 : ℝ) ^ k / Real.sqrt 2) * realSphereHarmonic n k ω := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [realSphereHarmonic_apply_re_im]
  simp only [hk, ↓reduceIte, Complex.star_def, Complex.conj_re]
  field_simp [h2]; linear_combination -(sphereHarmonic3D n k ω).re * neg_one_zpow_sq_real k

private lemma re_star_sphereHarmonic3D_zero (n : ℕ) (ω : Sphere2) :
    (star (sphereHarmonic3D n 0 ω)).re = realSphereHarmonic n 0 ω := by
  simp [realSphereHarmonic_apply_re_im]

private lemma re_star_sphereHarmonic3D_neg_one (n : ℕ) (ω : Sphere2) :
    (star (sphereHarmonic3D n (-1) ω)).re = (1 / Real.sqrt 2) * realSphereHarmonic n 1 ω := by
  have hre := congrArg Complex.re (star_sphereHarmonic3D n (-1) ω)
  simp only [zpow_neg, zpow_one, inv_neg, inv_one, neg_neg, neg_one_mul, Complex.neg_re] at hre
  have h1 := re_star_sphereHarmonic3D_pos n (by norm_num : (0 : ℤ) < 1) ω
  simp only [Complex.star_def, Complex.conj_re, zpow_one] at h1
  rw [hre, h1]; ring

private lemma im_star_sphereHarmonic3D_pos (n : ℕ) {k : ℤ} (hk : 0 < k) (ω : Sphere2) :
    (star (sphereHarmonic3D n k ω)).im = (1 / Real.sqrt 2) * realSphereHarmonic n (-k) ω := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [realSphereHarmonic_apply_re_im]
  simp only [show ¬(0 < -k) by omega, show -k ≠ 0 by omega, ↓reduceIte, neg_neg,
    Complex.star_def, Complex.conj_im]
  field_simp [h2]

private lemma im_star_sphereHarmonic3D_zero (n : ℕ) (ω : Sphere2) :
    (star (sphereHarmonic3D n 0 ω)).im = 0 := by
  have h := congrArg Complex.im (coe_realSphereHarmonic_eq_complexExpr n 0 ω)
  simp only [Complex.ofReal_im, realHarmonicComplexExpr_def, lt_irrefl, ↓reduceIte] at h
  simp [← h]

private lemma im_star_sphereHarmonic3D_neg_one (n : ℕ) (ω : Sphere2) :
    (star (sphereHarmonic3D n (-1) ω)).im = (1 / Real.sqrt 2) * realSphereHarmonic n (-1) ω := by
  have him := congrArg Complex.im (star_sphereHarmonic3D n (-1) ω)
  simp only [zpow_neg, zpow_one, inv_neg, inv_one, neg_neg, neg_one_mul, Complex.neg_im] at him
  have h1 := im_star_sphereHarmonic3D_pos n (by norm_num : (0 : ℤ) < 1) ω
  simp only [Complex.star_def, Complex.conj_im, Int.reduceNeg] at h1
  rw [him, h1]

private lemma re_star_sphereHarmonic3DZ_pos (d : ℤ) {k : ℤ} (hk : 0 < k) (ω : Sphere2) :
    (star (sphereHarmonic3DZ d k ω)).re =
      ((-1 : ℝ) ^ k / Real.sqrt 2) * realSphereHarmonicZ d k ω := by
  rw [sphereHarmonic3DZ_def, realSphereHarmonicZ_def]
  split_ifs <;> [exact re_star_sphereHarmonic3D_pos _ hk ω; simp]

private lemma re_star_sphereHarmonic3DZ_zero (d : ℤ) (ω : Sphere2) :
    (star (sphereHarmonic3DZ d 0 ω)).re = realSphereHarmonicZ d 0 ω := by
  rw [sphereHarmonic3DZ_def, realSphereHarmonicZ_def]
  split_ifs <;> [exact re_star_sphereHarmonic3D_zero _ ω; simp]

private lemma re_star_sphereHarmonic3DZ_neg_one (d : ℤ) (ω : Sphere2) :
    (star (sphereHarmonic3DZ d (-1) ω)).re = (1 / Real.sqrt 2) * realSphereHarmonicZ d 1 ω := by
  rw [sphereHarmonic3DZ_def, realSphereHarmonicZ_def]
  split_ifs <;> [exact re_star_sphereHarmonic3D_neg_one _ ω; simp]

private lemma im_star_sphereHarmonic3DZ_pos (d : ℤ) {k : ℤ} (hk : 0 < k) (ω : Sphere2) :
    (star (sphereHarmonic3DZ d k ω)).im = (1 / Real.sqrt 2) * realSphereHarmonicZ d (-k) ω := by
  rw [sphereHarmonic3DZ_def, realSphereHarmonicZ_def]
  split_ifs <;> [exact im_star_sphereHarmonic3D_pos _ hk ω; simp]

private lemma im_star_sphereHarmonic3DZ_zero (d : ℤ) (ω : Sphere2) :
    (star (sphereHarmonic3DZ d 0 ω)).im = 0 := by
  rw [sphereHarmonic3DZ_def]; split_ifs <;> [exact im_star_sphereHarmonic3D_zero _ ω; simp]

private lemma im_star_sphereHarmonic3DZ_neg_one (d : ℤ) (ω : Sphere2) :
    (star (sphereHarmonic3DZ d (-1) ω)).im = (1 / Real.sqrt 2) * realSphereHarmonicZ d (-1) ω := by
  rw [sphereHarmonic3DZ_def, realSphereHarmonicZ_def]
  split_ifs <;> [exact im_star_sphereHarmonic3D_neg_one _ ω; simp]

private lemma re_mul_star_sphereHarmonic3D_zero {ℓ : ℕ} {q : ℤ} (hq : |q| ≤ (ℓ : ℤ))
    (ω : Sphere2) : ((ω : Space3) 0) * (star (sphereHarmonic3D ℓ q ω)).re = (1 / 2 : ℝ) *
      (-recCoeffC ((ℓ : ℤ) - 1) (q - 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q - 1) ω)).re +
        recCoeffD ((ℓ : ℤ) + 1) (q - 1) * (star (sphereHarmonic3D (ℓ + 1) (q - 1) ω)).re +
        recCoeffE ((ℓ : ℤ) - 1) (q + 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q + 1) ω)).re -
        recCoeffF ((ℓ : ℤ) + 1) (q + 1) * (star (sphereHarmonic3D (ℓ + 1) (q + 1) ω)).re) := by
  have h := congrArg Complex.re (mul_star_sphereHarmonic3D_zero hq ω)
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im] at h; linarith

private lemma im_mul_star_sphereHarmonic3D_zero {ℓ : ℕ} {q : ℤ} (hq : |q| ≤ (ℓ : ℤ))
    (ω : Sphere2) : ((ω : Space3) 0) * (star (sphereHarmonic3D ℓ q ω)).im = (1 / 2 : ℝ) *
      (-recCoeffC ((ℓ : ℤ) - 1) (q - 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q - 1) ω)).im +
        recCoeffD ((ℓ : ℤ) + 1) (q - 1) * (star (sphereHarmonic3D (ℓ + 1) (q - 1) ω)).im +
        recCoeffE ((ℓ : ℤ) - 1) (q + 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q + 1) ω)).im -
        recCoeffF ((ℓ : ℤ) + 1) (q + 1) * (star (sphereHarmonic3D (ℓ + 1) (q + 1) ω)).im) := by
  have h := congrArg Complex.im (mul_star_sphereHarmonic3D_zero hq ω)
  simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im] at h; linarith

private lemma re_mul_star_sphereHarmonic3D_one {ℓ : ℕ} {q : ℤ} (hq : |q| ≤ (ℓ : ℤ))
    (ω : Sphere2) : ((ω : Space3) 1) * (star (sphereHarmonic3D ℓ q ω)).re = -(1 / 2 : ℝ) *
      (recCoeffC ((ℓ : ℤ) - 1) (q - 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q - 1) ω)).im -
        recCoeffD ((ℓ : ℤ) + 1) (q - 1) * (star (sphereHarmonic3D (ℓ + 1) (q - 1) ω)).im +
        recCoeffE ((ℓ : ℤ) - 1) (q + 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q + 1) ω)).im -
        recCoeffF ((ℓ : ℤ) + 1) (q + 1) * (star (sphereHarmonic3D (ℓ + 1) (q + 1) ω)).im) := by
  have h := congrArg Complex.re (mul_star_sphereHarmonic3D_one hq ω)
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im] at h; linarith

private lemma im_mul_star_sphereHarmonic3D_one {ℓ : ℕ} {q : ℤ} (hq : |q| ≤ (ℓ : ℤ))
    (ω : Sphere2) : ((ω : Space3) 1) * (star (sphereHarmonic3D ℓ q ω)).im = (1 / 2 : ℝ) *
      (recCoeffC ((ℓ : ℤ) - 1) (q - 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q - 1) ω)).re -
        recCoeffD ((ℓ : ℤ) + 1) (q - 1) * (star (sphereHarmonic3D (ℓ + 1) (q - 1) ω)).re +
        recCoeffE ((ℓ : ℤ) - 1) (q + 1) * (star (sphereHarmonic3DZ ((ℓ : ℤ) - 1) (q + 1) ω)).re -
        recCoeffF ((ℓ : ℤ) + 1) (q + 1) * (star (sphereHarmonic3D (ℓ + 1) (q + 1) ω)).re) := by
  have h := congrArg Complex.im (mul_star_sphereHarmonic3D_one hq ω)
  simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im] at h
  linarith

/-- Repaired third-coordinate real spherical harmonic recursion (`\label{eq:recursion_real}`,
row 3): $\Omega^{(2)} r_\ell^m = a_{\ell-1}^m r_{\ell-1}^m + b_{\ell+1}^m r_{\ell+1}^m$. -/
theorem mul_realSphereHarmonic_two {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    ((ω : Space3) 2) * realSphereHarmonic ℓ m ω =
      recCoeffA ((ℓ : ℤ) - 1) m * realSphereHarmonicZ ((ℓ : ℤ) - 1) m ω +
        recCoeffB ((ℓ : ℤ) + 1) m * realSphereHarmonic (ℓ + 1) m ω := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases lt_trichotomy 0 m with hpos | rfl | hneg
  · have hre := congrArg Complex.re (mul_star_sphereHarmonic3D_two hm ω)
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_star_sphereHarmonic3D_pos _ hpos,
      re_star_sphereHarmonic3DZ_pos _ hpos] at hre
    exact mul_left_cancel₀ (div_ne_zero (zpow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) h2)
      (by linear_combination hre)
  · simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_star_sphereHarmonic3D_zero, re_star_sphereHarmonic3DZ_zero] using
      congrArg Complex.re (mul_star_sphereHarmonic3D_two hm ω)
  · have him := congrArg Complex.im (mul_star_sphereHarmonic3D_two (m := -m) (by rwa [abs_neg]) ω)
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, im_star_sphereHarmonic3D_pos _ (neg_pos.mpr hneg),
      im_star_sphereHarmonic3DZ_pos _ (neg_pos.mpr hneg), neg_neg,
      recCoeffA_neg, recCoeffB_neg] at him
    exact mul_left_cancel₀ (one_div_ne_zero h2) (by linear_combination him)

/-- Repaired first-coordinate real spherical harmonic recursion (`\label{eq:recursion_real}`,
row 1): $\Omega^{(0)} r_\ell^m = \frac{\mathrm{sgn}(m)}{2}\big((1 - \delta_{m,-1})
(\tilde{c}_{\ell-1}^{|m|-1} r_{\ell-1}^{m^-} - \tilde{d}_{\ell+1}^{|m|-1} r_{\ell+1}^{m^-}) -
\tilde{e}_{\ell-1}^{|m|+1} r_{\ell-1}^{m^+} + \tilde{f}_{\ell+1}^{|m|+1}
r_{\ell+1}^{m^+}\big)$. -/
theorem mul_realSphereHarmonic_zero {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    ((ω : Space3) 0) * realSphereHarmonic ℓ m ω = (harmonicSgn m / 2) *
      ((if m = -1 then 0 else 1) * (tildeCoeffC ((ℓ : ℤ) - 1) (|m| - 1) *
          realSphereHarmonicZ ((ℓ : ℤ) - 1) (harmonicOrderMinus m) ω -
        tildeCoeffD ((ℓ : ℤ) + 1) (|m| - 1) *
          realSphereHarmonic (ℓ + 1) (harmonicOrderMinus m) ω) -
        tildeCoeffE ((ℓ : ℤ) - 1) (|m| + 1) *
          realSphereHarmonicZ ((ℓ : ℤ) - 1) (harmonicOrderPlus m) ω +
        tildeCoeffF ((ℓ : ℤ) + 1) (|m| + 1) *
          realSphereHarmonic (ℓ + 1) (harmonicOrderPlus m) ω) := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have him := im_mul_star_sphereHarmonic3D_zero (ℓ := ℓ) (q := -m) (by rwa [abs_neg]) ω
    rw [im_star_sphereHarmonic3D_pos _ (by omega), neg_neg] at him
    simp only [harmonicSgn_apply, harmonicOrderMinus_apply, harmonicOrderPlus_apply,
      not_le.mpr hneg, ↓reduceIte, abs_of_neg hneg]
    by_cases hm1 : m = -1
    · subst hm1
      simp only [↓reduceIte, zero_mul, zero_sub, Int.reduceNeg, sub_self, Int.reduceAdd,
        im_star_sphereHarmonic3DZ_zero, im_star_sphereHarmonic3D_zero, mul_zero, add_zero,
        im_star_sphereHarmonic3DZ_pos _ (by omega : (0 : ℤ) < 2),
        im_star_sphereHarmonic3D_pos _ (by omega : (0 : ℤ) < 2), tildeCoeffE_apply,
        tildeCoeffF_apply, show ¬((2 : ℤ) < 1) by omega, show (2 : ℤ) ≠ 1 by omega] at him ⊢
      field_simp [h2] at him; linarith
    · have hk2 : 0 < -m - 1 := by omega
      simp only [hm1, ↓reduceIte, one_mul, im_star_sphereHarmonic3DZ_pos _ hk2,
        im_star_sphereHarmonic3D_pos _ hk2,
        im_star_sphereHarmonic3DZ_pos _ (by omega : 0 < -m + 1),
        im_star_sphereHarmonic3D_pos _ (by omega : 0 < -m + 1),
        show -(-m - 1) = m + 1 by omega, show -(-m + 1) = m - 1 by omega, tildeCoeffC_apply,
        tildeCoeffD_apply, tildeCoeffE_apply, tildeCoeffF_apply, show ¬(-m - 1 < 0) by omega,
        show -m - 1 ≠ 0 by omega, show ¬(-m + 1 < 1) by omega, show -m + 1 ≠ 1 by omega] at him ⊢
      field_simp [h2] at him; linarith
  · have hre := re_mul_star_sphereHarmonic3D_zero hm ω
    simp only [zero_sub, zero_add, re_star_sphereHarmonic3D_zero,
      re_star_sphereHarmonic3DZ_neg_one, re_star_sphereHarmonic3D_neg_one,
      re_star_sphereHarmonic3DZ_pos _ (by omega : (0 : ℤ) < 1),
      re_star_sphereHarmonic3D_pos _ (by omega : (0 : ℤ) < 1),
      zpow_one, recCoeffC_neg, recCoeffD_neg] at hre
    simp only [harmonicSgn_apply, harmonicOrderMinus_apply, harmonicOrderPlus_apply,
      le_refl, ↓reduceIte, show (0 : ℤ) ≠ -1 by omega, one_mul, abs_zero, zero_sub, zero_add,
      tildeCoeffC_apply, tildeCoeffD_apply, tildeCoeffE_apply, tildeCoeffF_apply,
      show (-1 : ℤ) < 0 by omega, show ¬((1 : ℤ) < 1) by omega, zero_mul, sub_zero]
    field_simp [h2] at hre
    linear_combination (Real.sqrt 2 / 4) * hre -
      (((ω : Space3) 0) * realSphereHarmonic ℓ 0 ω / 2) * hsq2
  · have hre := re_mul_star_sphereHarmonic3D_zero hm ω
    rw [re_star_sphereHarmonic3D_pos _ hpos] at hre
    simp only [harmonicSgn_apply, harmonicOrderMinus_apply, harmonicOrderPlus_apply,
      hpos.le, ↓reduceIte, show m ≠ -1 by omega, one_mul, abs_of_nonneg hpos.le]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [sub_self, Int.reduceAdd, zpow_one, zpow_two, re_star_sphereHarmonic3DZ_zero,
        re_star_sphereHarmonic3D_zero, re_star_sphereHarmonic3DZ_pos _ (by omega : (0 : ℤ) < 2),
        re_star_sphereHarmonic3D_pos _ (by omega : (0 : ℤ) < 2), tildeCoeffC_apply,
        tildeCoeffD_apply, tildeCoeffE_apply, tildeCoeffF_apply, lt_irrefl, ↓reduceIte,
        show ¬((2 : ℤ) < 1) by omega, show (2 : ℤ) ≠ 1 by omega] at hre ⊢
      field_simp [h2] at hre; linarith
    · have hk2 : 0 < m - 1 := by omega
      simp only [re_star_sphereHarmonic3DZ_pos _ hk2, re_star_sphereHarmonic3D_pos _ hk2,
        re_star_sphereHarmonic3DZ_pos _ (by omega : 0 < m + 1),
        re_star_sphereHarmonic3D_pos _ (by omega : 0 < m + 1), neg_one_zpow_sub_one,
        neg_one_zpow_add_one, tildeCoeffC_apply, tildeCoeffD_apply, tildeCoeffE_apply,
        tildeCoeffF_apply, show ¬(m - 1 < 0) by omega, show m - 1 ≠ 0 by omega,
        show ¬(m + 1 < 1) by omega, show m + 1 ≠ 1 by omega, ↓reduceIte] at hre ⊢
      exact mul_left_cancel₀ (div_ne_zero (zpow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) h2)
        (by linear_combination hre)

/-- Repaired second-coordinate real spherical harmonic recursion (`\label{eq:recursion_real}`,
row 2): $\Omega^{(1)} r_\ell^m = \frac{(-1)^m}{2}\big((1 - \delta_{m,1})
(-\tilde{c}_{\ell-1}^{|m|-1} r_{\ell-1}^{-m^-} + \tilde{d}_{\ell+1}^{|m|-1} r_{\ell+1}^{-m^-}) -
\tilde{e}_{\ell-1}^{|m|+1} r_{\ell-1}^{-m^+} + \tilde{f}_{\ell+1}^{|m|+1}
r_{\ell+1}^{-m^+}\big)$. -/
theorem mul_realSphereHarmonic_one {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    ((ω : Space3) 1) * realSphereHarmonic ℓ m ω = ((-1 : ℝ) ^ m / 2) *
      ((if m = 1 then 0 else 1) * (-tildeCoeffC ((ℓ : ℤ) - 1) (|m| - 1) *
          realSphereHarmonicZ ((ℓ : ℤ) - 1) (-harmonicOrderMinus m) ω +
        tildeCoeffD ((ℓ : ℤ) + 1) (|m| - 1) *
          realSphereHarmonic (ℓ + 1) (-harmonicOrderMinus m) ω) -
        tildeCoeffE ((ℓ : ℤ) - 1) (|m| + 1) *
          realSphereHarmonicZ ((ℓ : ℤ) - 1) (-harmonicOrderPlus m) ω +
        tildeCoeffF ((ℓ : ℤ) + 1) (|m| + 1) *
          realSphereHarmonic (ℓ + 1) (-harmonicOrderPlus m) ω) := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have him := im_mul_star_sphereHarmonic3D_one (ℓ := ℓ) (q := -m) (by rwa [abs_neg]) ω
    rw [im_star_sphereHarmonic3D_pos _ (by omega), neg_neg] at him
    simp only [harmonicOrderMinus_apply, harmonicOrderPlus_apply, not_le.mpr hneg, ↓reduceIte,
      show m ≠ 1 by omega, one_mul, abs_of_neg hneg, show -(m + 1) = -m - 1 by omega,
      show -(m - 1) = -m + 1 by omega]
    by_cases hm1 : m = -1
    · subst hm1
      simp only [Int.reduceNeg, sub_self, Int.reduceAdd, zpow_neg, zpow_one, inv_neg, inv_one,
        neg_neg, re_star_sphereHarmonic3DZ_zero, re_star_sphereHarmonic3D_zero,
        re_star_sphereHarmonic3DZ_pos _ (by omega : (0 : ℤ) < 2),
        re_star_sphereHarmonic3D_pos _ (by omega : (0 : ℤ) < 2), zpow_two, tildeCoeffC_apply,
        tildeCoeffD_apply, tildeCoeffE_apply, tildeCoeffF_apply, lt_irrefl, ↓reduceIte,
        show ¬((2 : ℤ) < 1) by omega, show (2 : ℤ) ≠ 1 by omega] at him ⊢
      field_simp [h2] at him; linarith
    · have hk2 : 0 < -m - 1 := by omega
      have hpow_neg : (-1 : ℝ) ^ (-m) = (-1 : ℝ) ^ m := by
        rw [zpow_neg]; exact inv_eq_of_mul_eq_one_right (neg_one_zpow_sq_real m)
      simp only [re_star_sphereHarmonic3DZ_pos _ hk2, re_star_sphereHarmonic3D_pos _ hk2,
        re_star_sphereHarmonic3DZ_pos _ (by omega : 0 < -m + 1),
        re_star_sphereHarmonic3D_pos _ (by omega : 0 < -m + 1), neg_one_zpow_sub_one,
        neg_one_zpow_add_one, hpow_neg, tildeCoeffC_apply, tildeCoeffD_apply, tildeCoeffE_apply,
        tildeCoeffF_apply, show ¬(-m - 1 < 0) by omega, show -m - 1 ≠ 0 by omega,
        show ¬(-m + 1 < 1) by omega, show -m + 1 ≠ 1 by omega, ↓reduceIte] at him ⊢
      field_simp [h2] at him; linarith
  · have hre := re_mul_star_sphereHarmonic3D_one hm ω
    simp only [zero_sub, zero_add, re_star_sphereHarmonic3D_zero,
      im_star_sphereHarmonic3DZ_neg_one, im_star_sphereHarmonic3D_neg_one,
      im_star_sphereHarmonic3DZ_pos _ (by omega : (0 : ℤ) < 1),
      im_star_sphereHarmonic3D_pos _ (by omega : (0 : ℤ) < 1), recCoeffC_neg, recCoeffD_neg] at hre
    simp only [harmonicOrderMinus_apply, harmonicOrderPlus_apply, le_refl, ↓reduceIte,
      show (0 : ℤ) ≠ 1 by omega, one_mul, abs_zero, zero_sub, zero_add, zpow_zero,
      tildeCoeffC_apply, tildeCoeffD_apply, tildeCoeffE_apply, tildeCoeffF_apply,
      show (-1 : ℤ) < 0 by omega, show ¬((1 : ℤ) < 1) by omega, zero_mul, neg_zero, add_zero]
    field_simp [h2] at hre
    linear_combination (Real.sqrt 2 / 4) * hre -
      (((ω : Space3) 1) * realSphereHarmonic ℓ 0 ω / 2) * hsq2
  · have hre := re_mul_star_sphereHarmonic3D_one hm ω
    rw [re_star_sphereHarmonic3D_pos _ hpos] at hre
    simp only [harmonicOrderMinus_apply, harmonicOrderPlus_apply, hpos.le, ↓reduceIte,
      abs_of_nonneg hpos.le]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [↓reduceIte, zero_mul, zero_sub, sub_self, Int.reduceAdd, zpow_one,
        im_star_sphereHarmonic3DZ_zero, im_star_sphereHarmonic3D_zero, mul_zero, zero_sub,
        im_star_sphereHarmonic3DZ_pos _ (by omega : (0 : ℤ) < 2),
        im_star_sphereHarmonic3D_pos _ (by omega : (0 : ℤ) < 2), tildeCoeffE_apply,
        tildeCoeffF_apply, show ¬((2 : ℤ) < 1) by omega, show (2 : ℤ) ≠ 1 by omega] at hre ⊢
      field_simp [h2] at hre; linarith
    · have hk2 : 0 < m - 1 := by omega
      simp only [hm1, ↓reduceIte, one_mul, im_star_sphereHarmonic3DZ_pos _ hk2,
        im_star_sphereHarmonic3D_pos _ hk2, im_star_sphereHarmonic3DZ_pos _ (by omega : 0 < m + 1),
        im_star_sphereHarmonic3D_pos _ (by omega : 0 < m + 1), tildeCoeffC_apply,
        tildeCoeffD_apply, tildeCoeffE_apply, tildeCoeffF_apply, show ¬(m - 1 < 0) by omega,
        show m - 1 ≠ 0 by omega, show ¬(m + 1 < 1) by omega, show m + 1 ≠ 1 by omega] at hre ⊢
      have hpow := neg_one_zpow_sq_real m
      field_simp [h2] at hre
      linear_combination (1 / 2 : ℝ) * (-1 : ℝ) ^ m * hre -
        (((ω : Space3) 1) * realSphereHarmonic ℓ m ω) * hpow

/-! ### Section 2.2: Three-dimensional flux matrix symmetry and banded sparsity -/

/-- Each directional flux matrix $\mathbf{A}^{(k)}$ is symmetric (`NN_FPN.tex` Section 2.2,
line 276). -/
theorem fluxMatrix_transpose (N : ℕ) (k : Fin 3) : (fluxMatrix N k)ᵀ = fluxMatrix N k := by
  ext i j; simp only [Matrix.transpose_apply, fluxMatrix_apply]; congr 1; ext ω; ring

/-- Each directional flux matrix $\mathbf{A}^{(k)}$ is real Hermitian (`NN_FPN.tex` Section 2.2,
line 276). -/
theorem isHermitian_fluxMatrix (N : ℕ) (k : Fin 3) : (fluxMatrix N k).IsHermitian := by
  simpa [Matrix.IsHermitian] using fluxMatrix_transpose N k

private lemma continuous_realSphereHarmonicZ (d m : ℤ) :
    Continuous (fun ω : Sphere2 ↦ realSphereHarmonicZ d m ω) := by
  unfold realSphereHarmonicZ; split_ifs <;> fun_prop

private lemma integral_realSphereHarmonicZ_mul_of_ne_deg {d : ℤ} {ℓ₂ : ℕ} (hd : d ≠ (ℓ₂ : ℤ))
    (m₁ : ℤ) {m₂ : ℤ} (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    (∫ ω : Sphere2, realSphereHarmonicZ d m₁ ω * realSphereHarmonic ℓ₂ m₂ ω
        ∂sphereSurfaceMeasure) = 0 := by
  by_cases hd0 : 0 ≤ d
  · have hfun : (fun ω : Sphere2 ↦ realSphereHarmonicZ d m₁ ω * realSphereHarmonic ℓ₂ m₂ ω) =
        fun ω ↦ realSphereHarmonic d.toNat m₁ ω * realSphereHarmonic ℓ₂ m₂ ω := by
      ext ω; simp [realSphereHarmonicZ_def, hd0]
    rw [hfun]
    by_cases hm₁ : |m₁| ≤ (d.toNat : ℤ)
    · rw [integral_realSphereHarmonic_mul hm₁ hm₂,
        ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext_iff.mp h).1 (by omega)]
    · rw [realSphereHarmonic_eq_zero_of_abs_gt (not_le.mp hm₁)]; simp
  · have hfun : (fun ω : Sphere2 ↦ realSphereHarmonicZ d m₁ ω * realSphereHarmonic ℓ₂ m₂ ω) =
        fun _ ↦ 0 := by ext ω; simp [realSphereHarmonicZ_def, hd0]
    rw [hfun, integral_zero]

private lemma integrable_const_mul_realSphereHarmonicZ_mul (c : ℝ) (d m₁ : ℤ) (ℓ₂ : ℕ) (m₂ : ℤ) :
    Integrable (fun ω : Sphere2 ↦
      c * (realSphereHarmonicZ d m₁ ω * realSphereHarmonic ℓ₂ m₂ ω)) sphereSurfaceMeasure :=
  (continuous_const.mul ((continuous_realSphereHarmonicZ d m₁).mul
    (realSphereHarmonic ℓ₂ m₂).continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma angularIntegral_lincomb_pred_succ_eq_zero
    {ℓ₁ ℓ₂ : ℕ} (hpred : ((ℓ₁ : ℤ) - 1) ≠ (ℓ₂ : ℤ)) (hsucc : ℓ₁ + 1 ≠ ℓ₂)
    {m₂ : ℤ} (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) (c₁ c₂ c₃ c₄ : ℝ) (q₁ q₂ q₃ q₄ : ℤ) {φ : Sphere2 → ℝ}
    (hφ : ∀ ω : Sphere2, φ ω = c₁ * realSphereHarmonicZ ((ℓ₁ : ℤ) - 1) q₁ ω +
      c₂ * realSphereHarmonic (ℓ₁ + 1) q₂ ω + c₃ * realSphereHarmonicZ ((ℓ₁ : ℤ) - 1) q₃ ω +
      c₄ * realSphereHarmonic (ℓ₁ + 1) q₄ ω) :
    angularIntegral (fun ω ↦ φ ω * realSphereHarmonic ℓ₂ m₂ ω) = 0 := by
  let f₁ : Sphere2 → ℝ := fun ω ↦
    c₁ * (realSphereHarmonicZ ((ℓ₁ : ℤ) - 1) q₁ ω * realSphereHarmonic ℓ₂ m₂ ω)
  let f₂ : Sphere2 → ℝ := fun ω ↦
    c₂ * (realSphereHarmonicZ ((ℓ₁ + 1 : ℕ) : ℤ) q₂ ω * realSphereHarmonic ℓ₂ m₂ ω)
  let f₃ : Sphere2 → ℝ := fun ω ↦
    c₃ * (realSphereHarmonicZ ((ℓ₁ : ℤ) - 1) q₃ ω * realSphereHarmonic ℓ₂ m₂ ω)
  let f₄ : Sphere2 → ℝ := fun ω ↦
    c₄ * (realSphereHarmonicZ ((ℓ₁ + 1 : ℕ) : ℤ) q₄ ω * realSphereHarmonic ℓ₂ m₂ ω)
  have hf₁ := integrable_const_mul_realSphereHarmonicZ_mul c₁ ((ℓ₁ : ℤ) - 1) q₁ ℓ₂ m₂
  have hf₂ := integrable_const_mul_realSphereHarmonicZ_mul c₂ ((ℓ₁ + 1 : ℕ) : ℤ) q₂ ℓ₂ m₂
  have hf₃ := integrable_const_mul_realSphereHarmonicZ_mul c₃ ((ℓ₁ : ℤ) - 1) q₃ ℓ₂ m₂
  have hf₄ := integrable_const_mul_realSphereHarmonicZ_mul c₄ ((ℓ₁ + 1 : ℕ) : ℤ) q₄ ℓ₂ m₂
  have hfun : (fun ω : Sphere2 ↦ φ ω * realSphereHarmonic ℓ₂ m₂ ω) =
      fun ω ↦ (f₁ ω + f₂ ω) + (f₃ ω + f₄ ω) := by
    ext ω; simp only [f₁, f₂, f₃, f₄, realSphereHarmonicZ_natCast, hφ ω]; ring
  have hsuccZ : ((ℓ₁ + 1 : ℕ) : ℤ) ≠ (ℓ₂ : ℤ) := by exact_mod_cast hsucc
  have hf₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) sphereSurfaceMeasure := hf₁.add hf₂
  have hf₃₄ : Integrable (fun ω ↦ f₃ ω + f₄ ω) sphereSurfaceMeasure := hf₃.add hf₄
  rw [angularIntegral_def, hfun, integral_add hf₁₂ hf₃₄, integral_add hf₁ hf₂, integral_add hf₃ hf₄]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_realSphereHarmonicZ_mul_of_ne_deg hpred q₁ hm₂,
    integral_realSphereHarmonicZ_mul_of_ne_deg hsuccZ q₂ hm₂,
    integral_realSphereHarmonicZ_mul_of_ne_deg hpred q₃ hm₂,
    integral_realSphereHarmonicZ_mul_of_ne_deg hsuccZ q₄ hm₂]
  ring

/-- $|\ell - \ell'| = 1$ banded sparsity of the 3D flux matrices $\mathbf{A}^{(k)}$:
whenever $|\ell - \ell'| \ne 1$, the entry $\mathbf{A}_{(\ell, m), (\ell', m')}^{(k)}$ vanishes
identically (`NN_FPN.tex` Section 2.2, line 276, and Appendix A, line 1700). -/
theorem fluxMatrix_eq_zero_of_deg_diff_ne_one (N : ℕ) (k : Fin 3) {i j : HarmonicIndex N}
    (h : |(i.1.1 : ℤ) - (j.1.1 : ℤ)| ≠ 1) :
    fluxMatrix N k i j = 0 := by
  have hm₁ : |i.2.1| ≤ (i.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp i.2.2)
  have hm₂ : |j.2.1| ≤ (j.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp j.2.2)
  have hpred : ((i.1.1 : ℤ) - 1) ≠ (j.1.1 : ℤ) := by
    intro heq; apply h; rw [show (i.1.1 : ℤ) - (j.1.1 : ℤ) = 1 by omega]; norm_num
  have hsucc : i.1.1 + 1 ≠ j.1.1 := by
    intro heq; apply h; rw [show (i.1.1 : ℤ) - (j.1.1 : ℤ) = -1 by omega]; norm_num
  rw [fluxMatrix_apply]
  simp_rw [harmonicVec_apply]
  match k with
  | 0 =>
      refine angularIntegral_lincomb_pred_succ_eq_zero hpred hsucc hm₂
        ((harmonicSgn i.2.1 / 2) * (if i.2.1 = -1 then 0 else 1) *
          tildeCoeffC ((i.1.1 : ℤ) - 1) (|i.2.1| - 1))
        (-(harmonicSgn i.2.1 / 2) * (if i.2.1 = -1 then 0 else 1) *
          tildeCoeffD ((i.1.1 : ℤ) + 1) (|i.2.1| - 1))
        (-(harmonicSgn i.2.1 / 2) * tildeCoeffE ((i.1.1 : ℤ) - 1) (|i.2.1| + 1))
        ((harmonicSgn i.2.1 / 2) * tildeCoeffF ((i.1.1 : ℤ) + 1) (|i.2.1| + 1))
        (harmonicOrderMinus i.2.1) (harmonicOrderMinus i.2.1)
        (harmonicOrderPlus i.2.1) (harmonicOrderPlus i.2.1) fun ω ↦ ?_
      rw [mul_realSphereHarmonic_zero hm₁ ω]; ring
  | 1 =>
      refine angularIntegral_lincomb_pred_succ_eq_zero hpred hsucc hm₂
        (-(((-1 : ℝ) ^ i.2.1 / 2) * (if i.2.1 = 1 then 0 else 1) *
          tildeCoeffC ((i.1.1 : ℤ) - 1) (|i.2.1| - 1)))
        (((-1 : ℝ) ^ i.2.1 / 2) * (if i.2.1 = 1 then 0 else 1) *
          tildeCoeffD ((i.1.1 : ℤ) + 1) (|i.2.1| - 1))
        (-(((-1 : ℝ) ^ i.2.1 / 2) * tildeCoeffE ((i.1.1 : ℤ) - 1) (|i.2.1| + 1)))
        (((-1 : ℝ) ^ i.2.1 / 2) * tildeCoeffF ((i.1.1 : ℤ) + 1) (|i.2.1| + 1))
        (-harmonicOrderMinus i.2.1) (-harmonicOrderMinus i.2.1)
        (-harmonicOrderPlus i.2.1) (-harmonicOrderPlus i.2.1) fun ω ↦ ?_
      rw [mul_realSphereHarmonic_one hm₁ ω]; ring
  | 2 =>
      refine angularIntegral_lincomb_pred_succ_eq_zero hpred hsucc hm₂
        (recCoeffA ((i.1.1 : ℤ) - 1) i.2.1) (recCoeffB ((i.1.1 : ℤ) + 1) i.2.1) 0 0
        i.2.1 i.2.1 0 0 fun ω ↦ ?_
      rw [mul_realSphereHarmonic_two hm₁ ω]; ring

end Papers.arxiv_2510_05452
