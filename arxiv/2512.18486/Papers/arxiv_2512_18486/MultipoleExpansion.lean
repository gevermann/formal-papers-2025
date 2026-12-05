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

public import Papers.arxiv_2512_18486.MultipoleCurlCalculus
public import Papers.arxiv_2512_18486.ConventionalUniqueness

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.HankelNonvanishing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Outgoing Multipole Expansions and Maxwell Equations Verification

Formalizes the Jackson curl form `(eq:E-Jackson)`--`(eq:H-Jackson)` and expanded
$(\mathbf{Y}_{lm}, \mathbf{Z}_{lm}, \mathbf{X}_{lm})$ form `(eq:E-expanded)`--`(eq:H-expanded)`
of outgoing electromagnetic multipole modes and finite multipole expansions of `arXiv:2512.18486v1`
Section 3, proves their exact equivalence on $\mathbb{R}^3 \setminus \{0\}$, and verifies that
every finite outgoing multipole sum solves the homogeneous lossless time-harmonic Maxwell
equations away from the origin.

## Main declarations

* Single-mode and finite-sum outgoing multipole fields:
  `Papers.arxiv_2512_18486.jacksonElectricMode`,
  `Papers.arxiv_2512_18486.jacksonMagneticFieldMode`,
  `Papers.arxiv_2512_18486.expandedElectricMode`,
  `Papers.arxiv_2512_18486.expandedMagneticFieldMode`,
  `Papers.arxiv_2512_18486.multipoleElectricSum`,
  `Papers.arxiv_2512_18486.multipoleMagneticSum`.
* Representation equivalence, smoothness, and magnetic induction bridges:
  `Papers.arxiv_2512_18486.jacksonElectricMode_eq_expandedElectricMode`,
  `Papers.arxiv_2512_18486.jacksonMagneticFieldMode_eq_expandedMagneticFieldMode`,
  `Papers.arxiv_2512_18486.jacksonElectricSum_eq_multipoleElectricSum`,
  `Papers.arxiv_2512_18486.jacksonMagneticSum_eq_multipoleMagneticSum`,
  `Papers.arxiv_2512_18486.contDiffAt_multipoleElectricSum`,
  `Papers.arxiv_2512_18486.contDiffAt_multipoleMagneticSum`,
  `Papers.arxiv_2512_18486.magneticInductionOf_jacksonMagneticFieldMode`,
  `Papers.arxiv_2512_18486.magneticInductionOf_expandedMagneticFieldMode`.
* Curl relations and Maxwell equations verification:
  `Papers.arxiv_2512_18486.curl3DC_jacksonElectricMode`,
  `Papers.arxiv_2512_18486.curl3DC_jacksonMagneticFieldMode`,
  `Papers.arxiv_2512_18486.curl3DC_multipoleElectricSum`,
  `Papers.arxiv_2512_18486.curl3DC_multipoleMagneticSum`,
  `Papers.arxiv_2512_18486.satisfiesMaxwellEquations_multipoleSum`,
  `Papers.arxiv_2512_18486.satisfiesMaxwellEquations_multipoleSum_medium`,
  `Papers.arxiv_2512_18486.satisfiesMaxwellEquations_multipoleSum_freeSpace`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
`\label{sec:multipole}` (lines 145--190):
* `\label{eq:E-Jackson}`, `\label{eq:H-Jackson}` (lines 150--158): `jacksonElectricMode`,
  `jacksonMagneticFieldMode`, `magneticInductionOf_jacksonMagneticFieldMode`.
* `\label{eq:E-expanded}`, `\label{eq:H-expanded}` (lines 169--190): `expandedElectricMode`,
  `expandedMagneticFieldMode`, `jacksonElectricMode_eq_expandedElectricMode`,
  `jacksonMagneticFieldMode_eq_expandedMagneticFieldMode`, `satisfiesMaxwellEquations_multipoleSum`.

## Formalization Notes

None (in this file; see `PaperVectorHarmonics` for the `(eq:Xlm)` sign discrepancy).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter Metric Set
open scoped ContDiff Matrix Real Topology

/-! ### Jackson and Expanded Outgoing Multipole Representations -/

/-- Single-mode outgoing electric field in Jackson's curl representation, Eq. `(eq:E-Jackson)`:
$E_{lm} = Z_0 \left(\frac{i}{k} a_E(l,m) \nabla \times (h_l^{(1)}(kr)\mathbf{X}_{lm}) +
a_M(l,m) h_l^{(1)}(kr) \mathbf{X}_{lm}\right)$. -/
def jacksonElectricMode (Z₀ k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) : Vec3C :=
  Z₀ • ((Complex.I / k * aE) •
      curl3DC (fun y ↦
        Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y) x +
    aM • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) • paperVectorHarmonicX l m x))

lemma jacksonElectricMode_def (Z₀ k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    jacksonElectricMode Z₀ k l m aE aM x =
      Z₀ • ((Complex.I / k * aE) •
          curl3DC (fun y ↦ Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) •
            paperVectorHarmonicX l m y) x +
        aM • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) •
          paperVectorHarmonicX l m x)) := by rfl

@[simp] lemma jacksonElectricMode_apply (Z₀ k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    jacksonElectricMode Z₀ k l m aE aM x =
      Z₀ • ((Complex.I / k * aE) •
          curl3DC (fun y ↦ Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) •
            paperVectorHarmonicX l m y) x +
        aM • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) •
          paperVectorHarmonicX l m x)) := by rfl

/-- Single-mode outgoing magnetic field $H_{lm}$ in Jackson's curl representation, Eq.
`(eq:H-Jackson)` (with $\mathbf{B}_{lm} = \mu_0 H_{lm}$):
$H_{lm} = a_E(l,m) h_l^{(1)}(kr)\mathbf{X}_{lm} -
\frac{i}{k} a_M(l,m) \nabla \times (h_l^{(1)}(kr)\mathbf{X}_{lm})$. -/
def jacksonMagneticFieldMode (k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) : Vec3C :=
  aE • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) • paperVectorHarmonicX l m x) -
    (Complex.I / k * aM) •
      curl3DC (fun y ↦
        Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y) x

lemma jacksonMagneticFieldMode_def (k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    jacksonMagneticFieldMode k l m aE aM x =
      aE • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) • paperVectorHarmonicX l m x) -
        (Complex.I / k * aM) •
          curl3DC (fun y ↦ Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) •
            paperVectorHarmonicX l m y) x := by rfl

@[simp] lemma jacksonMagneticFieldMode_apply (k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    jacksonMagneticFieldMode k l m aE aM x =
      aE • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) • paperVectorHarmonicX l m x) -
        (Complex.I / k * aM) •
          curl3DC (fun y ↦ Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) •
            paperVectorHarmonicX l m y) x := by rfl

/-- Single-mode outgoing electric field in the longitudinal-transverse $(\mathbf{Y}_{lm},
\mathbf{Z}_{lm}, \mathbf{X}_{lm})$ expansion of Eq. `(eq:E-expanded)`. -/
def expandedElectricMode (Z₀ k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) : Vec3C :=
  let r : ℝ := euclidNormR x
  let kr : ℂ := k * (r : ℂ)
  Z₀ • ((aE * (1 / kr * (degreeFactor l : ℂ) * Complex.sphericalHankel1 l kr)) •
      paperVectorHarmonicY l m x +
    (aE * (Complex.I / kr *
      deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) r)) •
      paperVectorHarmonicZ l m x +
    (aM * Complex.sphericalHankel1 l kr) • paperVectorHarmonicX l m x)

lemma expandedElectricMode_def (Z₀ k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    expandedElectricMode Z₀ k l m aE aM x =
      Z₀ • ((aE * (1 / (k * (euclidNormR x : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)))) • paperVectorHarmonicY l m x +
        (aE * (Complex.I / (k * (euclidNormR x : ℂ)) *
          deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) (euclidNormR x))) •
          paperVectorHarmonicZ l m x +
        (aM * Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) •
          paperVectorHarmonicX l m x) := by rfl

@[simp] lemma expandedElectricMode_apply (Z₀ k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    expandedElectricMode Z₀ k l m aE aM x =
      Z₀ • ((aE * (1 / (k * (euclidNormR x : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)))) • paperVectorHarmonicY l m x +
        (aE * (Complex.I / (k * (euclidNormR x : ℂ)) *
          deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) (euclidNormR x))) •
          paperVectorHarmonicZ l m x +
        (aM * Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) •
          paperVectorHarmonicX l m x) := by rfl

/-- Single-mode outgoing magnetic field $H_{lm}$ in the longitudinal-transverse
$(\mathbf{Y}_{lm}, \mathbf{X}_{lm}, \mathbf{Z}_{lm})$ expansion of Eq. `(eq:H-expanded)` (with
$\mathbf{B}_{lm} = \mu_0 H_{lm}$). -/
def expandedMagneticFieldMode (k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) : Vec3C :=
  let r : ℝ := euclidNormR x
  let kr : ℂ := k * (r : ℂ)
  (aM * (-1 / kr * (degreeFactor l : ℂ) * Complex.sphericalHankel1 l kr)) •
      paperVectorHarmonicY l m x +
    (aE * Complex.sphericalHankel1 l kr) • paperVectorHarmonicX l m x -
    (aM * (Complex.I / kr *
      deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) r)) •
      paperVectorHarmonicZ l m x

lemma expandedMagneticFieldMode_def (k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    expandedMagneticFieldMode k l m aE aM x =
      (aM * (-1 / (k * (euclidNormR x : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)))) • paperVectorHarmonicY l m x +
        (aE * Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) •
          paperVectorHarmonicX l m x -
        (aM * (Complex.I / (k * (euclidNormR x : ℂ)) *
          deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) (euclidNormR x))) •
          paperVectorHarmonicZ l m x := by rfl

@[simp] lemma expandedMagneticFieldMode_apply (k : ℂ) (l : ℕ) (m : ℤ) (aE aM : ℂ) (x : Vec3R) :
    expandedMagneticFieldMode k l m aE aM x =
      (aM * (-1 / (k * (euclidNormR x : ℂ)) * (degreeFactor l : ℂ) *
          Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)))) • paperVectorHarmonicY l m x +
        (aE * Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) •
          paperVectorHarmonicX l m x -
        (aM * (Complex.I / (k * (euclidNormR x : ℂ)) *
          deriv (fun s : ℝ ↦ (s : ℂ) * Complex.sphericalHankel1 l (k * (s : ℂ))) (euclidNormR x))) •
          paperVectorHarmonicZ l m x := by rfl

/-- Rewriting `expandedElectricMode` using `Complex.riccatiHankel1` away from the origin. -/
theorem expandedElectricMode_eq_riccati (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0) (l : ℕ) (m : ℤ)
    (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    expandedElectricMode Z₀ k l m aE aM x =
      let kr := k * (euclidNormR x : ℂ)
      Z₀ • ((aE * (1 / kr * (degreeFactor l : ℂ) * Complex.sphericalHankel1 l kr)) •
          paperVectorHarmonicY l m x +
        (aE * (Complex.I / kr * Complex.riccatiHankel1 l kr)) • paperVectorHarmonicZ l m x +
        (aM * Complex.sphericalHankel1 l kr) • paperVectorHarmonicX l m x) := by
  rw [expandedElectricMode_apply,
    Complex.deriv_mul_sphericalHankel1_scale l hk (euclidNormR_pos hx).ne']

/-- Rewriting `expandedMagneticFieldMode` using `Complex.riccatiHankel1` away from the origin. -/
theorem expandedMagneticFieldMode_eq_riccati {k : ℂ} (hk : k ≠ 0) (l : ℕ) (m : ℤ) (aE aM : ℂ)
    {x : Vec3R} (hx : x ≠ 0) :
    expandedMagneticFieldMode k l m aE aM x =
      let kr := k * (euclidNormR x : ℂ)
      (aM * (-1 / kr * (degreeFactor l : ℂ) * Complex.sphericalHankel1 l kr)) •
          paperVectorHarmonicY l m x +
        (aE * Complex.sphericalHankel1 l kr) • paperVectorHarmonicX l m x -
        (aM * (Complex.I / kr * Complex.riccatiHankel1 l kr)) • paperVectorHarmonicZ l m x := by
  rw [expandedMagneticFieldMode_apply,
    Complex.deriv_mul_sphericalHankel1_scale l hk (euclidNormR_pos hx).ne']

/-- Exact equivalence between Eqs. `(eq:E-Jackson)` and `(eq:E-expanded)` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem jacksonElectricMode_eq_expandedElectricMode (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0) {l : ℕ} {m : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    jacksonElectricMode Z₀ k l m aE aM x = expandedElectricMode Z₀ k l m aE aM x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  rw [jacksonElectricMode_apply, expandedElectricMode_eq_riccati Z₀ hk l m aE aM hx,
    curl3DC_sphericalHankel1_paperVectorHarmonicX hl hm hk hx,
    smul_sub, smul_smul, smul_smul, smul_smul]
  congr 1
  have h1 : Complex.I / k * aE *
      ((euclidNormR x : ℂ)⁻¹ * Complex.riccatiHankel1 l (k * (euclidNormR x : ℂ))) =
      aE * (Complex.I / (k * (euclidNormR x : ℂ)) *
        Complex.riccatiHankel1 l (k * (euclidNormR x : ℂ))) := by field_simp [hk, hrC]
  have h2 : -(Complex.I / k * aE *
      (Complex.I * (degreeFactor l : ℂ) / (euclidNormR x : ℂ) *
        Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)))) =
      aE * (1 / (k * (euclidNormR x : ℂ)) * (degreeFactor l : ℂ) *
        Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) := by
    field_simp [hk, hrC]; linear_combination (-aE * (degreeFactor l : ℂ) *
      Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) * Complex.I_sq
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h1 * paperVectorHarmonicZ l m x i + h2 * paperVectorHarmonicY l m x i

/-- Exact equivalence between Eqs. `(eq:H-Jackson)` and `(eq:H-expanded)` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem jacksonMagneticFieldMode_eq_expandedMagneticFieldMode {k : ℂ} (hk : k ≠ 0) {l : ℕ}
    {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    jacksonMagneticFieldMode k l m aE aM x = expandedMagneticFieldMode k l m aE aM x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  rw [jacksonMagneticFieldMode_apply, expandedMagneticFieldMode_eq_riccati hk l m aE aM hx,
    curl3DC_sphericalHankel1_paperVectorHarmonicX hl hm hk hx,
    smul_sub, smul_smul, smul_smul, smul_smul]
  have h1 : Complex.I / k * aM *
      ((euclidNormR x : ℂ)⁻¹ * Complex.riccatiHankel1 l (k * (euclidNormR x : ℂ))) =
      aM * (Complex.I / (k * (euclidNormR x : ℂ)) *
        Complex.riccatiHankel1 l (k * (euclidNormR x : ℂ))) := by field_simp [hk, hrC]
  have h2 : Complex.I / k * aM *
      (Complex.I * (degreeFactor l : ℂ) / (euclidNormR x : ℂ) *
        Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) =
      aM * (-1 / (k * (euclidNormR x : ℂ)) * (degreeFactor l : ℂ) *
        Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) := by
    field_simp [hk, hrC]; linear_combination (aM * (degreeFactor l : ℂ) *
      Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) * Complex.I_sq
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -h1 * paperVectorHarmonicZ l m x i + h2 * paperVectorHarmonicY l m x i

/-- Finite outgoing electric multipole expansion up to degree $N$:
$\sum_{l=1}^N \sum_{m=-l}^l E_{lm}$. -/
def multipoleElectricSum (N : ℕ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) : Vec3C :=
  ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l, expandedElectricMode Z₀ k l m (aE l m) (aM l m) x

lemma multipoleElectricSum_def (N : ℕ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) :
    multipoleElectricSum N Z₀ k aE aM x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        expandedElectricMode Z₀ k l m (aE l m) (aM l m) x := by rfl

@[simp] lemma multipoleElectricSum_apply (N : ℕ) (Z₀ k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) :
    multipoleElectricSum N Z₀ k aE aM x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        expandedElectricMode Z₀ k l m (aE l m) (aM l m) x := by rfl

/-- Finite outgoing magnetic field multipole expansion up to degree $N$:
$\sum_{l=1}^N \sum_{m=-l}^l H_{lm}$. -/
def multipoleMagneticSum (N : ℕ) (k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) : Vec3C :=
  ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l, expandedMagneticFieldMode k l m (aE l m) (aM l m) x

lemma multipoleMagneticSum_def (N : ℕ) (k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) :
    multipoleMagneticSum N k aE aM x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        expandedMagneticFieldMode k l m (aE l m) (aM l m) x := by rfl

@[simp] lemma multipoleMagneticSum_apply (N : ℕ) (k : ℂ) (aE aM : ℕ → ℤ → ℂ) (x : Vec3R) :
    multipoleMagneticSum N k aE aM x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        expandedMagneticFieldMode k l m (aE l m) (aM l m) x := by rfl

/-- Jackson-form finite electric multipole sum coincides with `multipoleElectricSum` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem jacksonElectricSum_eq_multipoleElectricSum (N : ℕ) (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    (∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        jacksonElectricMode Z₀ k l m (aE l m) (aM l m) x) =
      multipoleElectricSum N Z₀ k aE aM x := by
  rw [multipoleElectricSum_apply]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  exact jacksonElectricMode_eq_expandedElectricMode Z₀ hk (Finset.mem_Icc.mp hl).1
    (order_mem_azimuthalRange.mp hm) (aE l m) (aM l m) hx

/-- Jackson-form finite magnetic multipole sum coincides with `multipoleMagneticSum` on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem jacksonMagneticSum_eq_multipoleMagneticSum (N : ℕ) {k : ℂ} (hk : k ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    (∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        jacksonMagneticFieldMode k l m (aE l m) (aM l m) x) =
      multipoleMagneticSum N k aE aM x := by
  rw [multipoleMagneticSum_apply]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  exact jacksonMagneticFieldMode_eq_expandedMagneticFieldMode hk (Finset.mem_Icc.mp hl).1
    (order_mem_azimuthalRange.mp hm) (aE l m) (aM l m) hx

/-! ### Smoothness, Curl Identities, and Maxwell Equations Verification -/

/-- Smoothness ($C^\infty$) of `jacksonElectricMode` away from the origin. -/
theorem contDiffAt_jacksonElectricMode (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0) (l : ℕ) (m : ℤ)
    (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (jacksonElectricMode Z₀ k l m aE aM) x := by
  have h1 : ContDiffAt ℝ ⊤ (fun y ↦
      Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y) x :=
    (contDiffAt_sphericalHankel1_norm l hk hx).smul (contDiffAt_paperVectorHarmonicX l m hx)
  have h2 := contDiffAt_curl_sphericalHankel1_X l m hk hx
  exact (contDiffAt_const (c := Z₀)).smul
    (((contDiffAt_const (c := Complex.I / k * aE)).smul h2).add
      ((contDiffAt_const (c := aM)).smul h1))

/-- Smoothness ($C^\infty$) of `jacksonMagneticFieldMode` away from the origin. -/
theorem contDiffAt_jacksonMagneticFieldMode {k : ℂ} (hk : k ≠ 0) (l : ℕ) (m : ℤ)
    (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (jacksonMagneticFieldMode k l m aE aM) x := by
  have h1 : ContDiffAt ℝ ⊤ (fun y ↦
      Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y) x :=
    (contDiffAt_sphericalHankel1_norm l hk hx).smul (contDiffAt_paperVectorHarmonicX l m hx)
  have h2 := contDiffAt_curl_sphericalHankel1_X l m hk hx
  exact ((contDiffAt_const (c := aE)).smul h1).sub
    ((contDiffAt_const (c := Complex.I / k * aM)).smul h2)

/-- Smoothness ($C^\infty$) of `expandedElectricMode` away from the origin for $1 \le l$,
$|m| \le l$. -/
theorem contDiffAt_expandedElectricMode (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0) {l : ℕ} {m : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (expandedElectricMode Z₀ k l m aE aM) x := by
  refine (contDiffAt_jacksonElectricMode Z₀ hk l m aE aM hx).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (jacksonElectricMode_eq_expandedElectricMode Z₀ hk hl hm aE aM hy).symm

/-- Smoothness ($C^\infty$) of `expandedMagneticFieldMode` away from the origin for $1 \le l$,
$|m| \le l$. -/
theorem contDiffAt_expandedMagneticFieldMode {k : ℂ} (hk : k ≠ 0) {l : ℕ} {m : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (expandedMagneticFieldMode k l m aE aM) x := by
  refine (contDiffAt_jacksonMagneticFieldMode hk l m aE aM hx).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (jacksonMagneticFieldMode_eq_expandedMagneticFieldMode hk hl hm aE aM hy).symm

/-- Smoothness ($C^\infty$) of `multipoleElectricSum` away from the origin. -/
theorem contDiffAt_multipoleElectricSum (N : ℕ) (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (multipoleElectricSum N Z₀ k aE aM) x := by
  change ContDiffAt ℝ ⊤ (fun y ↦ ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
    expandedElectricMode Z₀ k l m (aE l m) (aM l m) y) x
  exact ContDiffAt.sum fun l hl ↦ ContDiffAt.sum fun m hm ↦ contDiffAt_expandedElectricMode
    Z₀ hk (Finset.mem_Icc.mp hl).1 (order_mem_azimuthalRange.mp hm) (aE l m) (aM l m) hx

/-- Smoothness ($C^\infty$) of `multipoleMagneticSum` away from the origin. -/
theorem contDiffAt_multipoleMagneticSum (N : ℕ) {k : ℂ} (hk : k ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (multipoleMagneticSum N k aE aM) x := by
  change ContDiffAt ℝ ⊤ (fun y ↦ ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
    expandedMagneticFieldMode k l m (aE l m) (aM l m) y) x
  exact ContDiffAt.sum fun l hl ↦ ContDiffAt.sum fun m hm ↦ contDiffAt_expandedMagneticFieldMode
    hk (Finset.mem_Icc.mp hl).1 (order_mem_azimuthalRange.mp hm) (aE l m) (aM l m) hx

/-- Single-mode magnetic induction $\mathbf{B}_{lm} = \mu_0 H_{lm}$ in Jackson's curl
representation, matching Eq. `(eq:H-Jackson)`. -/
theorem magneticInductionOf_jacksonMagneticFieldMode (μ₀ : ℝ) (k : ℂ) (l : ℕ) (m : ℤ)
    (aE aM : ℂ) (x : Vec3R) :
    magneticInductionOf μ₀ (jacksonMagneticFieldMode k l m aE aM) x =
      (μ₀ : ℂ) • (aE • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) •
          paperVectorHarmonicX l m x) -
        (Complex.I / k * aM) • curl3DC (fun y ↦
          Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) •
            paperVectorHarmonicX l m y) x) := by
  rw [magneticInductionOf_apply, jacksonMagneticFieldMode_apply]

/-- Single-mode magnetic induction $\mathbf{B}_{lm} = \mu_0 H_{lm}$ in the expanded
$(\mathbf{Y}_{lm}, \mathbf{X}_{lm}, \mathbf{Z}_{lm})$ representation of Eq. `(eq:H-expanded)`. -/
theorem magneticInductionOf_expandedMagneticFieldMode (μ₀ : ℝ) {k : ℂ} (hk : k ≠ 0) (l : ℕ)
    (m : ℤ) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    magneticInductionOf μ₀ (expandedMagneticFieldMode k l m aE aM) x =
      let kr := k * (euclidNormR x : ℂ)
      (μ₀ : ℂ) • ((aM * (-1 / kr * (degreeFactor l : ℂ) * Complex.sphericalHankel1 l kr)) •
          paperVectorHarmonicY l m x +
        (aE * Complex.sphericalHankel1 l kr) • paperVectorHarmonicX l m x -
        (aM * (Complex.I / kr * Complex.riccatiHankel1 l kr)) • paperVectorHarmonicZ l m x) := by
  rw [magneticInductionOf_apply, expandedMagneticFieldMode_eq_riccati hk l m aE aM hx]

/-- Curl of a single outgoing electric multipole mode on $\mathbb{R}^3 \setminus \{0\}$:
$\nabla \times E_{lm} = i k Z_0 H_{lm}$. -/
theorem curl3DC_jacksonElectricMode (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0) {l : ℕ} {m : ℤ}
    (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    curl3DC (jacksonElectricMode Z₀ k l m aE aM) x =
      (Complex.I * k * Z₀) • jacksonMagneticFieldMode k l m aE aM x := by
  let U : Vec3R → Vec3C := fun y ↦
    Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y
  have hU_diff : DifferentiableAt ℝ U x :=
    ((contDiffAt_sphericalHankel1_norm l hk hx).smul
      (contDiffAt_paperVectorHarmonicX l m hx)).differentiableAt (by simp)
  have hcU_diff : DifferentiableAt ℝ (curl3DC U) x :=
    (contDiffAt_curl_sphericalHankel1_X l m hk hx).differentiableAt (by simp)
  have hfn : jacksonElectricMode Z₀ k l m aE aM = fun y ↦
      Z₀ • ((Complex.I / k * aE) • curl3DC U y + aM • U y) := by
    ext y i; exact congrFun (jacksonElectricMode_apply Z₀ k l m aE aM y) i
  have h1d : DifferentiableAt ℝ (fun y ↦ (Complex.I / k * aE) • curl3DC U y) x :=
    (differentiableAt_const _).fun_smul hcU_diff
  have h2d : DifferentiableAt ℝ (fun y ↦ aM • U y) x :=
    (differentiableAt_const _).fun_smul hU_diff
  have h12d : DifferentiableAt ℝ (fun y ↦ (Complex.I / k * aE) • curl3DC U y + aM • U y) x :=
    h1d.fun_add h2d
  rw [hfn, curl3DC_smul Z₀ h12d, curl3DC_add h1d h2d,
    curl3DC_smul (Complex.I / k * aE) hcU_diff, curl3DC_smul aM hU_diff,
    curl3DC_curl3DC_sphericalHankel1_paperVectorHarmonicX hl hm hk hx,
    jacksonMagneticFieldMode_apply]
  change Z₀ • ((Complex.I / k * aE) • k ^ 2 • U x + aM • curl3DC U x) =
    (Complex.I * k * Z₀) • (aE • U x - (Complex.I / k * aM) • curl3DC U x)
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Z₀ * (Complex.I / k * aE * k ^ 2) = (Complex.I * k * Z₀) * aE := by field_simp [hk]
  have h2 : Z₀ * aM = (Complex.I * k * Z₀) * -(Complex.I / k * aM) := by
    rw [show (Complex.I * k * Z₀) * -(Complex.I / k * aM) =
      -(Complex.I * Complex.I) * (k / k) * (Z₀ * aM) by ring, Complex.I_mul_I, div_self hk]
    ring
  linear_combination h1 * U x i + h2 * curl3DC U x i

/-- Curl of a single outgoing magnetic multipole mode on $\mathbb{R}^3 \setminus \{0\}$:
$\nabla \times H_{lm} = -\frac{i k}{Z_0} E_{lm}$. -/
theorem curl3DC_jacksonMagneticFieldMode {Z₀ : ℂ} (hZ : Z₀ ≠ 0) {k : ℂ} (hk : k ≠ 0) {l : ℕ}
    {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l) (aE aM : ℂ) {x : Vec3R} (hx : x ≠ 0) :
    curl3DC (jacksonMagneticFieldMode k l m aE aM) x =
      (-Complex.I * k / Z₀) • jacksonElectricMode Z₀ k l m aE aM x := by
  let U : Vec3R → Vec3C := fun y ↦
    Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y
  have hU_diff : DifferentiableAt ℝ U x :=
    ((contDiffAt_sphericalHankel1_norm l hk hx).smul
      (contDiffAt_paperVectorHarmonicX l m hx)).differentiableAt (by simp)
  have hcU_diff : DifferentiableAt ℝ (curl3DC U) x :=
    (contDiffAt_curl_sphericalHankel1_X l m hk hx).differentiableAt (by simp)
  have hfn : jacksonMagneticFieldMode k l m aE aM = fun y ↦
      aE • U y - (Complex.I / k * aM) • curl3DC U y := by
    ext y i; exact congrFun (jacksonMagneticFieldMode_apply k l m aE aM y) i
  have h1d : DifferentiableAt ℝ (fun y ↦ aE • U y) x :=
    (differentiableAt_const _).fun_smul hU_diff
  have h2d : DifferentiableAt ℝ (fun y ↦ (Complex.I / k * aM) • curl3DC U y) x :=
    (differentiableAt_const _).fun_smul hcU_diff
  rw [hfn, curl3DC_sub h1d h2d, curl3DC_smul aE hU_diff,
    curl3DC_smul (Complex.I / k * aM) hcU_diff,
    curl3DC_curl3DC_sphericalHankel1_paperVectorHarmonicX hl hm hk hx,
    jacksonElectricMode_apply]
  change aE • curl3DC U x - (Complex.I / k * aM) • k ^ 2 • U x =
    (-Complex.I * k / Z₀) • Z₀ • ((Complex.I / k * aE) • curl3DC U x + aM • U x)
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : aE = (-Complex.I * k / Z₀) * (Z₀ * (Complex.I / k * aE)) := by
    rw [show (-Complex.I * k / Z₀) * (Z₀ * (Complex.I / k * aE)) =
      -(Complex.I * Complex.I) * (k / k) * (Z₀ / Z₀) * aE by ring,
      Complex.I_mul_I, div_self hk, div_self hZ]
    ring
  have h2 : -(Complex.I / k * aM * k ^ 2) = (-Complex.I * k / Z₀) * (Z₀ * aM) := by
    field_simp [hk, hZ]
  linear_combination h1 * curl3DC U x i + h2 * U x i

private lemma curl3DC_sum {ι : Type*} (s : Finset ι) (F : ι → Vec3R → Vec3C) {x : Vec3R}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    curl3DC (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, curl3DC (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact curl3DC_zero x
  | insert a s ha ih =>
    have h1 : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have h2 : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, F i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfn, curl3DC_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Curl of `multipoleElectricSum` away from the origin:
$\nabla \times E = i k Z_0 H$. -/
theorem curl3DC_multipoleElectricSum (N : ℕ) (Z₀ : ℂ) {k : ℂ} (hk : k ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    curl3DC (multipoleElectricSum N Z₀ k aE aM) x =
      (Complex.I * k * Z₀) • multipoleMagneticSum N k aE aM x := by
  have hev : multipoleElectricSum N Z₀ k aE aM =ᶠ[𝓝 x]
      fun y ↦ ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        jacksonElectricMode Z₀ k l m (aE l m) (aM l m) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (jacksonElectricSum_eq_multipoleElectricSum N Z₀ hk aE aM hy).symm
  rw [curl3DC_congr_nhds hev,
    curl3DC_sum (F := fun l y ↦ ∑ m ∈ azimuthalRange l,
      jacksonElectricMode Z₀ k l m (aE l m) (aM l m) y) _
      fun l _ ↦ DifferentiableAt.fun_sum fun m _ ↦
        (contDiffAt_jacksonElectricMode Z₀ hk l m (aE l m) (aM l m) hx).differentiableAt (by simp)]
  have hsum : ∑ l ∈ Finset.Icc 1 N, curl3DC (fun y ↦ ∑ m ∈ azimuthalRange l,
      jacksonElectricMode Z₀ k l m (aE l m) (aM l m) y) x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        (Complex.I * k * Z₀) • jacksonMagneticFieldMode k l m (aE l m) (aM l m) x := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [curl3DC_sum (F := fun m y ↦ jacksonElectricMode Z₀ k l m (aE l m) (aM l m) y) _ fun m _ ↦
      (contDiffAt_jacksonElectricMode Z₀ hk l m (aE l m) (aM l m) hx).differentiableAt (by simp)]
    exact Finset.sum_congr rfl fun m hm ↦ curl3DC_jacksonElectricMode Z₀ hk
      (Finset.mem_Icc.mp hl).1 (order_mem_azimuthalRange.mp hm) (aE l m) (aM l m) hx
  rw [hsum]; simp_rw [← Finset.smul_sum]
  rw [jacksonMagneticSum_eq_multipoleMagneticSum N hk aE aM hx]

/-- Curl of `multipoleMagneticSum` away from the origin:
$\nabla \times H = -\frac{i k}{Z_0} E$. -/
theorem curl3DC_multipoleMagneticSum (N : ℕ) {Z₀ k : ℂ} (hZ : Z₀ ≠ 0) (hk : k ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) {x : Vec3R} (hx : x ≠ 0) :
    curl3DC (multipoleMagneticSum N k aE aM) x =
      (-Complex.I * k / Z₀) • multipoleElectricSum N Z₀ k aE aM x := by
  have hev : multipoleMagneticSum N k aE aM =ᶠ[𝓝 x]
      fun y ↦ ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        jacksonMagneticFieldMode k l m (aE l m) (aM l m) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (jacksonMagneticSum_eq_multipoleMagneticSum N hk aE aM hy).symm
  rw [curl3DC_congr_nhds hev,
    curl3DC_sum (F := fun l y ↦ ∑ m ∈ azimuthalRange l,
      jacksonMagneticFieldMode k l m (aE l m) (aM l m) y) _
      fun l _ ↦ DifferentiableAt.fun_sum fun m _ ↦
        (contDiffAt_jacksonMagneticFieldMode hk l m (aE l m) (aM l m) hx).differentiableAt
          (by simp)]
  have hsum : ∑ l ∈ Finset.Icc 1 N, curl3DC (fun y ↦ ∑ m ∈ azimuthalRange l,
      jacksonMagneticFieldMode k l m (aE l m) (aM l m) y) x =
      ∑ l ∈ Finset.Icc 1 N, ∑ m ∈ azimuthalRange l,
        (-Complex.I * k / Z₀) • jacksonElectricMode Z₀ k l m (aE l m) (aM l m) x := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [curl3DC_sum (F := fun m y ↦ jacksonMagneticFieldMode k l m (aE l m) (aM l m) y) _
      fun m _ ↦ (contDiffAt_jacksonMagneticFieldMode hk l m (aE l m) (aM l m) hx).differentiableAt
        (by simp)]
    exact Finset.sum_congr rfl fun m hm ↦ curl3DC_jacksonMagneticFieldMode hZ hk
      (Finset.mem_Icc.mp hl).1 (order_mem_azimuthalRange.mp hm) (aE l m) (aM l m) hx
  rw [hsum]; simp_rw [← Finset.smul_sum]
  rw [jacksonElectricSum_eq_multipoleElectricSum N Z₀ hk aE aM hx]

/-- Every finite outgoing multipole expansion (`multipoleElectricSum`, `multipoleMagneticSum`)
solves the source-free homogeneous lossless time-harmonic Maxwell equations on any region
$\Omega \subseteq \mathbb{R}^3 \setminus \{0\}$ whenever $k Z_0 = \omega \mu_0$ and
$k / Z_0 = \omega \varepsilon_0$. -/
theorem satisfiesMaxwellEquations_multipoleSum {Ω : Set Vec3R} (hΩ : ∀ x ∈ Ω, x ≠ 0)
    (N : ℕ) (ε₀ μ₀ angFreq : ℝ) {Z₀ k : ℂ} (hZ : Z₀ ≠ 0) (hk : k ≠ 0)
    (hkZ : k * Z₀ = (angFreq : ℂ) * (μ₀ : ℂ))
    (hkdivZ : k / Z₀ = (angFreq : ℂ) * (ε₀ : ℂ)) (aE aM : ℕ → ℤ → ℂ) :
    SatisfiesMaxwellEquations Ω (simpleScalarTensor ε₀) (simpleScalarTensor μ₀)
      (fun _ ↦ 0) 0 angFreq (multipoleElectricSum N Z₀ k aE aM)
      (multipoleMagneticSum N k aE aM) := by
  rw [satisfiesMaxwellEquations_iff]
  intro x hx
  have hx0 : x ≠ 0 := hΩ x hx
  refine ⟨?_, ?_⟩
  · rw [curl3DC_multipoleElectricSum N Z₀ hk aE aM hx0, simpleScalarTensor_apply,
      realToComplexMat_smul, realToComplexMat_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, show Complex.I * k * Z₀ = Complex.I * (angFreq : ℂ) * (μ₀ : ℂ) by
        rw [mul_assoc, hkZ, mul_assoc]]
  · rw [curl3DC_multipoleMagneticSum N hZ hk aE aM hx0, Pi.zero_apply, add_zero,
      relPermittivity_zero_conductivity, simpleScalarTensor_apply,
      realToComplexMat_smul, realToComplexMat_one]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    rw [show -Complex.I * k / Z₀ = -Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) by
      rw [mul_div_assoc, hkdivZ, mul_assoc]]

/-- Specialization of `satisfiesMaxwellEquations_multipoleSum` to a homogeneous lossless medium
with $\varepsilon_0 > 0$, $\mu_0 > 0$, $k = \omega \sqrt{\mu_0 \varepsilon_0}$, and
$Z_0 = \sqrt{\mu_0 / \varepsilon_0}$. -/
theorem satisfiesMaxwellEquations_multipoleSum_medium {Ω : Set Vec3R} (hΩ : ∀ x ∈ Ω, x ≠ 0)
    (N : ℕ) {ε₀ μ₀ angFreq : ℝ} (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0)
    (aE aM : ℕ → ℤ → ℂ) :
    let Z₀ : ℂ := ((Real.sqrt (μ₀ / ε₀) : ℝ) : ℂ)
    let k : ℂ := ((angFreq * Real.sqrt (μ₀ * ε₀) : ℝ) : ℂ)
    SatisfiesMaxwellEquations Ω (simpleScalarTensor ε₀) (simpleScalarTensor μ₀)
      (fun _ ↦ 0) 0 angFreq (multipoleElectricSum N Z₀ k aE aM)
      (multipoleMagneticSum N k aE aM) := by
  intro Z₀ k
  have hsqrt1 : Real.sqrt (μ₀ / ε₀) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hμ₀ hε₀)).ne'
  have hsqrt2 : Real.sqrt (μ₀ * ε₀) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ₀ hε₀)).ne'
  have hZ : Z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt1
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hangFreq hsqrt2)
  have hkZ : k * Z₀ = (angFreq : ℂ) * (μ₀ : ℂ) := by
    dsimp only [k, Z₀]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    rw [mul_assoc, ← Real.sqrt_mul (mul_pos hμ₀ hε₀).le,
      show μ₀ * ε₀ * (μ₀ / ε₀) = μ₀ ^ 2 by field_simp [hε₀.ne'], Real.sqrt_sq hμ₀.le]
  have hkdivZ : k / Z₀ = (angFreq : ℂ) * (ε₀ : ℂ) := by
    dsimp only [k, Z₀]; rw [← Complex.ofReal_div, ← Complex.ofReal_mul]; congr 1
    rw [mul_div_assoc, ← Real.sqrt_div (mul_pos hμ₀ hε₀).le,
      show μ₀ * ε₀ / (μ₀ / ε₀) = ε₀ ^ 2 by field_simp [hμ₀.ne', hε₀.ne'], Real.sqrt_sq hε₀.le]
  exact satisfiesMaxwellEquations_multipoleSum hΩ N ε₀ μ₀ angFreq hZ hk hkZ hkdivZ aE aM

/-- Free-space ($\varepsilon_0 = 1$, $\mu_0 = 1$, $Z_0 = 1$, $k = \omega$) Maxwell verification
for finite outgoing multipole expansions on any region $\Omega \subseteq \mathbb{R}^3 \setminus
\{0\}$. -/
theorem satisfiesMaxwellEquations_multipoleSum_freeSpace {Ω : Set Vec3R} (hΩ : ∀ x ∈ Ω, x ≠ 0)
    (N : ℕ) {angFreq : ℝ} (hangFreq : angFreq ≠ 0) (aE aM : ℕ → ℤ → ℂ) :
    SatisfiesFreeSpaceMaxwell Ω angFreq
      (multipoleElectricSum N 1 (angFreq : ℂ) aE aM)
      (multipoleMagneticSum N (angFreq : ℂ) aE aM) := by
  have hmax := satisfiesMaxwellEquations_multipoleSum hΩ N 1 1 angFreq
    one_ne_zero (Complex.ofReal_ne_zero.mpr hangFreq) (by simp) (by simp) aE aM
  have h1 : simpleScalarTensor (1 : ℝ) = fun _ ↦ (1 : Mat3R) := by ext x i j; simp
  rw [h1] at hmax
  exact satisfiesMaxwellEquations_freeSpace_iff.mp hmax

end Papers.arxiv_2512_18486

end
