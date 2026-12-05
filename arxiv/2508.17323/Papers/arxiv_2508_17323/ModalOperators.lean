module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Fixed-Weight and Trained-Weight Harmonic Evolution Operators

Formalizes the modal coefficients, Rodrigues north-pole alignment matrices, degree-zero Wigner
zonal column elements, and both representative-point and exact surface-integral harmonic evolution
operators from Sections 3 and 4 of `arXiv:2508.17323v1` (*Is the Frequency Principle always valid?*
by Qijia Zhai). All proofs in this module rely only on standard Lean axioms.

## Main declarations

* **Polar-aligned fixed-direction modal quantities**: `reluHarmonicCoeff`,
  `hemisphereTargetMoment`, `hemisphereTargetMoment_eq_iterated_phi_tau`, `fixedPolarModeCoeff`.
* **Rodrigues rotation operators**: `skewMatrix`, `transpose_skewMatrix`, `rodriguesAxis`,
  `rodriguesMatrix`, `rodriguesMatrix_of_xy_pos`, `rodriguesMatrix_northPole`.
* **Wigner zonal column elements**: `wignerZonal`, `wignerZonal_sphere`, `wignerZonal_smul_pos`,
  `wignerZonal_eq_zero_of_abs_gt`, `wignerZonal_eq_solidHarmonicPoly3D`.
* **Trained-direction harmonic evolution operators**: `hemisphereAvgVec`, `trainedDirectCoeff`,
  `trainedRotationCoeff`, `trainedDirectCoeffExact`, `trainedRotationCoeffExact`.

## Source correspondence

* Section 3.1–3.3 (`sphereharmoic0331.tex`, lines 420–672): zonal ReLU harmonic coefficients
  `c_ℓ` (`\eqref{expansionofReLU}`), upper-hemisphere moment `C(h)` (line 610), and fixed-direction
  modal factor `D_ℓ` (`\eqref{D_ellfixed}`).
* Section 4.1–4.4 (`sphereharmoic0331.tex`, lines 1168–1499): Rodrigues rotation matrix `R_{w_i}`
  (lines 1170–1179), Wigner zonal element `D_{j0}^{(ℓ)}` (`\eqref{reluglobalform}`, line 1499),
  average direction vector `\bar{y}_i` (lines 1396–1398), and evolution terms `C_ℓ^j`
  (`\eqref{Cellj}`) and `G_ℓ^j` (`\eqref{Gellj}`), paired with their exact unapproximated
  surface-integral forms; `wignerZonal` includes the complex conjugation (`star`) required for
  the rotated zonal harmonic identity `\eqref{reluglobalform}` (see `VariableDirection.lean` and
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

private lemma intervalIntegral_swap_of_continuous_modal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-! ### 1. Fixed-Weight Zonal Harmonic Quantities -/

/-- Zonal spherical harmonic expansion coefficient $c_\ell$ of the polar-aligned single neuron
$\mathrm{ReLU}(\cos\tau)$. -/
def reluHarmonicCoeff (ℓ : ℕ) : ℝ :=
  (polarHarmonicCoeffReal (fun τ _ ↦ Real.relu (Real.cos τ)) ℓ 0).re

/-- Explicit definition of `reluHarmonicCoeff`. -/
theorem reluHarmonicCoeff_def (ℓ : ℕ) :
    reluHarmonicCoeff ℓ =
      (polarHarmonicCoeffReal (fun τ _ ↦ Real.relu (Real.cos τ)) ℓ 0).re := by rfl

/-- Upper-hemisphere target moment
$C(h) = \int_0^{\pi/2} (\int_0^{2\pi} h(\tau, \phi) \, d\phi) \cos\tau \sin\tau \, d\tau$. -/
def hemisphereTargetMoment (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(π / 2),
    (∫ φ in (0 : ℝ)..(2 * π), h τ φ) * (Real.cos τ * Real.sin τ)

/-- Explicit definition of `hemisphereTargetMoment`. -/
theorem hemisphereTargetMoment_def (h : ℝ → ℝ → ℝ) :
    hemisphereTargetMoment h =
      ∫ τ in (0 : ℝ)..(π / 2),
        (∫ φ in (0 : ℝ)..(2 * π), h τ φ) * (Real.cos τ * Real.sin τ) := by rfl

/-- Fubini interchange rewriting `hemisphereTargetMoment` in the $(\phi, \tau)$ iterated integral
order $\int_0^{2\pi} \int_0^{\pi/2} h(\tau, \phi) \cos\tau \sin\tau \, d\tau \, d\phi$ for jointly
continuous $h$. -/
theorem hemisphereTargetMoment_eq_iterated_phi_tau {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    hemisphereTargetMoment h =
      ∫ φ in (0 : ℝ)..(2 * π),
        ∫ τ in (0 : ℝ)..(π / 2), h τ φ * (Real.cos τ * Real.sin τ) := by
  rw [hemisphereTargetMoment_def]
  simp_rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral_swap_of_continuous_modal ?_ 0 (π / 2) 0 (2 * π)
  exact hh.mul
    ((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp continuous_fst))

/-- Initial zonal harmonic amplitude factor
$D_\ell = m \bigl(\frac{2\pi}{3} \sum_{k=1}^m a_k - C(h)\bigr) c_\ell$ for polar-aligned fixed
directions. -/
def fixedPolarModeCoeff {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) *
    reluHarmonicCoeff ℓ

/-- Unapplied function definition of `fixedPolarModeCoeff`. -/
theorem fixedPolarModeCoeff_def {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    fixedPolarModeCoeff a h = fun ℓ ↦
      (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) *
        reluHarmonicCoeff ℓ := by rfl

/-- Evaluation formula for `fixedPolarModeCoeff`. -/
@[simp, grind =] theorem fixedPolarModeCoeff_apply {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (ℓ : ℕ) :
    fixedPolarModeCoeff a h ℓ =
      (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) *
        reluHarmonicCoeff ℓ := by rfl

/-! ### 2. Rodrigues Rotation Operators and Wigner Zonal Elements -/

/-- Skew-symmetric cross-product generator matrix $[k]_\times \in \mathbb{R}^{3 \times 3}$
associated to $k \in \mathbb{R}^3$. -/
def skewMatrix (k : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -k 2, k 1], ![k 2, 0, -k 0], ![-k 1, k 0, 0]]

/-- Explicit matrix representation of `skewMatrix`. -/
theorem skewMatrix_def (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k = Matrix.of ![![0, -k 2, k 1], ![k 2, 0, -k 0], ![-k 1, k 0, 0]] := by rfl

/-- Entry $(0, 0)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_zero_zero (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 0 0 = 0 := by rfl

/-- Entry $(0, 1)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_zero_one (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 0 1 = -k 2 := by rfl

/-- Entry $(0, 2)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_zero_two (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 0 2 = k 1 := by rfl

/-- Entry $(1, 0)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_one_zero (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 1 0 = k 2 := by rfl

/-- Entry $(1, 1)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_one_one (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 1 1 = 0 := by rfl

/-- Entry $(1, 2)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_one_two (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 1 2 = -k 0 := by rfl

/-- Entry $(2, 0)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_two_zero (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 2 0 = -k 1 := by rfl

/-- Entry $(2, 1)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_two_one (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 2 1 = k 0 := by rfl

/-- Entry $(2, 2)$ of `skewMatrix`. -/
@[simp, grind =] theorem skewMatrix_two_two (k : EuclideanSpace ℝ (Fin 3)) :
    skewMatrix k 2 2 = 0 := by rfl

/-- Skew-symmetry $[k]_\times^\top = -[k]_\times$ of `skewMatrix`. -/
theorem transpose_skewMatrix (k : EuclideanSpace ℝ (Fin 3)) :
    (skewMatrix k).transpose = -skewMatrix k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Horizontal unit rotation axis $k = (-w_1 / \sqrt{w_0^2 + w_1^2}, w_0 / \sqrt{w_0^2 + w_1^2},
0)$ carrying `northPole` toward $w$. -/
def rodriguesAxis (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  WithLp.toLp 2 ![-w 1 / r, w 0 / r, 0]

/-- Explicit coordinate representation of `rodriguesAxis`. -/
theorem rodriguesAxis_def (w : EuclideanSpace ℝ (Fin 3)) :
    rodriguesAxis w =
      WithLp.toLp 2 ![-w 1 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2),
        w 0 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2), 0] := by rfl

/-- First coordinate of `rodriguesAxis`. -/
@[simp, grind =] theorem rodriguesAxis_zero (w : EuclideanSpace ℝ (Fin 3)) :
    rodriguesAxis w 0 = -w 1 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by rfl

/-- Second coordinate of `rodriguesAxis`. -/
@[simp, grind =] theorem rodriguesAxis_one (w : EuclideanSpace ℝ (Fin 3)) :
    rodriguesAxis w 1 = w 0 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by rfl

/-- Third coordinate of `rodriguesAxis`. -/
@[simp, grind =] theorem rodriguesAxis_two (w : EuclideanSpace ℝ (Fin 3)) :
    rodriguesAxis w 2 = 0 := by rfl

/-- Rodrigues rotation matrix $R_w \in \mathrm{SO}(3)$ mapping `northPole` to a unit vector $w \in
\mathbb{S}^2$, with explicit polar-axis boundary values $I_3$ at the north pole and
$\mathrm{diag}(1, -1, -1)$ at the south pole. -/
def rodriguesMatrix (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  if 0 < w 0 ^ 2 + w 1 ^ 2 then
    (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      Real.sin (Real.arccos (w 2)) • skewMatrix (rodriguesAxis w) +
      (1 - Real.cos (Real.arccos (w 2))) •
        (skewMatrix (rodriguesAxis w) * skewMatrix (rodriguesAxis w))
  else if 0 ≤ w 2 then
    1
  else
    Matrix.diagonal ![1, -1, -1]

/-- Explicit piecewise definition of `rodriguesMatrix`. -/
theorem rodriguesMatrix_def (w : EuclideanSpace ℝ (Fin 3)) :
    rodriguesMatrix w =
      if 0 < w 0 ^ 2 + w 1 ^ 2 then
        (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          Real.sin (Real.arccos (w 2)) • skewMatrix (rodriguesAxis w) +
          (1 - Real.cos (Real.arccos (w 2))) •
            (skewMatrix (rodriguesAxis w) * skewMatrix (rodriguesAxis w))
      else if 0 ≤ w 2 then
        1
      else
        Matrix.diagonal ![1, -1, -1] := by rfl

/-- Generic Rodrigues formula for `rodriguesMatrix` away from the polar axis ($w_0^2 + w_1^2 >
0$). -/
theorem rodriguesMatrix_of_xy_pos {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 < w 0 ^ 2 + w 1 ^ 2) :
    rodriguesMatrix w =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin (Real.arccos (w 2)) • skewMatrix (rodriguesAxis w) +
        (1 - Real.cos (Real.arccos (w 2))) •
          (skewMatrix (rodriguesAxis w) * skewMatrix (rodriguesAxis w)) := by
  simp [rodriguesMatrix_def, hw]

/-- At `northPole`, `rodriguesMatrix` reduces to the $3 \times 3$ identity matrix. -/
@[simp] theorem rodriguesMatrix_northPole : rodriguesMatrix northPole = 1 := by
  simp [rodriguesMatrix_def]

/-- Degree-zero homogeneous Wigner $m' = 0$ zonal column element
$D_{j, 0}^{(\ell)}(w) = \sqrt{\frac{4\pi}{2\ell + 1}} \, \overline{Y_\ell^j(w / \|w\|)}$ on
$\mathbb{R}^3 \setminus \{0\}$, totalized by $0$ at $w = 0$. -/
def wignerZonal (ℓ : ℕ) (j : ℤ) (w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if hw : w = 0 then 0
  else
    ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
      star (SphericalHarmonic.sphereHarmonic3D ℓ j
        ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩)

/-- Unapplied function definition of `wignerZonal`. -/
theorem wignerZonal_def (ℓ : ℕ) (j : ℤ) :
    wignerZonal ℓ j = fun w ↦
      if hw : w = 0 then 0
      else
        ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
          star (SphericalHarmonic.sphereHarmonic3D ℓ j
            ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
              (by rw [norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩) := by rfl

/-- Value of `wignerZonal` at the zero vector. -/
@[simp, grind =] theorem wignerZonal_zero_vec (ℓ : ℕ) (j : ℤ) : wignerZonal ℓ j 0 = 0 := by
  simp [wignerZonal_def]

/-- Formula for `wignerZonal` on nonzero vectors $w \in \mathbb{R}^3 \setminus \{0\}$. -/
theorem wignerZonal_of_ne_zero (ℓ : ℕ) (j : ℤ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    wignerZonal ℓ j w =
      ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
        star (SphericalHarmonic.sphereHarmonic3D ℓ j
          ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
            (by rw [norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩) := by
  simp [wignerZonal_def, hw]

/-- Vanishing of `wignerZonal` outside $|j| \le \ell$. -/
theorem wignerZonal_eq_zero_of_abs_gt {ℓ : ℕ} {j : ℤ} (hj : (ℓ : ℤ) < |j|)
    (w : EuclideanSpace ℝ (Fin 3)) : wignerZonal ℓ j w = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [wignerZonal_of_ne_zero ℓ j hw, SphericalHarmonic.sphereHarmonic3D_def,
      SphericalHarmonic.solidHarmonicPoly3D_def, ite_eq_right_iff.mpr (by omega)]
    simp

/-- On the unit sphere $\mathbb{S}^2$, `wignerZonal` equals
$\sqrt{\frac{4\pi}{2\ell + 1}} \, \overline{Y_\ell^j(\omega)}$. -/
@[simp, grind =] theorem wignerZonal_sphere (ℓ : ℕ) (j : ℤ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    wignerZonal ℓ j (ω : EuclideanSpace ℝ (Fin 3)) =
      ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) := by
  have hnorm : ‖(ω : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hw : (ω : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  rw [wignerZonal_of_ne_zero ℓ j hw]
  have hsub : (⟨‖(ω : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (ω : EuclideanSpace ℝ (Fin 3)),
      mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ω := by
    apply Subtype.ext; simp [hnorm]
  rw [hsub]

/-- Positive radial homogeneity of degree zero: `wignerZonal ℓ j (r • w) = wignerZonal ℓ j w` for
all $r > 0$ and $w \in \mathbb{R}^3$. -/
theorem wignerZonal_smul_pos (ℓ : ℕ) (j : ℤ) {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin 3)) :
    wignerZonal ℓ j (r • w) = wignerZonal ℓ j w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hrw : r • w ≠ 0 := smul_ne_zero hr.ne' hw
    rw [wignerZonal_of_ne_zero ℓ j hrw, wignerZonal_of_ne_zero ℓ j hw]
    have hsub : (⟨‖r • w‖⁻¹ • (r • w), mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrw)])⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
          (by rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩ := by
      apply Subtype.ext
      change ‖r • w‖⁻¹ • (r • w) = ‖w‖⁻¹ • w
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv_rev, smul_smul]
      congr 1; field_simp [hr.ne']
    rw [hsub]

/-- Representation of `wignerZonal` on $\mathbb{R}^3 \setminus \{0\}$ as $\|w\|^{-\ell}$ times the
conjugate regular solid harmonic polynomial `SphericalHarmonic.solidHarmonicPoly3D`. -/
theorem wignerZonal_eq_solidHarmonicPoly3D {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0)
    (ℓ : ℕ) (j : ℤ) :
    wignerZonal ℓ j w =
      ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) * ((‖w‖ ^ ℓ : ℝ) : ℂ)⁻¹ *
        star (MvPolynomial.eval (fun i ↦ (w i : ℂ))
          (SphericalHarmonic.solidHarmonicPoly3D ℓ j)) := by
  rw [wignerZonal_of_ne_zero ℓ j hw, SphericalHarmonic.sphereHarmonic3D_def,
    SphericalHarmonic.sphereEval3DC_apply]
  have hhom : (SphericalHarmonic.solidHarmonicPoly3D ℓ j).IsHomogeneous ℓ :=
    (SphericalHarmonic.mem_complexHarmonicHomog3D_iff.mp
      (SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ j)).1
  have hfun : (fun i : Fin 3 ↦ (((‖w‖⁻¹ • w) i : ℝ) : ℂ)) =
      ((‖w‖⁻¹ : ℝ) : ℂ) • fun i : Fin 3 ↦ (w i : ℂ) := by
    ext i; simp [PiLp.smul_apply]
  rw [hfun, hhom.eval_smul, star_mul]
  simp only [inv_pow, Complex.star_def, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.conj_ofReal]
  ring

/-! ### 3. Trained-Weight Harmonic Evolution Operators -/

/-- Representative hemisphere-direction vector
$\bar{y}(\tau, \phi) = (\sin(2\tau), 2 \sin^2\tau \cos\phi, 2 \sin^2\tau \sin\phi) \in
\mathbb{R}^3$. -/
def hemisphereAvgVec (τ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sin (2 * τ), 2 * Real.sin τ ^ 2 * Real.cos φ, 2 * Real.sin τ ^ 2 * Real.sin φ]

/-- Explicit coordinate representation of `hemisphereAvgVec`. -/
theorem hemisphereAvgVec_def (τ φ : ℝ) :
    hemisphereAvgVec τ φ = WithLp.toLp 2
      ![Real.sin (2 * τ), 2 * Real.sin τ ^ 2 * Real.cos φ,
        2 * Real.sin τ ^ 2 * Real.sin φ] := by rfl

/-- First coordinate of `hemisphereAvgVec`. -/
@[simp, grind =] theorem hemisphereAvgVec_zero (τ φ : ℝ) :
    hemisphereAvgVec τ φ 0 = Real.sin (2 * τ) := by rfl

/-- Second coordinate of `hemisphereAvgVec`. -/
@[simp, grind =] theorem hemisphereAvgVec_one (τ φ : ℝ) :
    hemisphereAvgVec τ φ 1 = 2 * Real.sin τ ^ 2 * Real.cos φ := by rfl

/-- Third coordinate of `hemisphereAvgVec`. -/
@[simp, grind =] theorem hemisphereAvgVec_two (τ φ : ℝ) :
    hemisphereAvgVec τ φ 2 = 2 * Real.sin τ ^ 2 * Real.sin φ := by rfl

/-- Mean-value-parameterized outer-weight harmonic evolution term $C_\ell^j$ under joint training
of $(a_i, w_i)$. -/
def trainedDirectCoeff {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 3)) (D : ℝ → ℝ → ℝ)
    (τStar φStar : Fin m → ℝ) (ℓ : ℕ) (j : ℤ) : ℂ :=
  -∑ i : Fin m,
    ((π * D (τStar i) (φStar i) * Real.sin (2 * τStar i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) *
      wignerZonal ℓ j (w i)

/-- Unapplied function definition of `trainedDirectCoeff`. -/
theorem trainedDirectCoeff_def {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 3)) (D : ℝ → ℝ → ℝ)
    (τStar φStar : Fin m → ℝ) :
    trainedDirectCoeff w D τStar φStar = fun ℓ j ↦
      -∑ i : Fin m,
        ((π * D (τStar i) (φStar i) * Real.sin (2 * τStar i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) *
          wignerZonal ℓ j (w i) := by rfl

/-- Evaluation formula for `trainedDirectCoeff`. -/
@[simp, grind =] theorem trainedDirectCoeff_apply {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : ℝ → ℝ → ℝ) (τStar φStar : Fin m → ℝ) (ℓ : ℕ) (j : ℤ) :
    trainedDirectCoeff w D τStar φStar ℓ j =
      -∑ i : Fin m,
        ((π * D (τStar i) (φStar i) * Real.sin (2 * τStar i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) *
          wignerZonal ℓ j (w i) := by rfl

/-- Representative-point direction-update harmonic evolution term $G_\ell^j$ expressed via the
ambient Fréchet derivative of $u \mapsto c_\ell D_{j, 0}^{(\ell)}(u)$ at $w_i$. -/
def trainedRotationCoeff {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ) (ℓ : ℕ) (j : ℤ) : ℂ :=
  -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
    fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
      ((π * D (τDag i) (φDag i)) • hemisphereAvgVec (τDag i) (φDag i))

/-- Unapplied function definition of `trainedRotationCoeff`. -/
theorem trainedRotationCoeff_def {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ) :
    trainedRotationCoeff a w D τDag φDag = fun ℓ j ↦
      -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          ((π * D (τDag i) (φDag i)) • hemisphereAvgVec (τDag i) (φDag i)) := by rfl

/-- Evaluation formula for `trainedRotationCoeff`. -/
@[simp, grind =] theorem trainedRotationCoeff_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ)
    (ℓ : ℕ) (j : ℤ) :
    trainedRotationCoeff a w D τDag φDag ℓ j =
      -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          ((π * D (τDag i) (φDag i)) • hemisphereAvgVec (τDag i) (φDag i)) := by rfl

/-- Exact surface-integral outer-weight harmonic evolution term $C_{\ell, \mathrm{exact}}^j$ prior
to mean-value parameterization. -/
def trainedDirectCoeffExact {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (ℓ : ℕ) (j : ℤ) : ℂ :=
  -∑ i : Fin m,
    (((∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) ∂
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
        reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)

/-- Unapplied function definition of `trainedDirectCoeffExact`. -/
theorem trainedDirectCoeffExact_def {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    trainedDirectCoeffExact w D = fun ℓ j ↦
      -∑ i : Fin m,
        (((∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) ∂
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
            reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i) := by rfl

/-- Evaluation formula for `trainedDirectCoeffExact`. -/
@[simp, grind =] theorem trainedDirectCoeffExact_apply {m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (ℓ : ℕ) (j : ℤ) :
    trainedDirectCoeffExact w D ℓ j =
      -∑ i : Fin m,
        (((∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) ∂
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) *
            reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i) := by rfl

/-- Exact surface-integral direction-update harmonic evolution term $G_{\ell, \mathrm{exact}}^j$
driven by the active-hemisphere moment $\int_{\langle w_i, \omega \rangle > 0} D(\omega) \omega \,
d\sigma(\omega)$. -/
def trainedRotationCoeffExact {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (ℓ : ℕ) (j : ℤ) : ℂ :=
  -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
    fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
      (∫ ω, (if 0 < inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3)) then D ω else 0) •
        (ω : EuclideanSpace ℝ (Fin 3)) ∂
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere)

/-- Unapplied function definition of `trainedRotationCoeffExact`. -/
theorem trainedRotationCoeffExact_def {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    trainedRotationCoeffExact a w D = fun ℓ j ↦
      -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          (∫ ω, (if 0 < inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3)) then D ω else 0) •
            (ω : EuclideanSpace ℝ (Fin 3)) ∂
              (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  by rfl

/-- Evaluation formula for `trainedRotationCoeffExact`. -/
@[simp, grind =] theorem trainedRotationCoeffExact_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (D : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (ℓ : ℕ) (j : ℤ) :
    trainedRotationCoeffExact a w D ℓ j =
      -∑ i : Fin m, ((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          (∫ ω, (if 0 < inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3)) then D ω else 0) •
            (ω : EuclideanSpace ℝ (Fin 3)) ∂
              (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  by rfl

end Papers.arxiv_2508_17323
