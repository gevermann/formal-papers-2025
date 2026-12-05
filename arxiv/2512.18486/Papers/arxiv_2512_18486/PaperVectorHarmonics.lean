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

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.VectorHarmonicOrthogonality

import PaperLib.Analysis.Electromagnetism.RadialPushforward
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Paper Scalar and Vector Spherical Harmonics

Formalizes the scalar and vector spherical harmonics $(Y_{lm}, \mathbf{X}_{lm}, \mathbf{Z}_{lm},
\mathbf{Y}_{lm})$ of `arXiv:2512.18486v1` Section 3 on canonical `Electromagnetism` and
`SphericalHarmonic` carriers, establishes their colatitude-azimuth spherical triad formulas on
$\theta \in (0, \pi)$, proves smoothness and the exact 3D Cartesian gradient $\nabla Y_{lm}$ on
$\mathbb{R}^3 \setminus \{0\}$, and records the exact sign discrepancy in Eq. `(eq:Xlm)`.

## Main declarations

* Paper scalar and vector spherical harmonics:
  `Papers.arxiv_2512_18486.paperHarmonicY`, `Papers.arxiv_2512_18486.paperVectorHarmonicX`,
  `Papers.arxiv_2512_18486.paperVectorHarmonicZ`,
  `Papers.arxiv_2512_18486.paperVectorHarmonicY`.
* Spherical triad representations and exact `(eq:Xlm)` sign analysis:
  `Papers.arxiv_2512_18486.paperHarmonicY_polar`,
  `Papers.arxiv_2512_18486.paperVectorHarmonicX_polar`,
  `Papers.arxiv_2512_18486.paperVectorHarmonicZ_polar`,
  `Papers.arxiv_2512_18486.paperVectorHarmonicY_polar`,
  `Papers.arxiv_2512_18486.grad3DC_paperHarmonicY`,
  `Papers.arxiv_2512_18486.paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
`\label{sec:multipole}`:
* `\label{eq:Ylm-sph-harmonic}` (lines 208--213): `paperHarmonicY`, `paperHarmonicY_polar`.
* `\label{eq:Xlm}` (lines 160--168): `paperVectorHarmonicX`, `paperVectorHarmonicX_polar`,
  `paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY`.
* `\label{eq:Zlm}`, `\label{eq:Ylm}` (lines 194--206): `paperVectorHarmonicZ`,
  `paperVectorHarmonicZ_polar`, `paperVectorHarmonicY`, `paperVectorHarmonicY_polar`.

## Formalization Notes

* `\label{eq:Xlm}` (lines 161--168): Eq. (3) equates
  $\frac{1}{\sqrt{l(l+1)} i} (\mathbf{r} \times \nabla) Y_{lm}$ with
  $\frac{1}{\sqrt{l(l+1)} i} \left(-\frac{\partial Y_{lm}}{\partial \theta}\hat{\phi} +
  \frac{1}{\sin\theta}\frac{\partial Y_{lm}}{\partial \phi}\hat{\theta}\right)$, which differ by
  an overall sign (`paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY`). Subsequent equations
  `(eq:Zlm)`, `(eq:E-expanded)`, `(eq:H-expanded)`, and `(eq:Coeff_radial)` follow the
  spherical-coordinate right-hand side (`paperVectorHarmonicX`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter Metric Set SphericalHarmonic
open scoped ContDiff Matrix Real Topology

/-! ### Paper Scalar and Vector Spherical Harmonics -/

/-- Paper scalar spherical harmonic $Y_{lm}(\hat{x})$ realized canonically via
`Electromagnetism.sphericalAngularHarmonic`. -/
def paperHarmonicY (l : ℕ) (m : ℤ) (x : Vec3R) : ℂ :=
  (sphericalAngularHarmonic l m).eval x

lemma paperHarmonicY_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperHarmonicY l m x = (sphericalAngularHarmonic l m).eval x := by rfl

@[simp] lemma paperHarmonicY_apply (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperHarmonicY l m x = solidHarmonicEval l m (unitRadialNormal x) := by
  rw [paperHarmonicY_def, sphericalAngularHarmonic_eval]

/-- Positive radial homogeneity $Y_{lm}(c x) = Y_{lm}(x)$ for $c > 0$. -/
theorem paperHarmonicY_smul_pos (l : ℕ) (m : ℤ) {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    paperHarmonicY l m (c • x) = paperHarmonicY l m x := by
  simp [unitRadialNormal_smul_pos hc]

/-- Spherical-coordinate evaluation of `paperHarmonicY` for $r > 0$ and $\theta \in [0, \pi]$. -/
theorem paperHarmonicY_polar (l : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    paperHarmonicY l m (r • sphericalUnitR θ φ) = sphericalHarmonic l m φ θ := by
  rw [paperHarmonicY_def, sphericalAngularHarmonic_eval_polar l m hr hθ φ]

/-- Paper tangential vector spherical harmonic $\mathbf{X}_{lm}(\hat{x}) = i\, V_l^m(\hat{x})$
matching the spherical-coordinate right-hand side of Eq. `(eq:Xlm)`. -/
def paperVectorHarmonicX (l : ℕ) (m : ℤ) (x : Vec3R) : Vec3C :=
  Complex.I • vectorHarmonicV (sphericalAngularHarmonic l m) x

lemma paperVectorHarmonicX_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicX l m x = Complex.I • vectorHarmonicV (sphericalAngularHarmonic l m) x := by
  rfl

@[simp] lemma paperVectorHarmonicX_apply (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicX l m x = Complex.I • vectorHarmonicV (sphericalAngularHarmonic l m) x := by
  rfl

/-- Origin value $\mathbf{X}_{lm}(0) = 0$. -/
theorem paperVectorHarmonicX_zero (l : ℕ) (m : ℤ) :
    paperVectorHarmonicX l m 0 = 0 := by simp

/-- Radial orthogonality $\hat{x} \cdot \mathbf{X}_{lm}(x) = 0$. -/
theorem dot_unitRadialNormal_paperVectorHarmonicX (l : ℕ) (m : ℤ) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ paperVectorHarmonicX l m x = 0 := by
  simp [dotProduct_smul]

/-- Positive radial homogeneity $\mathbf{X}_{lm}(c x) = \mathbf{X}_{lm}(x)$ for $c > 0$. -/
theorem paperVectorHarmonicX_smul_pos {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    paperVectorHarmonicX l m (c • x) = paperVectorHarmonicX l m x := by
  rw [paperVectorHarmonicX_def, vectorHarmonicV_smul_pos
    (isAngularHarmonic_sphericalAngularHarmonic hl hm) hc x, paperVectorHarmonicX_def]

/-- Spherical-coordinate formula for `paperVectorHarmonicX` matching Eq. `(eq:Xlm)` on
$\theta \in (0, \pi)$, $r > 0$. -/
theorem paperVectorHarmonicX_polar (l : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    paperVectorHarmonicX l m (r • sphericalUnitR θ φ) =
      ((degreeFactor l : ℂ)⁻¹ * (Complex.I)⁻¹) •
        (-(deriv (fun t ↦ sphericalHarmonic l m φ t) θ) •
            realToComplexVec (sphericalUnitPhi θ φ) +
          ((Real.sin θ : ℂ)⁻¹ * deriv (fun s ↦ sphericalHarmonic l m s θ) φ) •
            realToComplexVec (sphericalUnitTheta θ φ)) := by
  rw [paperVectorHarmonicX_def, vectorHarmonicV_def, vectorHarmonicU_def,
    sphericalAngularHarmonic_degree, unitRadialNormal_smul_sphericalUnitR hr,
    sphericalAngularHarmonic_surfGrad_polar l m hr hθ φ,
    LinearMap.map_smul, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
    ← realToComplexVec_crossProduct, ← realToComplexVec_crossProduct,
    cross_sphericalUnitR_sphericalUnitTheta, cross_sphericalUnitR_sphericalUnitPhi,
    realToComplexVec_neg]
  ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.inv_I]
  ring

/-- Second tangential paper vector harmonic $\mathbf{Z}_{lm}(\hat{x}) = \hat{r} \times
\mathbf{X}_{lm}(\hat{x})$ from Eq. `(eq:Zlm)`. -/
def paperVectorHarmonicZ (l : ℕ) (m : ℤ) (x : Vec3R) : Vec3C :=
  realToComplexVec (unitRadialNormal x) ⨯₃ paperVectorHarmonicX l m x

lemma paperVectorHarmonicZ_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicZ l m x =
      realToComplexVec (unitRadialNormal x) ⨯₃ paperVectorHarmonicX l m x := by rfl

@[simp] lemma paperVectorHarmonicZ_apply (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicZ l m x =
      realToComplexVec (unitRadialNormal x) ⨯₃ paperVectorHarmonicX l m x := by rfl

/-- Origin value $\mathbf{Z}_{lm}(0) = 0$. -/
theorem paperVectorHarmonicZ_zero (l : ℕ) (m : ℤ) :
    paperVectorHarmonicZ l m 0 = 0 := by simp

/-- Radial orthogonality $\hat{x} \cdot \mathbf{Z}_{lm}(x) = 0$. -/
theorem dot_unitRadialNormal_paperVectorHarmonicZ (l : ℕ) (m : ℤ) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⬝ᵥ paperVectorHarmonicZ l m x = 0 := by
  rw [paperVectorHarmonicZ_def, dot_self_cross]

/-- Bridge relating $\mathbf{Z}_{lm}$ to `Electromagnetism.vectorHarmonicU` for $1 \le l$,
$|m| \le l$, and $x \ne 0$: $\mathbf{Z}_{lm}(\hat{x}) = -i\, U_l^m(\hat{x})$. -/
theorem paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU {l : ℕ} {m : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) {x : Vec3R} (hx : x ≠ 0) :
    paperVectorHarmonicZ l m x =
      (-Complex.I) • vectorHarmonicU (sphericalAngularHarmonic l m) x := by
  rw [paperVectorHarmonicZ_def, paperVectorHarmonicX_def, LinearMap.map_smul,
    cross_unitRadialNormal_vectorHarmonicV (isAngularHarmonic_sphericalAngularHarmonic hl hm) hx,
    smul_neg, neg_smul]

/-- Positive radial homogeneity $\mathbf{Z}_{lm}(c x) = \mathbf{Z}_{lm}(x)$ for $c > 0$. -/
theorem paperVectorHarmonicZ_smul_pos {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    paperVectorHarmonicZ l m (c • x) = paperVectorHarmonicZ l m x := by
  rw [paperVectorHarmonicZ_def, unitRadialNormal_smul_pos hc,
    paperVectorHarmonicX_smul_pos hl hm hc, paperVectorHarmonicZ_def]

/-- Spherical-coordinate formula for `paperVectorHarmonicZ` matching Eq. `(eq:Zlm)` on
$\theta \in (0, \pi)$, $r > 0$. -/
theorem paperVectorHarmonicZ_polar {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    paperVectorHarmonicZ l m (r • sphericalUnitR θ φ) =
      ((degreeFactor l : ℂ)⁻¹ * (Complex.I)⁻¹) •
        (deriv (fun t ↦ sphericalHarmonic l m φ t) θ • realToComplexVec (sphericalUnitTheta θ φ) +
          ((Real.sin θ : ℂ)⁻¹ * deriv (fun s ↦ sphericalHarmonic l m s θ) φ) •
            realToComplexVec (sphericalUnitPhi θ φ)) := by
  have hx : r • sphericalUnitR θ φ ≠ 0 := smul_ne_zero hr.ne' fun h0 ↦ by
    have h1 := normSqR_sphericalUnitR θ φ
    rw [h0, normSqR_zero] at h1
    norm_num at h1
  rw [paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU hl hm hx, vectorHarmonicU_def,
    sphericalAngularHarmonic_degree, sphericalAngularHarmonic_surfGrad_polar l m hr hθ φ,
    smul_smul, show (-Complex.I) * (degreeFactor l : ℂ)⁻¹ =
      (degreeFactor l : ℂ)⁻¹ * (Complex.I)⁻¹ by simp [mul_comm]]

/-- Radial cross product identity $\hat{r} \times \mathbf{X}_{lm} = \mathbf{Z}_{lm}$. -/
theorem cross_unitRadialNormal_paperVectorHarmonicX (l : ℕ) (m : ℤ) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⨯₃ paperVectorHarmonicX l m x =
      paperVectorHarmonicZ l m x := by rfl

/-- Tangential duality identity $\hat{r} \times \mathbf{Z}_{lm} = -\mathbf{X}_{lm}$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem cross_unitRadialNormal_paperVectorHarmonicZ {l : ℕ} {m : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) {x : Vec3R} (hx : x ≠ 0) :
    realToComplexVec (unitRadialNormal x) ⨯₃ paperVectorHarmonicZ l m x =
      -paperVectorHarmonicX l m x := by
  rw [paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU hl hm hx, LinearMap.map_smul,
    cross_unitRadialNormal_vectorHarmonicU, paperVectorHarmonicX_def, neg_smul]

/-- Paper longitudinal radial vector spherical harmonic $\mathbf{Y}_{lm}(\hat{x}) =
Y_{lm}(\hat{x}) \hat{r}$ from Eq. `(eq:Ylm)`. -/
def paperVectorHarmonicY (l : ℕ) (m : ℤ) (x : Vec3R) : Vec3C :=
  radialHarmonicVec (sphericalAngularHarmonic l m) x

lemma paperVectorHarmonicY_def (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicY l m x = radialHarmonicVec (sphericalAngularHarmonic l m) x := by rfl

@[simp] lemma paperVectorHarmonicY_apply (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicY l m x = radialHarmonicVec (sphericalAngularHarmonic l m) x := by rfl

/-- Origin value $\mathbf{Y}_{lm}(0) = 0$. -/
theorem paperVectorHarmonicY_zero (l : ℕ) (m : ℤ) :
    paperVectorHarmonicY l m 0 = 0 := by simp

/-- Radial factorization $\mathbf{Y}_{lm}(x) = Y_{lm}(\hat{x}) \hat{x}$. -/
theorem paperVectorHarmonicY_eq_smul_unitRadialNormal (l : ℕ) (m : ℤ) (x : Vec3R) :
    paperVectorHarmonicY l m x = paperHarmonicY l m x • realToComplexVec (unitRadialNormal x) := by
  rw [paperVectorHarmonicY_def, radialHarmonicVec_def, paperHarmonicY_def]

/-- Vanishing radial cross product $\hat{x} \times \mathbf{Y}_{lm}(x) = 0$. -/
theorem cross_unitRadialNormal_paperVectorHarmonicY (l : ℕ) (m : ℤ) (x : Vec3R) :
    realToComplexVec (unitRadialNormal x) ⨯₃ paperVectorHarmonicY l m x = 0 := by
  simp

/-- Positive radial homogeneity $\mathbf{Y}_{lm}(c x) = \mathbf{Y}_{lm}(x)$ for $c > 0$. -/
theorem paperVectorHarmonicY_smul_pos {l : ℕ} {m : ℤ} (hl : 1 ≤ l) (hm : m.natAbs ≤ l)
    {c : ℝ} (hc : 0 < c) (x : Vec3R) :
    paperVectorHarmonicY l m (c • x) = paperVectorHarmonicY l m x :=
  radialHarmonicVec_smul_pos (isAngularHarmonic_sphericalAngularHarmonic hl hm) hc x

/-- Spherical-coordinate evaluation of `paperVectorHarmonicY` for $r > 0$ and
$\theta \in [0, \pi]$. -/
theorem paperVectorHarmonicY_polar (l : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Icc 0 π) (φ : ℝ) :
    paperVectorHarmonicY l m (r • sphericalUnitR θ φ) =
      sphericalHarmonic l m φ θ • realToComplexVec (sphericalUnitR θ φ) := by
  rw [paperVectorHarmonicY_eq_smul_unitRadialNormal, paperHarmonicY_polar l m hr hθ φ,
    unitRadialNormal_smul_sphericalUnitR hr]

/-! ### Smoothness and 3D Gradient of $Y_{lm}$ -/

private lemma contDiff_normSqR : ContDiff ℝ ⊤ normSqR := by
  have heq : normSqR = fun y : Vec3R ↦ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    ext y; rw [normSqR_eq_sum_sq]
  rw [heq]
  have hp (i : Fin 3) : ContDiff ℝ ⊤ (fun y : Vec3R ↦ y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  exact (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)

/-- Smoothness ($C^\infty$) of `euclidNormR` away from the origin. -/
theorem contDiffAt_euclidNormR {x : Vec3R} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ euclidNormR x :=
  (Real.contDiffAt_sqrt (normSqR_pos hx).ne').comp x contDiff_normSqR.contDiffAt

/-- Real Fréchet gradient differentiability for radial scalar functions at $x \ne 0$. -/
theorem differentiableAt_radial_comp {f : ℝ → ℂ} {f' : ℂ} {x : Vec3R} (hx : x ≠ 0)
    (hf : HasDerivAt f f' (euclidNormR x)) :
    DifferentiableAt ℝ (fun y ↦ f (euclidNormR y)) x :=
  (hf.hasFDerivAt.restrictScalars ℝ |>.comp x (hasFDerivAt_euclidNormR hx)).differentiableAt

/-- Exact 3D Cartesian gradient of a radial scalar function:
$\nabla(f(\|\cdot\|_2))(x) = f'(\|x\|_2) \hat{x}$ for $x \ne 0$. -/
theorem grad3DC_radial_comp {f : ℝ → ℂ} {f' : ℂ} {x : Vec3R} (hx : x ≠ 0)
    (hf : HasDerivAt f f' (euclidNormR x)) :
    grad3DC (fun y ↦ f (euclidNormR y)) x = f' • realToComplexVec (unitRadialNormal x) := by
  have hcomp := (hf.hasFDerivAt.restrictScalars ℝ).comp x (hasFDerivAt_euclidNormR hx)
  ext i
  rw [grad3DC_apply, partialDerivC_def]
  change fderiv ℝ (f ∘ euclidNormR) x (stdBasisR i) =
    (f' • realToComplexVec (unitRadialNormal x)) i
  rw [hcomp.fderiv]
  simp [stdBasisR_apply, unitRadialNormal_def, mul_comm]; ring

/-- Scalar real-variable derivative of $t \mapsto (t : \mathbb{C})^{-l}$ for $r \ne 0$. -/
theorem hasDerivAt_ofReal_inv_pow (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ l)⁻¹)
      (-(l : ℂ) * (r : ℂ)⁻¹ * ((r : ℂ) ^ l)⁻¹) r := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ l) ((l : ℂ) * (r : ℂ) ^ (l - 1)) r := by
    have hz := (hasDerivAt_pow l (r : ℂ)).comp_ofReal
    simpa [Function.comp_def] using hz
  have hne : (r : ℂ) ^ l ≠ 0 := pow_ne_zero l (Complex.ofReal_ne_zero.mpr hr)
  refine (hpow.inv hne).congr_deriv ?_
  rcases l with _ | l
  · simp
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ (r : ℂ) l]
    field_simp [hrC]

private lemma paperHarmonicY_eq_on_ne_zero (l : ℕ) (m : ℤ) {y : Vec3R} (hy : y ≠ 0) :
    paperHarmonicY l m y = ((euclidNormR y : ℂ) ^ l)⁻¹ * solidHarmonicEval l m y := by
  have hne : (euclidNormR y : ℂ) ^ l ≠ 0 :=
    pow_ne_zero l (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hy).ne')
  have hs := solidHarmonicEval_smul l m (euclidNormR y) (unitRadialNormal y)
  rw [euclidNormR_smul_unitRadialNormal] at hs
  rw [paperHarmonicY_apply, hs, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Smoothness ($C^\infty$) of `paperHarmonicY l m` away from the origin. -/
theorem contDiffAt_paperHarmonicY (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (paperHarmonicY l m) x := by
  have hnorm_cd : ContDiffAt ℝ ⊤ (fun y : Vec3R ↦ (euclidNormR y : ℂ) ^ l) x :=
    (Complex.ofRealCLM.contDiff.comp_contDiffAt x (contDiffAt_euclidNormR hx)).pow l
  have hne : (euclidNormR x : ℂ) ^ l ≠ 0 :=
    pow_ne_zero l (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne')
  have hprod : ContDiffAt ℝ ⊤
      (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ l)⁻¹ * solidHarmonicEval l m y) x :=
    (hnorm_cd.inv hne).mul (contDiff_solidHarmonicEval l m).contDiffAt
  have hev : (fun y : Vec3R ↦ ((euclidNormR y : ℂ) ^ l)⁻¹ * solidHarmonicEval l m y) =ᶠ[𝓝 x]
      paperHarmonicY l m := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (paperHarmonicY_eq_on_ne_zero l m hy).symm
  exact hprod.congr_of_eventuallyEq hev.symm

/-- Differentiability of `paperHarmonicY l m` at every $x \ne 0$. -/
theorem differentiableAt_paperHarmonicY (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    DifferentiableAt ℝ (paperHarmonicY l m) x :=
  (contDiffAt_paperHarmonicY l m hx).differentiableAt (by simp)

/-- Exact 3D Cartesian gradient of `paperHarmonicY l m` away from the origin:
$\nabla Y_{lm}(x) = \|x\|_2^{-1} \mathrm{Grad}\, Y_{lm}(\hat{x})$. -/
theorem grad3DC_paperHarmonicY (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    grad3DC (paperHarmonicY l m) x =
      (euclidNormR x : ℂ)⁻¹ • (sphericalAngularHarmonic l m).surfGrad x := by
  have hr : euclidNormR x ≠ 0 := (euclidNormR_pos hx).ne'
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hev : paperHarmonicY l m =ᶠ[𝓝 x]
      fun y ↦ ((euclidNormR y : ℂ) ^ l)⁻¹ * solidHarmonicEval l m y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact paperHarmonicY_eq_on_ne_zero l m hy
  have hf1 : DifferentiableAt ℝ (fun y ↦ ((euclidNormR y : ℂ) ^ l)⁻¹) x :=
    differentiableAt_radial_comp hx (hasDerivAt_ofReal_inv_pow l hr)
  have hf2 : DifferentiableAt ℝ (solidHarmonicEval l m) x :=
    (contDiff_solidHarmonicEval l m).differentiable (by simp) x
  have hgrad1 := grad3DC_radial_comp hx (hasDerivAt_ofReal_inv_pow l hr)
  have hprod : grad3DC (fun y ↦ ((euclidNormR y : ℂ) ^ l)⁻¹ * solidHarmonicEval l m y) x =
      solidHarmonicEval l m x • grad3DC (fun y ↦ ((euclidNormR y : ℂ) ^ l)⁻¹) x +
        ((euclidNormR x : ℂ) ^ l)⁻¹ • grad3DC (solidHarmonicEval l m) x := by
    ext i
    rw [grad3DC_apply, partialDerivC_smul_field hf1 hf2 i]
    simp [grad3DC_apply]; ring
  have hx_eq : x = euclidNormR x • unitRadialNormal x := (euclidNormR_smul_unitRadialNormal x).symm
  have hphi_smul : solidHarmonicEval l m x =
      (euclidNormR x : ℂ) ^ l * solidHarmonicEval l m (unitRadialNormal x) := by
    conv_lhs => rw [hx_eq, solidHarmonicEval_smul]
  have hgrad_smul : grad3DC (solidHarmonicEval l m) x =
      (euclidNormR x : ℂ) ^ (l - 1) • grad3DC (solidHarmonicEval l m) (unitRadialNormal x) := by
    conv_lhs => rw [hx_eq, grad3DC_solidHarmonicEval_smul]
  rw [show grad3DC (paperHarmonicY l m) x =
      grad3DC (fun y ↦ ((euclidNormR y : ℂ) ^ l)⁻¹ * solidHarmonicEval l m y) x from by
      ext i; exact partialDerivC_congr_nhds hev i,
    hprod, hgrad1, hphi_smul, hgrad_smul, sphericalAngularHarmonic_surfGrad_of_ne_zero l m hx]
  rcases l with _ | l
  · have h0 : solidHarmonicEval 0 m = fun _ ↦ solidHarmonicEval 0 m 0 :=
      funext fun y ↦ by simpa using (solidHarmonicEval_smul 0 m 0 y).symm
    have hg0 (y : Vec3R) : grad3DC (solidHarmonicEval 0 m) y = 0 := by
      ext i; rw [grad3DC_apply, partialDerivC_def, h0]; simp
    simp [hg0]
  · rw [Nat.add_sub_cancel]
    have hpow : ((euclidNormR x : ℂ) ^ (l + 1))⁻¹ * (euclidNormR x : ℂ) ^ l =
        (euclidNormR x : ℂ)⁻¹ := by
      rw [pow_succ]; field_simp [hrC]
    have hpow2 : ((euclidNormR x : ℂ) ^ (l + 1))⁻¹ * (euclidNormR x : ℂ) ^ (l + 1) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ hrC)
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc ((euclidNormR x : ℂ) ^ (l + 1) * solidHarmonicEval (l + 1) m (unitRadialNormal x)) *
          (-((l : ℂ) + 1) * (euclidNormR x : ℂ)⁻¹ * ((euclidNormR x : ℂ) ^ (l + 1))⁻¹ *
            realToComplexVec (unitRadialNormal x) i) +
          ((euclidNormR x : ℂ) ^ (l + 1))⁻¹ *
            ((euclidNormR x : ℂ) ^ l * grad3DC (solidHarmonicEval (l + 1) m) (unitRadialNormal x) i)
      _ = (euclidNormR x : ℂ)⁻¹ *
            (grad3DC (solidHarmonicEval (l + 1) m) (unitRadialNormal x) i -
              ((l : ℂ) + 1) * solidHarmonicEval (l + 1) m (unitRadialNormal x) *
                realToComplexVec (unitRadialNormal x) i) := by
          linear_combination -((euclidNormR x : ℂ)⁻¹ * ((l : ℂ) + 1) *
            solidHarmonicEval (l + 1) m (unitRadialNormal x) *
            realToComplexVec (unitRadialNormal x) i) * hpow2 +
            grad3DC (solidHarmonicEval (l + 1) m) (unitRadialNormal x) i * hpow

/-- Exact sign discrepancy in Eq. `(eq:Xlm)` (lines 162 vs. 164--167):
$\frac{1}{\sqrt{l(l+1)} i} (\mathbf{r} \times \nabla) Y_{lm} = -\mathbf{X}_{lm}$ on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem paperVectorHarmonicX_eq_neg_cross_grad_paperHarmonicY (l : ℕ) (m : ℤ) {x : Vec3R}
    (hx : x ≠ 0) :
    ((degreeFactor l : ℂ)⁻¹ * (Complex.I)⁻¹) •
        (realToComplexVec x ⨯₃ grad3DC (paperHarmonicY l m) x) =
      -paperVectorHarmonicX l m x := by
  have hrC : (euclidNormR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'
  have hx_eq : realToComplexVec x =
      (euclidNormR x : ℂ) • realToComplexVec (unitRadialNormal x) := by
    conv_lhs => rw [← euclidNormR_smul_unitRadialNormal x, realToComplexVec_smul]
  rw [hx_eq, grad3DC_paperHarmonicY l m hx, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul,
    smul_smul, mul_assoc, mul_inv_cancel₀ hrC, mul_one]
  rw [paperVectorHarmonicX_def, vectorHarmonicV_def, vectorHarmonicU_def,
    sphericalAngularHarmonic_degree, LinearMap.map_smul, smul_smul, Complex.inv_I,
    mul_neg, neg_smul, mul_comm (Complex.I) _]

end Papers.arxiv_2512_18486

end
