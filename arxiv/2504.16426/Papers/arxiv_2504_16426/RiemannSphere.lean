module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Riemann Sphere, Stereographic Projection, and Kähler Symplectic Structure

This module formalizes the stereographic identification $S^2 \simeq \mathbb{C}\text{P}^1$
(Figure 1), the scaled Fubini–Study symplectic form
$\Omega = \frac{2i\, dz \wedge d\bar{z}}{(1 + z\bar{z})^2} = 4\pi \omega_{\mathrm{FS}}$, its
pullback along stereographic projection, the orientation-reversing
conjugation symmetry $z \mapsto \bar{z}$, the area integral $\int_{\mathbb{C}\text{P}^1} \Omega =
4\pi$ (together with `erratum_cp1_chern_integral` refuting `(i/2π) ∫ Ω = 2π`), and the complex
canonical observables $u_1, u_2, u_3$ from Section 3.1 of `arXiv:2504.16426v1`.
-/

public section

open Complex Metric Set Filter Function ComplexConjugate TauCeti
open scoped Manifold Topology ContDiff EuclideanSpace Real TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2504_16426

/-! ### 1. Stereographic projection and Figure 1 ray collinearity -/

/-- Canonical embedding `ℂ → OnePoint ℂ` is real-analytic. -/
theorem contMDiff_onePoint_coe_real :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω ((↑) : ℂ → OnePoint ℂ) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ

/-- Inverted chart inverse `OnePoint.invChart.symm : ℂ → OnePoint ℂ` is real-analytic. -/
theorem contMDiff_onePoint_invChart_symm_real :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (OnePoint.invChart.symm : ℂ → OnePoint ℂ) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ

/-- The north pole `(0, 0, 1)` on the unit two-sphere `S² ⊂ ℝ³`. -/
def northPoleS2 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩

/-- Definitional formula for `northPoleS2`. -/
theorem northPoleS2_def : (northPoleS2 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] := by rfl

/-- Coordinate access on `northPoleS2`. -/
@[simp]
theorem northPoleS2_coe : (northPoleS2 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] := by rfl

private lemma mem_orthogonal_northPoleS2 (z : ℂ) :
    (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      (ℝ ∙ (northPoleS2 : EuclideanSpace ℝ (Fin 3)))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    congrArg WithLp.ofLp northPoleS2_coe]
  simp [dotProduct, Fin.sum_univ_three]

/-- Real linear isometry identifying `ℂ` with the equatorial tangent plane `(ℝ ∙ N)ᗮ ⊂ ℝ³`. -/
def equatorPlaneIso : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ (northPoleS2 : EuclideanSpace ℝ (Fin 3)))ᗮ where
  toFun z := ⟨!₂[z.re, z.im, 0], mem_orthogonal_northPoleS2 z⟩
  invFun w := ⟨(w : EuclideanSpace ℝ (Fin 3)) 0, (w : EuclideanSpace ℝ (Fin 3)) 1⟩
  left_inv _ := Complex.ext rfl rfl
  right_inv w := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    rw [EuclideanSpace.inner_eq_star_dotProduct, congrArg WithLp.ofLp northPoleS2_coe] at h
    have hw : (w : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h
    apply Subtype.ext; ext i; fin_cases i <;> simp [hw]
  map_add' _ _ := by apply Subtype.ext; ext i; fin_cases i <;> simp
  map_smul' _ _ := by apply Subtype.ext; ext i; fin_cases i <;> simp
  norm_map' z := by
    change ‖(!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖z‖
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]; simp [Fin.sum_univ_three]

/-- Definitional formula for `equatorPlaneIso`. -/
theorem equatorPlaneIso_def (z : ℂ) :
    (equatorPlaneIso z : EuclideanSpace ℝ (Fin 3)) = !₂[z.re, z.im, 0] := by rfl

/-- Coordinate access for `equatorPlaneIso`. -/
@[simp]
theorem coe_equatorPlaneIso (z : ℂ) :
    (equatorPlaneIso z : EuclideanSpace ℝ (Fin 3)) = !₂[z.re, z.im, 0] := by rfl

/-- Coordinate access for `equatorPlaneIso.symm`. -/
@[simp]
theorem equatorPlaneIso_symm_apply
    (w : (ℝ ∙ (northPoleS2 : EuclideanSpace ℝ (Fin 3)))ᗮ) :
    equatorPlaneIso.symm w =
      ⟨(w : EuclideanSpace ℝ (Fin 3)) 0, (w : EuclideanSpace ℝ (Fin 3)) 1⟩ := by rfl

/-- Real-analytic stereographic diffeomorphism from `OnePoint ℂ` onto `S² ⊂ ℝ³` sending `∞` to
the north pole `(0, 0, 1)`. -/
def stereoDiffeomorph :
    OnePoint ℂ ≃ₘ^ω⟮𝓘(ℝ, ℂ), 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  OnePoint.diffeomorphSphere northPoleS2 equatorPlaneIso

/-- Definitional equality for `stereoDiffeomorph`. -/
theorem stereoDiffeomorph_def :
    stereoDiffeomorph = OnePoint.diffeomorphSphere northPoleS2 equatorPlaneIso := by rfl

/-- `stereoDiffeomorph` sends `∞` to the north pole `(0, 0, 1)`. -/
@[simp]
theorem stereoDiffeomorph_infty :
    stereoDiffeomorph (OnePoint.infty : OnePoint ℂ) = northPoleS2 :=
  OnePoint.diffeomorphSphere_infty northPoleS2 equatorPlaneIso

/-- `stereoDiffeomorph` sends `0` to the south pole `(0, 0, -1)`. -/
@[simp]
theorem stereoDiffeomorph_zero : stereoDiffeomorph ((0 : ℂ) : OnePoint ℂ) = -northPoleS2 :=
  OnePoint.diffeomorphSphere_zero northPoleS2 equatorPlaneIso

/-- Explicit Cartesian coordinates of `stereoDiffeomorph` at a finite complex point `z`. -/
@[simp]
theorem coe_stereoDiffeomorph_coe (z : ℂ) :
    (stereoDiffeomorph (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[2 * z.re / (1 + z.re ^ 2 + z.im ^ 2),
         2 * z.im / (1 + z.re ^ 2 + z.im ^ 2),
         (z.re ^ 2 + z.im ^ 2 - 1) / (1 + z.re ^ 2 + z.im ^ 2)] := by
  rw [stereoDiffeomorph_def, OnePoint.coe_diffeomorphSphere_coe, coe_equatorPlaneIso,
    northPoleS2_coe]
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  ext i; fin_cases i <;> simp [hz] <;> ring

/-- Figure 1 ray collinearity: for any `z : ℂ`, `stereoDiffeomorph z`,
the north pole `N = (0, 0, 1)`, and `(z.re, z.im, 0)` on the equatorial plane `x₃ = 0` are
collinear along the stereographic ray from `N`. -/
theorem stereoDiffeomorph_collinear (z : ℂ) :
    (stereoDiffeomorph (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)) -
        (northPoleS2 : EuclideanSpace ℝ (Fin 3)) =
      (2 / (1 + ‖z‖ ^ 2)) •
        ((!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) -
          (northPoleS2 : EuclideanSpace ℝ (Fin 3))) := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd : 1 + z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  rw [coe_stereoDiffeomorph_coe, northPoleS2_coe, hz]
  ext i; fin_cases i <;> simp <;> field_simp <;> ring

/-- Spherical coordinate parametrization `z = cot(θ / 2) exp(i φ)` maps under `stereoDiffeomorph`
to `(sin θ cos φ, sin θ sin φ, cos θ)` for `0 < θ ≤ π`. -/
theorem stereoDiffeomorph_spherical {θ φ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    (stereoDiffeomorph
        (((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) *
          Complex.exp ((φ : ℂ) * Complex.I)) :
        EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  set c := Real.cos (θ / 2); set s := Real.sin (θ / 2)
  have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hsin : Real.sin θ = 2 * s * c := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul' (θ / 2)
  set z : ℂ := ((c / s : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hre : z.re = (c / s) * Real.cos φ := by
    simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : z.im = (c / s) * Real.sin φ := by
    simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hden : 1 + z.re ^ 2 + z.im ^ 2 = s⁻¹ ^ 2 := by
    rw [hre, him, show 1 + (c / s * Real.cos φ) ^ 2 + (c / s * Real.sin φ) ^ 2 =
      1 + (c / s) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) by ring, htrig, mul_one]
    field_simp; rw [add_comm, hcs]
  rw [coe_stereoDiffeomorph_coe, hden, hre, him, hsin, hcos]
  ext i; fin_cases i
  · dsimp only [PiLp.toLp_apply]; change 2 * (c / s * Real.cos φ) / s⁻¹ ^ 2 = 2 * s * c * Real.cos φ
    field_simp
  · dsimp only [PiLp.toLp_apply]; change 2 * (c / s * Real.sin φ) / s⁻¹ ^ 2 = 2 * s * c * Real.sin φ
    field_simp
  · dsimp only [PiLp.toLp_apply]
    change ((c / s * Real.cos φ) ^ 2 + (c / s * Real.sin φ) ^ 2 - 1) / s⁻¹ ^ 2 = c ^ 2 - s ^ 2
    rw [show (c / s * Real.cos φ) ^ 2 + (c / s * Real.sin φ) ^ 2 - 1 =
      (c / s) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) - 1 by ring, htrig, mul_one]; field_simp

/-! ### 2. Symplectic form, area pullback, conjugation symmetry, and integral -/

/-- The symplectic two-form `Ω = 4π ω_FS = (2i dz ∧ dz̄) / (1 + z z̄)²` on `OnePoint ℂ`. -/
def cp1SymplecticForm : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) :=
  (4 * Real.pi) • OnePoint.fubiniStudyForm

/-- Definitional formula for `cp1SymplecticForm`. -/
theorem cp1SymplecticForm_def :
    cp1SymplecticForm = (4 * Real.pi) • OnePoint.fubiniStudyForm := by rfl

/-- Evaluation of `cp1SymplecticForm` at a finite point `z` in the affine chart. -/
@[simp]
theorem eval₂_cp1SymplecticForm_coe (z v w : ℂ) :
    SmoothBundleForm.eval₂ cp1SymplecticForm (z : OnePoint ℂ) v w =
      4 / (1 + ‖z‖ ^ 2) ^ 2 * (conj v * w).im := by
  refine (SmoothForm.eval₂_smul (4 * Real.pi) OnePoint.fubiniStudyForm
    (z : OnePoint ℂ) v w).trans ?_
  rw [OnePoint.eval₂_fubiniStudyForm_coe, OnePoint.fubiniStudyDensity_def, smul_eq_mul,
    ← mul_assoc]; congr 1; field_simp

/-- Complex wedge formula `\label{SympFormCP1}`: `2i (dz ∧ dz̄)(v, w) / (1 + z z̄)² = Ω_z(v, w)`. -/
theorem two_mul_I_wedge_dz_dzbar (z v w : ℂ) :
    2 * Complex.I * (v * conj w - w * conj v) / (1 + z * conj z) ^ 2 =
      ((SmoothBundleForm.eval₂ cp1SymplecticForm (z : OnePoint ℂ) v w : ℝ) : ℂ) := by
  rw [eval₂_cp1SymplecticForm_coe, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  have hnum : 2 * Complex.I * (v * conj w - w * conj v) =
      4 * ((conj v * w).im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [hnum]; ring

/-- Evaluation of `cp1SymplecticForm` at `∞` in the inverted chart. -/
@[simp]
theorem eval₂_cp1SymplecticForm_infty (v w : ℂ) :
    SmoothBundleForm.eval₂ cp1SymplecticForm (OnePoint.infty : OnePoint ℂ) v w =
      4 * (conj v * w).im := by
  refine (SmoothForm.eval₂_smul (4 * Real.pi) OnePoint.fubiniStudyForm
    (OnePoint.infty : OnePoint ℂ) v w).trans ?_
  rw [OnePoint.eval₂_fubiniStudyForm_infty, smul_eq_mul, ← mul_assoc]; congr 1; field_simp

/-- `cp1SymplecticForm` is a symplectic form on `OnePoint ℂ`. -/
theorem isSymplectic_cp1SymplecticForm : cp1SymplecticForm.IsSymplectic :=
  OnePoint.isSymplectic_fubiniStudyForm.smul (4 * Real.pi) (by positivity)

/-- Derivative of the finite-chart stereographic coordinate map `ℂ → ℝ³`. -/
theorem hasFDerivAt_stereoCoord (z : ℂ) :
    let d : ℝ := 1 + z.re ^ 2 + z.im ^ 2
    let dd : ℂ →L[ℝ] ℝ := (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM
    HasFDerivAt (fun w : ℂ ↦ (stereoDiffeomorph (w : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(-(2 * z.re / d ^ 2)) • dd + (2 / d) • Complex.reCLM,
            (-(2 * z.im / d ^ 2)) • dd + (2 / d) • Complex.imCLM,
            (2 / d ^ 2) • dd])) z := by
  let d : ℂ → ℝ := fun w ↦ 1 + w.re ^ 2 + w.im ^ 2
  let dd : ℂ →L[ℝ] ℝ := (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM
  have hd : (0 : ℝ) < d z := by dsimp [d]; positivity
  have hdd : HasFDerivAt d dd z := by
    refine (((hasFDerivAt_const (1 : ℝ) z).add ((Complex.reCLM.hasFDerivAt (x := z)).pow 2)).add
      ((Complex.imCLM.hasFDerivAt (x := z)).pow 2)).congr_fderiv ?_
    ext v; simp [dd, Complex.reCLM_apply, Complex.imCLM_apply]
  have hinv := (hasDerivAt_inv hd.ne').hasFDerivAt.comp z hdd
  have h0 : HasFDerivAt (fun w : ℂ ↦ 2 * w.re / d w)
      ((-(2 * z.re / d z ^ 2)) • dd + (2 / d z) • Complex.reCLM) z := by
    rw [show (fun w : ℂ ↦ 2 * w.re / d w) = fun w ↦ (2 * w.re) * (d w)⁻¹ from
      funext fun w ↦ div_eq_mul_inv _ _]
    refine (((Complex.reCLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)).mul hinv).congr_fderiv ?_
    ext v; simp [d, dd, Complex.reCLM_apply]; field_simp [hd.ne']
  have h1 : HasFDerivAt (fun w : ℂ ↦ 2 * w.im / d w)
      ((-(2 * z.im / d z ^ 2)) • dd + (2 / d z) • Complex.imCLM) z := by
    rw [show (fun w : ℂ ↦ 2 * w.im / d w) = fun w ↦ (2 * w.im) * (d w)⁻¹ from
      funext fun w ↦ div_eq_mul_inv _ _]
    refine (((Complex.imCLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)).mul hinv).congr_fderiv ?_
    ext v; simp [d, dd, Complex.imCLM_apply]; field_simp [hd.ne']
  have h2 : HasFDerivAt (fun w : ℂ ↦ (w.re ^ 2 + w.im ^ 2 - 1) / d w)
      ((2 / d z ^ 2) • dd) z := by
    rw [show (fun w : ℂ ↦ (w.re ^ 2 + w.im ^ 2 - 1) / d w) = fun w ↦ 1 - 2 * (d w)⁻¹ from
      funext fun w ↦ by
        have hw : d w ≠ 0 := by dsimp [d]; positivity
        dsimp [d]; field_simp; ring]
    exact ((hasFDerivAt_const (1 : ℝ) z).sub (hinv.const_mul (2 : ℝ))).congr_fderiv
      (by ext v; simp [d, dd]; ring)
  have hpi : HasFDerivAt
      (fun w : ℂ ↦ ![2 * w.re / d w, 2 * w.im / d w, (w.re ^ 2 + w.im ^ 2 - 1) / d w])
      (ContinuousLinearMap.pi
        ![(-(2 * z.re / d z ^ 2)) • dd + (2 / d z) • Complex.reCLM,
          (-(2 * z.im / d z ^ 2)) • dd + (2 / d z) • Complex.imCLM,
          (2 / d z ^ 2) • dd]) z :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  rw [show (fun w : ℂ ↦ (stereoDiffeomorph (w : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
        fun w : ℂ ↦ ![2 * w.re / d w, 2 * w.im / d w, (w.re ^ 2 + w.im ^ 2 - 1) / d w] from
      funext fun w ↦ by rw [coe_stereoDiffeomorph_coe]; rfl]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp z hpi

/-- Partial derivatives of `stereoDiffeomorph` along `1` and `i`. -/
theorem fderiv_stereoCoord_one_and_I (z : ℂ) :
    let d : ℝ := 1 + z.re ^ 2 + z.im ^ 2
    (fderiv ℝ (fun u : ℂ ↦ (stereoDiffeomorph (u : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))) z 1 :
        EuclideanSpace ℝ (Fin 3)) =
      !₂[2 * (1 - z.re ^ 2 + z.im ^ 2) / d ^ 2, -4 * z.re * z.im / d ^ 2, 4 * z.re / d ^ 2] ∧
    (fderiv ℝ (fun u : ℂ ↦ (stereoDiffeomorph (u : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3))) z
        Complex.I : EuclideanSpace ℝ (Fin 3)) =
      !₂[-4 * z.re * z.im / d ^ 2, 2 * (1 + z.re ^ 2 - z.im ^ 2) / d ^ 2, 4 * z.im / d ^ 2] := by
  have hd : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
  rw [(hasFDerivAt_stereoCoord z).fderiv]
  constructor <;> (
    ext i; fin_cases i <;>
      · simp [Complex.reCLM_apply, Complex.imCLM_apply]; field_simp; ring)

/-- Pullback of the round sphere area form `TauCeti.sphereAreaForm` along `stereoDiffeomorph`
equals `-cp1SymplecticForm` (north-pole stereographic projection is orientation-reversing). -/
theorem mpullback_stereoDiffeomorph_sphereAreaForm :
    SmoothForm.mpullback stereoDiffeomorph (stereoDiffeomorph.contMDiff.of_le le_top)
        TauCeti.sphereAreaForm = -cp1SymplecticForm := by
  refine SmoothBundleForm.eq_of_forall_mem_dense OnePoint.denseRange_coe ?_
  rintro _ ⟨z, rfl⟩; refine SmoothBundleForm.apply_eq_of_eval₂_eq fun (v w : ℂ) ↦ ?_
  have hcomp (a : ℂ) :
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          (stereoDiffeomorph (z : OnePoint ℂ))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) stereoDiffeomorph (z : OnePoint ℂ) a) =
        fderiv ℝ (fun u : ℂ ↦ (stereoDiffeomorph (u : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)))
          z a := by
    rw [← mvfderiv_comp_apply (z : OnePoint ℂ)
        ((contMDiff_coe_sphere _).mdifferentiableAt one_ne_zero)
        (stereoDiffeomorph.mdifferentiable (by simp) _) a,
      TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L a) (congrArg₂ (fderiv ℝ)
      (funext fun u ↦ by simp [OnePoint.chartAt_coe, OnePoint.affineChart_symm_apply])
      (by simp [OnePoint.chartAt_coe]))
  have heval1I :
      SmoothBundleForm.eval₂
          (SmoothForm.mpullback stereoDiffeomorph (stereoDiffeomorph.contMDiff.of_le le_top)
            TauCeti.sphereAreaForm) (z : OnePoint ℂ) (1 : ℂ) Complex.I =
        SmoothBundleForm.eval₂ (-cp1SymplecticForm) (z : OnePoint ℂ) (1 : ℂ) Complex.I := by
    refine (SmoothForm.eval₂_mpullback stereoDiffeomorph (stereoDiffeomorph.contMDiff.of_le le_top)
      TauCeti.sphereAreaForm (z : OnePoint ℂ) (1 : ℂ) Complex.I).trans ?_
    obtain ⟨h1, hI⟩ := fderiv_stereoCoord_one_and_I z
    rw [TauCeti.eval₂_sphereAreaForm, hcomp 1, hcomp Complex.I, h1, hI]
    refine Eq.trans ?_ (SmoothBundleForm.eval₂_neg cp1SymplecticForm (z : OnePoint ℂ)
      (1 : ℂ) Complex.I).symm
    rw [eval₂_cp1SymplecticForm_coe, coe_stereoDiffeomorph_coe,
      show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    simp [_root_.crossProduct, dotProduct, Fin.sum_univ_three]
    have hpos : (0 : ℝ) < 1 + z.re ^ 2 + z.im ^ 2 := by positivity
    field_simp; ring
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have hLHS := SmoothTwoForm.eval₂_smul_add_smul
    (SmoothForm.mpullback stereoDiffeomorph (stereoDiffeomorph.contMDiff.of_le le_top)
      TauCeti.sphereAreaForm) (z : OnePoint ℂ) (1 : ℂ) Complex.I v.re v.im w.re w.im
  have hRHS := SmoothTwoForm.eval₂_smul_add_smul
    (-cp1SymplecticForm) (z : OnePoint ℂ) (1 : ℂ) Complex.I v.re v.im w.re w.im
  exact (congrArg₂ (SmoothBundleForm.eval₂ _ (z : OnePoint ℂ)) hv hw).trans
    (hLHS.trans ((congrArg ((v.re * w.im - v.im * w.re) * ·) heval1I).trans
      (hRHS.symm.trans (congrArg₂ (SmoothBundleForm.eval₂ _ (z : OnePoint ℂ)) hv hw).symm)))

private lemma contMDiff_conjOnePointFun :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω
      (Complex.conjCLE.toHomeomorph.onePointCongr : OnePoint ℂ → OnePoint ℂ) := by
  intro x; induction x using OnePoint.rec with
  | coe z =>
    have hmem : (z : OnePoint ℂ) ∈
        (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.affineChart_source]; simp
    refine ((contMDiff_onePoint_coe_real _).comp (z : OnePoint ℂ)
      ((Complex.conjCLE.contDiff.contMDiff _).comp _
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inl rfl))
          hmem))).congr_of_eventuallyEq ?_
    filter_upwards [OnePoint.affineChart.open_source.mem_nhds hmem] with y hy
    induction y using OnePoint.rec with
    | infty => rw [OnePoint.affineChart_source] at hy; exact absurd rfl hy
    | coe w => simp [OnePoint.affineChart_coe]
  | infty =>
    have hmem : (OnePoint.infty : OnePoint ℂ) ∈
        (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
      rw [OnePoint.invChart_source]; simp
    refine ((contMDiff_onePoint_invChart_symm_real _).comp _
      ((Complex.conjCLE.contDiff.contMDiff _).comp _
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inr rfl))
          hmem))).congr_of_eventuallyEq ?_
    filter_upwards [OnePoint.invChart.open_source.mem_nhds hmem] with y hy
    induction y using OnePoint.rec with
    | infty => simp [OnePoint.invChart_infty, OnePoint.invChart_symm_zero]
    | coe w =>
      have hw : w ≠ 0 := by rw [OnePoint.invChart_source] at hy; simpa using hy
      change ((conj w : ℂ) : OnePoint ℂ) =
        OnePoint.invChart.symm (conj (OnePoint.invChart (w : OnePoint ℂ)))
      rw [OnePoint.invChart_coe, map_inv₀,
        OnePoint.invChart_symm_of_ne_zero (inv_ne_zero (by simpa using hw)), inv_inv]

/-- Complex conjugation `z ↦ conj z` as a real-analytic diffeomorphism of `OnePoint ℂ`. -/
def conjOnePoint : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ where
  toEquiv := Complex.conjCLE.toHomeomorph.onePointCongr.toEquiv
  contMDiff_toFun := contMDiff_conjOnePointFun
  contMDiff_invFun := by
    have hsymm : ⇑Complex.conjCLE.toHomeomorph.onePointCongr.symm =
        ⇑Complex.conjCLE.toHomeomorph.onePointCongr := funext fun x ↦ by
      induction x using OnePoint.rec <;> simp [ContinuousLinearEquiv.symm_apply_eq]
    simpa [hsymm] using contMDiff_conjOnePointFun

/-- Definitional formula for `conjOnePoint`. -/
theorem conjOnePoint_def :
    (conjOnePoint : OnePoint ℂ → OnePoint ℂ) = Complex.conjCLE.toHomeomorph.onePointCongr := by rfl

/-- `conjOnePoint` maps `z : ℂ` to `conj z`. -/
@[simp]
theorem conjOnePoint_coe (z : ℂ) :
    conjOnePoint (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := by simp [conjOnePoint_def]

/-- `conjOnePoint` fixes `∞`. -/
@[simp]
theorem conjOnePoint_infty :
    conjOnePoint (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by simp [conjOnePoint_def]

/-- `conjOnePoint` is an involution. -/
@[simp]
theorem conjOnePoint_conjOnePoint (x : OnePoint ℂ) : conjOnePoint (conjOnePoint x) = x := by
  induction x using OnePoint.rec <;> simp

/-- Complex conjugation `z ↦ conj z` reverses the symplectic form: `conj^* Ω = -Ω`. -/
theorem mpullback_conjOnePoint_cp1SymplecticForm :
    SmoothForm.mpullback conjOnePoint (conjOnePoint.contMDiff.of_le le_top) cp1SymplecticForm =
      -cp1SymplecticForm := by
  refine SmoothBundleForm.eq_of_forall_mem_dense OnePoint.denseRange_coe ?_
  rintro _ ⟨z, rfl⟩; refine SmoothBundleForm.apply_eq_of_eval₂_eq fun (v w : ℂ) ↦ ?_
  have hdf (a : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjOnePoint (z : OnePoint ℂ) a = conj a := by
    rw [(conjOnePoint.mdifferentiable (by simp) _).mfderiv_eq_fderiv_extChartAt_conj
        (conjOnePoint_coe z),
      show (extChartAt 𝓘(ℝ, ℂ) ((conj z : ℂ) : OnePoint ℂ) ∘ conjOnePoint ∘
        (extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)).symm : ℂ → ℂ) = Complex.conjCLE from
        funext fun u ↦ by simp [OnePoint.chartAt_coe, OnePoint.affineChart_symm_apply],
      show extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z by simp [OnePoint.chartAt_coe],
      (Complex.conjCLE.hasFDerivAt (x := z)).fderiv]; rfl
  refine (SmoothForm.eval₂_mpullback conjOnePoint _ cp1SymplecticForm
    (z : OnePoint ℂ) v w).trans ?_
  change SmoothBundleForm.eval₂ cp1SymplecticForm (conjOnePoint ↑z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
    conjOnePoint ↑z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) conjOnePoint ↑z w) =
    SmoothBundleForm.eval₂ (-cp1SymplecticForm) (z : OnePoint ℂ) v w
  rw [hdf v, hdf w, conjOnePoint_coe, eval₂_cp1SymplecticForm_coe]
  refine Eq.trans ?_ (SmoothBundleForm.eval₂_neg cp1SymplecticForm (z : OnePoint ℂ) v w).symm
  rw [eval₂_cp1SymplecticForm_coe, Complex.norm_conj,
    show (conj (conj v) * conj w).im = -(conj v * w).im by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring]
  ring

/-- Transition on the equator (`main.tex:336`): for `z ≠ 0`, `z⁻¹ = conj z` iff `‖z‖ = 1`. -/
theorem inv_eq_conj_iff_norm_eq_one {z : ℂ} (hz : z ≠ 0) : z⁻¹ = conj z ↔ ‖z‖ = 1 := by
  constructor
  · intro h
    have hm : z * conj z = 1 := by rw [← h, mul_inv_cancel₀ hz]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
    have hsq : ‖z‖ ^ 2 = 1 := by exact_mod_cast hm
    nlinarith [norm_nonneg z]
  · intro h
    have hm : conj z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
    exact inv_eq_of_mul_eq_one_left hm

/-- The affine integral of the density of `cp1SymplecticForm` over `ℂ` equals `4 * π`. -/
theorem integral_cp1SymplecticDensity :
    ∫ z : ℂ, 4 / (1 + ‖z‖ ^ 2) ^ 2 = 4 * Real.pi := by
  rw [show (fun z : ℂ ↦ 4 / (1 + ‖z‖ ^ 2) ^ 2) =
      fun z ↦ (4 * Real.pi) * OnePoint.fubiniStudyDensity z
      from funext fun z ↦ by rw [OnePoint.fubiniStudyDensity_def]; field_simp,
    MeasureTheory.integral_const_mul, OnePoint.integral_fubiniStudyDensity, mul_one]

/-- Erratum witness for the Chern-number remark in Section 3.1: `(i / (2π)) ∫_{ℂ} Ω = 2i ≠ 2π`. -/
theorem erratum_cp1_chern_integral :
    (Complex.I / (2 * Real.pi)) * ((∫ z : ℂ, 4 / (1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) = 2 * Complex.I ∧
      (Complex.I / (2 * Real.pi)) * ((∫ z : ℂ, 4 / (1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠
        (2 * Real.pi : ℂ) := by
  have hval : (Complex.I / (2 * Real.pi)) * ((∫ z : ℂ, 4 / (1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      2 * Complex.I := by
    rw [integral_cp1SymplecticDensity]; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp; ring
  refine ⟨hval, fun h ↦ by have him := congrArg Complex.im (hval.symm.trans h); simp at him⟩

/-! ### 3. Canonical observables `u₁, u₂, u₃` on `OnePoint ℂ` -/

/-- Canonical observables `u_j : OnePoint ℂ → ℝ` (`j = 0, 1, 2`) given by the stereographic
Cartesian coordinates on `S² ⊂ ℝ³`. -/
def cp1Obs (j : Fin 3) (x : OnePoint ℂ) : ℝ :=
  (stereoDiffeomorph x : EuclideanSpace ℝ (Fin 3)) j

/-- Definitional formula for `cp1Obs`. -/
theorem cp1Obs_def (j : Fin 3) (x : OnePoint ℂ) :
    cp1Obs j x = (stereoDiffeomorph x : EuclideanSpace ℝ (Fin 3)) j := by rfl

/-- Values of `cp1Obs` at a finite complex point `z`. -/
@[simp]
theorem cp1Obs_coe (j : Fin 3) (z : ℂ) :
    cp1Obs j (z : OnePoint ℂ) =
      ![2 * z.re / (1 + z.re ^ 2 + z.im ^ 2), 2 * z.im / (1 + z.re ^ 2 + z.im ^ 2),
        (z.re ^ 2 + z.im ^ 2 - 1) / (1 + z.re ^ 2 + z.im ^ 2)] j := by
  rw [cp1Obs_def, coe_stereoDiffeomorph_coe]

/-- Values of `cp1Obs` at `∞` (north pole `(0, 0, 1)`). -/
@[simp]
theorem cp1Obs_infty (j : Fin 3) :
    cp1Obs j (OnePoint.infty : OnePoint ℂ) = ![0, 0, 1] j := by
  rw [cp1Obs_def, stereoDiffeomorph_infty, northPoleS2_coe]

/-- Complex-coordinate expressions `\label{CCU}` for the canonical observables on `OnePoint ℂ`. -/
theorem cp1Obs_complex_formulas (z : ℂ) :
    ((cp1Obs 0 (z : OnePoint ℂ) : ℝ) : ℂ) = (z + conj z) / (z * conj z + 1) ∧
      ((cp1Obs 1 (z : OnePoint ℂ) : ℝ) : ℂ) = -Complex.I * (z - conj z) / (z * conj z + 1) ∧
      ((cp1Obs 2 (z : OnePoint ℂ) : ℝ) : ℂ) = (z * conj z - 1) / (z * conj z + 1) := by
  have hden : z * conj z + 1 = 1 + (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  have hnum : z * conj z - 1 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 - 1 := by
    rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cp1Obs_coe]; dsimp only [PiLp.toLp_apply, Matrix.cons_val_zero]
    push_cast; rw [hden]; congr 1; apply Complex.ext
    · simp; ring
    · simp
  · rw [cp1Obs_coe]; dsimp only [PiLp.toLp_apply, Matrix.cons_val_one, Matrix.head_cons]
    push_cast; rw [hden]; congr 1; apply Complex.ext
    · simp; ring
    · simp
  · simp [cp1Obs_coe, hden, hnum]

/-- Each canonical observable `cp1Obs j` is smooth on `OnePoint ℂ`. -/
theorem contMDiff_cp1Obs (j : Fin 3) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (cp1Obs j) :=
  let projL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  (projL.contDiff.contMDiff.comp
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).comp
    (stereoDiffeomorph.contMDiff.of_le le_top)

end Papers.arxiv_2504_16426
