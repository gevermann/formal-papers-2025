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

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Approximation.LegendreProjection

/-!
# Core Carriers and Equations for Data-Driven Filtered Spherical Harmonics

This module formalizes the geometric, spectral, and partial differential equation foundations of
Sections 2 and 3 of Benjamin Plumridge, Cory Hauck, and Steffen Schotthofer,
*Data-Driven Filtering of the Spherical Harmonics Method* (`arXiv:2510.05452v1`):

* Phase-space geometry on $\mathbb{R}^3$ (`Space3`) and $\mathbb{S}^2$ (`Sphere2`) with canonical
  surface measure `sphereSurfaceMeasure` (`(volume : Measure Space3).toSphere`) and angular bracket
  `angularIntegral` ($\langle \cdot \rangle$).
* Action of orthogonal matrices $O \in \mathrm{O}(3)$ (`Matrix.orthogonalGroup (Fin 3) ℝ`) via
  `orthAct`, `orthSphere`, and rotation operators `rotPhaseSpace`, `rotPhaseSpaceTime`, and
  `rotSpatial` (`\label{def_rotation}` and Remark 2).
* Orthonormal real spherical harmonics `realSphereHarmonic` ($r_\ell^m$, Eq. (6)) constructed from
  `SphericalHarmonic.sphereHarmonic3D`, proving realness of the complex linear combination, full
  $L^2(\mathbb{S}^2)$ Kronecker-delta orthonormality, membership in
  `MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ`, and the basis `realSphereHarmonicBasis` of
  each $(2\ell+1)$-dimensional harmonic space.
* Scattering operator `scatteringOp` ($\mathcal{Q}$), Legendre eigenvalues `scatteringEigenvalue`
  ($g_\ell$), and the Funk–Hecke eigenfunction identity
  $\mathcal{Q} Y_\ell^m = (1 - g_\ell) Y_\ell^m$ (`\label{eq:eigen-Q}`).
* Moment indexing `HarmonicOrder` ($2\ell + 1$ modes) and `HarmonicIndex` ($(N + 1)^2$ modes),
  angular expansion `pnExpansion` (`\label{eq:pn-expansion}`), moment extraction `momentVec`,
  particle concentration `particleConcentration` ($\phi = \sqrt{4\pi} u_0^0$), and induced moment
  rotation operator `momentRotOp` ($\mathcal{W}_O$, `\label{eq:W_O}`).
* Flux matrices `fluxMatrix` ($\mathbf{A}^{(m)}$), advection operator `advectionOp`
  ($\mathbf{A} \cdot \nabla_{\bm{x}}$), diagonal scattering matrix `scatteringMatrix`
  ($\mathbf{G}$), transport operator `transportOp` ($\mathcal{T}$), filter functions of order
  $\alpha$ (`IsFilterFunctionOfOrder`), exponential filter `expFilter`, diagonal filter matrix
  `filterMatrix` ($\mathbf{F}$), feature matrix `featureMatrix` ($\bm{\xi}$, `\label{eq_features}`),
  preprocessor `filterPreprocessor` ($\mathbf{P}$, `\label{eq:rot_preprocessor}`), and classical
  solution predicates for the RTE (`\label{eq:RTE}`), $P_N$ (`\label{eq:PN}`), $FP_N$
  (`\label{eq:FPN}`), and data-driven $FP_N$ (`\label{eq:parameterized-filter}`) systems.

## Main declarations

* `Papers.«arxiv-2510.05452».Space3`, `Papers.«arxiv-2510.05452».Sphere2`,
  `Papers.«arxiv-2510.05452».sphereSurfaceMeasure`, `Papers.«arxiv-2510.05452».angularIntegral`
* `Papers.«arxiv-2510.05452».orthAct`, `Papers.«arxiv-2510.05452».orthSphere`,
  `Papers.«arxiv-2510.05452».rotPhaseSpace`, `Papers.«arxiv-2510.05452».rotSpatial`,
  `Papers.«arxiv-2510.05452».momentRotOp`
* `Papers.«arxiv-2510.05452».HarmonicOrder`, `Papers.«arxiv-2510.05452».HarmonicIndex`,
  `Papers.«arxiv-2510.05452».realSphereHarmonic`,
  `Papers.«arxiv-2510.05452».integral_realSphereHarmonic_mul`
* `Papers.«arxiv-2510.05452».scatteringEigenvalue`, `Papers.«arxiv-2510.05452».scatteringOp`,
  `Papers.«arxiv-2510.05452».scatteringOp_realSphereHarmonic`
* `Papers.«arxiv-2510.05452».fluxMatrix`, `Papers.«arxiv-2510.05452».advectionOp`,
  `Papers.«arxiv-2510.05452».scatteringMatrix`, `Papers.«arxiv-2510.05452».transportOp`,
  `Papers.«arxiv-2510.05452».IsFilterFunctionOfOrder`, `Papers.«arxiv-2510.05452».expFilter`,
  `Papers.«arxiv-2510.05452».filterMatrix`, `Papers.«arxiv-2510.05452».featureMatrix`,
  `Papers.«arxiv-2510.05452».filterPreprocessor`
* `Papers.«arxiv-2510.05452».SatisfiesRTE`, `Papers.«arxiv-2510.05452».SatisfiesPN`,
  `Papers.«arxiv-2510.05452».SatisfiesFPN`, `Papers.«arxiv-2510.05452».SatisfiesDataDrivenFPN`

## Source correspondence

* `NN_FPN.tex` (`arXiv:2510.05452v1`), Section 2 (`sec:background`,
  `\label{eq:RTE}`, `\label{eq:omega}`, `\label{eq:eigen-Q}`, `\label{eq:pn-expansion}`,
  `\label{eq:PN}`, `\label{eq:PN_abstract}`, `\label{eq:FPN}`) and Section 3 (`sec:dd_FPN`,
  `\label{eq:parameterized-filter}`, `\label{eq_features}`, `\label{def_rotation}`,
  `\label{eq:W_O}`, `\label{eq:rot_preprocessor}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real SphericalHarmonic
open scoped Matrix RealInnerProductSpace Topology

/-! ### Phase-space geometry, surface measure, and orthogonal group action -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ of particle travel directions. -/
abbrev Sphere2 : Type := Metric.sphere (0 : Space3) 1

/-- Canonical surface measure $d\bm{\Omega}$ on $\mathbb{S}^2$ of total area $4\pi$. -/
abbrev sphereSurfaceMeasure : Measure Sphere2 := (volume : Measure Space3).toSphere

/-- Angular integral bracket
$\langle \varphi \rangle = \int_{\mathbb{S}^2} \varphi(\bm{\Omega}) \, d\bm{\Omega}$. -/
def angularIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Sphere2 → E) : E :=
  ∫ ω : Sphere2, φ ω ∂sphereSurfaceMeasure

lemma angularIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Sphere2 → E) :
    angularIntegral φ = ∫ ω : Sphere2, φ ω ∂sphereSurfaceMeasure := by rfl

@[simp, grind =]
theorem angularIntegral_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Sphere2 → E) :
    angularIntegral φ = ∫ ω : Sphere2, φ ω ∂sphereSurfaceMeasure := by rfl

/-- Total surface area $\langle 1 \rangle = 4\pi$ of $\mathbb{S}^2$. -/
theorem angularIntegral_const_one : angularIntegral (fun _ : Sphere2 ↦ (1 : ℝ)) = 4 * π := by
  rw [angularIntegral_def, integral_const, smul_eq_mul, mul_one]
  exact MvPolynomial.toSphere_volume_fin_three_real_univ

private lemma integrable_sum_finset {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → Sphere2 → E}
    (hf : ∀ i ∈ s, Integrable (f i) sphereSurfaceMeasure) :
    Integrable (fun ω : Sphere2 ↦ ∑ i ∈ s, f i ω) sphereSurfaceMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun ω : Sphere2 ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Sphere2 → E}
    (hf : ∀ i ∈ s, Integrable (f i) sphereSurfaceMeasure) :
    (∫ ω : Sphere2, ∑ i ∈ s, f i ω ∂sphereSurfaceMeasure) =
      ∑ i ∈ s, ∫ ω : Sphere2, f i ω ∂sphereSurfaceMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun ω : Sphere2 ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      have hints : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) sphereSurfaceMeasure :=
        integrable_sum_finset s (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hints,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Linear equivalence of `Space3` induced by an orthogonal matrix $O \in \mathrm{O}(3)$. -/
private def orthLinearEquiv (O : Matrix.orthogonalGroup (Fin 3) ℝ) : Space3 ≃ₗ[ℝ] Space3 where
  toFun x := WithLp.toLp 2 (O.1 *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  invFun x := WithLp.toLp 2 (O.1ᵀ *ᵥ x.ofLp)
  left_inv x := by
    have hOO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2
    ext i
    simp [Matrix.mulVec_mulVec, hOO]
  right_inv x := by
    have hOO : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2
    ext i
    simp [Matrix.mulVec_mulVec, hOO]

/-- Linear isometry equivalence of `Space3` induced by an orthogonal matrix
$O \in \mathrm{O}(3)$. -/
def orthAct (O : Matrix.orthogonalGroup (Fin 3) ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  { orthLinearEquiv O with
    norm_map' := fun x ↦ by
      have hOO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp O.2
      change ‖(WithLp.toLp 2 (O.1 *ᵥ x.ofLp) : Space3)‖ = ‖x‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      have hdot : (O.1 *ᵥ x.ofLp) ⬝ᵥ (O.1 *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hOO, Matrix.vecMul_one]
      simpa [Real.norm_eq_abs, sq_abs, dotProduct, pow_two] using hdot }

lemma orthAct_def (O : Matrix.orthogonalGroup (Fin 3) ℝ) (x : Space3) :
    orthAct O x = WithLp.toLp 2 (O.1 *ᵥ x.ofLp) := by rfl

@[simp, grind =]
theorem orthAct_coord (O : Matrix.orthogonalGroup (Fin 3) ℝ) (x : Space3) (i : Fin 3) :
    (orthAct O x) i = (O.1 *ᵥ x.ofLp) i := by rfl

@[simp, grind =]
theorem orthAct_one (x : Space3) : orthAct 1 x = x := by
  ext i; simp [orthAct_coord]

@[simp, grind =]
theorem orthAct_mul (O₁ O₂ : Matrix.orthogonalGroup (Fin 3) ℝ) (x : Space3) :
    orthAct (O₁ * O₂) x = orthAct O₁ (orthAct O₂ x) := by
  ext i
  have h1 : (orthAct (O₁ * O₂) x) i = ((O₁.1 * O₂.1) *ᵥ x.ofLp) i := rfl
  have h2 : (orthAct O₁ (orthAct O₂ x)) i = (O₁.1 *ᵥ (O₂.1 *ᵥ x.ofLp)) i := rfl
  rw [h1, h2, Matrix.mulVec_mulVec]

@[simp, grind =]
theorem orthAct_symm (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (orthAct O).symm = orthAct O⁻¹ := by
  have hinv : (O⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1 * O.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel O)
  have hOO : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp O.2
  have hcoe : (O⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1 = O.1ᵀ := by
    calc (O⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1
        = (O⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1 * (O.1 * O.1ᵀ) := by
            rw [hOO, Matrix.mul_one]
      _ = ((O⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ).1 * O.1) * O.1ᵀ := by
            rw [Matrix.mul_assoc]
      _ = O.1ᵀ := by rw [hinv, Matrix.one_mul]
  ext x i
  have hsymm : ((orthAct O).symm x) i = (O.1ᵀ *ᵥ x.ofLp) i := rfl
  rw [hsymm, orthAct_coord, hcoe]

@[simp, grind =]
theorem orthAct_inv_apply (O : Matrix.orthogonalGroup (Fin 3) ℝ) (x : Space3) :
    orthAct O⁻¹ (orthAct O x) = x := by
  rw [← orthAct_mul, inv_mul_cancel, orthAct_one]

@[simp, grind =]
theorem orthAct_apply_inv (O : Matrix.orthogonalGroup (Fin 3) ℝ) (x : Space3) :
    orthAct O (orthAct O⁻¹ x) = x := by
  rw [← orthAct_mul, mul_inv_cancel, orthAct_one]

/-- Orthogonal transformation on $\mathbb{S}^2$ induced by $O \in \mathrm{O}(3)$. -/
def orthSphere (O : Matrix.orthogonalGroup (Fin 3) ℝ) : Sphere2 ≃ Sphere2 :=
  (orthAct O).unitSphereEquiv

@[simp, grind =]
theorem coe_orthSphere (O : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    (orthSphere O ω : Space3) = orthAct O ω.1 := by
  simp [orthSphere]

@[simp, grind =]
theorem orthSphere_one (ω : Sphere2) : orthSphere 1 ω = ω := by
  ext i; simp

@[simp, grind =]
theorem orthSphere_mul (O₁ O₂ : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    orthSphere (O₁ * O₂) ω = orthSphere O₁ (orthSphere O₂ ω) := by
  ext i; simp

@[simp, grind =]
theorem orthSphere_symm (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (orthSphere O).symm = orthSphere O⁻¹ := by
  ext ω i; simp [orthSphere, ← orthAct_symm]

@[simp, grind =]
theorem orthSphere_inv_apply (O : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    orthSphere O⁻¹ (orthSphere O ω) = ω := by
  rw [← orthSphere_mul, inv_mul_cancel, orthSphere_one]

@[simp, grind =]
theorem orthSphere_apply_inv (O : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    orthSphere O (orthSphere O⁻¹ ω) = ω := by
  rw [← orthSphere_mul, mul_inv_cancel, orthSphere_one]

/-- Continuity of `orthSphere O` on $\mathbb{S}^2$. -/
theorem continuous_orthSphere (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Continuous (orthSphere O) :=
  (orthAct O).isometry_unitSphereEquiv.continuous

/-- Homeomorphism of $\mathbb{S}^2$ induced by $O \in \mathrm{O}(3)$. -/
def orthSphereHomeomorph (O : Matrix.orthogonalGroup (Fin 3) ℝ) : Sphere2 ≃ₜ Sphere2 where
  toEquiv := orthSphere O
  continuous_toFun := continuous_orthSphere O
  continuous_invFun := by
    change Continuous (orthSphere O).symm
    rw [orthSphere_symm]
    exact continuous_orthSphere O⁻¹

@[simp, grind =]
theorem orthSphereHomeomorph_apply (O : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    orthSphereHomeomorph O ω = orthSphere O ω := by rfl

/-- Rotational invariance of the surface measure $d\bm{\Omega}$ on $\mathbb{S}^2$. -/
theorem map_orthSphere_sphereSurfaceMeasure (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    sphereSurfaceMeasure.map (orthSphere O) = sphereSurfaceMeasure := by
  have hsub : (orthSphere O : Sphere2 → Sphere2) =
      Subtype.map (orthAct O) fun x hx ↦ by simpa using hx := by
    ext ω i; simp
  rw [sphereSurfaceMeasure, MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
    Measure.map_smul, hsub, (orthAct O).map_uniformSphereMeasure]
  exact (continuous_orthSphere O).aemeasurable

/-- Change of variables $\int_{\mathbb{S}^2} \varphi(O\bm{\Omega})\,d\bm{\Omega} =
\int_{\mathbb{S}^2} \varphi(\bm{\Omega})\,d\bm{\Omega}$ for $O \in \mathrm{O}(3)$. -/
theorem integral_orthSphere_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (φ : Sphere2 → E) :
    (∫ ω : Sphere2, φ (orthSphere O ω) ∂sphereSurfaceMeasure) =
      ∫ ω : Sphere2, φ ω ∂sphereSurfaceMeasure := by
  have hme : MeasurableEmbedding (orthSphere O) :=
    (orthSphereHomeomorph O).measurableEmbedding
  rw [← hme.integral_map, map_orthSphere_sphereSurfaceMeasure O]

/-- Integrability invariance under `orthSphere O` on $\mathbb{S}^2$. -/
theorem integrable_orthSphere_iff {E : Type*} [NormedAddCommGroup E]
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (φ : Sphere2 → E) :
    Integrable (fun ω ↦ φ (orthSphere O ω)) sphereSurfaceMeasure ↔
      Integrable φ sphereSurfaceMeasure := by
  have hme : MeasurableEmbedding (orthSphere O) :=
    (orthSphereHomeomorph O).measurableEmbedding
  conv_rhs => rw [← map_orthSphere_sphereSurfaceMeasure O]
  exact hme.integrable_map_iff.symm

/-- Phase-space rotation operator
$(\mathcal{R}_O f)(\bm{x}, \bm{\Omega}) = f(O\bm{x}, O\bm{\Omega})$
(`NN_FPN.tex` Definition 1, `\label{def_rotation}`). -/
def rotPhaseSpace {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → Sphere2 → α) (x : Space3) (ω : Sphere2) : α :=
  f (orthAct O x) (orthSphere O ω)

lemma rotPhaseSpace_def {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → Sphere2 → α) :
    rotPhaseSpace O f = fun x ω ↦ f (orthAct O x) (orthSphere O ω) := by rfl

@[simp, grind =]
theorem rotPhaseSpace_apply {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → Sphere2 → α) (x : Space3) (ω : Sphere2) :
    rotPhaseSpace O f x ω = f (orthAct O x) (orthSphere O ω) := by rfl

/-- Time-dependent phase-space rotation operator
$(\mathcal{R}_O \psi)(\bm{x}, \bm{\Omega}, t) = \psi(O\bm{x}, O\bm{\Omega}, t)$. -/
def rotPhaseSpaceTime {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (ψ : Space3 → Sphere2 → ℝ → α) (x : Space3) (ω : Sphere2) (t : ℝ) : α :=
  ψ (orthAct O x) (orthSphere O ω) t

lemma rotPhaseSpaceTime_def {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (ψ : Space3 → Sphere2 → ℝ → α) :
    rotPhaseSpaceTime O ψ = fun x ω t ↦ ψ (orthAct O x) (orthSphere O ω) t := by rfl

@[simp, grind =]
theorem rotPhaseSpaceTime_apply {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (ψ : Space3 → Sphere2 → ℝ → α) (x : Space3) (ω : Sphere2) (t : ℝ) :
    rotPhaseSpaceTime O ψ x ω t = ψ (orthAct O x) (orthSphere O ω) t := by rfl

/-- Spatial rotation operator $(\mathcal{R}_O f)(\bm{x}) = f(O\bm{x})$ on scalar or vector-valued
functions of position only (`NN_FPN.tex` Remark 2). -/
def rotSpatial {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → α) (x : Space3) : α :=
  f (orthAct O x)

lemma rotSpatial_def {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ) (f : Space3 → α) :
    rotSpatial O f = fun x ↦ f (orthAct O x) := by rfl

@[simp, grind =]
theorem rotSpatial_apply {α : Type*} (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → α) (x : Space3) :
    rotSpatial O f x = f (orthAct O x) := by rfl

/-! ### Harmonic degree/order indices and real spherical harmonics $r_\ell^m$ -/

/-- Magnetic order index $m \in \{-\ell, \dots, \ell\}$ at spherical harmonic degree $\ell$. -/
abbrev HarmonicOrder (ℓ : ℕ) : Type := { m : ℤ // m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) }

/-- Nonemptiness of `HarmonicOrder ℓ` witnessed by $m = 0$. -/
instance instNonemptyHarmonicOrder (ℓ : ℕ) : Nonempty (HarmonicOrder ℓ) :=
  ⟨⟨0, by simp⟩⟩

private lemma mem_harmonicOrder_iff {ℓ : ℕ} {m : ℤ} :
    m ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↔ |m| ≤ (ℓ : ℤ) := by
  rw [Finset.mem_Icc, abs_le]

/-- Each harmonic degree $\ell$ has $2\ell + 1$ magnetic orders. -/
theorem card_harmonicOrder (ℓ : ℕ) : Fintype.card (HarmonicOrder ℓ) = 2 * ℓ + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- Combined index $(\ell, m)$ with $0 \le \ell \le N$ and $-\ell \le m \le \ell$ indexing the
$n = (N + 1)^2$ spherical harmonics up to degree $N$. -/
abbrev HarmonicIndex (N : ℕ) : Type := Σ ℓ : Fin (N + 1), HarmonicOrder ℓ.1

/-- Total number of spherical harmonics up to degree $N$ is $(N + 1)^2$. -/
theorem card_harmonicIndex (N : ℕ) : Fintype.card (HarmonicIndex N) = (N + 1) ^ 2 := by
  rw [Fintype.card_sigma]
  simp_rw [card_harmonicOrder]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 * k + 1) (N + 1)]
  exact SphericalHarmonic.sum_two_mul_add_one_eq_sq N

/-- The isotropic $(0, 0)$ moment index in `HarmonicIndex N`. -/
def harmonicIndexZero (N : ℕ) : HarmonicIndex N :=
  ⟨0, ⟨0, by simp⟩⟩

@[simp, grind =]
theorem harmonicIndexZero_fst (N : ℕ) : (harmonicIndexZero N).1 = 0 := by rfl

@[simp, grind =]
theorem harmonicIndexZero_snd_coe (N : ℕ) : ((harmonicIndexZero N).2 : ℤ) = 0 := by rfl

/-- Complex formula for the real-valued spherical harmonic $r_\ell^m(\bm{\Omega})$ from
Eq. (6) of `NN_FPN.tex`:
$\frac{1}{\sqrt{2}}(Y_\ell^{-m} + (-1)^m Y_\ell^m)$ for $m > 0$, $Y_\ell^0$ for $m = 0$, and
$\frac{i}{\sqrt{2}}(Y_\ell^{|m|} - (-1)^{|m|} Y_\ell^{-|m|})$ for $m < 0$. -/
def realHarmonicComplexExpr (ℓ : ℕ) (m : ℤ) (ω : Sphere2) : ℂ :=
  if 0 < m then
    ((Real.sqrt 2)⁻¹ : ℂ) * (sphereHarmonic3D ℓ (-m) ω + (-1 : ℂ) ^ m * sphereHarmonic3D ℓ m ω)
  else if m = 0 then
    sphereHarmonic3D ℓ 0 ω
  else
    (Complex.I / (Real.sqrt 2 : ℂ)) *
      (sphereHarmonic3D ℓ |m| ω - (-1 : ℂ) ^ |m| * sphereHarmonic3D ℓ (-|m|) ω)

lemma realHarmonicComplexExpr_def (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    realHarmonicComplexExpr ℓ m ω =
      if 0 < m then
        ((Real.sqrt 2)⁻¹ : ℂ) *
          (sphereHarmonic3D ℓ (-m) ω + (-1 : ℂ) ^ m * sphereHarmonic3D ℓ m ω)
      else if m = 0 then
        sphereHarmonic3D ℓ 0 ω
      else
        (Complex.I / (Real.sqrt 2 : ℂ)) *
          (sphereHarmonic3D ℓ |m| ω - (-1 : ℂ) ^ |m| * sphereHarmonic3D ℓ (-|m|) ω) := by rfl

/-- Real-valued orthonormal spherical harmonic $r_\ell^m \in C(\mathbb{S}^2, \mathbb{R})$ (Eq. (6)
of `NN_FPN.tex`). -/
def realSphereHarmonic (ℓ : ℕ) (m : ℤ) : C(Sphere2, ℝ) where
  toFun ω := (realHarmonicComplexExpr ℓ m ω).re
  continuous_toFun := by
    unfold realHarmonicComplexExpr
    split_ifs <;> fun_prop

lemma realSphereHarmonic_def (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    realSphereHarmonic ℓ m ω = (realHarmonicComplexExpr ℓ m ω).re := by rfl

private lemma neg_one_zpow_sq_complex (m : ℤ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

private lemma sphereHarmonic3D_neg_eq_conj (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    sphereHarmonic3D ℓ (-m) ω = (-1 : ℂ) ^ m * star (sphereHarmonic3D ℓ m ω) := by
  have h := star_sphereHarmonic3D ℓ m ω
  calc sphereHarmonic3D ℓ (-m) ω
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * sphereHarmonic3D ℓ (-m) ω := by
          rw [neg_one_zpow_sq_complex, one_mul]
    _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * sphereHarmonic3D ℓ (-m) ω) := by ring
    _ = (-1 : ℂ) ^ m * star (sphereHarmonic3D ℓ m ω) := by rw [← h]

/-- Explicit real/imaginary-part evaluation of `realHarmonicComplexExpr`, establishing that Eq. (6)
is purely real-valued everywhere on $\mathbb{S}^2$. -/
theorem coe_realSphereHarmonic_eq_complexExpr (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    ((realSphereHarmonic ℓ m ω : ℝ) : ℂ) = realHarmonicComplexExpr ℓ m ω := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [realSphereHarmonic_def]
  suffices him : (realHarmonicComplexExpr ℓ m ω).im = 0 by
    exact Complex.ext rfl him.symm
  rw [realHarmonicComplexExpr_def]
  rcases lt_trichotomy 0 m with hm | rfl | hm
  · simp only [hm, ↓reduceIte]
    rw [sphereHarmonic3D_neg_eq_conj, ← mul_add]
    have hpow : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by simp
    have hadd : star (sphereHarmonic3D ℓ m ω) + sphereHarmonic3D ℓ m ω =
        ((2 * (sphereHarmonic3D ℓ m ω).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hpow, hadd, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  · simp only [lt_irrefl, ↓reduceIte]
    have h0 := star_sphereHarmonic3D ℓ 0 ω
    simp only [zpow_zero, neg_zero, one_mul, Complex.ext_iff, Complex.star_def,
      Complex.conj_im] at h0
    linarith [h0.2]
  · have hnotpos : ¬ (0 < m) := not_lt.mpr hm.le
    have hne : m ≠ 0 := hm.ne
    simp only [hnotpos, hne, ↓reduceIte]
    rw [sphereHarmonic3D_neg_eq_conj ℓ |m| ω, ← mul_assoc, neg_one_zpow_sq_complex, one_mul]
    have hsub : sphereHarmonic3D ℓ |m| ω - star (sphereHarmonic3D ℓ |m| ω) =
        2 * Complex.I * ((sphereHarmonic3D ℓ |m| ω).im : ℂ) := by
      apply Complex.ext <;> simp
      ring
    rw [hsub]
    have hcalc : (Complex.I / (Real.sqrt 2 : ℂ)) *
        (2 * Complex.I * ((sphereHarmonic3D ℓ |m| ω).im : ℂ)) =
        ((-Real.sqrt 2 * (sphereHarmonic3D ℓ |m| ω).im : ℝ) : ℂ) := by
      push_cast
      field_simp [h2]
      rw [Complex.I_sq, hsq2]
      ring
    rw [hcalc, Complex.ofReal_im]

/-- Evaluation of $r_\ell^m$ in terms of $\mathrm{Re}\, Y_\ell^m$ and
$\mathrm{Im}\, Y_\ell^{|m|}$ on $\mathbb{S}^2$. -/
theorem realSphereHarmonic_apply_re_im (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    realSphereHarmonic ℓ m ω =
      if 0 < m then Real.sqrt 2 * (-1 : ℝ) ^ m * (sphereHarmonic3D ℓ m ω).re
      else if m = 0 then (sphereHarmonic3D ℓ 0 ω).re
      else -Real.sqrt 2 * (sphereHarmonic3D ℓ (-m) ω).im := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [realSphereHarmonic_def, realHarmonicComplexExpr_def]
  rcases lt_trichotomy 0 m with hm | rfl | hm
  · simp only [hm, ↓reduceIte]
    rw [sphereHarmonic3D_neg_eq_conj, ← mul_add]
    have hpow : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by simp
    have hadd : star (sphereHarmonic3D ℓ m ω) + sphereHarmonic3D ℓ m ω =
        ((2 * (sphereHarmonic3D ℓ m ω).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hpow, hadd, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    field_simp [h2]
    rw [hsq]
  · simp
  · have hnotpos : ¬ (0 < m) := not_lt.mpr hm.le
    have hne : m ≠ 0 := hm.ne
    have habs : |m| = -m := abs_of_neg hm
    simp only [hnotpos, hne, ↓reduceIte, habs]
    rw [sphereHarmonic3D_neg_eq_conj ℓ (-m) ω, ← mul_assoc, neg_one_zpow_sq_complex, one_mul]
    have hsub : sphereHarmonic3D ℓ (-m) ω - star (sphereHarmonic3D ℓ (-m) ω) =
        2 * Complex.I * ((sphereHarmonic3D ℓ (-m) ω).im : ℂ) := by
      apply Complex.ext <;> simp
      ring
    rw [hsub]
    have hcalc : (Complex.I / (Real.sqrt 2 : ℂ)) *
        (2 * Complex.I * ((sphereHarmonic3D ℓ (-m) ω).im : ℂ)) =
        ((-Real.sqrt 2 * (sphereHarmonic3D ℓ (-m) ω).im : ℝ) : ℂ) := by
      push_cast; field_simp [h2]
      have hsqC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq
      rw [Complex.I_sq, hsqC]; ring
    rw [hcalc, Complex.ofReal_re]

/-- Spherical-coordinate evaluation of $r_\ell^m(\bm{\Omega})$ at colatitude $\theta \in [0, \pi]$
and azimuth $\varphi$. -/
theorem realSphereHarmonic_colatSpherePoint (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    realSphereHarmonic ℓ m (colatSpherePoint θ φ) =
      (if m < 0 then -((-1 : ℝ) ^ m) else 1) * realTesseralHarmonic ℓ m φ θ := by
  have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [realSphereHarmonic_apply_re_im]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hnp : ¬ (0 < m) := not_lt.mpr hm.le
    simp only [hm, hnp, hm.ne, ↓reduceIte, realTesseralHarmonic_of_neg ℓ hm,
      sphereHarmonic3D_colatSpherePoint ℓ (-m) hθ φ, sphericalHarmonicIm_def]
    linear_combination (Real.sqrt 2 * (sphericalHarmonic ℓ (-m) φ θ).im) * h1
  · simp [sphereHarmonic3D_colatSpherePoint ℓ 0 hθ φ, sphericalHarmonicRe_def]
  · simp [hm, not_lt.mpr hm.le, realTesseralHarmonic_of_pos ℓ hm,
      sphereHarmonic3D_colatSpherePoint ℓ m hθ φ, sphericalHarmonicRe_def]

@[simp, grind =]
theorem realSphereHarmonic_eq_zero_of_abs_gt {ℓ : ℕ} {m : ℤ} (hm : (ℓ : ℤ) < |m|) :
    realSphereHarmonic ℓ m = 0 := by
  ext ω
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  rw [realSphereHarmonic_colatSpherePoint ℓ m hθ φ]
  rcases lt_or_ge m 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hm
    rw [realTesseralHarmonic_eq_zero_of_lt (by omega), mul_zero]; rfl
  · rw [abs_of_nonneg hnonneg] at hm
    rw [realTesseralHarmonic_eq_zero_of_gt hm, mul_zero]; rfl

/-- Normalization of the $(0, 0)$ spherical harmonic: $r_0^0(\bm{\Omega}) = 1 / \sqrt{4\pi}$
(`NN_FPN.tex` Footnote 2). -/
@[simp, grind =]
theorem realSphereHarmonic_zero_zero (ω : Sphere2) :
    realSphereHarmonic 0 0 ω = 1 / Real.sqrt (4 * π) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  rw [realSphereHarmonic_colatSpherePoint 0 0 hθ φ]
  simp [realTesseralHarmonic_zero_right, sphericalHarmonicRe_zero_right, Polynomial.legendre_zero]

/-- Orthonormality of $r_\ell^m$ in $L^2(\mathbb{S}^2, d\bm{\Omega})$:
$\int_{\mathbb{S}^2} r_{\ell_1}^{m_1}(\bm{\Omega}) r_{\ell_2}^{m_2}(\bm{\Omega}) \, d\bm{\Omega} =
\delta_{\ell_1, \ell_2} \delta_{m_1, m_2}$. -/
theorem integral_realSphereHarmonic_mul {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    (∫ ω : Sphere2, realSphereHarmonic ℓ₁ m₁ ω * realSphereHarmonic ℓ₂ m₂ ω
        ∂sphereSurfaceMeasure) =
      if (ℓ₁, m₁) = (ℓ₂, m₂) then 1 else 0 := by
  have hcont : Continuous (fun ω : Sphere2 ↦
      realSphereHarmonic ℓ₁ m₁ ω * realSphereHarmonic ℓ₂ m₂ ω) := by fun_prop
  rw [sphereSurfaceMeasure,
    integral_unitSphere3D_real (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have hcongr :
      (∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          realSphereHarmonic ℓ₁ m₁ (colatSpherePoint θ φ) *
            realSphereHarmonic ℓ₂ m₂ (colatSpherePoint θ φ)) * Real.sin θ) =
      ((if m₁ < 0 then -((-1 : ℝ) ^ m₁) else 1) *
        (if m₂ < 0 then -((-1 : ℝ) ^ m₂) else 1)) *
        sphericalInnerReal (realTesseralHarmonic ℓ₁ m₁) (realTesseralHarmonic ℓ₂ m₂) := by
    rw [← sphericalInnerReal_const_mul, sphericalInnerReal_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [realSphereHarmonic_colatSpherePoint ℓ₁ m₁ hθ φ,
      realSphereHarmonic_colatSpherePoint ℓ₂ m₂ hθ φ]
  rw [hcongr, sphericalInnerReal_realTesseralHarmonic hm₁ hm₂]
  by_cases heq : (ℓ₁, m₁) = (ℓ₂, m₂)
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    simp only [↓reduceIte, mul_one]
    split_ifs with hlt
    · rw [neg_mul_neg, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    · ring
  · simp [heq]

/-- Every $r_\ell^m$ belongs to the canonical real spherical harmonic space
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ`. -/
theorem realSphereHarmonic_mem_sphericalHarmonicSubmodule (ℓ : ℕ) (m : ℤ) :
    realSphereHarmonic ℓ m ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ := by
  have hpart (k : ℤ) :
      (⟨fun ω : Sphere2 ↦ (sphereHarmonic3D ℓ k ω).re, by fun_prop⟩ : C(Sphere2, ℝ)) ∈
        MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ ∧
      (⟨fun ω : Sphere2 ↦ (sphereHarmonic3D ℓ k ω).im, by fun_prop⟩ : C(Sphere2, ℝ)) ∈
        MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ := by
    obtain ⟨pRe, hpRe, pIm, hpIm, hdecomp⟩ :=
      exists_realHarmonic_decomp_complexHarmonicHomog3D
        (solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ k)
    have heval (ω : Sphere2) :
        sphereHarmonic3D ℓ k ω =
          ((MvPolynomial.sphereEval pRe ω : ℝ) : ℂ) +
            Complex.I * ((MvPolynomial.sphereEval pIm ω : ℝ) : ℂ) := by
      rw [sphereHarmonic3D_def, sphereEval3DC_apply, hdecomp]
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.sphereEval_apply]
      have hmap (q : MvPolynomial (Fin 3) ℝ) :
          MvPolynomial.eval (fun i : Fin 3 ↦ ((ω.1 i : ℝ) : ℂ))
            (MvPolynomial.map (algebraMap ℝ ℂ) q) = ((MvPolynomial.eval ω.1 q : ℝ) : ℂ) := by
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      rw [hmap pRe, hmap pIm]
    refine ⟨MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨pRe, hpRe, ?_⟩,
      MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨pIm, hpIm, ?_⟩⟩
    · ext ω; change MvPolynomial.sphereEval pRe ω = (sphereHarmonic3D ℓ k ω).re
      rw [heval ω]; simp
    · ext ω; change MvPolynomial.sphereEval pIm ω = (sphereHarmonic3D ℓ k ω).im
      rw [heval ω]; simp
  rcases lt_trichotomy 0 m with hm | rfl | hm
  · have hEq : realSphereHarmonic ℓ m =
        (Real.sqrt 2 * (-1 : ℝ) ^ m) •
          (⟨fun ω : Sphere2 ↦ (sphereHarmonic3D ℓ m ω).re, by fun_prop⟩ : C(Sphere2, ℝ)) := by
      ext ω; simp [realSphereHarmonic_apply_re_im, hm]
    rw [hEq]; exact Submodule.smul_mem _ _ (hpart m).1
  · have hEq : realSphereHarmonic ℓ 0 =
        (⟨fun ω : Sphere2 ↦ (sphereHarmonic3D ℓ 0 ω).re, by fun_prop⟩ : C(Sphere2, ℝ)) := by
      ext ω; simp [realSphereHarmonic_apply_re_im]
    rw [hEq]; exact (hpart 0).1
  · have hEq : realSphereHarmonic ℓ m =
        (-Real.sqrt 2) •
          (⟨fun ω : Sphere2 ↦ (sphereHarmonic3D ℓ (-m) ω).im, by fun_prop⟩ : C(Sphere2, ℝ)) := by
      ext ω
      have hnp : ¬ (0 < m) := not_lt.mpr hm.le
      have hne : m ≠ 0 := hm.ne
      simp [realSphereHarmonic_apply_re_im, hnp, hne]
    rw [hEq]; exact Submodule.smul_mem _ _ (hpart (-m)).2

/-- Linear independence of $\{r_\ell^m\}_{m \in \mathrm{HarmonicOrder}\,\ell}$ in
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ`. -/
theorem linearIndependent_realSphereHarmonic_deg (ℓ : ℕ) :
    LinearIndependent ℝ (fun m : HarmonicOrder ℓ ↦
      (⟨realSphereHarmonic ℓ m.1, realSphereHarmonic_mem_sphericalHarmonicSubmodule ℓ m.1⟩ :
        MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m₀
  have hval : ∀ ω : Sphere2,
      ∑ m : HarmonicOrder ℓ, c m * realSphereHarmonic ℓ m.1 ω = 0 := by
    intro ω
    have h1 := congrArg (fun f : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ ↦
      (f : C(Sphere2, ℝ)) ω) hc
    simpa [Submodule.coe_sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply] using h1
  have hint :
      (∫ ω : Sphere2,
        (∑ m : HarmonicOrder ℓ, c m * realSphereHarmonic ℓ m.1 ω) *
          realSphereHarmonic ℓ m₀.1 ω ∂sphereSurfaceMeasure) = 0 := by
    have hzero : (fun ω : Sphere2 ↦
        (∑ m : HarmonicOrder ℓ, c m * realSphereHarmonic ℓ m.1 ω) *
          realSphereHarmonic ℓ m₀.1 ω) = fun _ ↦ 0 := by
      ext ω; rw [hval ω, zero_mul]
    rw [hzero, integral_zero]
  have hsum :
      (∫ ω : Sphere2,
        (∑ m : HarmonicOrder ℓ, c m * realSphereHarmonic ℓ m.1 ω) *
          realSphereHarmonic ℓ m₀.1 ω ∂sphereSurfaceMeasure) = c m₀ := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_sum_finset Finset.univ fun m _ ↦ by
      exact ((continuous_const.mul ((realSphereHarmonic ℓ m.1).continuous.mul
        (realSphereHarmonic ℓ m₀.1).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hterm (m : HarmonicOrder ℓ) :
        (∫ ω : Sphere2, c m * (realSphereHarmonic ℓ m.1 ω * realSphereHarmonic ℓ m₀.1 ω)
            ∂sphereSurfaceMeasure) = if m = m₀ then c m₀ else 0 := by
      rw [integral_const_mul,
        integral_realSphereHarmonic_mul (mem_harmonicOrder_iff.mp m.2)
          (mem_harmonicOrder_iff.mp m₀.2)]
      by_cases hm : m = m₀
      · subst hm; simp
      · have hne : (ℓ, m.1) ≠ (ℓ, m₀.1) := fun h ↦ hm (Subtype.ext (Prod.ext_iff.mp h).2)
        simp [hm, hne]
    simp_rw [hterm]
    simp
  linarith

/-- The $2\ell + 1$ real spherical harmonics $\{r_\ell^m\}_{m = -\ell}^\ell$ form a basis of
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ`. -/
def realSphereHarmonicBasis (ℓ : ℕ) :
    Module.Basis (HarmonicOrder ℓ) ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_realSphereHarmonic_deg ℓ)
    (by
      rw [card_harmonicOrder, MvPolynomial.finrank_sphericalHarmonicSubmodule,
        MvPolynomial.finrank_harmonicSubmodule_fin_three])

@[simp, grind =]
theorem coe_realSphereHarmonicBasis_apply (ℓ : ℕ) (m : HarmonicOrder ℓ) :
    ((realSphereHarmonicBasis ℓ m : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) :
      C(Sphere2, ℝ)) = realSphereHarmonic ℓ m.1 := by
  simp [realSphereHarmonicBasis]

/-! ### Degree-$\ell$ and degree-$\le N$ harmonic vectors, moments, and scattering -/

/-- Vector $\mathbf{r}_\ell(\bm{\Omega}) \in \mathbb{R}^{2\ell+1}$ of degree-$\ell$ real spherical
harmonics (Eq. (7) of `NN_FPN.tex`). -/
def harmonicVecDeg (ℓ : ℕ) (ω : Sphere2) (m : HarmonicOrder ℓ) : ℝ :=
  realSphereHarmonic ℓ m.1 ω

lemma harmonicVecDeg_def (ℓ : ℕ) (ω : Sphere2) (m : HarmonicOrder ℓ) :
    harmonicVecDeg ℓ ω m = realSphereHarmonic ℓ m.1 ω := by rfl

@[simp, grind =]
theorem harmonicVecDeg_apply (ℓ : ℕ) (ω : Sphere2) (m : HarmonicOrder ℓ) :
    harmonicVecDeg ℓ ω m = realSphereHarmonic ℓ m.1 ω := by rfl

/-- Vector $\mathbf{r}(\bm{\Omega}) \in \mathbb{R}^{(N+1)^2}$ of all real spherical harmonics up
to degree $N$. -/
def harmonicVec (N : ℕ) (ω : Sphere2) (idx : HarmonicIndex N) : ℝ :=
  realSphereHarmonic idx.1.1 idx.2.1 ω

lemma harmonicVec_def (N : ℕ) (ω : Sphere2) (idx : HarmonicIndex N) :
    harmonicVec N ω idx = realSphereHarmonic idx.1.1 idx.2.1 ω := by rfl

@[simp, grind =]
theorem harmonicVec_apply (N : ℕ) (ω : Sphere2) (idx : HarmonicIndex N) :
    harmonicVec N ω idx = realSphereHarmonic idx.1.1 idx.2.1 ω := by rfl

/-- Orthonormality of the full vector $\mathbf{r}(\bm{\Omega})$ up to degree $N$:
$\langle r_i r_j \rangle = \delta_{i, j}$. -/
theorem angularIntegral_harmonicVec_mul (N : ℕ) (i j : HarmonicIndex N) :
    angularIntegral (fun ω ↦ harmonicVec N ω i * harmonicVec N ω j) =
      if i = j then 1 else 0 := by
  rw [angularIntegral_def]
  simp_rw [harmonicVec_apply]
  rw [integral_realSphereHarmonic_mul (mem_harmonicOrder_iff.mp i.2.2)
    (mem_harmonicOrder_iff.mp j.2.2)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i.1.1, i.2.1) ≠ (j.1.1, j.2.1) := by
      intro h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      rcases i with ⟨iℓ, im⟩
      rcases j with ⟨jℓ, jm⟩
      dsimp only at h1 h2
      have hiℓ : iℓ = jℓ := Fin.ext h1
      subst hiℓ
      exact hij (congrArg (Sigma.mk iℓ) (Subtype.ext h2))
    simp [hij, hne]

/-- Spherical harmonic angular expansion
$\psi_{P_N}(\bm{\Omega}) = \mathbf{u}^\top \mathbf{r}(\bm{\Omega})$
(`\label{eq:pn-expansion}` of `NN_FPN.tex`). -/
def pnExpansion (N : ℕ) (u : HarmonicIndex N → ℝ) (ω : Sphere2) : ℝ :=
  ∑ idx : HarmonicIndex N, u idx * harmonicVec N ω idx

lemma pnExpansion_def (N : ℕ) (u : HarmonicIndex N → ℝ) (ω : Sphere2) :
    pnExpansion N u ω = ∑ idx : HarmonicIndex N, u idx * harmonicVec N ω idx := by rfl

@[simp, grind =]
theorem pnExpansion_apply (N : ℕ) (u : HarmonicIndex N → ℝ) (ω : Sphere2) :
    pnExpansion N u ω = ∑ idx : HarmonicIndex N, u idx * harmonicVec N ω idx := by rfl

/-- Angular moment vector $\langle \mathbf{r} f \rangle \in \mathbb{R}^{(N+1)^2}$ of an angular
distribution $f : \mathbb{S}^2 \to \mathbb{R}$. -/
def momentVec (N : ℕ) (f : Sphere2 → ℝ) (idx : HarmonicIndex N) : ℝ :=
  angularIntegral (fun ω ↦ harmonicVec N ω idx * f ω)

lemma momentVec_def (N : ℕ) (f : Sphere2 → ℝ) (idx : HarmonicIndex N) :
    momentVec N f idx = angularIntegral (fun ω ↦ harmonicVec N ω idx * f ω) := by rfl

@[simp, grind =]
theorem momentVec_apply (N : ℕ) (f : Sphere2 → ℝ) (idx : HarmonicIndex N) :
    momentVec N f idx = angularIntegral (fun ω ↦ harmonicVec N ω idx * f ω) := by rfl

/-- Reconstructing moments of a $P_N$ expansion recovers the exact coefficient vector:
$\langle \mathbf{r} (\mathbf{u}^\top \mathbf{r}) \rangle = \mathbf{u}$. -/
@[simp, grind =]
theorem momentVec_pnExpansion (N : ℕ) (u : HarmonicIndex N → ℝ) :
    momentVec N (pnExpansion N u) = u := by
  ext idx
  rw [momentVec_apply, angularIntegral_def]
  simp_rw [pnExpansion_apply, Finset.mul_sum]
  rw [integral_sum_finset Finset.univ fun j _ ↦ by
    have hc : Continuous (fun ω : Sphere2 ↦ harmonicVec N ω idx * (u j * harmonicVec N ω j)) := by
      simp only [harmonicVec_apply]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hterm (j : HarmonicIndex N) :
      (∫ ω : Sphere2, harmonicVec N ω idx * (u j * harmonicVec N ω j) ∂sphereSurfaceMeasure) =
        if idx = j then u idx else 0 := by
    have hmul : (fun ω : Sphere2 ↦ harmonicVec N ω idx * (u j * harmonicVec N ω j)) =
        fun ω ↦ u j * (harmonicVec N ω idx * harmonicVec N ω j) := by ext ω; ring
    rw [hmul, integral_const_mul, ← angularIntegral_def, angularIntegral_harmonicVec_mul]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  simp

/-- Particle concentration
$\phi = \langle \psi \rangle = \int_{\mathbb{S}^2} \psi(\bm{\Omega}) \, d\bm{\Omega}$. -/
def particleConcentration (ψ : Sphere2 → ℝ) : ℝ :=
  angularIntegral ψ

lemma particleConcentration_def (ψ : Sphere2 → ℝ) :
    particleConcentration ψ = angularIntegral ψ := by rfl

@[simp, grind =]
theorem particleConcentration_apply (ψ : Sphere2 → ℝ) :
    particleConcentration ψ = angularIntegral ψ := by rfl

/-- Particle concentration of a $P_N$ / $FP_N$ expansion equals $\sqrt{4\pi} \, u_0^0$
(`NN_FPN.tex` Section 3, line 366 and Footnote 2). -/
theorem particleConcentration_pnExpansion (N : ℕ) (u : HarmonicIndex N → ℝ) :
    particleConcentration (pnExpansion N u) = Real.sqrt (4 * π) * u (harmonicIndexZero N) := by
  have hpos : (0 : ℝ) < Real.sqrt (4 * π) := Real.sqrt_pos.mpr (by positivity)
  have h1 : ∀ ω : Sphere2,
      (1 : ℝ) = Real.sqrt (4 * π) * harmonicVec N ω (harmonicIndexZero N) := by
    intro ω
    have hz : harmonicVec N ω (harmonicIndexZero N) = realSphereHarmonic 0 0 ω := rfl
    rw [hz, realSphereHarmonic_zero_zero]
    field_simp [hpos.ne']
  calc particleConcentration (pnExpansion N u)
      = ∫ ω : Sphere2, 1 * pnExpansion N u ω ∂sphereSurfaceMeasure := by
          simp
    _ = ∫ ω : Sphere2,
          Real.sqrt (4 * π) * (harmonicVec N ω (harmonicIndexZero N) * pnExpansion N u ω)
          ∂sphereSurfaceMeasure := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [h1 ω, mul_assoc]
    _ = Real.sqrt (4 * π) * momentVec N (pnExpansion N u) (harmonicIndexZero N) := by
          rw [integral_const_mul]; rfl
    _ = Real.sqrt (4 * π) * u (harmonicIndexZero N) := by rw [momentVec_pnExpansion]

/-- Moment rotation operator $(\mathcal{W}_O \mathbf{v})(\bm{x}) =
\langle \mathbf{r} \, (\mathcal{R}_O f)(\bm{x}, \cdot) \rangle$ induced by $O \in \mathrm{O}(3)$,
defined canonically via the $P_N$ angular reconstruction $f(\bm{y}, \bm{\Omega}) =
\mathbf{v}(\bm{y})^\top \mathbf{r}(\bm{\Omega})$ (`NN_FPN.tex` Definition 1, `\label{eq:W_O}`). -/
def momentRotOp (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) : HarmonicIndex N → ℝ :=
  momentVec N (rotPhaseSpace O (fun y ω ↦ pnExpansion N (v y) ω) x)

lemma momentRotOp_def (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    momentRotOp N O v x =
      momentVec N (rotPhaseSpace O (fun y ω ↦ pnExpansion N (v y) ω) x) := by rfl

@[simp, grind =]
theorem momentRotOp_apply (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) (idx : HarmonicIndex N) :
    momentRotOp N O v x idx =
      angularIntegral
        (fun ω ↦ harmonicVec N ω idx * pnExpansion N (v (orthAct O x)) (orthSphere O ω)) := by rfl

/-- Time-dependent moment rotation operator
$(\mathcal{W}_O \mathbf{u})(\bm{x}, t) = (\mathcal{W}_O (\mathbf{u}(\cdot, t)))(\bm{x})$. -/
def momentRotOpTime (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) : HarmonicIndex N → ℝ :=
  momentRotOp N O (fun y ↦ u y t) x

lemma momentRotOpTime_def (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) :
    momentRotOpTime N O u x t = momentRotOp N O (fun y ↦ u y t) x := by rfl

@[simp, grind =]
theorem momentRotOpTime_apply (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) :
    momentRotOpTime N O u x t = momentRotOp N O (fun y ↦ u y t) x := by rfl

/-- Legendre scattering moment $g_\ell = 2\pi \int_{-1}^1 P_\ell(\eta) g(\eta)\,d\eta$
(Eq. (5) of `NN_FPN.tex`), coinciding with `MvPolynomial.funkHeckeEigenvalue ℓ g`. -/
def scatteringEigenvalue (g : ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  MvPolynomial.funkHeckeEigenvalue ℓ g

lemma scatteringEigenvalue_eq_funkHeckeEigenvalue (g : ℝ → ℝ) (ℓ : ℕ) :
    scatteringEigenvalue g ℓ = MvPolynomial.funkHeckeEigenvalue ℓ g := by rfl

lemma scatteringEigenvalue_def (g : ℝ → ℝ) (ℓ : ℕ) :
    scatteringEigenvalue g ℓ =
      2 * π * ∫ η in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval η * g η := by
  exact MvPolynomial.funkHeckeEigenvalue_def ℓ g

/-- The isotropic scattering kernel $g_{\mathrm{iso}}(\eta) = 1 / (4\pi)$. -/
def isotropicKernel (_ : ℝ) : ℝ := 1 / (4 * π)

@[simp, grind =]
theorem isotropicKernel_apply (η : ℝ) : isotropicKernel η = 1 / (4 * π) := by rfl

/-- Normalization condition
$\int_{\mathbb{S}^2} g(\bm{\Omega} \cdot \bm{\Omega}')\,d\bm{\Omega}' = 1$
on a scattering kernel $g : \mathbb{R} \to \mathbb{R}$ (`NN_FPN.tex` Section 2.1, line 193). -/
def IsNormalizedScatteringKernel (g : ℝ → ℝ) : Prop :=
  IntervalIntegrable g volume (-1) 1 ∧
    ∀ ω : Sphere2,
      (∫ ω' : Sphere2, g ⟪(ω : Space3), (ω' : Space3)⟫ ∂sphereSurfaceMeasure) = 1

lemma isNormalizedScatteringKernel_def (g : ℝ → ℝ) :
    IsNormalizedScatteringKernel g ↔
      IntervalIntegrable g volume (-1) 1 ∧
        ∀ ω : Sphere2,
          (∫ ω' : Sphere2, g ⟪(ω : Space3), (ω' : Space3)⟫ ∂sphereSurfaceMeasure) = 1 := by
  rfl

@[simp, grind =]
theorem isNormalizedScatteringKernel_iff (g : ℝ → ℝ) :
    IsNormalizedScatteringKernel g ↔
      IntervalIntegrable g volume (-1) 1 ∧
        ∀ ω : Sphere2,
          (∫ ω' : Sphere2, g ⟪(ω : Space3), (ω' : Space3)⟫ ∂sphereSurfaceMeasure) = 1 := by
  rfl

/-- Isotropic kernel $g = 1/(4\pi)$ is normalized. -/
theorem isNormalizedScatteringKernel_isotropicKernel :
    IsNormalizedScatteringKernel isotropicKernel := by
  refine ⟨intervalIntegrable_const, fun _ ↦ ?_⟩
  simp only [isotropicKernel_apply, integral_const, smul_eq_mul]
  rw [MvPolynomial.toSphere_volume_fin_three_real_univ]
  field_simp [Real.pi_ne_zero]

@[simp, grind =]
theorem scatteringEigenvalue_isotropicKernel (ℓ : ℕ) :
    scatteringEigenvalue isotropicKernel ℓ = if ℓ = 0 then 1 else 0 := by
  have hiso : isotropicKernel = fun t : ℝ ↦ (1 / (4 * π)) * (1 : ℝ) := by
    ext t; simp [isotropicKernel]
  rw [scatteringEigenvalue, hiso, MvPolynomial.funkHeckeEigenvalue_const_mul,
    MvPolynomial.funkHeckeEigenvalue_def]
  have h1 : (∫ t in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval t * 1) =
      ∫ t in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval t * (Polynomial.legendre 0).eval t := by
    simp [Polynomial.legendre_zero]
  rw [h1, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hℓ
  · subst hℓ; field_simp [Real.pi_ne_zero]; ring
  · simp

/-- For any normalized scattering kernel, $g_0 = 1$ (`NN_FPN.tex` line 227). -/
theorem scatteringEigenvalue_zero_of_normalized {g : ℝ → ℝ}
    (hg : IsNormalizedScatteringKernel g) :
    scatteringEigenvalue g 0 = 1 := by
  obtain ⟨hint, hnorm⟩ := (isNormalizedScatteringKernel_iff g).mp hg
  let ω₀ : Sphere2 := colatSpherePoint 0 0
  have hmem : (1 : C(Sphere2, ℝ)) ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 := by
    simpa using MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin 3)
  have h1 := MvPolynomial.integral_toSphere_funkHecke_fin_three ω₀ hint ⟨1, hmem⟩
  simpa [scatteringEigenvalue, hnorm ω₀] using h1.symm

/-- Angular scattering operator
$(\mathcal{Q}\varphi)(\bm{\Omega}) = \varphi(\bm{\Omega}) -
\int_{\mathbb{S}^2} g(\bm{\Omega} \cdot \bm{\Omega}') \varphi(\bm{\Omega}') \, d\bm{\Omega}'$
(Eq. (2) of `NN_FPN.tex`). -/
def scatteringOp (g : ℝ → ℝ) (φ : Sphere2 → ℝ) (ω : Sphere2) : ℝ :=
  φ ω - ∫ ω' : Sphere2, g ⟪(ω : Space3), (ω' : Space3)⟫ * φ ω' ∂sphereSurfaceMeasure

lemma scatteringOp_def (g : ℝ → ℝ) (φ : Sphere2 → ℝ) (ω : Sphere2) :
    scatteringOp g φ ω =
      φ ω - ∫ ω' : Sphere2, g ⟪(ω : Space3), (ω' : Space3)⟫ * φ ω' ∂sphereSurfaceMeasure := by rfl

@[simp, grind =]
theorem scatteringOp_apply (g : ℝ → ℝ) (φ : Sphere2 → ℝ) (ω : Sphere2) :
    scatteringOp g φ ω =
      φ ω - ∫ ω' : Sphere2, g ⟪(ω : Space3), (ω' : Space3)⟫ * φ ω' ∂sphereSurfaceMeasure := by rfl

/-- Complex angular scattering operator acting on $Y_\ell^m : \mathbb{S}^2 \to \mathbb{C}$. -/
def scatteringOpComplex (g : ℝ → ℝ) (φ : Sphere2 → ℂ) (ω : Sphere2) : ℂ :=
  φ ω - ∫ ω' : Sphere2, (g ⟪(ω : Space3), (ω' : Space3)⟫ : ℂ) * φ ω' ∂sphereSurfaceMeasure

lemma scatteringOpComplex_def (g : ℝ → ℝ) (φ : Sphere2 → ℂ) (ω : Sphere2) :
    scatteringOpComplex g φ ω =
      φ ω - ∫ ω' : Sphere2, (g ⟪(ω : Space3), (ω' : Space3)⟫ : ℂ) * φ ω' ∂sphereSurfaceMeasure := by
  rfl

@[simp, grind =]
theorem scatteringOpComplex_apply (g : ℝ → ℝ) (φ : Sphere2 → ℂ) (ω : Sphere2) :
    scatteringOpComplex g φ ω =
      φ ω - ∫ ω' : Sphere2, (g ⟪(ω : Space3), (ω' : Space3)⟫ : ℂ) * φ ω' ∂sphereSurfaceMeasure := by
  rfl

/-- Real spherical harmonics are eigenfunctions of $\mathcal{Q}$ with eigenvalue $1 - g_\ell$:
$(\mathcal{Q} r_\ell^m)(\bm{\Omega}) = (1 - g_\ell) r_\ell^m(\bm{\Omega})$
(`\label{eq:eigen-Q}`). -/
theorem scatteringOp_realSphereHarmonic {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    scatteringOp g (realSphereHarmonic ℓ m) ω =
      (1 - scatteringEigenvalue g ℓ) * realSphereHarmonic ℓ m ω := by
  rw [scatteringOp_apply,
    MvPolynomial.integral_toSphere_funkHecke_fin_three ω hg
      ⟨realSphereHarmonic ℓ m, realSphereHarmonic_mem_sphericalHarmonicSubmodule ℓ m⟩,
    scatteringEigenvalue]
  ring

/-- Complex spherical harmonics $Y_\ell^m$ are eigenfunctions of $\mathcal{Q}$ with eigenvalue
$1 - g_\ell$: $(\mathcal{Q} Y_\ell^m)(\bm{\Omega}) = (1 - g_\ell) Y_\ell^m(\bm{\Omega})$
(`\label{eq:eigen-Q}` of `NN_FPN.tex`). -/
theorem scatteringOpComplex_sphereHarmonic3D {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) (ℓ : ℕ) (m : ℤ) (ω : Sphere2) :
    scatteringOpComplex g (fun ω' ↦ sphereHarmonic3D ℓ m ω') ω =
      ((1 - scatteringEigenvalue g ℓ : ℝ) : ℂ) * sphereHarmonic3D ℓ m ω := by
  obtain ⟨pRe, hpRe, pIm, hpIm, hdecomp⟩ :=
    exists_realHarmonic_decomp_complexHarmonicHomog3D
      (solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m)
  set fRe : C(Sphere2, ℝ) := MvPolynomial.sphereEval pRe
  set fIm : C(Sphere2, ℝ) := MvPolynomial.sphereEval pIm
  have hY : ∀ u : Sphere2,
      sphereHarmonic3D ℓ m u = (fRe u : ℂ) + Complex.I * (fIm u : ℂ) := by
    intro u
    rw [sphereHarmonic3D_def, sphereEval3DC_apply, hdecomp]
    simp only [map_add, map_mul, MvPolynomial.eval_C, fRe, fIm, MvPolynomial.sphereEval_apply]
    have hmap (q : MvPolynomial (Fin 3) ℝ) :
        MvPolynomial.eval (fun i : Fin 3 ↦ ((u.1 i : ℝ) : ℂ))
          (MvPolynomial.map (algebraMap ℝ ℂ) q) = ((MvPolynomial.eval u.1 q : ℝ) : ℂ) := by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [hmap pRe, hmap pIm]
  have hRe : (∫ y : Sphere2, g ⟪(ω : Space3), (y : Space3)⟫ * fRe y ∂sphereSurfaceMeasure) =
      MvPolynomial.funkHeckeEigenvalue ℓ g * fRe ω :=
    MvPolynomial.integral_toSphere_funkHecke_fin_three ω hg
      ⟨fRe, MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨pRe, hpRe, rfl⟩⟩
  have hIm : (∫ y : Sphere2, g ⟪(ω : Space3), (y : Space3)⟫ * fIm y ∂sphereSurfaceMeasure) =
      MvPolynomial.funkHeckeEigenvalue ℓ g * fIm ω :=
    MvPolynomial.integral_toSphere_funkHecke_fin_three ω hg
      ⟨fIm, MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨pIm, hpIm, rfl⟩⟩
  have hintRe : Integrable
      (fun ω' : Sphere2 ↦ ((g ⟪(ω : Space3), (ω' : Space3)⟫ * fRe ω' : ℝ) : ℂ))
      sphereSurfaceMeasure :=
    (MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic ω hg
      ⟨fRe, MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨pRe, hpRe, rfl⟩⟩).ofReal
  have hintIm : Integrable
      (fun ω' : Sphere2 ↦ Complex.I * ((g ⟪(ω : Space3), (ω' : Space3)⟫ * fIm ω' : ℝ) : ℂ))
      sphereSurfaceMeasure :=
    ((MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic ω hg
      ⟨fIm, MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨pIm, hpIm, rfl⟩⟩).ofReal).const_mul
      Complex.I
  rw [scatteringOpComplex_def]
  have hsplit :
      (fun ω' : Sphere2 ↦ (g ⟪(ω : Space3), (ω' : Space3)⟫ : ℂ) * sphereHarmonic3D ℓ m ω') =
        fun ω' : Sphere2 ↦ ((g ⟪(ω : Space3), (ω' : Space3)⟫ * fRe ω' : ℝ) : ℂ) +
          Complex.I * ((g ⟪(ω : Space3), (ω' : Space3)⟫ * fIm ω' : ℝ) : ℂ) := by
    ext ω'; rw [hY ω']; push_cast; ring
  have hcRe : (∫ a : Sphere2, ((g ⟪(ω : Space3), (a : Space3)⟫ * fRe a : ℝ) : ℂ)
      ∂sphereSurfaceMeasure) =
      ((∫ a : Sphere2, g ⟪(ω : Space3), (a : Space3)⟫ * fRe a ∂sphereSurfaceMeasure : ℝ) : ℂ) :=
    integral_complex_ofReal
  have hcIm : (∫ a : Sphere2, ((g ⟪(ω : Space3), (a : Space3)⟫ * fIm a : ℝ) : ℂ)
      ∂sphereSurfaceMeasure) =
      ((∫ a : Sphere2, g ⟪(ω : Space3), (a : Space3)⟫ * fIm a ∂sphereSurfaceMeasure : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [hsplit, integral_add hintRe hintIm, integral_const_mul, hcRe, hcIm,
    hRe, hIm, hY ω, scatteringEigenvalue]
  push_cast
  ring

/-! ### Flux matrices, $P_N$ and $FP_N$ operators, filter functions, and PDE solution predicates -/

/-- Directional flux matrix
$\mathbf{A}^{(m)} = \langle \Omega^{(m)} \mathbf{r} \mathbf{r}^\top \rangle$
for spatial coordinate $m \in \{0, 1, 2\}$ (`NN_FPN.tex` Section 2.2, line 274). -/
def fluxMatrix (N : ℕ) (m : Fin 3) : Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ :=
  Matrix.of fun i j ↦
    angularIntegral (fun ω ↦ (ω : Space3) m * harmonicVec N ω i * harmonicVec N ω j)

lemma fluxMatrix_def (N : ℕ) (m : Fin 3) :
    fluxMatrix N m =
      Matrix.of fun i j ↦
        angularIntegral (fun ω ↦ (ω : Space3) m * harmonicVec N ω i * harmonicVec N ω j) := by rfl

@[simp, grind =]
theorem fluxMatrix_apply (N : ℕ) (m : Fin 3) (i j : HarmonicIndex N) :
    fluxMatrix N m i j =
      angularIntegral (fun ω ↦ (ω : Space3) m * harmonicVec N ω i * harmonicVec N ω j) := by rfl

/-- Spatial partial derivative $\partial_{x_m} \mathbf{v}(\bm{x})$ along $m \in \{0, 1, 2\}$. -/
def spatialPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Fin 3) (v : Space3 → E) (x : Space3) : E :=
  fderiv ℝ v x (EuclideanSpace.single m 1)

lemma spatialPartial_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Fin 3) (v : Space3 → E) (x : Space3) :
    spatialPartial m v x = fderiv ℝ v x (EuclideanSpace.single m 1) := by rfl

@[simp, grind =]
theorem spatialPartial_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Fin 3) (v : Space3 → E) (x : Space3) :
    spatialPartial m v x = fderiv ℝ v x (EuclideanSpace.single m 1) := by rfl

/-- Spherical harmonic advection operator
$(\mathbf{A} \cdot \nabla_{\bm{x}} \mathbf{v})(\bm{x}) =
\sum_{m=0}^2 \mathbf{A}^{(m)} \partial_{x_m} \mathbf{v}(\bm{x})$ (Eq. (10) of `NN_FPN.tex`). -/
def advectionOp (N : ℕ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    HarmonicIndex N → ℝ :=
  ∑ m : Fin 3, fluxMatrix N m *ᵥ spatialPartial m v x

lemma advectionOp_def (N : ℕ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    advectionOp N v x = ∑ m : Fin 3, fluxMatrix N m *ᵥ spatialPartial m v x := by rfl

@[simp, grind =]
theorem advectionOp_apply (N : ℕ) (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    advectionOp N v x = ∑ m : Fin 3, fluxMatrix N m *ᵥ spatialPartial m v x := by rfl

/-- Diagonal $P_N$ scattering matrix $\mathbf{G}_{(\ell,m),(\ell,m)} = 1 - g_\ell$
(`NN_FPN.tex` line 277). -/
def scatteringMatrix (N : ℕ) (g : ℝ → ℝ) : Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ :=
  Matrix.diagonal fun idx ↦ 1 - scatteringEigenvalue g idx.1.1

lemma scatteringMatrix_def (N : ℕ) (g : ℝ → ℝ) :
    scatteringMatrix N g = Matrix.diagonal fun idx ↦ 1 - scatteringEigenvalue g idx.1.1 := by rfl

@[simp, grind =]
theorem scatteringMatrix_apply (N : ℕ) (g : ℝ → ℝ) (i j : HarmonicIndex N) :
    scatteringMatrix N g i j = if i = j then 1 - scatteringEigenvalue g i.1.1 else 0 := by
  simp [scatteringMatrix_def, Matrix.diagonal_apply]

/-- Galerkin identity $\langle \mathbf{r} \mathcal{Q} \mathbf{r}^\top \rangle = \mathbf{G}$
justifying the diagonal scattering matrix (`NN_FPN.tex` line 277). -/
theorem angularIntegral_scatteringOp_eq_scatteringMatrix {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) (N : ℕ) (i j : HarmonicIndex N) :
    angularIntegral
        (fun ω ↦ harmonicVec N ω i * scatteringOp g (fun ω' ↦ harmonicVec N ω' j) ω) =
      scatteringMatrix N g i j := by
  have hQ (ω : Sphere2) :
      scatteringOp g (fun ω' ↦ harmonicVec N ω' j) ω =
        (1 - scatteringEigenvalue g j.1.1) * harmonicVec N ω j :=
    scatteringOp_realSphereHarmonic hg j.1.1 j.2.1 ω
  simp_rw [hQ]
  have hmul : (fun ω : Sphere2 ↦
      harmonicVec N ω i * ((1 - scatteringEigenvalue g j.1.1) * harmonicVec N ω j)) =
      fun ω ↦ (1 - scatteringEigenvalue g j.1.1) * (harmonicVec N ω i * harmonicVec N ω j) := by
    ext ω; ring
  rw [angularIntegral_def, hmul, integral_const_mul, ← angularIntegral_def,
    angularIntegral_harmonicVec_mul, scatteringMatrix_apply]
  split_ifs with hij
  · subst hij; ring
  · ring

/-- Compact $P_N$ spatial transport operator
$\mathcal{T}\mathbf{v} = \mathbf{A} \cdot \nabla_{\bm{x}} \mathbf{v} + \sigma_a \mathbf{v} +
\sigma_s \mathbf{G} \mathbf{v}$ (`\label{eq:PN_abstract}`, line 287). -/
def transportOp (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) : HarmonicIndex N → ℝ :=
  advectionOp N v x + σ_a x • v x + σ_s x • (scatteringMatrix N g *ᵥ v x)

lemma transportOp_def (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    transportOp N σ_a σ_s g v x =
      advectionOp N v x + σ_a x • v x + σ_s x • (scatteringMatrix N g *ᵥ v x) := by rfl

@[simp, grind =]
theorem transportOp_apply (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    transportOp N σ_a σ_s g v x =
      advectionOp N v x + σ_a x • v x + σ_s x • (scatteringMatrix N g *ᵥ v x) := by rfl

/-- A spectral filter function of order $\alpha \in \mathbb{N}$ ($\alpha \ge 1$) on $[0, 1]$:
non-negative, monotonically decreasing (`AntitoneOn`), $C^\alpha$ on $[0, 1]$, with $f(0) = 1$,
$f^{(\ell)}(0) = 0$ for $1 \le \ell \le \alpha - 1$, and $f^{(\alpha)}(0) \ne 0$
(`NN_FPN.tex` Section 2.3, Eq. (11)). -/
def IsFilterFunctionOfOrder (α : ℕ) (f : ℝ → ℝ) : Prop :=
  1 ≤ α ∧
    ContDiffOn ℝ α f (Set.Icc 0 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s) ∧
    AntitoneOn f (Set.Icc 0 1) ∧
    f 0 = 1 ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ α - 1 → iteratedDerivWithin ℓ f (Set.Icc 0 1) 0 = 0) ∧
    iteratedDerivWithin α f (Set.Icc 0 1) 0 ≠ 0

lemma isFilterFunctionOfOrder_def (α : ℕ) (f : ℝ → ℝ) :
    IsFilterFunctionOfOrder α f ↔
      1 ≤ α ∧
        ContDiffOn ℝ α f (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s) ∧
        AntitoneOn f (Set.Icc 0 1) ∧
        f 0 = 1 ∧
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ α - 1 → iteratedDerivWithin ℓ f (Set.Icc 0 1) 0 = 0) ∧
        iteratedDerivWithin α f (Set.Icc 0 1) 0 ≠ 0 := by rfl

@[simp, grind =]
theorem isFilterFunctionOfOrder_iff (α : ℕ) (f : ℝ → ℝ) :
    IsFilterFunctionOfOrder α f ↔
      1 ≤ α ∧
        ContDiffOn ℝ α f (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s) ∧
        AntitoneOn f (Set.Icc 0 1) ∧
        f 0 = 1 ∧
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ α - 1 → iteratedDerivWithin ℓ f (Set.Icc 0 1) 0 = 0) ∧
        iteratedDerivWithin α f (Set.Icc 0 1) 0 ≠ 0 := by rfl

/-- Exponential spectral filter $f(s) = \exp(-s^\alpha)$ (Eq. (12) of `NN_FPN.tex`, with
$\alpha = 4$ used in the paper). -/
def expFilter (α : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(s ^ α))

lemma expFilter_def (α : ℕ) (s : ℝ) : expFilter α s = Real.exp (-(s ^ α)) := by rfl

@[simp, grind =]
theorem expFilter_apply (α : ℕ) (s : ℝ) : expFilter α s = Real.exp (-(s ^ α)) := by rfl

/-- Diagonal $FP_N$ filter operator $\mathbf{F}_{(\ell,m),(\ell,m)} =
-\log(f(\ell / (N + 1)))$ (Eq. (14) of `NN_FPN.tex`). -/
def filterMatrix (N : ℕ) (f : ℝ → ℝ) : Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ :=
  Matrix.diagonal fun idx ↦ -Real.log (f ((idx.1.1 : ℝ) / ((N : ℝ) + 1)))

lemma filterMatrix_def (N : ℕ) (f : ℝ → ℝ) :
    filterMatrix N f =
      Matrix.diagonal fun idx ↦ -Real.log (f ((idx.1.1 : ℝ) / ((N : ℝ) + 1))) := by rfl

@[simp, grind =]
theorem filterMatrix_apply (N : ℕ) (f : ℝ → ℝ) (i j : HarmonicIndex N) :
    filterMatrix N f i j =
      if i = j then -Real.log (f ((i.1.1 : ℝ) / ((N : ℝ) + 1))) else 0 := by
  simp [filterMatrix_def, Matrix.diagonal_apply]

/-- Three-column $P_N$ operator feature matrix
$\bm{\xi}(\mathbf{v})(\bm{x}) =
[\mathbf{A} \cdot \nabla_{\bm{x}} \mathbf{v}(\bm{x}) \;\; \sigma_t(\bm{x}) \mathbf{v}(\bm{x}) \;\;
\sigma_s(\bm{x}) (\mathbf{G} - \mathbf{I}) \mathbf{v}(\bm{x})] \in \mathbb{R}^{n \times 3}$, where
$\sigma_t = \sigma_a + \sigma_s$ is the total cross-section (`\label{eq_features}`). -/
def featureMatrix (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) : Matrix (HarmonicIndex N) (Fin 3) ℝ :=
  Matrix.of fun idx col ↦
    match col with
    | 0 => advectionOp N v x idx
    | 1 => (σ_a x + σ_s x) * v x idx
    | 2 => σ_s x * (((scatteringMatrix N g - 1) *ᵥ v x) idx)

lemma featureMatrix_def (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    featureMatrix N σ_a σ_s g v x =
      Matrix.of fun idx col ↦
        match col with
        | 0 => advectionOp N v x idx
        | 1 => (σ_a x + σ_s x) * v x idx
        | 2 => σ_s x * (((scatteringMatrix N g - 1) *ᵥ v x) idx) := by rfl

@[simp, grind =]
theorem featureMatrix_col_zero (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) (idx : HarmonicIndex N) :
    featureMatrix N σ_a σ_s g v x idx 0 = advectionOp N v x idx := by rfl

@[simp, grind =]
theorem featureMatrix_col_one (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) (idx : HarmonicIndex N) :
    featureMatrix N σ_a σ_s g v x idx 1 = (σ_a x + σ_s x) * v x idx := by rfl

@[simp, grind =]
theorem featureMatrix_col_two (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) (idx : HarmonicIndex N) :
    featureMatrix N σ_a σ_s g v x idx 2 =
      σ_s x * (((scatteringMatrix N g - 1) *ᵥ v x) idx) := by rfl

/-- Sum of the three columns of $\bm{\xi}(\mathbf{v})(\bm{x})$ equals
$(\mathcal{T}\mathbf{v})(\bm{x})$ (`NN_FPN.tex` Section 3, line 337). -/
theorem sum_cols_featureMatrix_eq_transportOp (N : ℕ) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) (idx : HarmonicIndex N) :
    (∑ col : Fin 3, featureMatrix N σ_a σ_s g v x idx col) =
      transportOp N σ_a σ_s g v x idx := by
  rw [Fin.sum_univ_three]
  simp only [featureMatrix_col_zero, featureMatrix_col_one, featureMatrix_col_two,
    transportOp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  ring

/-- Rotationally invariant degree-norm feature preprocessor
$\mathbf{P} : \mathbb{R}^{(N+1)^2} \to \mathbb{R}^{N+1}$,
$(\mathbf{P}\mathbf{u})_\ell = |\mathbf{u}_\ell| = \sqrt{\sum_{m=-\ell}^\ell (u_\ell^m)^2}$
(`\label{eq:rot_preprocessor}`). -/
def filterPreprocessor (N : ℕ) (u : HarmonicIndex N → ℝ) (ℓ : Fin (N + 1)) : ℝ :=
  Real.sqrt (∑ m : HarmonicOrder ℓ.1, (u ⟨ℓ, m⟩) ^ 2)

lemma filterPreprocessor_def (N : ℕ) (u : HarmonicIndex N → ℝ) (ℓ : Fin (N + 1)) :
    filterPreprocessor N u ℓ = Real.sqrt (∑ m : HarmonicOrder ℓ.1, (u ⟨ℓ, m⟩) ^ 2) := by rfl

@[simp, grind =]
theorem filterPreprocessor_apply (N : ℕ) (u : HarmonicIndex N → ℝ) (ℓ : Fin (N + 1)) :
    filterPreprocessor N u ℓ = Real.sqrt (∑ m : HarmonicOrder ℓ.1, (u ⟨ℓ, m⟩) ^ 2) := by rfl

/-- Column-wise application of the degree-norm preprocessor $\mathbf{P}$ to a feature matrix
$\Xi \in \mathbb{R}^{n \times 3}$, yielding $\mathbf{P}\Xi \in \mathbb{R}^{(N+1) \times 3}$
(Eq. (38) of `NN_FPN.tex`). -/
def filterPreprocessorMatrix (N : ℕ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) :
    Matrix (Fin (N + 1)) (Fin 3) ℝ :=
  Matrix.of fun ℓ col ↦ filterPreprocessor N (fun idx ↦ Ξ idx col) ℓ

lemma filterPreprocessorMatrix_def (N : ℕ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ) :
    filterPreprocessorMatrix N Ξ =
      Matrix.of fun ℓ col ↦ filterPreprocessor N (fun idx ↦ Ξ idx col) ℓ := by rfl

@[simp, grind =]
theorem filterPreprocessorMatrix_apply (N : ℕ) (Ξ : Matrix (HarmonicIndex N) (Fin 3) ℝ)
    (ℓ : Fin (N + 1)) (col : Fin 3) :
    filterPreprocessorMatrix N Ξ ℓ col = filterPreprocessor N (fun idx ↦ Ξ idx col) ℓ := by rfl

/-- Classical solution predicate for the mono-energetic Radiation Transport Equation (RTE) on a
spatial domain $X \subseteq \mathbb{R}^3$ and time $t > 0$, guarding spatial/temporal
differentiability and angular integrability (`\label{eq:RTE}`). -/
def SatisfiesRTE (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (S ψ : Space3 → Sphere2 → ℝ → ℝ) : Prop :=
  ∀ x ∈ X, ∀ (ω : Sphere2), ∀ t > (0 : ℝ),
    DifferentiableAt ℝ (fun τ ↦ ψ x ω τ) t ∧
    DifferentiableAt ℝ (fun y ↦ ψ y ω t) x ∧
    Integrable (fun ω' : Sphere2 ↦ g ⟪(ω : Space3), (ω' : Space3)⟫ * ψ x ω' t)
      sphereSurfaceMeasure ∧
    deriv (fun τ ↦ ψ x ω τ) t + fderiv ℝ (fun y ↦ ψ y ω t) x (ω : Space3) +
      σ_a x * ψ x ω t + σ_s x * scatteringOp g (fun ω' ↦ ψ x ω' t) ω = S x ω t

lemma satisfiesRTE_def (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (S ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTE X σ_a σ_s g S ψ ↔
      ∀ x ∈ X, ∀ (ω : Sphere2), ∀ t > (0 : ℝ),
        DifferentiableAt ℝ (fun τ ↦ ψ x ω τ) t ∧
        DifferentiableAt ℝ (fun y ↦ ψ y ω t) x ∧
        Integrable (fun ω' : Sphere2 ↦ g ⟪(ω : Space3), (ω' : Space3)⟫ * ψ x ω' t)
          sphereSurfaceMeasure ∧
        deriv (fun τ ↦ ψ x ω τ) t + fderiv ℝ (fun y ↦ ψ y ω t) x (ω : Space3) +
          σ_a x * ψ x ω t + σ_s x * scatteringOp g (fun ω' ↦ ψ x ω' t) ω = S x ω t := by rfl

/-- Full initial-boundary value problem for the RTE (`\label{eq:RTE}` (1a)–(1c)) with initial
distribution $\psi_0$ on $X$ and inflow boundary data $\psi_{\mathrm{b}}$ where outward normal
$\mathbf{n}(\bm{x}) \cdot \bm{\Omega} \le 0$. -/
def SatisfiesRTEIBVP (X : Set Space3) (nOut : Space3 → Space3) (σ_a σ_s : Space3 → ℝ)
    (g : ℝ → ℝ) (S : Space3 → Sphere2 → ℝ → ℝ) (ψ₀ ψ_b : Space3 → Sphere2 → ℝ)
    (ψ : Space3 → Sphere2 → ℝ → ℝ) : Prop :=
  SatisfiesRTE X σ_a σ_s g S ψ ∧
    (∀ x ∈ X, ∀ ω : Sphere2, ψ x ω 0 = ψ₀ x ω) ∧
    (∀ x ∈ frontier X, ∀ ω : Sphere2, ⟪nOut x, (ω : Space3)⟫ ≤ 0 →
      ∀ t > (0 : ℝ), ψ x ω t = ψ_b x ω)

lemma satisfiesRTEIBVP_def (X : Set Space3) (nOut : Space3 → Space3) (σ_a σ_s : Space3 → ℝ)
    (g : ℝ → ℝ) (S : Space3 → Sphere2 → ℝ → ℝ) (ψ₀ ψ_b : Space3 → Sphere2 → ℝ)
    (ψ : Space3 → Sphere2 → ℝ → ℝ) :
    SatisfiesRTEIBVP X nOut σ_a σ_s g S ψ₀ ψ_b ψ ↔
      SatisfiesRTE X σ_a σ_s g S ψ ∧
        (∀ x ∈ X, ∀ ω : Sphere2, ψ x ω 0 = ψ₀ x ω) ∧
        (∀ x ∈ frontier X, ∀ ω : Sphere2, ⟪nOut x, (ω : Space3)⟫ ≤ 0 →
          ∀ t > (0 : ℝ), ψ x ω t = ψ_b x ω) := by rfl

/-- Classical solution predicate for the $P_N$ moment system on $X \subseteq \mathbb{R}^3$ and
$t > 0$ (`\label{eq:PN}` and `\label{eq:PN_abstract}`). -/
def SatisfiesPN (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ t > (0 : ℝ),
    (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ u x τ idx) t) ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    (fun idx ↦ deriv (fun τ ↦ u x τ idx) t) + transportOp N σ_a σ_s g (fun y ↦ u y t) x = s x t

lemma satisfiesPN_def (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPN N X σ_a σ_s g s u ↔
      ∀ x ∈ X, ∀ t > (0 : ℝ),
        (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ u x τ idx) t) ∧
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        (fun idx ↦ deriv (fun τ ↦ u x τ idx) t) + transportOp N σ_a σ_s g (fun y ↦ u y t) x =
          s x t := by rfl

/-- Initial-value problem for the $P_N$ equations (`\label{eq:PN}` (9a)–(9b)) with kinetic initial
distribution $\psi_0$. -/
def SatisfiesPNIVP (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) : Prop :=
  SatisfiesPN N X σ_a σ_s g s u ∧ ∀ x ∈ X, u x 0 = momentVec N (ψ₀ x)

lemma satisfiesPNIVP_def (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g : ℝ → ℝ)
    (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesPNIVP N X σ_a σ_s g s ψ₀ u ↔
      SatisfiesPN N X σ_a σ_s g s u ∧ ∀ x ∈ X, u x 0 = momentVec N (ψ₀ x) := by rfl

/-- Classical solution predicate for the filtered spherical harmonics ($FP_N$) equations with a
prescribed spatiotemporal filter strength $\sigma_f : \mathbb{R}^3 \to \mathbb{R} \to \mathbb{R}$
(`\label{eq:FPN}`). -/
def SatisfiesFPN (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (σ_f : Space3 → ℝ → ℝ) (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ t > (0 : ℝ),
    (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ u x τ idx) t) ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    (fun idx ↦ deriv (fun τ ↦ u x τ idx) t) + transportOp N σ_a σ_s g (fun y ↦ u y t) x +
      σ_f x t • (filterMatrix N f *ᵥ u x t) = s x t

lemma satisfiesFPN_def (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ) (g f : ℝ → ℝ)
    (σ_f : Space3 → ℝ → ℝ) (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesFPN N X σ_a σ_s g f σ_f s u ↔
      ∀ x ∈ X, ∀ t > (0 : ℝ),
        (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ u x τ idx) t) ∧
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        (fun idx ↦ deriv (fun τ ↦ u x τ idx) t) + transportOp N σ_a σ_s g (fun y ↦ u y t) x +
          σ_f x t • (filterMatrix N f *ᵥ u x t) = s x t := by rfl

/-- Classical solution predicate for the data-driven $FP_N$ equations where the filter strength is
given locally by
$\sigma_f(\bm{x}, t) = \Sigma_f(\bm{\xi}(\mathbf{u})(\bm{x}, t), \mathbf{s}(\bm{x}, t); \bm{w})$
(`\label{eq:FPN}`, `\label{eq:parameterized-filter}`, and Eq. (17)). -/
def SatisfiesDataDrivenFPN {W : Type*} (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) : Prop :=
  SatisfiesFPN N X σ_a σ_s g f
    (fun x t ↦ filterAnsatz (featureMatrix N σ_a σ_s g (fun y ↦ u y t) x) (s x t) w) s u

lemma satisfiesDataDrivenFPN_def {W : Type*} (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (s u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPN N X σ_a σ_s g f filterAnsatz w s u ↔
      SatisfiesFPN N X σ_a σ_s g f
        (fun x t ↦ filterAnsatz (featureMatrix N σ_a σ_s g (fun y ↦ u y t) x) (s x t) w) s u := by
  rfl

/-- Initial-value problem for the data-driven $FP_N$ equations (Eq. (17a)–(17b)) with initial
kinetic distribution $\psi_0$. -/
def SatisfiesDataDrivenFPNIVP {W : Type*} (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) : Prop :=
  SatisfiesDataDrivenFPN N X σ_a σ_s g f filterAnsatz w s u ∧ ∀ x ∈ X, u x 0 = momentVec N (ψ₀ x)

lemma satisfiesDataDrivenFPNIVP_def {W : Type*} (N : ℕ) (X : Set Space3) (σ_a σ_s : Space3 → ℝ)
    (g f : ℝ → ℝ)
    (filterAnsatz : Matrix (HarmonicIndex N) (Fin 3) ℝ → (HarmonicIndex N → ℝ) → W → ℝ)
    (w : W) (s : Space3 → ℝ → (HarmonicIndex N → ℝ)) (ψ₀ : Space3 → Sphere2 → ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    SatisfiesDataDrivenFPNIVP N X σ_a σ_s g f filterAnsatz w s ψ₀ u ↔
      SatisfiesDataDrivenFPN N X σ_a σ_s g f filterAnsatz w s u ∧
        ∀ x ∈ X, u x 0 = momentVec N (ψ₀ x) := by
  rfl

end Papers.arxiv_2510_05452
