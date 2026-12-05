module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12861.HyperbolicGeometry
public import Papers.arxiv_2507_12861.HyperbolicSubmanifolds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Helices Associated to Parabolic Rotations

This module formalizes Subsection 3.3 of Rafael López, "A note on helices in the Euclidean space
and in the hyperbolic space" (`arXiv:2507.12861v1`), classifying general helices in the upper
half-space model `ℍ³` whose axis is the parabolic Killing vector field `P = ∂_x`.

## Main declarations

* `Papers.arxiv_2507_12861.horosphereFn` and `Papers.arxiv_2507_12861.horosphere`: the defining
  height function `(x, y, z) ↦ z - c` and the horosphere `ℋ_c = {(x, y, c) : x, y ∈ ℝ}` in `H3`.
* `Papers.arxiv_2507_12861.parabolicRotHelix`: the arc-length-parametrized helix
  `s ↦ (s c cos θ + x₀, s c sin θ + y₀, c)` (`c > 0`) on `ℋ_c` making angle `θ` with `P = ∂_x`,
  together with its speed, curvature (`κ = 1`), Frenet frame (`N = c e₃`,
  `B = c (sin θ, -cos θ, 0)`), torsion (`τ = 0`), axis decomposition `c P = cos θ T + sin θ B`,
  geodesic property in `ℋ_c`, and containment in the totally geodesic vertical plane
  `sin θ · x - cos θ · y = x₀ sin θ - y₀ cos θ`.
* `Papers.arxiv_2507_12861.theorem_t33`: complete classification of general helices with
  axis `P = ∂_x` and angle `θ` on an open interval `(a, b)` (`a < b`).
* `Papers.arxiv_2507_12861.parabolicRotHelixLiteral` and
  `Papers.arxiv_2507_12861.erratum_t33_eq_h3_counterexample`: the literal display formula
  `s ↦ (s cos θ + x₀, s sin θ + y₀, c)` from `\eqref{h3}` and a counterexample at `c = 2`, `θ = 0`
  showing its hyperbolic speed is `1 / 2 ≠ 1` and its hyperbolic curvature is `1 / 4 ≠ 1`.

## Source correspondence

* Subsection 3.3 (`\label{t33}`, `\eqref{h3}`, horospheres `\mathcal{H}_c`, and parabolic
  rotations `P = \partial_x`) of `helix-space-for-arxiv.tex`
  (`arXiv:2507.12861v1`).

## Formalization notes

* In `Theorem \ref{t33}` (`\eqref{h3}`, line 373 of `helix-space-for-arxiv.tex` in
  `arXiv:2507.12861v1`), the horizontal scale factor `c` derived in the proof (line 386,
  `x(s) = s c cos θ + x₀`, `y(s) = s c sin θ + y₀`) is omitted in the theorem display, and the
  vertical plane equation on line 398 writes `y₀ cos θ - x₀ sin θ` for the constant
  `x₀ sin θ - y₀ cos θ`.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_12861

/-! ### Horospheres in `H3` -/

/-- Defining function `(x, y, z) ↦ z - c` for the horizontal horosphere at height `c`. -/
def horosphereFn (c : ℝ) (x : ModelH3) : ℝ := x.snd - c

/-- The horizontal horosphere `ℋ_c = {(x, y, c) : x, y ∈ ℝ}` in `H3`. -/
def horosphere (c : ℝ) : Set H3 := {p | horosphereFn c p = 0}

theorem horosphereFn_def (c : ℝ) (x : ModelH3) : horosphereFn c x = x.snd - c := (rfl)

@[simp]
theorem horosphereFn_coe (c : ℝ) (p : H3) : horosphereFn c (p : ModelH3) = coordZ p - c := by
  rw [horosphereFn_def, snd_coe_eq_coordZ]

theorem mem_horosphere_iff (c : ℝ) (p : H3) : p ∈ horosphere c ↔ coordZ p = c := by
  simp [horosphere, sub_eq_zero]

private theorem e1Model_eq_mkModel : e1Model = mkModel 1 0 0 :=
  ext_model (by simp) (by simp) (by simp)

private theorem e3Model_eq_mkModel : e3Model = mkModel 0 0 1 :=
  ext_model (by simp) (by simp) (by simp)

private theorem norm_e1Model : ‖e1Model‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e1Model_left, fst_e1Model_zero, Real.sqrt_one]

/-- The Euclidean gradient of `horosphereFn c` is the upward unit normal `e3Model`. -/
theorem gradient_horosphereFn (c : ℝ) (x : ModelH3) : gradient (horosphereFn c) x = e3Model := by
  rw [e3Model_eq_mkModel]
  refine gradient_eq_mkModel fun v ↦ ?_
  have hf : horosphereFn c =
      fun y : ModelH3 ↦ (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) y - c := rfl
  have hd : HasFDerivAt (horosphereFn c)
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) x := by
    rw [hf]
    exact (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.sub_const c
  rw [hd.fderiv]
  simp

/-! ### Affine horizontal curves in a horosphere -/

private def affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) (s : ℝ) : H3 :=
  mkH3 (s * vx + x₀) (s * vy + y₀) c hc

private theorem coe_comp_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) :
    (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) =
      fun s : ℝ ↦ mkModel (s * vx + x₀) (s * vy + y₀) c := by
  ext s
  simp [affineHorosphereCurve]

private theorem hasDerivAt_coe_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) (s : ℝ) :
    HasDerivAt (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc)
      (mkModel vx vy 0) s := by
  have hx : HasDerivAt (fun t : ℝ ↦ t * vx + x₀) vx s := by
    simpa using ((hasDerivAt_id s).mul_const vx).add_const x₀
  have hy : HasDerivAt (fun t : ℝ ↦ t * vy + y₀) vy s := by
    simpa using ((hasDerivAt_id s).mul_const vy).add_const y₀
  have hsum := ((hx.smul_const e1Model).add (hy.smul_const e2Model)).add_const (c • e3Model)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [coe_comp_affineHorosphereCurve]
    apply ext_model <;> simp
  · apply ext_model <;> simp

private theorem deriv_coe_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) (s : ℝ) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) s =
      mkModel vx vy 0 :=
  (hasDerivAt_coe_affineHorosphereCurve vx vy x₀ y₀ c hc s).deriv

private theorem contDiff_coe_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) :
    ContDiff ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) := by
  have heq : (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) =
      fun t : ℝ ↦ (t * vx + x₀) • e1Model + (t * vy + y₀) • e2Model + c • e3Model := by
    ext t
    rw [coe_comp_affineHorosphereCurve]
    apply ext_model <;> simp
  rw [heq]
  have hx : ContDiff ℝ 2 (fun t : ℝ ↦ t * vx + x₀) :=
    (contDiff_id.mul contDiff_const).add contDiff_const
  have hy : ContDiff ℝ 2 (fun t : ℝ ↦ t * vy + y₀) :=
    (contDiff_id.mul contDiff_const).add contDiff_const
  exact ((hx.smul contDiff_const).add (hy.smul contDiff_const)).add contDiff_const

private theorem hypNorm_deriv_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) (s : ℝ) :
    hypNorm (affineHorosphereCurve vx vy x₀ y₀ c hc s)
        (deriv (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) s) =
      Real.sqrt (vx ^ 2 + vy ^ 2) / c := by
  rw [hypNorm_def, deriv_coe_affineHorosphereCurve, norm_eq_sqrt_real_inner, inner_mkModel]
  have hz : coordZ (affineHorosphereCurve vx vy x₀ y₀ c hc s) = c :=
    coordZ_mkH3 _ _ _ hc
  rw [hz]
  ring_nf

private theorem hypAccel_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) (s : ℝ) :
    hypAccel (affineHorosphereCurve vx vy x₀ y₀ c hc) s = ((vx ^ 2 + vy ^ 2) / c) • e3Model := by
  have hderiv_fn :
      deriv (TauCeti.UpperHalfSpace.coe ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) =
        fun _ : ℝ ↦ mkModel vx vy 0 := by
    ext t
    exact deriv_coe_affineHorosphereCurve vx vy x₀ y₀ c hc t
  have hz_fn : (coordZ ∘ affineHorosphereCurve vx vy x₀ y₀ c hc) = fun _ : ℝ ↦ c := by
    ext t
    exact coordZ_mkH3 _ _ _ hc
  have hz_val : coordZ (affineHorosphereCurve vx vy x₀ y₀ c hc s) = c :=
    coordZ_mkH3 _ _ _ hc
  rw [hypAccel_def, hypCovDerivAlong_def, hderiv_fn, hz_fn, deriv_const, deriv_const, hz_val,
    snd_mkModel, inner_mkModel]
  simp only [zero_div, zero_smul, sub_self, zero_add]
  congr 1
  ring

private theorem hypCurvature_affineHorosphereCurve (vx vy x₀ y₀ c : ℝ) (hc : 0 < c) (s : ℝ) :
    hypCurvature (affineHorosphereCurve vx vy x₀ y₀ c hc) s = (vx ^ 2 + vy ^ 2) / c ^ 2 := by
  have hz : coordZ (affineHorosphereCurve vx vy x₀ y₀ c hc s) = c :=
    coordZ_mkH3 _ _ _ hc
  have he3 : ‖e3Model‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_e3Model_left, snd_e3Model, Real.sqrt_one]
  rw [hypCurvature_def, hypAccel_affineHorosphereCurve, hypNorm_smul, hypNorm_def, hz, he3,
    abs_div, abs_of_nonneg (by positivity), abs_of_pos hc]
  field_simp [hc.ne']

/-! ### Helices for parabolic rotations `P = ∂_x` -/

/-- Arc-length-parametrized general helix in `H3` with axis `P = ∂_x`, angle `θ`, and height
`c > 0`, lying on the horosphere `ℋ_c`. -/
def parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) : H3 :=
  mkH3 (s * c * Real.cos θ + x₀) (s * c * Real.sin θ + y₀) c hc

theorem parabolicRotHelix_def (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    parabolicRotHelix x₀ y₀ c θ hc s =
      mkH3 (s * c * Real.cos θ + x₀) (s * c * Real.sin θ + y₀) c hc :=
  (rfl)

@[simp]
theorem coordX_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    coordX (parabolicRotHelix x₀ y₀ c θ hc s) = s * c * Real.cos θ + x₀ :=
  coordX_mkH3 _ _ _ hc

@[simp]
theorem coordY_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    coordY (parabolicRotHelix x₀ y₀ c θ hc s) = s * c * Real.sin θ + y₀ :=
  coordY_mkH3 _ _ _ hc

@[simp]
theorem coordZ_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    coordZ (parabolicRotHelix x₀ y₀ c θ hc s) = c :=
  coordZ_mkH3 _ _ _ hc

private theorem parabolicRotHelix_eq_affine (x₀ y₀ c θ : ℝ) (hc : 0 < c) :
    parabolicRotHelix x₀ y₀ c θ hc =
      affineHorosphereCurve (c * Real.cos θ) (c * Real.sin θ) x₀ y₀ c hc := by
  ext s
  simp [parabolicRotHelix, affineHorosphereCurve, mul_assoc]

/-- Every curve `parabolicRotHelix x₀ y₀ c θ hc` is parametrized by hyperbolic arc-length. -/
theorem hypNorm_deriv_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypNorm (parabolicRotHelix x₀ y₀ c θ hc s)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ parabolicRotHelix x₀ y₀ c θ hc) s) = 1 := by
  rw [parabolicRotHelix_eq_affine, hypNorm_deriv_affineHorosphereCurve]
  have hsq : (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 = c ^ 2 := by
    linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq hc.le, div_self hc.ne']

/-- Along `parabolicRotHelix x₀ y₀ c θ hc`, the parabolic Killing vector field `P = ∂_x` has
constant hyperbolic length `1 / c`. -/
theorem hypNorm_hypFieldP_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypNorm (parabolicRotHelix x₀ y₀ c θ hc s)
      (hypFieldPModel (parabolicRotHelix x₀ y₀ c θ hc s)) = 1 / c := by
  rw [hypNorm_def, hypFieldPModel_def, norm_e1Model, coordZ_parabolicRotHelix]

/-- Every curve `parabolicRotHelix x₀ y₀ c θ hc` is a general helix in `H3` with axis `P = ∂_x`
and constant angle `θ`. -/
theorem isHypGeneralHelixOn_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) :
    IsHypGeneralHelixOn (parabolicRotHelix x₀ y₀ c θ hc) hypFieldPModel Set.univ θ := by
  rw [isHypGeneralHelixOn_iff]
  refine ⟨?_, fun s _ ↦ hypNorm_deriv_parabolicRotHelix x₀ y₀ c θ hc s,
    ⟨1 / c, by positivity, fun s _ ↦ hypNorm_hypFieldP_parabolicRotHelix x₀ y₀ c θ hc s⟩,
    fun s _ ↦ ?_⟩
  · rw [parabolicRotHelix_eq_affine]
    exact (contDiff_coe_affineHorosphereCurve
      (c * Real.cos θ) (c * Real.sin θ) x₀ y₀ c hc).contDiffOn
  · rw [hypNorm_hypFieldP_parabolicRotHelix, hypInner_def, parabolicRotHelix_eq_affine,
      deriv_coe_affineHorosphereCurve]
    have hz : coordZ (affineHorosphereCurve (c * Real.cos θ) (c * Real.sin θ) x₀ y₀ c hc s) = c :=
      coordZ_mkH3 _ _ _ hc
    rw [hypFieldPModel_def, hz, inner_e1Model_left, fst_mkModel_zero]
    field_simp [hc.ne']

/-- The hyperbolic covariant acceleration of `parabolicRotHelix x₀ y₀ c θ hc` is `c • e3Model`. -/
theorem hypAccel_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypAccel (parabolicRotHelix x₀ y₀ c θ hc) s = c • e3Model := by
  rw [parabolicRotHelix_eq_affine, hypAccel_affineHorosphereCurve]
  have h1 : (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 = c ^ 2 := by
    linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [h1]; field_simp [hc.ne']

/-- Every curve `parabolicRotHelix x₀ y₀ c θ hc` has constant hyperbolic curvature `1`. -/
theorem hypCurvature_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypCurvature (parabolicRotHelix x₀ y₀ c θ hc) s = 1 := by
  rw [parabolicRotHelix_eq_affine, hypCurvature_affineHorosphereCurve]
  have h1 : (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 = c ^ 2 := by
    linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [h1, div_self (pow_ne_zero 2 hc.ne')]

/-- The hyperbolic principal unit normal of `parabolicRotHelix x₀ y₀ c θ hc` is `c • e3Model`. -/
theorem hypNormal_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypNormal (parabolicRotHelix x₀ y₀ c θ hc) s = c • e3Model := by
  rw [hypNormal_def, hypCurvature_parabolicRotHelix, hypAccel_parabolicRotHelix, inv_one, one_smul]

/-- The hyperbolic binormal vector of `parabolicRotHelix x₀ y₀ c θ hc` is
`c * (sin θ, -cos θ, 0)`. -/
theorem hypBinormal_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypBinormal (parabolicRotHelix x₀ y₀ c θ hc) s =
      mkModel (c * Real.sin θ) (-c * Real.cos θ) 0 := by
  rw [hypBinormal_def, hypNormal_parabolicRotHelix, parabolicRotHelix_eq_affine,
    deriv_coe_affineHorosphereCurve, hypCross_def]
  have hz : coordZ (affineHorosphereCurve (c * Real.cos θ) (c * Real.sin θ) x₀ y₀ c hc s) = c :=
    coordZ_mkH3 _ _ _ hc
  rw [hz]
  apply ext_model <;> simp <;> field_simp [hc.ne']

/-- Every curve `parabolicRotHelix x₀ y₀ c θ hc` has identically zero hyperbolic torsion. -/
theorem hypTorsion_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypTorsion (parabolicRotHelix x₀ y₀ c θ hc) s = 0 := by
  have hn_fn : hypNormal (parabolicRotHelix x₀ y₀ c θ hc) = fun _ : ℝ ↦ c • e3Model := by
    ext u
    exact hypNormal_parabolicRotHelix x₀ y₀ c θ hc u
  have hz_fn : (coordZ ∘ parabolicRotHelix x₀ y₀ c θ hc) = fun _ : ℝ ↦ c := by
    ext u
    exact coordZ_parabolicRotHelix x₀ y₀ c θ hc u
  rw [hypTorsion_def, hypCovDerivAlong_def, hn_fn, hz_fn, deriv_const, deriv_const,
    coordZ_parabolicRotHelix x₀ y₀ c θ hc, parabolicRotHelix_eq_affine x₀ y₀ c θ hc,
    deriv_coe_affineHorosphereCurve, e3Model_eq_mkModel]
  simp only [zero_div, zero_smul, sub_self, zero_sub, mkModel_smul, mul_zero, mul_one,
    snd_mkModel, inner_mkModel, add_zero, div_self hc.ne', one_mul, zero_mul]
  rw [hypInner_neg_left,
    ← deriv_coe_affineHorosphereCurve (c * Real.cos θ) (c * Real.sin θ) x₀ y₀ c hc,
    ← parabolicRotHelix_eq_affine x₀ y₀ c θ hc, hypInner_comm,
    hypInner_binormal_tangent_eq_zero, neg_zero]

/-- Decomposition of the axis field `P = ∂_x` along `parabolicRotHelix x₀ y₀ c θ hc` in the
Frenet frame: `c • P = cos θ • T + sin θ • B`. -/
theorem axis_decomp_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    c • hypFieldPModel (parabolicRotHelix x₀ y₀ c θ hc s) =
      Real.cos θ • deriv (TauCeti.UpperHalfSpace.coe ∘ parabolicRotHelix x₀ y₀ c θ hc) s +
        Real.sin θ • hypBinormal (parabolicRotHelix x₀ y₀ c θ hc) s := by
  rw [hypFieldPModel_def, e1Model_eq_mkModel, hypBinormal_parabolicRotHelix,
    parabolicRotHelix_eq_affine, deriv_coe_affineHorosphereCurve]
  apply ext_model
  · simp only [mkModel_smul, mul_one, mkModel_add, fst_mkModel_zero]
    calc
      c = c * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = Real.cos θ * (c * Real.cos θ) + Real.sin θ * (c * Real.sin θ) := by ring
  · simp only [mkModel_smul, mul_zero, mkModel_add, fst_mkModel_one]
    ring
  · simp

/-- Every curve `parabolicRotHelix x₀ y₀ c θ hc` lies on the horosphere `{z = c}` and is a
geodesic in that horosphere. -/
theorem isGeodesicInImplicitSurfaceOn_parabolicRotHelix (x₀ y₀ c θ : ℝ) (hc : 0 < c) :
    IsGeodesicInImplicitSurfaceOn (parabolicRotHelix x₀ y₀ c θ hc) (horosphereFn c) Set.univ := by
  rw [isGeodesicInImplicitSurfaceOn_iff]
  refine ⟨?_, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
  · rw [parabolicRotHelix_eq_affine]
    exact (contDiff_coe_affineHorosphereCurve
      (c * Real.cos θ) (c * Real.sin θ) x₀ y₀ c hc).contDiffOn
  · simp
  · refine ⟨c, ?_⟩
    rw [hypAccel_parabolicRotHelix, gradient_horosphereFn]

/-- Every curve `parabolicRotHelix x₀ y₀ c θ hc` is contained in the totally geodesic vertical
plane `sin θ · x - cos θ · y = x₀ sin θ - y₀ cos θ`. -/
theorem parabolicRotHelix_mem_verticalPlane (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    Real.sin θ * coordX (parabolicRotHelix x₀ y₀ c θ hc s) -
        Real.cos θ * coordY (parabolicRotHelix x₀ y₀ c θ hc s) =
      x₀ * Real.sin θ - y₀ * Real.cos θ := by
  simp only [coordX_parabolicRotHelix, coordY_parabolicRotHelix]
  ring

/-- Set-membership form of `parabolicRotHelix_mem_verticalPlane`: every curve
`parabolicRotHelix x₀ y₀ c θ hc` lies in the totally geodesic vertical plane
`verticalPlane (Real.sin θ) (-Real.cos θ) (x₀ * Real.sin θ - y₀ * Real.cos θ)`. -/
theorem parabolicRotHelix_mem_verticalPlane_set (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    parabolicRotHelix x₀ y₀ c θ hc s ∈
      verticalPlane (Real.sin θ) (-Real.cos θ) (x₀ * Real.sin θ - y₀ * Real.cos θ) := by
  rw [mem_verticalPlane_iff]
  linear_combination parabolicRotHelix_mem_verticalPlane x₀ y₀ c θ hc s

/-! ### Classification theorem (`Theorem \ref{t33}`) -/

private theorem theorem_t33_mpr {a b : ℝ} (γ : ℝ → H3) (θ : ℝ)
    (h : ∃ (x₀ y₀ c : ℝ) (hc : 0 < c) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧
      ∀ s ∈ Set.Ioo a b,
        γ s = mkH3 (s * c * Real.cos θ + x₀) (σ * s * c * Real.sin θ + y₀) c hc) :
    IsHypGeneralHelixOn γ hypFieldPModel (Set.Ioo a b) θ := by
  rcases h with ⟨x₀, y₀, c, hc, σ, hσ, hγ_eq⟩
  have hσ_sq : σ ^ 2 = 1 := by
    rcases mem_insert_iff.1 hσ with rfl | h1
    · norm_num
    · rw [mem_singleton_iff.1 h1]
      norm_num
  let γ₀ := affineHorosphereCurve (c * Real.cos θ) (σ * c * Real.sin θ) x₀ y₀ c hc
  have hγ_coe_eq : EqOn (TauCeti.UpperHalfSpace.coe ∘ γ) (TauCeti.UpperHalfSpace.coe ∘ γ₀)
      (Set.Ioo a b) := by
    intro s hs
    simp only [Function.comp_apply, hγ_eq s hs, γ₀, affineHorosphereCurve]
    congr 2 <;> ring
  rw [isHypGeneralHelixOn_iff]
  have hderiv_eq : ∀ s ∈ Set.Ioo a b,
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s =
        mkModel (c * Real.cos θ) (σ * c * Real.sin θ) 0 := by
    intro s hs
    have hev : (TauCeti.UpperHalfSpace.coe ∘ γ) =ᶠ[𝓝 s] (TauCeti.UpperHalfSpace.coe ∘ γ₀) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hγ_coe_eq
    rw [hev.deriv_eq, deriv_coe_affineHorosphereCurve]
  have hz_eq : ∀ s ∈ Set.Ioo a b, coordZ (γ s) = c := by
    intro s hs
    rw [hγ_eq s hs, coordZ_mkH3]
  have hsq : (c * Real.cos θ) ^ 2 + (σ * c * Real.sin θ) ^ 2 = c ^ 2 := by
    calc
      (c * Real.cos θ) ^ 2 + (σ * c * Real.sin θ) ^ 2
          = c ^ 2 * (Real.cos θ ^ 2 + σ ^ 2 * Real.sin θ ^ 2) := by ring
      _ = c ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hσ_sq, one_mul]
      _ = c ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨(contDiff_coe_affineHorosphereCurve _ _ _ _ c hc).contDiffOn.congr hγ_coe_eq,
    fun s hs ↦ ?_, ⟨1 / c, by positivity, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [hypNorm_def, hderiv_eq s hs, hz_eq s hs, norm_eq_sqrt_real_inner, inner_mkModel]
    have h0 : c * Real.cos θ * (c * Real.cos θ) +
        σ * c * Real.sin θ * (σ * c * Real.sin θ) + 0 * 0 = c ^ 2 := by
      linarith [sq (c * Real.cos θ), sq (σ * c * Real.sin θ)]
    rw [h0, Real.sqrt_sq hc.le, div_self hc.ne']
  · have he1 : ‖e1Model‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, inner_e1Model_left, fst_e1Model_zero, Real.sqrt_one]
    rw [hypNorm_def, hypFieldPModel_def, he1, hz_eq s hs]
  · have he1 : ‖e1Model‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, inner_e1Model_left, fst_e1Model_zero, Real.sqrt_one]
    rw [hypInner_def, hypNorm_def, hypFieldPModel_def, he1, hz_eq s hs, hderiv_eq s hs,
      inner_e1Model_left, fst_mkModel_zero]
    field_simp [hc.ne']

/-- Classification of general helices in `H3` with axis `P = ∂_x` and angle `θ` on an open
interval `Ioo a b` (`a < b`): `γ` is a general helix with axis `P = ∂_x` and angle `θ` if and
only if there exist `x₀ y₀ c : ℝ` with `0 < c` and a sign `σ ∈ {-1, 1}` such that
`γ s = mkH3 (s * c * cos θ + x₀) (σ * s * c * sin θ + y₀) c hc` on `Ioo a b`. -/
theorem theorem_t33 {a b : ℝ} (hab : a < b) (γ : ℝ → H3) (θ : ℝ) :
    IsHypGeneralHelixOn γ hypFieldPModel (Set.Ioo a b) θ ↔
      ∃ (x₀ y₀ c : ℝ) (hc : 0 < c) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧
        ∀ s ∈ Set.Ioo a b,
          γ s = mkH3 (s * c * Real.cos θ + x₀) (σ * s * c * Real.sin θ + y₀) c hc := by
  refine ⟨fun hhelix ↦ ?_, theorem_t33_mpr γ θ⟩
  rw [isHypGeneralHelixOn_iff] at hhelix
  rcases hhelix with ⟨hcd, hunit, ⟨k, _, hk_norm⟩, hangle⟩
  let f : ℝ → ModelH3 := TauCeti.UpperHalfSpace.coe ∘ γ
  let x : ℝ → ℝ := fun s ↦ (f s).fst 0
  let y : ℝ → ℝ := fun s ↦ (f s).fst 1
  let z : ℝ → ℝ := fun s ↦ (f s).snd
  have he1 : ‖e1Model‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_e1Model_left, fst_e1Model_zero, Real.sqrt_one]
  -- Step 1: Constant length of `P = ∂_x` forces constant height `z = c > 0`.
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hk_pos : 0 < k := by
    rw [← hk_norm ((a + b) / 2) hs₀, hypNorm_def, hypFieldPModel_def, he1]
    exact one_div_pos.2 (coordZ_pos _)
  let c : ℝ := k⁻¹
  have hc : 0 < c := inv_pos.2 hk_pos
  have hz_const : ∀ s ∈ Set.Ioo a b, coordZ (γ s) = c := by
    intro s hs
    have h1 := hk_norm s hs
    rw [hypNorm_def, hypFieldPModel_def, he1] at h1
    have hne : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
    have hmul : 1 = k * coordZ (γ s) := (div_eq_iff hne).1 h1
    calc
      coordZ (γ s) = k⁻¹ * (k * coordZ (γ s)) := by field_simp [hk_pos.ne']
      _ = c := by rw [← hmul, mul_one]
  -- Step 2: Regularity and component derivatives of `f = coe ∘ γ` on `Ioo a b`.
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo a b) := hcd.differentiableOn (by norm_num)
  have hf_at : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ f s := fun s hs ↦
    hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hx_at : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ x s := fun s hs ↦
    ((EuclideanSpace.proj (0 : Fin 2)).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).differentiableAt.comp s (hf_at s hs)
  have hy_at : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s := fun s hs ↦
    ((EuclideanSpace.proj (1 : Fin 2)).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).differentiableAt.comp s (hf_at s hs)
  have hderiv_x : ∀ s ∈ Set.Ioo a b, (deriv f s).fst 0 = deriv x s := by
    intro s hs
    have h := (((EuclideanSpace.proj (0 : Fin 2)).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt s
        (hf_at s hs).hasDerivAt).deriv
    exact h.symm
  have hderiv_y : ∀ s ∈ Set.Ioo a b, (deriv f s).fst 1 = deriv y s := by
    intro s hs
    have h := (((EuclideanSpace.proj (1 : Fin 2)).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt s
        (hf_at s hs).hasDerivAt).deriv
    exact h.symm
  have hderiv_z : ∀ s ∈ Set.Ioo a b, (deriv f s).snd = 0 := by
    intro s hs
    have hz_ev : z =ᶠ[𝓝 s] fun _ : ℝ ↦ c := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      change (γ t : ModelH3).snd = c
      rw [snd_coe_eq_coordZ, hz_const t ht]
    have h := ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivAt s
      (hf_at s hs).hasDerivAt).deriv
    have hz_d : deriv (⇑(WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) ∘ f) s = 0 := by
      simpa only [Function.comp_def, WithLp.sndL_apply] using hz_ev.deriv_eq.trans (deriv_const s c)
    simpa only [WithLp.sndL_apply] using h.symm.trans hz_d
  -- Step 3: Constant-angle equation gives `deriv x s = c * cos θ`.
  have hdx_eq : ∀ s ∈ Set.Ioo a b, deriv x s = c * Real.cos θ := by
    intro s hs
    have hang := hangle s hs
    rw [hypInner_def, hypNorm_def, hypFieldPModel_def, he1, hz_const s hs,
      inner_e1Model_left] at hang
    change (deriv f s).fst 0 / c ^ 2 = 1 / c * Real.cos θ at hang
    rw [hderiv_x s hs] at hang
    have hmul := (div_eq_iff (pow_ne_zero 2 hc.ne')).1 hang
    calc
      deriv x s = (1 / c * Real.cos θ) * c ^ 2 := hmul
      _ = c * Real.cos θ := by field_simp [hc.ne']
  -- Step 4: Unit-speed condition gives `(deriv y s) ^ 2 = (c * sin θ) ^ 2`.
  have hdy_sq : ∀ s ∈ Set.Ioo a b, (deriv y s) ^ 2 = (c * Real.sin θ) ^ 2 := by
    intro s hs
    have hu := hunit s hs
    have hsq1 : hypNorm (γ s) (deriv f s) ^ 2 = 1 := by
      rw [hu, one_pow]
    rw [← hypInner_self, hypInner_def, inner_model_eq, hz_const s hs, hderiv_x s hs,
      hderiv_y s hs, hderiv_z s hs, hdx_eq s hs] at hsq1
    have hmul := (div_eq_iff (pow_ne_zero 2 hc.ne')).1 hsq1
    have hcos_sin : c ^ 2 - (c * Real.cos θ) ^ 2 = (c * Real.sin θ) ^ 2 := by
      calc
        c ^ 2 - (c * Real.cos θ) ^ 2 = c ^ 2 * (1 - Real.cos θ ^ 2) := by ring
        _ = c ^ 2 * Real.sin θ ^ 2 := by
            rw [← Real.cos_sq_add_sin_sq θ]
            ring
        _ = (c * Real.sin θ) ^ 2 := by ring
    linarith
  -- Step 5: Continuity of `deriv y` on connected `Ioo a b` fixes a single sign `σ ∈ {-1, 1}`.
  have hderiv_f_cont : ContinuousOn (deriv f) (Set.Ioo a b) :=
    (hcd.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).continuousOn
  have hderiv_y_cont : ContinuousOn (deriv y) (Set.Ioo a b) := by
    have heq : EqOn (deriv y) (fun s ↦ ((EuclideanSpace.proj (1 : Fin 2)).comp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) (deriv f s)) (Set.Ioo a b) :=
      fun s hs ↦ (hderiv_y s hs).symm
    exact (((EuclideanSpace.proj (1 : Fin 2)).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).continuous.comp_continuousOn
      hderiv_f_cont).congr heq
  have hσ_exists : ∃ σ : ℝ, σ ∈ ({-1, 1} : Set ℝ) ∧
      ∀ s ∈ Set.Ioo a b, deriv y s = σ * c * Real.sin θ := by
    by_cases hsin : Real.sin θ = 0
    · refine ⟨1, by simp, fun s hs ↦ ?_⟩
      have h0 : (deriv y s) ^ 2 = 0 := by rw [hdy_sq s hs, hsin, mul_zero, sq, mul_zero]
      rw [sq_eq_zero_iff.1 h0, hsin, mul_zero]
    · have hcsin_ne : c * Real.sin θ ≠ 0 := mul_ne_zero hc.ne' hsin
      let g : ℝ → ℝ := fun s ↦ deriv y s / (c * Real.sin θ)
      have hg_cont : ContinuousOn g (Set.Ioo a b) := hderiv_y_cont.div_const (c * Real.sin θ)
      have hg_sq : ∀ s ∈ Set.Ioo a b, (g s) ^ 2 = 1 := by
        intro s hs
        dsimp only [g]
        rw [div_pow, hdy_sq s hs, div_self (pow_ne_zero 2 hcsin_ne)]
      have hg_mem : ∀ s ∈ Set.Ioo a b, g s ∈ ({-1, 1} : Set ℝ) := by
        intro s hs
        have h1 : g s = 1 ∨ g s = -1 := sq_eq_one_iff.1 (hg_sq s hs)
        rcases h1 with hpos | hneg
        · simp [hpos]
        · simp [hneg]
      let σ : ℝ := g ((a + b) / 2)
      refine ⟨σ, hg_mem ((a + b) / 2) hs₀, fun s hs ↦ ?_⟩
      have hgs_eq : g s = σ := by
        by_contra hne
        have hσ_cases : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 (hg_sq ((a + b) / 2) hs₀)
        have hgs_cases : g s = 1 ∨ g s = -1 := sq_eq_one_iff.1 (hg_sq s hs)
        have h0_mem : (0 : ℝ) ∈ Set.uIcc σ (g s) := by
          rcases hσ_cases with hσ1 | hσm1 <;> rcases hgs_cases with hg1 | hgm1
          · exact absurd (hg1.trans hσ1.symm) hne
          · rw [hσ1, hgm1]
            exact Set.mem_uIcc.2 (Or.inr ⟨by norm_num, by norm_num⟩)
          · rw [hσm1, hg1]
            exact Set.mem_uIcc.2 (Or.inl ⟨by norm_num, by norm_num⟩)
          · exact absurd (hgm1.trans hσm1.symm) hne
        have huicc_sub : Set.uIcc ((a + b) / 2) s ⊆ Set.Ioo a b := fun t ht ↦
          ⟨lt_of_lt_of_le (lt_min hs₀.1 hs.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hs₀.2 hs.2)⟩
        rcases intermediate_value_uIcc (hg_cont.mono huicc_sub) h0_mem with ⟨t, ht, hgt⟩
        have ht_sq := hg_sq t (huicc_sub ht)
        rw [hgt] at ht_sq
        norm_num at ht_sq
      have hdiv : deriv y s / (c * Real.sin θ) = σ := hgs_eq
      calc
        deriv y s = σ * (c * Real.sin θ) := (div_eq_iff hcsin_ne).1 hdiv
        _ = σ * c * Real.sin θ := by ring
  rcases hσ_exists with ⟨σ, hσ_mem, hdy_eq⟩
  -- Step 6: Integrate `x'` and `y'` on the convex open interval `Ioo a b`.
  let φx : ℝ → ℝ := fun s ↦ x s - s * c * Real.cos θ
  let φy : ℝ → ℝ := fun s ↦ y s - σ * s * c * Real.sin θ
  have hconst_of_hasDerivAt_zero : ∀ {ψ : ℝ → ℝ},
      (∀ t ∈ Set.Ioo a b, HasDerivAt ψ 0 t) → ∀ s ∈ Set.Ioo a b, ψ s = ψ ((a + b) / 2) := by
    intro ψ hψ s hs
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Ioo a b)
      (fun t ht ↦ (hψ t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_) hs hs₀
    rw [fderivWithin_of_isOpen isOpen_Ioo ht]
    ext
    simp [(hψ t ht).deriv]
  have hφx_const : ∀ s ∈ Set.Ioo a b, φx s = φx ((a + b) / 2) := by
    refine hconst_of_hasDerivAt_zero fun t ht ↦ ?_
    have hd1 : HasDerivAt (fun u : ℝ ↦ u * c * Real.cos θ) (c * Real.cos θ) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).mul_const (c * Real.cos θ))
    exact ((hx_at t ht).hasDerivAt.sub hd1).congr_deriv (by rw [hdx_eq t ht, sub_self])
  have hφy_const : ∀ s ∈ Set.Ioo a b, φy s = φy ((a + b) / 2) := by
    refine hconst_of_hasDerivAt_zero fun t ht ↦ ?_
    have hd1 : HasDerivAt (fun u : ℝ ↦ σ * u * c * Real.sin θ) (σ * c * Real.sin θ) t := by
      have hlin :
          (fun u : ℝ ↦ σ * u * c * Real.sin θ) = fun u : ℝ ↦ u * (σ * c * Real.sin θ) := by
        ext u
        ring
      rw [hlin]
      simpa using ((hasDerivAt_id t).mul_const (σ * c * Real.sin θ))
    exact ((hy_at t ht).hasDerivAt.sub hd1).congr_deriv (by rw [hdy_eq t ht, sub_self])
  have hcoordX_eq : ∀ p : H3, coordX p = (p : ModelH3).fst 0 := fun p ↦ by
    rw [← fst_mkModel_zero (coordX p) (coordY p) (coordZ p), mkModel_coord]
  have hcoordY_eq : ∀ p : H3, coordY p = (p : ModelH3).fst 1 := fun p ↦ by
    rw [← fst_mkModel_one (coordX p) (coordY p) (coordZ p), mkModel_coord]
  refine ⟨φx ((a + b) / 2), φy ((a + b) / 2), c, hc, σ, hσ_mem, fun s hs ↦ ?_⟩
  apply ext_h3
  · rw [coordX_mkH3, hcoordX_eq]
    have hx_val := hφx_const s hs
    dsimp only [φx, x, f, Function.comp_apply] at hx_val ⊢
    linarith
  · rw [coordY_mkH3, hcoordY_eq]
    have hy_val := hφy_const s hs
    dsimp only [φy, y, f, Function.comp_apply] at hy_val ⊢
    linarith
  · rw [coordZ_mkH3, hz_const s hs]

/-! ### Counterexample to the literal parametrization `\eqref{h3}` -/

/-- Literal coordinate parametrization `s ↦ (s cos θ + x₀, s sin θ + y₀, c)` written in display
`\eqref{h3}` of the source paper, omitting the horizontal scale factor `c` when `c ≠ 1`. -/
def parabolicRotHelixLiteral (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) : H3 :=
  mkH3 (s * Real.cos θ + x₀) (s * Real.sin θ + y₀) c hc

theorem parabolicRotHelixLiteral_def (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    parabolicRotHelixLiteral x₀ y₀ c θ hc s =
      mkH3 (s * Real.cos θ + x₀) (s * Real.sin θ + y₀) c hc :=
  (rfl)

/-- The literal parametrization `parabolicRotHelixLiteral` has hyperbolic speed `1 / c`. -/
theorem hypNorm_deriv_parabolicRotHelixLiteral (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypNorm (parabolicRotHelixLiteral x₀ y₀ c θ hc s)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ parabolicRotHelixLiteral x₀ y₀ c θ hc) s) = 1 / c := by
  change hypNorm (affineHorosphereCurve (Real.cos θ) (Real.sin θ) x₀ y₀ c hc s)
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        affineHorosphereCurve (Real.cos θ) (Real.sin θ) x₀ y₀ c hc) s) = 1 / c
  rw [hypNorm_deriv_affineHorosphereCurve, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The literal parametrization `parabolicRotHelixLiteral` has hyperbolic curvature `1 / c ^ 2`. -/
theorem hypCurvature_parabolicRotHelixLiteral (x₀ y₀ c θ : ℝ) (hc : 0 < c) (s : ℝ) :
    hypCurvature (parabolicRotHelixLiteral x₀ y₀ c θ hc) s = 1 / c ^ 2 := by
  change hypCurvature (affineHorosphereCurve (Real.cos θ) (Real.sin θ) x₀ y₀ c hc) s = 1 / c ^ 2
  rw [hypCurvature_affineHorosphereCurve, Real.cos_sq_add_sin_sq]

/-- Counterexample at `(x₀, y₀, c, θ) = (0, 0, 2, 0)` showing that the literal coordinate
parametrization `parabolicRotHelixLiteral` has hyperbolic speed `1 / 2 ≠ 1` and hyperbolic
curvature `1 / 4 ≠ 1` for every `s : ℝ`. -/
theorem erratum_t33_eq_h3_counterexample (s : ℝ) :
    hypNorm (parabolicRotHelixLiteral 0 0 2 0 (by norm_num) s)
        (deriv (TauCeti.UpperHalfSpace.coe ∘ parabolicRotHelixLiteral 0 0 2 0 (by norm_num)) s) =
      1 / 2 ∧
    hypNorm (parabolicRotHelixLiteral 0 0 2 0 (by norm_num) s)
        (deriv (TauCeti.UpperHalfSpace.coe ∘ parabolicRotHelixLiteral 0 0 2 0 (by norm_num)) s) ≠
      1 ∧
    hypCurvature (parabolicRotHelixLiteral 0 0 2 0 (by norm_num)) s = 1 / 4 ∧
    hypCurvature (parabolicRotHelixLiteral 0 0 2 0 (by norm_num)) s ≠ 1 := by
  have hspeed := hypNorm_deriv_parabolicRotHelixLiteral 0 0 2 0 (by norm_num) s
  have hcurv := hypCurvature_parabolicRotHelixLiteral 0 0 2 0 (by norm_num) s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hspeed, hcurv]

private theorem sigma_eq_neg_one_or_one {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    σ = -1 ∨ σ = 1 := by
  simpa only [mem_insert_iff, mem_singleton_iff] using hσ

private theorem sigma_cos_eq {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (θ : ℝ) :
    Real.cos (σ * θ) = Real.cos θ := by
  rcases sigma_eq_neg_one_or_one hσ with rfl | rfl <;> simp

private theorem sigma_sin_eq {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (θ : ℝ) :
    Real.sin (σ * θ) = σ * Real.sin θ := by
  rcases sigma_eq_neg_one_or_one hσ with rfl | rfl <;> simp

private theorem curve_eq_parabolicRotHelix_sigma {x₀ y₀ c θ σ : ℝ} (hc : 0 < c)
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    (fun t : ℝ ↦ mkH3 (t * c * Real.cos θ + x₀) (σ * t * c * Real.sin θ + y₀) c hc) =
      parabolicRotHelix x₀ y₀ c (σ * θ) hc := by
  ext t
  simp only [parabolicRotHelix_def, sigma_cos_eq hσ, sigma_sin_eq hσ]
  congr 2
  ring

private theorem hypAccel_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypAccel γ s = hypAccel γ₀ s := by
  have hcoe : TauCeti.UpperHalfSpace.coe ∘ γ =ᶠ[𝓝 s] TauCeti.UpperHalfSpace.coe ∘ γ₀ :=
    h.fun_comp TauCeti.UpperHalfSpace.coe
  have hz : coordZ ∘ γ =ᶠ[𝓝 s] coordZ ∘ γ₀ := h.fun_comp coordZ
  have hd1 : deriv (TauCeti.UpperHalfSpace.coe ∘ γ) =ᶠ[𝓝 s]
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) := Filter.EventuallyEq.deriv hcoe
  simp only [hypAccel_def, hypCovDerivAlong_def, h.self_of_nhds, hcoe.deriv_eq, hd1.deriv_eq,
    hz.deriv_eq]

private theorem hypCurvature_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] γ₀) : hypCurvature γ s = hypCurvature γ₀ s := by
  rw [hypCurvature_def, hypCurvature_def, h.self_of_nhds, hypAccel_congr_of_eventuallyEq' h]

private theorem hypNormal_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypNormal γ s = hypNormal γ₀ s := by
  rw [hypNormal_def, hypNormal_def, hypCurvature_congr_of_eventuallyEq' h,
    hypAccel_congr_of_eventuallyEq' h]

private theorem hypTorsion_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] γ₀) : hypTorsion γ s = hypTorsion γ₀ s := by
  have hN : hypNormal γ =ᶠ[𝓝 s] hypNormal γ₀ :=
    h.eventually_nhds.mono fun _ ht ↦ hypNormal_congr_of_eventuallyEq' ht
  have hB : hypBinormal γ s = hypBinormal γ₀ s := by
    rw [hypBinormal_def, hypBinormal_def, h.self_of_nhds,
      (h.fun_comp TauCeti.UpperHalfSpace.coe).deriv_eq, hypNormal_congr_of_eventuallyEq' h]
  have hcov : hypCovDerivAlong γ (hypNormal γ) s = hypCovDerivAlong γ₀ (hypNormal γ₀) s := by
    simp only [hypCovDerivAlong_def, h.self_of_nhds,
      (h.fun_comp TauCeti.UpperHalfSpace.coe).deriv_eq, (h.fun_comp coordZ).deriv_eq,
      hN.deriv_eq, hypNormal_congr_of_eventuallyEq' h]
  rw [hypTorsion_def, hypTorsion_def, h.self_of_nhds, hcov, hB]

private theorem isGeodesicInImplicitSurfaceOn_congr_Ioo' {γ γ₀ : ℝ → H3} {f : ModelH3 → ℝ}
    {a b : ℝ} (h : IsGeodesicInImplicitSurfaceOn γ₀ f (Set.Ioo a b))
    (heq : ∀ s ∈ Set.Ioo a b, γ s = γ₀ s) :
    IsGeodesicInImplicitSurfaceOn γ f (Set.Ioo a b) := by
  rw [isGeodesicInImplicitSurfaceOn_iff] at h ⊢
  refine ⟨h.1.congr fun s hs ↦ by simp only [Function.comp_apply, heq s hs],
    fun s hs ↦ by rw [heq s hs]; exact h.2.1 s hs, fun s hs ↦ ?_⟩
  have hev : γ =ᶠ[𝓝 s] γ₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
  rw [hypAccel_congr_of_eventuallyEq' hev, heq s hs]
  exact h.2.2 s hs

/-- Full geometric characterization of `Theorem \ref{t33}` on an open interval `Ioo a b`
(`a < b`): `γ` is a `C²` general helix with axis `P = ∂_x` and angle `θ` if and only if it is
parametrized on `Ioo a b` by `s ↦ (s c cos θ + x₀, σ s c sin θ + y₀, c)` (`c > 0`,
`σ ∈ {-1, 1}`), lies on the horosphere `ℋ_c`, has constant hyperbolic curvature `1` and torsion
`0` on `Ioo a b`, is a geodesic in `ℋ_c` on `Ioo a b`, and lies in the totally geodesic vertical
plane `(σ sin θ) x - (cos θ) y = σ x₀ sin θ - y₀ cos θ`. -/
theorem theorem_t33_full {a b : ℝ} (hab : a < b) (γ : ℝ → H3) (θ : ℝ) :
    IsHypGeneralHelixOn γ hypFieldPModel (Set.Ioo a b) θ ↔
      ∃ (x₀ y₀ c : ℝ) (hc : 0 < c) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧
        (∀ s ∈ Set.Ioo a b,
          γ s = mkH3 (s * c * Real.cos θ + x₀) (σ * s * c * Real.sin θ + y₀) c hc) ∧
        (∀ s ∈ Set.Ioo a b, γ s ∈ horosphere c) ∧
        (∀ s ∈ Set.Ioo a b, hypCurvature γ s = 1) ∧
        (∀ s ∈ Set.Ioo a b, hypTorsion γ s = 0) ∧
        IsGeodesicInImplicitSurfaceOn γ (horosphereFn c) (Set.Ioo a b) ∧
        (∀ s ∈ Set.Ioo a b,
          γ s ∈ verticalPlane (σ * Real.sin θ) (-Real.cos θ)
            (σ * x₀ * Real.sin θ - y₀ * Real.cos θ)) := by
  constructor
  · intro h
    rcases (theorem_t33 hab γ θ).1 h with ⟨x₀, y₀, c, hc, σ, hσ, hγ_eq⟩
    refine ⟨x₀, y₀, c, hc, σ, hσ, hγ_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [mem_horosphere_iff, hγ_eq s hs, coordZ_mkH3]
    · intro s hs
      have hev : γ =ᶠ[𝓝 s] parabolicRotHelix x₀ y₀ c (σ * θ) hc :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
          rw [hγ_eq t ht, ← curve_eq_parabolicRotHelix_sigma hc hσ]
      exact (hypCurvature_congr_of_eventuallyEq' hev).trans
        (hypCurvature_parabolicRotHelix x₀ y₀ c (σ * θ) hc s)
    · intro s hs
      have hev : γ =ᶠ[𝓝 s] parabolicRotHelix x₀ y₀ c (σ * θ) hc :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
          rw [hγ_eq t ht, ← curve_eq_parabolicRotHelix_sigma hc hσ]
      exact (hypTorsion_congr_of_eventuallyEq' hev).trans
        (hypTorsion_parabolicRotHelix x₀ y₀ c (σ * θ) hc s)
    · have hgeo := isGeodesicInImplicitSurfaceOn_parabolicRotHelix x₀ y₀ c (σ * θ) hc
      rw [isGeodesicInImplicitSurfaceOn_iff] at hgeo
      refine isGeodesicInImplicitSurfaceOn_congr_Ioo'
        (γ₀ := parabolicRotHelix x₀ y₀ c (σ * θ) hc)
        ((isGeodesicInImplicitSurfaceOn_iff _ _ _).2
          ⟨hgeo.1.mono (subset_univ _), fun s _ ↦ hgeo.2.1 s (mem_univ s),
            fun s _ ↦ hgeo.2.2 s (mem_univ s)⟩)
        fun s hs ↦ ?_
      rw [hγ_eq s hs, ← curve_eq_parabolicRotHelix_sigma hc hσ]
    · intro s hs
      rw [mem_verticalPlane_iff, hγ_eq s hs, coordX_mkH3, coordY_mkH3]
      ring
  · rintro ⟨x₀, y₀, c, hc, σ, hσ, hγ_eq, _⟩
    exact (theorem_t33 hab γ θ).2 ⟨x₀, y₀, c, hc, σ, hσ, hγ_eq⟩

private def proj0L : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def proj1L : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def proj2L : ModelH3 →L[ℝ] ℝ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ

private def swapXYModel : ModelH3 →L[ℝ] ModelH3 :=
  proj1L.smulRight e1Model + proj0L.smulRight e2Model + proj2L.smulRight e3Model

private theorem swapXYModel_apply (v : ModelH3) :
    swapXYModel v = mkModel (v.fst 1) (v.fst 0) v.snd :=
  ext_model (by simp [swapXYModel, proj0L, proj1L, proj2L])
    (by simp [swapXYModel, proj0L, proj1L, proj2L])
    (by simp [swapXYModel, proj0L, proj1L, proj2L])

private theorem inner_swapXYModel (u v : ModelH3) : ⟪swapXYModel u, swapXYModel v⟫ = ⟪u, v⟫ := by
  rw [swapXYModel_apply, swapXYModel_apply, inner_mkModel, inner_model_eq]
  ring

private theorem norm_swapXYModel (u : ModelH3) : ‖swapXYModel u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_swapXYModel]

private def swapXY (p : H3) : H3 := mkH3 (coordY p) (coordX p) (coordZ p) (coordZ_pos p)

private theorem coordX_swapXY (p : H3) : coordX (swapXY p) = coordY p := coordX_mkH3 _ _ _ _
private theorem coordY_swapXY (p : H3) : coordY (swapXY p) = coordX p := coordY_mkH3 _ _ _ _
private theorem coordZ_swapXY (p : H3) : coordZ (swapXY p) = coordZ p := coordZ_mkH3 _ _ _ _

private theorem coe_swapXY (p : H3) : (swapXY p : ModelH3) = swapXYModel (p : ModelH3) := by
  rw [swapXY, coe_mkH3, swapXYModel_apply]
  refine ext_model ?_ ?_ ?_
  · rw [fst_mkModel_zero, fst_mkModel_zero,
      ← fst_mkModel_one (coordX p) (coordY p) (coordZ p), mkModel_coord]
  · rw [fst_mkModel_one, fst_mkModel_one,
      ← fst_mkModel_zero (coordX p) (coordY p) (coordZ p), mkModel_coord]
  · rw [snd_mkModel, snd_mkModel, snd_coe_eq_coordZ]

private theorem coe_comp_swapXY (γ : ℝ → H3) :
    (TauCeti.UpperHalfSpace.coe ∘ (swapXY ∘ γ)) =
      swapXYModel ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
  funext fun s ↦ coe_swapXY (γ s)

private theorem swapXY_involutive (p : H3) : swapXY (swapXY p) = p :=
  ext_h3 (coordX_swapXY (swapXY p) ▸ coordY_swapXY p)
    (coordY_swapXY (swapXY p) ▸ coordX_swapXY p)
    (coordZ_swapXY (swapXY p) ▸ coordZ_swapXY p)

private theorem contDiffOn_swapXY_iff (γ : ℝ → H3) (I : Set ℝ) :
    ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ (swapXY ∘ γ)) I ↔
      ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I := by
  refine ⟨fun h ↦ ?_, fun h ↦ coe_comp_swapXY γ ▸ swapXYModel.contDiff.comp_contDiffOn h⟩
  have heq : (TauCeti.UpperHalfSpace.coe ∘ γ) =
      swapXYModel ∘ (TauCeti.UpperHalfSpace.coe ∘ (swapXY ∘ γ)) := by
    ext s
    simp only [Function.comp_apply, ← coe_swapXY, swapXY_involutive]
  exact heq ▸ swapXYModel.contDiff.comp_contDiffOn h

private theorem isHypGeneralHelixOn_swapXY_iff (γ : ℝ → H3) {I : Set ℝ} (hI : IsOpen I)
    (θ : ℝ) :
    IsHypGeneralHelixOn (swapXY ∘ γ) hypFieldPModel I θ ↔
      IsHypGeneralHelixOn γ hypFieldQModel I θ := by
  have he1_swap : swapXYModel e2Model = e1Model :=
    ext_model (by simp [swapXYModel_apply]) (by simp [swapXYModel_apply])
      (by simp [swapXYModel_apply])
  have haxis_norm : ∀ s : ℝ,
      hypNorm (swapXY (γ s)) (hypFieldPModel (swapXY (γ s))) =
        hypNorm (γ s) (hypFieldQModel (γ s)) := fun s ↦ by
    rw [hypNorm_def, hypNorm_def, hypFieldPModel_def, hypFieldQModel_def, ← he1_swap,
      norm_swapXYModel, coordZ_swapXY]
  have hpt (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) I) :
      (∀ s ∈ I,
        hypNorm (swapXY (γ s)) (deriv (TauCeti.UpperHalfSpace.coe ∘ (swapXY ∘ γ)) s) =
          hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)) ∧
      (∀ s ∈ I,
        hypInner (swapXY (γ s)) (hypFieldPModel (swapXY (γ s)))
            (deriv (TauCeti.UpperHalfSpace.coe ∘ (swapXY ∘ γ)) s) =
          hypInner (γ s) (hypFieldQModel (γ s)) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)) := by
    have hderiv_swap : ∀ s ∈ I,
        deriv (TauCeti.UpperHalfSpace.coe ∘ (swapXY ∘ γ)) s =
          swapXYModel (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) := fun s hs ↦ by
      have hγ := (hcd.differentiableOn (by norm_num) s hs).differentiableAt (hI.mem_nhds hs)
      rw [coe_comp_swapXY]
      exact (swapXYModel.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hypNorm_def, hypNorm_def, hderiv_swap s hs, norm_swapXYModel, coordZ_swapXY]
    · rw [hypInner_def, hypInner_def, hypFieldPModel_def, hypFieldQModel_def, ← he1_swap,
        hderiv_swap s hs, inner_swapXYModel, coordZ_swapXY]
  rw [isHypGeneralHelixOn_iff, isHypGeneralHelixOn_iff]
  constructor
  · rintro ⟨hcd_sw, hspd_sw, ⟨k, hk0, hk⟩, hang_sw⟩
    have hcd := (contDiffOn_swapXY_iff γ I).1 hcd_sw
    obtain ⟨hnorm_sw, hinner_sw⟩ := hpt hcd
    exact ⟨hcd, fun s hs ↦ (hnorm_sw s hs).symm.trans (hspd_sw s hs),
      ⟨k, hk0, fun s hs ↦ (haxis_norm s).symm.trans (hk s hs)⟩,
      fun s hs ↦ (hinner_sw s hs).symm.trans ((hang_sw s hs).trans
        (by dsimp only [Function.comp_apply]; rw [haxis_norm s]))⟩
  · rintro ⟨hcd, hspd, ⟨k, hk0, hk⟩, hang⟩
    obtain ⟨hnorm_sw, hinner_sw⟩ := hpt hcd
    exact ⟨(contDiffOn_swapXY_iff γ I).2 hcd, fun s hs ↦ (hnorm_sw s hs).trans (hspd s hs),
      ⟨k, hk0, fun s hs ↦ (haxis_norm s).trans (hk s hs)⟩,
      fun s hs ↦ (hinner_sw s hs).trans ((hang s hs).trans
        (by dsimp only [Function.comp_apply]; rw [haxis_norm s]))⟩

/-- Symmetric classification of `C²` general helices in `H3` with axis `Q = ∂_y`
(`hypFieldQModel`, Section 3 of `helix-space-for-arxiv.tex`, lines 200 and 213) on `Ioo a b`
(`a < b`): `γ` is a `C²` general helix with axis `Q = ∂_y` and angle `θ` if and only if
`γ s = mkH3 (σ * s * c * sin θ + x₀) (s * c * cos θ + y₀) c hc` on `Ioo a b` for some
`x₀ y₀ c : ℝ` with `0 < c` and `σ ∈ {-1, 1}`. -/
theorem theorem_t33_parabolicY {a b : ℝ} (hab : a < b) (γ : ℝ → H3) (θ : ℝ) :
    IsHypGeneralHelixOn γ hypFieldQModel (Set.Ioo a b) θ ↔
      ∃ (x₀ y₀ c : ℝ) (hc : 0 < c) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧
        ∀ s ∈ Set.Ioo a b,
          γ s = mkH3 (σ * s * c * Real.sin θ + x₀) (s * c * Real.cos θ + y₀) c hc := by
  rw [← isHypGeneralHelixOn_swapXY_iff γ isOpen_Ioo θ, theorem_t33 hab (swapXY ∘ γ) θ]
  constructor
  · rintro ⟨y₀, x₀, c, hc, σ, hσ, hsw⟩
    refine ⟨x₀, y₀, c, hc, σ, hσ, fun s hs ↦ ?_⟩
    have h0 := congrArg swapXY (hsw s hs)
    rw [Function.comp_apply, swapXY_involutive] at h0
    apply ext_h3 <;> simp [h0, swapXY]
  · rintro ⟨x₀, y₀, c, hc, σ, hσ, hγ⟩
    refine ⟨y₀, x₀, c, hc, σ, hσ, fun s hs ↦ ?_⟩
    apply ext_h3 <;> simp [hγ s hs, swapXY]

/-- For every angle `θ : ℝ`, there exists a general helix in `H3` with axis `P = ∂_x`
and angle `θ` (`Section 3`, line 213). -/
theorem theorem_t33_exists_all_angles (θ : ℝ) :
    ∃ γ : ℝ → H3, IsHypGeneralHelixOn γ hypFieldPModel Set.univ θ :=
  ⟨parabolicRotHelix 0 0 1 θ zero_lt_one,
    isHypGeneralHelixOn_parabolicRotHelix 0 0 1 θ zero_lt_one⟩

/-- Counterexample at `(x₀, y₀, c, θ) = (1, 0, 1, π / 2)` and `s = 0` showing that the vertical
plane equation `sin θ · x - cos θ · y = y₀ cos θ - x₀ sin θ` printed on line 398 of
`helix-space-for-arxiv.tex` has the negated right-hand side: the point lies in the vertical plane
with RHS `x₀ sin θ - y₀ cos θ = 1`, not `y₀ cos θ - x₀ sin θ = -1`. -/
theorem erratum_t33_verticalPlane_sign :
    parabolicRotHelix 1 0 1 (Real.pi / 2) zero_lt_one 0 ∈
        verticalPlane (Real.sin (Real.pi / 2)) (-Real.cos (Real.pi / 2)) 1 ∧
      parabolicRotHelix 1 0 1 (Real.pi / 2) zero_lt_one 0 ∉
        verticalPlane (Real.sin (Real.pi / 2)) (-Real.cos (Real.pi / 2))
          (0 * Real.cos (Real.pi / 2) - 1 * Real.sin (Real.pi / 2)) := by
  simp [mem_verticalPlane_iff, coordX_parabolicRotHelix, coordY_parabolicRotHelix]
  norm_num

/-- Counterexample at `(x₀, y₀, c, θ) = (0, 0, 2, 0)` and `s = 0` showing that the unnormalized
identity `∂_x = cos θ T + sin θ B` printed on line 398 of `helix-space-for-arxiv.tex` fails
when `c ≠ 1` (omitting the scale factor `c = |P|⁻¹` on `P = ∂_x`). -/
theorem erratum_t33_axis_decomp_unnormalized :
    let γ := parabolicRotHelix 0 0 2 0 (by norm_num)
    hypFieldPModel (γ 0) ≠
      Real.cos 0 • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) 0 +
        Real.sin 0 • hypBinormal γ 0 := by
  intro γ h
  have h1 := axis_decomp_parabolicRotHelix 0 0 2 0 (by norm_num) 0
  have h2 : (2 : ℝ) • hypFieldPModel (γ 0) = hypFieldPModel (γ 0) := h1.trans h.symm
  have h3 := congrArg (fun v : ModelH3 ↦ v.fst 0) h2
  simp [hypFieldPModel_def] at h3

/-- Unconditional non-degenerate witness for `Theorem \ref{t33}` at
`(x₀, y₀, c, θ) = (1, 2, 2, π / 4)`, realizing a unit-speed `C²` general helix with axis
`P = ∂_x`, constant curvature `κ = 1`, constant torsion `τ = 0`, containment and geodesic
property in the horosphere `ℋ_2`, and containment in the totally geodesic vertical plane
`(sin (π / 4)) x - (cos (π / 4)) y = sin (π / 4) - 2 cos (π / 4)`. -/
theorem exists_nondegenerate_t33_helix :
    let γ := parabolicRotHelix 1 2 2 (Real.pi / 4) (by norm_num)
    ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) Set.univ ∧
      IsHypGeneralHelixOn γ hypFieldPModel Set.univ (Real.pi / 4) ∧
      (∀ s : ℝ, hypCurvature γ s = 1) ∧
      (∀ s : ℝ, hypTorsion γ s = 0) ∧
      (∀ s : ℝ, γ s ∈ horosphere 2) ∧
      IsGeodesicInImplicitSurfaceOn γ (horosphereFn 2) Set.univ ∧
      (∀ s : ℝ,
        γ s ∈ verticalPlane (Real.sin (Real.pi / 4)) (-Real.cos (Real.pi / 4))
          (1 * Real.sin (Real.pi / 4) - 2 * Real.cos (Real.pi / 4))) := by
  intro γ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcd := contDiff_coe_affineHorosphereCurve
      (2 * Real.cos (Real.pi / 4)) (2 * Real.sin (Real.pi / 4)) 1 2 2 (by norm_num)
    rw [← parabolicRotHelix_eq_affine] at hcd
    exact hcd.contDiffOn
  · exact isHypGeneralHelixOn_parabolicRotHelix 1 2 2 (Real.pi / 4) (by norm_num)
  · exact fun s ↦ hypCurvature_parabolicRotHelix 1 2 2 (Real.pi / 4) (by norm_num) s
  · exact fun s ↦ hypTorsion_parabolicRotHelix 1 2 2 (Real.pi / 4) (by norm_num) s
  · intro s
    rw [mem_horosphere_iff, coordZ_parabolicRotHelix]
  · exact isGeodesicInImplicitSurfaceOn_parabolicRotHelix 1 2 2 (Real.pi / 4) (by norm_num)
  · intro s
    have hmem := parabolicRotHelix_mem_verticalPlane 1 2 2 (Real.pi / 4) (by norm_num) s
    rw [mem_verticalPlane_iff]
    linear_combination hmem

end Papers.arxiv_2507_12861
end
end
