module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. F. C. Barboza, T. F. Cruz, R. B. Leal,
   "Stereographic Projections on Some Quadric Surfaces", arXiv:2506.08289 (v1),
   https://arxiv.org/abs/2506.08289v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08289.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Stereographic Projection of the Ellipsoid

Formalization of Section 3 of *Stereographic Projections on Some
Quadric Surfaces* (`arXiv:2506.08289v1`):

1. The ellipsoid `Σ = {(x, y, z) ∈ ℝ³ | x²/a² + y²/b² + z²/c² = 1}` (`a, b, c ≠ 0`) and its
   intersection with lines `northPoleLine` passing through the north pole `N = (0, 0, c)` and
   `(u, v, 0)`.
2. The stereographic parametrization `φ : ℝ² → Σ \ {N}` and its recovery of the spherical
   stereographic parametrization and projection when `a = b = c = r`.
3. Smoothness (`C^∞`), explicit partial derivatives `∂φ/∂u`, `∂φ/∂v`, nonvanishing of
   `EuclideanSpace.cross3 (∂φ/∂u) (∂φ/∂v)`, and bridges to `ParametricSurface.normalCross`,
   `Function.Injective (fderiv ℝ φ q)`, and `(ParametricSurface.firstFundForm φ q).PosDef`.
4. The inverse stereographic projection `φ⁻¹ : Σ \ {N} → ℝ²`, mutual inverse identities,
   homeomorphism `ℝ² ≃ₜ Σ \ {N}`, south-pole chart `Σ \ {S}`, and the conclusion that `Σ` is a
   regular surface in `ℝ³`.

## Main declarations

* `Papers.arxiv_2506_08289.ellipsoidSet`, `Papers.arxiv_2506_08289.ellipsoidNorthPole`,
  `Papers.arxiv_2506_08289.ellipsoidSouthPole`,
  `Papers.arxiv_2506_08289.northPoleLine_mem_ellipsoidSet_iff`,
  `Papers.arxiv_2506_08289.ellipsoidParam_eq_northPoleLine`.
* `Papers.arxiv_2506_08289.ellipsoidDenom`, `Papers.arxiv_2506_08289.ellipsoidParam`,
  `Papers.arxiv_2506_08289.ellipsoidProj`,
  `Papers.arxiv_2506_08289.ellipsoidParam_eq_sphereParam`,
  `Papers.arxiv_2506_08289.ellipsoidProj_eq_sphereProj`.
* `Papers.arxiv_2506_08289.ellipsoidProj_ellipsoidParam`,
  `Papers.arxiv_2506_08289.ellipsoidParam_ellipsoidProj`,
  `Papers.arxiv_2506_08289.ellipsoidHomeomorph`.
* `Papers.arxiv_2506_08289.partialU_ellipsoidParam`,
  `Papers.arxiv_2506_08289.partialV_ellipsoidParam`,
  `Papers.arxiv_2506_08289.cross3_partial_ellipsoidParam`,
  `Papers.arxiv_2506_08289.cross3_partial_ellipsoidParam_ne_zero`,
  `Papers.arxiv_2506_08289.normalCross_ellipsoidParam`,
  `Papers.arxiv_2506_08289.injective_fderiv_ellipsoidParam`,
  `Papers.arxiv_2506_08289.firstFundForm_posDef_ellipsoidParam`.
* `Papers.arxiv_2506_08289.isRegularParametrization_ellipsoidParam`,
  `Papers.arxiv_2506_08289.isRegularParametrization_ellipsoidSouthParam`,
  `Papers.arxiv_2506_08289.isRegularSurface_ellipsoidSet`.

## Source correspondence

* `projections.tex` (`arXiv:2506.08289v1`), Section 3:
  - `\label{elipsoide}`: `ellipsoidSet`, `mem_ellipsoidSet_iff`.
  - `\label{reta_elipsoide}`: `northPoleLine` (from `Preliminaries`),
    `northPoleLine_mem_ellipsoidSet_iff`, `ellipsoidParam_eq_northPoleLine`.
  - `\label{parametrizacao_elipsoide}`, `\label{par_elips}`: `ellipsoidParam`,
    `ellipsoidParam_eq_sphereParam`.
  - `\label{vetor1}`, `\label{vetor2}`: `partialU_ellipsoidParam`, `partialV_ellipsoidParam`,
    `cross3_partial_ellipsoidParam`, `normalCross_ellipsoidParam`,
    `injective_fderiv_ellipsoidParam`, `firstFundForm_posDef_ellipsoidParam`.
  - `\label{inversa_elipsoide}`, `\label{c-z}`: `ellipsoidProj`, `ellipsoidProj_eq_sphereProj`,
    `c_sub_ellipsoidParam_two`, `ellipsoidProj_ellipsoidParam`, `ellipsoidParam_ellipsoidProj`,
    `ellipsoidHomeomorph`, `isRegularParametrization_ellipsoidParam`,
    `isRegularParametrization_ellipsoidSouthParam`, `isRegularSurface_ellipsoidSet`.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped Real EuclideanSpace

namespace Papers.arxiv_2506_08289

/-! ### Section 1: Ellipsoid Locus and Line Intersection -/

section EllipsoidDefinition

/-- The ellipsoid `Σ = {(x, y, z) ∈ ℝ³ | x² / a² + y² / b² + z² / c² = 1}`. -/
@[expose] def ellipsoidSet (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 + p 2 ^ 2 / c ^ 2 = 1}

theorem ellipsoidSet_def (a b c : ℝ) :
    ellipsoidSet a b c = {p | p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 + p 2 ^ 2 / c ^ 2 = 1} := rfl

@[simp]
theorem mem_ellipsoidSet_iff (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ ellipsoidSet a b c ↔ p 0 ^ 2 / a ^ 2 + p 1 ^ 2 / b ^ 2 + p 2 ^ 2 / c ^ 2 = 1 :=
  Iff.rfl

/-- The north pole `N = (0, 0, c)` of the ellipsoid `Σ`. -/
@[expose] noncomputable def ellipsoidNorthPole (c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 c

theorem ellipsoidNorthPole_def (c : ℝ) : ellipsoidNorthPole c = vec3 0 0 c := rfl

/-- The south pole `S = (0, 0, -c)` of the ellipsoid `Σ`. -/
@[expose] noncomputable def ellipsoidSouthPole (c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 (-c)

theorem ellipsoidSouthPole_def (c : ℝ) : ellipsoidSouthPole c = vec3 0 0 (-c) := rfl

theorem ellipsoidNorthPole_mem {a b c : ℝ} (hc : c ≠ 0) :
    ellipsoidNorthPole c ∈ ellipsoidSet a b c := by
  rw [mem_ellipsoidSet_iff, ellipsoidNorthPole_def]
  simp [div_self (pow_ne_zero 2 hc)]

theorem ellipsoidSouthPole_mem {a b c : ℝ} (hc : c ≠ 0) :
    ellipsoidSouthPole c ∈ ellipsoidSet a b c := by
  rw [mem_ellipsoidSet_iff, ellipsoidSouthPole_def]
  simp [div_self (pow_ne_zero 2 hc)]

theorem ellipsoidSet_neg_third (a b c : ℝ) :
    ellipsoidSet a b (-c) = ellipsoidSet a b c := by
  ext p
  simp only [mem_ellipsoidSet_iff, neg_sq]

/-- The denominator `D(u, v) = b² u² + a² v² + a² b²` in the stereographic parametrization of the
ellipsoid. -/
@[expose] noncomputable def ellipsoidDenom (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 + a ^ 2 * b ^ 2

theorem ellipsoidDenom_def (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidDenom a b q = b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 + a ^ 2 * b ^ 2 := rfl

theorem ellipsoidDenom_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < ellipsoidDenom a b q := by
  rw [ellipsoidDenom_def]
  have hab : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
  nlinarith [sq_nonneg (b * q 0), sq_nonneg (a * q 1)]

theorem ellipsoidDenom_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidDenom a b q ≠ 0 :=
  (ellipsoidDenom_pos ha hb q).ne'

/-- The nontrivial intersection parameter `t = 2 a² b² / D(u, v)` of `northPoleLine` with `Σ`. -/
@[expose] noncomputable def ellipsoidLineParam (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * a ^ 2 * b ^ 2 / ellipsoidDenom a b q

theorem ellipsoidLineParam_def (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidLineParam a b q = 2 * a ^ 2 * b ^ 2 / ellipsoidDenom a b q := rfl

/-- A point `r(t)` on the line through `N(0, 0, c)` and `Q(u, v, 0)` lies on `Σ` if and only if
`t = 0` (the north pole) or `t = 2 a² b² / D(u, v)`. -/
theorem northPoleLine_mem_ellipsoidSet_iff {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    northPoleLine c q t ∈ ellipsoidSet a b c ↔ t = 0 ∨ t = ellipsoidLineParam a b q := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  simp only [mem_ellipsoidSet_iff, northPoleLine_def, ellipsoidLineParam_def, vec3_apply_zero,
    vec3_apply_one, vec3_apply_two]
  constructor
  · intro h
    have hmul : t * (t * ellipsoidDenom a b q - 2 * a ^ 2 * b ^ 2) = 0 := by
      have h1 : (t * q 0) ^ 2 / a ^ 2 + (t * q 1) ^ 2 / b ^ 2 + ((1 - t) * c) ^ 2 / c ^ 2 = 1 := h
      field_simp [ha2, hb2, hc2] at h1
      rw [ellipsoidDenom_def]
      linarith
    rcases mul_eq_zero.mp hmul with ht0 | hlin
    · exact Or.inl ht0
    · right
      rw [eq_div_iff hD]
      linarith
  · rintro (rfl | rfl)
    · simp [div_self hc2]
    · rw [ellipsoidDenom_def] at hD ⊢
      field_simp [ha2, hb2, hc2, hD]
      ring

end EllipsoidDefinition

/-! ### Section 2: Stereographic Parametrization and Inverse Projection -/

section EllipsoidMaps

/-- Stereographic parametrization `φ : ℝ² → Σ \ {N}` of the ellipsoid `Σ` from `N(0, 0, c)`:
`φ(u, v) = (2 a² b² u / D, 2 a² b² v / D, (b² u² + a² v² - a² b²) c / D)`. -/
@[expose] noncomputable def ellipsoidParam (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let D := ellipsoidDenom a b q
  vec3 (2 * a ^ 2 * b ^ 2 * q 0 / D) (2 * a ^ 2 * b ^ 2 * q 1 / D)
    ((b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 - a ^ 2 * b ^ 2) * c / D)

theorem ellipsoidParam_def (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidParam a b c q =
      vec3 (2 * a ^ 2 * b ^ 2 * q 0 / ellipsoidDenom a b q)
        (2 * a ^ 2 * b ^ 2 * q 1 / ellipsoidDenom a b q)
        ((b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 - a ^ 2 * b ^ 2) * c / ellipsoidDenom a b q) := rfl

/-- Inverse stereographic projection `φ⁻¹ : Σ \ {N} → ℝ²` given by
`φ⁻¹(x, y, z) = (c x / (c - z), c y / (c - z))`. -/
@[expose] noncomputable def ellipsoidProj (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (c * p 0 / (c - p 2)) (c * p 1 / (c - p 2))

theorem ellipsoidProj_def (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidProj c p = vec2 (c * p 0 / (c - p 2)) (c * p 1 / (c - p 2)) := rfl

/-- For `a = b = c = r`, the inverse stereographic projection of the ellipsoid depends only on
`c = r` and coincides with the spherical stereographic projection `sphereProj r`. -/
theorem ellipsoidProj_eq_sphereProj (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidProj r p = sphereProj r p := by
  rw [ellipsoidProj_def, sphereProj_def]

theorem ellipsoidParam_eq_northPoleLine {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidParam a b c q = northPoleLine c q (ellipsoidLineParam a b q) := by
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  simp only [ellipsoidParam_def, northPoleLine_def, ellipsoidLineParam_def, vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hD]
  · field_simp [hD]
  · rw [ellipsoidDenom_def] at hD ⊢
    field_simp [hD]
    ring

theorem ellipsoidParam_mem_ellipsoidSet {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidParam a b c q ∈ ellipsoidSet a b c := by
  rw [ellipsoidParam_eq_northPoleLine ha hb c q, northPoleLine_mem_ellipsoidSet_iff ha hb hc]
  exact Or.inr rfl

theorem ellipsoidParam_ne_northPole {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidParam a b c q ≠ ellipsoidNorthPole c := by
  intro h
  have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  simp only [ellipsoidParam_def, ellipsoidNorthPole_def, vec3_apply_two] at hz
  rw [div_eq_iff hD] at hz
  rw [ellipsoidDenom_def] at hz
  have h1 : (b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 - a ^ 2 * b ^ 2) * c =
      (b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 + a ^ 2 * b ^ 2) * c := by
    simpa [mul_comm c] using hz
  have h2 := mul_right_cancel₀ hc h1
  have hab : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
  linarith

/-- When `a = b = c = r`, the ellipsoid parametrization recovers the spherical stereographic
parametrization. -/
theorem ellipsoidParam_eq_sphereParam {r : ℝ} (hr : r ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidParam r r r q = sphereParam r q := by
  have hD : r ^ 2 + q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by positivity
  have hDe : ellipsoidDenom r r q ≠ 0 := ellipsoidDenom_ne_zero hr hr q
  rw [ellipsoidParam_def, sphereParam_def, vec3_eq_iff]
  rw [ellipsoidDenom_def] at hDe ⊢
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hD, hDe]; ring

/-- Key identity `c - φ_z(u, v) = 2 a² b² c / D(u, v)`. -/
theorem c_sub_ellipsoidParam_two {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    c - ellipsoidParam a b c q 2 = 2 * a ^ 2 * b ^ 2 * c / ellipsoidDenom a b q := by
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  simp only [ellipsoidParam_def, vec3_apply_two]
  rw [ellipsoidDenom_def] at hD ⊢
  field_simp [hD]
  ring

theorem c_sub_ne_zero_of_mem_ellipsoidSet {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ellipsoidSet a b c)
    (hne : p ≠ ellipsoidNorthPole c) :
    c - p 2 ≠ 0 := by
  intro h0
  have hz : p 2 = c := by linarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hxy : b ^ 2 * p 0 ^ 2 + a ^ 2 * p 1 ^ 2 = 0 := by
    have h1 := hp
    simp only [mem_ellipsoidSet_iff, hz] at h1
    field_simp [ha2, hb2, hc2] at h1
    linarith
  have hx : p 0 = 0 := by
    have : (b * p 0) ^ 2 = 0 := by nlinarith [sq_nonneg (a * p 1)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_left hb
  have hy : p 1 = 0 := by
    have : (a * p 1) ^ 2 = 0 := by nlinarith [sq_nonneg (b * p 0)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_left ha
  apply hne
  rw [← vec3_eta p, hx, hy, hz, ellipsoidNorthPole_def]

/-- Left inverse identity `φ⁻¹(φ(u, v)) = (u, v)` on `ℝ²`. -/
theorem ellipsoidProj_ellipsoidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidProj c (ellipsoidParam a b c q) = q := by
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  have hdiff := c_sub_ellipsoidParam_two ha hb c q
  nth_rw 2 [← vec2_eta q]
  simp only [ellipsoidProj_def, ellipsoidParam_def, vec3_apply_zero,
    vec3_apply_one, vec3_apply_two, vec2_eq_iff]
  refine ⟨?_, ?_⟩
  · have h2 : c - (b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 - a ^ 2 * b ^ 2) * c /
        ellipsoidDenom a b q = 2 * a ^ 2 * b ^ 2 * c / ellipsoidDenom a b q := by
      simpa [ellipsoidParam_def] using hdiff
    rw [h2]
    field_simp [hD, ha, hb, hc]
  · have h2 : c - (b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 - a ^ 2 * b ^ 2) * c /
        ellipsoidDenom a b q = 2 * a ^ 2 * b ^ 2 * c / ellipsoidDenom a b q := by
      simpa [ellipsoidParam_def] using hdiff
    rw [h2]
    field_simp [hD, ha, hb, hc]

/-- Right inverse identity `φ(φ⁻¹(x, y, z)) = (x, y, z)` on `Σ \ {N}`. -/
theorem ellipsoidParam_ellipsoidProj {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ellipsoidSet a b c)
    (hne : p ≠ ellipsoidNorthPole c) :
    ellipsoidParam a b c (ellipsoidProj c p) = p := by
  have hsub : c - p 2 ≠ 0 := c_sub_ne_zero_of_mem_ellipsoidSet ha hb hc hp hne
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hell : b ^ 2 * c ^ 2 * p 0 ^ 2 + a ^ 2 * c ^ 2 * p 1 ^ 2 =
      a ^ 2 * b ^ 2 * (c ^ 2 - p 2 ^ 2) := by
    have h1 := hp
    rw [mem_ellipsoidSet_iff] at h1
    field_simp [ha2, hb2, hc2] at h1
    linarith
  have hD : ellipsoidDenom a b (vec2 (c * p 0 / (c - p 2)) (c * p 1 / (c - p 2))) =
      2 * a ^ 2 * b ^ 2 * c / (c - p 2) := by
    simp only [ellipsoidDenom_def, vec2_apply_zero, vec2_apply_one]
    have h1 : b ^ 2 * (c * p 0 / (c - p 2)) ^ 2 + a ^ 2 * (c * p 1 / (c - p 2)) ^ 2 =
        (b ^ 2 * c ^ 2 * p 0 ^ 2 + a ^ 2 * c ^ 2 * p 1 ^ 2) / (c - p 2) ^ 2 := by
      field_simp [hsub]
    rw [h1, hell]
    field_simp [hsub]
    ring
  have hnum : b ^ 2 * (c * p 0 / (c - p 2)) ^ 2 + a ^ 2 * (c * p 1 / (c - p 2)) ^ 2 -
      a ^ 2 * b ^ 2 = 2 * a ^ 2 * b ^ 2 * p 2 / (c - p 2) := by
    have h1 : b ^ 2 * (c * p 0 / (c - p 2)) ^ 2 + a ^ 2 * (c * p 1 / (c - p 2)) ^ 2 =
        (b ^ 2 * c ^ 2 * p 0 ^ 2 + a ^ 2 * c ^ 2 * p 1 ^ 2) / (c - p 2) ^ 2 := by
      field_simp [hsub]
    rw [h1, hell]
    field_simp [hsub]
    ring
  nth_rw 2 [← vec3_eta p]
  simp only [ellipsoidParam_def, ellipsoidProj_def, vec2_apply_zero, vec2_apply_one, vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hD]
    field_simp [hsub, ha, hb, hc]
  · rw [hD]
    field_simp [hsub, ha, hb, hc]
  · rw [hD, hnum]
    field_simp [hsub, ha, hb, hc]

end EllipsoidMaps

/-! ### Section 3: Smoothness, Jacobian Cross Product, and Regular Surface Structure -/

section EllipsoidRegularity

theorem contDiff_ellipsoidDenom (a b : ℝ) : ContDiff ℝ ⊤ (ellipsoidDenom a b) := by
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := contDiff_coord2 0
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := contDiff_coord2 1
  have heq : ellipsoidDenom a b = fun q ↦ b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 + a ^ 2 * b ^ 2 :=
    funext (ellipsoidDenom_def a b)
  rw [heq]
  fun_prop

theorem contDiff_ellipsoidParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    ContDiff ℝ ⊤ (ellipsoidParam a b c) := by
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := contDiff_coord2 0
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := contDiff_coord2 1
  have hD : ContDiff ℝ ⊤ (ellipsoidDenom a b) := contDiff_ellipsoidDenom a b
  have hDne : ∀ q, ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb
  rw [← contDiffOn_univ]
  apply contDiffOn_vec3
  · exact ((contDiff_const.mul h0).div hD hDne).contDiffOn
  · exact ((contDiff_const.mul h1).div hD hDne).contDiffOn
  · have hnum : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 - a ^ 2 * b ^ 2) * c) := by fun_prop
    exact (hnum.div hD hDne).contDiffOn

theorem continuousOn_ellipsoidProj {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ContinuousOn (ellipsoidProj c) (ellipsoidSet a b c \ {ellipsoidNorthPole c}) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) := continuous_coord3 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) := continuous_coord3 1
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) := continuous_coord3 2
  apply continuousOn_vec2
  · refine ContinuousOn.div (continuous_const.mul h0).continuousOn
      (continuous_const.sub h2).continuousOn ?_
    intro p hp
    exact c_sub_ne_zero_of_mem_ellipsoidSet ha hb hc hp.1 hp.2
  · refine ContinuousOn.div (continuous_const.mul h1).continuousOn
      (continuous_const.sub h2).continuousOn ?_
    intro p hp
    exact c_sub_ne_zero_of_mem_ellipsoidSet ha hb hc hp.1 hp.2

/-- Stereographic parametrization gives a homeomorphism
`ℝ² ≃ₜ (Σ \ {N})`. -/
noncomputable def ellipsoidHomeomorph {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ
      ({p : EuclideanSpace ℝ (Fin 3) // p ∈ ellipsoidSet a b c \ {ellipsoidNorthPole c}}) where
  toFun q := ⟨ellipsoidParam a b c q,
    ellipsoidParam_mem_ellipsoidSet ha hb hc q, ellipsoidParam_ne_northPole ha hb hc q⟩
  invFun p := ellipsoidProj c p.1
  left_inv q := ellipsoidProj_ellipsoidParam ha hb hc q
  right_inv p := Subtype.ext (ellipsoidParam_ellipsoidProj ha hb hc p.2.1 p.2.2)
  continuous_toFun := (contDiff_ellipsoidParam ha hb c).continuous.subtype_mk _
  continuous_invFun :=
    (continuousOn_ellipsoidProj ha hb hc).comp_continuous continuous_subtype_val (fun p ↦ p.2)

@[simp]
theorem ellipsoidHomeomorph_apply {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (ellipsoidHomeomorph ha hb hc q : EuclideanSpace ℝ (Fin 3)) = ellipsoidParam a b c q := by
  rfl

@[simp]
theorem ellipsoidHomeomorph_symm_apply {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ ellipsoidSet a b c \ {ellipsoidNorthPole c}}) :
    (ellipsoidHomeomorph ha hb hc).symm p = ellipsoidProj c p.1 := by
  rfl

/-- Partial derivative `∂φ/∂u(u, v)` of the ellipsoid stereographic parametrization. -/
theorem partialU_ellipsoidParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    partialU (ellipsoidParam a b c) q =
      let D := ellipsoidDenom a b q
      vec3 (2 * a ^ 2 * b ^ 2 * (D - 2 * b ^ 2 * q 0 ^ 2) / D ^ 2)
        (-4 * a ^ 2 * b ^ 4 * q 0 * q 1 / D ^ 2)
        (4 * a ^ 2 * b ^ 4 * q 0 * c / D ^ 2) := by
  let u₀ := q 0
  let v₀ := q 1
  let Dfn : ℝ → ℝ := fun u ↦ b ^ 2 * u ^ 2 + a ^ 2 * v₀ ^ 2 + a ^ 2 * b ^ 2
  have hD0 : Dfn u₀ ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  have hDderiv : HasDerivAt Dfn (2 * b ^ 2 * u₀) u₀ := by
    have h1 : HasDerivAt (fun u ↦ b ^ 2 * u ^ 2) (b ^ 2 * (2 * u₀)) u₀ := by
      simpa using ((hasDerivAt_pow 2 u₀).const_mul (b ^ 2))
    simpa [Dfn, mul_assoc, mul_left_comm, mul_comm] using
      (h1.add_const (a ^ 2 * v₀ ^ 2 + a ^ 2 * b ^ 2))
  have hx : HasDerivAt (fun u ↦ 2 * a ^ 2 * b ^ 2 * u / Dfn u)
      (2 * a ^ 2 * b ^ 2 * (Dfn u₀ - 2 * b ^ 2 * u₀ ^ 2) / Dfn u₀ ^ 2) u₀ := by
    have hnum : HasDerivAt (fun u ↦ 2 * a ^ 2 * b ^ 2 * u) (2 * a ^ 2 * b ^ 2) u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul (2 * a ^ 2 * b ^ 2)
    convert hnum.div hDderiv hD0 using 1
    field_simp [hD0]
  have hy : HasDerivAt (fun u ↦ 2 * a ^ 2 * b ^ 2 * v₀ / Dfn u)
      (-4 * a ^ 2 * b ^ 4 * u₀ * v₀ / Dfn u₀ ^ 2) u₀ := by
    convert (hasDerivAt_const u₀ (2 * a ^ 2 * b ^ 2 * v₀)).div hDderiv hD0 using 1
    field_simp [hD0]
    ring
  have hz : HasDerivAt (fun u ↦ (b ^ 2 * u ^ 2 + a ^ 2 * v₀ ^ 2 - a ^ 2 * b ^ 2) * c / Dfn u)
      (4 * a ^ 2 * b ^ 4 * u₀ * c / Dfn u₀ ^ 2) u₀ := by
    have hnum : HasDerivAt (fun u ↦ (b ^ 2 * u ^ 2 + a ^ 2 * v₀ ^ 2 - a ^ 2 * b ^ 2) * c)
        (2 * b ^ 2 * u₀ * c) u₀ := by
      have h1 : HasDerivAt (fun u ↦ b ^ 2 * u ^ 2) (b ^ 2 * (2 * u₀)) u₀ := by
        simpa using ((hasDerivAt_pow 2 u₀).const_mul (b ^ 2))
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((h1.add_const (a ^ 2 * v₀ ^ 2)).sub_const (a ^ 2 * b ^ 2)).mul_const c
    convert hnum.div hDderiv hD0 using 1
    dsimp [Dfn]
    field_simp [hD0]
    ring
  have hfn : (fun u ↦ ellipsoidParam a b c (vec2 u v₀)) =
      fun u ↦ vec3 (2 * a ^ 2 * b ^ 2 * u / Dfn u) (2 * a ^ 2 * b ^ 2 * v₀ / Dfn u)
        ((b ^ 2 * u ^ 2 + a ^ 2 * v₀ ^ 2 - a ^ 2 * b ^ 2) * c / Dfn u) := by
    ext u
    simp [ellipsoidParam_def, ellipsoidDenom_def, Dfn]
  rw [partialU_def]
  change deriv (fun u ↦ ellipsoidParam a b c (vec2 u v₀)) u₀ = _
  rw [hfn]
  exact (hasDerivAt_vec3 hx hy hz).deriv

/-- Partial derivative `∂φ/∂v(u, v)` of the ellipsoid stereographic parametrization. -/
theorem partialV_ellipsoidParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    partialV (ellipsoidParam a b c) q =
      let D := ellipsoidDenom a b q
      vec3 (-4 * a ^ 4 * b ^ 2 * q 0 * q 1 / D ^ 2)
        (2 * a ^ 2 * b ^ 2 * (D - 2 * a ^ 2 * q 1 ^ 2) / D ^ 2)
        (4 * a ^ 4 * b ^ 2 * q 1 * c / D ^ 2) := by
  let u₀ := q 0
  let v₀ := q 1
  let Dfn : ℝ → ℝ := fun v ↦ b ^ 2 * u₀ ^ 2 + a ^ 2 * v ^ 2 + a ^ 2 * b ^ 2
  have hD0 : Dfn v₀ ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  have hDderiv : HasDerivAt Dfn (2 * a ^ 2 * v₀) v₀ := by
    have h1 : HasDerivAt (fun v ↦ a ^ 2 * v ^ 2) (a ^ 2 * (2 * v₀)) v₀ := by
      simpa using ((hasDerivAt_pow 2 v₀).const_mul (a ^ 2))
    simpa [Dfn, mul_assoc, mul_left_comm, mul_comm] using
      ((h1.const_add (b ^ 2 * u₀ ^ 2)).add_const (a ^ 2 * b ^ 2))
  have hx : HasDerivAt (fun v ↦ 2 * a ^ 2 * b ^ 2 * u₀ / Dfn v)
      (-4 * a ^ 4 * b ^ 2 * u₀ * v₀ / Dfn v₀ ^ 2) v₀ := by
    convert (hasDerivAt_const v₀ (2 * a ^ 2 * b ^ 2 * u₀)).div hDderiv hD0 using 1
    field_simp [hD0]
    ring
  have hy : HasDerivAt (fun v ↦ 2 * a ^ 2 * b ^ 2 * v / Dfn v)
      (2 * a ^ 2 * b ^ 2 * (Dfn v₀ - 2 * a ^ 2 * v₀ ^ 2) / Dfn v₀ ^ 2) v₀ := by
    have hnum : HasDerivAt (fun v ↦ 2 * a ^ 2 * b ^ 2 * v) (2 * a ^ 2 * b ^ 2) v₀ := by
      simpa using (hasDerivAt_id v₀).const_mul (2 * a ^ 2 * b ^ 2)
    convert hnum.div hDderiv hD0 using 1
    field_simp [hD0]
  have hz : HasDerivAt (fun v ↦ (b ^ 2 * u₀ ^ 2 + a ^ 2 * v ^ 2 - a ^ 2 * b ^ 2) * c / Dfn v)
      (4 * a ^ 4 * b ^ 2 * v₀ * c / Dfn v₀ ^ 2) v₀ := by
    have hnum : HasDerivAt (fun v ↦ (b ^ 2 * u₀ ^ 2 + a ^ 2 * v ^ 2 - a ^ 2 * b ^ 2) * c)
        (2 * a ^ 2 * v₀ * c) v₀ := by
      have h1 : HasDerivAt (fun v ↦ a ^ 2 * v ^ 2) (a ^ 2 * (2 * v₀)) v₀ := by
        simpa using ((hasDerivAt_pow 2 v₀).const_mul (a ^ 2))
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((h1.const_add (b ^ 2 * u₀ ^ 2)).sub_const (a ^ 2 * b ^ 2)).mul_const c
    convert hnum.div hDderiv hD0 using 1
    dsimp [Dfn]
    field_simp [hD0]
    ring
  have hfn : (fun v ↦ ellipsoidParam a b c (vec2 u₀ v)) =
      fun v ↦ vec3 (2 * a ^ 2 * b ^ 2 * u₀ / Dfn v) (2 * a ^ 2 * b ^ 2 * v / Dfn v)
        ((b ^ 2 * u₀ ^ 2 + a ^ 2 * v ^ 2 - a ^ 2 * b ^ 2) * c / Dfn v) := by
    ext v
    simp [ellipsoidParam_def, ellipsoidDenom_def, Dfn]
  rw [partialV_def]
  change deriv (fun v ↦ ellipsoidParam a b c (vec2 u₀ v)) v₀ = _
  rw [hfn]
  exact (hasDerivAt_vec3 hx hy hz).deriv

/-- Explicit cross product `(∂φ/∂u × ∂φ/∂v)(u, v)` of the ellipsoid parametrization:
`(4 a⁴ b⁴ / D³) (-2 b² u c, -2 a² v c, a² b² - b² u² - a² v²)`. -/
theorem cross3_partial_ellipsoidParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.cross3 (partialU (ellipsoidParam a b c) q)
        (partialV (ellipsoidParam a b c) q) =
      let D := ellipsoidDenom a b q
      let scale := 4 * a ^ 4 * b ^ 4 / D ^ 3
      vec3 (scale * (-2 * b ^ 2 * q 0 * c)) (scale * (-2 * a ^ 2 * q 1 * c))
        (scale * (a ^ 2 * b ^ 2 - b ^ 2 * q 0 ^ 2 - a ^ 2 * q 1 ^ 2)) := by
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  rw [partialU_ellipsoidParam ha hb c q, partialV_ellipsoidParam ha hb c q, cross3_vec3,
    vec3_eq_iff]
  dsimp only
  rw [ellipsoidDenom_def] at hD ⊢
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hD]; ring

/-- The cross product `(∂φ/∂u × ∂φ/∂v)(u, v)` is everywhere nonzero on `ℝ²`. -/
theorem cross3_partial_ellipsoidParam_ne_zero {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.cross3 (partialU (ellipsoidParam a b c) q)
      (partialV (ellipsoidParam a b c) q) ≠ 0 := by
  intro h0
  rw [cross3_partial_ellipsoidParam ha hb c q] at h0
  have hD : ellipsoidDenom a b q ≠ 0 := ellipsoidDenom_ne_zero ha hb q
  have hscale : 4 * a ^ 4 * b ^ 4 / ellipsoidDenom a b q ^ 3 ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero 3 hD)
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha)) (pow_ne_zero 4 hb)
  have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h0
  have hy := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) h0
  have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h0
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, PiLp.zero_apply] at hx hy hz
  have hq0 : q 0 = 0 := by
    have h1 := (mul_eq_zero.mp hx).resolve_left hscale
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hc)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))
  have hq1 : q 1 = 0 := by
    have h1 := (mul_eq_zero.mp hy).resolve_left hscale
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hc)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
  have h1 := (mul_eq_zero.mp hz).resolve_left hscale
  rw [hq0, hq1] at h1
  have hab : a ^ 2 * b ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)
  apply hab
  linarith

/-- Identification of `ParametricSurface.normalCross (ellipsoidParam a b c) q` with
`EuclideanSpace.cross3 (partialU (ellipsoidParam a b c) q) (partialV (ellipsoidParam a b c) q)`. -/
theorem normalCross_ellipsoidParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.normalCross (ellipsoidParam a b c) q =
      EuclideanSpace.cross3 (partialU (ellipsoidParam a b c) q)
        (partialV (ellipsoidParam a b c) q) :=
  (cross3_partial_eq_normalCross
    ((contDiff_ellipsoidParam ha hb c).differentiable (by simp) q)).symm

/-- The differential `dφ_q : ℝ² → ℝ³` of the ellipsoid parametrization is injective at every
`q ∈ ℝ²`. -/
theorem injective_fderiv_ellipsoidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ (ellipsoidParam a b c) q) :=
  (injective_fderiv_iff_cross3_ne_zero
    ((contDiff_ellipsoidParam ha hb c).differentiable (by simp) q)).mpr
    (cross3_partial_ellipsoidParam_ne_zero ha hb hc q)

/-- The first fundamental form `ParametricSurface.firstFundForm (ellipsoidParam a b c) q` is
positive definite at every `q ∈ ℝ²`. -/
theorem firstFundForm_posDef_ellipsoidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (ParametricSurface.firstFundForm (ellipsoidParam a b c) q).PosDef :=
  (ParametricSurface.firstFundForm_posDef_iff (ellipsoidParam a b c) q).mpr
    (injective_fderiv_ellipsoidParam ha hb hc q)

/-- The north-pole stereographic parametrization `φ : ℝ² → Σ \ {N}` is a regular parametrization
of `Σ \ {N}`. -/
theorem isRegularParametrization_ellipsoidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsRegularParametrization (ellipsoidParam a b c) univ
      (ellipsoidSet a b c \ {ellipsoidNorthPole c}) := by
  rw [isRegularParametrization_def]
  refine ⟨isOpen_univ, (contDiff_ellipsoidParam ha hb c).contDiffOn, ?_, ?_, ?_⟩
  · intro q _
    exact ⟨ellipsoidParam_mem_ellipsoidSet ha hb hc q, ellipsoidParam_ne_northPole ha hb hc q⟩
  · let eU : (univ : Set (EuclideanSpace ℝ (Fin 2))) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))
    refine ⟨eU.trans (ellipsoidHomeomorph ha hb hc), fun q ↦ rfl⟩
  · intro q _
    exact cross3_partial_ellipsoidParam_ne_zero ha hb hc q

/-- The south-pole stereographic parametrization `ellipsoidParam a b (-c)` is a regular
parametrization of `Σ \ {S}`, where `S = (0, 0, -c)`. -/
theorem isRegularParametrization_ellipsoidSouthParam {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsRegularParametrization (ellipsoidParam a b (-c)) univ
      (ellipsoidSet a b c \ {ellipsoidSouthPole c}) := by
  have hset : ellipsoidSet a b c \ {ellipsoidSouthPole c} =
      ellipsoidSet a b (-c) \ {ellipsoidNorthPole (-c)} := by
    rw [ellipsoidSet_neg_third, ellipsoidNorthPole_def, ellipsoidSouthPole_def]
  rw [hset]
  exact isRegularParametrization_ellipsoidParam ha hb (neg_ne_zero.mpr hc)

/-- Covering the ellipsoid `Σ` by the north-pole chart `Σ \ {N}` and the south-pole chart `Σ \ {S}`
shows that `Σ` is a regular surface in `ℝ³`. -/
theorem isRegularSurface_ellipsoidSet {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsRegularSurface (ellipsoidSet a b c) := by
  rw [isRegularSurface_def]
  intro p hp
  by_cases hpN : p = ellipsoidNorthPole c
  · have hpS : p ≠ ellipsoidSouthPole c := by
      rw [hpN]
      intro h
      have hz := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h
      simp only [ellipsoidNorthPole_def, ellipsoidSouthPole_def, vec3_apply_two] at hz
      apply hc
      linarith
    refine ⟨{ellipsoidSouthPole c}ᶜ, univ, ellipsoidParam a b (-c),
      isOpen_compl_singleton, hpS, ?_⟩
    have hset : ({ellipsoidSouthPole c}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∩ ellipsoidSet a b c =
        ellipsoidSet a b c \ {ellipsoidSouthPole c} := by
      ext w
      simp [inter_comm, sdiff_eq]
    rw [hset]
    exact isRegularParametrization_ellipsoidSouthParam ha hb hc
  · refine ⟨{ellipsoidNorthPole c}ᶜ, univ, ellipsoidParam a b c,
      isOpen_compl_singleton, hpN, ?_⟩
    have hset : ({ellipsoidNorthPole c}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∩ ellipsoidSet a b c =
        ellipsoidSet a b c \ {ellipsoidNorthPole c} := by
      ext w
      simp [inter_comm, sdiff_eq]
    rw [hset]
    exact isRegularParametrization_ellipsoidParam ha hb hc

end EllipsoidRegularity

end Papers.arxiv_2506_08289
