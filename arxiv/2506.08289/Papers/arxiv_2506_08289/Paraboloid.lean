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
# Stereographic Projection of the Elliptical Paraboloid

Formalization of Section 4 of *Stereographic Projections on Some
Quadric Surfaces* (`arXiv:2506.08289v1`):

1. The elliptical paraboloid `𝒫 = {(x, y, z) ∈ ℝ³ | z = c - x²/a² - y²/b²}` (`a, b, c ≠ 0`) and
   its intersection with lines passing through the vertex `N = (0, 0, c)` and `(u, v, 0)` for
   `(u, v) ≠ (0, 0)`.
2. The stereographic parametrization `ϕ : ℝ² \ {(0, 0)} → 𝒫 \ {N}`, smoothness on `ℝ² \ {(0, 0)}`,
   explicit partial derivatives `∂ϕ/∂u`, `∂ϕ/∂v`, and strict negativity of the third coordinate
   `-a⁴ b⁴ c² / M²` of `∂ϕ/∂u × ∂ϕ/∂v`.
3. The inverse stereographic projection `ϕ⁻¹ : 𝒫 \ {N} → ℝ² \ {(0, 0)}`, mutual inverse
   identities on all of `𝒫 \ {N}`, homeomorphism `(ℝ² \ {(0, 0)}) ≃ₜ (𝒫 \ {N})`, bridges to
   `ParametricSurface`, and the regular-surface atlas for `𝒫`.

## Main declarations

* `Papers.arxiv_2506_08289.paraboloidSet`, `Papers.arxiv_2506_08289.paraboloidVertex`,
  `Papers.arxiv_2506_08289.paraboloidDenom`,
  `Papers.arxiv_2506_08289.northPoleLine_mem_paraboloidSet_iff`.
* `Papers.arxiv_2506_08289.paraboloidParam`, `Papers.arxiv_2506_08289.paraboloidProj`,
  `Papers.arxiv_2506_08289.paraboloidProj_paraboloidParam`,
  `Papers.arxiv_2506_08289.paraboloidParam_paraboloidProj`,
  `Papers.arxiv_2506_08289.paraboloidHomeomorph`.
* `Papers.arxiv_2506_08289.partialU_paraboloidParam`,
  `Papers.arxiv_2506_08289.partialV_paraboloidParam`,
  `Papers.arxiv_2506_08289.cross3_partial_paraboloidParam_two`,
  `Papers.arxiv_2506_08289.cross3_partial_paraboloidParam_two_neg`,
  `Papers.arxiv_2506_08289.cross3_partial_paraboloidParam_ne_zero`.
* `Papers.arxiv_2506_08289.normalCross_paraboloidParam`,
  `Papers.arxiv_2506_08289.injective_fderiv_paraboloidParam`,
  `Papers.arxiv_2506_08289.firstFundForm_posDef_paraboloidParam`,
  `Papers.arxiv_2506_08289.isRegularParametrization_paraboloidParam`,
  `Papers.arxiv_2506_08289.isRegularSurface_paraboloidSet`.

## Source correspondence

* `projections.tex` (`arXiv:2506.08289v1`), Section 4:
  - `\label{paraboloide}`: `paraboloidSet`.
  - `\label{reta_paraboloide}`: `northPoleLine_mem_paraboloidSet_iff`.
  - `\label{parametrizacao_paraboloide}`, `\label{phi}`: `paraboloidParam`,
    `paraboloidParam_eq_northPoleLine`.
  - `\label{derivada_u_en}`, `\label{derivada_v_en}`: `partialU_paraboloidParam`,
    `partialV_paraboloidParam`, `cross3_partial_paraboloidParam_two`,
    `cross3_partial_paraboloidParam_two_neg`, `injective_fderiv_paraboloidParam`.
  - `\label{inversa_paraboloide}`, `\label{conta_phi}`: `paraboloidProj`,
    `paraboloidProj_paraboloidParam`, `paraboloidParam_paraboloidProj`, `paraboloidHomeomorph`.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped Real EuclideanSpace

namespace Papers.arxiv_2506_08289

/-! ### Section 1: Elliptical Paraboloid Locus and Line Intersection -/

section ParaboloidDefinition

/-- The elliptical paraboloid `𝒫 = {(x, y, z) ∈ ℝ³ | z = c - x² / a² - y² / b²}`. -/
@[expose] def paraboloidSet (a b c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = c - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2}

theorem paraboloidSet_def (a b c : ℝ) :
    paraboloidSet a b c = {p | p 2 = c - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2} := rfl

@[simp]
theorem mem_paraboloidSet_iff (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ paraboloidSet a b c ↔ p 2 = c - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 :=
  Iff.rfl

/-- The vertex (north pole) `N = (0, 0, c)` of the elliptical paraboloid `𝒫`. -/
@[expose] noncomputable def paraboloidVertex (c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 c

theorem paraboloidVertex_def (c : ℝ) : paraboloidVertex c = vec3 0 0 c := rfl

theorem paraboloidVertex_mem (a b c : ℝ) :
    paraboloidVertex c ∈ paraboloidSet a b c := by
  simp [paraboloidVertex_def]

/-- The quadratic denominator `M(u, v) = b² u² + a² v²` in the stereographic parametrization of
the elliptical paraboloid. -/
@[expose] noncomputable def paraboloidDenom (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2

theorem paraboloidDenom_def (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    paraboloidDenom a b q = b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 := rfl

theorem paraboloidDenom_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    0 < paraboloidDenom a b q := by
  rw [paraboloidDenom_def]
  by_contra hle
  push Not at hle
  have h0 : b ^ 2 * q 0 ^ 2 = 0 := by nlinarith [sq_nonneg (b * q 0), sq_nonneg (a * q 1)]
  have h1 : a ^ 2 * q 1 ^ 2 = 0 := by nlinarith [sq_nonneg (b * q 0), sq_nonneg (a * q 1)]
  have hq0 : q 0 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hb))
  have hq1 : q 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 ha))
  apply hq
  ext i
  fin_cases i <;> simp [hq0, hq1]

theorem paraboloidDenom_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    paraboloidDenom a b q ≠ 0 :=
  (paraboloidDenom_pos ha hb hq).ne'

/-- The nontrivial intersection parameter `t = c a² b² / M(u, v)` of `northPoleLine` with `𝒫`. -/
@[expose] noncomputable def paraboloidLineParam (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * a ^ 2 * b ^ 2 / paraboloidDenom a b q

theorem paraboloidLineParam_def (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    paraboloidLineParam a b c q = c * a ^ 2 * b ^ 2 / paraboloidDenom a b q := rfl

/-- For `(u, v) ≠ (0, 0)`, a point `r(t) = (t u, t v, (1 - t) c)` lies on `𝒫` if and only if
`t = 0` (the vertex `N`) or `t = c a² b² / M(u, v)`. -/
theorem northPoleLine_mem_paraboloidSet_iff {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) (t : ℝ) :
    northPoleLine c q t ∈ paraboloidSet a b c ↔ t = 0 ∨ t = paraboloidLineParam a b c q := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hM : paraboloidDenom a b q ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  rw [northPoleLine_def]
  simp only [mem_paraboloidSet_iff, paraboloidLineParam_def, vec3_apply_zero,
    vec3_apply_one, vec3_apply_two]
  constructor
  · intro h
    have hmul : t * (t * paraboloidDenom a b q - c * a ^ 2 * b ^ 2) = 0 := by
      have h1 : (1 - t) * c = c - (t * q 0) ^ 2 / a ^ 2 - (t * q 1) ^ 2 / b ^ 2 := h
      field_simp [ha2, hb2] at h1
      rw [paraboloidDenom_def]
      linarith
    rcases mul_eq_zero.mp hmul with ht0 | hlin
    · exact Or.inl ht0
    · right
      rw [eq_div_iff hM]
      linarith
  · rintro (rfl | rfl)
    · simp
    · rw [paraboloidDenom_def] at hM ⊢
      field_simp [ha2, hb2, hc, hM]
      ring

end ParaboloidDefinition

/-! ### Section 2: Stereographic Parametrization and Inverse Projection -/

section ParaboloidMaps

/-- Stereographic parametrization `ϕ : ℝ² \ {(0, 0)} → 𝒫 \ {N}` of the elliptical paraboloid:
`ϕ(u, v) = (a² b² c u / M, a² b² c v / M, (M - a² b² c) c / M)`. -/
@[expose] noncomputable def paraboloidParam (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let M := paraboloidDenom a b q
  vec3 (a ^ 2 * b ^ 2 * c * q 0 / M) (a ^ 2 * b ^ 2 * c * q 1 / M)
    ((M - a ^ 2 * b ^ 2 * c) * c / M)

theorem paraboloidParam_def (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    paraboloidParam a b c q =
      vec3 (a ^ 2 * b ^ 2 * c * q 0 / paraboloidDenom a b q)
        (a ^ 2 * b ^ 2 * c * q 1 / paraboloidDenom a b q)
        ((paraboloidDenom a b q - a ^ 2 * b ^ 2 * c) * c / paraboloidDenom a b q) := rfl

/-- Inverse stereographic projection `ϕ⁻¹ : 𝒫 \ {N} → ℝ² \ {(0, 0)}` given by
`ϕ⁻¹(x, y, z) = (c x / (c - z), c y / (c - z))`. -/
@[expose] noncomputable def paraboloidProj (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (c * p 0 / (c - p 2)) (c * p 1 / (c - p 2))

theorem paraboloidProj_def (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    paraboloidProj c p = vec2 (c * p 0 / (c - p 2)) (c * p 1 / (c - p 2)) := rfl

theorem paraboloidParam_eq_northPoleLine {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    paraboloidParam a b c q = northPoleLine c q (paraboloidLineParam a b c q) := by
  have hM : paraboloidDenom a b q ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  rw [northPoleLine_def]
  simp only [paraboloidParam_def, paraboloidLineParam_def, vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hM]
  · field_simp [hM]
  · rw [paraboloidDenom_def] at hM ⊢
    field_simp [hM]

theorem paraboloidParam_mem_paraboloidSet {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    paraboloidParam a b c q ∈ paraboloidSet a b c := by
  rw [paraboloidParam_eq_northPoleLine ha hb hq,
    northPoleLine_mem_paraboloidSet_iff ha hb hc hq]
  exact Or.inr rfl

theorem paraboloidParam_ne_vertex {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    paraboloidParam a b c q ≠ paraboloidVertex c := by
  intro h
  have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  have hM : paraboloidDenom a b q ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  simp only [paraboloidParam, paraboloidVertex, vec3_apply_two] at hz
  rw [div_eq_iff hM] at hz
  have h1 : (paraboloidDenom a b q - a ^ 2 * b ^ 2 * c) * c = paraboloidDenom a b q * c := by
    simpa [mul_comm c] using hz
  have h2 := mul_right_cancel₀ hc h1
  have habc : a ^ 2 * b ^ 2 * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) hc
  apply habc
  linarith

theorem c_sub_paraboloidParam_two {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    c - paraboloidParam a b c q 2 = a ^ 2 * b ^ 2 * c ^ 2 / paraboloidDenom a b q := by
  have hM : paraboloidDenom a b q ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  simp only [paraboloidParam, vec3_apply_two]
  field_simp [hM]
  ring

theorem c_sub_ne_zero_of_mem_paraboloidSet {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ paraboloidSet a b c)
    (hne : p ≠ paraboloidVertex c) :
    c - p 2 ≠ 0 := by
  intro h0
  have hz : p 2 = c := by linarith
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hxy : b ^ 2 * p 0 ^ 2 + a ^ 2 * p 1 ^ 2 = 0 := by
    have h1 := hp
    simp only [mem_paraboloidSet_iff, hz] at h1
    field_simp [ha2, hb2] at h1
    linarith
  have hx : p 0 = 0 := by
    have : (b * p 0) ^ 2 = 0 := by nlinarith [sq_nonneg (a * p 1)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_left hb
  have hy : p 1 = 0 := by
    have : (a * p 1) ^ 2 = 0 := by nlinarith [sq_nonneg (b * p 0)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_left ha
  apply hne
  rw [← vec3_eta p, hx, hy, hz, paraboloidVertex]

theorem paraboloidProj_ne_zero {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ paraboloidSet a b c)
    (hne : p ≠ paraboloidVertex c) :
    paraboloidProj c p ≠ 0 := by
  have hsub : c - p 2 ≠ 0 := c_sub_ne_zero_of_mem_paraboloidSet ha hb hp hne
  intro h0
  have hx0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h0
  have hy0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h0
  simp only [paraboloidProj, vec2_apply_zero, vec2_apply_one, PiLp.zero_apply,
    div_eq_zero_iff] at hx0 hy0
  have hx : p 0 = 0 := (mul_eq_zero.mp (hx0.resolve_right hsub)).resolve_left hc
  have hy : p 1 = 0 := (mul_eq_zero.mp (hy0.resolve_right hsub)).resolve_left hc
  have hz : p 2 = c := by
    have h1 := hp
    simp only [mem_paraboloidSet_iff, hx, hy] at h1
    simpa [zero_div, sub_zero] using h1
  apply hne
  rw [← vec3_eta p, hx, hy, hz, paraboloidVertex]

/-- Left inverse identity `ϕ⁻¹(ϕ(u, v)) = (u, v)` on `ℝ² \ {(0, 0)}`. -/
theorem paraboloidProj_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    paraboloidProj c (paraboloidParam a b c q) = q := by
  have hM : paraboloidDenom a b q ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  have hdiff := c_sub_paraboloidParam_two ha hb (c := c) hq
  nth_rw 2 [← vec2_eta q]
  simp only [paraboloidProj, paraboloidParam, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    vec2_eq_iff]
  refine ⟨?_, ?_⟩
  · have h2 : c - (paraboloidDenom a b q - a ^ 2 * b ^ 2 * c) * c / paraboloidDenom a b q =
        a ^ 2 * b ^ 2 * c ^ 2 / paraboloidDenom a b q := by
      simpa [paraboloidParam] using hdiff
    rw [h2]
    field_simp [hM, ha, hb, hc]
  · have h2 : c - (paraboloidDenom a b q - a ^ 2 * b ^ 2 * c) * c / paraboloidDenom a b q =
        a ^ 2 * b ^ 2 * c ^ 2 / paraboloidDenom a b q := by
      simpa [paraboloidParam] using hdiff
    rw [h2]
    field_simp [hM, ha, hb, hc]

/-- Right inverse identity `ϕ(ϕ⁻¹(x, y, z)) = (x, y, z)` on all of `𝒫 \ {N}` (requiring only
`z ≠ c`, which holds across the entire punctured paraboloid including `z < 0`). -/
theorem paraboloidParam_paraboloidProj {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ paraboloidSet a b c)
    (hne : p ≠ paraboloidVertex c) :
    paraboloidParam a b c (paraboloidProj c p) = p := by
  have hsub : c - p 2 ≠ 0 := c_sub_ne_zero_of_mem_paraboloidSet ha hb hp hne
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hpar : b ^ 2 * p 0 ^ 2 + a ^ 2 * p 1 ^ 2 = a ^ 2 * b ^ 2 * (c - p 2) := by
    have h1 := hp
    simp only [mem_paraboloidSet_iff] at h1
    field_simp [ha2, hb2] at h1
    linarith
  have hM : paraboloidDenom a b (vec2 (c * p 0 / (c - p 2)) (c * p 1 / (c - p 2))) =
      a ^ 2 * b ^ 2 * c ^ 2 / (c - p 2) := by
    simp only [paraboloidDenom_def, vec2_apply_zero, vec2_apply_one]
    have h1 : b ^ 2 * (c * p 0 / (c - p 2)) ^ 2 + a ^ 2 * (c * p 1 / (c - p 2)) ^ 2 =
        (b ^ 2 * p 0 ^ 2 + a ^ 2 * p 1 ^ 2) * c ^ 2 / (c - p 2) ^ 2 := by
      field_simp [hsub]
    rw [h1, hpar]
    field_simp [hsub]
  nth_rw 2 [← vec3_eta p]
  simp only [paraboloidParam, paraboloidProj, vec2_apply_zero, vec2_apply_one, vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hM]
    field_simp [hsub, ha, hb, hc]
  · rw [hM]
    field_simp [hsub, ha, hb, hc]
  · rw [hM]
    field_simp [hsub, ha, hb, hc]
    ring

end ParaboloidMaps

/-! ### Section 3: Smoothness, Jacobian Cross Product, and Regular Surface Structure -/

section ParaboloidRegularity

theorem contDiff_paraboloidDenom (a b : ℝ) : ContDiff ℝ ⊤ (paraboloidDenom a b) := by
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := contDiff_coord2 0
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := contDiff_coord2 1
  rw [show paraboloidDenom a b = fun q ↦ b ^ 2 * q 0 ^ 2 + a ^ 2 * q 1 ^ 2 from
    funext (paraboloidDenom_def a b)]
  fun_prop

theorem contDiffOn_paraboloidParam {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    ContDiffOn ℝ ⊤ (paraboloidParam a b c) ({0}ᶜ) := by
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := contDiff_coord2 0
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := contDiff_coord2 1
  have hM : ContDiff ℝ ⊤ (paraboloidDenom a b) := contDiff_paraboloidDenom a b
  have hMne : ∀ q ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), paraboloidDenom a b q ≠ 0 :=
    fun _ hq ↦ paraboloidDenom_ne_zero ha hb hq
  apply contDiffOn_vec3
  · exact (contDiff_const.mul h0).contDiffOn.div hM.contDiffOn hMne
  · exact (contDiff_const.mul h1).contDiffOn.div hM.contDiffOn hMne
  · have hnum : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (paraboloidDenom a b q - a ^ 2 * b ^ 2 * c) * c) := by
      exact (hM.sub contDiff_const).mul contDiff_const
    exact hnum.contDiffOn.div hM.contDiffOn hMne

theorem continuousOn_paraboloidProj {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ContinuousOn (paraboloidProj c) (paraboloidSet a b c \ {paraboloidVertex c}) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) := continuous_coord3 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) := continuous_coord3 1
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) := continuous_coord3 2
  apply continuousOn_vec2
  · refine ContinuousOn.div (continuous_const.mul h0).continuousOn
      (continuous_const.sub h2).continuousOn ?_
    intro p hp
    exact c_sub_ne_zero_of_mem_paraboloidSet ha hb hp.1 hp.2
  · refine ContinuousOn.div (continuous_const.mul h1).continuousOn
      (continuous_const.sub h2).continuousOn ?_
    intro p hp
    exact c_sub_ne_zero_of_mem_paraboloidSet ha hb hp.1 hp.2

/-- Stereographic parametrization gives a homeomorphism
`(ℝ² \ {(0, 0)}) ≃ₜ (𝒫 \ {N})`. -/
noncomputable def paraboloidHomeomorph {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ({q : EuclideanSpace ℝ (Fin 2) // q ≠ 0}) ≃ₜ
      ({p : EuclideanSpace ℝ (Fin 3) // p ∈ paraboloidSet a b c \ {paraboloidVertex c}}) where
  toFun q := ⟨paraboloidParam a b c q.1,
    paraboloidParam_mem_paraboloidSet ha hb hc q.2, paraboloidParam_ne_vertex ha hb hc q.2⟩
  invFun p := ⟨paraboloidProj c p.1, paraboloidProj_ne_zero ha hb hc p.2.1 p.2.2⟩
  left_inv q := Subtype.ext (paraboloidProj_paraboloidParam ha hb hc q.2)
  right_inv p := Subtype.ext (paraboloidParam_paraboloidProj ha hb hc p.2.1 p.2.2)
  continuous_toFun :=
    ((contDiffOn_paraboloidParam ha hb c).continuousOn.comp_continuous
      continuous_subtype_val (fun q ↦ q.2)).subtype_mk _
  continuous_invFun :=
    ((continuousOn_paraboloidProj ha hb).comp_continuous
      continuous_subtype_val (fun p ↦ p.2)).subtype_mk _

@[simp]
theorem paraboloidHomeomorph_apply {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (q : {q : EuclideanSpace ℝ (Fin 2) // q ≠ 0}) :
    paraboloidHomeomorph ha hb hc q =
      ⟨paraboloidParam a b c q.1,
        paraboloidParam_mem_paraboloidSet ha hb hc q.2,
        paraboloidParam_ne_vertex ha hb hc q.2⟩ := by
  rfl

@[simp]
theorem paraboloidHomeomorph_symm_apply {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p : {p : EuclideanSpace ℝ (Fin 3) //
      p ∈ paraboloidSet a b c \ {paraboloidVertex c}}) :
    (paraboloidHomeomorph ha hb hc).symm p =
      ⟨paraboloidProj c p.1, paraboloidProj_ne_zero ha hb hc p.2.1 p.2.2⟩ := by
  rfl

/-- Partial derivative `∂ϕ/∂u(u, v)` of the paraboloid stereographic parametrization. -/
theorem partialU_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    partialU (paraboloidParam a b c) q =
      let M := paraboloidDenom a b q
      vec3 (a ^ 2 * b ^ 2 * c * (M - 2 * b ^ 2 * q 0 ^ 2) / M ^ 2)
        (-2 * a ^ 2 * b ^ 4 * c * q 0 * q 1 / M ^ 2)
        (2 * a ^ 2 * b ^ 4 * c ^ 2 * q 0 / M ^ 2) := by
  let u₀ := q 0
  let v₀ := q 1
  let Mfn : ℝ → ℝ := fun u ↦ b ^ 2 * u ^ 2 + a ^ 2 * v₀ ^ 2
  have hM0 : Mfn u₀ ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  have hMderiv : HasDerivAt Mfn (2 * b ^ 2 * u₀) u₀ := by
    have h1 : HasDerivAt (fun u ↦ b ^ 2 * u ^ 2) (b ^ 2 * (2 * u₀)) u₀ := by
      simpa using ((hasDerivAt_pow 2 u₀).const_mul (b ^ 2))
    simpa [Mfn, mul_assoc, mul_left_comm, mul_comm] using h1.add_const (a ^ 2 * v₀ ^ 2)
  have hx : HasDerivAt (fun u ↦ a ^ 2 * b ^ 2 * c * u / Mfn u)
      (a ^ 2 * b ^ 2 * c * (Mfn u₀ - 2 * b ^ 2 * u₀ ^ 2) / Mfn u₀ ^ 2) u₀ := by
    have hnum : HasDerivAt (fun u ↦ a ^ 2 * b ^ 2 * c * u) (a ^ 2 * b ^ 2 * c) u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul (a ^ 2 * b ^ 2 * c)
    convert hnum.div hMderiv hM0 using 1
    field_simp [hM0]
  have hy : HasDerivAt (fun u ↦ a ^ 2 * b ^ 2 * c * v₀ / Mfn u)
      (-2 * a ^ 2 * b ^ 4 * c * u₀ * v₀ / Mfn u₀ ^ 2) u₀ := by
    convert (hasDerivAt_const u₀ (a ^ 2 * b ^ 2 * c * v₀)).div hMderiv hM0 using 1
    field_simp [hM0]
    ring
  have hz : HasDerivAt (fun u ↦ (Mfn u - a ^ 2 * b ^ 2 * c) * c / Mfn u)
      (2 * a ^ 2 * b ^ 4 * c ^ 2 * u₀ / Mfn u₀ ^ 2) u₀ := by
    have hnum : HasDerivAt (fun u ↦ (Mfn u - a ^ 2 * b ^ 2 * c) * c)
        (2 * b ^ 2 * u₀ * c) u₀ :=
      (hMderiv.sub_const (a ^ 2 * b ^ 2 * c)).mul_const c
    convert hnum.div hMderiv hM0 using 1
    dsimp [Mfn]
    field_simp [hM0]
    ring
  have hfn : (fun u ↦ paraboloidParam a b c (vec2 u v₀)) =
      fun u ↦ vec3 (a ^ 2 * b ^ 2 * c * u / Mfn u) (a ^ 2 * b ^ 2 * c * v₀ / Mfn u)
        ((Mfn u - a ^ 2 * b ^ 2 * c) * c / Mfn u) := by
    ext u
    simp [paraboloidParam_def, paraboloidDenom_def, Mfn]
  rw [partialU_def]
  change deriv (fun u ↦ paraboloidParam a b c (vec2 u v₀)) u₀ = _
  rw [hfn]
  exact (hasDerivAt_vec3 hx hy hz).deriv

/-- Partial derivative `∂ϕ/∂v(u, v)` of the paraboloid stereographic parametrization. -/
theorem partialV_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    partialV (paraboloidParam a b c) q =
      let M := paraboloidDenom a b q
      vec3 (-2 * a ^ 4 * b ^ 2 * c * q 0 * q 1 / M ^ 2)
        (a ^ 2 * b ^ 2 * c * (M - 2 * a ^ 2 * q 1 ^ 2) / M ^ 2)
        (2 * a ^ 4 * b ^ 2 * c ^ 2 * q 1 / M ^ 2) := by
  let u₀ := q 0
  let v₀ := q 1
  let Mfn : ℝ → ℝ := fun v ↦ b ^ 2 * u₀ ^ 2 + a ^ 2 * v ^ 2
  have hM0 : Mfn v₀ ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  have hMderiv : HasDerivAt Mfn (2 * a ^ 2 * v₀) v₀ := by
    have h1 : HasDerivAt (fun v ↦ a ^ 2 * v ^ 2) (a ^ 2 * (2 * v₀)) v₀ := by
      simpa using ((hasDerivAt_pow 2 v₀).const_mul (a ^ 2))
    simpa [Mfn, mul_assoc, mul_left_comm, mul_comm] using h1.const_add (b ^ 2 * u₀ ^ 2)
  have hx : HasDerivAt (fun v ↦ a ^ 2 * b ^ 2 * c * u₀ / Mfn v)
      (-2 * a ^ 4 * b ^ 2 * c * u₀ * v₀ / Mfn v₀ ^ 2) v₀ := by
    convert (hasDerivAt_const v₀ (a ^ 2 * b ^ 2 * c * u₀)).div hMderiv hM0 using 1
    field_simp [hM0]
    ring
  have hy : HasDerivAt (fun v ↦ a ^ 2 * b ^ 2 * c * v / Mfn v)
      (a ^ 2 * b ^ 2 * c * (Mfn v₀ - 2 * a ^ 2 * v₀ ^ 2) / Mfn v₀ ^ 2) v₀ := by
    have hnum : HasDerivAt (fun v ↦ a ^ 2 * b ^ 2 * c * v) (a ^ 2 * b ^ 2 * c) v₀ := by
      simpa using (hasDerivAt_id v₀).const_mul (a ^ 2 * b ^ 2 * c)
    convert hnum.div hMderiv hM0 using 1
    field_simp [hM0]
  have hz : HasDerivAt (fun v ↦ (Mfn v - a ^ 2 * b ^ 2 * c) * c / Mfn v)
      (2 * a ^ 4 * b ^ 2 * c ^ 2 * v₀ / Mfn v₀ ^ 2) v₀ := by
    have hnum : HasDerivAt (fun v ↦ (Mfn v - a ^ 2 * b ^ 2 * c) * c)
        (2 * a ^ 2 * v₀ * c) v₀ :=
      (hMderiv.sub_const (a ^ 2 * b ^ 2 * c)).mul_const c
    convert hnum.div hMderiv hM0 using 1
    dsimp [Mfn]
    field_simp [hM0]
    ring
  have hfn : (fun v ↦ paraboloidParam a b c (vec2 u₀ v)) =
      fun v ↦ vec3 (a ^ 2 * b ^ 2 * c * u₀ / Mfn v) (a ^ 2 * b ^ 2 * c * v / Mfn v)
        ((Mfn v - a ^ 2 * b ^ 2 * c) * c / Mfn v) := by
    ext v
    simp [paraboloidParam_def, paraboloidDenom_def, Mfn]
  rw [partialV_def]
  change deriv (fun v ↦ paraboloidParam a b c (vec2 u₀ v)) v₀ = _
  rw [hfn]
  exact (hasDerivAt_vec3 hx hy hz).deriv

/-- Third coordinate of `(∂ϕ/∂u × ∂ϕ/∂v)(u, v)` equals `-a⁴ b⁴ c² / M²`. -/
theorem cross3_partial_paraboloidParam_two {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    EuclideanSpace.cross3 (partialU (paraboloidParam a b c) q)
        (partialV (paraboloidParam a b c) q) 2 =
      -(a ^ 4 * b ^ 4 * c ^ 2 / paraboloidDenom a b q ^ 2) := by
  have hM : paraboloidDenom a b q ≠ 0 := paraboloidDenom_ne_zero ha hb hq
  rw [partialU_paraboloidParam ha hb hq, partialV_paraboloidParam ha hb hq, cross3_vec3,
    vec3_apply_two]
  dsimp only
  rw [paraboloidDenom_def] at hM ⊢
  field_simp [hM]
  ring

/-- Third coordinate of `(∂ϕ/∂u × ∂ϕ/∂v)(u, v)` is strictly negative when `a, b, c ≠ 0` and
`(u, v) ≠ (0, 0)`. -/
theorem cross3_partial_paraboloidParam_two_neg {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    EuclideanSpace.cross3 (partialU (paraboloidParam a b c) q)
        (partialV (paraboloidParam a b c) q) 2 < 0 := by
  rw [cross3_partial_paraboloidParam_two ha hb hq, neg_lt_zero]
  have hM : 0 < paraboloidDenom a b q := paraboloidDenom_pos ha hb hq
  have ha4 : 0 < a ^ 4 := Even.pow_pos (by decide) ha
  have hb4 : 0 < b ^ 4 := Even.pow_pos (by decide) hb
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  positivity

/-- The cross product `(∂ϕ/∂u × ∂ϕ/∂v)(u, v)` is nonzero at every `(u, v) ≠ (0, 0)`. -/
theorem cross3_partial_paraboloidParam_ne_zero {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    EuclideanSpace.cross3 (partialU (paraboloidParam a b c) q)
      (partialV (paraboloidParam a b c) q) ≠ 0 := by
  intro h0
  have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h0
  have hneg := cross3_partial_paraboloidParam_two_neg ha hb hc hq
  simp only [PiLp.zero_apply] at hz
  linarith

private lemma differentiableAt_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    DifferentiableAt ℝ (paraboloidParam a b c) q :=
  ((contDiffOn_paraboloidParam ha hb c).differentiableOn (by simp)).differentiableAt
    (isOpen_compl_singleton.mem_nhds hq)

/-- Bridge from `ParametricSurface.normalCross (paraboloidParam a b c) q` to
`EuclideanSpace.cross3 (partialU (paraboloidParam a b c) q)
  (partialV (paraboloidParam a b c) q)`. -/
theorem normalCross_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    ParametricSurface.normalCross (paraboloidParam a b c) q =
      EuclideanSpace.cross3 (partialU (paraboloidParam a b c) q)
        (partialV (paraboloidParam a b c) q) :=
  (cross3_partial_eq_normalCross (differentiableAt_paraboloidParam ha hb hq)).symm

/-- Injectivity of the differential `dϕ(u, v)` at every `(u, v) ≠ (0, 0)` when `a, b, c ≠ 0`. -/
theorem injective_fderiv_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    Function.Injective (fderiv ℝ (paraboloidParam a b c) q) :=
  (injective_fderiv_iff_cross3_ne_zero (differentiableAt_paraboloidParam ha hb hq)).mpr
    (cross3_partial_paraboloidParam_ne_zero ha hb hc hq)

/-- Positive definiteness of `ParametricSurface.firstFundForm (paraboloidParam a b c) q` at every
`(u, v) ≠ (0, 0)` when `a, b, c ≠ 0`. -/
theorem firstFundForm_posDef_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    (ParametricSurface.firstFundForm (paraboloidParam a b c) q).PosDef :=
  (ParametricSurface.firstFundForm_posDef_iff (paraboloidParam a b c) q).mpr
    (injective_fderiv_paraboloidParam ha hb hc hq)

/-- The stereographic parametrization `ϕ : ℝ² \ {(0, 0)} → 𝒫 \ {N}` is a regular parametrization
of `𝒫 \ {N}`. -/
theorem isRegularParametrization_paraboloidParam {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    IsRegularParametrization (paraboloidParam a b c) ({0}ᶜ)
      (paraboloidSet a b c \ {paraboloidVertex c}) := by
  rw [isRegularParametrization_def]
  refine ⟨isOpen_compl_singleton, contDiffOn_paraboloidParam ha hb c, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨paraboloidParam_mem_paraboloidSet ha hb hc hq, paraboloidParam_ne_vertex ha hb hc hq⟩
  · exact ⟨paraboloidHomeomorph ha hb hc, fun _ ↦ rfl⟩
  · intro q hq
    exact cross3_partial_paraboloidParam_ne_zero ha hb hc hq

/-- Global graph chart `(x, y) ↦ (x, y, c - x²/a² - y²/b²)` covering the elliptical paraboloid `𝒫`
(in particular around the vertex `N = (0, 0, c)`). -/
@[expose] noncomputable def paraboloidGraphChart (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (q 0) (q 1) (c - q 0 ^ 2 / a ^ 2 - q 1 ^ 2 / b ^ 2)

theorem paraboloidGraphChart_def (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    paraboloidGraphChart a b c q = vec3 (q 0) (q 1) (c - q 0 ^ 2 / a ^ 2 - q 1 ^ 2 / b ^ 2) :=
  rfl

theorem paraboloidGraphChart_mem_paraboloidSet (a b c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    paraboloidGraphChart a b c q ∈ paraboloidSet a b c := by
  simp [paraboloidGraphChart_def]

theorem contDiff_paraboloidGraphChart (a b c : ℝ) :
    ContDiff ℝ ⊤ (paraboloidGraphChart a b c) := by
  have h0 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := contDiff_coord2 0
  have h1 : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := contDiff_coord2 1
  rw [← contDiffOn_univ]
  apply contDiffOn_vec3 h0.contDiffOn h1.contDiffOn
  have hz : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      c - q 0 ^ 2 / a ^ 2 - q 1 ^ 2 / b ^ 2) := by fun_prop
  exact hz.contDiffOn

theorem isRegularParametrization_paraboloidGraphChart (a b c : ℝ) :
    IsRegularParametrization (paraboloidGraphChart a b c) univ (paraboloidSet a b c) := by
  rw [isRegularParametrization_def]
  refine ⟨isOpen_univ, (contDiff_paraboloidGraphChart a b c).contDiffOn, ?_, ?_, ?_⟩
  · intro q _
    exact paraboloidGraphChart_mem_paraboloidSet a b c q
  · let eU : (univ : Set (EuclideanSpace ℝ (Fin 2))) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))
    let eG : EuclideanSpace ℝ (Fin 2) ≃ₜ
        ({p : EuclideanSpace ℝ (Fin 3) // p ∈ paraboloidSet a b c}) :=
      { toFun := fun q ↦ ⟨paraboloidGraphChart a b c q,
          paraboloidGraphChart_mem_paraboloidSet a b c q⟩
        invFun := fun p ↦ vec2 (p.1 0) (p.1 1)
        left_inv := fun q ↦ by
          nth_rw 2 [← vec2_eta q]
          simp [paraboloidGraphChart_def]
        right_inv := fun p ↦ by
          apply Subtype.ext
          have hp := p.2
          rw [mem_paraboloidSet_iff] at hp
          simp [paraboloidGraphChart_def, ← hp, vec3_eta]
        continuous_toFun := (contDiff_paraboloidGraphChart a b c).continuous.subtype_mk _
        continuous_invFun := by
          have c0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) := continuous_coord3 0
          have c1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) := continuous_coord3 1
          exact ((continuousOn_vec2 c0.continuousOn c1.continuousOn).comp_continuous
            continuous_subtype_val (fun _ ↦ mem_univ _)) }
    exact ⟨eU.trans eG, fun _ ↦ rfl⟩
  · intro q _ hcross
    have hu : partialU (paraboloidGraphChart a b c) q = vec3 1 0 (-2 * q 0 / a ^ 2) := by
      have hx : HasDerivAt (fun u : ℝ ↦ u) 1 (q 0) := hasDerivAt_id (q 0)
      have hy : HasDerivAt (fun _ : ℝ ↦ q 1) 0 (q 0) := hasDerivAt_const (q 0) (q 1)
      have hz : HasDerivAt (fun u : ℝ ↦ c - u ^ 2 / a ^ 2 - q 1 ^ 2 / b ^ 2)
          (-2 * q 0 / a ^ 2) (q 0) := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / a ^ 2) (2 * q 0 / a ^ 2) (q 0) := by
          simpa using ((hasDerivAt_pow 2 (q 0)).div_const (a ^ 2))
        simpa [sub_eq_add_neg, neg_div] using ((h1.neg.const_add c).sub_const (q 1 ^ 2 / b ^ 2))
      rw [partialU_def]
      exact (hasDerivAt_vec3 hx hy hz).deriv
    have hv : partialV (paraboloidGraphChart a b c) q = vec3 0 1 (-2 * q 1 / b ^ 2) := by
      have hx : HasDerivAt (fun _ : ℝ ↦ q 0) 0 (q 1) := hasDerivAt_const (q 1) (q 0)
      have hy : HasDerivAt (fun v : ℝ ↦ v) 1 (q 1) := hasDerivAt_id (q 1)
      have hz : HasDerivAt (fun v : ℝ ↦ c - q 0 ^ 2 / a ^ 2 - v ^ 2 / b ^ 2)
          (-2 * q 1 / b ^ 2) (q 1) := by
        have h1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / b ^ 2) (2 * q 1 / b ^ 2) (q 1) := by
          simpa using ((hasDerivAt_pow 2 (q 1)).div_const (b ^ 2))
        convert (hasDerivAt_const (q 1) (c - q 0 ^ 2 / a ^ 2)).sub h1 using 1
        ring
      rw [partialV_def]
      exact (hasDerivAt_vec3 hx hy hz).deriv
    rw [hu, hv, cross3_vec3] at hcross
    have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hcross
    simp at hz

/-- The elliptical paraboloid `𝒫` is a regular surface in `ℝ³` (covered by the stereographic
chart on `𝒫 \ {N}` and the global graph chart around `N`). -/
theorem isRegularSurface_paraboloidSet {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsRegularSurface (paraboloidSet a b c) := by
  rw [isRegularSurface_def]
  intro p hp
  by_cases hpN : p = paraboloidVertex c
  · refine ⟨univ, univ, paraboloidGraphChart a b c, isOpen_univ, mem_univ p, ?_⟩
    rw [univ_inter]
    exact isRegularParametrization_paraboloidGraphChart a b c
  · refine ⟨{paraboloidVertex c}ᶜ, ({0}ᶜ), paraboloidParam a b c,
      isOpen_compl_singleton, hpN, ?_⟩
    have hset : ({paraboloidVertex c}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∩ paraboloidSet a b c =
        paraboloidSet a b c \ {paraboloidVertex c} := by
      ext w
      simp [inter_comm, sdiff_eq]
    rw [hset]
    exact isRegularParametrization_paraboloidParam ha hb hc

end ParaboloidRegularity

end Papers.arxiv_2506_08289
