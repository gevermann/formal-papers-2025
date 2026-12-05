module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22943.Curves
public import Papers.arxiv_2512_22943.ContactJet

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pedal Curves, the Cardioid Cusp, and the Pedal Contact Transformation

Formalization of the geometric pedal construction and the pedal contact transformation in Section
3 of Alexey Remizov, *A Note on the Legendre Transformation* (`arXiv:2512.22943v3`,
`Legendre.tex`, lines 555–605), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.pedalPoint`, `Papers.arxiv_2512_22943.pedalPoint_unique_foot`,
  `Papers.arxiv_2512_22943.pedalCurve`, `Papers.arxiv_2512_22943.pedalCurveSymm`.
- `Papers.arxiv_2512_22943.pedalCurveSymm_circle`,
  `Papers.arxiv_2512_22943.isSemicubicCuspAt_cardioid`.
- `Papers.arxiv_2512_22943.pedalTransformFun`, `Papers.arxiv_2512_22943.pedalDomain`,
  `Papers.arxiv_2512_22943.pedalCodomain`, `Papers.arxiv_2512_22943.pedalTransformDiffeo`,
  `Papers.arxiv_2512_22943.isContactomorphism_pedalTransformDiffeo`,
  `Papers.arxiv_2512_22943.pedalTransformFun_not_involutive`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 3, lines 555–605):
  - Geometric pedal curve (lines 559–563): `pedalPoint`, `pedalPoint_unique_foot`, `pedalCurve`,
    `pedalCurveSymm`.
  - Example 7 & Fig. 7 `\label{circle-pedal}` (lines 564–581): `pedalCurveSymm_circle`,
    `pedalCurve_circle`, `cardioid_origin_at_pi`, `isSemicubicCuspAt_cardioid`.
  - Lemma 2 (`\label{Lem-2}`, `\eqref{E15000}`, lines 584–605): `pedalTransformFun`,
    `pedalTransformFun_coords_via_legendre`, `pedalTransformFun_slope_along_curve`,
    `pedalTransformDiffeo`, `isContactomorphism_pedalTransformDiffeo`,
    `pedalTransformFun_not_involutive`.

## Formalization Notes

None in lines 555–605.
-/

public section

noncomputable section

open Filter TopologicalSpace
open scoped Asymptotics ContDiff InnerProductSpace Manifold Real Topology

namespace Papers.arxiv_2512_22943

/-! ### Section 1: Geometric Pedal Point and Pedal Curve -/

/-- Foot of the perpendicular from the origin `(0, 0)` to the affine line through `(x, y)` of
slope `p`. -/
def pedalPoint (x y p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p * (x * p - y) / (1 + p ^ 2), -(x * p - y) / (1 + p ^ 2)]

/-- Definitional formula for `pedalPoint`. -/
theorem pedalPoint_def (x y p : ℝ) :
    pedalPoint x y p = !₂[p * (x * p - y) / (1 + p ^ 2), -(x * p - y) / (1 + p ^ 2)] := by rfl

/-- First coordinate of `pedalPoint x y p`. -/
@[simp, grind =] theorem pedalPoint_apply_zero (x y p : ℝ) :
    pedalPoint x y p 0 = p * (x * p - y) / (1 + p ^ 2) := by rfl

/-- Second coordinate of `pedalPoint x y p`. -/
@[simp, grind =] theorem pedalPoint_apply_one (x y p : ℝ) :
    pedalPoint x y p 1 = -(x * p - y) / (1 + p ^ 2) := by rfl

private lemma lp2_zero (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
private lemma lp2_one (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = v 0 * u 0 + v 1 * u 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- Geometric characterization of `pedalPoint x y p` as the unique point `w` on the line through
`(x, y)` of slope `p` whose position vector `Ow` is perpendicular to `(1, p)`. -/
theorem pedalPoint_unique_foot (x y p : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    w = pedalPoint x y p ↔ w 1 - y = p * (w 0 - x) ∧ ⟪w, !₂[1, p]⟫_ℝ = 0 := by
  have hp0 : 1 + p ^ 2 ≠ 0 := by positivity
  rw [inner_fin2, lp2_zero, lp2_one, one_mul]
  constructor
  · rintro rfl
    rw [pedalPoint_apply_zero, pedalPoint_apply_one]
    set S : ℝ := 1 + p ^ 2; have hp : S ≠ 0 := hp0
    exact ⟨by field_simp [hp]; dsimp only [S]; ring, by field_simp [hp]; ring⟩
  · rintro ⟨hline, horth⟩
    have hw0 : w 0 = -p * w 1 := by linarith
    have hw1_eq : (1 + p ^ 2) * w 1 = -(x * p - y) := by linear_combination hline + p * hw0
    have hw1 : w 1 = -(x * p - y) / (1 + p ^ 2) := eq_div_of_mul_eq hp0 (by linarith)
    ext i; fin_cases i
    · rw [Fin.zero_eta, pedalPoint_apply_zero, hw0, hw1]; ring
    · rw [Fin.mk_one, pedalPoint_apply_one, hw1]

/-- Pedal curve of a parametrized planar curve `(φ, ψ)` with respect to the origin, defined via
the tangent slope `ψ'(t) / φ'(t)`. -/
def pedalCurve (φ ψ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ pedalPoint (φ t) (ψ t) (deriv ψ t / deriv φ t)

/-- Unapplied definition of `pedalCurve`. -/
theorem pedalCurve_def (φ ψ : ℝ → ℝ) :
    pedalCurve φ ψ = fun t ↦ pedalPoint (φ t) (ψ t) (deriv ψ t / deriv φ t) := by rfl

/-- Evaluation of `pedalCurve` at parameter `t`. -/
@[simp, grind =] theorem pedalCurve_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    pedalCurve φ ψ t = pedalPoint (φ t) (ψ t) (deriv ψ t / deriv φ t) := by rfl

/-- Coordinate-symmetric pedal curve of `(φ, ψ)` with respect to the origin, valid at all regular
points including vertical tangents (`φ'(t) = 0`, `ψ'(t) ≠ 0`). -/
def pedalCurveSymm (φ ψ : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ ((φ t * deriv ψ t - ψ t * deriv φ t) / (deriv φ t ^ 2 + deriv ψ t ^ 2)) •
    !₂[deriv ψ t, -deriv φ t]

/-- Unapplied definition of `pedalCurveSymm`. -/
theorem pedalCurveSymm_def (φ ψ : ℝ → ℝ) : pedalCurveSymm φ ψ = fun t ↦
    ((φ t * deriv ψ t - ψ t * deriv φ t) / (deriv φ t ^ 2 + deriv ψ t ^ 2)) •
      !₂[deriv ψ t, -deriv φ t] := by rfl

/-- Evaluation of `pedalCurveSymm` at parameter `t`. -/
@[simp, grind =] theorem pedalCurveSymm_apply (φ ψ : ℝ → ℝ) (t : ℝ) : pedalCurveSymm φ ψ t =
    ((φ t * deriv ψ t - ψ t * deriv φ t) / (deriv φ t ^ 2 + deriv ψ t ^ 2)) •
      !₂[deriv ψ t, -deriv φ t] := by rfl

/-- First coordinate of `pedalCurveSymm φ ψ t`. -/
theorem pedalCurveSymm_apply_zero (φ ψ : ℝ → ℝ) (t : ℝ) : pedalCurveSymm φ ψ t 0 =
    ((φ t * deriv ψ t - ψ t * deriv φ t) / (deriv φ t ^ 2 + deriv ψ t ^ 2)) * deriv ψ t := by simp

/-- Second coordinate of `pedalCurveSymm φ ψ t`. -/
theorem pedalCurveSymm_apply_one (φ ψ : ℝ → ℝ) (t : ℝ) : pedalCurveSymm φ ψ t 1 =
    -((φ t * deriv ψ t - ψ t * deriv φ t) / (deriv φ t ^ 2 + deriv ψ t ^ 2)) * deriv φ t := by
  simp [neg_mul, mul_neg]

/-- Whenever `deriv φ t ≠ 0`, `pedalCurve` coincides with `pedalCurveSymm`. -/
theorem pedalCurve_eq_pedalCurveSymm {φ ψ : ℝ → ℝ} {t : ℝ} (hφ : deriv φ t ≠ 0) :
    pedalCurve φ ψ t = pedalCurveSymm φ ψ t := by
  have hsum : deriv φ t ^ 2 + deriv ψ t ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hφ) (sq_nonneg _))
  have h1p2 : 1 + (deriv ψ t / deriv φ t) ^ 2 =
      (deriv φ t ^ 2 + deriv ψ t ^ 2) / deriv φ t ^ 2 := by field_simp [hφ]
  ext i; fin_cases i
  · rw [Fin.zero_eta, pedalCurve_apply, pedalPoint_apply_zero, pedalCurveSymm_apply_zero, h1p2]
    set S : ℝ := deriv φ t ^ 2 + deriv ψ t ^ 2; have hS : S ≠ 0 := hsum; field_simp [hφ, hS]
  · rw [Fin.mk_one, pedalCurve_apply, pedalPoint_apply_one, pedalCurveSymm_apply_one, h1p2]
    set S : ℝ := deriv φ t ^ 2 + deriv ψ t ^ 2; have hS : S ≠ 0 := hsum; field_simp [hφ, hS]

/-- At a regular vertical tangent (`deriv φ t = 0`, `deriv ψ t ≠ 0`), `pedalCurveSymm` evaluates
to the orthogonal projection `!₂[φ t, 0]` of the origin onto the vertical tangent line
`X = φ t`. -/
theorem pedalCurveSymm_vertical {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : deriv φ t = 0) (hψ : deriv ψ t ≠ 0) : pedalCurveSymm φ ψ t = !₂[φ t, 0] := by
  ext i; fin_cases i
  · rw [Fin.zero_eta, pedalCurveSymm_apply_zero, lp2_zero, hφ]; simp; field_simp [hψ]
  · rw [Fin.mk_one, pedalCurveSymm_apply_one, lp2_one, hφ]; simp

/-- Geometric characterization of `pedalCurveSymm` at any regular point of `planarCurve φ ψ` as
the unique foot of the perpendicular from the origin to the tangent line. -/
theorem pedalCurveSymm_unique_foot {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t)
    (hreg : IsRegularAt (planarCurve φ ψ) t) (w : EuclideanSpace ℝ (Fin 2)) :
    w = pedalCurveSymm φ ψ t ↔
      deriv φ t * (w 1 - ψ t) = deriv ψ t * (w 0 - φ t) ∧
        ⟪w, deriv (planarCurve φ ψ) t⟫_ℝ = 0 := by
  have hden0 : deriv φ t ^ 2 + deriv ψ t ^ 2 ≠ 0 := by
    rcases (isRegularAt_planarCurve_iff hφ hψ).mp hreg with h | h
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))
  rw [deriv_planarCurve hφ hψ, inner_fin2, lp2_zero, lp2_one]
  constructor
  · rintro rfl
    rw [pedalCurveSymm_apply_zero, pedalCurveSymm_apply_one]
    set D : ℝ := deriv φ t ^ 2 + deriv ψ t ^ 2; have hden : D ≠ 0 := hden0
    exact ⟨by field_simp [hden]; dsimp only [D]; ring, by field_simp [hden]; ring⟩
  · rintro ⟨hline, horth⟩
    have hw0_eq : w 0 * (deriv φ t ^ 2 + deriv ψ t ^ 2) =
        (φ t * deriv ψ t - ψ t * deriv φ t) * deriv ψ t := by
      linear_combination deriv φ t * horth - deriv ψ t * hline
    have hw1_eq : w 1 * (deriv φ t ^ 2 + deriv ψ t ^ 2) =
        -(φ t * deriv ψ t - ψ t * deriv φ t) * deriv φ t := by
      linear_combination deriv ψ t * horth + deriv φ t * hline
    ext i; fin_cases i
    · rw [Fin.zero_eta, pedalCurveSymm_apply_zero, div_mul_eq_mul_div]
      exact eq_div_of_mul_eq hden0 hw0_eq
    · rw [Fin.mk_one, pedalCurveSymm_apply_one, neg_mul, div_mul_eq_mul_div, ← neg_div]
      exact eq_div_of_mul_eq hden0 (by linarith)

/-! ### Section 2: Circle Limaçons and the Cardioid Cusp -/

private lemma deriv_circle_x (a R t : ℝ) :
    deriv (fun s ↦ a + R * Real.cos s) t = -R * Real.sin t := by
  rw [(((Real.hasDerivAt_cos t).const_mul R).const_add a).deriv]; ring

private lemma deriv_circle_y (R t : ℝ) : deriv (fun s ↦ R * Real.sin s) t = R * Real.cos t :=
  ((Real.hasDerivAt_sin t).const_mul R).deriv

/-- The coordinate-symmetric pedal curve of the circle `(a + R cos t, R sin t)` (`R ≠ 0`) is
Pascal's limaçon with polar radius `R + a cos t`. -/
theorem pedalCurveSymm_circle (a : ℝ) {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    pedalCurveSymm (fun s ↦ a + R * Real.cos s) (fun s ↦ R * Real.sin s) t =
      !₂[(R + a * Real.cos t) * Real.cos t, (R + a * Real.cos t) * Real.sin t] := by
  have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hden : (-R * Real.sin t) ^ 2 + (R * Real.cos t) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * htrig
  have hnum : (a + R * Real.cos t) * (R * Real.cos t) -
      R * Real.sin t * (-R * Real.sin t) = R * (R + a * Real.cos t) := by
    linear_combination R ^ 2 * htrig
  ext i; fin_cases i
  · rw [Fin.zero_eta, pedalCurveSymm_apply_zero, lp2_zero, deriv_circle_x, deriv_circle_y,
      hnum, hden]; field_simp [hR]
  · rw [Fin.mk_one, pedalCurveSymm_apply_one, lp2_one, deriv_circle_x, deriv_circle_y,
      hnum, hden]; field_simp [hR]

/-- At non-vertical tangent points (`sin t ≠ 0`), `pedalCurve` of `(a + R cos t, R sin t)`
coincides with Pascal's limaçon `!₂[(R + a cos t) cos t, (R + a cos t) sin t]`. -/
theorem pedalCurve_circle (a : ℝ) {R : ℝ} (hR : R ≠ 0) {t : ℝ} (hsin : Real.sin t ≠ 0) :
    pedalCurve (fun s ↦ a + R * Real.cos s) (fun s ↦ R * Real.sin s) t =
      !₂[(R + a * Real.cos t) * Real.cos t, (R + a * Real.cos t) * Real.sin t] := by
  have hφ' : deriv (fun s ↦ a + R * Real.cos s) t ≠ 0 := by
    rw [deriv_circle_x]; exact mul_ne_zero (neg_ne_zero.mpr hR) hsin
  rw [pedalCurve_eq_pedalCurveSymm hφ', pedalCurveSymm_circle a hR t]

/-- When `a = R`, the circle `(R + R cos t, R sin t)` passes through the origin `(0, 0)` at
`t = π` (`ρ = 0`, the cardioid case). -/
theorem cardioid_origin_at_pi (R : ℝ) : R + R * Real.cos Real.pi = 0 := by rw [Real.cos_pi]; ring

/-- The cardioid (`a = R`) passes through the origin at `t = π`. -/
theorem pedalCurveSymm_cardioid_at_pi {R : ℝ} (hR : R ≠ 0) :
    pedalCurveSymm (fun s ↦ R + R * Real.cos s) (fun s ↦ R * Real.sin s) Real.pi = 0 := by
  rw [pedalCurveSymm_circle R hR Real.pi, cardioid_origin_at_pi]; ext i; fin_cases i <;> simp

private lemma sin_sub_id_isLittleO : (fun s : ℝ ↦ Real.sin s - s) =o[𝓝 0] (fun s : ℝ ↦ s) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  simpa using hd.isLittleO

private lemma sin_isBigO_id : Real.sin =O[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s) :=
  (sin_sub_id_isLittleO.isBigO.add (Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 0))).congr'
    (Filter.Eventually.of_forall fun s ↦ by dsimp only; ring) (EventuallyEq.refl _ _)

private lemma cos_isBigO_one : Real.cos =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun s ↦ by
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one s

private lemma one_sub_cos_sub_half_sq_isLittleO :
    (fun s : ℝ ↦ (1 - Real.cos s) - (1 / 2 : ℝ) * s ^ 2) =o[𝓝 0] (fun s : ℝ ↦ s ^ 2) := by
  have hhalf_cont : ContinuousAt (fun s : ℝ ↦ s / 2) 0 :=
    (continuous_id.div_const (2 : ℝ)).continuousAt
  have hhalf_tendsto : Tendsto (fun s : ℝ ↦ s / 2) (𝓝 0) (𝓝 0) := by
    simpa using hhalf_cont.tendsto
  have hu : (fun s : ℝ ↦ Real.sin (s / 2) - s / 2) =o[𝓝 0] (fun s : ℝ ↦ s) :=
    (sin_sub_id_isLittleO.comp_tendsto hhalf_tendsto).trans_isBigO <|
      Asymptotics.IsBigO.of_bound (1 / 2) <| Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, Nat.abs_ofNat]; linarith [abs_nonneg s]
  have hsum_O : (fun s : ℝ ↦ s + (Real.sin (s / 2) - s / 2)) =O[𝓝 0] (fun s : ℝ ↦ s) :=
    (Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 0)).add hu.isBigO
  have hprod : (fun s : ℝ ↦ 2 * ((Real.sin (s / 2) - s / 2) *
      (s + (Real.sin (s / 2) - s / 2)))) =o[𝓝 0] (fun s : ℝ ↦ s ^ 2) :=
    ((hu.mul_isBigO hsum_O).const_mul_left 2).congr'
      (EventuallyEq.refl _ _) (Filter.Eventually.of_forall fun s ↦ by ring)
  refine hprod.congr' (Filter.Eventually.of_forall fun s ↦ ?_) (EventuallyEq.refl _ _)
  have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    conv_lhs => rw [show s = 2 * (s / 2) by ring, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (s / 2)
    linear_combination hsq
  dsimp only; rw [hcos]; ring

/-- When the pole `(0, 0)` lies on the circle (`a = R`, `R ≠ 0`), the pedal curve (cardioid) has
a semicubic cusp at `t = π`. -/
theorem isSemicubicCuspAt_cardioid {R : ℝ} (hR : R ≠ 0) :
    IsSemicubicCuspAt
      (pedalCurveSymm (fun s ↦ R + R * Real.cos s) (fun s ↦ R * Real.sin s)) Real.pi := by
  rw [isSemicubicCuspAt_iff, hasCuspOrderAt_iff]
  have hsq_O : (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) =O[𝓝 0] (fun s : ℝ ↦ s ^ 2) :=
    (Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ 2) (𝓝 0)).const_mul_left (1 / 2)
  refine ⟨-R / 2, -R / 2, fun hmul ↦ pow_ne_zero 2 hR (by linear_combination 4 * hmul), ?_, ?_⟩
  · have hA : (fun s : ℝ ↦ ((1 - Real.cos s) - (1 / 2 : ℝ) * s ^ 2) * Real.cos s) =o[𝓝 0]
        (fun s : ℝ ↦ s ^ 2) := by
      simpa only [mul_one] using one_sub_cos_sub_half_sq_isLittleO.mul_isBigO cos_isBigO_one
    have h1_sub_cos_o1 : (fun s : ℝ ↦ 1 - Real.cos s) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have hcont : ContinuousAt (fun s : ℝ ↦ (1 : ℝ) - Real.cos s) 0 :=
        continuousAt_const.sub Real.continuous_cos.continuousAt
      simpa using hcont.tendsto
    have hB : (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) * (1 - Real.cos s)) =o[𝓝 0]
        (fun s : ℝ ↦ s ^ 2) := by
      simpa only [mul_one] using hsq_O.mul_isLittleO h1_sub_cos_o1
    refine ((hA.sub hB).const_mul_left (-R)).congr'
      (Filter.Eventually.of_forall fun s ↦ ?_) (EventuallyEq.refl _ _)
    have hval : pedalCurveSymm (fun u ↦ R + R * Real.cos u) (fun u ↦ R * Real.sin u)
        (Real.pi + s) 0 = (R + R * Real.cos (Real.pi + s)) * Real.cos (Real.pi + s) := by
      rw [pedalCurveSymm_circle R hR (Real.pi + s), lp2_zero]
    have hc : Real.cos (Real.pi + s) = -Real.cos s := by rw [add_comm, Real.cos_add_pi]
    dsimp only; rw [hval, hc]; ring
  · have hA : (fun s : ℝ ↦ ((1 - Real.cos s) - (1 / 2 : ℝ) * s ^ 2) * Real.sin s) =o[𝓝 0]
        (fun s : ℝ ↦ s ^ (2 + 1)) :=
      (one_sub_cos_sub_half_sq_isLittleO.mul_isBigO sin_isBigO_id).congr'
        (EventuallyEq.refl _ _) (Filter.Eventually.of_forall fun s ↦ by ring)
    have hB : (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) * (Real.sin s - s)) =o[𝓝 0]
        (fun s : ℝ ↦ s ^ (2 + 1)) :=
      (hsq_O.mul_isLittleO sin_sub_id_isLittleO).congr'
        (EventuallyEq.refl _ _) (Filter.Eventually.of_forall fun s ↦ by ring)
    refine ((hA.add hB).const_mul_left (-R)).congr'
      (Filter.Eventually.of_forall fun s ↦ ?_) (EventuallyEq.refl _ _)
    have hval : pedalCurveSymm (fun u ↦ R + R * Real.cos u) (fun u ↦ R * Real.sin u)
        (Real.pi + s) 1 = (R + R * Real.cos (Real.pi + s)) * Real.sin (Real.pi + s) := by
      rw [pedalCurveSymm_circle R hR (Real.pi + s), lp2_one]
    have hc : Real.cos (Real.pi + s) = -Real.cos s := by rw [add_comm, Real.cos_add_pi]
    have hs : Real.sin (Real.pi + s) = -Real.sin s := by rw [add_comm, Real.sin_add_pi]
    dsimp only; rw [hval, hc, hs]; ring

/-- The cardioid is singular (`deriv = 0`) at its cusp `t = π`. -/
theorem isSingularAt_cardioid_at_pi {R : ℝ} (hR : R ≠ 0) :
    IsSingularAt
      (pedalCurveSymm (fun s ↦ R + R * Real.cos s) (fun s ↦ R * Real.sin s)) Real.pi := by
  have heq : pedalCurveSymm (fun s ↦ R + R * Real.cos s) (fun s ↦ R * Real.sin s) =
      planarCurve (fun t ↦ (R + R * Real.cos t) * Real.cos t)
        (fun t ↦ (R + R * Real.cos t) * Real.sin t) := by
    funext t; rw [pedalCurveSymm_circle R hR t, planarCurve_def]
  have hdiff : DifferentiableAt ℝ
      (pedalCurveSymm (fun s ↦ R + R * Real.cos s) (fun s ↦ R * Real.sin s)) Real.pi := by
    rw [heq, differentiableAt_planarCurve_iff]
    exact ⟨((differentiableAt_const R).add (Real.differentiableAt_cos.const_mul R)).mul
        Real.differentiableAt_cos,
      ((differentiableAt_const R).add (Real.differentiableAt_cos.const_mul R)).mul
        Real.differentiableAt_sin⟩
  exact isSingularAt_of_hasCuspOrderAt (by decide : 2 ≤ 2) hdiff
    ((isSemicubicCuspAt_iff _ _).mp (isSemicubicCuspAt_cardioid hR))

/-! ### Section 3: Pedal Transformation on the 1-Jet Space `J¹` -/

/-- The pedal transformation `𝒫 : J¹ → J¹` in Cartesian coordinates centered at the pole `O`,
mapping `(x, y, p)` to `(X̄, Ȳ, P̄)` where `X = p` and `Y = x p - y`. -/
def pedalTransformFun (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let X := q.2.2
  let Y := q.1 * q.2.2 - q.2.1
  (X * Y / (1 + X ^ 2), -Y / (1 + X ^ 2),
    (q.1 * (X ^ 2 - 1) - 2 * X * q.2.1) / (2 * q.1 * X + q.2.1 * (X ^ 2 - 1)))

/-- Unapplied definition of `pedalTransformFun`. -/
theorem pedalTransformFun_def :
    pedalTransformFun = fun q : ℝ × ℝ × ℝ ↦
      let X := q.2.2
      let Y := q.1 * q.2.2 - q.2.1
      (X * Y / (1 + X ^ 2), -Y / (1 + X ^ 2),
        (q.1 * (X ^ 2 - 1) - 2 * X * q.2.1) / (2 * q.1 * X + q.2.1 * (X ^ 2 - 1))) := by rfl

/-- Evaluation of `pedalTransformFun` at `q = (x, y, p)`. -/
theorem pedalTransformFun_apply (q : ℝ × ℝ × ℝ) :
    pedalTransformFun q = (q.2.2 * (q.1 * q.2.2 - q.2.1) / (1 + q.2.2 ^ 2),
      -(q.1 * q.2.2 - q.2.1) / (1 + q.2.2 ^ 2),
      (q.1 * (q.2.2 ^ 2 - 1) - 2 * q.2.2 * q.2.1) /
        (2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1))) := by rfl

/-- First (`X̄`) coordinate of `pedalTransformFun`. -/
@[simp, grind =] theorem pedalTransformFun_fst (q : ℝ × ℝ × ℝ) :
    (pedalTransformFun q).1 = q.2.2 * (q.1 * q.2.2 - q.2.1) / (1 + q.2.2 ^ 2) := by rfl

/-- Second (`Ȳ`) coordinate of `pedalTransformFun`. -/
@[simp, grind =] theorem pedalTransformFun_snd_fst (q : ℝ × ℝ × ℝ) :
    (pedalTransformFun q).2.1 = -(q.1 * q.2.2 - q.2.1) / (1 + q.2.2 ^ 2) := by rfl

/-- Third (`P̄`) coordinate of `pedalTransformFun`. -/
@[simp, grind =] theorem pedalTransformFun_snd_snd (q : ℝ × ℝ × ℝ) :
    (pedalTransformFun q).2.2 = (q.1 * (q.2.2 ^ 2 - 1) - 2 * q.2.2 * q.2.1) /
      (2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1)) := by rfl

/-- Base projection `(X̄, Ȳ)` of `pedalTransformFun q` equals `pedalPoint q.1 q.2.1 q.2.2`. -/
theorem pedalTransformFun_proj_eq_pedalPoint (q : ℝ × ℝ × ℝ) :
    !₂[(pedalTransformFun q).1, (pedalTransformFun q).2.1] = pedalPoint q.1 q.2.1 q.2.2 := by rfl

/-- Applying `pedalTransformFun` to `legendrianLift φ ψ` projects onto `pedalCurve φ ψ`. -/
theorem pedalTransformFun_legendrianLift_proj (φ ψ : ℝ → ℝ) (t : ℝ) :
    !₂[(pedalTransformFun (legendrianLift φ ψ t)).1,
      (pedalTransformFun (legendrianLift φ ψ t)).2.1] = pedalCurve φ ψ t := by
  simp [pedalPoint_def]

/-- Expression of the planar coordinates `(X̄, Ȳ)` of `pedalTransformFun` in terms of the Legendre
coordinates `(X, Y, P) = legendreTransformJ1 q`. -/
theorem pedalTransformFun_coords_via_legendre (q : ℝ × ℝ × ℝ) :
    let Q := legendreTransformJ1 q
    (pedalTransformFun q).1 = Q.1 * Q.2.1 / (1 + Q.1 ^ 2) ∧
      (pedalTransformFun q).2.1 = -Q.2.1 / (1 + Q.1 ^ 2) := by
  simp [legendreTransformJ1_apply]

/-- Along a `C²` planar curve `(φ, ψ)` with `φ'(t) ≠ 0`, nonzero slope derivative
`(ψ' / φ')'(t) ≠ 0`, and nonvanishing horizontal pedal velocity denominator, the third coordinate
`P̄` of `pedalTransformFun (legendrianLift φ ψ t)` equals the pedal tangent slope `dȲ / dX̄`. -/
theorem pedalTransformFun_slope_along_curve {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) (hψ : ContDiffAt ℝ 2 ψ t) (hφ' : deriv φ t ≠ 0)
    (hp' : deriv (fun s ↦ deriv ψ s / deriv φ s) t ≠ 0)
    (hden : 2 * φ t * (deriv ψ t / deriv φ t) +
      ψ t * ((deriv ψ t / deriv φ t) ^ 2 - 1) ≠ 0) :
    deriv (fun s ↦ (pedalTransformFun (legendrianLift φ ψ s)).2.1) t /
        deriv (fun s ↦ (pedalTransformFun (legendrianLift φ ψ s)).1) t =
      (pedalTransformFun (legendrianLift φ ψ t)).2.2 := by
  set p : ℝ → ℝ := fun s ↦ deriv ψ s / deriv φ s
  set Y : ℝ → ℝ := fun s ↦ φ s * p s - ψ s
  have hdφ : DifferentiableAt ℝ φ t := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ t := hψ.differentiableAt (by norm_num)
  have hdφ' := (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdψ' := (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp_hd : HasDerivAt p (deriv p t) t := (hdψ'.div hdφ' hφ').hasDerivAt
  have hY_hd : HasDerivAt Y (φ t * deriv p t) t :=
    ((hdφ.hasDerivAt.mul hp_hd).sub hdψ.hasDerivAt).congr_deriv
      (by dsimp [p]; field_simp [hφ']; ring)
  have hS_ne : 1 + p t ^ 2 ≠ 0 := by positivity
  have hS_hd : HasDerivAt (fun s ↦ 1 + p s ^ 2) (2 * p t * deriv p t) t := by
    simpa [mul_assoc] using (hp_hd.pow 2).const_add 1
  have hXbar_hd : HasDerivAt (fun s ↦ (pedalTransformFun (legendrianLift φ ψ s)).1)
      ((deriv p t * (2 * φ t * p t + ψ t * (p t ^ 2 - 1))) / (1 + p t ^ 2) ^ 2) t := by
    rw [show (fun s ↦ (pedalTransformFun (legendrianLift φ ψ s)).1) =
        fun s ↦ (p s * Y s) / (1 + p s ^ 2) from funext fun s ↦ by simp [p, Y]]
    exact ((hp_hd.mul hY_hd).div hS_hd hS_ne).congr_deriv (by dsimp [Y]; ring)
  have hYbar_hd : HasDerivAt (fun s ↦ (pedalTransformFun (legendrianLift φ ψ s)).2.1)
      ((deriv p t * (φ t * (p t ^ 2 - 1) - 2 * p t * ψ t)) / (1 + p t ^ 2) ^ 2) t := by
    rw [show (fun s ↦ (pedalTransformFun (legendrianLift φ ψ s)).2.1) =
        fun s ↦ (-Y s) / (1 + p s ^ 2) from funext fun s ↦ by simp [p, Y]]
    exact ((hY_hd.neg).div hS_hd hS_ne).congr_deriv (by dsimp [Y]; ring)
  rw [hYbar_hd.deriv, hXbar_hd.deriv, pedalTransformFun_snd_snd, legendrianLift_fst,
    legendrianLift_snd_fst, legendrianLift_snd_snd]
  set D : ℝ := 2 * φ t * p t + ψ t * (p t ^ 2 - 1); have hD : D ≠ 0 := hden
  have hS2 : (1 + p t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
  have hXbar_ne : (deriv p t * D) / (1 + p t ^ 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hp' hD) hS2
  change ((deriv p t * (φ t * (p t ^ 2 - 1) - 2 * p t * ψ t)) / (1 + p t ^ 2) ^ 2) /
      ((deriv p t * D) / (1 + p t ^ 2) ^ 2) = (φ t * (p t ^ 2 - 1) - 2 * p t * ψ t) / D
  rw [div_eq_iff hXbar_ne]; field_simp [hD, hS2]

/-! ### Section 4: Open Domains, Explicit Inverse, Diffeomorphism, and Contactomorphism -/

/-- Maximal open regular domain in `J¹` where `Y = x p - y ≠ 0` (tangent line misses the pole)
and `2 x p + y (p² - 1) ≠ 0` (finite pedal slope `P̄`). -/
def pedalDomain : Opens (ℝ × ℝ × ℝ) :=
  ⟨{q | q.1 * q.2.2 - q.2.1 ≠ 0 ∧ 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1) ≠ 0},
    (isOpen_ne.preimage ((continuous_fst.mul continuous_snd.snd).sub continuous_snd.fst)).inter
      (isOpen_ne.preimage (((continuous_const.mul continuous_fst).mul continuous_snd.snd).add
        (continuous_snd.fst.mul ((continuous_snd.snd.pow 2).sub continuous_const))))⟩

/-- Underlying set of `pedalDomain`. -/
theorem pedalDomain_def : (pedalDomain : Set (ℝ × ℝ × ℝ)) =
    {q | q.1 * q.2.2 - q.2.1 ≠ 0 ∧ 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1) ≠ 0} := by rfl

/-- Membership criterion for `pedalDomain`. -/
@[simp, grind =] theorem mem_pedalDomain (q : ℝ × ℝ × ℝ) :
    q ∈ pedalDomain ↔
      q.1 * q.2.2 - q.2.1 ≠ 0 ∧ 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1) ≠ 0 := by rfl

/-- Open image domain in `J¹` under `pedalTransformFun`, consisting of `(X̄, Ȳ, P̄)` with `Ȳ ≠ 0`
and `X̄ P̄ - Ȳ ≠ 0`. -/
def pedalCodomain : Opens (ℝ × ℝ × ℝ) :=
  ⟨{r | r.2.1 ≠ 0 ∧ r.1 * r.2.2 - r.2.1 ≠ 0},
    (isOpen_ne.preimage continuous_snd.fst).inter
      (isOpen_ne.preimage ((continuous_fst.mul continuous_snd.snd).sub continuous_snd.fst))⟩

/-- Underlying set of `pedalCodomain`. -/
theorem pedalCodomain_def :
    (pedalCodomain : Set (ℝ × ℝ × ℝ)) = {r | r.2.1 ≠ 0 ∧ r.1 * r.2.2 - r.2.1 ≠ 0} := by rfl

/-- Membership criterion for `pedalCodomain`. -/
@[simp, grind =] theorem mem_pedalCodomain (r : ℝ × ℝ × ℝ) :
    r ∈ pedalCodomain ↔ r.2.1 ≠ 0 ∧ r.1 * r.2.2 - r.2.1 ≠ 0 := by rfl

/-- Explicit rational inverse map `𝒫⁻¹` on `pedalCodomain` recovering `(x, y, p)` from
`(X̄, Ȳ, P̄)`. -/
def pedalTransformInvFun (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((r.2.2 * (r.1 ^ 2 - r.2.1 ^ 2) - 2 * r.1 * r.2.1) / (r.1 * r.2.2 - r.2.1),
    (2 * r.1 * r.2.1 * r.2.2 + r.1 ^ 2 - r.2.1 ^ 2) / (r.1 * r.2.2 - r.2.1), -r.1 / r.2.1)

/-- Unapplied definition of `pedalTransformInvFun`. -/
theorem pedalTransformInvFun_def : pedalTransformInvFun = fun r : ℝ × ℝ × ℝ ↦
    ((r.2.2 * (r.1 ^ 2 - r.2.1 ^ 2) - 2 * r.1 * r.2.1) / (r.1 * r.2.2 - r.2.1),
      (2 * r.1 * r.2.1 * r.2.2 + r.1 ^ 2 - r.2.1 ^ 2) / (r.1 * r.2.2 - r.2.1),
      -r.1 / r.2.1) := by rfl

/-- Evaluation of `pedalTransformInvFun` at `r`. -/
theorem pedalTransformInvFun_apply (r : ℝ × ℝ × ℝ) : pedalTransformInvFun r =
    ((r.2.2 * (r.1 ^ 2 - r.2.1 ^ 2) - 2 * r.1 * r.2.1) / (r.1 * r.2.2 - r.2.1),
      (2 * r.1 * r.2.1 * r.2.2 + r.1 ^ 2 - r.2.1 ^ 2) / (r.1 * r.2.2 - r.2.1),
      -r.1 / r.2.1) := by rfl

/-- First (`x`) coordinate of `pedalTransformInvFun`. -/
@[simp, grind =] theorem pedalTransformInvFun_fst (r : ℝ × ℝ × ℝ) :
    (pedalTransformInvFun r).1 =
      (r.2.2 * (r.1 ^ 2 - r.2.1 ^ 2) - 2 * r.1 * r.2.1) / (r.1 * r.2.2 - r.2.1) := by rfl

/-- Second (`y`) coordinate of `pedalTransformInvFun`. -/
@[simp, grind =] theorem pedalTransformInvFun_snd_fst (r : ℝ × ℝ × ℝ) :
    (pedalTransformInvFun r).2.1 =
      (2 * r.1 * r.2.1 * r.2.2 + r.1 ^ 2 - r.2.1 ^ 2) / (r.1 * r.2.2 - r.2.1) := by rfl

/-- Third (`p`) coordinate of `pedalTransformInvFun`. -/
@[simp, grind =] theorem pedalTransformInvFun_snd_snd (r : ℝ × ℝ × ℝ) :
    (pedalTransformInvFun r).2.2 = -r.1 / r.2.1 := by rfl

private lemma pedalTransformFun_denom_codomain {q : ℝ × ℝ × ℝ}
    (hD : 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1) ≠ 0) :
    (pedalTransformFun q).1 * (pedalTransformFun q).2.2 - (pedalTransformFun q).2.1 =
      (q.1 * q.2.2 - q.2.1) ^ 2 / (2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1)) := by
  have hS0 : 1 + q.2.2 ^ 2 ≠ 0 := by positivity
  rw [pedalTransformFun_fst, pedalTransformFun_snd_fst, pedalTransformFun_snd_snd]
  set S : ℝ := 1 + q.2.2 ^ 2; set D : ℝ := 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1)
  have hS : S ≠ 0 := hS0; have hD' : D ≠ 0 := hD
  field_simp [hS, hD']; dsimp only [S, D]; ring

private lemma pedalTransformInvFun_xp_sub_y {r : ℝ × ℝ × ℝ}
    (hv : r.2.1 ≠ 0) (hE : r.1 * r.2.2 - r.2.1 ≠ 0) :
    (pedalTransformInvFun r).1 * (pedalTransformInvFun r).2.2 - (pedalTransformInvFun r).2.1 =
      -(r.1 ^ 2 + r.2.1 ^ 2) / r.2.1 := by
  rw [pedalTransformInvFun_fst, pedalTransformInvFun_snd_fst, pedalTransformInvFun_snd_snd]
  set E : ℝ := r.1 * r.2.2 - r.2.1; have hE' : E ≠ 0 := hE
  field_simp [hv, hE']; dsimp only [E]; ring

private lemma pedalTransformInvFun_slope_denom {r : ℝ × ℝ × ℝ}
    (hv : r.2.1 ≠ 0) (hE : r.1 * r.2.2 - r.2.1 ≠ 0) :
    2 * (pedalTransformInvFun r).1 * (pedalTransformInvFun r).2.2 +
        (pedalTransformInvFun r).2.1 * ((pedalTransformInvFun r).2.2 ^ 2 - 1) =
      (r.1 ^ 2 + r.2.1 ^ 2) ^ 2 / ((r.1 * r.2.2 - r.2.1) * r.2.1 ^ 2) := by
  rw [pedalTransformInvFun_fst, pedalTransformInvFun_snd_fst, pedalTransformInvFun_snd_snd]
  set E : ℝ := r.1 * r.2.2 - r.2.1; have hE' : E ≠ 0 := hE
  field_simp [hv, hE']; ring

/-- `pedalTransformFun` maps `pedalDomain` into `pedalCodomain`. -/
theorem pedalTransformFun_mem_pedalCodomain {q : ℝ × ℝ × ℝ} (hq : q ∈ pedalDomain) :
    pedalTransformFun q ∈ pedalCodomain := by
  obtain ⟨hY, hD⟩ := (mem_pedalDomain q).mp hq
  have hS : 1 + q.2.2 ^ 2 ≠ 0 := by positivity
  rw [mem_pedalCodomain, pedalTransformFun_denom_codomain hD, pedalTransformFun_snd_fst]
  exact ⟨div_ne_zero (neg_ne_zero.mpr hY) hS, div_ne_zero (pow_ne_zero 2 hY) hD⟩

/-- `pedalTransformInvFun` maps `pedalCodomain` into `pedalDomain`. -/
theorem pedalTransformInvFun_mem_pedalDomain {r : ℝ × ℝ × ℝ} (hr : r ∈ pedalCodomain) :
    pedalTransformInvFun r ∈ pedalDomain := by
  obtain ⟨hv, hE⟩ := (mem_pedalCodomain r).mp hr
  have huv : r.1 ^ 2 + r.2.1 ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv))
  rw [mem_pedalDomain, pedalTransformInvFun_xp_sub_y hv hE,
    pedalTransformInvFun_slope_denom hv hE]
  exact ⟨div_ne_zero (neg_ne_zero.mpr huv) hv,
    div_ne_zero (pow_ne_zero 2 huv) (mul_ne_zero hE (pow_ne_zero 2 hv))⟩

/-- `pedalTransformInvFun` is a left inverse to `pedalTransformFun` on `pedalDomain`. -/
theorem pedalTransformInvFun_pedalTransformFun {q : ℝ × ℝ × ℝ} (hq : q ∈ pedalDomain) :
    pedalTransformInvFun (pedalTransformFun q) = q := by
  obtain ⟨hY0, hD0⟩ := (mem_pedalDomain q).mp hq
  have hS0 : 1 + q.2.2 ^ 2 ≠ 0 := by positivity
  have hden := pedalTransformFun_denom_codomain hD0
  ext
  · rw [pedalTransformInvFun_fst, hden, pedalTransformFun_fst, pedalTransformFun_snd_fst,
      pedalTransformFun_snd_snd]
    set Y : ℝ := q.1 * q.2.2 - q.2.1; set S : ℝ := 1 + q.2.2 ^ 2
    set D : ℝ := 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1)
    have hY : Y ≠ 0 := hY0; have hS : S ≠ 0 := hS0; have hD : D ≠ 0 := hD0
    field_simp [hY, hS, hD]; dsimp only [Y, S, D]; ring
  · rw [pedalTransformInvFun_snd_fst, hden, pedalTransformFun_fst, pedalTransformFun_snd_fst,
      pedalTransformFun_snd_snd]
    set Y : ℝ := q.1 * q.2.2 - q.2.1; set S : ℝ := 1 + q.2.2 ^ 2
    set D : ℝ := 2 * q.1 * q.2.2 + q.2.1 * (q.2.2 ^ 2 - 1)
    have hY : Y ≠ 0 := hY0; have hS : S ≠ 0 := hS0; have hD : D ≠ 0 := hD0
    field_simp [hY, hS, hD]; dsimp only [Y, S, D]; ring
  · rw [pedalTransformInvFun_snd_snd, pedalTransformFun_fst, pedalTransformFun_snd_fst]
    set Y : ℝ := q.1 * q.2.2 - q.2.1; set S : ℝ := 1 + q.2.2 ^ 2
    have hY : Y ≠ 0 := hY0; have hS : S ≠ 0 := hS0
    field_simp [hY, hS]

/-- `pedalTransformInvFun` is a right inverse to `pedalTransformFun` on `pedalCodomain`. -/
theorem pedalTransformFun_pedalTransformInvFun {r : ℝ × ℝ × ℝ} (hr : r ∈ pedalCodomain) :
    pedalTransformFun (pedalTransformInvFun r) = r := by
  obtain ⟨hv, hE0⟩ := (mem_pedalCodomain r).mp hr
  have huv0 : r.1 ^ 2 + r.2.1 ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv))
  have h1p2 : 1 + (pedalTransformInvFun r).2.2 ^ 2 = (r.1 ^ 2 + r.2.1 ^ 2) / r.2.1 ^ 2 := by
    rw [pedalTransformInvFun_snd_snd]; field_simp [hv]; ring
  have hY := pedalTransformInvFun_xp_sub_y hv hE0
  have hD := pedalTransformInvFun_slope_denom hv hE0
  ext
  · rw [pedalTransformFun_fst, hY, h1p2, pedalTransformInvFun_snd_snd]
    set S' : ℝ := r.1 ^ 2 + r.2.1 ^ 2; have huv : S' ≠ 0 := huv0
    field_simp [hv, huv]
  · rw [pedalTransformFun_snd_fst, hY, h1p2]
    set S' : ℝ := r.1 ^ 2 + r.2.1 ^ 2; have huv : S' ≠ 0 := huv0
    field_simp [hv, huv]
  · rw [pedalTransformFun_snd_snd, hD, pedalTransformInvFun_fst, pedalTransformInvFun_snd_fst,
      pedalTransformInvFun_snd_snd]
    set E : ℝ := r.1 * r.2.2 - r.2.1; set S' : ℝ := r.1 ^ 2 + r.2.1 ^ 2
    have hE : E ≠ 0 := hE0; have huv : S' ≠ 0 := huv0
    field_simp [hv, hE, huv]; dsimp only [E, S']; ring

/-- Smoothness (`ContDiffAt ℝ ∞`) of `pedalTransformFun` at every point of `pedalDomain`. -/
theorem contDiffAt_pedalTransformFun {q : ℝ × ℝ × ℝ} (hq : q ∈ pedalDomain) :
    ContDiffAt ℝ ∞ pedalTransformFun q := by
  obtain ⟨_, hD⟩ := (mem_pedalDomain q).mp hq
  have hS : 1 + q.2.2 ^ 2 ≠ 0 := by positivity
  have hx : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ ↦ r.1) q := contDiffAt_fst
  have hy : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ ↦ r.2.1) q := contDiffAt_snd.fst
  have hp : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ ↦ r.2.2) q := contDiffAt_snd.snd
  have hY : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ ↦ r.1 * r.2.2 - r.2.1) q := (hx.mul hp).sub hy
  have h1p2 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ ↦ 1 + r.2.2 ^ 2) q :=
    contDiffAt_const.add (hp.pow 2)
  have hp2m1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ ↦ r.2.2 ^ 2 - 1) q :=
    (hp.pow 2).sub contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)) q := contDiffAt_const
  rw [pedalTransformFun_def]
  exact ((hp.mul hY).div h1p2 hS).prodMk ((hY.neg.div h1p2 hS).prodMk
    (((hx.mul hp2m1).sub ((h2.mul hp).mul hy)).div (((h2.mul hx).mul hp).add (hy.mul hp2m1)) hD))

/-- Smoothness (`ContDiffAt ℝ ∞`) of `pedalTransformInvFun` at every point of `pedalCodomain`. -/
theorem contDiffAt_pedalTransformInvFun {r : ℝ × ℝ × ℝ} (hr : r ∈ pedalCodomain) :
    ContDiffAt ℝ ∞ pedalTransformInvFun r := by
  obtain ⟨hv, hE⟩ := (mem_pedalCodomain r).mp hr
  have hu : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ s.1) r := contDiffAt_fst
  have hv_cd : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ s.2.1) r := contDiffAt_snd.fst
  have hw : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ s.2.2) r := contDiffAt_snd.snd
  have hE_cd : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ × ℝ ↦ s.1 * s.2.2 - s.2.1) r :=
    (hu.mul hw).sub hv_cd
  have h2 : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ × ℝ ↦ (2 : ℝ)) r := contDiffAt_const
  have hsq := (hu.pow 2).sub (hv_cd.pow 2)
  rw [pedalTransformInvFun_def]
  exact (((hw.mul hsq).sub ((h2.mul hu).mul hv_cd)).div hE_cd hE).prodMk
    ((((((h2.mul hu).mul hv_cd).mul hw).add (hu.pow 2)).sub (hv_cd.pow 2)).div hE_cd hE |>.prodMk
      (hu.neg.div hv_cd hv))

/-- Smoothness (`ContDiffOn ℝ ∞`) of `pedalTransformFun` on `pedalDomain`. -/
theorem contDiffOn_pedalTransformFun : ContDiffOn ℝ ∞ pedalTransformFun pedalDomain :=
  fun _ hq ↦ (contDiffAt_pedalTransformFun hq).contDiffWithinAt

/-- Smoothness (`ContDiffOn ℝ ∞`) of `pedalTransformInvFun` on `pedalCodomain`. -/
theorem contDiffOn_pedalTransformInvFun : ContDiffOn ℝ ∞ pedalTransformInvFun pedalCodomain :=
  fun _ hr ↦ (contDiffAt_pedalTransformInvFun hr).contDiffWithinAt

private def pedalTransformEquiv : pedalDomain ≃ pedalCodomain where
  toFun q := ⟨pedalTransformFun q.1, pedalTransformFun_mem_pedalCodomain q.2⟩
  invFun r := ⟨pedalTransformInvFun r.1, pedalTransformInvFun_mem_pedalDomain r.2⟩
  left_inv q := Subtype.ext (pedalTransformInvFun_pedalTransformFun q.2)
  right_inv r := Subtype.ext (pedalTransformFun_pedalTransformInvFun r.2)

/-- Smooth diffeomorphism `𝒫 : pedalDomain ≃ₘ pedalCodomain` between open subsets of `J¹`. -/
def pedalTransformDiffeo :
    pedalDomain ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ pedalCodomain where
  toEquiv := pedalTransformEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff pedalCodomain pedalTransformEquiv).mp
    fun q ↦ contMDiffAt_subtype_iff.mpr (contDiffAt_pedalTransformFun q.2).contMDiffAt
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff pedalDomain pedalTransformEquiv.symm).mp
    fun r ↦ contMDiffAt_subtype_iff.mpr (contDiffAt_pedalTransformInvFun r.2).contMDiffAt

/-- Evaluation of `pedalTransformDiffeo` as a subtype element of `pedalCodomain`. -/
theorem pedalTransformDiffeo_apply (q : pedalDomain) :
    pedalTransformDiffeo q =
      ⟨pedalTransformFun q.1, pedalTransformFun_mem_pedalCodomain q.2⟩ := by rfl

/-- Underlying `J¹` coordinates of `pedalTransformDiffeo q`. -/
@[simp, grind =] theorem pedalTransformDiffeo_coe_apply (q : pedalDomain) :
    (pedalTransformDiffeo q : ℝ × ℝ × ℝ) = pedalTransformFun q.1 := by rfl

/-- Evaluation of `pedalTransformDiffeo.symm` as a subtype element of `pedalDomain`. -/
theorem pedalTransformDiffeo_symm_apply (r : pedalCodomain) :
    pedalTransformDiffeo.symm r =
      ⟨pedalTransformInvFun r.1, pedalTransformInvFun_mem_pedalDomain r.2⟩ := by rfl

/-- Underlying `J¹` coordinates of `pedalTransformDiffeo.symm r`. -/
@[simp, grind =] theorem pedalTransformDiffeo_symm_coe_apply (r : pedalCodomain) :
    (pedalTransformDiffeo.symm r : ℝ × ℝ × ℝ) = pedalTransformInvFun r.1 := by rfl

private lemma hasFDerivAt_pedal_comp {g : ℝ → ℝ} {g' : ℝ} (q : ℝ × ℝ × ℝ)
    (hg : HasDerivAt g g' q.2.2) :
    HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ g r.2.2 * (r.1 * r.2.2 - r.2.1))
      (g q.2.2 •
        (q.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          q.2.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      (q.1 * q.2.2 - q.2.1) •
        (g' • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
  let dp := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ r.2.2) dp q := hasFDerivAt_snd.snd
  refine ((hg.hasFDerivAt.comp q hp).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [dp, ContinuousLinearMap.comp_apply, smul_eq_mul]; ring)).mul
    ((hasFDerivAt_fst.mul hp).sub hasFDerivAt_snd.fst)

private lemma hasFDerivAt_pedal_F (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ (pedalTransformFun r).1)
      ((q.2.2 / (1 + q.2.2 ^ 2)) •
        (q.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          q.2.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      (q.1 * q.2.2 - q.2.1) • (((1 - q.2.2 ^ 2) / (1 + q.2.2 ^ 2) ^ 2) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
  have hS0 : 1 + q.2.2 ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * q.2.2) q.2.2 := by
    simpa using ((hasDerivAt_id' q.2.2).pow 2).const_add (1 : ℝ)
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / (1 + u ^ 2))
      ((1 - q.2.2 ^ 2) / (1 + q.2.2 ^ 2) ^ 2) q.2.2 := by
    refine ((hasDerivAt_id' q.2.2).div hden hS0).congr_deriv ?_
    set S : ℝ := 1 + q.2.2 ^ 2; have hS : S ≠ 0 := hS0; field_simp [hS]; dsimp only [S]; ring
  rw [show (fun r : ℝ × ℝ × ℝ ↦ (pedalTransformFun r).1) =
      fun r ↦ (r.2.2 / (1 + r.2.2 ^ 2)) * (r.1 * r.2.2 - r.2.1) from
    funext fun r ↦ by rw [pedalTransformFun_fst, div_mul_eq_mul_div]]
  exact hasFDerivAt_pedal_comp q hd1

private lemma hasFDerivAt_pedal_G (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ (pedalTransformFun r).2.1)
      ((-1 / (1 + q.2.2 ^ 2)) •
        (q.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          q.2.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      (q.1 * q.2.2 - q.2.1) • (((2 * q.2.2) / (1 + q.2.2 ^ 2) ^ 2) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
  have hS0 : 1 + q.2.2 ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * q.2.2) q.2.2 := by
    simpa using ((hasDerivAt_id' q.2.2).pow 2).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun u : ℝ ↦ -1 / (1 + u ^ 2))
      ((2 * q.2.2) / (1 + q.2.2 ^ 2) ^ 2) q.2.2 := by
    refine ((hasDerivAt_const q.2.2 (-1 : ℝ)).div hden hS0).congr_deriv ?_
    set S : ℝ := 1 + q.2.2 ^ 2; have hS : S ≠ 0 := hS0; field_simp [hS]; ring
  rw [show (fun r : ℝ × ℝ × ℝ ↦ (pedalTransformFun r).2.1) =
      fun r ↦ (-1 / (1 + r.2.2 ^ 2)) * (r.1 * r.2.2 - r.2.1) from
    funext fun r ↦ by rw [pedalTransformFun_snd_fst]; ring]
  exact hasFDerivAt_pedal_comp q hd2

/-- Global verification of the contact PDE compatibility identity
`F_p (G_x + p G_y) = G_p (F_x + p F_y)` for the planar components `(F, G)` of
`pedalTransformFun`. -/
theorem pedalTransformFun_pde_compatibility (q : ℝ × ℝ × ℝ) :
    coordDerivP (fun r ↦ (pedalTransformFun r).1) q *
        (coordDerivX (fun r ↦ (pedalTransformFun r).2.1) q +
          q.2.2 * coordDerivY (fun r ↦ (pedalTransformFun r).2.1) q) =
      coordDerivP (fun r ↦ (pedalTransformFun r).2.1) q *
        (coordDerivX (fun r ↦ (pedalTransformFun r).1) q +
          q.2.2 * coordDerivY (fun r ↦ (pedalTransformFun r).1) q) := by
  simp only [coordDerivX_apply, coordDerivY_apply, coordDerivP_apply,
    (hasFDerivAt_pedal_F q).fderiv, (hasFDerivAt_pedal_G q).fderiv, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The pedal transformation `pedalTransformDiffeo` is a contactomorphism between
`(pedalDomain, dy - p dx)` and `(pedalCodomain, dȲ - P̄ dX̄)`. -/
theorem isContactomorphism_pedalTransformDiffeo :
    pedalTransformDiffeo.IsContactomorphism
      (jetContactFormOn pedalDomain) (jetContactFormOn pedalCodomain) := by
  rw [isContactomorphism_opens_iff_pde]; intro q
  obtain ⟨_, hD0⟩ := (mem_pedalDomain q.1).mp q.2
  have hS0 : 1 + q.1.2.2 ^ 2 ≠ 0 := by positivity
  let F : ℝ × ℝ × ℝ → ℝ := fun r ↦ (pedalTransformFun r).1
  let G : ℝ × ℝ × ℝ → ℝ := fun r ↦ (pedalTransformFun r).2.1
  have hF : (fun x : pedalDomain ↦ (pedalTransformDiffeo x).1.1) = fun x ↦ F x.1 := rfl
  have hG : (fun x : pedalDomain ↦ (pedalTransformDiffeo x).1.2.1) = fun x ↦ G x.1 := rfl
  rw [hF, hG, jetPartialP_comp_subtype_val, jetPartialP_comp_subtype_val,
    jetPartialX_comp_subtype_val, jetPartialY_comp_subtype_val, jetPartialX_comp_subtype_val,
    jetPartialY_comp_subtype_val, pedalTransformDiffeo_coe_apply, pedalTransformFun_snd_snd]
  dsimp only [F, G]
  simp only [coordDerivX_apply, coordDerivY_apply, coordDerivP_apply,
    (hasFDerivAt_pedal_F q.1).fderiv, (hasFDerivAt_pedal_G q.1).fderiv, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  refine ⟨?_, by ring⟩
  set S : ℝ := 1 + q.1.2.2 ^ 2; set D : ℝ := 2 * q.1.1 * q.1.2.2 + q.1.2.1 * (q.1.2.2 ^ 2 - 1)
  have hS : S ≠ 0 := hS0; have hD : D ≠ 0 := hD0
  field_simp [hS, hD]; dsimp only [S, D]; ring

/-- In contrast to `legendreTransformJ1`, the pedal transformation `pedalTransformFun` is not an
involution on `pedalDomain`: at `q = (1, 2, 0)`, both `q` and `pedalTransformFun q = (0, 2, 1/2)`
lie in `pedalDomain`, while `pedalTransformFun (pedalTransformFun q) = (-4/5, 8/5, 4/3) ≠ q`. -/
theorem pedalTransformFun_not_involutive :
    ∃ q : ℝ × ℝ × ℝ,
      q ∈ pedalDomain ∧ pedalTransformFun q ∈ pedalDomain ∧
        pedalTransformFun (pedalTransformFun q) ≠ q := by
  refine ⟨(1, 2, 0), by rw [mem_pedalDomain]; norm_num,
    by rw [mem_pedalDomain, pedalTransformFun_apply]; norm_num, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  rw [pedalTransformFun_apply, pedalTransformFun_apply] at h1; norm_num at h1

/-- Non-vacuity witness: `pedalDomain` is nonempty. -/
theorem nonempty_pedalDomain : Nonempty pedalDomain :=
  ⟨⟨(1, 2, 0), by rw [mem_pedalDomain]; norm_num⟩⟩

/-- Non-vacuity witness: `pedalCodomain` is nonempty. -/
theorem nonempty_pedalCodomain : Nonempty pedalCodomain :=
  let ⟨q⟩ := nonempty_pedalDomain; ⟨pedalTransformDiffeo q⟩

end Papers.arxiv_2512_22943

end
