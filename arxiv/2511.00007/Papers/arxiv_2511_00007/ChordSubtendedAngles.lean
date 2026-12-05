module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Alfonso Arcos Álvarez, Emilio
   González Abril, María-Jesús Vázquez-Gallo, "Pythagorean conics and homothetic triangles",
   arXiv:2511.00007 (v1), https://arxiv.org/abs/2511.00007v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00007.HyperbolaAndUnifiedChords
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Focal and Central Subtended Angles on Symmetric Conic Chords

Formalization under standard Lean axioms of the universal focal half-angle (`e ≥ 0`), elliptic
central half-angle (`0 < e < 1`), unified central conic center (`e ≠ 1`), and subtended angle
constancy across Euclidean chords with equal chord-to-sagitta ratio.

## Main declarations

* **Focal half-angle & chord subtended angle (`e ≥ 0`)**: `focalHalfAngle`, `focalHalfAngle_def`,
  `focalHalfAngle_pos`, `focalHalfAngle_lt_pi`, `cos_focalHalfAngle`, `sin_focalHalfAngle`,
  `one_add_e_mul_cos_focalHalfAngle`, `unifiedChordFocus`, `unifiedChordFocus_def`,
  `angle_chordEndpoints_unifiedChordFocus`, `cos_angle_unifiedChordFocus`,
  `angle_unifiedChordFocus_const`, `angle_circleConicCenter_const`, `angle_ellipseFocus_const`,
  `angle_parabolaFocus_const`, `angle_hyperbolaFocus_const`, `tan_focalHalfAngle_ellipse`.
* **Central half-angle & central subtended angles (`e ≠ 1`)**: `ellipseCentralHalfAngle`,
  `ellipseCentralHalfAngle_def`, `ellipseCentralHalfAngle_pos`,
  `ellipseCentralHalfAngle_lt_pi_div_two`, `tan_ellipseCentralHalfAngle`,
  `angle_ellipseCenter_half`, `centralConicCenter`, `centralConicCenter_def`,
  `centralConicCenter_zero`, `centralConicCenter_eq_ellipseCenter`,
  `centralConicCenter_eq_hyperbolaCenter`, `angle_centralConicCenter_const`,
  `angle_ellipseCenter_const`, `angle_nonfocalEllipseCenter_const`,
  `angle_nonfocalEllipseFocus_const`, `angle_hyperbolaCenter_const`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.2 (`\label{angulo}`, Fig. 4) and the polar subtended-angle interval `[-\alpha, \alpha]`
  in the proof of Theorem 2.1 (`\label{teorema}`, Fig. 8).

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

private lemma norm_sq_perp_frame {n u : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (hnu : ⟪n, u⟫_ℝ = 0) (x y : ℝ) : ‖x • n + y • u‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have horth : ⟪x • n, y • u⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hnu, mul_zero, mul_zero]
  rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hn, hu, mul_one, mul_one, sq_abs, sq_abs]
  ring

private lemma inner_perp_frame {n u : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (hnu : ⟪n, u⟫_ℝ = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • n + y₁ • u, x₂ • n + y₂ • u⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  have hun : ⟪u, n⟫_ℝ = 0 := by rw [real_inner_comm, hnu]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hu, hnu, hun]
  ring

private lemma cos_angle_perpBisector {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) (y : ℝ) :
    Real.cos (angle A (chordMidpoint A B + y • n) B) =
      ((y / dist A B) ^ 2 - 1 / 4) / ((y / dist A B) ^ 2 + 1 / 4) := by
  set P := chordMidpoint A B + y • n
  set u := chordUnitDir A B
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hu : ‖u‖ = 1 := norm_chordUnitDir hAB
  have hnu : ⟪n, u⟫_ℝ = 0 := inner_chordUnitDir_eq_zero horth
  have hAP_eq : A - P = (-y) • n + (-(dist A B / 2)) • u := by
    dsimp only [P, u]; nth_rw 1 [left_eq_chordMidpoint_sub hAB]; module
  have hBP_eq : B - P = (-y) • n + (dist A B / 2) • u := by
    dsimp only [P, u]; nth_rw 1 [right_eq_chordMidpoint_add hAB]; module
  set r : ℝ := √(y ^ 2 + (dist A B / 2) ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hAP_norm : ‖A - P‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr_nonneg).mp <| by
    rw [hAP_eq, norm_sq_perp_frame hn hu hnu, Real.sq_sqrt (by positivity)]; ring
  have hBP_norm : ‖B - P‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr_nonneg).mp <| by
    rw [hBP_eq, norm_sq_perp_frame hn hu hnu, Real.sq_sqrt (by positivity)]; ring
  have hinner : ⟪A - P, B - P⟫_ℝ = y ^ 2 - (dist A B / 2) ^ 2 := by
    rw [hAP_eq, hBP_eq, inner_perp_frame hn hu hnu]; ring
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
    hinner, hAP_norm, hBP_norm, Real.mul_self_sqrt (by positivity)]
  field_simp [hl.ne']; ring

private lemma angle_perpBisector_eq_of_ratio_eq {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {y₁ y₂ : ℝ} (h : y₁ / dist A₁ B₁ = y₂ / dist A₂ B₂) :
    angle A₁ (chordMidpoint A₁ B₁ + y₁ • n₁) B₁ =
      angle A₂ (chordMidpoint A₂ B₂ + y₂ • n₂) B₂ := by
  refine Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ?_
  rw [cos_angle_perpBisector hAB₁ hn₁ horth₁ y₁, cos_angle_perpBisector hAB₂ hn₂ horth₂ y₂, h]

/-! ### Section 1: Universal Focal Half-Angle & Chord Subtended Angle (`e ≥ 0`) -/

section FocalSubtendedAngle

/-- Universal polar half-angle `\alpha` subtended by half a chord from the focus of a symmetric
conic of eccentricity `e ≥ 0` and chord-to-sagitta ratio `k > 0`. -/
noncomputable def focalHalfAngle (e k : ℝ) : ℝ :=
  Real.arccos ((k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2))

/-- Definitional unfolding of `focalHalfAngle`. -/
theorem focalHalfAngle_def (e k : ℝ) :
    focalHalfAngle e k =
      Real.arccos ((k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2)) := rfl

private lemma focalHalfAngle_cos_arg_bounds {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    -1 < (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) ∧
      (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) < 1 := by
  have h1e : 0 < 1 + e := by linarith
  have hden : 0 < k ^ 2 + 4 * (1 + e) ^ 2 := by positivity
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> nlinarith [sq_pos_of_pos hk, sq_pos_of_pos h1e]

/-- For `e ≥ 0` and `k > 0`, `focalHalfAngle e k` is strictly positive. -/
theorem focalHalfAngle_pos {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    0 < focalHalfAngle e k :=
  Real.arccos_pos.mpr (focalHalfAngle_cos_arg_bounds he hk).2

/-- For `e ≥ 0` and `k > 0`, `focalHalfAngle e k` is strictly less than `π`. -/
theorem focalHalfAngle_lt_pi {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    focalHalfAngle e k < π :=
  Real.arccos_lt_pi.mpr (focalHalfAngle_cos_arg_bounds he hk).1

/-- Cosine of `focalHalfAngle e k` for `e ≥ 0` and `k > 0`. -/
theorem cos_focalHalfAngle {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    Real.cos (focalHalfAngle e k) =
      (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) := by
  obtain ⟨hgt, hlt⟩ := focalHalfAngle_cos_arg_bounds he hk
  rw [focalHalfAngle_def, Real.cos_arccos hgt.le hlt.le]

/-- Sine of `focalHalfAngle e k` for `e ≥ 0` and `k > 0`. -/
theorem sin_focalHalfAngle {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    Real.sin (focalHalfAngle e k) = 4 * k * (1 + e) / (k ^ 2 + 4 * (1 + e) ^ 2) := by
  have h1e : 0 < 1 + e := by linarith
  have hden : k ^ 2 + 4 * (1 + e) ^ 2 ≠ 0 := by positivity
  have hrhs_nonneg : 0 ≤ 4 * k * (1 + e) / (k ^ 2 + 4 * (1 + e) ^ 2) := by positivity
  rw [focalHalfAngle_def, Real.sin_arccos,
    show 1 - ((k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2)) ^ 2 =
        (4 * k * (1 + e) / (k ^ 2 + 4 * (1 + e) ^ 2)) ^ 2 by field_simp [hden]; ring,
    Real.sqrt_sq hrhs_nonneg]

/-- Polar denominator identity `1 + e * cos (focalHalfAngle e k)` for `e ≥ 0` and `k > 0`. -/
theorem one_add_e_mul_cos_focalHalfAngle {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    1 + e * Real.cos (focalHalfAngle e k) =
      (1 + e) * (k ^ 2 + 4 * (1 - e ^ 2)) / (k ^ 2 + 4 * (1 + e) ^ 2) := by
  have h1e : 0 < 1 + e := by linarith
  have hden : k ^ 2 + 4 * (1 + e) ^ 2 ≠ 0 := by positivity
  rw [cos_focalHalfAngle he hk]; field_simp [hden]; ring

/-- Unified focus (or circle center at `e = 0`) of the symmetric conic on `[A, B]` with
eccentricity `e ≥ 0` and sagitta `f` along unit normal `n`. -/
noncomputable def unifiedChordFocus (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n

/-- Definitional unfolding of `unifiedChordFocus`. -/
theorem unifiedChordFocus_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    unifiedChordFocus A B n e f =
      chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n := rfl

private lemma angle_endpoint_unifiedChordFocus {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he : 0 ≤ e) (hf : 0 < f)
    (s : ℝ) (hs : s = dist A B / 2 ∨ s = -(dist A B / 2)) :
    InnerProductGeometry.angle
      ((- (dist A B * focalSymmetricFocusOffset e (dist A B / f))) • n + s • chordUnitDir A B)
      n = focalHalfAngle e (dist A B / f) := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  have h1e : 0 < 1 + e := by linarith
  have hu : ‖chordUnitDir A B‖ = 1 := norm_chordUnitDir hAB
  have hnu : ⟪n, chordUnitDir A B⟫_ℝ = 0 := inner_chordUnitDir_eq_zero horth
  set k : ℝ := dist A B / f
  set c : ℝ := dist A B * focalSymmetricFocusOffset e k
  set r : ℝ := f * (k ^ 2 + 4 * (1 + e) ^ 2) / (8 * (1 + e))
  have hr_pos : 0 < r := by positivity
  have hs_sq : s ^ 2 = (dist A B / 2) ^ 2 := by rcases hs with rfl | rfl <;> ring
  have hdist_eq : dist A B = f * k := by dsimp only [k]; field_simp [hf.ne']
  have hc_eq : c = f * (4 * (1 + e) ^ 2 - k ^ 2) / (8 * (1 + e)) := by
    dsimp only [c]; rw [focalSymmetricFocusOffset_def, hdist_eq]; field_simp [hf.ne', h1e.ne']; ring
  have hnorm_v : ‖(-c) • n + s • chordUnitDir A B‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
      rw [norm_sq_perp_frame hn hu hnu, neg_sq, hs_sq, hc_eq, hdist_eq]
      dsimp only [r]; field_simp [h1e.ne']; ring
  have hinner_v : ⟪(-c) • n + s • chordUnitDir A B, n⟫_ℝ = -c := by
    have h := inner_perp_frame hn hu hnu (-c) s 1 0
    simpa using h
  have hden : k ^ 2 + 4 * (1 + e) ^ 2 ≠ 0 := by positivity
  rw [InnerProductGeometry.angle, hinner_v, hnorm_v, hn, mul_one, hc_eq,
    show -(f * (4 * (1 + e) ^ 2 - k ^ 2) / (8 * (1 + e))) / r =
      (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) by
      dsimp only [r]; field_simp [hf.ne', h1e.ne', hden]; ring,
    ← focalHalfAngle_def]

/-- Half-angle identity: both `B` and `A` form angle `focalHalfAngle e (dist A B / f)` with the
symmetry axis ray from `unifiedChordFocus A B n e f` along `n`. -/
theorem angle_chordEndpoints_unifiedChordFocus {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he : 0 ≤ e) (hf : 0 < f) :
    angle B (unifiedChordFocus A B n e f) (unifiedChordFocus A B n e f + n) =
        focalHalfAngle e (dist A B / f) ∧
      angle A (unifiedChordFocus A B n e f) (unifiedChordFocus A B n e f + n) =
        focalHalfAngle e (dist A B / f) := by
  set F := unifiedChordFocus A B n e f
  set c := dist A B * focalSymmetricFocusOffset e (dist A B / f)
  have hFn : (F + n) -ᵥ F = n := by rw [vsub_eq_sub]; module
  have hBF : B -ᵥ F = (-c) • n + (dist A B / 2) • chordUnitDir A B := by
    rw [vsub_eq_sub]; dsimp only [F, c]
    rw [unifiedChordFocus_def]; nth_rw 1 [right_eq_chordMidpoint_add hAB]; module
  have hAF : A -ᵥ F = (-c) • n + (-(dist A B / 2)) • chordUnitDir A B := by
    rw [vsub_eq_sub]; dsimp only [F, c]
    rw [unifiedChordFocus_def]; nth_rw 1 [left_eq_chordMidpoint_sub hAB]; module
  refine ⟨?_, ?_⟩
  · rw [EuclideanGeometry.angle, hBF, hFn]
    exact angle_endpoint_unifiedChordFocus hAB hn horth he hf _ (Or.inl rfl)
  · rw [EuclideanGeometry.angle, hAF, hFn]
    exact angle_endpoint_unifiedChordFocus hAB hn horth he hf _ (Or.inr rfl)

/-- Double-angle cosine identity for the full chord angle subtended at `unifiedChordFocus`. -/
theorem cos_angle_unifiedChordFocus {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he : 0 ≤ e) (hf : 0 < f) :
    Real.cos (angle A (unifiedChordFocus A B n e f) B) =
      2 * Real.cos (focalHalfAngle e (dist A B / f)) ^ 2 - 1 := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  have h1e : 0 < 1 + e := by linarith
  have hden : (dist A B / f) ^ 2 + 4 * (1 + e) ^ 2 ≠ 0 := by positivity
  rw [unifiedChordFocus_def, cos_angle_perpBisector hAB hn horth, cos_focalHalfAngle he hk,
    focalSymmetricFocusOffset_def, mul_div_cancel_left₀ _ hl.ne']
  field_simp [h1e.ne', hk.ne', hden]; ring

/-- Constancy of the focal subtended angle across any two chords with equal chord-to-sagitta
ratio `dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂`. -/
theorem angle_unifiedChordFocus_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he : 0 ≤ e) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (unifiedChordFocus A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (unifiedChordFocus A₂ B₂ n₂ e f₂) B₂ := by
  refine Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ?_
  rw [cos_angle_unifiedChordFocus hAB₁ hn₁ horth₁ he hf₁,
    cos_angle_unifiedChordFocus hAB₂ hn₂ horth₂ he hf₂, hratio]

/-- Central subtended angle constancy for symmetric circles (`e = 0`). -/
theorem angle_circleConicCenter_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (circleConicCenter A₁ B₁ n₁ f₁) B₁ =
      angle A₂ (circleConicCenter A₂ B₂ n₂ f₂) B₂ := by
  rw [circleConicCenter_eq_unified hAB₁ hf₁.ne', circleConicCenter_eq_unified hAB₂ hf₂.ne']
  exact angle_unifiedChordFocus_const hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂ le_rfl hf₁ hf₂ hratio

/-- Focal subtended angle constancy for symmetric focal-axis ellipses (`0 < e < 1`). -/
theorem angle_ellipseFocus_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (ellipseFocus A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (ellipseFocus A₂ B₂ n₂ e f₂) B₂ := by
  rw [ellipseFocus_eq_unified hAB₁ he1.ne (by linarith) hf₁.ne',
    ellipseFocus_eq_unified hAB₂ he1.ne (by linarith) hf₂.ne']
  exact angle_unifiedChordFocus_const hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂ he0.le hf₁ hf₂ hratio

/-- Focal subtended angle constancy for symmetric parabolas (`e = 1`). -/
theorem angle_parabolaFocus_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (parabolaFocus A₁ B₁ n₁ f₁) B₁ =
      angle A₂ (parabolaFocus A₂ B₂ n₂ f₂) B₂ := by
  rw [parabolaFocus_eq_unified hAB₁ hf₁.ne', parabolaFocus_eq_unified hAB₂ hf₂.ne']
  exact angle_unifiedChordFocus_const hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂ zero_le_one hf₁ hf₂ hratio

/-- Focal subtended angle constancy for symmetric hyperbolas (`e > 1`). -/
theorem angle_hyperbolaFocus_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he1 : 1 < e) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (hyperbolaFocus A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (hyperbolaFocus A₂ B₂ n₂ e f₂) B₂ := by
  rw [hyperbolaFocus_eq_unified hAB₁ he1.ne' (by linarith) hf₁.ne',
    hyperbolaFocus_eq_unified hAB₂ he1.ne' (by linarith) hf₂.ne']
  exact angle_unifiedChordFocus_const hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂
    (zero_le_one.trans he1.le) hf₁ hf₂ hratio

/-- Focal half-angle tangent formula for symmetric focal-axis ellipses: for `0 < l`,
`0 < e < 1`, `0 < f`, and `l / f ≠ 2 * (1 + e)`,
`tan (focalHalfAngle e (l / f)) = (l / 2) / (m - e * a)`. -/
theorem tan_focalHalfAngle_ellipse {l e f : ℝ} (hl : 0 < l) (he0 : 0 < e) (he1 : e < 1)
    (hf : 0 < f) (hmk : l / f ≠ 2 * (1 + e)) :
    Real.tan (focalHalfAngle e (l / f)) =
      (l / 2) / (ellipseChordOffset l e (l / f) - e * ellipseMajorAxis l e (l / f)) := by
  set k : ℝ := l / f
  have hk : 0 < k := div_pos hl hf
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have h1pe : 0 < 1 + e := by linarith
  have h1me : 1 - e ≠ 0 := by linarith
  have hden : k ^ 2 - 4 * (1 + e) ^ 2 ≠ 0 := by
    have hdiff : k - 2 * (1 + e) ≠ 0 := sub_ne_zero.mpr hmk
    have hsum : k + 2 * (1 + e) ≠ 0 := by positivity
    convert mul_ne_zero hdiff hsum using 1
    ring
  have hsub : ellipseChordOffset l e k - e * ellipseMajorAxis l e k =
      l * (k ^ 2 - 4 * (1 + e) ^ 2) / (8 * k * (1 + e)) := by
    rw [ellipseChordOffset_def, ellipseMajorAxis_def]
    field_simp [hk.ne', h1e.ne', h1pe.ne', h1me]
    ring
  rw [Real.tan_eq_sin_div_cos, sin_focalHalfAngle he0.le hk, cos_focalHalfAngle he0.le hk, hsub]
  field_simp [hl.ne', hk.ne', h1pe.ne', hden]
  ring

end FocalSubtendedAngle

/-! ### Section 2: Central Half-Angle & Central Subtended Angles (`e ≠ 1`) -/

section CentralSubtendedAngle

/-- Central half-angle `\alpha` subtended by half a chord from the center of a focal-axis
symmetric ellipse of eccentricity `0 < e < 1` and chord-to-sagitta ratio `k`. -/
noncomputable def ellipseCentralHalfAngle (e k : ℝ) : ℝ :=
  Real.arctan (4 * k * (1 - e ^ 2) / (k ^ 2 - 4 * (1 - e ^ 2)))

/-- Definitional unfolding of `ellipseCentralHalfAngle`. -/
theorem ellipseCentralHalfAngle_def (e k : ℝ) :
    ellipseCentralHalfAngle e k =
      Real.arctan (4 * k * (1 - e ^ 2) / (k ^ 2 - 4 * (1 - e ^ 2))) := rfl

private lemma ellipseCentralHalfAngle_arg_pos {e k : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hk : 2 * Real.sqrt (1 - e ^ 2) < k) :
    0 < 4 * k * (1 - e ^ 2) / (k ^ 2 - 4 * (1 - e ^ 2)) := by
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have hk_pos : 0 < k := lt_of_le_of_lt (by positivity) hk
  have hsq : 4 * (1 - e ^ 2) < k ^ 2 := by
    have hlt := (sq_lt_sq₀ (by positivity) hk_pos.le).mpr hk
    rw [mul_pow, Real.sq_sqrt h1e.le] at hlt; linarith
  have hden : 0 < k ^ 2 - 4 * (1 - e ^ 2) := sub_pos.mpr hsq
  positivity

/-- For `0 < e < 1` and `2 * √(1 - e ^ 2) < k`, `ellipseCentralHalfAngle e k` is strictly
positive. -/
theorem ellipseCentralHalfAngle_pos {e k : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hk : 2 * Real.sqrt (1 - e ^ 2) < k) : 0 < ellipseCentralHalfAngle e k :=
  Real.arctan_pos.mpr (ellipseCentralHalfAngle_arg_pos he0 he1 hk)

/-- `ellipseCentralHalfAngle e k` is strictly less than `π / 2`. -/
theorem ellipseCentralHalfAngle_lt_pi_div_two (e k : ℝ) :
    ellipseCentralHalfAngle e k < π / 2 :=
  Real.arctan_lt_pi_div_two _

/-- Tangent formula `tan (ellipseCentralHalfAngle e k) = (dist A B / 2) / ellipseChordOffset`
for `A ≠ B`, `0 < e < 1`, and `2 * √(1 - e ^ 2) < k`. -/
theorem tan_ellipseCentralHalfAngle {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {e k : ℝ}
    (he0 : 0 < e) (he1 : e < 1) (hk : 2 * Real.sqrt (1 - e ^ 2) < k) :
    Real.tan (ellipseCentralHalfAngle e k) =
      (dist A B / 2) / ellipseChordOffset (dist A B) e k := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have hk_pos : 0 < k := lt_of_le_of_lt (by positivity) hk
  have hden : k ^ 2 - 4 * (1 - e ^ 2) ≠ 0 := by
    have hlt := (sq_lt_sq₀ (by positivity) hk_pos.le).mpr hk
    rw [mul_pow, Real.sq_sqrt h1e.le] at hlt; linarith
  rw [ellipseCentralHalfAngle_def, Real.tan_arctan, ellipseChordOffset_def]
  field_simp [hl.ne', hk_pos.ne', h1e.ne', hden]; ring

/-- Half-angle identity at the center of the focal-axis symmetric ellipse:
`angle B (ellipseCenter A B n e f) (sagittaPoint A B n f)` equals
`ellipseCentralHalfAngle e (dist A B / f)`. -/
theorem angle_ellipseCenter_half {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f)
    (hk : 2 * Real.sqrt (1 - e ^ 2) < dist A B / f) :
    angle B (ellipseCenter A B n e f) (sagittaPoint A B n f) =
      ellipseCentralHalfAngle e (dist A B / f) := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hu : ‖chordUnitDir A B‖ = 1 := norm_chordUnitDir hAB
  have hnu : ⟪n, chordUnitDir A B⟫_ℝ = 0 := inner_chordUnitDir_eq_zero horth
  obtain ⟨ha_pos, _, hm_pos, ha_eq, _⟩ := ellipseConic_mem hAB hn horth he0 he1 hf hk
  set k : ℝ := dist A B / f
  set m : ℝ := ellipseChordOffset (dist A B) e k
  set a : ℝ := ellipseMajorAxis (dist A B) e k
  set C := ellipseCenter A B n e f
  set S := sagittaPoint A B n f
  set t : ℝ := 4 * k * (1 - e ^ 2) / (k ^ 2 - 4 * (1 - e ^ 2))
  have ht_eq : (dist A B / 2) / m = t := by
    have htan := tan_ellipseCentralHalfAngle hAB he0 he1 hk
    rw [ellipseCentralHalfAngle_def, Real.tan_arctan] at htan
    exact htan.symm
  have hSC : S - C = a • n := by
    dsimp only [C, S, a]; rw [ellipseCenter_def]; module
  have hBC : B - C = m • n + (dist A B / 2) • chordUnitDir A B := by
    dsimp only [C, m, k]
    rw [ellipseCenter_def, sagittaPoint_def,
      show ellipseMajorAxis (dist A B) e (dist A B / f) = m + f from ha_eq]
    nth_rw 1 [right_eq_chordMidpoint_add hAB]; module
  have hSC_norm : ‖S - C‖ = a := by
    rw [hSC, norm_smul, Real.norm_of_nonneg ha_pos.le, hn, mul_one]
  have hBC_norm : ‖B - C‖ = m * √(1 + t ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hBC, norm_sq_perp_frame hn hu hnu, mul_pow, Real.sq_sqrt (by positivity), ← ht_eq]
    field_simp [hm_pos.ne']
  have hinner : ⟪B - C, S - C⟫_ℝ = m * a := by
    rw [hBC, hSC]
    have h := inner_perp_frame hn hu hnu m (dist A B / 2) a 0
    simpa using h
  have hcos : Real.cos (angle B C S) = Real.cos (ellipseCentralHalfAngle e k) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
      hinner, hBC_norm, hSC_norm, ellipseCentralHalfAngle_def, Real.cos_arctan]
    have hsq_pos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    change m * a / (m * √(1 + t ^ 2) * a) = 1 / √(1 + t ^ 2)
    field_simp [hm_pos.ne', ha_pos.ne', hsq_pos.ne']
  have hα_pos : 0 < ellipseCentralHalfAngle e k := ellipseCentralHalfAngle_pos he0 he1 hk
  have hα_lt : ellipseCentralHalfAngle e k < π :=
    (ellipseCentralHalfAngle_lt_pi_div_two e k).trans (by linarith [Real.pi_pos])
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hα_pos.le, hα_lt.le⟩ hcos

/-- Unified center of a symmetric central conic (`e ≠ 1`) on `[A, B]` with sagitta `f` along
unit normal `n`, specializing to `circleConicCenter` at `e = 0`, `ellipseCenter` for `0 < e < 1`,
and `hyperbolaCenter` for `e > 1`. -/
noncomputable def centralConicCenter (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sagittaPoint A B n f - ellipseMajorAxis (dist A B) e (dist A B / f) • n

/-- Definitional unfolding of `centralConicCenter`. -/
theorem centralConicCenter_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    centralConicCenter A B n e f =
      sagittaPoint A B n f - ellipseMajorAxis (dist A B) e (dist A B / f) • n := rfl

/-- At `e = 0`, `centralConicCenter A B n 0 f` equals `circleConicCenter A B n f`. -/
@[simp, grind =]
theorem centralConicCenter_zero (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    centralConicCenter A B n 0 f = circleConicCenter A B n f := by
  rw [centralConicCenter_def, circleConicCenter_def, ellipseMajorAxis_def, circleConicRadius_def]
  congr 1; congr 1; ring

/-- `centralConicCenter A B n e f` equals `ellipseCenter A B n e f`. -/
theorem centralConicCenter_eq_ellipseCenter (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    centralConicCenter A B n e f = ellipseCenter A B n e f := rfl

/-- `centralConicCenter A B n e f` equals `hyperbolaCenter A B n e f`. -/
theorem centralConicCenter_eq_hyperbolaCenter (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    centralConicCenter A B n e f = hyperbolaCenter A B n e f := by
  rw [centralConicCenter_def, hyperbolaCenter_def, ellipseMajorAxis_def, hyperbolaTransAxis_def,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [← neg_div, ← neg_div_neg_eq]
  ring_nf

/-- Constancy of the central subtended angle for any central conic (`e ≥ 0`, `e ≠ 1`) across
chords with equal chord-to-sagitta ratio. -/
theorem angle_centralConicCenter_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he0 : 0 ≤ e) (he1 : e ≠ 1) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (centralConicCenter A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (centralConicCenter A₂ B₂ n₂ e f₂) B₂ := by
  have hl₁ := (dist_pos.mpr hAB₁).ne'; have hl₂ := (dist_pos.mpr hAB₂).ne'
  have h1e : 1 - e ^ 2 ≠ 0 := fun h ↦ by
    rcases mul_eq_zero.mp (show (1 - e) * (1 + e) = 0 by linarith) with ha | hb <;>
      [exact he1 (by linarith); linarith]
  rw [centralConicCenter_def, sagittaPoint_def, add_sub_assoc, ← sub_smul,
    centralConicCenter_def, sagittaPoint_def, add_sub_assoc, ← sub_smul]
  refine angle_perpBisector_eq_of_ratio_eq hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂ ?_
  rw [ellipseMajorAxis_def, ellipseMajorAxis_def]
  have h₁ : (f₁ - dist A₁ B₁ * ((dist A₁ B₁ / f₁) ^ 2 + 4 * (1 - e ^ 2)) /
      (8 * (dist A₁ B₁ / f₁) * (1 - e ^ 2))) / dist A₁ B₁ =
      1 / (dist A₁ B₁ / f₁) - ((dist A₁ B₁ / f₁) ^ 2 + 4 * (1 - e ^ 2)) /
      (8 * (dist A₁ B₁ / f₁) * (1 - e ^ 2)) := by field_simp [hl₁, hf₁.ne', h1e]
  have h₂ : (f₂ - dist A₂ B₂ * ((dist A₂ B₂ / f₂) ^ 2 + 4 * (1 - e ^ 2)) /
      (8 * (dist A₂ B₂ / f₂) * (1 - e ^ 2))) / dist A₂ B₂ =
      1 / (dist A₂ B₂ / f₂) - ((dist A₂ B₂ / f₂) ^ 2 + 4 * (1 - e ^ 2)) /
      (8 * (dist A₂ B₂ / f₂) * (1 - e ^ 2)) := by field_simp [hl₂, hf₂.ne', h1e]
  rw [h₁, h₂, hratio]

/-- Constancy of the central subtended angle for symmetric focal-axis ellipses (`0 < e < 1`)
across chords with equal chord-to-sagitta ratio. -/
theorem angle_ellipseCenter_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (ellipseCenter A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (ellipseCenter A₂ B₂ n₂ e f₂) B₂ :=
  angle_centralConicCenter_const hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂ he0.le he1.ne hf₁ hf₂ hratio

/-- Constancy of the central subtended angle for symmetric non-focal-axis ellipses (`0 < e < 1`)
across chords with equal chord-to-sagitta ratio. -/
theorem angle_nonfocalEllipseCenter_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (nonfocalEllipseCenter A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (nonfocalEllipseCenter A₂ B₂ n₂ e f₂) B₂ := by
  have hl₁ := (dist_pos.mpr hAB₁).ne'; have hl₂ := (dist_pos.mpr hAB₂).ne'
  rw [nonfocalEllipseCenter_def, sagittaPoint_def, add_sub_assoc, ← sub_smul,
    nonfocalEllipseCenter_def, sagittaPoint_def, add_sub_assoc, ← sub_smul]
  refine angle_perpBisector_eq_of_ratio_eq hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂ ?_
  rw [nonfocalEllipseMinorAxis_def, nonfocalEllipseMinorAxis_def]
  have h₁ :
      (f₁ - dist A₁ B₁ * (dist A₁ B₁ / f₁ * (1 - e ^ 2) / 8 + 1 / (2 * (dist A₁ B₁ / f₁)))) /
        dist A₁ B₁ = 1 / (dist A₁ B₁ / f₁) -
      (dist A₁ B₁ / f₁ * (1 - e ^ 2) / 8 + 1 / (2 * (dist A₁ B₁ / f₁))) := by
    field_simp [hl₁, hf₁.ne']
  have h₂ :
      (f₂ - dist A₂ B₂ * (dist A₂ B₂ / f₂ * (1 - e ^ 2) / 8 + 1 / (2 * (dist A₂ B₂ / f₂)))) /
        dist A₂ B₂ = 1 / (dist A₂ B₂ / f₂) -
      (dist A₂ B₂ / f₂ * (1 - e ^ 2) / 8 + 1 / (2 * (dist A₂ B₂ / f₂))) := by
    field_simp [hl₂, hf₂.ne']
  rw [h₁, h₂, hratio]

private lemma cos_angle_nonfocalEllipseFocus {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hf : 0 < f) :
    let s := √(1 - e ^ 2)
    let R := (dist A B / f) * s / 8 + 1 / (2 * (dist A B / f) * s)
    Real.cos (angle A (nonfocalEllipseFocus A B n e f) B) =
      (R ^ 2 + e ^ 2 / 4 - 1 / 2) / (R ^ 2 - e ^ 2 / 4) := by
  intro s R
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1e
  have hs_sq : s ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1e.le
  have hR_ge : 1 / 2 ≤ R := by
    have hdiff : R - 1 / 2 = ((dist A B / f) * s - 2) ^ 2 / (8 * (dist A B / f) * s) := by
      dsimp only [R]; field_simp [hk.ne', hs_pos.ne']; ring
    have hnonneg : 0 ≤ ((dist A B / f) * s - 2) ^ 2 / (8 * (dist A B / f) * s) := by positivity
    linarith
  have hRm : 0 < R - e / 2 := by linarith
  have hRp : 0 < R + e / 2 := by linarith
  set u := chordUnitDir A B
  have hu : ‖u‖ = 1 := norm_chordUnitDir hAB
  have hnu : ⟪n, u⟫_ℝ = 0 := inner_chordUnitDir_eq_zero horth
  set b := nonfocalEllipseMinorAxis (dist A B) e (dist A B / f)
  set F := nonfocalEllipseFocus A B n e f
  have hb_eq : b = dist A B * s * R := by
    dsimp only [b, R]; rw [nonfocalEllipseMinorAxis_def, ← hs_sq]
    field_simp [hk.ne', hs_pos.ne']
  have hc_eq : e * nonfocalEllipseMajorAxis (dist A B) e (dist A B / f) = dist A B * e * R := by
    rw [nonfocalEllipseMajorAxis_def]
    change e * (b / s) = dist A B * e * R
    rw [hb_eq]; field_simp [hs_pos.ne']
  have hAF : A - F = (dist A B * s * R - f) • n + (-(dist A B / 2) - dist A B * e * R) • u := by
    dsimp only [F, u]; rw [nonfocalEllipseFocus_def, nonfocalEllipseCenter_def, sagittaPoint_def,
      hc_eq, ← hb_eq]; nth_rw 1 [left_eq_chordMidpoint_sub hAB]; module
  have hBF : B - F = (dist A B * s * R - f) • n + (dist A B / 2 - dist A B * e * R) • u := by
    dsimp only [F, u]; rw [nonfocalEllipseFocus_def, nonfocalEllipseCenter_def, sagittaPoint_def,
      hc_eq, ← hb_eq]; nth_rw 1 [right_eq_chordMidpoint_add hAB]; module
  have hs4 : s ^ 4 = (1 - e ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
  have hs6 : s ^ 6 = (1 - e ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs_sq]
  have hAF_norm : ‖A - F‖ = dist A B * (R + e / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [hAF, norm_sq_perp_frame hn hu hnu]
      dsimp only [R]; field_simp [hl.ne', hf.ne', hs_pos.ne']
      ring_nf; rw [hs6, hs4, hs_sq]; ring
  have hBF_norm : ‖B - F‖ = dist A B * (R - e / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [hBF, norm_sq_perp_frame hn hu hnu]
      dsimp only [R]; field_simp [hl.ne', hf.ne', hs_pos.ne']
      ring_nf; rw [hs6, hs4, hs_sq]; ring
  have hinner : ⟪A - F, B - F⟫_ℝ = dist A B ^ 2 * (R ^ 2 + e ^ 2 / 4 - 1 / 2) := by
    rw [hAF, hBF, inner_perp_frame hn hu hnu]
    dsimp only [R]; field_simp [hl.ne', hf.ne', hs_pos.ne']
    ring_nf; rw [hs6, hs4, hs_sq]; ring
  have hRm2 : R * 2 - e ≠ 0 := by linarith
  have hR24 : R ^ 2 * 4 - e ^ 2 ≠ 0 := by nlinarith
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
    hinner, hAF_norm, hBF_norm]
  field_simp [hl.ne', hRp.ne', hRm.ne', hRm2, hR24]; ring

/-- Constancy of the focal subtended angle for symmetric non-focal-axis ellipses (`0 < e < 1`)
across chords with equal chord-to-sagitta ratio. -/
theorem angle_nonfocalEllipseFocus_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (nonfocalEllipseFocus A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (nonfocalEllipseFocus A₂ B₂ n₂ e f₂) B₂ := by
  refine Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ?_
  rw [cos_angle_nonfocalEllipseFocus hAB₁ hn₁ horth₁ he0 he1 hf₁,
    cos_angle_nonfocalEllipseFocus hAB₂ hn₂ horth₂ he0 he1 hf₂, hratio]

/-- Constancy of the central subtended angle for symmetric hyperbolas (`e > 1`) across chords
with equal chord-to-sagitta ratio. -/
theorem angle_hyperbolaCenter_const {A₁ B₁ n₁ A₂ B₂ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB₁ : A₁ ≠ B₁) (hn₁ : ‖n₁‖ = 1) (horth₁ : ⟪n₁, B₁ - A₁⟫_ℝ = 0)
    (hAB₂ : A₂ ≠ B₂) (hn₂ : ‖n₂‖ = 1) (horth₂ : ⟪n₂, B₂ - A₂⟫_ℝ = 0)
    {e f₁ f₂ : ℝ} (he1 : 1 < e) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hratio : dist A₁ B₁ / f₁ = dist A₂ B₂ / f₂) :
    angle A₁ (hyperbolaCenter A₁ B₁ n₁ e f₁) B₁ =
      angle A₂ (hyperbolaCenter A₂ B₂ n₂ e f₂) B₂ := by
  rw [← centralConicCenter_eq_hyperbolaCenter, ← centralConicCenter_eq_hyperbolaCenter]
  exact angle_centralConicCenter_const hAB₁ hn₁ horth₁ hAB₂ hn₂ horth₂
    (zero_le_one.trans he1.le) he1.ne' hf₁ hf₂ hratio

end CentralSubtendedAngle

end Papers.arxiv_2511_00007
