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

public import Papers.arxiv_2511_00007.ChordSubtendedAngles
public import Papers.arxiv_2511_00007.HyperbolaAndUnifiedChords

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Focus-Centered Polar Conic Parameterization and Arc-Length Proportionality

Formalization under standard Lean axioms of the constant focus-subtended half-angle
`polarSpanHalfAngle`, endpoint incidence of the focus-centered polar conic and circular curves
on a symmetric chord `[A, B]`, and exact Euclidean arc-length proportionality `c = l * g(e, l / f)`
across all eccentricities `e ≥ 0`.

## Main declarations

* **Polar span half-angle & conic parameterization**: `polarSpanHalfAngle`,
  `polarSpanHalfAngle_def`, `polarSpanHalfAngle_eq_focalHalfAngle`, `polarSpanHalfAngle_pos`,
  `polarSpanHalfAngle_lt_pi`, `cos_polarSpanHalfAngle`, `sin_polarSpanHalfAngle`,
  `one_add_e_mul_cos_polarSpanHalfAngle_pos`, `polarConicCurve_chord_neg_halfAngle`,
  `polarConicCurve_chord_zero`, `polarConicCurve_chord_pos_halfAngle`, `polarConicCurve_chord_mem`,
  `polarConicCurve_chord_mem_ellipse`, `polarConicCurve_chord_mem_parabola`,
  `polarConicCurve_chord_mem_hyperbola`, `polarConicCurve_chord_injOn`,
  `polarCircleCurve_chord_neg_halfAngle`, `polarCircleCurve_chord_zero`,
  `polarCircleCurve_chord_pos_halfAngle`, `polarCircleCurve_chord_mem`,
  `polarCircleCurve_chord_injOn`.
* **Conic arc length & proportionality**: `chordConicArcLength`, `chordConicArcLength_def`,
  `chordConicArcLength_zero`, `chordConicArcLength_of_ne_zero`, `conicArcScaleFactor`,
  `conicArcScaleFactor_def`, `conicArcScaleFactor_zero`, `conicArcScaleFactor_of_ne_zero`,
  `chordConicArcLength_eq_mul`, `conicArcScaleFactor_pos`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.2 (`\label{angulo}`, constant focus-subtended half-angle `polarSpanHalfAngle`) and
  Theorem 2.1 (`\label{teorema}`, lines 257–294, Fig. 8, polar parameterization and
  arc-length proportionality `c = l * g(e, k)`).

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Set
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

/-! ### Section 1: Polar Span Half-Angle and Focus-Centered Chord Parameterization -/

section PolarSpanAndEndpoints

/-- Half-angle `β` subtended at the focus by a symmetric conic arc of eccentricity `e` and
chord-to-sagitta ratio `k = l / f`. -/
noncomputable def polarSpanHalfAngle (e k : ℝ) : ℝ :=
  Real.arccos ((k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2))

/-- Definitional unfolding of `polarSpanHalfAngle`. -/
theorem polarSpanHalfAngle_def (e k : ℝ) :
    polarSpanHalfAngle e k =
      Real.arccos ((k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2)) := rfl

/-- Exact equality between `polarSpanHalfAngle` (Theorem 2.1) and `focalHalfAngle`
(Lemma 2.2). -/
theorem polarSpanHalfAngle_eq_focalHalfAngle (e k : ℝ) :
    polarSpanHalfAngle e k = focalHalfAngle e k := rfl

private lemma polarCos_bounds {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    -1 < (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) ∧
      (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) < 1 := by
  have hden : 0 < k ^ 2 + 4 * (1 + e) ^ 2 := by positivity
  exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith), (div_lt_one hden).mpr (by nlinarith)⟩

/-- For `0 ≤ e` and `0 < k`, `polarSpanHalfAngle e k` is strictly positive. -/
theorem polarSpanHalfAngle_pos {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    0 < polarSpanHalfAngle e k :=
  Real.arccos_pos.mpr (polarCos_bounds he hk).2

/-- For `0 ≤ e` and `0 < k`, `polarSpanHalfAngle e k` is strictly less than `π`. -/
theorem polarSpanHalfAngle_lt_pi {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    polarSpanHalfAngle e k < π :=
  Real.arccos_lt_pi.mpr (polarCos_bounds he hk).1

/-- Cosine of `polarSpanHalfAngle e k` for `0 ≤ e` and `0 < k`. -/
theorem cos_polarSpanHalfAngle {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    Real.cos (polarSpanHalfAngle e k) =
      (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) :=
  Real.cos_arccos (polarCos_bounds he hk).1.le (polarCos_bounds he hk).2.le

/-- Sine of `polarSpanHalfAngle e k` for `0 ≤ e` and `0 < k`. -/
theorem sin_polarSpanHalfAngle {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k) :
    Real.sin (polarSpanHalfAngle e k) = 4 * k * (1 + e) / (k ^ 2 + 4 * (1 + e) ^ 2) := by
  have hden : k ^ 2 + 4 * (1 + e) ^ 2 ≠ 0 := by positivity
  have hnonneg : 0 ≤ 4 * k * (1 + e) / (k ^ 2 + 4 * (1 + e) ^ 2) := by positivity
  rw [polarSpanHalfAngle_def, Real.sin_arccos, ← Real.sqrt_sq hnonneg]
  congr 1; field_simp [hden]; ring

private lemma chord_discriminant_pos {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < k) : 0 < k ^ 2 + 4 * (1 - e ^ 2) := by
  by_cases he1 : 1 < e
  · have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (e ^ 2 - 1)]) (hbound he1)
    rw [mul_pow, Real.sq_sqrt (by nlinarith)] at hsq; linarith
  · have h1e : 0 ≤ 1 - e ^ 2 := by nlinarith
    positivity

/-- Positivity of the polar denominator `1 + e * cos θ` on `[-polarSpanHalfAngle e k,
polarSpanHalfAngle e k]` under the sharp constructibility bound. -/
theorem one_add_e_mul_cos_polarSpanHalfAngle_pos {e k θ : ℝ} (he : 0 ≤ e) (hk : 0 < k)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < k)
    (hθ : θ ∈ Set.Icc (-polarSpanHalfAngle e k) (polarSpanHalfAngle e k)) :
    0 < 1 + e * Real.cos θ := by
  set β := polarSpanHalfAngle e k
  have hβ_pi : β < π := polarSpanHalfAngle_lt_pi he hk
  have hcos_le : Real.cos β ≤ Real.cos θ := by
    rcases le_total 0 θ with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 hβ_pi.le hθ.2
    · rw [← Real.cos_neg θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0) hβ_pi.le (neg_le.mpr hθ.1)
  have hden : 0 < k ^ 2 + 4 * (1 + e) ^ 2 := by positivity
  have hnum : 0 < k ^ 2 + 4 * (1 - e ^ 2) := chord_discriminant_pos he hk hbound
  have hcosβ : 0 < 1 + e * Real.cos β := by
    rw [cos_polarSpanHalfAngle he hk,
      show 1 + e * ((k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2)) =
        (1 + e) * (k ^ 2 + 4 * (1 - e ^ 2)) / (k ^ 2 + 4 * (1 + e) ^ 2) by
        field_simp [hden.ne']; ring]
    positivity
  linarith [mul_le_mul_of_nonneg_left hcos_le he]

private lemma polarConicCurve_chord_components {l e f : ℝ} (hl : 0 < l) (he : 0 < e)
    (hf : 0 < f) (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < l / f) :
    let k := l / f
    let d := focalSymmetricDirectrixDist l e k / e
    let β := polarSpanHalfAngle e k
    let r := d * e / (1 + e * Real.cos β)
    r * Real.cos β = -(l * focalSymmetricFocusOffset e k) ∧
      r * Real.sin β = l / 2 ∧ d * e / (1 + e) = f - l * focalSymmetricFocusOffset e k := by
  intro k d β r
  have hk : 0 < k := div_pos hl hf
  have hden1 : k ^ 2 + 4 * (1 + e) ^ 2 ≠ 0 := by positivity
  have hden2 : k ^ 2 + 4 * (1 - e ^ 2) ≠ 0 := (chord_discriminant_pos he.le hk hbound).ne'
  have h1pe : 1 + e ≠ 0 := by linarith
  have hcos : Real.cos β = (k ^ 2 - 4 * (1 + e) ^ 2) / (k ^ 2 + 4 * (1 + e) ^ 2) :=
    cos_polarSpanHalfAngle he.le hk
  have hsin : Real.sin β = 4 * k * (1 + e) / (k ^ 2 + 4 * (1 + e) ^ 2) :=
    sin_polarSpanHalfAngle he.le hk
  have h1p : 1 + e * Real.cos β =
      (1 + e) * (k ^ 2 + 4 * (1 - e ^ 2)) / (k ^ 2 + 4 * (1 + e) ^ 2) := by
    rw [hcos]; field_simp [hden1]; ring
  have hr : r = l * (k ^ 2 + 4 * (1 + e) ^ 2) / (8 * k * (1 + e)) := by
    dsimp only [r, d]; rw [focalSymmetricDirectrixDist_def, h1p]
    field_simp [he.ne', hk.ne', h1pe, hden1, hden2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, hcos, focalSymmetricFocusOffset_def]; field_simp [hk.ne', h1pe, hden1]; ring
  · rw [hr, hsin]; field_simp [hk.ne', h1pe, hden1]; ring
  · dsimp only [d, k]; rw [focalSymmetricDirectrixDist_def, focalSymmetricFocusOffset_def]
    field_simp [hl.ne', he.ne', hf.ne', h1pe]; ring

/-- Left endpoint incidence `γ(-β) = A` of the focus-centered polar conic curve (`e > 0`). -/
theorem polarConicCurve_chord_neg_halfAngle {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {e f : ℝ} (he : 0 < e) (hf : 0 < f)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    polarConicCurve F n (chordUnitDir A B) d e (-polarSpanHalfAngle e (dist A B / f)) = A := by
  intro F d
  obtain ⟨hcos, hsin, _⟩ := polarConicCurve_chord_components (dist_pos.mpr hAB) he hf hbound
  rw [polarConicCurve_def, Real.cos_neg, Real.sin_neg, neg_smul, smul_add, smul_neg,
    smul_smul, smul_smul, hcos, hsin]
  dsimp only [F]; conv_rhs => rw [left_eq_chordMidpoint_sub hAB]
  module

/-- Vertex incidence `γ(0) = sagittaPoint A B n f` of the focus-centered polar conic curve
(`e > 0`). -/
theorem polarConicCurve_chord_zero {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {e f : ℝ} (he : 0 < e) (hf : 0 < f)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    polarConicCurve F n (chordUnitDir A B) d e 0 = sagittaPoint A B n f := by
  intro F d
  obtain ⟨_, _, h0⟩ := polarConicCurve_chord_components (dist_pos.mpr hAB) he hf hbound
  rw [polarConicCurve_def, Real.cos_zero, Real.sin_zero, mul_one, one_smul, zero_smul, add_zero, h0]
  dsimp only [F]; rw [sagittaPoint_def]; module

/-- Right endpoint incidence `γ(β) = B` of the focus-centered polar conic curve (`e > 0`). -/
theorem polarConicCurve_chord_pos_halfAngle {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {e f : ℝ} (he : 0 < e) (hf : 0 < f)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    polarConicCurve F n (chordUnitDir A B) d e (polarSpanHalfAngle e (dist A B / f)) = B := by
  intro F d
  obtain ⟨hcos, hsin, _⟩ := polarConicCurve_chord_components (dist_pos.mpr hAB) he hf hbound
  rw [polarConicCurve_def, smul_add, smul_smul, smul_smul, hcos, hsin]
  dsimp only [F]; conv_rhs => rw [right_eq_chordMidpoint_add hAB]
  module

/-- Every point of `polarConicCurve` over `[-β, β]` (`e > 0`) lies on the focus--directrix conic
with focus `F` and directrix `perpLine (F + d • n) n`. -/
theorem polarConicCurve_chord_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f θ : ℝ} (he : 0 < e) (hf : 0 < f)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f)
    (hθ : θ ∈ Set.Icc (-polarSpanHalfAngle e (dist A B / f))
      (polarSpanHalfAngle e (dist A B / f))) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    polarConicCurve F n (chordUnitDir A B) d e θ ∈
      focusDirectrixConic F (perpLine (F + d • n) n) e := by
  intro F d
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  exact mem_focusDirectrixConic_polarConicCurve hn (norm_chordUnitDir hAB)
    (inner_chordUnitDir_eq_zero horth)
    (div_pos (focalSymmetricDirectrixDist_pos hl he.le hk hbound) he) he
    (one_add_e_mul_cos_polarSpanHalfAngle_pos he.le hk hbound hθ)

/-- Every point of `polarConicCurve` over `[-β, β]` (`0 < e < 1`) lies on the symmetric ellipse
`focusDirectrixConic (ellipseFocus A B n e f) (ellipseDirectrix A B n e f) e`. -/
theorem polarConicCurve_chord_mem_ellipse {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f θ : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hf : 0 < f)
    (hθ : θ ∈ Set.Icc (-polarSpanHalfAngle e (dist A B / f))
      (polarSpanHalfAngle e (dist A B / f))) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    polarConicCurve F n (chordUnitDir A B) d e θ ∈
      focusDirectrixConic (ellipseFocus A B n e f) (ellipseDirectrix A B n e f) e := by
  intro F d
  rw [ellipseFocus_eq_unified hAB he1.ne (by linarith) hf.ne',
    ← ellipseDirectrix_eq_unified hAB he0 he1 hf]
  exact polarConicCurve_chord_mem hAB hn horth he0 hf
    (fun h ↦ False.elim (lt_asymm he1 h)) hθ

/-- Every point of `polarConicCurve` over `[-β, β]` (`e = 1`) lies on the symmetric parabola
`focusDirectrixConic (parabolaFocus A B n f) (parabolaDirectrix A B n f) 1`. -/
theorem polarConicCurve_chord_mem_parabola {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {f θ : ℝ} (hf : 0 < f)
    (hθ : θ ∈ Set.Icc (-polarSpanHalfAngle 1 (dist A B / f))
      (polarSpanHalfAngle 1 (dist A B / f))) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset 1 (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) 1 (dist A B / f) / 1
    polarConicCurve F n (chordUnitDir A B) d 1 θ ∈
      focusDirectrixConic (parabolaFocus A B n f) (parabolaDirectrix A B n f) 1 := by
  intro F d
  rw [parabolaFocus_eq_unified hAB hf.ne', ← parabolaDirectrix_eq_unified hAB hf]
  exact polarConicCurve_chord_mem hAB hn horth zero_lt_one hf
    (fun h ↦ False.elim (lt_irrefl 1 h)) hθ

/-- Every point of `polarConicCurve` over `[-β, β]` (`1 < e`) lies on the symmetric hyperbola
`focusDirectrixConic (hyperbolaFocus A B n e f) (hyperbolaDirectrix A B n e f) e`. -/
theorem polarConicCurve_chord_mem_hyperbola {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f θ : ℝ} (he1 : 1 < e) (hf : 0 < f)
    (hk : 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f)
    (hθ : θ ∈ Set.Icc (-polarSpanHalfAngle e (dist A B / f))
      (polarSpanHalfAngle e (dist A B / f))) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    polarConicCurve F n (chordUnitDir A B) d e θ ∈
      focusDirectrixConic (hyperbolaFocus A B n e f) (hyperbolaDirectrix A B n e f) e := by
  intro F d
  rw [hyperbolaFocus_eq_unified hAB he1.ne' (by linarith) hf.ne',
    ← hyperbolaDirectrix_eq_unified hAB he1 hf]
  exact polarConicCurve_chord_mem hAB hn horth (lt_trans zero_lt_one he1) hf (fun _ ↦ hk) hθ

private lemma unitPolar_injOn_Ioo_pi {θ₁ θ₂ : ℝ} (h₁ : -π < θ₁) (h₁' : θ₁ < π)
    (h₂ : -π < θ₂) (h₂' : θ₂ < π) (hc : Real.cos θ₁ = Real.cos θ₂)
    (hs : Real.sin θ₁ = Real.sin θ₂) : θ₁ = θ₂ := by
  rcases lt_or_ge θ₁ 0 with h0₁ | h0₁ <;> rcases lt_or_ge θ₂ 0 with h0₂ | h0₂
  · have hneg := Real.injOn_cos ⟨neg_nonneg.mpr h0₁.le, (neg_lt.mpr h₁).le⟩
      ⟨neg_nonneg.mpr h0₂.le, (neg_lt.mpr h₂).le⟩ (by simpa [Real.cos_neg] using hc)
    exact neg_inj.mp hneg
  · have hsin₁ : Real.sin θ₁ < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h0₁) (neg_lt.mpr h₁)
      rw [Real.sin_neg] at hpos; linarith
    have hsin₂ : 0 ≤ Real.sin θ₂ := by
      rcases eq_or_lt_of_le h0₂ with rfl | hpos₂
      · simp
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos₂ h₂').le
    linarith
  · have hsin₂ : Real.sin θ₂ < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h0₂) (neg_lt.mpr h₂)
      rw [Real.sin_neg] at hpos; linarith
    have hsin₁ : 0 ≤ Real.sin θ₁ := by
      rcases eq_or_lt_of_le h0₁ with rfl | hpos₁
      · simp
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos₁ h₁').le
    linarith
  · exact Real.injOn_cos ⟨h0₁, h₁'.le⟩ ⟨h0₂, h₂'.le⟩ hc

/-- Injectivity of the focus-centered polar conic parameterization on `[-β, β]` (`e > 0`). -/
theorem polarConicCurve_chord_injOn {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he : 0 < e) (hf : 0 < f)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    Set.InjOn (polarConicCurve F n (chordUnitDir A B) d e)
      (Set.Icc (-polarSpanHalfAngle e (dist A B / f))
        (polarSpanHalfAngle e (dist A B / f))) := by
  intro F d θ₁ hθ₁ θ₂ hθ₂ hγ
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  have hd : 0 < d := div_pos (focalSymmetricDirectrixDist_pos hl he.le hk hbound) he
  have hβ_pi : polarSpanHalfAngle e (dist A B / f) < π := polarSpanHalfAngle_lt_pi he.le hk
  set r₁ := d * e / (1 + e * Real.cos θ₁)
  set r₂ := d * e / (1 + e * Real.cos θ₂)
  have hr₁ : 0 < r₁ := div_pos (mul_pos hd he)
    (one_add_e_mul_cos_polarSpanHalfAngle_pos he.le hk hbound hθ₁)
  have hr₂ : 0 < r₂ := div_pos (mul_pos hd he)
    (one_add_e_mul_cos_polarSpanHalfAngle_pos he.le hk hbound hθ₂)
  have hdiff : r₁ • (Real.cos θ₁ • n + Real.sin θ₁ • chordUnitDir A B) =
      r₂ • (Real.cos θ₂ • n + Real.sin θ₂ • chordUnitDir A B) := by
    have h := congrArg (fun P ↦ P - F) hγ
    simpa only [polarConicCurve_def, add_sub_cancel_left] using h
  have hcoord₁ := inner_chordFrame_lincomb hAB hn horth (r₁ * Real.cos θ₁) (r₁ * Real.sin θ₁)
  have hcoord₂ := inner_chordFrame_lincomb hAB hn horth (r₂ * Real.cos θ₂) (r₂ * Real.sin θ₂)
  have hrcos : r₁ * Real.cos θ₁ = r₂ * Real.cos θ₂ := by
    rw [← hcoord₁.1, ← hcoord₂.1, ← smul_smul, ← smul_smul, ← smul_add, hdiff,
      smul_add, smul_smul, smul_smul]
  have hrsin : r₁ * Real.sin θ₁ = r₂ * Real.sin θ₂ := by
    rw [← hcoord₁.2, ← hcoord₂.2, ← smul_smul, ← smul_smul, ← smul_add, hdiff,
      smul_add, smul_smul, smul_smul]
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
    calc r₁ ^ 2 = (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 := by
          linear_combination r₁ ^ 2 * (Real.cos_sq_add_sin_sq θ₁).symm
      _ = (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 := by rw [hrcos, hrsin]
      _ = r₂ ^ 2 := by linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂
  have hr_eq : r₁ = r₂ := (sq_eq_sq₀ hr₁.le hr₂.le).mp hr_sq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr₂.ne' (by rwa [hr_eq] at hrcos)
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr₂.ne' (by rwa [hr_eq] at hrsin)
  exact unitPolar_injOn_Ioo_pi (by linarith [hθ₁.1]) (by linarith [hθ₁.2])
    (by linarith [hθ₂.1]) (by linarith [hθ₂.2]) hcos hsin

private lemma polarCircleCurve_chord_components {l f : ℝ} (hl : 0 < l) (hf : 0 < f) :
    let k := l / f
    let R := circleConicRadius l k
    let β₀ := polarSpanHalfAngle 0 k
    R * Real.cos β₀ = l * (k ^ 2 - 4) / (8 * k) ∧ R * Real.sin β₀ = l / 2 ∧
      f - R = -(l * (k ^ 2 - 4) / (8 * k)) := by
  intro k R β₀
  have hk : 0 < k := div_pos hl hf
  have hcos : Real.cos β₀ = (k ^ 2 - 4) / (k ^ 2 + 4) := by
    simpa using cos_polarSpanHalfAngle le_rfl hk
  have hsin : Real.sin β₀ = 4 * k / (k ^ 2 + 4) := by
    simpa using sin_polarSpanHalfAngle le_rfl hk
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [R]; rw [circleConicRadius_def, hcos]; field_simp [hk.ne']
  · dsimp only [R]; rw [circleConicRadius_def, hsin]; field_simp [hk.ne']; ring
  · dsimp only [R, k]; rw [circleConicRadius_def]; field_simp [hl.ne', hf.ne']; ring

/-- Left endpoint incidence `γ(-β₀) = A` of the polar circle curve (`e = 0`). -/
theorem polarCircleCurve_chord_neg_halfAngle {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {f : ℝ} (hf : 0 < f) :
    polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
      (circleConicRadius (dist A B) (dist A B / f))
      (-polarSpanHalfAngle 0 (dist A B / f)) = A := by
  obtain ⟨hcos, hsin, hfR⟩ := polarCircleCurve_chord_components (dist_pos.mpr hAB) hf
  rw [polarCircleCurve_def, circleConicCenter_def, sagittaPoint_def, Real.cos_neg, Real.sin_neg,
    neg_smul, smul_add, smul_neg, smul_smul, smul_smul, hcos, hsin, add_sub_assoc,
    ← sub_smul, hfR]
  conv_rhs => rw [left_eq_chordMidpoint_sub hAB]
  module

/-- Vertex incidence `γ(0) = sagittaPoint A B n f` of the polar circle curve (`e = 0`). -/
theorem polarCircleCurve_chord_zero (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
      (circleConicRadius (dist A B) (dist A B / f)) 0 = sagittaPoint A B n f := by
  rw [polarCircleCurve_def, circleConicCenter_def, Real.cos_zero, Real.sin_zero, one_smul,
    zero_smul, add_zero, sub_add_cancel]

/-- Right endpoint incidence `γ(β₀) = B` of the polar circle curve (`e = 0`). -/
theorem polarCircleCurve_chord_pos_halfAngle {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {f : ℝ} (hf : 0 < f) :
    polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
      (circleConicRadius (dist A B) (dist A B / f))
      (polarSpanHalfAngle 0 (dist A B / f)) = B := by
  obtain ⟨hcos, hsin, hfR⟩ := polarCircleCurve_chord_components (dist_pos.mpr hAB) hf
  rw [polarCircleCurve_def, circleConicCenter_def, sagittaPoint_def, smul_add, smul_smul,
    smul_smul, hcos, hsin, add_sub_assoc, ← sub_smul, hfR]
  conv_rhs => rw [right_eq_chordMidpoint_add hAB]
  module

/-- Every point on `polarCircleCurve` lies on the symmetric circle `Metric.sphere C R`. -/
theorem polarCircleCurve_chord_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) (θ : ℝ) :
    polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
      (circleConicRadius (dist A B) (dist A B / f)) θ ∈
      Metric.sphere (circleConicCenter A B n f)
        (circleConicRadius (dist A B) (dist A B / f)) :=
  mem_sphere_polarCircleCurve hn (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth)
    (circleConicRadius_pos (dist_pos.mpr hAB) (div_pos (dist_pos.mpr hAB) hf)).le θ

/-- Injectivity of the center-centered polar circle parameterization on `[-β₀, β₀]` (`e = 0`). -/
theorem polarCircleCurve_chord_injOn {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) :
    Set.InjOn (polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
      (circleConicRadius (dist A B) (dist A B / f)))
      (Set.Icc (-polarSpanHalfAngle 0 (dist A B / f))
        (polarSpanHalfAngle 0 (dist A B / f))) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hγ
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  set R := circleConicRadius (dist A B) (dist A B / f)
  have hR : 0 < R := circleConicRadius_pos hl hk
  have hβ_pi : polarSpanHalfAngle 0 (dist A B / f) < π := polarSpanHalfAngle_lt_pi le_rfl hk
  have hdiff : R • (Real.cos θ₁ • n + Real.sin θ₁ • chordUnitDir A B) =
      R • (Real.cos θ₂ • n + Real.sin θ₂ • chordUnitDir A B) := by
    have h := congrArg (fun P ↦ P - circleConicCenter A B n f) hγ
    simpa only [polarCircleCurve_def, add_sub_cancel_left] using h
  have hcoord₁ := inner_chordFrame_lincomb hAB hn horth (R * Real.cos θ₁) (R * Real.sin θ₁)
  have hcoord₂ := inner_chordFrame_lincomb hAB hn horth (R * Real.cos θ₂) (R * Real.sin θ₂)
  have hRcos : R * Real.cos θ₁ = R * Real.cos θ₂ := by
    rw [← hcoord₁.1, ← hcoord₂.1, ← smul_smul, ← smul_smul, ← smul_add, hdiff,
      smul_add, smul_smul, smul_smul]
  have hRsin : R * Real.sin θ₁ = R * Real.sin θ₂ := by
    rw [← hcoord₁.2, ← hcoord₂.2, ← smul_smul, ← smul_smul, ← smul_add, hdiff,
      smul_add, smul_smul, smul_smul]
  exact unitPolar_injOn_Ioo_pi (by linarith [hθ₁.1]) (by linarith [hθ₁.2])
    (by linarith [hθ₂.1]) (by linarith [hθ₂.2])
    (mul_left_cancel₀ hR.ne' hRcos) (mul_left_cancel₀ hR.ne' hRsin)

end PolarSpanAndEndpoints

/-! ### Section 2: Euclidean Conic Arc Length and Scale Proportionality -/

section ConicArcLength

/-- Euclidean arc length of the focal-symmetric conic arc of eccentricity `e ≥ 0` and sagitta
`f > 0` supported on chord `[A, B]` with unit normal `n`. -/
noncomputable def chordConicArcLength (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) : ℝ :=
  if e = 0 then
    curveArcLength (polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
      (circleConicRadius (dist A B) (dist A B / f)))
      (-polarSpanHalfAngle 0 (dist A B / f)) (polarSpanHalfAngle 0 (dist A B / f))
  else
    curveArcLength (polarConicCurve
      (chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n)
      n (chordUnitDir A B) (focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e) e)
      (-polarSpanHalfAngle e (dist A B / f)) (polarSpanHalfAngle e (dist A B / f))

/-- Definitional unfolding of `chordConicArcLength`. -/
theorem chordConicArcLength_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    chordConicArcLength A B n e f = if e = 0 then
      curveArcLength (polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
        (circleConicRadius (dist A B) (dist A B / f)))
        (-polarSpanHalfAngle 0 (dist A B / f)) (polarSpanHalfAngle 0 (dist A B / f))
    else
      curveArcLength (polarConicCurve
        (chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n)
        n (chordUnitDir A B) (focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e) e)
        (-polarSpanHalfAngle e (dist A B / f)) (polarSpanHalfAngle e (dist A B / f)) := rfl

/-- Simplification of `chordConicArcLength` at `e = 0` to the circular arc length. -/
@[simp, grind =]
theorem chordConicArcLength_zero (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    chordConicArcLength A B n 0 f = curveArcLength
      (polarCircleCurve (circleConicCenter A B n f) n (chordUnitDir A B)
        (circleConicRadius (dist A B) (dist A B / f)))
      (-polarSpanHalfAngle 0 (dist A B / f)) (polarSpanHalfAngle 0 (dist A B / f)) := by
  simp [chordConicArcLength_def]

/-- Unfolding of `chordConicArcLength` for `e ≠ 0` to the polar conic arc length. -/
theorem chordConicArcLength_of_ne_zero {A B n : EuclideanSpace ℝ (Fin 2)} {e : ℝ} (he : e ≠ 0)
    (f : ℝ) : chordConicArcLength A B n e f = curveArcLength (polarConicCurve
      (chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n)
      n (chordUnitDir A B) (focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e) e)
      (-polarSpanHalfAngle e (dist A B / f)) (polarSpanHalfAngle e (dist A B / f)) := by
  simp [chordConicArcLength_def, he]

/-- Dimensionless proportionality factor `g(e, k)` relating conic arc length `c` to chord
length `l` via `c = l * g(e, k)` for eccentricity `e ≥ 0` and ratio `k = l / f`. -/
noncomputable def conicArcScaleFactor (e k : ℝ) : ℝ :=
  if e = 0 then 2 * polarSpanHalfAngle 0 k * ((k ^ 2 + 4) / (8 * k))
  else ((k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k)) *
    ∫ θ in (-polarSpanHalfAngle e k)..(polarSpanHalfAngle e k),
      Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 2

/-- Definitional unfolding of `conicArcScaleFactor`. -/
theorem conicArcScaleFactor_def (e k : ℝ) :
    conicArcScaleFactor e k =
      if e = 0 then 2 * polarSpanHalfAngle 0 k * ((k ^ 2 + 4) / (8 * k))
      else ((k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k)) *
        ∫ θ in (-polarSpanHalfAngle e k)..(polarSpanHalfAngle e k),
          Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 2 := rfl

/-- Simplification of `conicArcScaleFactor` at `e = 0`. -/
@[simp, grind =]
theorem conicArcScaleFactor_zero (k : ℝ) :
    conicArcScaleFactor 0 k = 2 * polarSpanHalfAngle 0 k * ((k ^ 2 + 4) / (8 * k)) := by
  simp [conicArcScaleFactor_def]

/-- Unfolding of `conicArcScaleFactor` for `e ≠ 0`. -/
theorem conicArcScaleFactor_of_ne_zero {e : ℝ} (he : e ≠ 0) (k : ℝ) :
    conicArcScaleFactor e k = ((k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k)) *
      ∫ θ in (-polarSpanHalfAngle e k)..(polarSpanHalfAngle e k),
        Real.sqrt (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 2 := by
  simp [conicArcScaleFactor_def, he]

/-- Exact chord-length proportionality `c = l * g(e, l / f)` for symmetric conic arcs (`e ≥ 0`). -/
theorem chordConicArcLength_eq_mul {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he : 0 ≤ e) (hf : 0 < f)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    chordConicArcLength A B n e f = dist A B * conicArcScaleFactor e (dist A B / f) := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hk : 0 < dist A B / f := div_pos hl hf
  by_cases he0 : e = 0
  · subst he0
    rw [chordConicArcLength_zero, conicArcScaleFactor_zero, curveArcLength_polarCircleCurve hn
      (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth) (circleConicRadius_pos hl hk).le,
      circleConicRadius_def]; ring
  · have he_pos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
    have hd_pos : 0 < focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e :=
      div_pos (focalSymmetricDirectrixDist_pos hl he hk hbound) he_pos
    have hle : -polarSpanHalfAngle e (dist A B / f) ≤ polarSpanHalfAngle e (dist A B / f) := by
      linarith [polarSpanHalfAngle_pos he hk]
    rw [chordConicArcLength_of_ne_zero he0, conicArcScaleFactor_of_ne_zero he0,
      curveArcLength_polarConicCurve hn (norm_chordUnitDir hAB)
        (inner_chordUnitDir_eq_zero horth) hd_pos.le he hle
        (fun θ hθ ↦ one_add_e_mul_cos_polarSpanHalfAngle_pos he hk hbound hθ),
      focalSymmetricDirectrixDist_def, ← mul_assoc]
    congr 1; field_simp [hl.ne', he_pos.ne', hf.ne']

/-- Strict positivity of `conicArcScaleFactor e k` under the constructibility bound. -/
theorem conicArcScaleFactor_pos {e k : ℝ} (he : 0 ≤ e) (hk : 0 < k)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < k) :
    0 < conicArcScaleFactor e k := by
  by_cases he0 : e = 0
  · subst he0; rw [conicArcScaleFactor_zero]
    have hβ := polarSpanHalfAngle_pos le_rfl hk; positivity
  · rw [conicArcScaleFactor_of_ne_zero he0]
    have hnum : 0 < k ^ 2 + 4 * (1 - e ^ 2) := chord_discriminant_pos he hk hbound
    have hfac : 0 < (k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k) := by positivity
    set β := polarSpanHalfAngle e k
    have hβ : 0 < β := polarSpanHalfAngle_pos he hk
    refine mul_pos hfac (intervalIntegral.integral_pos (by linarith) ?_ (fun θ _ ↦ by positivity)
      ⟨0, ⟨by linarith, hβ.le⟩, ?_⟩)
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
      exact pow_ne_zero 2 (one_add_e_mul_cos_polarSpanHalfAngle_pos he hk hbound hθ).ne'
    · rw [Real.cos_zero]
      have h1 : 0 < 1 + 2 * e * 1 + e ^ 2 := by positivity
      have h2 : 0 < 1 + e * 1 := by linarith
      positivity

end ConicArcLength

end Papers.arxiv_2511_00007
