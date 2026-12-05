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

public import PaperLib.Geometry.Euclidean.FocusDirectrixConic
public import Mathlib.Geometry.Euclidean.Basic

/-!
# Symmetric Chord Geometry and Circular Conic Arcs (`e = 0`)

Formalization under standard Lean axioms of the chord–sagitta orthonormal frame, perpendicular
bisector reflection symmetry `chordPerpReflect`, and existence, perpendicular-bisector
characterization, reflection symmetry, and uniqueness of the circular arc (`e = 0`) constructed
symmetrically on a Euclidean chord `[A, B]`.

## Main declarations

* **Chord–sagitta frame & reflection**: `chordMidpoint`, `chordUnitDir`, `norm_chordUnitDir`,
  `inner_chordUnitDir_eq_zero`, `left_eq_chordMidpoint_sub`, `right_eq_chordMidpoint_add`,
  `sagittaPoint`, `chordPerpReflect`, `chordPerpReflect_axis`, `chordPerpReflect_sagittaPoint`,
  `chordPerpReflect_left`, `chordPerpReflect_right`, `chordPerpReflect_involutive`,
  `dist_chordPerpReflect`.
* **Symmetric circular arcs (`e = 0`)**: `circleConicRadius`, `circleConicRadius_pos`,
  `circleConicCenter`, `circleConic_mem`, `circleConic_symm`, `circleConic_perpBisector`,
  `circleConic_unique`, `circleConic_witness`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.1 (`\label{unicidad}`, circular case `e = 0`, Figs. 1–2).

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

private lemma unit_orth_rot90_coeff_sq {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    v = ⟪v, rot90 u⟫_ℝ • rot90 u ∧ ⟪v, rot90 u⟫_ℝ ^ 2 = 1 := by
  have h1 := eq_inner_smul_add_rot90_of_norm_eq_one hu v
  have h2 := norm_sq_eq_inner_sq_add_inner_rot90_sq hu v
  rw [real_inner_comm, huv, zero_smul, zero_add] at h1
  rw [hv, one_pow, real_inner_comm, huv, zero_pow two_ne_zero, zero_add] at h2
  exact ⟨h1, h2.symm⟩

/-- Squared-inner-product invariance under replacing `rot90 u` by any unit vector `v` orthogonal
to `u` in `ℝ²`. -/
theorem ortho_rot90_inner_sq {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, rot90 u⟫_ℝ ^ 2 = ⟪w, v⟫_ℝ ^ 2 := by
  obtain ⟨hv_eq, hc_sq⟩ := unit_orth_rot90_coeff_sq hu hv huv
  rw [hv_eq, real_inner_smul_right, mul_pow, hc_sq, one_mul]

/-- Orthonormal basis decomposition of `w` along any two orthogonal unit vectors `(u, v)` in
`ℝ²`. -/
theorem ortho_decomp {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, u⟫_ℝ • u + ⟪w, v⟫_ℝ • v := by
  obtain ⟨hv_eq, hc_sq⟩ := unit_orth_rot90_coeff_sq hu hv huv
  rw [show ⟪w, v⟫_ℝ • v = ⟪w, rot90 u⟫_ℝ • rot90 u from ?_,
    ← eq_inner_smul_add_rot90_of_norm_eq_one hu w]
  conv_lhs => rw [hv_eq]
  rw [real_inner_smul_right, smul_smul,
    show (⟪v, rot90 u⟫_ℝ * ⟪w, rot90 u⟫_ℝ) * ⟪v, rot90 u⟫_ℝ =
      ⟪v, rot90 u⟫_ℝ ^ 2 * ⟪w, rot90 u⟫_ℝ by ring,
    hc_sq, one_mul]

private lemma ortho_norm_sq {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = ⟪w, u⟫_ℝ ^ 2 + ⟪w, v⟫_ℝ ^ 2 := by
  rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu w, ortho_rot90_inner_sq hu hv huv w]

/-! ### Section 1: Symmetric Chord & Sagitta Geometry -/

section ChordGeometry

/-- Midpoint `midpoint ℝ A B` of `[A, B]`. -/
noncomputable def chordMidpoint (A B : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midpoint ℝ A B

/-- Definitional unfolding of `chordMidpoint`. -/
theorem chordMidpoint_def (A B : EuclideanSpace ℝ (Fin 2)) :
    chordMidpoint A B = midpoint ℝ A B :=
  rfl

/-- Symmetry of `chordMidpoint` in its endpoints. -/
theorem chordMidpoint_comm (A B : EuclideanSpace ℝ (Fin 2)) :
    chordMidpoint A B = chordMidpoint B A :=
  midpoint_comm A B

/-- Unit vector `(dist A B)⁻¹ • (B - A)` directed from `A` to `B`. -/
noncomputable def chordUnitDir (A B : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (dist A B)⁻¹ • (B - A)

/-- Definitional unfolding of `chordUnitDir`. -/
theorem chordUnitDir_def (A B : EuclideanSpace ℝ (Fin 2)) :
    chordUnitDir A B = (dist A B)⁻¹ • (B - A) :=
  rfl

/-- When `A ≠ B`, `chordUnitDir A B` has unit Euclidean norm. -/
theorem norm_chordUnitDir {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    ‖chordUnitDir A B‖ = 1 := by
  have hpos := dist_pos.mpr hAB
  rw [chordUnitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    ← dist_eq_norm', inv_mul_cancel₀ hpos.ne']

/-- Orthogonality of `n` to `B - A` transfers to `chordUnitDir A B`. -/
theorem inner_chordUnitDir_eq_zero {A B n : EuclideanSpace ℝ (Fin 2)}
    (horth : ⟪n, B - A⟫_ℝ = 0) : ⟪n, chordUnitDir A B⟫_ℝ = 0 := by
  rw [chordUnitDir_def, real_inner_smul_right, horth, mul_zero]

private lemma chord_frame_props {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (horth : ⟪n, B - A⟫_ℝ = 0) :
    0 < dist A B ∧ ‖chordUnitDir A B‖ = 1 ∧ ⟪n, chordUnitDir A B⟫_ℝ = 0 :=
  ⟨dist_pos.mpr hAB, norm_chordUnitDir hAB, inner_chordUnitDir_eq_zero horth⟩

/-- Expression of the left endpoint `A` from `chordMidpoint A B` and `chordUnitDir A B`. -/
theorem left_eq_chordMidpoint_sub {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    A = chordMidpoint A B - (dist A B / 2) • chordUnitDir A B := by
  rw [chordMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, chordUnitDir_def, smul_smul,
    show (dist A B / 2) * (dist A B)⁻¹ = (2 : ℝ)⁻¹ by field_simp [dist_ne_zero.mpr hAB]]
  module

/-- Expression of the right endpoint `B` from `chordMidpoint A B` and `chordUnitDir A B`. -/
theorem right_eq_chordMidpoint_add {A B : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    B = chordMidpoint A B + (dist A B / 2) • chordUnitDir A B := by
  rw [chordMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, chordUnitDir_def, smul_smul,
    show (dist A B / 2) * (dist A B)⁻¹ = (2 : ℝ)⁻¹ by field_simp [dist_ne_zero.mpr hAB]]
  module

/-- Sagitta vertex `chordMidpoint A B + f • n` at signed height `f` along `n`. -/
noncomputable def sagittaPoint (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  chordMidpoint A B + f • n

/-- Definitional unfolding of `sagittaPoint`. -/
theorem sagittaPoint_def (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    sagittaPoint A B n f = chordMidpoint A B + f • n :=
  rfl

/-- At `f = 0`, `sagittaPoint A B n 0` reduces to `chordMidpoint A B`. -/
@[simp, grind =]
theorem sagittaPoint_zero (A B n : EuclideanSpace ℝ (Fin 2)) :
    sagittaPoint A B n 0 = chordMidpoint A B := by
  simp [sagittaPoint_def]

/-- Orthogonal reflection across the perpendicular bisector of `[A, B]` along unit normal `n`. -/
noncomputable def chordPerpReflect (A B n Q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  chordMidpoint A B + ⟪Q - chordMidpoint A B, n⟫_ℝ • n -
    ⟪Q - chordMidpoint A B, chordUnitDir A B⟫_ℝ • chordUnitDir A B

/-- Definitional unfolding of `chordPerpReflect`. -/
theorem chordPerpReflect_def (A B n Q : EuclideanSpace ℝ (Fin 2)) :
    chordPerpReflect A B n Q = chordMidpoint A B + ⟪Q - chordMidpoint A B, n⟫_ℝ • n -
      ⟪Q - chordMidpoint A B, chordUnitDir A B⟫_ℝ • chordUnitDir A B :=
  rfl

/-- Coordinate extraction along `(n, chordUnitDir A B)`. -/
theorem inner_chordFrame_lincomb {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (c₁ c₂ : ℝ) :
    ⟪c₁ • n + c₂ • chordUnitDir A B, n⟫_ℝ = c₁ ∧
      ⟪c₁ • n + c₂ • chordUnitDir A B, chordUnitDir A B⟫_ℝ = c₂ := by
  have hnu := inner_chordUnitDir_eq_zero horth
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hn, one_pow, real_inner_comm, hnu, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hnu, real_inner_self_eq_norm_sq, norm_chordUnitDir hAB, one_pow]
  exact ⟨by ring, by ring⟩

/-- Squared-norm identity in the orthonormal chord frame `(n, chordUnitDir A B)`. -/
theorem norm_sq_chordFrame_lincomb {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (c₁ c₂ : ℝ) :
    ‖c₁ • n + c₂ • chordUnitDir A B‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  obtain ⟨h1, h2⟩ := inner_chordFrame_lincomb hAB hn horth c₁ c₂
  rw [ortho_norm_sq hn (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth), h1, h2]

/-- Coordinates of `A`, `B`, and `sagittaPoint A B n f` relative to `chordMidpoint A B + c • n`. -/
theorem inner_endpoints_sub_chordAxis {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) (f c : ℝ) :
    (⟪A - (chordMidpoint A B + c • n), n⟫_ℝ = -c ∧
      ⟪A - (chordMidpoint A B + c • n), chordUnitDir A B⟫_ℝ = -(dist A B / 2)) ∧
    (⟪B - (chordMidpoint A B + c • n), n⟫_ℝ = -c ∧
      ⟪B - (chordMidpoint A B + c • n), chordUnitDir A B⟫_ℝ = dist A B / 2) ∧
    (⟪sagittaPoint A B n f - (chordMidpoint A B + c • n), n⟫_ℝ = f - c ∧
      ⟪sagittaPoint A B n f - (chordMidpoint A B + c • n), chordUnitDir A B⟫_ℝ = 0) := by
  rw [show A - (chordMidpoint A B + c • n) = (-c) • n + (-(dist A B / 2)) • chordUnitDir A B
      by nth_rw 1 [left_eq_chordMidpoint_sub hAB]; module,
    show B - (chordMidpoint A B + c • n) = (-c) • n + (dist A B / 2) • chordUnitDir A B
      by nth_rw 1 [right_eq_chordMidpoint_add hAB]; module,
    show sagittaPoint A B n f - (chordMidpoint A B + c • n) =
      (f - c) • n + (0 : ℝ) • chordUnitDir A B by rw [sagittaPoint_def]; module]
  simp only [inner_chordFrame_lincomb hAB hn horth, and_self]

/-- Coordinates of `chordPerpReflect A B n Q` relative to `chordMidpoint A B + c • n`. -/
theorem inner_chordPerpReflect_sub_axis {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) (c : ℝ) (Q : EuclideanSpace ℝ (Fin 2)) :
    ⟪chordPerpReflect A B n Q - (chordMidpoint A B + c • n), n⟫_ℝ =
        ⟪Q - (chordMidpoint A B + c • n), n⟫_ℝ ∧
      ⟪chordPerpReflect A B n Q - (chordMidpoint A B + c • n), chordUnitDir A B⟫_ℝ =
        -⟪Q - (chordMidpoint A B + c • n), chordUnitDir A B⟫_ℝ := by
  have hsub : Q - (chordMidpoint A B + c • n) = (Q - chordMidpoint A B) - c • n := by module
  rw [ortho_decomp hn (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth)
    (Q - chordMidpoint A B)] at hsub
  rw [show Q - (chordMidpoint A B + c • n) = (⟪Q - chordMidpoint A B, n⟫_ℝ - c) • n +
      ⟪Q - chordMidpoint A B, chordUnitDir A B⟫_ℝ • chordUnitDir A B by rw [hsub]; module,
    show chordPerpReflect A B n Q - (chordMidpoint A B + c • n) =
      (⟪Q - chordMidpoint A B, n⟫_ℝ - c) • n +
        (-⟪Q - chordMidpoint A B, chordUnitDir A B⟫_ℝ) • chordUnitDir A B by
      rw [chordPerpReflect_def]; module]
  simp only [inner_chordFrame_lincomb hAB hn horth, and_self]

private lemma chordPerpReflect_chord_pt {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (horth : ⟪n, B - A⟫_ℝ = 0) (s : ℝ) :
    chordPerpReflect A B n (chordMidpoint A B + s • chordUnitDir A B) =
      chordMidpoint A B - s • chordUnitDir A B := by
  rw [chordPerpReflect_def, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm, inner_chordUnitDir_eq_zero horth, real_inner_self_eq_norm_sq,
    norm_chordUnitDir hAB, one_pow, mul_zero, zero_smul, add_zero, mul_one]

/-- Every point on the perpendicular bisector of `[A, B]` is fixed by `chordPerpReflect A B n`. -/
theorem chordPerpReflect_axis {A B n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (y : ℝ) :
    chordPerpReflect A B n (chordMidpoint A B + y • n) = chordMidpoint A B + y • n := by
  rw [chordPerpReflect_def, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, inner_chordUnitDir_eq_zero horth]
  simp

/-- `chordPerpReflect A B n` fixes `sagittaPoint A B n f`. -/
theorem chordPerpReflect_sagittaPoint {A B n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (f : ℝ) :
    chordPerpReflect A B n (sagittaPoint A B n f) = sagittaPoint A B n f :=
  chordPerpReflect_axis hn horth f

/-- `chordPerpReflect A B n` maps `A` to `B`. -/
theorem chordPerpReflect_left {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (horth : ⟪n, B - A⟫_ℝ = 0) : chordPerpReflect A B n A = B := by
  conv_lhs => arg 4; rw [left_eq_chordMidpoint_sub hAB, sub_eq_add_neg, ← neg_smul]
  rw [chordPerpReflect_chord_pt hAB horth, neg_smul, sub_neg_eq_add,
    ← right_eq_chordMidpoint_add hAB]

/-- `chordPerpReflect A B n` maps `B` to `A`. -/
theorem chordPerpReflect_right {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (horth : ⟪n, B - A⟫_ℝ = 0) : chordPerpReflect A B n B = A := by
  conv_lhs => arg 4; rw [right_eq_chordMidpoint_add hAB]
  rw [chordPerpReflect_chord_pt hAB horth, ← left_eq_chordMidpoint_sub hAB]

/-- `chordPerpReflect A B n` is an involution. -/
theorem chordPerpReflect_involutive {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (Q : EuclideanSpace ℝ (Fin 2)) :
    chordPerpReflect A B n (chordPerpReflect A B n Q) = Q := by
  obtain ⟨h_in_n, h_in_u⟩ := inner_chordPerpReflect_sub_axis hAB hn horth 0 Q
  simp only [zero_smul, add_zero] at h_in_n h_in_u
  rw [chordPerpReflect_def, h_in_n, h_in_u, neg_smul, sub_neg_eq_add, add_assoc,
    ← ortho_decomp hn (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth)
      (Q - chordMidpoint A B),
    add_sub_cancel]

/-- `chordPerpReflect A B n` preserves Euclidean distance. -/
theorem dist_chordPerpReflect {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist (chordPerpReflect A B n P) (chordPerpReflect A B n Q) = dist P Q := by
  set M := chordMidpoint A B
  set u := chordUnitDir A B
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm,
    show chordPerpReflect A B n P - chordPerpReflect A B n Q =
      ⟪P - Q, n⟫_ℝ • n + (-⟪P - Q, u⟫_ℝ) • u by
        rw [chordPerpReflect_def, chordPerpReflect_def,
          show (M + ⟪P - M, n⟫_ℝ • n - ⟪P - M, u⟫_ℝ • u) -
                (M + ⟪Q - M, n⟫_ℝ • n - ⟪Q - M, u⟫_ℝ • u) =
              (⟪P - M, n⟫_ℝ - ⟪Q - M, n⟫_ℝ) • n +
                (-(⟪P - M, u⟫_ℝ - ⟪Q - M, u⟫_ℝ)) • u by module,
          ← inner_sub_left, ← inner_sub_left, show (P - M) - (Q - M) = P - Q by module],
    norm_sq_chordFrame_lincomb hAB hn horth, neg_sq,
    ortho_norm_sq hn (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth)]

end ChordGeometry

/-! ### Section 2: Symmetric Circles on a Chord (`e = 0`) -/

section CircleConic

/-- Radius `l * (k ^ 2 + 4) / (8 * k)` of the symmetric circle on `[A, B]`. -/
noncomputable def circleConicRadius (l k : ℝ) : ℝ :=
  l * (k ^ 2 + 4) / (8 * k)

/-- Definitional unfolding of `circleConicRadius`. -/
theorem circleConicRadius_def (l k : ℝ) :
    circleConicRadius l k = l * (k ^ 2 + 4) / (8 * k) :=
  rfl

/-- Positivity of `circleConicRadius l k` for `0 < l` and `0 < k`. -/
theorem circleConicRadius_pos {l k : ℝ} (hl : 0 < l) (hk : 0 < k) :
    0 < circleConicRadius l k := by
  rw [circleConicRadius_def]
  positivity

/-- Center of the symmetric circle passing through `A`, `B`, and `sagittaPoint A B n f`. -/
noncomputable def circleConicCenter (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sagittaPoint A B n f - circleConicRadius (dist A B) (dist A B / f) • n

/-- Definitional unfolding of `circleConicCenter`. -/
theorem circleConicCenter_def (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    circleConicCenter A B n f =
      sagittaPoint A B n f - circleConicRadius (dist A B) (dist A B / f) • n :=
  rfl

/-- Sagitta-form expression for `circleConicRadius`. -/
theorem circleConicRadius_eq_sagitta {l f : ℝ} (hl : l ≠ 0) (hf : f ≠ 0) :
    circleConicRadius l (l / f) = l ^ 2 / (8 * f) + f / 2 := by
  rw [circleConicRadius_def]
  field_simp [hl, hf]
  ring

/-- Axis offset expression for `circleConicCenter`. -/
theorem circleConicCenter_eq_axis (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    circleConicCenter A B n f =
      chordMidpoint A B + (f - circleConicRadius (dist A B) (dist A B / f)) • n := by
  rw [circleConicCenter_def, sagittaPoint_def]
  module

/-- The symmetric circle on `[A, B]` with sagitta `f` has `0 < R` and passes through `A`, `B`,
and `sagittaPoint A B n f`. -/
theorem circleConic_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) :
    let R := circleConicRadius (dist A B) (dist A B / f)
    let C := circleConicCenter A B n f
    0 < R ∧ A ∈ Metric.sphere C R ∧ B ∈ Metric.sphere C R ∧
      sagittaPoint A B n f ∈ Metric.sphere C R := by
  obtain ⟨hl, hu, hun⟩ := chord_frame_props hAB horth
  set R := circleConicRadius (dist A B) (dist A B / f)
  have hR := circleConicRadius_pos hl (div_pos hl hf)
  obtain ⟨⟨hAn, hAu⟩, ⟨hBn, hBu⟩, ⟨hSn, hSu⟩⟩ :=
    inner_endpoints_sub_chordAxis hAB hn horth f (f - R)
  rw [circleConicCenter_eq_axis]
  set C := chordMidpoint A B + (f - R) • n
  have hEnd : ∀ {Q}, ⟪Q - C, n⟫_ℝ = -(f - R) →
      ⟪Q - C, chordUnitDir A B⟫_ℝ ^ 2 = (dist A B / 2) ^ 2 → Q ∈ Metric.sphere C R := by
    intro Q hQn hQu
    rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hR.le, dist_eq_norm,
      ortho_norm_sq hn hu hun, hQn, neg_sq, hQu]
    dsimp only [R]
    rw [circleConicRadius_eq_sagitta hl.ne' hf.ne']
    field_simp [hf.ne']
    ring
  refine ⟨hR, hEnd hAn (by rw [hAu, neg_sq]), hEnd hBn (by rw [hBu]), ?_⟩
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hR.le, dist_eq_norm,
    ortho_norm_sq hn hu hun, hSn, hSu]
  ring

/-- Reflection `chordPerpReflect A B n` preserves the symmetric circle. -/
theorem circleConic_symm {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (f : ℝ) {Q : EuclideanSpace ℝ (Fin 2)} :
    Q ∈ Metric.sphere (circleConicCenter A B n f) (circleConicRadius (dist A B) (dist A B / f)) →
      chordPerpReflect A B n Q ∈ Metric.sphere (circleConicCenter A B n f)
        (circleConicRadius (dist A B) (dist A B / f)) := by
  intro hQ
  have hC : chordPerpReflect A B n (circleConicCenter A B n f) = circleConicCenter A B n f := by
    rw [circleConicCenter_eq_axis]
    exact chordPerpReflect_axis hn horth _
  rw [Metric.mem_sphere] at hQ ⊢
  rw [← hC, dist_chordPerpReflect hAB hn horth, hQ]

/-- Uniqueness of the circle passing through `A`, `B`, and `sagittaPoint A B n f`. -/
theorem circleConic_unique {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) {C' : EuclideanSpace ℝ (Fin 2)} {R' : ℝ}
    (hA : A ∈ Metric.sphere C' R') (hB : B ∈ Metric.sphere C' R')
    (hS : sagittaPoint A B n f ∈ Metric.sphere C' R') :
    C' = circleConicCenter A B n f ∧ R' = circleConicRadius (dist A B) (dist A B / f) := by
  obtain ⟨hl, hu, hun⟩ := chord_frame_props hAB horth
  set y : ℝ := ⟪C' - chordMidpoint A B, n⟫_ℝ
  set x : ℝ := ⟪C' - chordMidpoint A B, chordUnitDir A B⟫_ℝ
  have hC' : C' = chordMidpoint A B + (y • n + x • chordUnitDir A B) :=
    eq_add_of_sub_eq' (ortho_decomp hn hu hun (C' - chordMidpoint A B))
  have hEnd : ∀ s : ℝ, chordMidpoint A B + s • chordUnitDir A B ∈ Metric.sphere C' R' →
      R' ^ 2 = y ^ 2 + (s - x) ^ 2 := by
    intro s hQ
    rw [Metric.mem_sphere, dist_eq_norm] at hQ
    rw [← hQ, show chordMidpoint A B + s • chordUnitDir A B - C' =
        (-y) • n + (s - x) • chordUnitDir A B by rw [hC']; module,
      norm_sq_chordFrame_lincomb hAB hn horth]
    ring
  have hA_sq := hEnd (-(dist A B / 2))
    (by rw [neg_smul, ← sub_eq_add_neg, ← left_eq_chordMidpoint_sub hAB]; exact hA)
  have hB_sq := hEnd (dist A B / 2) (right_eq_chordMidpoint_add hAB ▸ hB)
  have hx : x = 0 := (mul_eq_zero.mp (show 2 * dist A B * x = 0 by linarith)).resolve_left
    (mul_ne_zero two_ne_zero hl.ne')
  have hy : y = f - circleConicRadius (dist A B) (dist A B / f) := by
    rw [Metric.mem_sphere, dist_eq_norm] at hS
    have hS_sq : R' ^ 2 = (f - y) ^ 2 := by
      rw [← hS, show sagittaPoint A B n f - C' = (f - y) • n from ?_, norm_smul,
        Real.norm_eq_abs, hn, mul_one, sq_abs]
      rw [sagittaPoint_def, hC', hx]
      module
    rw [circleConicRadius_eq_sagitta hl.ne' hf.ne']
    rw [hx, sub_zero] at hB_sq
    field_simp [hf.ne']
    linarith
  have hC'_eq : C' = circleConicCenter A B n f := by
    rw [circleConicCenter_eq_axis, hC', hx, zero_smul, add_zero, hy]
  have hS_mem := (circleConic_mem hAB hn horth hf).2.2.2
  rw [Metric.mem_sphere] at hS hS_mem
  exact ⟨hC'_eq, by rw [← hS, hC'_eq, hS_mem]⟩

/-- Perpendicular-bisector characterization: `circleConicCenter A B n f` is the unique point
equidistant from `A`, `B`, and `sagittaPoint A B n f` (intersection of the perpendicular bisectors
of `[A, B]` and `[B, sagittaPoint A B n f]`). -/
theorem circleConic_perpBisector {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) (C' : EuclideanSpace ℝ (Fin 2)) :
    (dist A C' = dist B C' ∧ dist B C' = dist (sagittaPoint A B n f) C') ↔
      C' = circleConicCenter A B n f := by
  constructor
  · rintro ⟨hAB_eq, hBS_eq⟩
    exact (circleConic_unique hAB hn horth hf (Metric.mem_sphere.mpr rfl)
      (Metric.mem_sphere.mpr hAB_eq.symm)
      (Metric.mem_sphere.mpr (hBS_eq.symm.trans hAB_eq.symm))).1
  · rintro rfl
    obtain ⟨_, hA, hB, hS⟩ := circleConic_mem hAB hn horth hf
    rw [Metric.mem_sphere] at hA hB hS
    exact ⟨hA.trans hB.symm, hB.trans hS.symm⟩

/-- Circular conic witness on `((-2, 0), (2, 0))` with `f = 1`, `R = 5 / 2`, and `(0, -3 / 2)`. -/
theorem circleConic_witness :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let R := circleConicRadius (dist A B) (dist A B / 1)
    let C := circleConicCenter A B n 1
    R = 5 / 2 ∧ C = WithLp.toLp 2 ![0, -3 / 2] ∧ A ∈ Metric.sphere C R ∧
      B ∈ Metric.sphere C R ∧ sagittaPoint A B n 1 ∈ Metric.sphere C R := by
  intro A B n R C
  have hAB : A ≠ B := fun h ↦ by
    have h0 := congrArg (fun v ↦ v 0) h
    norm_num [A, B] at h0
  have hdist : dist A B = 4 := (sq_eq_sq₀ dist_nonneg (by norm_num)).mp <| by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    norm_num [A, B]
  have hn : ‖n‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
  have horth : ⟪n, B - A⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num [n, A, B]
  have hmid : chordMidpoint A B = 0 := by
    ext i
    fin_cases i <;> simp [chordMidpoint_def, midpoint_eq_smul_add, A, B]
  have hR : R = 5 / 2 := by
    dsimp only [R]
    rw [circleConicRadius_def, hdist]
    norm_num
  obtain ⟨_, hA, hB, hS⟩ := circleConic_mem hAB hn horth zero_lt_one
  refine ⟨hR, ?_, hA, hB, hS⟩
  dsimp only [C]
  rw [circleConicCenter_def, sagittaPoint_def,
    show circleConicRadius (dist A B) (dist A B / 1) = 5 / 2 from hR, hmid, zero_add]
  ext i
  fin_cases i <;> simp [n]
  norm_num

end CircleConic

end Papers.arxiv_2511_00007
