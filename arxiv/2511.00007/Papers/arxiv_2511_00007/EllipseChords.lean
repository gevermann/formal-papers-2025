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

public import Papers.arxiv_2511_00007.ChordGeometry

/-!
# Symmetric Ellipses on a Euclidean Chord (`0 < e < 1`)

Formalization under standard Lean axioms of both symmetric elliptic families constructed on a
Euclidean chord `[A, B]` (`0 < e < 1`, sagitta `f > 0`, unit normal `n`): both the focal-axis
family (`ellipseConic_mem_of_pos`) and the non-focal-axis family (`nonfocalEllipseConic_mem`)
exist for all `k = l / f > 0` and are distinct, while the paper's `m > 0` condition
(`b / a < (l / 2) / f`, chord and sagitta vertex on the same side of the center) is equivalent to
`k = l / f > 2 * √(1 - e²)`, together with perpendicular-bisector reflection symmetries and
orientation-fixed uniqueness theorems.

## Main declarations

* **Focal-axis symmetric ellipses**: `ellipseMajorAxis`, `ellipseMinorAxis`, `ellipseChordOffset`,
  `ellipseCenter`, `ellipseFocus`, `ellipseDirectrix`, `ellipseMajorAxis_pos`,
  `ellipseMajorAxis_eq_sagitta`, `ellipseCenter_eq_axis`, `ellipseChordOffset_pos_iff`,
  `ellipseChordOffset_pos_iff_ratio`, `mem_focalEllipse_iff`, `ellipseConic_mem_of_pos`,
  `ellipseConic_mem`, `ellipseConic_symm`, `ellipseConic_unique`.
* **Non-focal-axis symmetric ellipses**: `nonfocalEllipseMinorAxis`, `nonfocalEllipseMajorAxis`,
  `nonfocalEllipseCenter`, `nonfocalEllipseFocus`, `nonfocalEllipseDirectrix`,
  `nonfocalEllipseMinorAxis_pos`, `nonfocalEllipseMinorAxis_eq_sagitta`,
  `nonfocalEllipseCenter_eq_axis`, `nonfocalEllipseConic_mem`, `nonfocalEllipseConic_symm`,
  `nonfocalEllipseConic_unique`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.1 (`\label{unicidad}`, elliptic cases `0 < e < 1`, Figs. 4–5).

## Formalization Notes

* Lemma 2.1 (`\label{unicidad}`, lines 90–94 and 154–156) asserts uniqueness of the symmetric
  ellipse on `[A, B]` with sagitta `f`, whereas for every `k = l / f > 0` (and in particular when
  the paper's `m > 0` condition `b / a < (l / 2) / f`, i.e., `l / f > 2 * √(1 - e²)`, holds) both
  the focal-axis and non-focal-axis ellipses exist and are distinct (see
  `EllipseClassification.lean`).
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

private lemma sq_gt_of_two_mul_sqrt_lt' {c k : ℝ} (hc : 0 ≤ c) (h : 2 * Real.sqrt c < k) :
    4 * c < k ^ 2 := by
  have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) h
  rw [mul_pow, Real.sq_sqrt hc] at h1
  linarith

section EllipseConic

/-- Semi-major axis of the focal-axis symmetric ellipse. -/
noncomputable def ellipseMajorAxis (l e k : ℝ) : ℝ :=
  l * (k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k * (1 - e ^ 2))

/-- Definitional unfolding of `ellipseMajorAxis`. -/
theorem ellipseMajorAxis_def (l e k : ℝ) :
    ellipseMajorAxis l e k = l * (k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k * (1 - e ^ 2)) :=
  rfl

/-- Semi-minor axis of the focal-axis symmetric ellipse. -/
noncomputable def ellipseMinorAxis (l e k : ℝ) : ℝ :=
  ellipseMajorAxis l e k * Real.sqrt (1 - e ^ 2)

/-- Definitional unfolding of `ellipseMinorAxis`. -/
theorem ellipseMinorAxis_def (l e k : ℝ) :
    ellipseMinorAxis l e k = ellipseMajorAxis l e k * Real.sqrt (1 - e ^ 2) :=
  rfl

/-- Signed chord offset of the focal-axis symmetric ellipse. -/
noncomputable def ellipseChordOffset (l e k : ℝ) : ℝ :=
  l * (k ^ 2 - 4 * (1 - e ^ 2)) / (8 * k * (1 - e ^ 2))

/-- Definitional unfolding of `ellipseChordOffset`. -/
theorem ellipseChordOffset_def (l e k : ℝ) :
    ellipseChordOffset l e k = l * (k ^ 2 - 4 * (1 - e ^ 2)) / (8 * k * (1 - e ^ 2)) :=
  rfl

/-- Center of the focal-axis symmetric ellipse with major vertex `sagittaPoint A B n f`. -/
noncomputable def ellipseCenter (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sagittaPoint A B n f - ellipseMajorAxis (dist A B) e (dist A B / f) • n

/-- Definitional unfolding of `ellipseCenter`. -/
theorem ellipseCenter_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    ellipseCenter A B n e f =
      sagittaPoint A B n f - ellipseMajorAxis (dist A B) e (dist A B / f) • n :=
  rfl

/-- Focus of the focal-axis symmetric ellipse with major vertex `sagittaPoint A B n f`. -/
noncomputable def ellipseFocus (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ellipseCenter A B n e f + (e * ellipseMajorAxis (dist A B) e (dist A B / f)) • n

/-- Definitional unfolding of `ellipseFocus`. -/
theorem ellipseFocus_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    ellipseFocus A B n e f =
      ellipseCenter A B n e f + (e * ellipseMajorAxis (dist A B) e (dist A B / f)) • n :=
  rfl

/-- Directrix of the focal-axis symmetric ellipse with major vertex `sagittaPoint A B n f`. -/
noncomputable def ellipseDirectrix (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (ellipseCenter A B n e f + (ellipseMajorAxis (dist A B) e (dist A B / f) / e) • n) n

/-- Definitional unfolding of `ellipseDirectrix`. -/
theorem ellipseDirectrix_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    ellipseDirectrix A B n e f = perpLine (ellipseCenter A B n e f +
      (ellipseMajorAxis (dist A B) e (dist A B / f) / e) • n) n :=
  rfl

/-- Positivity of `ellipseMajorAxis` for `0 < l`, `0 < e < 1`, and `0 < k`. -/
theorem ellipseMajorAxis_pos {l e k : ℝ} (hl : 0 < l) (he0 : 0 < e) (he1 : e < 1)
    (hk : 0 < k) : 0 < ellipseMajorAxis l e k := by
  have h1e : 0 < 1 - e ^ 2 := by nlinarith [he0, he1]
  rw [ellipseMajorAxis_def]
  positivity

/-- Sagitta-form expression for `ellipseMajorAxis`. -/
theorem ellipseMajorAxis_eq_sagitta {l e f : ℝ} (hl : l ≠ 0) (he1 : 1 - e ^ 2 ≠ 0)
    (hf : f ≠ 0) :
    ellipseMajorAxis l e (l / f) = l ^ 2 / (8 * f * (1 - e ^ 2)) + f / 2 := by
  rw [ellipseMajorAxis_def]
  field_simp [hl, he1, hf]
  ring

/-- Axis offset expression for `ellipseCenter`. -/
theorem ellipseCenter_eq_axis (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    ellipseCenter A B n e f =
      chordMidpoint A B + (f - ellipseMajorAxis (dist A B) e (dist A B / f)) • n := by
  rw [ellipseCenter_def, sagittaPoint_def]
  module

/-- For `0 < l`, `0 < e < 1`, and `0 < k`, positivity of the focal-axis chord offset
`ellipseChordOffset l e k` is equivalent to `2 * √(1 - e ^ 2) < k`. -/
theorem ellipseChordOffset_pos_iff {l e k : ℝ} (hl : 0 < l) (he0 : 0 < e) (he1 : e < 1)
    (hk : 0 < k) :
    0 < ellipseChordOffset l e k ↔ 2 * Real.sqrt (1 - e ^ 2) < k := by
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have hden : 0 < 8 * k * (1 - e ^ 2) := by positivity
  rw [ellipseChordOffset_def, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hl, sub_pos]
  refine ⟨fun h ↦ ?_, sq_gt_of_two_mul_sqrt_lt' h1e.le⟩
  have hsq : (2 * Real.sqrt (1 - e ^ 2)) ^ 2 < k ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1e.le]
    linarith
  nlinarith [Real.sqrt_nonneg (1 - e ^ 2)]

/-- Source equivalence (`Pythagorean_conics_MJVG.tex`, lines 144–145): for `0 < l`, `0 < f`,
and `0 < e < 1`, positivity `m > 0` is equivalent to `b / a < (l / 2) / f`. -/
theorem ellipseChordOffset_pos_iff_ratio {l e f : ℝ} (hl : 0 < l) (he0 : 0 < e) (he1 : e < 1)
    (hf : 0 < f) :
    0 < ellipseChordOffset l e (l / f) ↔
      ellipseMinorAxis l e (l / f) / ellipseMajorAxis l e (l / f) < (l / 2) / f := by
  have hk : 0 < l / f := div_pos hl hf
  have ha : 0 < ellipseMajorAxis l e (l / f) := ellipseMajorAxis_pos hl he0 he1 hk
  rw [ellipseChordOffset_pos_iff hl he0 he1 hk, ellipseMinorAxis_def,
    mul_div_cancel_left₀ _ ha.ne', lt_div_iff₀ hf, lt_div_iff₀ hf]
  constructor <;> intro h <;> linarith

/-- Canonical axis-aligned quadratic equation for a focal-axis ellipse with center `C` and
semi-major axis `a > 0` along unit vector `n` (`0 < e < 1`). -/
theorem mem_focalEllipse_iff {C n u Q : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (hu : ‖u‖ = 1) (hnu : ⟪n, u⟫_ℝ = 0) {a e : ℝ} (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1) :
    Q ∈ focusDirectrixConic (C + (e * a) • n) (perpLine (C + (a / e) • n) n) e ↔
      ⟪Q - C, n⟫_ℝ ^ 2 / a ^ 2 + ⟪Q - C, u⟫_ℝ ^ 2 / (a ^ 2 * (1 - e ^ 2)) = 1 := by
  rw [mem_focusDirectrixConic_iff_ellipse hn ha he0 he1, ortho_rot90_inner_sq hn hu hnu]

/-- Incidence of `A`, `B`, and `sagittaPoint A B n f` on the focal-axis symmetric ellipse for any
`0 < e < 1` and `0 < f`. -/
theorem ellipseConic_mem_of_pos {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) :
    let F := ellipseFocus A B n e f
    let L := ellipseDirectrix A B n e f
    A ∈ focusDirectrixConic F L e ∧ B ∈ focusDirectrixConic F L e ∧
      sagittaPoint A B n f ∈ focusDirectrixConic F L e := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  set a := ellipseMajorAxis (dist A B) e (dist A B / f)
  have ha := ellipseMajorAxis_pos hl he0 he1 (div_pos hl hf)
  obtain ⟨⟨hAn, hAu⟩, ⟨hBn, hBu⟩, ⟨hSn, hSu⟩⟩ :=
    inner_endpoints_sub_chordAxis hAB hn horth f (f - a)
  rw [ellipseFocus_def, ellipseDirectrix_def, ellipseCenter_eq_axis]
  set C := chordMidpoint A B + (f - a) • n
  have hEnd : ∀ {Q}, ⟪Q - C, n⟫_ℝ = -(f - a) →
      ⟪Q - C, chordUnitDir A B⟫_ℝ ^ 2 = (dist A B / 2) ^ 2 →
        Q ∈ focusDirectrixConic (C + (e * a) • n) (perpLine (C + (a / e) • n) n) e := by
    intro Q hQn hQu
    rw [mem_focalEllipse_iff hn hu hun ha he0 he1, hQn, neg_sq, hQu]
    dsimp only [a]
    rw [ellipseMajorAxis_eq_sagitta hl.ne' h1e.ne' hf.ne']
    field_simp [hf.ne', h1e.ne']
    ring
  refine ⟨hEnd hAn (by rw [hAu, neg_sq]), hEnd hBn (by rw [hBu]), ?_⟩
  rw [mem_focalEllipse_iff hn hu hun ha he0 he1, hSn, hSu]
  field_simp [pow_ne_zero 2 ha.ne', h1e.ne']
  ring

/-- Under `k > 2 * √(1 - e ^ 2)`, the focal-axis ellipse has `0 < a, b, m`, `a = m + f`, and
passes through `A`, `B`, and `sagittaPoint A B n f`. -/
theorem ellipseConic_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f)
    (hk : 2 * Real.sqrt (1 - e ^ 2) < dist A B / f) :
    let a := ellipseMajorAxis (dist A B) e (dist A B / f)
    let b := ellipseMinorAxis (dist A B) e (dist A B / f)
    let m := ellipseChordOffset (dist A B) e (dist A B / f)
    let F := ellipseFocus A B n e f
    let L := ellipseDirectrix A B n e f
    0 < a ∧ 0 < b ∧ 0 < m ∧ a = m + f ∧ A ∈ focusDirectrixConic F L e ∧
      B ∈ focusDirectrixConic F L e ∧ sagittaPoint A B n f ∈ focusDirectrixConic F L e := by
  have hl := dist_pos.mpr hAB
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have ha_pos := ellipseMajorAxis_pos hl he0 he1 (div_pos hl hf)
  obtain ⟨hA, hB, hS⟩ := ellipseConic_mem_of_pos hAB hn horth he0 he1 hf
  refine ⟨ha_pos, mul_pos ha_pos (Real.sqrt_pos.mpr h1e), ?_, ?_, hA, hB, hS⟩
  · rw [ellipseChordOffset_def]
    have := sub_pos.mpr (sq_gt_of_two_mul_sqrt_lt' h1e.le hk)
    have := div_pos hl hf
    positivity
  · rw [ellipseMajorAxis_def, ellipseChordOffset_def]
    field_simp [hl.ne', h1e.ne', hf.ne']
    ring

/-- Reflection `chordPerpReflect A B n` preserves the focal-axis symmetric ellipse. -/
theorem ellipseConic_symm {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f)
    {Q : EuclideanSpace ℝ (Fin 2)} :
    Q ∈ focusDirectrixConic (ellipseFocus A B n e f) (ellipseDirectrix A B n e f) e →
      chordPerpReflect A B n Q ∈
        focusDirectrixConic (ellipseFocus A B n e f) (ellipseDirectrix A B n e f) e := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have ha := ellipseMajorAxis_pos hl he0 he1 (div_pos hl hf)
  obtain ⟨hRn, hRu⟩ := inner_chordPerpReflect_sub_axis hAB hn horth
    (f - ellipseMajorAxis (dist A B) e (dist A B / f)) Q
  rw [ellipseFocus_def, ellipseDirectrix_def, mem_focalEllipse_iff hn hu hun ha he0 he1,
    mem_focalEllipse_iff hn hu hun ha he0 he1, ellipseCenter_eq_axis, hRn, hRu, neg_sq]
  exact id

/-- Uniqueness of the semi-major axis `a' > 0` among focal-axis ellipses of eccentricity `e` with
vertex `sagittaPoint A B n f` passing through `A`. -/
theorem ellipseConic_unique {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f a' : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f)
    (ha' : 0 < a')
    (hA : A ∈ focusDirectrixConic ((sagittaPoint A B n f - a' • n) + (e * a') • n)
      (perpLine ((sagittaPoint A B n f - a' • n) + (a' / e) • n) n) e) :
    a' = ellipseMajorAxis (dist A B) e (dist A B / f) := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  obtain ⟨⟨hAn, hAu⟩, _, _⟩ := inner_endpoints_sub_chordAxis hAB hn horth f (f - a')
  rw [mem_focalEllipse_iff hn hu hun ha' he0 he1,
    show sagittaPoint A B n f - a' • n = chordMidpoint A B + (f - a') • n by
      rw [sagittaPoint_def]; module,
    hAn, hAu] at hA
  rw [ellipseMajorAxis_eq_sagitta hl.ne' h1e.ne' hf.ne']
  field_simp [pow_ne_zero 2 ha'.ne', h1e.ne'] at hA
  field_simp [hf.ne', h1e.ne']
  linarith

/-- Semi-minor axis of the non-focal-axis symmetric ellipse. -/
noncomputable def nonfocalEllipseMinorAxis (l e k : ℝ) : ℝ :=
  l * (k * (1 - e ^ 2) / 8 + 1 / (2 * k))

/-- Definitional unfolding of `nonfocalEllipseMinorAxis`. -/
theorem nonfocalEllipseMinorAxis_def (l e k : ℝ) :
    nonfocalEllipseMinorAxis l e k = l * (k * (1 - e ^ 2) / 8 + 1 / (2 * k)) :=
  rfl

/-- Semi-major axis of the non-focal-axis symmetric ellipse. -/
noncomputable def nonfocalEllipseMajorAxis (l e k : ℝ) : ℝ :=
  nonfocalEllipseMinorAxis l e k / Real.sqrt (1 - e ^ 2)

/-- Definitional unfolding of `nonfocalEllipseMajorAxis`. -/
theorem nonfocalEllipseMajorAxis_def (l e k : ℝ) :
    nonfocalEllipseMajorAxis l e k = nonfocalEllipseMinorAxis l e k / Real.sqrt (1 - e ^ 2) :=
  rfl

/-- Center of the non-focal-axis symmetric ellipse with minor vertex `sagittaPoint A B n f`. -/
noncomputable def nonfocalEllipseCenter (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sagittaPoint A B n f - nonfocalEllipseMinorAxis (dist A B) e (dist A B / f) • n

/-- Definitional unfolding of `nonfocalEllipseCenter`. -/
theorem nonfocalEllipseCenter_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    nonfocalEllipseCenter A B n e f =
      sagittaPoint A B n f - nonfocalEllipseMinorAxis (dist A B) e (dist A B / f) • n :=
  rfl

/-- Focus of the non-focal-axis symmetric ellipse with minor vertex `sagittaPoint A B n f`. -/
noncomputable def nonfocalEllipseFocus (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  nonfocalEllipseCenter A B n e f +
    (e * nonfocalEllipseMajorAxis (dist A B) e (dist A B / f)) • chordUnitDir A B

/-- Definitional unfolding of `nonfocalEllipseFocus`. -/
theorem nonfocalEllipseFocus_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    nonfocalEllipseFocus A B n e f = nonfocalEllipseCenter A B n e f +
      (e * nonfocalEllipseMajorAxis (dist A B) e (dist A B / f)) • chordUnitDir A B :=
  rfl

/-- Directrix of the non-focal-axis symmetric ellipse with vertex `sagittaPoint A B n f`. -/
noncomputable def nonfocalEllipseDirectrix (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (nonfocalEllipseCenter A B n e f +
    (nonfocalEllipseMajorAxis (dist A B) e (dist A B / f) / e) • chordUnitDir A B)
    (chordUnitDir A B)

/-- Definitional unfolding of `nonfocalEllipseDirectrix`. -/
theorem nonfocalEllipseDirectrix_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    nonfocalEllipseDirectrix A B n e f = perpLine (nonfocalEllipseCenter A B n e f +
      (nonfocalEllipseMajorAxis (dist A B) e (dist A B / f) / e) • chordUnitDir A B)
      (chordUnitDir A B) :=
  rfl

/-- Positivity of `nonfocalEllipseMinorAxis` for `0 < l`, `-1 < e < 1`, and `0 < k`. -/
theorem nonfocalEllipseMinorAxis_pos {l e k : ℝ} (hl : 0 < l) (he1 : e < 1)
    (he_neg : -1 < e) (hk : 0 < k) : 0 < nonfocalEllipseMinorAxis l e k := by
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  rw [nonfocalEllipseMinorAxis_def]
  positivity

/-- Sagitta-form expression for `nonfocalEllipseMinorAxis`. -/
theorem nonfocalEllipseMinorAxis_eq_sagitta {l e f : ℝ} (hl : l ≠ 0) (hf : f ≠ 0) :
    nonfocalEllipseMinorAxis l e (l / f) = l ^ 2 * (1 - e ^ 2) / (8 * f) + f / 2 := by
  rw [nonfocalEllipseMinorAxis_def]
  field_simp [hl, hf]

/-- Axis offset expression for `nonfocalEllipseCenter`. -/
theorem nonfocalEllipseCenter_eq_axis (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    nonfocalEllipseCenter A B n e f =
      chordMidpoint A B + (f - nonfocalEllipseMinorAxis (dist A B) e (dist A B / f)) • n := by
  rw [nonfocalEllipseCenter_def, sagittaPoint_def]
  module

/-- Canonical axis-aligned quadratic equation for a non-focal-axis ellipse with center `C` and
semi-minor axis `b > 0` along `n` (`0 < e < 1`). -/
theorem mem_nonfocalEllipse_iff {C n u Q : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (hu : ‖u‖ = 1) (hun : ⟪n, u⟫_ℝ = 0) {b e : ℝ} (hb : 0 < b) (he0 : 0 < e) (he1 : e < 1) :
    Q ∈ focusDirectrixConic (C + (e * (b / Real.sqrt (1 - e ^ 2))) • u)
        (perpLine (C + ((b / Real.sqrt (1 - e ^ 2)) / e) • u) u) e ↔
      ⟪Q - C, u⟫_ℝ ^ 2 * (1 - e ^ 2) / b ^ 2 + ⟪Q - C, n⟫_ℝ ^ 2 / b ^ 2 = 1 := by
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  rw [mem_focusDirectrixConic_iff_ellipse hu (div_pos hb (Real.sqrt_pos.mpr h1e)) he0 he1,
    ortho_rot90_inner_sq hu hn (by rw [real_inner_comm, hun]), div_pow, Real.sq_sqrt h1e.le,
    show b ^ 2 / (1 - e ^ 2) * (1 - e ^ 2) = b ^ 2 by field_simp [h1e.ne'],
    show ⟪Q - C, u⟫_ℝ ^ 2 / (b ^ 2 / (1 - e ^ 2)) =
      ⟪Q - C, u⟫_ℝ ^ 2 * (1 - e ^ 2) / b ^ 2 by field_simp [pow_ne_zero 2 hb.ne', h1e.ne']]

/-- For `0 < e < 1` and `0 < f`, the non-focal-axis ellipse has `0 < b, a` and contains `A`, `B`,
and `sagittaPoint A B n f`. -/
theorem nonfocalEllipseConic_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) :
    let b := nonfocalEllipseMinorAxis (dist A B) e (dist A B / f)
    let a := nonfocalEllipseMajorAxis (dist A B) e (dist A B / f)
    let F := nonfocalEllipseFocus A B n e f
    let L := nonfocalEllipseDirectrix A B n e f
    0 < b ∧ 0 < a ∧ A ∈ focusDirectrixConic F L e ∧ B ∈ focusDirectrixConic F L e ∧
      sagittaPoint A B n f ∈ focusDirectrixConic F L e := by
  intro b
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have hb := nonfocalEllipseMinorAxis_pos hl he1 (by linarith) (div_pos hl hf)
  obtain ⟨⟨hAn, hAu⟩, ⟨hBn, hBu⟩, ⟨hSn, hSu⟩⟩ :=
    inner_endpoints_sub_chordAxis hAB hn horth f (f - b)
  rw [nonfocalEllipseFocus_def, nonfocalEllipseDirectrix_def, nonfocalEllipseMajorAxis_def,
    nonfocalEllipseCenter_eq_axis]
  set C := chordMidpoint A B + (f - b) • n
  have hEnd : ∀ {Q}, ⟪Q - C, n⟫_ℝ = -(f - b) →
      ⟪Q - C, chordUnitDir A B⟫_ℝ ^ 2 = (dist A B / 2) ^ 2 →
        Q ∈ focusDirectrixConic
          (C + (e * (b / Real.sqrt (1 - e ^ 2))) • chordUnitDir A B)
          (perpLine (C + ((b / Real.sqrt (1 - e ^ 2)) / e) • chordUnitDir A B)
            (chordUnitDir A B)) e := by
    intro Q hQn hQu
    rw [mem_nonfocalEllipse_iff hn hu hun hb he0 he1, hQu, hQn, neg_sq]
    dsimp only [b]
    rw [nonfocalEllipseMinorAxis_eq_sagitta hl.ne' hf.ne']
    field_simp [hf.ne']
    ring
  refine ⟨hb, div_pos hb (Real.sqrt_pos.mpr h1e), hEnd hAn (by rw [hAu, neg_sq]),
    hEnd hBn (by rw [hBu]), ?_⟩
  rw [mem_nonfocalEllipse_iff hn hu hun hb he0 he1, hSn, hSu]
  field_simp [pow_ne_zero 2 hb.ne']
  ring

/-- Reflection `chordPerpReflect A B n` preserves the non-focal-axis symmetric ellipse. -/
theorem nonfocalEllipseConic_symm {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f)
    {Q : EuclideanSpace ℝ (Fin 2)} :
    Q ∈ focusDirectrixConic (nonfocalEllipseFocus A B n e f)
        (nonfocalEllipseDirectrix A B n e f) e →
      chordPerpReflect A B n Q ∈ focusDirectrixConic (nonfocalEllipseFocus A B n e f)
        (nonfocalEllipseDirectrix A B n e f) e := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have hb := nonfocalEllipseMinorAxis_pos hl he1 (by linarith) (div_pos hl hf)
  obtain ⟨hRn, hRu⟩ := inner_chordPerpReflect_sub_axis hAB hn horth
    (f - nonfocalEllipseMinorAxis (dist A B) e (dist A B / f)) Q
  rw [nonfocalEllipseFocus_def, nonfocalEllipseDirectrix_def, nonfocalEllipseMajorAxis_def,
    mem_nonfocalEllipse_iff hn hu hun hb he0 he1, mem_nonfocalEllipse_iff hn hu hun hb he0 he1,
    nonfocalEllipseCenter_eq_axis, hRn, hRu, neg_sq]
  exact id

/-- Uniqueness of `b' > 0` among non-focal-axis ellipses of eccentricity `e` through `S` and `A`. -/
theorem nonfocalEllipseConic_unique {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f b' : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f)
    (hb' : 0 < b')
    (hA : A ∈ focusDirectrixConic
      ((sagittaPoint A B n f - b' • n) + (e * (b' / Real.sqrt (1 - e ^ 2))) • chordUnitDir A B)
      (perpLine ((sagittaPoint A B n f - b' • n) +
        ((b' / Real.sqrt (1 - e ^ 2)) / e) • chordUnitDir A B) (chordUnitDir A B)) e) :
    b' = nonfocalEllipseMinorAxis (dist A B) e (dist A B / f) := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  obtain ⟨⟨hAn, hAu⟩, _, _⟩ := inner_endpoints_sub_chordAxis hAB hn horth f (f - b')
  rw [mem_nonfocalEllipse_iff hn hu hun hb' he0 he1,
    show sagittaPoint A B n f - b' • n = chordMidpoint A B + (f - b') • n by
      rw [sagittaPoint_def]; module,
    hAn, hAu] at hA
  rw [nonfocalEllipseMinorAxis_eq_sagitta hl.ne' hf.ne']
  field_simp [pow_ne_zero 2 hb'.ne'] at hA
  field_simp [hf.ne']
  linarith

end EllipseConic

end Papers.arxiv_2511_00007
