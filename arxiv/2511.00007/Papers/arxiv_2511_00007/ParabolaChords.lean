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
# Symmetric Parabolas on a Euclidean Chord (`e = 1`)

Formalization under standard Lean axioms of the symmetric parabolic arc (`e = 1`) constructed on
a Euclidean chord `[A, B]` with sagitta `f > 0` along unit normal `n`: focus, directrix,
incidence, perpendicular-bisector reflection symmetry, synthetic tangent-circle construction
(Figure 3), axis-free uniqueness among reflection-symmetric parabolas, and a concrete witness.

## Main declarations

* `parabolaFocalParam`, `parabolaFocalParam_pos`, `parabolaFocus`, `parabolaDirectrix`.
* `parabolaConic_mem`, `parabolaConic_symm`, `parabolaConic_unique`.
* `parabolaFocus_tangent_circle`, `parabolaFocus_of_tangent_circle`,
  `parabolaFocus_of_tangent_circle_axis`, `parabolaConic_symm_unique`.
* `parabolaConic_witness`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.1 (`\label{unicidad}`, parabolic case `e = 1`, Fig. 3).

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

section ParabolaConic

/-- Focus--directrix parameter `l * k / 8` of the symmetric parabola on `[A, B]`. -/
noncomputable def parabolaFocalParam (l k : ℝ) : ℝ :=
  l * k / 8

/-- Definitional unfolding of `parabolaFocalParam`. -/
theorem parabolaFocalParam_def (l k : ℝ) :
    parabolaFocalParam l k = l * k / 8 :=
  rfl

/-- Positivity of `parabolaFocalParam l k` for `0 < l` and `0 < k`. -/
theorem parabolaFocalParam_pos {l k : ℝ} (hl : 0 < l) (hk : 0 < k) :
    0 < parabolaFocalParam l k := by
  rw [parabolaFocalParam_def]
  positivity

/-- Focus of the symmetric parabola with vertex `sagittaPoint A B n f`. -/
noncomputable def parabolaFocus (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sagittaPoint A B n f - (parabolaFocalParam (dist A B) (dist A B / f) / 2) • n

/-- Definitional unfolding of `parabolaFocus`. -/
theorem parabolaFocus_def (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    parabolaFocus A B n f =
      sagittaPoint A B n f - (parabolaFocalParam (dist A B) (dist A B / f) / 2) • n :=
  rfl

/-- Directrix of the symmetric parabola with vertex `sagittaPoint A B n f`. -/
noncomputable def parabolaDirectrix (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (sagittaPoint A B n f + (parabolaFocalParam (dist A B) (dist A B / f) / 2) • n) n

/-- Definitional unfolding of `parabolaDirectrix`. -/
theorem parabolaDirectrix_def (A B n : EuclideanSpace ℝ (Fin 2)) (f : ℝ) :
    parabolaDirectrix A B n f =
      perpLine (sagittaPoint A B n f + (parabolaFocalParam (dist A B) (dist A B / f) / 2) • n) n :=
  rfl

private lemma mem_parabola_iff_quad {S n u Q : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (hu : ‖u‖ = 1) (hnu : ⟪n, u⟫_ℝ = 0) (p' : ℝ) :
    Q ∈ focusDirectrixConic (S - p' • n) (perpLine (S + p' • n) n) 1 ↔
      ⟪Q - S, u⟫_ℝ ^ 2 = 4 * p' * (-⟪Q - S, n⟫_ℝ) := by
  have hnu' : ‖-n‖ = 1 := by simpa using hn
  have hrot_sq : ⟪Q - S, rot90 (-n)⟫_ℝ ^ 2 = ⟪Q - S, u⟫_ℝ ^ 2 := by
    have h1 := eq_inner_smul_add_rot90_of_norm_eq_one hnu' u
    have h2 := norm_sq_eq_inner_sq_add_inner_rot90_sq hnu' u
    have horth : ⟪-n, u⟫_ℝ = 0 := by rw [inner_neg_left, hnu, neg_zero]
    rw [real_inner_comm, horth, zero_smul, zero_add] at h1
    rw [hu, one_pow, real_inner_comm, horth, zero_pow two_ne_zero, zero_add] at h2
    conv_rhs => rw [h1]
    rw [real_inner_smul_right, mul_pow, ← h2, one_mul]
  rw [← perpLine_neg (S + p' • n) n, show S - p' • n = S + p' • (-n) by module,
    show S + p' • n = S - p' • (-n) by module, mem_focusDirectrixConic_iff_parabola hnu' p',
    hrot_sq, inner_neg_right]

/-- The symmetric parabola (`f > 0`) has `0 < p` and passes through `A`, `B`, and vertex `S`. -/
theorem parabolaConic_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) :
    let p := parabolaFocalParam (dist A B) (dist A B / f)
    let F := parabolaFocus A B n f
    let L := parabolaDirectrix A B n f
    0 < p ∧ A ∈ focusDirectrixConic F L 1 ∧ B ∈ focusDirectrixConic F L 1 ∧
      sagittaPoint A B n f ∈ focusDirectrixConic F L 1 := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  obtain ⟨⟨hAn, hAu⟩, ⟨hBn, hBu⟩, _⟩ := inner_endpoints_sub_chordAxis hAB hn horth f f
  rw [parabolaFocus_def, parabolaDirectrix_def]
  refine ⟨parabolaFocalParam_pos hl (div_pos hl hf), ?_, ?_, ?_⟩
  · rw [mem_parabola_iff_quad hn hu hun, sagittaPoint_def, hAn, hAu, parabolaFocalParam_def]
    field_simp [hf.ne']
    ring
  · rw [mem_parabola_iff_quad hn hu hun, sagittaPoint_def, hBn, hBu, parabolaFocalParam_def]
    field_simp [hf.ne']
    ring
  · rw [mem_parabola_iff_quad hn hu hun, sub_self, inner_zero_left, inner_zero_left]
    ring

/-- Reflection `chordPerpReflect A B n` preserves the symmetric parabola. -/
theorem parabolaConic_symm {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) (f : ℝ) {Q : EuclideanSpace ℝ (Fin 2)} :
    Q ∈ focusDirectrixConic (parabolaFocus A B n f) (parabolaDirectrix A B n f) 1 →
      chordPerpReflect A B n Q ∈
        focusDirectrixConic (parabolaFocus A B n f) (parabolaDirectrix A B n f) 1 := by
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  obtain ⟨hRn, hRu⟩ := inner_chordPerpReflect_sub_axis hAB hn horth f Q
  rw [parabolaFocus_def, parabolaDirectrix_def, mem_parabola_iff_quad hn hu hun,
    mem_parabola_iff_quad hn hu hun, sagittaPoint_def, hRn, hRu, neg_sq]
  exact id

/-- Uniqueness of the symmetric parabola with vertex `sagittaPoint A B n f` passing through `A`. -/
theorem parabolaConic_unique {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {f p' : ℝ} (hf : 0 < f)
    (hA : A ∈ focusDirectrixConic (sagittaPoint A B n f - p' • n)
      (perpLine (sagittaPoint A B n f + p' • n) n) 1) :
    p' = parabolaFocalParam (dist A B) (dist A B / f) / 2 := by
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  obtain ⟨⟨hAn, hAu⟩, _, _⟩ := inner_endpoints_sub_chordAxis hAB hn horth f f
  rw [mem_parabola_iff_quad hn hu hun, sagittaPoint_def, hAn, hAu] at hA
  rw [parabolaFocalParam_def]
  field_simp [hf.ne']
  linarith

/-- Synthetic tangent-circle construction of the parabola focus: the circle centered at
`F = parabolaFocus A B n f` of radius `R = dist F S` is tangent to the vertex tangent line
`perpLine S n` at `S` and externally tangent to the circles of radius `f` centered at `B` and `A`
(`dist F B = R + f` and `dist F A = R + f`). -/
theorem parabolaFocus_tangent_circle {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {f : ℝ} (hf : 0 < f) :
    let S := sagittaPoint A B n f
    let F := parabolaFocus A B n f
    Metric.infDist F (perpLine S n : Set (EuclideanSpace ℝ (Fin 2))) = dist F S ∧
      dist F B = dist F S + f ∧ dist F A = dist F S + f := by
  intro S F
  have hl := dist_pos.mpr hAB
  set R := parabolaFocalParam (dist A B) (dist A B / f) / 2
  have hR_pos : 0 < R := div_pos (parabolaFocalParam_pos hl (div_pos hl hf)) zero_lt_two
  have hFS_vec : F - S = (-R) • n := by
    dsimp only [F, S, R]
    rw [parabolaFocus_def]
    module
  have hdist_FS : dist F S = R := by
    rw [dist_eq_norm, hFS_vec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos, hn, mul_one]
  have hinf : Metric.infDist F (perpLine S n : Set (EuclideanSpace ℝ (Fin 2))) = dist F S := by
    rw [infDist_perpLine_eq hn, hFS_vec, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, abs_neg, abs_of_pos hR_pos, hdist_FS]
  have hR_eq : R = dist A B ^ 2 / (16 * f) := by
    dsimp only [R]
    rw [parabolaFocalParam_def]
    field_simp [hf.ne']
    ring
  have hdist_pt : ∀ P : EuclideanSpace ℝ (Fin 2),
      ⟪P - S, n⟫_ℝ = -f → ⟪P - S, chordUnitDir A B⟫_ℝ ^ 2 = (dist A B / 2) ^ 2 →
        dist F P = R + f := by
    intro P hPn hPu
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_eq_norm, show F - P = -(P - S) + (F - S) by module, hFS_vec,
      show -(P - S) + (-R) • n = -(P - S + R • n) by module, norm_neg,
      show P - S + R • n = (⟪P - S, n⟫_ℝ + R) • n + ⟪P - S, chordUnitDir A B⟫_ℝ •
        chordUnitDir A B by
        have hdecomp : P - S = ⟪P - S, n⟫_ℝ • n + ⟪P - S, chordUnitDir A B⟫_ℝ •
            chordUnitDir A B :=
          ortho_decomp hn (norm_chordUnitDir hAB) (inner_chordUnitDir_eq_zero horth) (P - S)
        conv_lhs => rw [hdecomp]
        module,
      norm_sq_chordFrame_lincomb hAB hn horth, hPn, hPu, hR_eq]
    field_simp [hf.ne']
    ring
  obtain ⟨⟨hAn, hAu⟩, ⟨hBn, hBu⟩, _⟩ := inner_endpoints_sub_chordAxis hAB hn horth f f
  rw [← sagittaPoint_def] at hAn hAu hBn hBu
  refine ⟨hinf, ?_, ?_⟩
  · rw [hdist_FS]
    exact hdist_pt B hBn (by rw [hBu])
  · rw [hdist_FS]
    exact hdist_pt A hAn (by rw [hAu, neg_sq])

/-- Converse of the synthetic tangent-circle construction: a point `F' = S - R' • n` on the
perpendicular bisector satisfying `dist F' B = R' + f` has `R' = parabolaFocalParam l k / 2`. -/
theorem parabolaFocus_of_tangent_circle {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {f R' : ℝ} (hf : 0 < f)
    (hdist : dist (sagittaPoint A B n f - R' • n) B = R' + f) :
    R' = parabolaFocalParam (dist A B) (dist A B / f) / 2 ∧
      sagittaPoint A B n f - R' • n = parabolaFocus A B n f := by
  have hl := dist_pos.mpr hAB
  have hsq : dist (sagittaPoint A B n f - R' • n) B ^ 2 = (R' + f) ^ 2 := by rw [hdist]
  have hvec : sagittaPoint A B n f - R' • n - B =
      (f - R') • n + (-(dist A B / 2)) • chordUnitDir A B := by
    rw [sagittaPoint_def]
    nth_rw 2 [right_eq_chordMidpoint_add hAB]
    module
  rw [dist_eq_norm, hvec, norm_sq_chordFrame_lincomb hAB hn horth, neg_sq] at hsq
  have hR' : R' = parabolaFocalParam (dist A B) (dist A B / f) / 2 := by
    rw [parabolaFocalParam_def]
    field_simp [hf.ne']
    linarith
  exact ⟨hR', by rw [hR', parabolaFocus_def]⟩

/-- Full converse of the synthetic tangent-circle construction (Figure 3): any point
`F' = sagittaPoint A B n f + y • n` on the perpendicular bisector whose circle tangent to the
vertex tangent line `perpLine (sagittaPoint A B n f) n` (radius `|y|`) is externally or internally
tangent to the circle centered at `B` of radius `f` satisfies `y = -(parabolaFocalParam (dist A B)
(dist A B / f) / 2)` and `F' = parabolaFocus A B n f`. -/
theorem parabolaFocus_of_tangent_circle_axis {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {f y : ℝ} (hf : 0 < f)
    (htan : dist (sagittaPoint A B n f + y • n) B = |y| + f ∨
      dist (sagittaPoint A B n f + y • n) B = |(|y| - f)|) :
    y = -(parabolaFocalParam (dist A B) (dist A B / f) / 2) ∧
      sagittaPoint A B n f + y • n = parabolaFocus A B n f := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hvec : sagittaPoint A B n f + y • n - B =
      (f + y) • n + (-(dist A B / 2)) • chordUnitDir A B := by
    rw [sagittaPoint_def]
    nth_rw 2 [right_eq_chordMidpoint_add hAB]
    module
  have hsq : dist (sagittaPoint A B n f + y • n) B ^ 2 = (f + y) ^ 2 + (dist A B / 2) ^ 2 := by
    rw [dist_eq_norm, hvec, norm_sq_chordFrame_lincomb hAB hn horth, neg_sq]
  have hstrict : (f + y) ^ 2 < dist (sagittaPoint A B n f + y • n) B ^ 2 := by
    rw [hsq]
    have hpos : 0 < (dist A B / 2) ^ 2 := by positivity
    linarith
  rcases htan with hext | hint
  · have hy_neg : y < 0 := by
      by_contra hy_nonneg
      push Not at hy_nonneg
      rw [hext, abs_of_nonneg hy_nonneg] at hstrict
      nlinarith
    have hrewrite : sagittaPoint A B n f + y • n = sagittaPoint A B n f - (-y) • n := by module
    have hdist' : dist (sagittaPoint A B n f - (-y) • n) B = -y + f := by
      rw [← hrewrite, hext, abs_of_neg hy_neg]
    obtain ⟨hR, hF⟩ := parabolaFocus_of_tangent_circle hAB hn horth hf hdist'
    exact ⟨by linarith, by rw [hrewrite, hF]⟩
  · exfalso
    rw [hint, sq_abs] at hstrict
    nlinarith [sq_abs y, neg_le_abs y]

/-- Axis-free uniqueness: any focus--directrix parabola (`e = 1`, `p' ≠ 0`) invariant under
`chordPerpReflect A B n` and passing through `A`, `B`, and `sagittaPoint A B n f` coincides
with `focusDirectrixConic (parabolaFocus A B n f) (parabolaDirectrix A B n f) 1`. -/
theorem parabolaConic_symm_unique {A B n V' u' : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) (hu' : ‖u'‖ = 1) {f p' : ℝ} (hf : 0 < f)
    (hp' : p' ≠ 0)
    (hA : A ∈ focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1)
    (hB : B ∈ focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1)
    (hS : sagittaPoint A B n f ∈
      focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1)
    (hsymm : ∀ Q, Q ∈ focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1 →
      chordPerpReflect A B n Q ∈
        focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1) :
    focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1 =
      focusDirectrixConic (parabolaFocus A B n f) (parabolaDirectrix A B n f) 1 := by
  set M := chordMidpoint A B
  set u := chordUnitDir A B
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ ⟪w, n⟫_ℝ • n - ⟪w, u⟫_ℝ • u
  have hR_apply : ∀ Q : EuclideanSpace ℝ (Fin 2),
      chordPerpReflect A B n Q - V' = (chordPerpReflect A B n V' - V') + L (Q - V') := by
    intro Q
    rw [chordPerpReflect_def, chordPerpReflect_def]
    simp only [L, inner_sub_left]
    module
  have hQ_t : ∀ t : ℝ,
      V' + (t ^ 2 / (4 * p')) • u' + t • rot90 u' ∈
        focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1 := by
    intro t
    rw [mem_focusDirectrixConic_iff_parabola hu' p',
      show V' + (t ^ 2 / (4 * p')) • u' + t • rot90 u' - V' =
        (t ^ 2 / (4 * p')) • u' + t • rot90 u' by module,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_rot90, hu', one_pow,
      inner_self_rot90, real_inner_comm, inner_self_rot90]
    field_simp [hp']
    ring
  set δ := chordPerpReflect A B n V' - V'
  set c₂ := ⟪L u', rot90 u'⟫_ℝ / (4 * p')
  set c₁ := ⟪L (rot90 u'), rot90 u'⟫_ℝ
  set c₀ := ⟪δ, rot90 u'⟫_ℝ
  set d₂ := ⟪L u', u'⟫_ℝ
  set d₁ := 4 * p' * ⟪L (rot90 u'), u'⟫_ℝ
  set d₀ := 4 * p' * ⟪δ, u'⟫_ℝ
  have hpoly : ∀ t : ℝ, (c₂ * t ^ 2 + c₁ * t + c₀) ^ 2 = d₂ * t ^ 2 + d₁ * t + d₀ := by
    intro t
    have hmem := hsymm _ (hQ_t t)
    rw [mem_focusDirectrixConic_iff_parabola hu' p', hR_apply] at hmem
    have hLadd : L (V' + (t ^ 2 / (4 * p')) • u' + t • rot90 u' - V') =
        (t ^ 2 / (4 * p')) • L u' + t • L (rot90 u') := by
      rw [show V' + (t ^ 2 / (4 * p')) • u' + t • rot90 u' - V' =
        (t ^ 2 / (4 * p')) • u' + t • rot90 u' by module]
      simp only [L, inner_add_left, real_inner_smul_left]
      module
    rw [hLadd] at hmem
    have hy : ⟪δ + ((t ^ 2 / (4 * p')) • L u' + t • L (rot90 u')), rot90 u'⟫_ℝ =
        c₂ * t ^ 2 + c₁ * t + c₀ := by
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      dsimp only [c₂, c₁, c₀]
      ring
    have hx : 4 * p' * ⟪δ + ((t ^ 2 / (4 * p')) • L u' + t • L (rot90 u')), u'⟫_ℝ =
        d₂ * t ^ 2 + d₁ * t + d₀ := by
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      dsimp only [d₂, d₁, d₀]
      field_simp [hp']
      ring
    rw [hy, hx] at hmem
    exact hmem
  have hc₂ : c₂ = 0 := by
    have h0 := hpoly 0
    have h1 := hpoly 1
    have hn1 := hpoly (-1)
    have h2 := hpoly 2
    have hn2 := hpoly (-2)
    have hc₂_sq : c₂ ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hc₂_sq
  have hL_orth : ⟪L u', rot90 u'⟫_ℝ = 0 := by
    dsimp only [c₂] at hc₂
    exact (div_eq_zero_iff.mp hc₂).resolve_right (mul_ne_zero (by norm_num) hp')
  have hL_norm : ‖L u'‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have h1 : ‖L u'‖ ^ 2 = ⟪L u', n⟫_ℝ ^ 2 + ⟪L u', u⟫_ℝ ^ 2 := by
      rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hn (L u'), ortho_rot90_inner_sq hn hu hun (L u')]
    obtain ⟨hnL, huL⟩ := inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)
    have hLu' : L u' = ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u := by simp only [L]; module
    rw [← hLu'] at hnL huL
    rw [one_pow, h1, hnL, huL, neg_sq, ← ortho_rot90_inner_sq hn hu hun u',
      ← norm_sq_eq_inner_sq_add_inner_rot90_sq hn u', hu', one_pow]
  have hLu'_eq : L u' = u' ∨ L u' = -u' := by
    have h1 := eq_inner_smul_add_rot90_of_norm_eq_one hu' (L u')
    have h2 := norm_sq_eq_inner_sq_add_inner_rot90_sq hu' (L u')
    rw [hL_orth, zero_smul, add_zero] at h1
    rw [hL_norm, one_pow, hL_orth, zero_pow two_ne_zero, add_zero] at h2
    rcases sq_eq_one_iff.mp h2.symm with hpos | hneg
    · left; rw [h1, hpos, one_smul]
    · right; rw [h1, hneg, neg_one_smul]
  have hu'_cases : u' = n ∨ u' = -n := by
    rcases hLu'_eq with hpos | hneg
    · have hLu_in : ⟪L u', u⟫_ℝ = -⟪u', u⟫_ℝ := by
        have := (inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)).2
        rwa [show ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u = L u' by simp only [L]; module] at this
      have h0 : ⟪u', u⟫_ℝ = 0 := by
        rw [hpos] at hLu_in
        linarith
      have hdecomp := ortho_decomp hn hu hun u'
      rw [h0, zero_smul, add_zero] at hdecomp
      have hsq : ⟪u', n⟫_ℝ ^ 2 = 1 := by
        have hnsq := norm_sq_eq_inner_sq_add_inner_rot90_sq hn u'
        rw [ortho_rot90_inner_sq hn hu hun u', hu', one_pow, h0, zero_pow two_ne_zero,
          add_zero] at hnsq
        exact hnsq.symm
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; rw [hdecomp, h1, one_smul]
      · right; rw [hdecomp, h1, neg_one_smul]
    · exfalso
      have hLn_in : ⟪L u', n⟫_ℝ = ⟪u', n⟫_ℝ := by
        have := (inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)).1
        rwa [show ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u = L u' by simp only [L]; module] at this
      have h0 : ⟪u', n⟫_ℝ = 0 := by
        rw [hneg, inner_neg_left] at hLn_in
        linarith
      have hdecomp := ortho_decomp hn hu hun u'
      rw [h0, zero_smul, zero_add] at hdecomp
      have hsq : ⟪u', u⟫_ℝ ^ 2 = 1 := by
        have hnsq := norm_sq_eq_inner_sq_add_inner_rot90_sq hn u'
        rw [ortho_rot90_inner_sq hn hu hun u', hu', one_pow, h0, zero_pow two_ne_zero,
          zero_add] at hnsq
        exact hnsq.symm
      have hrot_sq : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, rot90 u'⟫_ℝ ^ 2 = ⟪w, n⟫_ℝ ^ 2 :=
        ortho_rot90_inner_sq hu' hn h0
      rw [mem_focusDirectrixConic_iff_parabola hu' p', hrot_sq] at hA hB
      have hun' : ⟪chordUnitDir A B, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hun
      have hAn_eq : ⟪A - V', n⟫_ℝ = ⟪B - V', n⟫_ℝ := by
        rw [show A - V' = (M - V') - (dist A B / 2) • chordUnitDir A B by
            nth_rw 1 [left_eq_chordMidpoint_sub hAB]; module,
          show B - V' = (M - V') + (dist A B / 2) • chordUnitDir A B by
            nth_rw 1 [right_eq_chordMidpoint_add hAB]; module,
          inner_sub_left, inner_add_left, real_inner_smul_left, hun']
        ring
      have hdiff : 4 * p' * ⟪A - B, u'⟫_ℝ = 0 := by
        have hsub : ⟪A - B, u'⟫_ℝ = ⟪A - V', u'⟫_ℝ - ⟪B - V', u'⟫_ℝ := by
          rw [← inner_sub_left, show (A - V') - (B - V') = A - B by module]
        rw [hsub]
        rw [hAn_eq] at hA
        linarith
      have hABu' : ⟪A - B, u'⟫_ℝ = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hp')
      have hAB_eq : A - B = (-dist A B) • u := by
        dsimp only [u]
        rw [chordUnitDir_def, smul_smul, neg_mul, mul_inv_cancel₀ (dist_pos.mpr hAB).ne',
          neg_one_smul, neg_sub]
      rw [hAB_eq, hdecomp, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hABu'
      rcases mul_eq_zero.mp hABu' with h1 | h1
      · exact (dist_pos.mpr hAB).ne' (by linarith)
      · rw [h1, zero_pow two_ne_zero] at hsq; norm_num at hsq
  set p₀ : ℝ := ⟪u', n⟫_ℝ * p'
  have hp₀_eq : p' • u' = p₀ • n ∧ perpLine (V' - p' • u') u' = perpLine (V' - p₀ • n) n ∧
      p₀ ≠ 0 := by
    rcases hu'_cases with rfl | rfl
    · dsimp only [p₀]
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
      exact ⟨by module, by simp, by simpa using hp'⟩
    · dsimp only [p₀]
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hn, one_pow]
      refine ⟨by module, ?_, by simpa using hp'⟩
      rw [show V' - p' • (-n) = V' - (-1 * p') • n by module, perpLine_neg]
  obtain ⟨hp₀_smul, hp₀_line, hp₀_ne⟩ := hp₀_eq
  have hP_eq : focusDirectrixConic (V' + p' • u') (perpLine (V' - p' • u') u') 1 =
      focusDirectrixConic (V' + p₀ • n) (perpLine (V' - p₀ • n) n) 1 := by
    rw [hp₀_line, hp₀_smul]
  rw [hP_eq] at hA hB hS ⊢
  have hiff : ∀ Q : EuclideanSpace ℝ (Fin 2),
      Q ∈ focusDirectrixConic (V' + p₀ • n) (perpLine (V' - p₀ • n) n) 1 ↔
        ⟪Q - V', u⟫_ℝ ^ 2 = 4 * p₀ * ⟪Q - V', n⟫_ℝ := by
    intro Q
    rw [mem_focusDirectrixConic_iff_parabola hn p₀, ortho_rot90_inner_sq hn hu hun]
  rw [hiff] at hA hB hS
  obtain ⟨vx, vy, hV'⟩ : ∃ vx vy : ℝ, V' = M + vy • n + vx • u :=
    ⟨⟪V' - M, u⟫_ℝ, ⟪V' - M, n⟫_ℝ, by
      dsimp only [M, u]
      rw [add_assoc, ← ortho_decomp hn hu hun (V' - chordMidpoint A B), add_sub_cancel]⟩
  obtain ⟨⟨hAn0, hAu0⟩, ⟨hBn0, hBu0⟩, ⟨hSn0, hSu0⟩⟩ :=
    inner_endpoints_sub_chordAxis hAB hn horth f vy
  have hun' : ⟪chordUnitDir A B, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hun
  have hcoord : ∀ Q : EuclideanSpace ℝ (Fin 2),
      ⟪Q - V', n⟫_ℝ = ⟪Q - (chordMidpoint A B + vy • n), n⟫_ℝ ∧
        ⟪Q - V', u⟫_ℝ = ⟪Q - (chordMidpoint A B + vy • n), chordUnitDir A B⟫_ℝ - vx := by
    intro Q
    have hQV : Q - V' = (Q - (chordMidpoint A B + vy • n)) - vx • chordUnitDir A B := by
      rw [hV']; dsimp only [M, u]; module
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hQV]
      rw [inner_sub_left, real_inner_smul_left, hun', mul_zero, sub_zero]
    · conv_lhs => rw [hQV]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  rw [(hcoord A).2, (hcoord A).1, hAu0, hAn0] at hA
  rw [(hcoord B).2, (hcoord B).1, hBu0, hBn0] at hB
  have hvx : vx = 0 := by
    have hmul : 2 * dist A B * vx = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (dist_pos.mpr hAB).ne')
  rw [(hcoord (sagittaPoint A B n f)).2, (hcoord (sagittaPoint A B n f)).1, hSu0, hSn0,
    hvx, sub_zero, zero_pow two_ne_zero] at hS
  have hvy : vy = f := by
    have hmul : 4 * p₀ * (f - vy) = 0 := hS.symm
    have hfv : f - vy = 0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hp₀_ne)
    linarith
  have hV'_eq : V' = sagittaPoint A B n f := by
    rw [hV', hvx, zero_smul, add_zero, hvy, sagittaPoint_def]
  have hp₀_val : p₀ = -(parabolaFocalParam (dist A B) (dist A B / f) / 2) := by
    rw [hvx, hvy] at hA
    rw [parabolaFocalParam_def]
    field_simp [hf.ne']
    linarith
  rw [hV'_eq, hp₀_val, neg_smul, ← sub_eq_add_neg, sub_neg_eq_add, parabolaFocus_def,
    parabolaDirectrix_def]

/-- Concrete parabola witness on `((-2, 0), (2, 0))` with `f = 1`, `p = 2`, and focus `(0, 0)`. -/
theorem parabolaConic_witness :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let p := parabolaFocalParam (dist A B) (dist A B / 1)
    let F := parabolaFocus A B n 1
    let L := parabolaDirectrix A B n 1
    p = 2 ∧ F = 0 ∧ A ∈ focusDirectrixConic F L 1 ∧ B ∈ focusDirectrixConic F L 1 ∧
      sagittaPoint A B n 1 ∈ focusDirectrixConic F L 1 := by
  intro A B n p F L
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
  have hp : p = 2 := by
    dsimp only [p]
    rw [parabolaFocalParam_def, hdist]
    norm_num
  obtain ⟨_, hA, hB, hS⟩ := parabolaConic_mem hAB hn horth zero_lt_one
  refine ⟨hp, ?_, hA, hB, hS⟩
  dsimp only [F]
  rw [parabolaFocus_def, sagittaPoint_def,
    show parabolaFocalParam (dist A B) (dist A B / 1) = 2 from hp, hmid, zero_add]
  ext i
  fin_cases i <;> simp [n]

end ParabolaConic

end Papers.arxiv_2511_00007
