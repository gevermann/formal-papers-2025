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

public import Papers.arxiv_2511_00007.ParabolaChords
public import Papers.arxiv_2511_00007.EllipseChords

/-!
# Symmetric Hyperbolas (`e > 1`) and Unified Focal/Directrix Parameters (`e ≥ 0`)

Formalization under standard Lean axioms of the symmetric hyperbolic arc (`e > 1`) constructed on
a Euclidean chord `[A, B]` (`l = dist A B`, sagitta `f > 0`, unit normal `n`) under the sharp
constructibility condition `k = l / f > 2 * √(e² - 1)`, together with the unified focal-offset
and focus--directrix distance formulas across all eccentricities `e ≥ 0`, the hyperbolic sagitta
upper-bound erratum counterexample, and a concrete hyperbola witness.

## Main declarations

* **Symmetric hyperbolas (`e > 1`)**: `hyperbolaTransAxis`, `hyperbolaConjAxis`,
  `hyperbolaChordOffset`, `hyperbolaCenter`, `hyperbolaFocus`, `hyperbolaDirectrix`,
  `hyperbolaTransAxis_pos`, `hyperbolaTransAxis_eq_sagitta`, `hyperbolaCenter_eq_axis`,
  `mem_hyperbola_iff`, `hyperbolaConic_mem`, `hyperbolaConic_symm`, `hyperbolaConic_unique`,
  `hyperbolaConic_symm_unique`.
* **Unified focal/directrix parameters (`e ≥ 0`)**: `focalSymmetricFocusOffset`,
  `focalSymmetricDirectrixDist`, `circleConicCenter_eq_unified`, `ellipseFocus_eq_unified`,
  `parabolaFocus_eq_unified`, `hyperbolaFocus_eq_unified`, `focalSymmetricDirectrixDist_pos`,
  `ellipseDirectrixDist_eq`, `parabolaDirectrixDist_eq`, `hyperbolaDirectrixDist_eq`,
  `ellipseDirectrix_eq_unified`, `parabolaDirectrix_eq_unified`, `hyperbolaDirectrix_eq_unified`.
* **Erratum counterexample & witness**: `errata_hyperbola_sagitta_bound`,
  `hyperbolaConic_witness`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.1 (`\label{unicidad}`, hyperbolic case `e > 1`, Fig. 6) and unified `d * e`
  directrix formulas in the proof of Theorem 2.1 (`\label{teorema}`, lines 285–291, Fig. 8).

## Formalization Notes

* Lemma 2.1 (`\label{unicidad}`, line 171) states `f < l / √(e² - 1) = l / b` for positivity of
  the hyperbolic semi-transverse axis `a > 0`, missing a factor of `2` in the denominator
  (`f < l / (2 * √(e² - 1))`); counterexample in `errata_hyperbola_sagitta_bound`.
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

private lemma sq_gt_of_two_mul_sqrt_lt_hyp {c k : ℝ} (hc : 0 ≤ c) (h : 2 * Real.sqrt c < k) :
    4 * c < k ^ 2 := by
  have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) h
  rw [mul_pow, Real.sq_sqrt hc] at h1
  linarith

section HyperbolaConic

/-- Semi-transverse axis of the symmetric hyperbola. -/
noncomputable def hyperbolaTransAxis (l e k : ℝ) : ℝ :=
  l * (k ^ 2 - 4 * (e ^ 2 - 1)) / (8 * k * (e ^ 2 - 1))

/-- Definitional unfolding of `hyperbolaTransAxis`. -/
theorem hyperbolaTransAxis_def (l e k : ℝ) :
    hyperbolaTransAxis l e k = l * (k ^ 2 - 4 * (e ^ 2 - 1)) / (8 * k * (e ^ 2 - 1)) :=
  rfl

/-- Semi-conjugate axis of the symmetric hyperbola. -/
noncomputable def hyperbolaConjAxis (l e k : ℝ) : ℝ :=
  hyperbolaTransAxis l e k * Real.sqrt (e ^ 2 - 1)

/-- Definitional unfolding of `hyperbolaConjAxis`. -/
theorem hyperbolaConjAxis_def (l e k : ℝ) :
    hyperbolaConjAxis l e k = hyperbolaTransAxis l e k * Real.sqrt (e ^ 2 - 1) :=
  rfl

/-- Distance from the center of the symmetric hyperbola to the chord `[A, B]`. -/
noncomputable def hyperbolaChordOffset (l e k : ℝ) : ℝ :=
  l * (k ^ 2 + 4 * (e ^ 2 - 1)) / (8 * k * (e ^ 2 - 1))

/-- Definitional unfolding of `hyperbolaChordOffset`. -/
theorem hyperbolaChordOffset_def (l e k : ℝ) :
    hyperbolaChordOffset l e k = l * (k ^ 2 + 4 * (e ^ 2 - 1)) / (8 * k * (e ^ 2 - 1)) :=
  rfl

/-- Center of the symmetric hyperbola with vertex `sagittaPoint A B n f`. -/
noncomputable def hyperbolaCenter (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sagittaPoint A B n f + hyperbolaTransAxis (dist A B) e (dist A B / f) • n

/-- Definitional unfolding of `hyperbolaCenter`. -/
theorem hyperbolaCenter_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    hyperbolaCenter A B n e f =
      sagittaPoint A B n f + hyperbolaTransAxis (dist A B) e (dist A B / f) • n :=
  rfl

/-- Focus of the symmetric hyperbola with vertex `sagittaPoint A B n f`. -/
noncomputable def hyperbolaFocus (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  hyperbolaCenter A B n e f - (e * hyperbolaTransAxis (dist A B) e (dist A B / f)) • n

/-- Definitional unfolding of `hyperbolaFocus`. -/
theorem hyperbolaFocus_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    hyperbolaFocus A B n e f =
      hyperbolaCenter A B n e f - (e * hyperbolaTransAxis (dist A B) e (dist A B / f)) • n :=
  rfl

/-- Directrix of the symmetric hyperbola with vertex `sagittaPoint A B n f`. -/
noncomputable def hyperbolaDirectrix (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  perpLine (hyperbolaCenter A B n e f -
    (hyperbolaTransAxis (dist A B) e (dist A B / f) / e) • n) n

/-- Definitional unfolding of `hyperbolaDirectrix`. -/
theorem hyperbolaDirectrix_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    hyperbolaDirectrix A B n e f = perpLine (hyperbolaCenter A B n e f -
      (hyperbolaTransAxis (dist A B) e (dist A B / f) / e) • n) n :=
  rfl

/-- Positivity of `hyperbolaTransAxis` for `0 < l`, `1 < e`, and `2 * √(e ^ 2 - 1) < k`. -/
theorem hyperbolaTransAxis_pos {l e k : ℝ} (hl : 0 < l) (he1 : 1 < e)
    (hk : 2 * Real.sqrt (e ^ 2 - 1) < k) : 0 < hyperbolaTransAxis l e k := by
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  have hk_pos : 0 < k := lt_of_le_of_lt (by positivity) hk
  rw [hyperbolaTransAxis_def]
  have : 0 < k ^ 2 - 4 * (e ^ 2 - 1) := sub_pos.mpr (sq_gt_of_two_mul_sqrt_lt_hyp he2.le hk)
  positivity

/-- Sagitta-form expression for `hyperbolaTransAxis`. -/
theorem hyperbolaTransAxis_eq_sagitta {l e f : ℝ} (hl : l ≠ 0) (he2 : e ^ 2 - 1 ≠ 0)
    (hf : f ≠ 0) :
    hyperbolaTransAxis l e (l / f) = l ^ 2 / (8 * f * (e ^ 2 - 1)) - f / 2 := by
  rw [hyperbolaTransAxis_def]
  field_simp [hl, he2, hf]
  ring

/-- Axis offset expression for `hyperbolaCenter`. -/
theorem hyperbolaCenter_eq_axis (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    hyperbolaCenter A B n e f =
      chordMidpoint A B + (f + hyperbolaTransAxis (dist A B) e (dist A B / f)) • n := by
  rw [hyperbolaCenter_def, sagittaPoint_def]
  module

/-- Canonical axis-aligned quadratic equation for a symmetric hyperbola with center `C` and
semi-transverse axis `a > 0` along unit vector `n` (`1 < e`). -/
theorem mem_hyperbola_iff {C n u Q : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (hu : ‖u‖ = 1) (hnu : ⟪n, u⟫_ℝ = 0) {a e : ℝ} (ha : 0 < a) (he1 : 1 < e) :
    Q ∈ focusDirectrixConic (C - (e * a) • n) (perpLine (C - (a / e) • n) n) e ↔
      ⟪Q - C, n⟫_ℝ ^ 2 / a ^ 2 - ⟪Q - C, u⟫_ℝ ^ 2 / (a ^ 2 * (e ^ 2 - 1)) = 1 := by
  have hnu' : ‖-n‖ = 1 := by simpa using hn
  rw [← perpLine_neg (C - (a / e) • n) n, show C - (e * a) • n = C + (e * a) • (-n) by module,
    show C - (a / e) • n = C + (a / e) • (-n) by module,
    mem_focusDirectrixConic_iff_hyperbola hnu' ha he1,
    ortho_rot90_inner_sq hnu' hu (by rw [inner_neg_left, hnu, neg_zero]) (Q - C),
    inner_neg_right, neg_sq]

/-- Under `k > 2 * √(e ^ 2 - 1)`, the symmetric hyperbola has `0 < a, b`, `m = a + f`, and passes
through `A`, `B`, and `sagittaPoint A B n f`. -/
theorem hyperbolaConic_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he1 : 1 < e) (hf : 0 < f)
    (hk : 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    let a := hyperbolaTransAxis (dist A B) e (dist A B / f)
    let b := hyperbolaConjAxis (dist A B) e (dist A B / f)
    let m := hyperbolaChordOffset (dist A B) e (dist A B / f)
    let F := hyperbolaFocus A B n e f
    let L := hyperbolaDirectrix A B n e f
    0 < a ∧ 0 < b ∧ m = a + f ∧ A ∈ focusDirectrixConic F L e ∧
      B ∈ focusDirectrixConic F L e ∧ sagittaPoint A B n f ∈ focusDirectrixConic F L e := by
  intro a b m
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  have ha := hyperbolaTransAxis_pos hl he1 hk
  obtain ⟨⟨hAn, hAu⟩, ⟨hBn, hBu⟩, ⟨hSn, hSu⟩⟩ :=
    inner_endpoints_sub_chordAxis hAB hn horth f (f + a)
  rw [hyperbolaFocus_def, hyperbolaDirectrix_def, hyperbolaCenter_eq_axis]
  set C := chordMidpoint A B + (f + a) • n
  have hEnd : ∀ {Q}, ⟪Q - C, n⟫_ℝ = -(f + a) →
      ⟪Q - C, chordUnitDir A B⟫_ℝ ^ 2 = (dist A B / 2) ^ 2 →
        Q ∈ focusDirectrixConic (C - (e * a) • n) (perpLine (C - (a / e) • n) n) e := by
    intro Q hQn hQu
    rw [mem_hyperbola_iff hn hu hun ha he1, hQn, neg_sq, hQu]
    field_simp [ha.ne', he2.ne']
    dsimp only [a]
    rw [hyperbolaTransAxis_eq_sagitta hl.ne' he2.ne' hf.ne']
    field_simp [hf.ne', he2.ne']
    ring
  refine ⟨ha, mul_pos ha (Real.sqrt_pos.mpr he2), ?_, hEnd hAn (by rw [hAu, neg_sq]),
    hEnd hBn (by rw [hBu]), ?_⟩
  · dsimp only [m, a]
    rw [hyperbolaChordOffset_def, hyperbolaTransAxis_def]
    field_simp [hl.ne', he2.ne', hf.ne']
    ring
  · rw [mem_hyperbola_iff hn hu hun ha he1, hSn, hSu]
    field_simp [pow_ne_zero 2 ha.ne', he2.ne']
    ring

/-- Reflection `chordPerpReflect A B n` preserves the symmetric hyperbola. -/
theorem hyperbolaConic_symm {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he1 : 1 < e)
    (hk : 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) {Q : EuclideanSpace ℝ (Fin 2)} :
    Q ∈ focusDirectrixConic (hyperbolaFocus A B n e f) (hyperbolaDirectrix A B n e f) e →
      chordPerpReflect A B n Q ∈
        focusDirectrixConic (hyperbolaFocus A B n e f) (hyperbolaDirectrix A B n e f) e := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have ha := hyperbolaTransAxis_pos hl he1 hk
  obtain ⟨hRn, hRu⟩ := inner_chordPerpReflect_sub_axis hAB hn horth
    (f + hyperbolaTransAxis (dist A B) e (dist A B / f)) Q
  rw [hyperbolaFocus_def, hyperbolaDirectrix_def, mem_hyperbola_iff hn hu hun ha he1,
    mem_hyperbola_iff hn hu hun ha he1, hyperbolaCenter_eq_axis, hRn, hRu, neg_sq]
  exact id

/-- Uniqueness of `a' > 0` among symmetric hyperbolas of eccentricity `e` through `S` and `A`. -/
theorem hyperbolaConic_unique {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    (horth : ⟪n, B - A⟫_ℝ = 0) {e f a' : ℝ} (he1 : 1 < e) (hf : 0 < f) (ha' : 0 < a')
    (hA : A ∈ focusDirectrixConic ((sagittaPoint A B n f + a' • n) - (e * a') • n)
      (perpLine ((sagittaPoint A B n f + a' • n) - (a' / e) • n) n) e) :
    a' = hyperbolaTransAxis (dist A B) e (dist A B / f) := by
  have hl := dist_pos.mpr hAB
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  obtain ⟨⟨hAn, hAu⟩, _, _⟩ := inner_endpoints_sub_chordAxis hAB hn horth f (f + a')
  rw [mem_hyperbola_iff hn hu hun ha' he1,
    show sagittaPoint A B n f + a' • n = chordMidpoint A B + (f + a') • n by
      rw [sagittaPoint_def]; module,
    hAn, hAu] at hA
  rw [hyperbolaTransAxis_eq_sagitta hl.ne' he2.ne' hf.ne']
  field_simp [pow_ne_zero 2 ha'.ne', he2.ne'] at hA
  field_simp [hf.ne', he2.ne']
  linarith

/-- Axis-free uniqueness: any focus--directrix hyperbola (`1 < e`, `a' > 0`) invariant under
`chordPerpReflect A B n` and passing through `A` and `sagittaPoint A B n f` (under the sharp
constructibility bound `2 * √(e ^ 2 - 1) < dist A B / f`) coincides with
`focusDirectrixConic (hyperbolaFocus A B n e f) (hyperbolaDirectrix A B n e f) e`. -/
theorem hyperbolaConic_symm_unique {A B n C' u' : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) (hu' : ‖u'‖ = 1) {e f a' : ℝ}
    (he1 : 1 < e) (hf : 0 < f) (ha' : 0 < a')
    (hk : 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f)
    (hA : A ∈ focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e)
    (hS : sagittaPoint A B n f ∈
      focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e)
    (hsymm : ∀ Q, Q ∈ focusDirectrixConic (C' + (e * a') • u')
        (perpLine (C' + (a' / e) • u') u') e →
      chordPerpReflect A B n Q ∈ focusDirectrixConic (C' + (e * a') • u')
        (perpLine (C' + (a' / e) • u') u') e) :
    focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e =
      focusDirectrixConic (hyperbolaFocus A B n e f) (hyperbolaDirectrix A B n e f) e := by
  set M := chordMidpoint A B
  set u := chordUnitDir A B
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  set b' : ℝ := a' * Real.sqrt (e ^ 2 - 1)
  have hb'_pos : 0 < b' := mul_pos ha' (Real.sqrt_pos.mpr he2)
  have hb'_sq : b' ^ 2 = a' ^ 2 * (e ^ 2 - 1) := by
    dsimp only [b']
    rw [mul_pow, Real.sq_sqrt he2.le]
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ ⟪w, n⟫_ℝ • n - ⟪w, u⟫_ℝ • u
  have hL_symm : ∀ v w, ⟪L v, w⟫_ℝ = ⟪v, L w⟫_ℝ := by
    intro v w
    simp only [L, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm w n, real_inner_comm w u]; ring
  have hL_norm : ∀ w, ‖L w‖ = ‖w‖ := by
    intro w
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hLw : L w = ⟪w, n⟫_ℝ • n + (-⟪w, u⟫_ℝ) • u := by simp only [L]; module
    have hnw := norm_sq_chordFrame_lincomb hAB hn horth ⟪w, n⟫_ℝ (-⟪w, u⟫_ℝ)
    rw [← hLw, neg_sq] at hnw
    rw [hnw, norm_sq_eq_inner_sq_add_inner_rot90_sq hn w, ortho_rot90_inner_sq hn hu hun w]
  have hR_apply : ∀ Q : EuclideanSpace ℝ (Fin 2),
      chordPerpReflect A B n Q - C' = (chordPerpReflect A B n C' - C') + L (Q - C') := by
    intro Q; rw [chordPerpReflect_def, chordPerpReflect_def]; simp only [L, inner_sub_left]; module
  set δ := chordPerpReflect A B n C' - C'
  have hquad_mem : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, u'⟫_ℝ ^ 2 / a' ^ 2 - ⟪v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 →
        ⟪δ + L v, u'⟫_ℝ ^ 2 / a' ^ 2 - ⟪δ + L v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
    intro v hv
    have hsym := hsymm (C' + v) <| by
      rwa [mem_focusDirectrixConic_iff_hyperbola hu' ha' he1, add_sub_cancel_left, ← hb'_sq]
    rwa [mem_focusDirectrixConic_iff_hyperbola hu' ha' he1, hR_apply, add_sub_cancel_left,
      ← hb'_sq] at hsym
  have h_orth_B : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, u'⟫_ℝ ^ 2 / a' ^ 2 - ⟪v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 →
        ⟪δ, u'⟫_ℝ * ⟪L v, u'⟫_ℝ / a' ^ 2 - ⟪δ, rot90 u'⟫_ℝ * ⟪L v, rot90 u'⟫_ℝ / b' ^ 2 = 0 := by
    intro v hv
    have h1 := hquad_mem v hv
    have h2 := hquad_mem (-v) (by simpa [inner_neg_left, neg_sq] using hv)
    have hLn : L (-v) = -L v := by simp only [L, inner_neg_left, neg_smul]; module
    rw [hLn] at h2
    simp only [inner_add_left, inner_neg_left] at h1 h2
    have hdiff : 4 * (⟪δ, u'⟫_ℝ * ⟪L v, u'⟫_ℝ / a' ^ 2 -
        ⟪δ, rot90 u'⟫_ℝ * ⟪L v, rot90 u'⟫_ℝ / b' ^ 2) = 0 := by linear_combination h1 - h2
    linarith
  let w₀ : EuclideanSpace ℝ (Fin 2) :=
    (⟪δ, u'⟫_ℝ / a' ^ 2) • u' - (⟪δ, rot90 u'⟫_ℝ / b' ^ 2) • rot90 u'
  have hw₀_form : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪w₀, x⟫_ℝ = ⟪δ, u'⟫_ℝ * ⟪x, u'⟫_ℝ / a' ^ 2 - ⟪δ, rot90 u'⟫_ℝ * ⟪x, rot90 u'⟫_ℝ / b' ^ 2 := by
    intro x; simp only [w₀, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm x u', real_inner_comm x (rot90 u')]; ring
  have hvu_axis : ⟪a' • u', u'⟫_ℝ ^ 2 / a' ^ 2 - ⟪a' • u', rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu', one_pow,
      inner_self_rot90, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero, mul_one,
      div_self (pow_ne_zero 2 ha'.ne')]
  have hLa : L (a' • u') = a' • L u' := by simp only [L, real_inner_smul_left]; module
  have hw₀_u : ⟪w₀, L u'⟫_ℝ = 0 := by
    have hB := h_orth_B (a' • u') hvu_axis
    rw [hLa, real_inner_smul_left, real_inner_smul_left] at hB
    have hmul : a' * ⟪w₀, L u'⟫_ℝ = 0 := by rw [hw₀_form]; linear_combination hB
    exact (mul_eq_zero.mp hmul).resolve_left ha'.ne'
  have hw₀_rot : ⟪w₀, L (rot90 u')⟫_ℝ = 0 := by
    set v₂ : EuclideanSpace ℝ (Fin 2) :=
      ((5 / 4 : ℝ) * a') • u' + ((3 / 4 : ℝ) * b') • rot90 u'
    have hv₂ : ⟪v₂, u'⟫_ℝ ^ 2 / a' ^ 2 - ⟪v₂, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
      simp only [v₂, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu',
        one_pow, real_inner_comm u' (rot90 u'), inner_self_rot90, norm_rot90, mul_one, mul_zero,
        add_zero, zero_add]
      field_simp [ha'.ne', hb'_pos.ne']; ring
    have hB := h_orth_B v₂ hv₂
    have hLv₂ : L v₂ = ((5 / 4 : ℝ) * a') • L u' + ((3 / 4 : ℝ) * b') • L (rot90 u') := by
      simp only [v₂, L, inner_add_left, real_inner_smul_left]; module
    rw [hLv₂, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left] at hB
    have hmul : ((3 / 4 : ℝ) * b') * ⟪w₀, L (rot90 u')⟫_ℝ = 0 := by
      have hlin : ((5 / 4 : ℝ) * a') * ⟪w₀, L u'⟫_ℝ +
          ((3 / 4 : ℝ) * b') * ⟪w₀, L (rot90 u')⟫_ℝ = 0 := by
        rw [hw₀_form, hw₀_form]; linear_combination hB
      rwa [hw₀_u, mul_zero, zero_add] at hlin
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hLw₀ : ‖L w₀‖ ^ 2 = 0 := by
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu' (L w₀),
      hL_symm w₀ u', hw₀_u, hL_symm w₀ (rot90 u'), hw₀_rot]; norm_num
  have hw₀_zero : w₀ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by rw [← hL_norm w₀, hLw₀]
  have hδ_u' : ⟪δ, u'⟫_ℝ = 0 := by
    have h1 : ⟪w₀, u'⟫_ℝ = 0 := by rw [hw₀_zero, inner_zero_left]
    rw [hw₀_form, real_inner_self_eq_norm_sq, hu', one_pow, mul_one, inner_self_rot90,
      mul_zero, zero_div, sub_zero] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 ha'.ne')
  have hδ_rot : ⟪δ, rot90 u'⟫_ℝ = 0 := by
    have h1 : ⟪w₀, rot90 u'⟫_ℝ = 0 := by rw [hw₀_zero, inner_zero_left]
    rw [hw₀_form, hδ_u', zero_mul, zero_div, zero_sub, neg_eq_zero,
      real_inner_self_eq_norm_sq, norm_rot90, hu', one_pow, mul_one] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hb'_pos.ne')
  have hδ_zero : δ = 0 := by
    have := eq_inner_smul_add_rot90_of_norm_eq_one hu' δ
    rwa [hδ_u', hδ_rot, zero_smul, zero_smul, add_zero] at this
  have hLu'_quad : ⟪L u', u'⟫_ℝ ^ 2 - ⟪L u', rot90 u'⟫_ℝ ^ 2 / (e ^ 2 - 1) = 1 := by
    have hq := hquad_mem (a' • u') hvu_axis
    rw [hδ_zero, zero_add, hLa, real_inner_smul_left, real_inner_smul_left, mul_pow, mul_pow,
      hb'_sq] at hq
    field_simp [pow_ne_zero 2 ha'.ne', he2.ne'] at hq ⊢; linarith
  have hLu'_norm_sq : ⟪L u', u'⟫_ℝ ^ 2 + ⟪L u', rot90 u'⟫_ℝ ^ 2 = 1 := by
    rw [← norm_sq_eq_inner_sq_add_inner_rot90_sq hu' (L u'), hL_norm u', hu', one_pow]
  have hL_orth : ⟪L u', rot90 u'⟫_ℝ = 0 := by
    have hsub : ⟪L u', rot90 u'⟫_ℝ ^ 2 * (1 + 1 / (e ^ 2 - 1)) = 0 := by
      linear_combination hLu'_norm_sq - hLu'_quad
    have hpos : 0 < 1 + 1 / (e ^ 2 - 1) := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsub).resolve_right hpos.ne')
  have hLu'_eq : L u' = u' ∨ L u' = -u' := by
    have h1 := eq_inner_smul_add_rot90_of_norm_eq_one hu' (L u')
    rw [hL_orth, zero_smul, add_zero] at h1
    rw [hL_orth, zero_pow two_ne_zero, add_zero] at hLu'_norm_sq
    rcases sq_eq_one_iff.mp hLu'_norm_sq with hpos | hneg
    · left; rwa [hpos, one_smul] at h1
    · right; rwa [hneg, neg_one_smul] at h1
  have hC'_axis : ⟪C' - M, u⟫_ℝ = 0 := by
    have hsub : chordPerpReflect A B n C' - C' = (-2 * ⟪C' - M, u⟫_ℝ) • u := by
      rw [chordPerpReflect_def]
      have hdecomp := ortho_decomp hn hu hun (C' - M)
      calc
        M + ⟪C' - M, n⟫_ℝ • n - ⟪C' - M, u⟫_ℝ • u - C'
            = (⟪C' - M, n⟫_ℝ • n - ⟪C' - M, u⟫_ℝ • u) -
                (⟪C' - M, n⟫_ℝ • n + ⟪C' - M, u⟫_ℝ • u) := by rw [← hdecomp]; module
        _ = (-2 * ⟪C' - M, u⟫_ℝ) • u := by module
    rcases smul_eq_zero.mp (hsub.symm.trans hδ_zero) with hmul | hu0
    · linarith
    · exfalso; dsimp only [u] at hu0; rw [hu0, norm_zero] at hu; norm_num at hu
  set y : ℝ := ⟪C' - M, n⟫_ℝ
  have hC'_eq : C' = M + y • n := by
    have hdecomp := ortho_decomp hn hu hun (C' - M)
    rw [hC'_axis, zero_smul, add_zero] at hdecomp; exact eq_add_of_sub_eq' hdecomp
  have hflip : ∀ v₀ : EuclideanSpace ℝ (Fin 2), ‖v₀‖ = 1 → (u' = v₀ ∨ u' = -v₀) →
      focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e =
        focusDirectrixConic (C' + (e * a') • v₀) (perpLine (C' + (a' / e) • v₀) v₀) e := by
    rintro v₀ hv₀ (rfl | rfl)
    · rfl
    · exact focusDirectrixConic_hyperbola_neg C' v₀ hv₀ ha' he1
  have h_axis_cases : ∀ e₁ e₂ : EuclideanSpace ℝ (Fin 2), ‖e₁‖ = 1 → ‖e₂‖ = 1 →
      ⟪e₁, e₂⟫_ℝ = 0 → ⟪u', e₂⟫_ℝ = 0 → u' = e₁ ∨ u' = -e₁ := by
    intro e₁ e₂ he₁ he₂ he12 hu'2
    have hdecomp := ortho_decomp he₁ he₂ he12 u'
    rw [hu'2, zero_smul, add_zero] at hdecomp
    have hsq : ⟪u', e₁⟫_ℝ ^ 2 = 1 := by
      have hnsq := norm_sq_eq_inner_sq_add_inner_rot90_sq he₁ u'
      rw [ortho_rot90_inner_sq he₁ he₂ he12, hu', one_pow, hu'2, zero_pow two_ne_zero,
        add_zero] at hnsq
      exact hnsq.symm
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left; rw [hdecomp, h1, one_smul]
    · right; rw [hdecomp, h1, neg_one_smul]
  rcases hLu'_eq with hpos | hneg
  · have hu'_u : ⟪u', u⟫_ℝ = 0 := by
      have hLu_in : ⟪L u', u⟫_ℝ = -⟪u', u⟫_ℝ := by
        have := (inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)).2
        rwa [show ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u = L u' by simp only [L]; module] at this
      rw [hpos] at hLu_in
      linarith
    have hHn : ‖-n‖ = 1 := by simpa using hn
    have hH_eq := hflip (-n) hHn
      (by rw [neg_neg]; exact (h_axis_cases n u hn hu hun hu'_u).symm)
    have hH_rewrite : focusDirectrixConic (C' + (e * a') • (-n))
        (perpLine (C' + (a' / e) • (-n)) (-n)) e =
        focusDirectrixConic (C' - (e * a') • n) (perpLine (C' - (a' / e) • n) n) e := by
      rw [perpLine_neg, show C' + (e * a') • (-n) = C' - (e * a') • n by module,
        show C' + (a' / e) • (-n) = C' - (a' / e) • n by module]
    rw [hH_eq, hH_rewrite] at hA hS ⊢
    have hA_mem := hA
    obtain ⟨⟨hAn, hAu⟩, _, ⟨hSn, hSu⟩⟩ := inner_endpoints_sub_chordAxis hAB hn horth f y
    rw [← hC'_eq] at hAn hAu hSn hSu
    rw [mem_hyperbola_iff hn hu hun ha' he1, hSn, hSu] at hS
    rw [mem_hyperbola_iff hn hu hun ha' he1, hAn, hAu] at hA
    rw [zero_pow two_ne_zero, zero_div, sub_zero, div_eq_one_iff_eq (pow_ne_zero 2 ha'.ne')] at hS
    clear_value y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS with hy_eq | hy_eq
    · exfalso
      have hk_sq := sq_gt_of_two_mul_sqrt_lt_hyp he2.le hk
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hf)] at hk_sq
      have hAn_sq : (-y) ^ 2 = (a' - f) ^ 2 := by rw [show -y = a' - f by linarith]
      rw [hAn_sq, neg_sq] at hA
      field_simp [pow_ne_zero 2 ha'.ne', he2.ne'] at hA
      nlinarith
    · have hC'_S : C' = sagittaPoint A B n f + a' • n := by
        rw [hC'_eq, show y = f + a' by linarith, sagittaPoint_def]
        module
      rw [hC'_S] at hA_mem ⊢
      have ha'_eq := hyperbolaConic_unique hAB hn horth he1 hf ha' hA_mem
      rw [hyperbolaFocus_def, hyperbolaDirectrix_def, hyperbolaCenter_def, ← ha'_eq]
  · exfalso
    have hu'_n : ⟪u', n⟫_ℝ = 0 := by
      have hLn_in : ⟪L u', n⟫_ℝ = ⟪u', n⟫_ℝ := by
        have := (inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)).1
        rwa [show ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u = L u' by simp only [L]; module] at this
      rw [hneg, inner_neg_left] at hLn_in
      linarith
    have hH_eq := hflip u hu
      (h_axis_cases u n hu hn (by rw [real_inner_comm]; exact hun) hu'_n)
    rw [hH_eq] at hS
    obtain ⟨_, _, ⟨hSn, hSu⟩⟩ := inner_endpoints_sub_chordAxis hAB hn horth f y
    rw [← hC'_eq] at hSn hSu
    have hSrot : ⟪sagittaPoint A B n f - C', rot90 u⟫_ℝ ^ 2 =
        ⟪sagittaPoint A B n f - C', n⟫_ℝ ^ 2 :=
      ortho_rot90_inner_sq hu hn (by rw [real_inner_comm]; exact hun) (sagittaPoint A B n f - C')
    rw [mem_focusDirectrixConic_iff_hyperbola hu ha' he1, hSrot, hSn, hSu] at hS
    have hnonpos : 0 ^ 2 / a' ^ 2 - (f - y) ^ 2 / (a' ^ 2 * (e ^ 2 - 1)) ≤ 0 := by
      rw [zero_pow two_ne_zero, zero_div, zero_sub, neg_nonpos]
      positivity
    linarith

end HyperbolaConic

section UnifiedParameters

/-- Unified signed offset `(1 + e) / (2 * k) - k / (8 * (1 + e))` from `chordMidpoint A B`. -/
noncomputable def focalSymmetricFocusOffset (e k : ℝ) : ℝ :=
  (1 + e) / (2 * k) - k / (8 * (1 + e))

/-- Definitional unfolding of `focalSymmetricFocusOffset`. -/
theorem focalSymmetricFocusOffset_def (e k : ℝ) :
    focalSymmetricFocusOffset e k = (1 + e) / (2 * k) - k / (8 * (1 + e)) :=
  rfl

/-- Unified focus--directrix product `l * (k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k) = d * e`. -/
noncomputable def focalSymmetricDirectrixDist (l e k : ℝ) : ℝ :=
  l * (k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k)

/-- Definitional unfolding of `focalSymmetricDirectrixDist`. -/
theorem focalSymmetricDirectrixDist_def (l e k : ℝ) :
    focalSymmetricDirectrixDist l e k = l * (k ^ 2 + 4 * (1 - e ^ 2)) / (8 * k) :=
  rfl

private lemma one_sub_sq_ne_zero {e : ℝ} (h1 : e ≠ 1) (h2 : e ≠ -1) :
    1 - e ^ 2 ≠ 0 ∧ 1 + e ≠ 0 :=
  ⟨fun h ↦ by
    rcases mul_eq_zero.mp (show (1 - e) * (1 + e) = 0 by linarith) with ha | hb <;>
      [exact h1 (by linarith); exact h2 (by linarith)],
    fun h ↦ h2 (by linarith)⟩

/-- Unified focus/center offset identity for the circle (`e = 0`). -/
theorem circleConicCenter_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {f : ℝ}
    (hf : f ≠ 0) :
    circleConicCenter A B n f =
      chordMidpoint A B + (dist A B * focalSymmetricFocusOffset 0 (dist A B / f)) • n := by
  have hl := dist_ne_zero.mpr hAB
  rw [circleConicCenter_eq_axis, circleConicRadius_eq_sagitta hl hf, focalSymmetricFocusOffset_def]
  congr 2
  field_simp [hl, hf]
  ring

/-- Unified focus/center offset identity for the focal-axis ellipse (`0 < e < 1`). -/
theorem ellipseFocus_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {e f : ℝ}
    (he1 : e ≠ 1) (he_neg : e ≠ -1) (hf : f ≠ 0) :
    ellipseFocus A B n e f =
      chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n := by
  have hl := dist_ne_zero.mpr hAB
  obtain ⟨h1e, h1pe⟩ := one_sub_sq_ne_zero he1 he_neg
  rw [ellipseFocus_def, ellipseCenter_eq_axis, ellipseMajorAxis_eq_sagitta hl h1e hf,
    focalSymmetricFocusOffset_def, add_assoc, ← add_smul]
  congr 2
  field_simp [hl, h1e, h1pe, hf]
  ring

/-- Unified focus/center offset identity for the parabola (`e = 1`). -/
theorem parabolaFocus_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {f : ℝ}
    (hf : f ≠ 0) :
    parabolaFocus A B n f =
      chordMidpoint A B + (dist A B * focalSymmetricFocusOffset 1 (dist A B / f)) • n := by
  have hl := dist_ne_zero.mpr hAB
  rw [parabolaFocus_def, sagittaPoint_def, parabolaFocalParam_def, focalSymmetricFocusOffset_def,
    add_sub_assoc, ← sub_smul]
  congr 2
  field_simp [hl, hf]
  ring

/-- Unified focus/center offset identity for the hyperbola (`e > 1`). -/
theorem hyperbolaFocus_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {e f : ℝ}
    (he1 : e ≠ 1) (he_neg : e ≠ -1) (hf : f ≠ 0) :
    hyperbolaFocus A B n e f =
      chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n := by
  have hl := dist_ne_zero.mpr hAB
  obtain ⟨h1e, h1pe⟩ := one_sub_sq_ne_zero he1 he_neg
  have he2 : e ^ 2 - 1 ≠ 0 := fun h ↦ h1e (by linarith)
  rw [hyperbolaFocus_def, hyperbolaCenter_eq_axis, hyperbolaTransAxis_eq_sagitta hl he2 hf,
    focalSymmetricFocusOffset_def, add_sub_assoc, ← sub_smul]
  congr 2
  field_simp [hl, he2, h1pe, hf]
  ring

/-- Positivity of `focalSymmetricDirectrixDist l e k` for `0 < l`, `0 ≤ e`, `0 < k`, and
(when `1 < e`) the sharp bound `2 * √(e ^ 2 - 1) < k`. -/
theorem focalSymmetricDirectrixDist_pos {l e k : ℝ} (hl : 0 < l) (he0 : 0 ≤ e) (hk : 0 < k)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < k) :
    0 < focalSymmetricDirectrixDist l e k := by
  rw [focalSymmetricDirectrixDist_def]
  have hnum : 0 < k ^ 2 + 4 * (1 - e ^ 2) := by
    by_cases he : 1 < e
    · have he2 : 0 < e ^ 2 - 1 := by nlinarith
      linarith [sq_gt_of_two_mul_sqrt_lt_hyp he2.le (hbound he)]
    · have h1e : 0 ≤ 1 - e ^ 2 := by nlinarith
      positivity
  positivity

private lemma infDist_perpLine_smul {P n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (α β : ℝ) :
    Metric.infDist (P + α • n) (perpLine (P + β • n) n : Set (EuclideanSpace ℝ (Fin 2))) =
      |α - β| := by
  rw [infDist_perpLine_eq hn, show (P + α • n) - (P + β • n) = (α - β) • n by module,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

/-- For the focal-axis ellipse (`0 < e < 1`), `d * e = focalSymmetricDirectrixDist l e k`. -/
theorem ellipseDirectrixDist_eq {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) :
    Metric.infDist (ellipseFocus A B n e f)
        (ellipseDirectrix A B n e f : Set (EuclideanSpace ℝ (Fin 2))) * e =
      focalSymmetricDirectrixDist (dist A B) e (dist A B / f) := by
  have hl := dist_pos.mpr hAB
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have ha := ellipseMajorAxis_pos hl he0 he1 (div_pos hl hf)
  rw [ellipseFocus_def, ellipseDirectrix_def, infDist_perpLine_smul hn,
    abs_of_neg (by rw [sub_neg, lt_div_iff₀ he0]; nlinarith),
    focalSymmetricDirectrixDist_def, ellipseMajorAxis_def]
  field_simp [hl.ne', he0.ne', h1e.ne', hf.ne']
  ring

/-- For the parabola (`e = 1`), `d * 1 = focalSymmetricDirectrixDist l 1 k`. -/
theorem parabolaDirectrixDist_eq {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    {f : ℝ} (hf : 0 < f) :
    Metric.infDist (parabolaFocus A B n f)
        (parabolaDirectrix A B n f : Set (EuclideanSpace ℝ (Fin 2))) * 1 =
      focalSymmetricDirectrixDist (dist A B) 1 (dist A B / f) := by
  have hl := dist_pos.mpr hAB
  set p := parabolaFocalParam (dist A B) (dist A B / f)
  have hp := parabolaFocalParam_pos hl (div_pos hl hf)
  rw [parabolaFocus_def, parabolaDirectrix_def, sub_eq_add_neg, ← neg_smul,
    infDist_perpLine_smul hn, show -(p / 2) - p / 2 = -p by ring, abs_neg, abs_of_pos hp,
    mul_one, focalSymmetricDirectrixDist_def, parabolaFocalParam_def]
  field_simp [hl.ne', hf.ne']
  ring

/-- For the hyperbola (`e > 1`), `d * e = focalSymmetricDirectrixDist l e k`. -/
theorem hyperbolaDirectrixDist_eq {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) (hn : ‖n‖ = 1)
    {e f : ℝ} (he1 : 1 < e) (hf : 0 < f) (hk : 2 * Real.sqrt (e ^ 2 - 1) < dist A B / f) :
    Metric.infDist (hyperbolaFocus A B n e f)
        (hyperbolaDirectrix A B n e f : Set (EuclideanSpace ℝ (Fin 2))) * e =
      focalSymmetricDirectrixDist (dist A B) e (dist A B / f) := by
  have hl := dist_pos.mpr hAB
  have he0 : 0 < e := lt_trans zero_lt_one he1
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  set a := hyperbolaTransAxis (dist A B) e (dist A B / f)
  have ha := hyperbolaTransAxis_pos hl he1 hk
  rw [hyperbolaFocus_def, hyperbolaDirectrix_def, sub_eq_add_neg, ← neg_smul, sub_eq_add_neg,
    ← neg_smul, infDist_perpLine_smul hn,
    abs_of_neg (by rw [sub_neg, neg_lt_neg_iff, div_lt_iff₀ he0]; nlinarith),
    focalSymmetricDirectrixDist_def, hyperbolaTransAxis_def]
  field_simp [hl.ne', he0.ne', he2.ne', hf.ne']
  ring

/-- Unified directrix identity for the focal-axis ellipse (`0 < e < 1`). -/
theorem ellipseDirectrix_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {e f : ℝ}
    (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    perpLine (F + d • n) n = ellipseDirectrix A B n e f := by
  intro F d
  have hl := dist_ne_zero.mpr hAB
  have h1e : 1 - e ^ 2 ≠ 0 := by nlinarith
  have hF : F = ellipseFocus A B n e f :=
    (ellipseFocus_eq_unified hAB he1.ne (by linarith) hf.ne').symm
  rw [hF, ellipseFocus_def, ellipseDirectrix_def, add_assoc, ← add_smul]
  congr 3
  dsimp only [d]
  rw [focalSymmetricDirectrixDist_def, ellipseMajorAxis_def]
  field_simp [hl, he0.ne', h1e, hf.ne']
  ring

/-- Unified directrix identity for the parabola (`e = 1`). -/
theorem parabolaDirectrix_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {f : ℝ}
    (hf : 0 < f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset 1 (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) 1 (dist A B / f) / 1
    perpLine (F + d • n) n = parabolaDirectrix A B n f := by
  intro F d
  have hl := dist_ne_zero.mpr hAB
  have hF : F = parabolaFocus A B n f := (parabolaFocus_eq_unified hAB hf.ne').symm
  rw [hF, parabolaFocus_def, parabolaDirectrix_def, sub_eq_add_neg, ← neg_smul, add_assoc,
    ← add_smul]
  congr 3
  dsimp only [d]
  rw [focalSymmetricDirectrixDist_def, parabolaFocalParam_def]
  field_simp [hl, hf.ne']
  ring

/-- Unified directrix identity for the hyperbola (`e > 1`). -/
theorem hyperbolaDirectrix_eq_unified {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) {e f : ℝ}
    (he1 : 1 < e) (hf : 0 < f) :
    let F := chordMidpoint A B + (dist A B * focalSymmetricFocusOffset e (dist A B / f)) • n
    let d := focalSymmetricDirectrixDist (dist A B) e (dist A B / f) / e
    perpLine (F + d • n) n = hyperbolaDirectrix A B n e f := by
  intro F d
  have hl := dist_ne_zero.mpr hAB
  have he0 : 0 < e := lt_trans zero_lt_one he1
  have he2 : e ^ 2 - 1 ≠ 0 := by nlinarith
  have hF : F = hyperbolaFocus A B n e f :=
    (hyperbolaFocus_eq_unified hAB he1.ne' (by linarith) hf.ne').symm
  rw [hF, hyperbolaFocus_def, hyperbolaDirectrix_def, sub_eq_add_neg, ← neg_smul, sub_eq_add_neg,
    ← neg_smul, add_assoc, ← add_smul]
  congr 3
  dsimp only [d]
  rw [focalSymmetricDirectrixDist_def, hyperbolaTransAxis_def]
  field_simp [hl, he0.ne', he2, hf.ne']
  ring

end UnifiedParameters

section ErrataAndWitness

/-- Counterexample showing `f < l / √(e ^ 2 - 1)` is insufficient for hyperbola constructibility. -/
theorem errata_hyperbola_sagitta_bound :
    let e : ℝ := Real.sqrt 2
    let l : ℝ := 2
    let f : ℝ := 3 / 2
    f < l / Real.sqrt (e ^ 2 - 1) ∧ hyperbolaTransAxis l e (l / f) = -5 / 12 ∧
      hyperbolaTransAxis l e (l / f) < 0 ∧ ¬ ∃ a : ℝ, 0 < a ∧
        (a + f) ^ 2 / a ^ 2 - (l / 2) ^ 2 / (a ^ 2 * (e ^ 2 - 1)) = 1 := by
  intro e l f
  have he_sq : e ^ 2 - 1 = 1 := by
    simp only [e]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨by rw [he_sq, Real.sqrt_one]; norm_num [l, f],
    by rw [hyperbolaTransAxis_def, he_sq]; norm_num [l, f],
    by rw [hyperbolaTransAxis_def, he_sq]; norm_num [l, f], ?_⟩
  rintro ⟨a, ha, heq⟩
  rw [he_sq, mul_one] at heq
  field_simp [pow_ne_zero 2 ha.ne'] at heq
  dsimp only [l, f] at heq
  nlinarith

/-- Concrete hyperbola witness on `((-2, 0), (2, 0))` with `e = 2` and `f = 1 / 2`. -/
theorem hyperbolaConic_witness :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let a : ℝ := hyperbolaTransAxis (dist A B) 2 (dist A B / (1 / 2))
    let F := hyperbolaFocus A B n 2 (1 / 2)
    let L := hyperbolaDirectrix A B n 2 (1 / 2)
    a = 13 / 12 ∧ A ∈ focusDirectrixConic F L 2 ∧ B ∈ focusDirectrixConic F L 2 ∧
      sagittaPoint A B n (1 / 2) ∈ focusDirectrixConic F L 2 := by
  intro A B n a F L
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
  have hk : 2 * Real.sqrt (2 ^ 2 - 1) < dist A B / (1 / 2) := by
    rw [hdist]
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  obtain ⟨_, _, _, hA, hB, hS⟩ :=
    hyperbolaConic_mem hAB hn horth (by norm_num) (by norm_num) hk
  exact ⟨by dsimp only [a]; rw [hyperbolaTransAxis_def, hdist]; norm_num, hA, hB, hS⟩

end ErrataAndWitness

end Papers.arxiv_2511_00007
