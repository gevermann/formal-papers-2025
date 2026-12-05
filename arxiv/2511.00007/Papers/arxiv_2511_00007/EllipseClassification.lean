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

public import Papers.arxiv_2511_00007.EllipseChords

/-!
# Axis-Free Elliptic Classification and Non-Uniqueness Erratum (`0 < e < 1`)

Formalization under standard Lean axioms of the axis-free classification of reflection-symmetric
ellipses passing through `[A, B]` and `sagittaPoint A B n f` (`ellipseConic_symm_unique`), the
explicit non-uniqueness erratum counterexample (`errata_nonunique_ellipse`), and a concrete
focal-axis ellipse witness (`ellipseConic_witness`).

## Main declarations

* `ellipseConic_symm_unique`: axis-free classification showing that any reflection-symmetric
  ellipse (`0 < e < 1`) through `A`, `B`, and `sagittaPoint A B n f` coincides with either the
  focal-axis or the non-focal-axis symmetric ellipse.
* `errata_nonunique_ellipse`: explicit counterexample on `[(-2, 0), (2, 0)]` with `e = √3 / 2`
  and `f = 1 / 2` exhibiting two distinct reflection-symmetric ellipses (`E₁ ≠ E₂`).
* `ellipseConic_witness`: concrete focal-axis ellipse witness on `[(-2, 0), (2, 0)]` with
  `e = 1 / 2` and `f = 1`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Lemma 2.1 (`\label{unicidad}`, elliptic cases `0 < e < 1`, Figs. 4–5).

## Formalization Notes

* Lemma 2.1 (`\label{unicidad}`, lines 90–94 and 154–156) asserts uniqueness of the symmetric
  ellipse on `[A, B]` with sagitta `f`, whereas whenever `l / f > 2 * √(1 - e²)` both the
  focal-axis and non-focal-axis ellipses exist and are distinct (`errata_nonunique_ellipse`).
-/

@[expose] public section

open EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

section EllipseClassification

/-- Axis-free classification: any focus--directrix ellipse (`0 < e < 1`, `a' > 0`) invariant
under `chordPerpReflect A B n` and passing through `A`, `B`, and `sagittaPoint A B n f` coincides
with either the focal-axis or the non-focal-axis symmetric ellipse. -/
theorem ellipseConic_symm_unique {A B n C' u' : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) (hu' : ‖u'‖ = 1) {e f a' : ℝ}
    (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) (ha' : 0 < a')
    (hA : A ∈ focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e)
    (hS : sagittaPoint A B n f ∈
      focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e)
    (hsymm : ∀ Q, Q ∈ focusDirectrixConic (C' + (e * a') • u')
        (perpLine (C' + (a' / e) • u') u') e →
      chordPerpReflect A B n Q ∈ focusDirectrixConic (C' + (e * a') • u')
        (perpLine (C' + (a' / e) • u') u') e) :
    focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e =
        focusDirectrixConic (ellipseFocus A B n e f) (ellipseDirectrix A B n e f) e ∨
      focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e =
        focusDirectrixConic (nonfocalEllipseFocus A B n e f)
          (nonfocalEllipseDirectrix A B n e f) e := by
  set M := chordMidpoint A B
  set u := chordUnitDir A B
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  set b' : ℝ := a' * Real.sqrt (1 - e ^ 2)
  have hb'_pos : 0 < b' := mul_pos ha' (Real.sqrt_pos.mpr h1e)
  have hb'_sq : b' ^ 2 = a' ^ 2 * (1 - e ^ 2) := by
    dsimp only [b']
    rw [mul_pow, Real.sq_sqrt h1e.le]
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ ⟪w, n⟫_ℝ • n - ⟪w, u⟫_ℝ • u
  have hL_symm : ∀ v w, ⟪L v, w⟫_ℝ = ⟪v, L w⟫_ℝ := by
    intro v w
    simp only [L, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm w n, real_inner_comm w u]
    ring
  have hL_invol : ∀ w, L (L w) = w := by
    intro w
    have h1 := inner_chordFrame_lincomb hAB hn horth ⟪w, n⟫_ℝ (-⟪w, u⟫_ℝ)
    have hLw : L w = ⟪w, n⟫_ℝ • n + (-⟪w, u⟫_ℝ) • u := by simp only [L]; module
    rw [← hLw] at h1
    dsimp only [L, u]
    rw [h1.1, h1.2, neg_smul, sub_neg_eq_add]
    exact (ortho_decomp hn hu hun w).symm
  have hL_norm : ∀ w, ‖L w‖ = ‖w‖ := by
    intro w
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := inner_chordFrame_lincomb hAB hn horth ⟪w, n⟫_ℝ (-⟪w, u⟫_ℝ)
    have hLw : L w = ⟪w, n⟫_ℝ • n + (-⟪w, u⟫_ℝ) • u := by simp only [L]; module
    rw [← hLw] at h1
    have hnw := norm_sq_chordFrame_lincomb hAB hn horth ⟪w, n⟫_ℝ (-⟪w, u⟫_ℝ)
    rw [← hLw, neg_sq] at hnw
    rw [hnw]
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hn w, ortho_rot90_inner_sq hn hu hun w]
  have hR_apply : ∀ Q : EuclideanSpace ℝ (Fin 2),
      chordPerpReflect A B n Q - C' = (chordPerpReflect A B n C' - C') + L (Q - C') := by
    intro Q
    rw [chordPerpReflect_def, chordPerpReflect_def]
    simp only [L, inner_sub_left]
    module
  set δ := chordPerpReflect A B n C' - C'
  have hquad_mem : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, u'⟫_ℝ ^ 2 / a' ^ 2 + ⟪v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 →
        ⟪δ + L v, u'⟫_ℝ ^ 2 / a' ^ 2 + ⟪δ + L v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
    intro v hv
    have hmem : C' + v ∈ focusDirectrixConic (C' + (e * a') • u')
        (perpLine (C' + (a' / e) • u') u') e := by
      rw [mem_focusDirectrixConic_iff_ellipse hu' ha' he0 he1, add_sub_cancel_left, ← hb'_sq]
      exact hv
    have hsym := hsymm (C' + v) hmem
    rw [mem_focusDirectrixConic_iff_ellipse hu' ha' he0 he1, hR_apply, add_sub_cancel_left,
      ← hb'_sq] at hsym
    exact hsym
  have h_orth_B : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, u'⟫_ℝ ^ 2 / a' ^ 2 + ⟪v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 →
        ⟪δ, u'⟫_ℝ * ⟪L v, u'⟫_ℝ / a' ^ 2 + ⟪δ, rot90 u'⟫_ℝ * ⟪L v, rot90 u'⟫_ℝ / b' ^ 2 = 0 := by
    intro v hv
    have h1 := hquad_mem v hv
    have hv_neg : ⟪-v, u'⟫_ℝ ^ 2 / a' ^ 2 + ⟪-v, rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
      simpa [inner_neg_left, neg_sq] using hv
    have h2 := hquad_mem (-v) hv_neg
    have hLn : L (-v) = -L v := by simp only [L, inner_neg_left, neg_smul]; module
    rw [hLn] at h2
    simp only [inner_add_left, inner_neg_left] at h1 h2
    have hsub : (⟪δ, u'⟫_ℝ + ⟪L v, u'⟫_ℝ) ^ 2 / a' ^ 2 +
        (⟪δ, rot90 u'⟫_ℝ + ⟪L v, rot90 u'⟫_ℝ) ^ 2 / b' ^ 2 -
        ((⟪δ, u'⟫_ℝ - ⟪L v, u'⟫_ℝ) ^ 2 / a' ^ 2 +
        (⟪δ, rot90 u'⟫_ℝ - ⟪L v, rot90 u'⟫_ℝ) ^ 2 / b' ^ 2) = 0 := by
      linear_combination h1 - h2
    have hlin : (⟪δ, u'⟫_ℝ + ⟪L v, u'⟫_ℝ) ^ 2 / a' ^ 2 +
        (⟪δ, rot90 u'⟫_ℝ + ⟪L v, rot90 u'⟫_ℝ) ^ 2 / b' ^ 2 -
        ((⟪δ, u'⟫_ℝ - ⟪L v, u'⟫_ℝ) ^ 2 / a' ^ 2 +
        (⟪δ, rot90 u'⟫_ℝ - ⟪L v, rot90 u'⟫_ℝ) ^ 2 / b' ^ 2) =
        4 * (⟪δ, u'⟫_ℝ * ⟪L v, u'⟫_ℝ / a' ^ 2 +
          ⟪δ, rot90 u'⟫_ℝ * ⟪L v, rot90 u'⟫_ℝ / b' ^ 2) := by ring
    linarith
  let w₀ : EuclideanSpace ℝ (Fin 2) :=
    (⟪δ, u'⟫_ℝ / a' ^ 2) • u' + (⟪δ, rot90 u'⟫_ℝ / b' ^ 2) • rot90 u'
  have hw₀_u : ⟪w₀, L u'⟫_ℝ = 0 := by
    have hvu : ⟪a' • u', u'⟫_ℝ ^ 2 / a' ^ 2 + ⟪a' • u', rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu', one_pow,
        inner_self_rot90, mul_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_one,
        div_self (pow_ne_zero 2 ha'.ne')]
    have hB := h_orth_B (a' • u') hvu
    have hLa : L (a' • u') = a' • L u' := by simp only [L, real_inner_smul_left]; module
    rw [hLa, real_inner_smul_left, real_inner_smul_left] at hB
    have hmul : a' * (⟪δ, u'⟫_ℝ * ⟪L u', u'⟫_ℝ / a' ^ 2 +
        ⟪δ, rot90 u'⟫_ℝ * ⟪L u', rot90 u'⟫_ℝ / b' ^ 2) = 0 := by
      linear_combination hB
    have h0 := (mul_eq_zero.mp hmul).resolve_left ha'.ne'
    simp only [w₀, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (L u') u', real_inner_comm (L u') (rot90 u')]
    linear_combination h0
  have hw₀_rot : ⟪w₀, L (rot90 u')⟫_ℝ = 0 := by
    have hvr : ⟪b' • rot90 u', u'⟫_ℝ ^ 2 / a' ^ 2 +
        ⟪b' • rot90 u', rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm,
        inner_self_rot90, mul_zero, zero_pow two_ne_zero, zero_div, zero_add,
        real_inner_self_eq_norm_sq, norm_rot90, hu', one_pow, mul_one,
        div_self (pow_ne_zero 2 hb'_pos.ne')]
    have hB := h_orth_B (b' • rot90 u') hvr
    have hLb : L (b' • rot90 u') = b' • L (rot90 u') := by
      simp only [L, real_inner_smul_left]
      module
    rw [hLb, real_inner_smul_left, real_inner_smul_left] at hB
    have hmul : b' * (⟪δ, u'⟫_ℝ * ⟪L (rot90 u'), u'⟫_ℝ / a' ^ 2 +
        ⟪δ, rot90 u'⟫_ℝ * ⟪L (rot90 u'), rot90 u'⟫_ℝ / b' ^ 2) = 0 := by
      linear_combination hB
    have h0 := (mul_eq_zero.mp hmul).resolve_left hb'_pos.ne'
    simp only [w₀, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (L (rot90 u')) u', real_inner_comm (L (rot90 u')) (rot90 u')]
    linear_combination h0
  have hLw₀ : ‖L w₀‖ ^ 2 = 0 := by
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu' (L w₀),
      hL_symm w₀ u', hw₀_u, hL_symm w₀ (rot90 u'), hw₀_rot]
    norm_num
  have hw₀_zero : w₀ = 0 := by
    have hnorm0 : ‖w₀‖ = 0 := by
      have hsq : ‖w₀‖ ^ 2 = 0 := by rw [← hL_norm w₀, hLw₀]
      exact sq_eq_zero_iff.mp hsq
    exact norm_eq_zero.mp hnorm0
  have hδ_u' : ⟪δ, u'⟫_ℝ = 0 := by
    have h1 : ⟪w₀, u'⟫_ℝ = 0 := by rw [hw₀_zero, inner_zero_left]
    have h2 : ⟪w₀, u'⟫_ℝ = ⟪δ, u'⟫_ℝ / a' ^ 2 := by
      dsimp only [w₀]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu', one_pow, mul_one,
        real_inner_comm u' (rot90 u'), inner_self_rot90, mul_zero, add_zero]
    rw [h2] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 ha'.ne')
  have hδ_rot : ⟪δ, rot90 u'⟫_ℝ = 0 := by
    have h1 : ⟪w₀, rot90 u'⟫_ℝ = 0 := by rw [hw₀_zero, inner_zero_left]
    have h2 : ⟪w₀, rot90 u'⟫_ℝ = ⟪δ, rot90 u'⟫_ℝ / b' ^ 2 := by
      dsimp only [w₀]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_self_rot90, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, norm_rot90, hu', one_pow, mul_one]
    rw [h2] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (pow_ne_zero 2 hb'_pos.ne')
  have hδ_zero : δ = 0 := by
    have := eq_inner_smul_add_rot90_of_norm_eq_one hu' δ
    rw [hδ_u', hδ_rot, zero_smul, zero_smul, add_zero] at this
    exact this
  have hLu'_quad : ⟪L u', u'⟫_ℝ ^ 2 / 1 + ⟪L u', rot90 u'⟫_ℝ ^ 2 / (1 - e ^ 2) = 1 := by
    have hvu : ⟪a' • u', u'⟫_ℝ ^ 2 / a' ^ 2 + ⟪a' • u', rot90 u'⟫_ℝ ^ 2 / b' ^ 2 = 1 := by
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu', one_pow,
        inner_self_rot90, mul_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_one,
        div_self (pow_ne_zero 2 ha'.ne')]
    have hq := hquad_mem (a' • u') hvu
    have hLa : L (a' • u') = a' • L u' := by simp only [L, real_inner_smul_left]; module
    rw [hδ_zero, zero_add, hLa, real_inner_smul_left, real_inner_smul_left, mul_pow, mul_pow,
      hb'_sq] at hq
    have ha2 : a' ^ 2 ≠ 0 := pow_ne_zero 2 ha'.ne'
    field_simp [ha2, h1e.ne'] at hq ⊢
    linarith
  have hLu'_norm_sq : ⟪L u', u'⟫_ℝ ^ 2 + ⟪L u', rot90 u'⟫_ℝ ^ 2 = 1 := by
    rw [← norm_sq_eq_inner_sq_add_inner_rot90_sq hu' (L u'), hL_norm u', hu', one_pow]
  have hL_orth : ⟪L u', rot90 u'⟫_ℝ = 0 := by
    rw [div_one] at hLu'_quad
    have hsub : ⟪L u', rot90 u'⟫_ℝ ^ 2 * (1 / (1 - e ^ 2) - 1) = 0 := by
      linear_combination hLu'_quad - hLu'_norm_sq
    have hne : 1 / (1 - e ^ 2) - 1 ≠ 0 := by
      have : 0 < e ^ 2 / (1 - e ^ 2) := div_pos (sq_pos_of_pos he0) h1e
      have heq : 1 / (1 - e ^ 2) - 1 = e ^ 2 / (1 - e ^ 2) := by field_simp [h1e.ne']; ring
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsub).resolve_right hne)
  have hLu'_eq : L u' = u' ∨ L u' = -u' := by
    have h1 := eq_inner_smul_add_rot90_of_norm_eq_one hu' (L u')
    rw [hL_orth, zero_smul, add_zero] at h1
    rw [hL_orth, zero_pow two_ne_zero, add_zero] at hLu'_norm_sq
    rcases sq_eq_one_iff.mp hLu'_norm_sq with hpos | hneg
    · left; rw [h1, hpos, one_smul]
    · right; rw [h1, hneg, neg_one_smul]
  have hC'_axis : ⟪C' - M, u⟫_ℝ = 0 := by
    have hsub : chordPerpReflect A B n C' - C' = (-2 * ⟪C' - M, u⟫_ℝ) • u := by
      rw [chordPerpReflect_def]
      have hdecomp := ortho_decomp hn hu hun (C' - M)
      calc
        M + ⟪C' - M, n⟫_ℝ • n - ⟪C' - M, u⟫_ℝ • u - C'
            = (⟪C' - M, n⟫_ℝ • n - ⟪C' - M, u⟫_ℝ • u) - (C' - M) := by module
        _ = (⟪C' - M, n⟫_ℝ • n - ⟪C' - M, u⟫_ℝ • u) -
              (⟪C' - M, n⟫_ℝ • n + ⟪C' - M, u⟫_ℝ • u) := by
            conv_lhs => rhs; rw [hdecomp]
        _ = (-2 * ⟪C' - M, u⟫_ℝ) • u := by module
    have h0 : (-2 * ⟪C' - M, u⟫_ℝ) • u = 0 := hsub.symm.trans hδ_zero
    rcases smul_eq_zero.mp h0 with hmul | hu0
    · linarith
    · exfalso; dsimp only [u] at hu0; rw [hu0, norm_zero] at hu; norm_num at hu
  set y : ℝ := ⟪C' - M, n⟫_ℝ
  have hC'_eq : C' = M + y • n := by
    have hdecomp := ortho_decomp hn hu hun (C' - M)
    rw [hC'_axis, zero_smul, add_zero] at hdecomp
    exact eq_add_of_sub_eq' hdecomp
  have hflip : ∀ v₀ : EuclideanSpace ℝ (Fin 2), ‖v₀‖ = 1 →
      (u' = v₀ ∨ u' = -v₀) →
      focusDirectrixConic (C' + (e * a') • u') (perpLine (C' + (a' / e) • u') u') e =
        focusDirectrixConic (C' + (e * a') • v₀) (perpLine (C' + (a' / e) • v₀) v₀) e := by
    rintro v₀ hv₀ (rfl | rfl)
    · rfl
    · exact focusDirectrixConic_ellipse_neg C' v₀ hv₀ ha' he0 he1
  rcases hLu'_eq with hpos | hneg
  · have hu'_u : ⟪u', u⟫_ℝ = 0 := by
      have hLu_in : ⟪L u', u⟫_ℝ = -⟪u', u⟫_ℝ := by
        have := (inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)).2
        rwa [show ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u = L u' by simp only [L]; module] at this
      rw [hpos] at hLu_in
      linarith
    have hu'_cases : u' = n ∨ u' = -n := by
      have hdecomp := ortho_decomp hn hu hun u'
      rw [hu'_u, zero_smul, add_zero] at hdecomp
      have hsq : ⟪u', n⟫_ℝ ^ 2 = 1 := by
        have hnsq := norm_sq_eq_inner_sq_add_inner_rot90_sq hn u'
        rw [ortho_rot90_inner_sq hn hu hun, hu', one_pow, hu'_u, zero_pow two_ne_zero,
          add_zero] at hnsq
        exact hnsq.symm
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; rw [hdecomp, h1, one_smul]
      · right; rw [hdecomp, h1, neg_one_smul]
    have hE_eq := hflip n hn hu'_cases
    rw [hE_eq] at hA hS ⊢
    have hA_mem := hA
    obtain ⟨⟨hAn, hAu⟩, _, ⟨hSn, hSu⟩⟩ := inner_endpoints_sub_chordAxis hAB hn horth f y
    rw [← hC'_eq] at hAn hAu hSn hSu
    rw [mem_focalEllipse_iff hn hu hun ha' he0 he1, hSn, hSu] at hS
    rw [mem_focalEllipse_iff hn hu hun ha' he0 he1, hAn, hAu] at hA
    rw [zero_pow two_ne_zero, zero_div, add_zero, div_eq_one_iff_eq (pow_ne_zero 2 ha'.ne')] at hS
    clear_value y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS with hy_eq | hy_eq
    · have hC'_S : C' = sagittaPoint A B n f - a' • n := by
        rw [hC'_eq, show y = f - a' by linarith, sagittaPoint_def]
        module
      rw [hC'_S] at hA_mem ⊢
      have ha'_eq := ellipseConic_unique hAB hn horth he0 he1 hf ha' hA_mem
      left
      rw [ellipseFocus_def, ellipseDirectrix_def, ellipseCenter_def, ← ha'_eq]
    · exfalso
      have hAn_sq : (-y) ^ 2 / a' ^ 2 = (f + a') ^ 2 / a' ^ 2 := by
        rw [show -y = -(f + a') by linarith, neg_sq]
      have hgt1 : 1 < (f + a') ^ 2 / a' ^ 2 :=
        (one_lt_div (sq_pos_of_pos ha')).mpr
          ((sq_lt_sq₀ ha'.le (by positivity : 0 ≤ f + a')).mpr (lt_add_of_pos_left a' hf))
      have hpos2 : 0 < (-(dist A B / 2)) ^ 2 / (a' ^ 2 * (1 - e ^ 2)) :=
        div_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr (half_pos (dist_pos.mpr hAB)).ne'))
          (mul_pos (sq_pos_of_pos ha') h1e)
      linarith
  · have hu'_n : ⟪u', n⟫_ℝ = 0 := by
      have hLn_in : ⟪L u', n⟫_ℝ = ⟪u', n⟫_ℝ := by
        have := (inner_chordFrame_lincomb hAB hn horth ⟪u', n⟫_ℝ (-⟪u', u⟫_ℝ)).1
        rwa [show ⟪u', n⟫_ℝ • n + (-⟪u', u⟫_ℝ) • u = L u' by simp only [L]; module] at this
      rw [hneg, inner_neg_left] at hLn_in
      linarith
    have hu'_cases : u' = u ∨ u' = -u := by
      have hdecomp := ortho_decomp hn hu hun u'
      rw [hu'_n, zero_smul, zero_add] at hdecomp
      have hsq : ⟪u', u⟫_ℝ ^ 2 = 1 := by
        have hnsq := norm_sq_eq_inner_sq_add_inner_rot90_sq hn u'
        rw [ortho_rot90_inner_sq hn hu hun, hu', one_pow, hu'_n, zero_pow two_ne_zero,
          zero_add] at hnsq
        exact hnsq.symm
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; rw [hdecomp, h1, one_smul]
      · right; rw [hdecomp, h1, neg_one_smul]
    have hE_eq := hflip u hu hu'_cases
    rw [hE_eq] at hA hS ⊢
    have ha'_eq_b : a' = b' / Real.sqrt (1 - e ^ 2) := by
      dsimp only [b']
      field_simp [(Real.sqrt_pos.mpr h1e).ne']
    rw [ha'_eq_b] at hA hS ⊢
    have hA_mem := hA
    obtain ⟨⟨hAn, hAu⟩, _, ⟨hSn, hSu⟩⟩ := inner_endpoints_sub_chordAxis hAB hn horth f y
    rw [← hC'_eq] at hAn hAu hSn hSu
    rw [mem_nonfocalEllipse_iff hn hu hun hb'_pos he0 he1, hSn, hSu] at hS
    rw [mem_nonfocalEllipse_iff hn hu hun hb'_pos he0 he1, hAn, hAu] at hA
    rw [zero_pow two_ne_zero, zero_mul, zero_div, zero_add,
      div_eq_one_iff_eq (pow_ne_zero 2 hb'_pos.ne')] at hS
    clear_value y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS with hy_eq | hy_eq
    · have hC'_S : C' = sagittaPoint A B n f - b' • n := by
        rw [hC'_eq, show y = f - b' by linarith, sagittaPoint_def]
        module
      rw [hC'_S] at hA_mem ⊢
      have hb'_eq := nonfocalEllipseConic_unique hAB hn horth he0 he1 hf hb'_pos hA_mem
      right
      rw [nonfocalEllipseFocus_def, nonfocalEllipseDirectrix_def, nonfocalEllipseMajorAxis_def,
        nonfocalEllipseCenter_def, ← hb'_eq]
    · exfalso
      have hAn_sq : (-y) ^ 2 / b' ^ 2 = (f + b') ^ 2 / b' ^ 2 := by
        rw [show -y = -(f + b') by linarith, neg_sq]
      have hgt1 : 1 < (f + b') ^ 2 / b' ^ 2 :=
        (one_lt_div (sq_pos_of_pos hb'_pos)).mpr
          ((sq_lt_sq₀ hb'_pos.le (by positivity : 0 ≤ f + b')).mpr (lt_add_of_pos_left b' hf))
      have hpos2 : 0 < (-(dist A B / 2)) ^ 2 * (1 - e ^ 2) / b' ^ 2 :=
        div_pos
          (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr (half_pos (dist_pos.mpr hAB)).ne')) h1e)
          (sq_pos_of_pos hb'_pos)
      clear_value b'
      linarith

/-- Non-uniqueness of ellipses of eccentricity `e = √3 / 2` on `[(-2, 0), (2, 0)]` (`f = 1 / 2`). -/
theorem errata_nonunique_ellipse :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let e : ℝ := Real.sqrt 3 / 2
    let f : ℝ := 1 / 2
    let S := sagittaPoint A B n f
    let E₁ := focusDirectrixConic (ellipseFocus A B n e f) (ellipseDirectrix A B n e f) e
    let E₂ := focusDirectrixConic (nonfocalEllipseFocus A B n e f)
      (nonfocalEllipseDirectrix A B n e f) e
    dist A B = 4 ∧ ‖n‖ = 1 ∧ ⟪n, B - A⟫_ℝ = 0 ∧ 0 < e ∧ e < 1 ∧ (A ∈ E₁ ∧ B ∈ E₁ ∧ S ∈ E₁) ∧
      (A ∈ E₂ ∧ B ∈ E₂ ∧ S ∈ E₂) ∧ (∀ Q, Q ∈ E₁ → chordPerpReflect A B n Q ∈ E₁) ∧
      (∀ Q, Q ∈ E₂ → chordPerpReflect A B n Q ∈ E₂) ∧ E₁ ≠ E₂ := by
  intro A B n e f S E₁ E₂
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
  have he0 : 0 < e := by positivity
  have h1e_sq : 1 - e ^ 2 = 1 / 4 := by
    simp only [e]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he1 : e < 1 := (sq_lt_sq₀ he0.le zero_le_one).mp (by linarith)
  have hf : 0 < f := by norm_num
  have hk : 2 * Real.sqrt (1 - e ^ 2) < dist A B / f := by
    rw [hdist]
    refine (sq_lt_sq₀ (by positivity) (by norm_num [f])).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), h1e_sq]
    norm_num [f]
  obtain ⟨ha1, _, _, _, hA1, hB1, hS1⟩ := ellipseConic_mem hAB hn horth he0 he1 hf hk
  obtain ⟨hb2, _, hA2, hB2, hS2⟩ := nonfocalEllipseConic_mem hAB hn horth he0 he1 hf
  refine ⟨hdist, hn, horth, he0, he1, ⟨hA1, hB1, hS1⟩, ⟨hA2, hB2, hS2⟩,
    fun Q hQ ↦ ellipseConic_symm hAB hn horth he0 he1 hf hQ,
    fun Q hQ ↦ nonfocalEllipseConic_symm hAB hn horth he0 he1 hf hQ, ?_⟩
  intro hEq
  set P : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -2]
  have hu := norm_chordUnitDir hAB
  have hun := inner_chordUnitDir_eq_zero horth
  have hP_in : ∀ c : ℝ, ⟪P - (chordMidpoint A B + c • n), n⟫_ℝ = -2 - c ∧
      ⟪P - (chordMidpoint A B + c • n), chordUnitDir A B⟫_ℝ = 0 := by
    intro c
    rw [show P - (chordMidpoint A B + c • n) = (-2 - c) • n + (0 : ℝ) • chordUnitDir A B by
      rw [hmid, zero_add, zero_smul, add_zero]
      ext i
      fin_cases i <;> simp [P, n]]
    exact inner_chordFrame_lincomb hAB hn horth _ _
  have hP_E2 : P ∈ E₂ := by
    simp only [E₂, nonfocalEllipseFocus_def, nonfocalEllipseDirectrix_def,
      nonfocalEllipseMajorAxis_def]
    rw [mem_nonfocalEllipse_iff hn hu hun hb2 he0 he1, nonfocalEllipseCenter_eq_axis,
      (hP_in _).1, (hP_in _).2, nonfocalEllipseMinorAxis_def, hdist, h1e_sq]
    norm_num [f]
  have hP_E1 : P ∈ E₁ := hEq ▸ hP_E2
  simp only [E₁, ellipseFocus_def, ellipseDirectrix_def] at hP_E1
  rw [mem_focalEllipse_iff hn hu hun ha1 he0 he1, ellipseCenter_eq_axis, (hP_in _).1,
    (hP_in _).2, ellipseMajorAxis_def, hdist, h1e_sq] at hP_E1
  norm_num [f] at hP_E1

/-- Concrete focal-axis ellipse witness on `((-2, 0), (2, 0))` with `e = 1 / 2` and `f = 1`. -/
theorem ellipseConic_witness :
    let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let a : ℝ := ellipseMajorAxis (dist A B) (1 / 2) (dist A B / 1)
    let F := ellipseFocus A B n (1 / 2) 1
    let L := ellipseDirectrix A B n (1 / 2) 1
    a = 19 / 6 ∧ A ∈ focusDirectrixConic F L (1 / 2) ∧ B ∈ focusDirectrixConic F L (1 / 2) ∧
      sagittaPoint A B n 1 ∈ focusDirectrixConic F L (1 / 2) := by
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
  have hk : 2 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < dist A B / 1 := by
    rw [hdist, div_one]
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
  obtain ⟨_, _, _, _, hA, hB, hS⟩ :=
    ellipseConic_mem hAB hn horth (by norm_num) (by norm_num) zero_lt_one hk
  exact ⟨by dsimp only [a]; rw [ellipseMajorAxis_def, hdist]; norm_num, hA, hB, hS⟩

end EllipseClassification

end Papers.arxiv_2511_00007
