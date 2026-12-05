module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2506_19371.DihedralBraidFullAut

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix D (Part 2): Torsion Conjugacy Classes in `GL(2, ℤ)` and `Aut(F₂)`

This module formalizes the second part of Appendix D (*coCorollaire (i)–(ii)*,
`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`, lines 3010–3047) of Alexis Marin,
*"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$"*
(`arXiv:2506.19371v1`), under standard Lean axioms:

1. **Appendix D Co-Corollary (i): Torsion Conjugacy Classes in `GL(2, ℤ)`** (lines 3011–3027):
   proves that every `det = -1` finite-order element of `GL(2, ℤ)` satisfies `g ^ 2 = 1` and is
   conjugate in `GL(2, ℤ)` to `matD = [[0, 1], [1, 0]]` or `matSD = [[-1, 0], [0, 1]]`, shows
   that `matD` collapses the inverse pairs of orders `3`, `4`, and `6` from `SL(2, ℤ)` into
   single `GL(2, ℤ)` conjugacy classes, proves pairwise non-conjugacy of the six nontrivial
   torsion representatives (`-1`, `matD`, `matSD`, `(matB * matA) ^ 2`, `matS`, `matB * matA`),
   and establishes the full torsion classification in `GL(2, ℤ)`.
2. **Appendix D Co-Corollary (ii): Torsion in `Aut(F₂)` and Source Statement Discrepancies**
   (lines 3029–3047):
   - Formalizes both source statement discrepancies in the literal wording of Co-Corollary (ii)
     (lines 3029–3040): `Aut⁺(F₂)` cannot lift `matD` or `matSD`
     (`appendixD_cocorollary_part_ii_autPlusF2_lift_false`), and even in the intended full group
     `Aut(F₂)`, the five-representative list `{σ, δ, ιδ, ζ, ι}` omits a sixth nontrivial torsion
     conjugacy class `sdConjAut = MulAut.conj genU * (iotaAut * deltaAut)` lifting `matSD` of
     order `2` (`appendixD_cocorollary_part_ii_five_reps_incomplete`,
     `sdConjAut_not_isConj_iotaAut_mul_deltaAut`).
   - Proves the sharp classification on `Aut(F₂)`: `Aut(F₂)` has no element of order `6`
     (`appendixD_cocorollary_autF2_no_order_six`), every finite-order element has order in
     `{1, 2, 3, 4}` (`appendixD_cocorollary_autF2_orderOf_mem`), every nontrivial finite-order
     element is conjugate in `Aut(F₂)` to a unique representative among the six pairwise
     non-conjugate automorphisms `[sigmaAut, deltaAut, iotaAut * deltaAut, sdConjAut, zetaAut,
     iotaAut]` (`appendixD_cocorollary_autF2_isConj`,
     `autF2_six_torsion_reps_pairwise_not_isConj`), and proves the equal-order lift
     characterization (`appendixD_cocorollary_autF2_lift_by_order`).

## Main declarations

- `Papers.arxiv_2506_19371.gl2z_sq_eq_one_of_det_neg_one`,
  `Papers.arxiv_2506_19371.gl2z_orderOf_eq_two_of_det_neg_one`,
  `Papers.arxiv_2506_19371.gl2z_isConj_matD_or_matSD_of_det_neg_one`,
  `Papers.arxiv_2506_19371.gl2z_six_torsion_reps_pairwise_not_isConj`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_gl2z_isConj`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_gl2z_orderOf`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_gl2z_isConj_by_orderOf`.
- `Papers.arxiv_2506_19371.autAbelianHom_fin2_surjective`,
  `Papers.arxiv_2506_19371.orderOf_autAbelianHom_eq_of_isOfFinOrder`,
  `Papers.arxiv_2506_19371.sdConjAut`,
  `Papers.arxiv_2506_19371.orderOf_sdConjAut`,
  `Papers.arxiv_2506_19371.autAbelianHom_sdConjAut`,
  `Papers.arxiv_2506_19371.sdConjAut_not_isConj_iotaAut_mul_deltaAut`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_part_ii_autPlusF2_lift_false`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_part_ii_five_reps_incomplete`,
  `Papers.arxiv_2506_19371.autF2_six_torsion_reps_pairwise_not_isConj`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_no_order_six`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_orderOf_mem`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_isConj`,
  `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_lift_by_order`.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`, lines 3010–3047):
  - Lines 3011–3027 (Appendix D Co-Corollary (i)): `gl2z_six_torsion_reps_pairwise_not_isConj`,
    `appendixD_cocorollary_gl2z_isConj`, `appendixD_cocorollary_gl2z_orderOf`,
    `appendixD_cocorollary_gl2z_isConj_by_orderOf`.
  - Lines 3029–3047 (Appendix D Co-Corollary (ii)):
    `appendixD_cocorollary_part_ii_autPlusF2_lift_false`,
    `appendixD_cocorollary_part_ii_five_reps_incomplete`,
    `autF2_six_torsion_reps_pairwise_not_isConj`, `appendixD_cocorollary_autF2_no_order_six`,
    `appendixD_cocorollary_autF2_orderOf_mem`, `appendixD_cocorollary_autF2_isConj`,
    `appendixD_cocorollary_autF2_lift_by_order`.

## Formalization Notes

Two source statement discrepancies at
`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3029-3040` (`arXiv:2506.19371v1`), formalized with
explicit counterexamples and sharp repair here and documented in
`README.md#formalization-notes`:
1. Line 3031 writes `Aut⁺(F₂)` instead of `Aut(F₂)` (`matD`, `matSD` do not lift into
   `Aut⁺(F₂)`).
2. Lines 3032–3040 list five torsion conjugacy representatives `{σ, δ, ιδ, ζ, ι}`, omitting
   `sdConjAut = MulAut.conj genU * (iotaAut * deltaAut)`, which lifts `matSD` with order `2` and
   is not conjugate in `Aut(F₂)` to `iotaAut * deltaAut`.
-/

public section

namespace Papers.arxiv_2506_19371

open TauCeti TauCeti.BraidGroup
open scoped MatrixGroups

private lemma isConj_orderOf_eq {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective a).symm

private lemma isConj_map {G H : Type*} [Group G] [Group H] (f : G →* H) {a b : G}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h; exact isConj_iff.mpr ⟨f c, by simp [map_mul, map_inv]⟩

/-! ### 1. Appendix D Co-Corollary (i): Torsion Conjugacy Classes in `GL(2, ℤ)` -/

section AppendixDCoCorollaryGL2Z

private lemma matD_inv : matD⁻¹ = matD :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, matD_sq])

private lemma toGL_sl2z_injective :
    Function.Injective (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ) :=
  fun _ _ h ↦ Subtype.ext (congrArg Units.val h)

private lemma orderOf_toGL_sl2z (M : SL(2, ℤ)) :
    orderOf (Matrix.SpecialLinearGroup.toGL M) = orderOf M :=
  orderOf_injective (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ)
    toGL_sl2z_injective M

private lemma orderOf_neg_one_gl2z : orderOf (-1 : GL (Fin 2) ℤ) = 2 := by
  have hneg : (-1 : GL (Fin 2) ℤ) = Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ℤ)) :=
    Units.ext rfl
  rw [hneg, orderOf_toGL_sl2z]
  exact orderOf_eq_prime (by decide) fun h1 ↦ by
    have h00 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
    simp at h00

private lemma gl2z_det_eq_one_or_neg_one' (g : GL (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1 :=
  Int.isUnit_iff.mp (Matrix.isUnit_det_of_left_inverse
    (B := ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ))
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]))

/-- `matD` conjugates `toGL (matB * matA)` to `toGL (matB * matA)⁻¹`. -/
theorem matD_conj_matB_mul_matA :
    matD * Matrix.SpecialLinearGroup.toGL (matB * matA) * matD⁻¹ =
      Matrix.SpecialLinearGroup.toGL (matB * matA)⁻¹ := by
  apply Units.ext; ext i j
  rw [Units.val_mul, Units.val_mul, matD_inv, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_matD, coe_matB_mul_matA,
    coe_matB_mul_matA_inv]
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; decide)

/-- In `GL(2, ℤ)`, `toGL (matB * matA)⁻¹` is conjugate to `toGL (matB * matA)`. -/
theorem isConj_toGL_matB_mul_matA_inv :
    IsConj (Matrix.SpecialLinearGroup.toGL (matB * matA)⁻¹)
      (Matrix.SpecialLinearGroup.toGL (matB * matA)) :=
  (isConj_iff.mpr ⟨matD, matD_conj_matB_mul_matA⟩).symm

/-- In `GL(2, ℤ)`, `toGL ((matB * matA) ^ (-2 : ℤ))` is conjugate to
`toGL ((matB * matA) ^ 2)`. -/
theorem isConj_toGL_matB_mul_matA_inv_sq :
    IsConj (Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ (-2 : ℤ)))
      (Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2)) := by
  refine (isConj_iff.mpr ⟨matD, ?_⟩).symm
  have hsq := congrArg (fun g : GL (Fin 2) ℤ ↦ g ^ 2) matD_conj_matB_mul_matA
  rw [conj_pow, ← map_pow, ← map_pow, inv_pow] at hsq
  simpa [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_pow] using hsq

/-- In `GL(2, ℤ)`, `toGL matS⁻¹` is conjugate to `toGL matS`. -/
theorem isConj_toGL_matS_inv :
    IsConj (Matrix.SpecialLinearGroup.toGL matS⁻¹) (Matrix.SpecialLinearGroup.toGL matS) := by
  refine (isConj_iff.mpr ⟨matD, ?_⟩).symm
  apply Units.ext; ext i j
  rw [Units.val_mul, Units.val_mul, matD_inv, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_matD, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, matS_zero_zero, matS_zero_one, matS_one_zero, matS_one_one]; decide)

private lemma sl2z_conj_trace_eq {C R : SL(2, ℤ)} :
    ((C * R * C⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        ((C * R * C⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      (R : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (R : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
  have hdet : (C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (C : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (C : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (C : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact C.prop
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((R : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (R : Matrix (Fin 2) (Fin 2) ℤ) 1 1) *
    hdet

private lemma sl2z_finOrder_trace_le_one {M : SL(2, ℤ)} (hfin : IsOfFinOrder M) (hM1 : M ≠ 1) :
    (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≤ 1 := by
  have htr {R : SL(2, ℤ)} (hc : IsConj M R) :
      (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
        (R : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (R : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    obtain ⟨C, hc'⟩ := isConj_iff.mp hc
    calc (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1
        = ((C⁻¹ * R * (C⁻¹)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
            ((C⁻¹ * R * (C⁻¹)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
          rw [show C⁻¹ * R * (C⁻¹)⁻¹ = M by rw [← hc']; group]
      _ = (R : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (R : Matrix (Fin 2) (Fin 2) ℤ) 1 1 :=
          sl2z_conj_trace_eq
  rcases appendixC_cocorollary_sl2z_isConj hfin hM1 with hc | hc | hc | hc | hc | hc | hc
  · rw [htr hc]; simp
  · rw [htr hc]; simp [matS_zero_zero, matS_one_one]
  · rw [htr hc]
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, matS_zero_zero, matS_one_one]
  · rw [htr hc, coe_matB_mul_matA]; simp
  · rw [htr hc, coe_matB_mul_matA_inv]; simp
  · rw [htr hc, coe_matB_mul_matA_sq]; simp
  · rw [htr hc, coe_matB_mul_matA_inv_sq]; simp

/-- Every finite-order matrix `g : GL (Fin 2) ℤ` with determinant `-1` satisfies `g ^ 2 = 1`. -/
theorem gl2z_sq_eq_one_of_det_neg_one {g : GL (Fin 2) ℤ} (hfin : IsOfFinOrder g)
    (hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1) : g ^ 2 = 1 := by
  have hdet2 : ((g ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, hdet]; norm_num
  let M : SL(2, ℤ) := ⟨((g ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ), hdet2⟩
  have hto : Matrix.SpecialLinearGroup.toGL M = g ^ 2 := Units.ext rfl
  have hfinM : IsOfFinOrder M := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨k, hk, hgk⟩ := hfin
    refine ⟨k, hk, toGL_sl2z_injective ?_⟩
    rw [(Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_pow, hto,
      (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_one, ← pow_mul, mul_comm,
      pow_mul, hgk, one_pow]
  have hge2 :
      2 ≤ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    have hdet' := hdet; rw [Matrix.det_fin_two] at hdet'
    have hsq : ((g ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [Units.val_pow_eq_pow_val, sq]
    change 2 ≤ ((g ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      ((g ^ 2 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    rw [hsq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1)]
  by_cases hM1 : M = 1
  · rw [← hto, hM1, (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_one]
  · exfalso; have := sl2z_finOrder_trace_le_one hfinM hM1; omega

/-- Every finite-order matrix `g : GL (Fin 2) ℤ` with determinant `-1` has order `2`. -/
theorem gl2z_orderOf_eq_two_of_det_neg_one {g : GL (Fin 2) ℤ} (hfin : IsOfFinOrder g)
    (hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1) : orderOf g = 2 :=
  orderOf_eq_prime (gl2z_sq_eq_one_of_det_neg_one hfin hdet) fun h1 ↦ by
    rw [h1, Units.val_one, Matrix.det_one] at hdet; omega

private lemma gl2z_det_neg_one_primitive_eigenvector {a b c : ℤ} (hdet : a ^ 2 + b * c = 1) :
    ∃ x y : ℤ, IsCoprime x y ∧ a * x + b * y = x ∧ c * x - a * y = y := by
  by_cases hb : b = 0
  · subst hb; rw [zero_mul, add_zero] at hdet
    rcases sq_eq_one_iff.mp hdet with ha | ha <;> subst ha
    · rcases Int.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨1, m, isCoprime_one_left, by ring, by ring⟩
      · exact ⟨2, 2 * m + 1, ⟨-m, 1, by ring⟩, by ring, by ring⟩
    · exact ⟨0, 1, isCoprime_zero_left.mpr isUnit_one, by ring, by ring⟩
  · let d : ℤ := Int.gcd b (1 - a)
    have hd_pos : 0 < d := by positivity [Int.gcd_pos_of_ne_zero_left (1 - a) hb]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hdb : d ∣ b := Int.gcd_dvd_left b (1 - a)
    have hda : d ∣ (1 - a) := Int.gcd_dvd_right b (1 - a)
    let x : ℤ := b / d
    let y : ℤ := (1 - a) / d
    have hdx : d * x = b := Int.mul_ediv_cancel' hdb
    have hdy : d * y = 1 - a := Int.mul_ediv_cancel' hda
    refine ⟨x, y, ?_, mul_left_cancel₀ hd_ne ?_, mul_left_cancel₀ hd_ne ?_⟩
    · refine ⟨Int.gcdA b (1 - a), Int.gcdB b (1 - a), mul_left_cancel₀ hd_ne ?_⟩
      have hbez := Int.gcd_eq_gcd_ab b (1 - a)
      dsimp only [d] at hdx hdy ⊢
      calc d * (Int.gcdA b (1 - a) * x + Int.gcdB b (1 - a) * y)
          = (d * x) * Int.gcdA b (1 - a) + (d * y) * Int.gcdB b (1 - a) := by ring
        _ = b * Int.gcdA b (1 - a) + (1 - a) * Int.gcdB b (1 - a) := by rw [hdx, hdy]
        _ = d := hbez.symm
        _ = d * 1 := (mul_one d).symm
    · calc d * (a * x + b * y) = a * (d * x) + b * (d * y) := by ring
        _ = a * b + b * (1 - a) := by rw [hdx, hdy]
        _ = b := by ring
        _ = d * x := hdx.symm
    · calc d * (c * x - a * y) = c * (d * x) - a * (d * y) := by ring
        _ = c * b - a * (1 - a) := by rw [hdx, hdy]
        _ = 1 - a := by linear_combination hdet
        _ = d * y := hdy.symm

private lemma matB_conj_aux :
    Matrix.SpecialLinearGroup.toGL matB *
        { val := !![1, 1; 0, -1], inv := !![1, 1; 0, -1]
          val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
          inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide } *
        (Matrix.SpecialLinearGroup.toGL matB)⁻¹ = matD := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul,
    ← (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_inv,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matD]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, matB_zero_zero, matB_zero_one,
      matB_one_zero, matB_one_one]

/-- Every finite-order matrix `g : GL (Fin 2) ℤ` with determinant `-1` is conjugate in
`GL(2, ℤ)` to `matD` or `matSD`. -/
theorem gl2z_isConj_matD_or_matSD_of_det_neg_one {g : GL (Fin 2) ℤ} (hfin : IsOfFinOrder g)
    (hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1) : IsConj g matD ∨ IsConj g matSD := by
  have hsq : g ^ 2 = 1 := gl2z_sq_eq_one_of_det_neg_one hfin hdet
  let a : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hsq_mat : (g : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Units.val_mul, ← sq, hsq, Units.val_one]
  have hsq00 : a * a + b * c = 1 := by
    have h0 := congrFun (congrFun hsq_mat 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
    simpa [Matrix.one_apply_eq] using h0
  have hsq11 : c * b + d * d = 1 := by
    have h1 := congrFun (congrFun hsq_mat 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simpa [Matrix.one_apply_eq] using h1
  have hdet' : a * d - b * c = -1 := by simpa [Matrix.det_fin_two] using hdet
  have had : d = -a := by
    have hsq_sum : (a + d) ^ 2 = 0 := by linear_combination hsq00 + hsq11 + 2 * hdet'
    exact eq_neg_of_add_eq_zero_right (sq_eq_zero_iff.mp hsq_sum)
  have hbc : a ^ 2 + b * c = 1 := by linear_combination hsq00
  obtain ⟨x, y, ⟨u, v, huv⟩, hx, hy⟩ := gl2z_det_neg_one_primitive_eigenvector hbc
  let U : GL (Fin 2) ℤ :=
    { val := !![x, -v; y, u]
      inv := !![u, v; -y, x]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [huv]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [huv] }
  let h : GL (Fin 2) ℤ := U⁻¹ * g * U
  have hh00 : (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    simp only [h, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (u * a + v * c) * x + (u * b + v * d) * y = 1
    calc (u * a + v * c) * x + (u * b + v * d) * y
        = u * (a * x + b * y) + v * (c * x - a * y) := by rw [had]; ring
      _ = u * x + v * y := by rw [hx, hy]
      _ = 1 := huv
  have hh10 : (h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    simp only [h, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (-y * a + x * c) * x + (-y * b + x * d) * y = 0
    calc (-y * a + x * c) * x + (-y * b + x * d) * y
        = -y * (a * x + b * y) + x * (c * x - a * y) := by rw [had]; ring
      _ = -y * x + x * y := by rw [hx, hy]
      _ = 0 := by ring
  have hhdet : (h : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
    have hUdet : ((U⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det *
        (U : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    rw [show (h : Matrix (Fin 2) (Fin 2) ℤ).det =
        (((U⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det *
          (U : Matrix (Fin 2) (Fin 2) ℤ).det) * (g : Matrix (Fin 2) (Fin 2) ℤ).det by
      simp only [h, Units.val_mul, Matrix.det_mul]; ring, hUdet, one_mul, hdet]
  have hh11 : (h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 := by
    rw [Matrix.det_fin_two, hh00, hh10] at hhdet; omega
  let k : ℤ := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let q : ℤ := k / 2
  let V : GL (Fin 2) ℤ :=
    { val := !![1, q; 0, 1]
      inv := !![1, -q; 0, 1]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  have hh_mat : (h : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j
    · exact hh00
    · rfl
    · exact hh10
    · exact hh11
  have hmod : k - 2 * q = 0 ∨ k - 2 * q = 1 := by omega
  rcases hmod with h0 | h1
  · refine Or.inr (isConj_iff.mpr ⟨matD * V * U⁻¹, ?_⟩)
    apply Units.ext; ext i j
    simp only [Units.val_mul, mul_inv_rev, inv_inv]
    have hV : (V : Matrix (Fin 2) (Fin 2) ℤ) * (h : Matrix (Fin 2) (Fin 2) ℤ) *
        ((V⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := by
      rw [hh_mat]
      change !![1, q; 0, 1] * !![1, k; 0, -1] * !![1, -q; 0, 1] = !![1, 0; 0, -1]
      ext i' j'; fin_cases i' <;> fin_cases j' <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; omega
    have hD : (matD : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, -1] *
        ((matD⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
          (matSD : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [matD_inv, coe_matD, coe_matSD]
      ext i' j'; fin_cases i' <;> fin_cases j' <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hcon := congrFun (congrFun hD i) j
    rw [← hV] at hcon
    simpa [h, Units.val_mul, mul_assoc] using hcon
  · refine Or.inl (isConj_iff.mpr ⟨Matrix.SpecialLinearGroup.toGL matB * V * U⁻¹, ?_⟩)
    have hV : V * h * V⁻¹ =
        { val := !![1, 1; 0, -1], inv := !![1, 1; 0, -1]
          val_inv := by ext i' j'; fin_cases i' <;> fin_cases j' <;> decide
          inv_val := by ext i' j'; fin_cases i' <;> fin_cases j' <;> decide } := by
      apply Units.ext; rw [Units.val_mul, Units.val_mul, hh_mat]
      change !![1, q; 0, 1] * !![1, k; 0, -1] * !![1, -q; 0, 1] = !![1, 1; 0, -1]
      ext i' j'; fin_cases i' <;> fin_cases j' <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; omega
    rw [show (Matrix.SpecialLinearGroup.toGL matB * V * U⁻¹) * g *
          (Matrix.SpecialLinearGroup.toGL matB * V * U⁻¹)⁻¹ =
        Matrix.SpecialLinearGroup.toGL matB * (V * h * V⁻¹) *
          (Matrix.SpecialLinearGroup.toGL matB)⁻¹ by simp [h, mul_assoc], hV]
    exact matB_conj_aux

private lemma not_isConj_of_det_ne {g h : GL (Fin 2) ℤ}
    (hne : (g : Matrix (Fin 2) (Fin 2) ℤ).det ≠ (h : Matrix (Fin 2) (Fin 2) ℤ).det) :
    ¬IsConj g h := by
  rintro hc; obtain ⟨C, rfl⟩ := isConj_iff.mp hc; apply hne
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_assoc,
    mul_comm (g : Matrix (Fin 2) (Fin 2) ℤ).det, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]

private lemma not_isConj_matD_matSD : ¬IsConj matD matSD := by
  rintro hc; obtain ⟨C, hC⟩ := isConj_iff.mp hc
  have hmul : (C : Matrix (Fin 2) (Fin 2) ℤ) * (matD : Matrix (Fin 2) (Fin 2) ℤ) =
      (matSD : Matrix (Fin 2) (Fin 2) ℤ) * (C : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 := congrArg Units.val (eq_mul_inv_iff_mul_eq.mp hC.symm)
    simpa [Units.val_mul] using h1.symm
  have h00 := congrFun (congrFun hmul 0) 0
  have h10 := congrFun (congrFun hmul 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, coe_matD, coe_matSD, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero, neg_mul]
    at h00 h10
  have hc01 : (C : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -(C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    simpa using h00
  have hc11 : (C : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (C : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    simpa using h10
  have hdet := gl2z_det_eq_one_or_neg_one' C
  rw [Matrix.det_fin_two, hc01, hc11] at hdet
  have hev : (C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (C : Matrix (Fin 2) (Fin 2) ℤ) 1 0 -
      -(C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (C : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      2 * ((C : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (C : Matrix (Fin 2) (Fin 2) ℤ) 1 0) := by ring
  omega

/-- The six nontrivial torsion representatives `-1`, `matD`, `matSD`,
`toGL ((matB * matA) ^ 2)`, `toGL matS`, and `toGL (matB * matA)` are pairwise non-conjugate in
`GL(2, ℤ)`. -/
theorem gl2z_six_torsion_reps_pairwise_not_isConj :
    let reps : List (GL (Fin 2) ℤ) :=
      [-1, matD, matSD, Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2),
        Matrix.SpecialLinearGroup.toGL matS, Matrix.SpecialLinearGroup.toGL (matB * matA)]
    reps.Pairwise fun g h ↦ ¬IsConj g h := by
  have hneg_det : ((-1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Units.val_neg, Units.val_one, Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num
  have hord {a b : GL (Fin 2) ℤ} (h : orderOf a ≠ orderOf b) : ¬IsConj a b := fun hc ↦
    h (isConj_orderOf_eq hc)
  have hord2 : orderOf (-1 : GL (Fin 2) ℤ) = 2 := orderOf_neg_one_gl2z
  have hord3 : orderOf (Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2)) = 3 := by
    rw [orderOf_toGL_sl2z, orderOf_matB_mul_matA_sq]
  have hord4 : orderOf (Matrix.SpecialLinearGroup.toGL matS) = 4 := by
    rw [orderOf_toGL_sl2z, orderOf_matS]
  have hord6 : orderOf (Matrix.SpecialLinearGroup.toGL (matB * matA)) = 6 := by
    rw [orderOf_toGL_sl2z, orderOf_matB_mul_matA]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
  refine ⟨⟨not_isConj_of_det_ne (by rw [hneg_det, matD_det]; decide),
      not_isConj_of_det_ne (by rw [hneg_det, matSD_det]; decide),
      hord (by rw [hord2, hord3]; decide), hord (by rw [hord2, hord4]; decide),
      hord (by rw [hord2, hord6]; decide)⟩,
    ⟨not_isConj_matD_matSD, hord (by rw [orderOf_matD, hord3]; decide),
      hord (by rw [orderOf_matD, hord4]; decide), hord (by rw [orderOf_matD, hord6]; decide)⟩,
    ⟨hord (by rw [orderOf_matSD, hord3]; decide), hord (by rw [orderOf_matSD, hord4]; decide),
      hord (by rw [orderOf_matSD, hord6]; decide)⟩,
    ⟨hord (by rw [hord3, hord4]; decide), hord (by rw [hord3, hord6]; decide)⟩,
    hord (by rw [hord4, hord6]; decide)⟩

/-- **Appendix D Co-Corollary (i)**: every nontrivial finite-order matrix `g : GL(2, ℤ)` is
conjugate in `GL(2, ℤ)` to one of the six pairwise non-conjugate representatives `-1`, `matD`,
`matSD`, `toGL ((matB * matA) ^ 2)`, `toGL matS`, or `toGL (matB * matA)`. -/
theorem appendixD_cocorollary_gl2z_isConj {g : GL (Fin 2) ℤ} (hg : IsOfFinOrder g)
    (hg1 : g ≠ 1) :
    IsConj g (-1 : GL (Fin 2) ℤ) ∨ IsConj g matD ∨ IsConj g matSD ∨
      IsConj g (Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2)) ∨
      IsConj g (Matrix.SpecialLinearGroup.toGL matS) ∨
      IsConj g (Matrix.SpecialLinearGroup.toGL (matB * matA)) := by
  rcases gl2z_det_eq_one_or_neg_one' g with hpos | hneg
  · let M : SL(2, ℤ) := ⟨(g : Matrix (Fin 2) (Fin 2) ℤ), hpos⟩
    have hto : Matrix.SpecialLinearGroup.toGL M = g := Units.ext rfl
    have hfinM : IsOfFinOrder M := by
      rw [isOfFinOrder_iff_pow_eq_one] at hg ⊢
      obtain ⟨k, hk, hgk⟩ := hg
      refine ⟨k, hk, toGL_sl2z_injective ?_⟩
      rw [(Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_pow, hto,
        (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_one, hgk]
    have hM1 : M ≠ 1 := fun h1 ↦ hg1 (by
      rw [← hto, h1, (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).map_one])
    have hc {R : SL(2, ℤ)} (h : IsConj M R) : IsConj g (Matrix.SpecialLinearGroup.toGL R) := by
      rw [← hto]
      exact isConj_map (Matrix.SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ) h
    have hneg_eq : Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ℤ)) = (-1 : GL (Fin 2) ℤ) :=
      Units.ext rfl
    rcases appendixC_cocorollary_sl2z_isConj hfinM hM1 with h | h | h | h | h | h | h
    · exact Or.inl (hneg_eq ▸ hc h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hc h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hc h).trans isConj_toGL_matS_inv)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hc h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hc h).trans isConj_toGL_matB_mul_matA_inv)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hc h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((hc h).trans isConj_toGL_matB_mul_matA_inv_sq))))
  · rcases gl2z_isConj_matD_or_matSD_of_det_neg_one hg hneg with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- Every finite-order matrix `g : GL(2, ℤ)` has multiplicative order in `{1, 2, 3, 4, 6}`. -/
theorem appendixD_cocorollary_gl2z_orderOf {g : GL (Fin 2) ℤ} (hg : IsOfFinOrder g) :
    orderOf g ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  by_cases hg1 : g = 1
  · simp [hg1]
  · rcases appendixD_cocorollary_gl2z_isConj hg hg1 with hc | hc | hc | hc | hc | hc <;>
      rw [isConj_orderOf_eq hc]
    · rw [orderOf_neg_one_gl2z]; decide
    · rw [orderOf_matD]; decide
    · rw [orderOf_matSD]; decide
    · rw [orderOf_toGL_sl2z, orderOf_matB_mul_matA_sq]; decide
    · rw [orderOf_toGL_sl2z, orderOf_matS]; decide
    · rw [orderOf_toGL_sl2z, orderOf_matB_mul_matA]; decide

/-- Order-by-order torsion classification in `GL(2, ℤ)`: three conjugacy classes of order `2`
(`-1`, `matD`, `matSD`), and one each of orders `3`, `4`, and `6`. -/
theorem appendixD_cocorollary_gl2z_isConj_by_orderOf (g : GL (Fin 2) ℤ) :
    (orderOf g = 2 ↔ IsConj g (-1 : GL (Fin 2) ℤ) ∨ IsConj g matD ∨ IsConj g matSD) ∧
      (orderOf g = 3 ↔ IsConj g (Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2))) ∧
      (orderOf g = 4 ↔ IsConj g (Matrix.SpecialLinearGroup.toGL matS)) ∧
      (orderOf g = 6 ↔ IsConj g (Matrix.SpecialLinearGroup.toGL (matB * matA))) := by
  have hfin {k : ℕ} (hk : 0 < k) (h : orderOf g = k) : IsOfFinOrder g :=
    orderOf_pos_iff.mp (h ▸ hk)
  have hne1 {k : ℕ} (hk : k ≠ 1) (h : orderOf g = k) : g ≠ 1 :=
    fun h1 ↦ hk (by simpa [h1] using h.symm)
  have hbad {R : GL (Fin 2) ℤ} {k : ℕ} (hc : IsConj g R) (hR : orderOf R ≠ k)
      (hg : orderOf g = k) : False := hR ((isConj_orderOf_eq hc).symm.trans hg)
  have hord2 := orderOf_neg_one_gl2z
  have hord3 : orderOf (Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2)) = 3 := by
    rw [orderOf_toGL_sl2z, orderOf_matB_mul_matA_sq]
  have hord4 : orderOf (Matrix.SpecialLinearGroup.toGL matS) = 4 := by
    rw [orderOf_toGL_sl2z, orderOf_matS]
  have hord6 : orderOf (Matrix.SpecialLinearGroup.toGL (matB * matA)) = 6 := by
    rw [orderOf_toGL_sl2z, orderOf_matB_mul_matA]
  refine ⟨⟨fun h2 ↦ ?_, fun hc ↦ by
      rcases hc with h | h | h <;> rw [isConj_orderOf_eq h]
      exacts [hord2, orderOf_matD, orderOf_matSD]⟩,
    ⟨fun h3 ↦ ?_, fun hc ↦ (isConj_orderOf_eq hc).trans hord3⟩,
    ⟨fun h4 ↦ ?_, fun hc ↦ (isConj_orderOf_eq hc).trans hord4⟩,
    ⟨fun h6 ↦ ?_, fun hc ↦ (isConj_orderOf_eq hc).trans hord6⟩⟩
  · rcases appendixD_cocorollary_gl2z_isConj (hfin (by decide) h2) (hne1 (by decide) h2) with
      hc | hc | hc | hc | hc | hc
    exacts [Or.inl hc, Or.inr (Or.inl hc), Or.inr (Or.inr hc),
      absurd h2 (hbad hc (by rw [hord3]; decide)),
      absurd h2 (hbad hc (by rw [hord4]; decide)),
      absurd h2 (hbad hc (by rw [hord6]; decide))]
  · rcases appendixD_cocorollary_gl2z_isConj (hfin (by decide) h3) (hne1 (by decide) h3) with
      hc | hc | hc | hc | hc | hc
    exacts [absurd h3 (hbad hc (by rw [hord2]; decide)),
      absurd h3 (hbad hc (by rw [orderOf_matD]; decide)),
      absurd h3 (hbad hc (by rw [orderOf_matSD]; decide)), hc,
      absurd h3 (hbad hc (by rw [hord4]; decide)),
      absurd h3 (hbad hc (by rw [hord6]; decide))]
  · rcases appendixD_cocorollary_gl2z_isConj (hfin (by decide) h4) (hne1 (by decide) h4) with
      hc | hc | hc | hc | hc | hc
    exacts [absurd h4 (hbad hc (by rw [hord2]; decide)),
      absurd h4 (hbad hc (by rw [orderOf_matD]; decide)),
      absurd h4 (hbad hc (by rw [orderOf_matSD]; decide)),
      absurd h4 (hbad hc (by rw [hord3]; decide)), hc,
      absurd h4 (hbad hc (by rw [hord6]; decide))]
  · rcases appendixD_cocorollary_gl2z_isConj (hfin (by decide) h6) (hne1 (by decide) h6) with
      hc | hc | hc | hc | hc | hc
    exacts [absurd h6 (hbad hc (by rw [hord2]; decide)),
      absurd h6 (hbad hc (by rw [orderOf_matD]; decide)),
      absurd h6 (hbad hc (by rw [orderOf_matSD]; decide)),
      absurd h6 (hbad hc (by rw [hord3]; decide)),
      absurd h6 (hbad hc (by rw [hord4]; decide)), hc]

end AppendixDCoCorollaryGL2Z

/-! ### 2. Appendix D Co-Corollary (ii): Torsion in `Aut(F₂)` and Source Discrepancies -/

section AppendixDCoCorollaryAutF2

private noncomputable def abVec2 (z : FreeGroup (Fin 2)) : Fin 2 → ℤ :=
  abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of z))

@[simp] private lemma abVec2_one : abVec2 1 = 0 := by simp [abVec2]

@[simp] private lemma abVec2_mul (x y : FreeGroup (Fin 2)) : abVec2 (x * y) = abVec2 x + abVec2 y :=
  by simp [abVec2, map_mul Group.Abelianization.of, ofMul_mul]

@[simp] private lemma abVec2_inv (x : FreeGroup (Fin 2)) : abVec2 x⁻¹ = -abVec2 x := by
  simp [abVec2, map_inv Group.Abelianization.of, ofMul_inv]

private lemma abVec2_map (φ : MulAut (FreeGroup (Fin 2))) (x : FreeGroup (Fin 2)) :
    abVec2 (φ x) = (endAbelianMat φ.toMonoidHom).mulVec (abVec2 x) :=
  abelianizationFreeGroupEquiv_map φ.toMonoidHom x

private lemma abFree2_genU : abVec2 genU = ![1, 0] := by
  ext i; fin_cases i <;> simp [abVec2, genU_def]

/-- Surjectivity of `ρ : Aut(F₂) →* GL(2, ℤ)`. -/
theorem autAbelianHom_fin2_surjective : Function.Surjective (autAbelianHom (n := 2)) := by
  intro g
  rcases gl2z_det_eq_one_or_neg_one' g with hpos | hneg
  · obtain ⟨⟨φ, _⟩, hφ⟩ := autPlusToSL2Z_surjective ⟨(g : Matrix (Fin 2) (Fin 2) ℤ), hpos⟩
    refine ⟨φ, Units.ext ?_⟩
    simpa [coe_autPlusToSL2Z, coe_autAbelianHom] using congrArg Subtype.val hφ
  · have hpos : ((g * matD : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Units.val_mul, Matrix.det_mul, hneg, matD_det]; norm_num
    obtain ⟨⟨φ, _⟩, hφ⟩ :=
      autPlusToSL2Z_surjective ⟨((g * matD : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ), hpos⟩
    refine ⟨φ * deltaAut, ?_⟩
    have hφ' : autAbelianHom φ = g * matD := by
      apply Units.ext
      simpa [coe_autPlusToSL2Z, coe_autAbelianHom] using congrArg Subtype.val hφ
    rw [map_mul, hφ', autAbelianHom_deltaAut, mul_assoc, ← sq, matD_sq, mul_one]

/-- For every finite-order `φ : Aut(F₂)`, `autAbelianHom φ` has the same multiplicative order
as `φ`. -/
theorem orderOf_autAbelianHom_eq_of_isOfFinOrder {φ : MulAut (FreeGroup (Fin 2))}
    (hfin : IsOfFinOrder φ) : orderOf (autAbelianHom φ) = orderOf φ := by
  refine Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one]))
    (orderOf_dvd_of_pow_eq_one ?_)
  exact eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder
    (by rw [map_pow, pow_orderOf_eq_one]) hfin.pow

/-- `deltaAut` does not belong to `AutPlusF2`. -/
theorem deltaAut_notMem_autPlusF2 : deltaAut ∉ AutPlusF2 := fun h ↦ by
  have h1 := (mem_autPlusF2_iff deltaAut).mp h
  rw [autAbelianHom_deltaAut, matD_det] at h1; omega

/-- `iotaAut * deltaAut` does not belong to `AutPlusF2`. -/
theorem iotaAut_mul_deltaAut_notMem_autPlusF2 : iotaAut * deltaAut ∉ AutPlusF2 := fun h ↦ by
  have h1 := (mem_autPlusF2_iff (iotaAut * deltaAut)).mp h
  rw [autAbelianHom_iotaAut_mul_deltaAut, matSD_det] at h1; omega

/-- `(iotaAut * deltaAut) genU = genU⁻¹`. -/
@[grind =]
theorem iotaAut_mul_deltaAut_genU : (iotaAut * deltaAut) genU = genU⁻¹ := by
  simp [MulAut.mul_apply]

/-- `(iotaAut * deltaAut) genV = genV`. -/
@[grind =]
theorem iotaAut_mul_deltaAut_genV : (iotaAut * deltaAut) genV = genV := by
  simp [MulAut.mul_apply]

/-- `(iotaAut * deltaAut) ^ 2 = 1` in `MulAut (FreeGroup (Fin 2))`. -/
theorem iotaAut_mul_deltaAut_sq : (iotaAut * deltaAut) ^ 2 = 1 :=
  freeGroup2_mulAut_ext (by simp [sq, MulAut.mul_apply]) (by simp [sq, MulAut.mul_apply])

/-- `iotaAut * deltaAut` has multiplicative order `2` in `MulAut (FreeGroup (Fin 2))`. -/
theorem orderOf_iotaAut_mul_deltaAut : orderOf (iotaAut * deltaAut) = 2 :=
  orderOf_eq_prime iotaAut_mul_deltaAut_sq fun h1 ↦ by
    have hu := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦ abVec2 (φ genU) 0) h1
    simp [abFree2_genU] at hu

/-- The sixth nontrivial torsion conjugacy representative in `Aut(F₂)`,
`sdConjAut = MulAut.conj genU * (iotaAut * deltaAut)`, mapping `(u, v) ↦ (u⁻¹, u * v * u⁻¹)`
and projecting to `matSD` in `GL(2, ℤ)`. -/
def sdConjAut : MulAut (FreeGroup (Fin 2)) :=
  MulAut.conj genU * (iotaAut * deltaAut)

theorem sdConjAut_def : sdConjAut = MulAut.conj genU * (iotaAut * deltaAut) := by rfl

@[simp, grind =]
theorem sdConjAut_genU : sdConjAut genU = genU⁻¹ := by
  rw [sdConjAut_def, MulAut.mul_apply, iotaAut_mul_deltaAut_genU, MulAut.conj_apply]; group

@[simp, grind =]
theorem sdConjAut_genV : sdConjAut genV = genU * genV * genU⁻¹ := by
  rw [sdConjAut_def, MulAut.mul_apply, iotaAut_mul_deltaAut_genV, MulAut.conj_apply]

/-- `sdConjAut` is an involution (`sdConjAut ^ 2 = 1`). -/
theorem sdConjAut_sq : sdConjAut ^ 2 = 1 :=
  freeGroup2_mulAut_ext (by simp [sq, MulAut.mul_apply]) (by simp [sq, MulAut.mul_apply]; group)

/-- `sdConjAut` has multiplicative order `2` in `MulAut (FreeGroup (Fin 2))`. -/
theorem orderOf_sdConjAut : orderOf sdConjAut = 2 :=
  orderOf_eq_prime sdConjAut_sq fun h1 ↦ by
    have hu := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦ abVec2 (φ genU) 0) h1
    simp [abFree2_genU] at hu

/-- `sdConjAut` projects to `matSD` under `autAbelianHom`. -/
theorem autAbelianHom_sdConjAut : autAbelianHom sdConjAut = matSD := by
  rw [sdConjAut_def, map_mul, innerAut_le_ker_autAbelianHom 2 ⟨genU, rfl⟩, one_mul,
    autAbelianHom_iotaAut_mul_deltaAut]

/-- In `Aut(F₂)`, `deltaAut` conjugates `iotaAut` to `iotaAut⁻¹`. -/
theorem deltaAut_mul_iotaAut_mul_deltaAut_inv :
    deltaAut * iotaAut * deltaAut⁻¹ = iotaAut⁻¹ := by
  rw [deltaAut_inv]
  refine freeGroup2_mulAut_ext ?_ ?_ <;>
    simp [MulAut.mul_apply, MulAut.inv_def, iotaAut_symm_genU, iotaAut_symm_genV]

/-- In `Aut(F₂)`, `deltaAut * sigmaAut` conjugates `zetaAut` to `zetaAut⁻¹`. -/
theorem deltaAut_sigmaAut_mul_zetaAut_inv :
    (deltaAut * sigmaAut) * zetaAut * (deltaAut * sigmaAut)⁻¹ = zetaAut⁻¹ := by
  have hsig : sigmaAut⁻¹ = sigmaAut := inv_eq_of_mul_eq_one_left (by rw [← sq, sigmaAut_sq])
  rw [mul_inv_rev, hsig, deltaAut_inv]
  refine freeGroup2_mulAut_ext ?_ ?_
  · simp [MulAut.mul_apply, MulAut.inv_def, zetaAut_symm_genU]
  · simp [MulAut.mul_apply, MulAut.inv_def, zetaAut_symm_genV]

private lemma sigmaAut_comm_iotaAut_mul_deltaAut :
    sigmaAut * (iotaAut * deltaAut) = (iotaAut * deltaAut) * sigmaAut :=
  freeGroup2_mulAut_ext (by simp [MulAut.mul_apply]) (by simp [MulAut.mul_apply])

/-- `sdConjAut` is not conjugate to `iotaAut * deltaAut` in `MulAut (FreeGroup (Fin 2))`. -/
theorem sdConjAut_not_isConj_iotaAut_mul_deltaAut :
    ¬IsConj sdConjAut (iotaAut * deltaAut) := by
  rintro ⟨c, hc⟩
  let τ := iotaAut * deltaAut
  have hcomm_mat : ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      (matSD : Matrix (Fin 2) (Fin 2) ℤ) =
      (matSD : Matrix (Fin 2) (Fin 2) ℤ) *
        ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦
      ((autAbelianHom (n := 2) φ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) hc
    simpa [Units.val_mul, autAbelianHom_sdConjAut, autAbelianHom_iotaAut_mul_deltaAut] using h1
  have h01 := congrFun (congrFun hcomm_mat 0) 1
  have h10 := congrFun (congrFun hcomm_mat 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, coe_matSD, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, add_zero, zero_add,
    neg_mul] at h01 h10
  have hc01 : ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by omega
  have hc10 : ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by omega
  have hcdet := gl2z_det_eq_one_or_neg_one' (autAbelianHom c)
  rw [Matrix.det_fin_two, hc01, hc10, mul_zero, sub_zero] at hcdet
  have hdiag :
      (((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∨
        ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1) ∧
      (((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 ∨
        ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1) := by
    have unit_pm1 {x y : ℤ} (h : x * y = 1 ∨ x * y = -1) : x = 1 ∨ x = -1 := by
      by_contra hne
      have hx2 : 2 ≤ x ∨ x ≤ -2 := by
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · right; omega
        · simp at h
        · left; omega
      rcases hx2 with hx | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
        (try simp at h) <;>
        rcases h with h | h <;> nlinarith
    exact ⟨unit_pm1 hcdet, unit_pm1 (by rwa [mul_comm])⟩
  have hmatch : ∃ ε : MulAut (FreeGroup (Fin 2)),
      autAbelianHom ε = autAbelianHom c ∧ ε⁻¹ * τ * ε = τ := by
    have hsig_inv : sigmaAut⁻¹ = sigmaAut := inv_eq_of_mul_eq_one_left (by rw [← sq, sigmaAut_sq])
    have htau_inv : τ⁻¹ = τ :=
      inv_eq_of_mul_eq_one_left (by rw [← sq]; exact iotaAut_mul_deltaAut_sq)
    have hsτ : sigmaAut⁻¹ * τ * sigmaAut = τ := by
      rw [hsig_inv, sigmaAut_comm_iotaAut_mul_deltaAut, mul_assoc, ← sq, sigmaAut_sq, mul_one]
    rcases hdiag with ⟨h0 | h0, h1 | h1⟩
    · refine ⟨1, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hc01, hc10]),
        by simp⟩
    · refine ⟨sigmaAut * τ, ?_, ?_⟩
      · apply Units.ext; ext i j; rw [map_mul, autAbelianHom_sigmaAut,
          autAbelianHom_iotaAut_mul_deltaAut]
        fin_cases i <;> fin_cases j <;> simp [h0, h1, hc01, hc10]
      · calc (sigmaAut * τ)⁻¹ * τ * (sigmaAut * τ)
            = τ⁻¹ * (sigmaAut⁻¹ * τ * sigmaAut) * τ := by group
          _ = τ * τ * τ := by rw [htau_inv, hsτ]
          _ = τ := by rw [mul_assoc, ← sq, iotaAut_mul_deltaAut_sq, mul_one]
    · refine ⟨τ, by
        apply Units.ext; ext i j; rw [autAbelianHom_iotaAut_mul_deltaAut]
        fin_cases i <;> fin_cases j <;> simp [h0, h1, hc01, hc10],
        by rw [htau_inv, mul_assoc, ← sq, iotaAut_mul_deltaAut_sq, mul_one]⟩
    · refine ⟨sigmaAut, by
        apply Units.ext; ext i j; rw [autAbelianHom_sigmaAut]
        fin_cases i <;> fin_cases j <;> simp [h0, h1, hc01, hc10], hsτ⟩
  obtain ⟨ε, hε_ab, hε_comm⟩ := hmatch
  have hker : (c : MulAut (FreeGroup (Fin 2))) * ε⁻¹ ∈ MulAut.innerAut (FreeGroup (Fin 2)) := by
    rw [← nielsen_prime_part_iii, MonoidHom.mem_ker, map_mul, map_inv, hε_ab, mul_inv_cancel]
  obtain ⟨w, hw⟩ := hker
  have hc_eq : (c : MulAut (FreeGroup (Fin 2))) = MulAut.conj w * ε := eq_mul_of_mul_inv_eq hw.symm
  have hconj : (MulAut.conj w * ε)⁻¹ * (MulAut.conj (1 : FreeGroup (Fin 2)) * τ) *
      (MulAut.conj w * ε) = MulAut.conj genU * τ := by
    rw [← hc_eq, map_one MulAut.conj, one_mul, ← sdConjAut_def]
    calc (c : MulAut (FreeGroup (Fin 2)))⁻¹ * τ * (c : MulAut (FreeGroup (Fin 2)))
        = (c : MulAut (FreeGroup (Fin 2)))⁻¹ * (τ * (c : MulAut (FreeGroup (Fin 2)))) := by group
      _ = (c : MulAut (FreeGroup (Fin 2)))⁻¹ * ((c : MulAut (FreeGroup (Fin 2))) * sdConjAut) := by
          rw [← hc.eq]
      _ = sdConjAut := by group
  rw [mulAut_conj_semidirect_conj, hε_comm, mul_one] at hconj
  have hw1 : ε.symm (w⁻¹ * τ w) = genU := by
    refine mul_inv_eq_one.mp (eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl ?_)
    have hm := mul_right_cancel hconj
    rw [map_mul, map_inv, hm, mul_inv_cancel]
  have hw_eq : w⁻¹ * τ w = ε genU := by
    have := congrArg ε hw1
    simpa using this
  have hw0 := congrArg (fun z ↦ abVec2 z 0) hw_eq
  have htau_ab : abVec2 (τ w) 0 = -abVec2 w 0 := by
    rw [abVec2_map]
    have hm : endAbelianMat τ.toMonoidHom = (matSD : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← coe_autAbelianHom, show τ = iotaAut * deltaAut from rfl,
        autAbelianHom_iotaAut_mul_deltaAut]
    rw [hm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
  have hε0 :
      abVec2 (ε genU) 0 =
        ((autAbelianHom c : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    rw [abVec2_map, abFree2_genU]
    change (endAbelianMat ε.toMonoidHom).mulVec ![1, 0] 0 = _
    rw [← coe_autAbelianHom, hε_ab, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp
  rw [abVec2_mul, abVec2_inv] at hw0
  simp only [Pi.add_apply, Pi.neg_apply] at hw0
  rw [htau_ab, hε0] at hw0
  rcases hdiag.1 with hc00 | hc00 <;> omega

/-- **Disproof 1** (`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3029-3031`):
the literal `Aut⁺(F₂)` wording of Appendix D Co-Corollary (ii) fails because order-`2`
reflections in `GL(2, ℤ)` of determinant `-1` (such as `matD` and `matSD`) admit no lift to
`AutPlusF2`. -/
theorem appendixD_cocorollary_part_ii_autPlusF2_lift_false :
    ¬∀ g : GL (Fin 2) ℤ, orderOf g ∈ ({2, 3, 4} : Finset ℕ) →
      ∃ φ ∈ AutPlusF2, autAbelianHom φ = g ∧ orderOf φ = orderOf g := by
  intro h
  obtain ⟨φ, hφ_plus, hφ_ab, _⟩ := h matD (by rw [orderOf_matD]; decide)
  have hdet := (mem_autPlusF2_iff φ).mp hφ_plus
  rw [hφ_ab, matD_det] at hdet
  omega

/-- **Disproof 2** (`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3032-3040`):
even in the intended full group `Aut(F₂)`, the five-representative list `{σ, δ, ιδ, ζ, ι}`
stated in Appendix D Co-Corollary (ii) is incomplete: `sdConjAut` lifts `matSD` (order `2`) with
order `2` in `Aut(F₂)`, yet is not conjugate in `Aut(F₂)` to any of the five listed
representatives. -/
theorem appendixD_cocorollary_part_ii_five_reps_incomplete :
    ∃ φ : MulAut (FreeGroup (Fin 2)), IsOfFinOrder φ ∧
      orderOf (autAbelianHom φ) = 2 ∧ orderOf φ = orderOf (autAbelianHom φ) ∧
      ¬IsConj φ sigmaAut ∧ ¬IsConj φ deltaAut ∧ ¬IsConj φ (iotaAut * deltaAut) ∧
      ¬IsConj φ zetaAut ∧ ¬IsConj φ iotaAut := by
  refine ⟨sdConjAut, orderOf_pos_iff.mp (by rw [orderOf_sdConjAut]; decide),
    by rw [autAbelianHom_sdConjAut, orderOf_matSD],
    by rw [orderOf_sdConjAut, autAbelianHom_sdConjAut, orderOf_matSD], ?_, ?_,
    sdConjAut_not_isConj_iotaAut_mul_deltaAut, ?_, ?_⟩
  · intro hc
    have hab := isConj_map (autAbelianHom (n := 2)) hc
    rw [autAbelianHom_sdConjAut, autAbelianHom_sigmaAut] at hab
    have hpw := gl2z_six_torsion_reps_pairwise_not_isConj
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true] at hpw
    exact hpw.1.2.1 hab.symm
  · intro hc
    have hab := isConj_map (autAbelianHom (n := 2)) hc
    rw [autAbelianHom_sdConjAut, autAbelianHom_deltaAut] at hab
    exact not_isConj_matD_matSD hab.symm
  · intro hc
    have hord := isConj_orderOf_eq hc
    rw [orderOf_sdConjAut, orderOf_zetaAut] at hord; omega
  · intro hc
    have hord := isConj_orderOf_eq hc
    rw [orderOf_sdConjAut, orderOf_iotaAut] at hord; omega

/-- The six nontrivial torsion representatives `[sigmaAut, deltaAut, iotaAut * deltaAut,
sdConjAut, zetaAut, iotaAut]` are pairwise non-conjugate in `Aut(F₂)`. -/
theorem autF2_six_torsion_reps_pairwise_not_isConj :
    let reps : List (MulAut (FreeGroup (Fin 2))) :=
      [sigmaAut, deltaAut, iotaAut * deltaAut, sdConjAut, zetaAut, iotaAut]
    reps.Pairwise fun g h ↦ ¬IsConj g h := by
  have hord {a b : MulAut (FreeGroup (Fin 2))} (h : orderOf a ≠ orderOf b) : ¬IsConj a b :=
    fun hc ↦ h (isConj_orderOf_eq hc)
  have hab_not {a b : MulAut (FreeGroup (Fin 2))}
      (h : ¬IsConj (autAbelianHom a) (autAbelianHom b)) : ¬IsConj a b := fun hc ↦
    h (isConj_map (autAbelianHom (n := 2)) hc)
  have hgl := gl2z_six_torsion_reps_pairwise_not_isConj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true] at hgl
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
  refine ⟨⟨hab_not (by simpa [autAbelianHom_sigmaAut, autAbelianHom_deltaAut] using hgl.1.1),
      hab_not (by simpa [autAbelianHom_sigmaAut, autAbelianHom_iotaAut_mul_deltaAut] using
        hgl.1.2.1),
      hab_not (by simpa [autAbelianHom_sigmaAut, autAbelianHom_sdConjAut] using hgl.1.2.1),
      hord (by rw [orderOf_sigmaAut, orderOf_zetaAut]; decide),
      hord (by rw [orderOf_sigmaAut, orderOf_iotaAut]; decide)⟩,
    ⟨hab_not (by
        simpa [autAbelianHom_deltaAut, autAbelianHom_iotaAut_mul_deltaAut] using hgl.2.1.1),
      hab_not (by simpa [autAbelianHom_deltaAut, autAbelianHom_sdConjAut] using hgl.2.1.1),
      hord (by rw [orderOf_deltaAut, orderOf_zetaAut]; decide),
      hord (by rw [orderOf_deltaAut, orderOf_iotaAut]; decide)⟩,
    ⟨fun hc ↦ sdConjAut_not_isConj_iotaAut_mul_deltaAut hc.symm,
      hord (by rw [orderOf_iotaAut_mul_deltaAut, orderOf_zetaAut]; decide),
      hord (by rw [orderOf_iotaAut_mul_deltaAut, orderOf_iotaAut]; decide)⟩,
    ⟨hord (by rw [orderOf_sdConjAut, orderOf_zetaAut]; decide),
      hord (by rw [orderOf_sdConjAut, orderOf_iotaAut]; decide)⟩,
    hord (by rw [orderOf_zetaAut, orderOf_iotaAut]; decide)⟩

private lemma freeGroup_mk_singleton2 (p : Fin 2 × Bool) :
    FreeGroup.mk [p] = match p.1, p.2 with
      | 0, true => genU | 0, false => genU⁻¹ | 1, true => genV | 1, false => genV⁻¹ := by
  rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> simp [genU_def, genV_def] <;> rfl

private lemma list_cons_append_last2 {α : Type*} : ∀ (l : List α), 2 ≤ l.length →
    ∃ (a z : α) (mid : List α), l = a :: (mid ++ [z]) ∧ mid.length + 2 = l.length
  | [], h | [_], h => by simp at h
  | [a, z], _ => ⟨a, z, [], rfl, rfl⟩
  | a :: b :: c :: t, _ => by
    obtain ⟨_, z, mid, hrec, hlen⟩ := list_cons_append_last2 (b :: c :: t) (by simp)
    rcases List.cons.inj hrec with ⟨rfl, htail⟩
    exact ⟨a, z, b :: mid, by rw [htail]; rfl, by simp at hlen ⊢; omega⟩

private lemma isReduced_append_ends2 {L M : List (Fin 2 × Bool)} {b c : Fin 2 × Bool}
    (hrL : FreeGroup.IsReduced L) (hrM : FreeGroup.IsReduced M)
    (hL : ∃ p, L = p ++ [b]) (hM : ∃ q, M = c :: q) (hbc : c ≠ (b.1, !b.2)) :
    FreeGroup.IsReduced (L ++ M) := by
  obtain ⟨p, rfl⟩ := hL; obtain ⟨q, rfl⟩ := hM; induction p with
  | nil =>
    rw [List.nil_append, List.singleton_append, FreeGroup.isReduced_cons_cons]
    refine ⟨fun hi ↦ ?_, hrM⟩; by_contra hne; apply hbc
    exact Prod.ext hi.symm (by cases hb2 : b.2 <;> cases hc2 : c.2 <;> simp_all)
  | cons x t ih =>
    rcases t with _ | ⟨y, t'⟩
    · change FreeGroup.IsReduced (x :: b :: c :: q); rw [FreeGroup.isReduced_cons_cons]
      rw [List.cons_append, List.nil_append, FreeGroup.isReduced_cons_cons] at hrL
      exact ⟨hrL.1, ih hrL.2⟩
    · change FreeGroup.IsReduced (x :: y :: (t' ++ [b] ++ c :: q))
      rw [FreeGroup.isReduced_cons_cons]
      rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons] at hrL
      exact ⟨hrL.1, ih hrL.2⟩

private lemma isReduced_map_letterMap2 {f : Fin 2 × Bool → Fin 2 × Bool}
    (hf_inj : Function.Injective f) (hf_inv : ∀ p, f (p.1, !p.2) = ((f p).1, !(f p).2))
    {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.map f) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rcases t with _ | ⟨b, rest⟩
    · simp
    · simp only [List.map_cons, FreeGroup.isReduced_cons_cons] at h ⊢
      refine ⟨fun hi ↦ ?_, ih h.2⟩; by_contra hne
      have hfb : f b = f (a.1, !a.2) := by
        rw [hf_inv]; exact Prod.ext hi.symm
          (by cases ha2 : (f a).2 <;> cases hb2 : (f b).2 <;> simp_all)
      rcases Prod.mk.inj (hf_inj hfb) with ⟨h1, h2⟩
      have ha2 := h.1 h1.symm; rw [ha2] at h2; cases hb2 : b.2 <;> simp [hb2] at h2

private lemma mulAut_toWord_letterMap2 (φ : MulAut (FreeGroup (Fin 2)))
    {f : Fin 2 × Bool → Fin 2 × Bool} (hf_gen : ∀ p, φ (FreeGroup.mk [p]) = FreeGroup.mk [f p])
    (hf_inj : Function.Injective f) (hf_inv : ∀ p, f (p.1, !p.2) = ((f p).1, !(f p).2))
    (x : FreeGroup (Fin 2)) : (φ x).toWord = x.toWord.map f := by
  have hr := isReduced_map_letterMap2 hf_inj hf_inv (FreeGroup.isReduced_toWord (x := x))
  have heq : φ x = FreeGroup.mk (x.toWord.map f) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
    induction x.toWord with
    | nil => rw [← FreeGroup.one_eq_mk, map_one]; rfl
    | cons p t ih =>
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ih, hf_gen,
        FreeGroup.mul_mk, List.singleton_append, List.singleton_append, List.map_cons]
  rw [heq, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr]

private lemma involution_letterMap_reduce {τ : MulAut (FreeGroup (Fin 2))} (hτ2 : τ ^ 2 = 1)
    {f : Fin 2 × Bool → Fin 2 × Bool} (hf_gen : ∀ p, τ (FreeGroup.mk [p]) = FreeGroup.mk [f p])
    (hf_inj : Function.Injective f) (hf_inv : ∀ p, f (p.1, !p.2) = ((f p).1, !(f p).2))
    {x : FreeGroup (Fin 2)} (hcoc : x * τ x = 1) :
    ∃ x₁ : FreeGroup (Fin 2), IsConj (MulAut.conj x * τ) (MulAut.conj x₁ * τ) ∧
      x₁ * τ x₁ = 1 ∧ x₁.norm ≤ 1 := by
  let S : Set ℕ := {k | ∃ w : FreeGroup (Fin 2), (w⁻¹ * x * τ w).norm = k}
  obtain ⟨w, hw⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S ⟨x.norm, 1, by simp⟩
  let x₁ := w⁻¹ * x * τ w
  have hmin : ∀ v : FreeGroup (Fin 2), x₁.norm ≤ (v⁻¹ * x₁ * τ v).norm := fun v ↦ by
    have hv : v⁻¹ * x₁ * τ v = (w * v)⁻¹ * x * τ (w * v) := by
      simp only [x₁, mul_inv_rev, map_mul]; group
    rw [hv]; exact hw ▸ Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨w * v, rfl⟩)
  have hconj : IsConj (MulAut.conj x * τ) (MulAut.conj x₁ * τ) := isConj_iff.mpr
    ⟨MulAut.conj w⁻¹, by ext t; simp [x₁, mul_assoc]⟩
  have hsq_coc (y : FreeGroup (Fin 2)) : (MulAut.conj y * τ) ^ 2 = MulAut.conj (y * τ y) := by
    rw [sq, mulAut_conj_mul_semidirect, ← sq, hτ2, mul_one]
  have hcoc₁ : x₁ * τ x₁ = 1 := by
    refine eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl ?_
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    rw [← hsq_coc x₁, ← hc, conj_pow, hsq_coc x, hcoc, map_one MulAut.conj, mul_one,
      mul_inv_cancel]
  refine ⟨x₁, hconj, hcoc₁, ?_⟩
  by_contra hgt; have hge2 : 2 ≤ x₁.toWord.length := by rw [← FreeGroup.norm]; omega
  obtain ⟨a, z, mid, hword, _⟩ := list_cons_append_last2 x₁.toWord hge2
  by_cases hcancel : f a = (z.1, !z.2)
  · have hx_eq : x₁ = FreeGroup.mk [a] * FreeGroup.mk mid * FreeGroup.mk [z] := by
      rw [← FreeGroup.mk_toWord (x := x₁), hword, ← List.singleton_append, ← List.append_assoc,
        ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    have hinv_z : FreeGroup.mk [(z.1, !z.2)] = (FreeGroup.mk [z])⁻¹ := by
      simp [FreeGroup.inv_mk, FreeGroup.invRev]
    have hu_eq : (FreeGroup.mk [a])⁻¹ * x₁ * τ (FreeGroup.mk [a]) = FreeGroup.mk mid := by
      rw [hx_eq, hf_gen, hcancel, hinv_z]; group
    have hle : x₁.norm ≤ mid.length :=
      (hmin (FreeGroup.mk [a])).trans (hu_eq ▸ FreeGroup.norm_mk_le)
    rw [FreeGroup.norm, hword] at hle; simp at hle
  · have htw_τ := mulAut_toWord_letterMap2 τ hf_gen hf_inj hf_inv x₁
    have hred_app := isReduced_append_ends2 FreeGroup.isReduced_toWord
      (isReduced_map_letterMap2 hf_inj hf_inv FreeGroup.isReduced_toWord)
      ⟨a :: mid, by rw [hword]; rfl⟩ ⟨(mid ++ [z]).map f, by rw [hword]; rfl⟩ hcancel
    have hprod : FreeGroup.mk (x₁.toWord ++ x₁.toWord.map f) = 1 := by
      rw [← FreeGroup.mul_mk, ← htw_τ, FreeGroup.mk_toWord, FreeGroup.mk_toWord]; exact hcoc₁
    have htw := congrArg FreeGroup.toWord hprod
    rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred_app,
      FreeGroup.toWord_one] at htw
    simp [hword] at htw

private lemma deltaAut_cocycle_isConj {x : FreeGroup (Fin 2)} (hcoc : x * deltaAut x = 1) :
    IsConj (MulAut.conj x * deltaAut) deltaAut := by
  let f : Fin 2 × Bool → Fin 2 × Bool := fun p ↦ (p.1 + 1, p.2)
  have hf_gen : ∀ p, deltaAut (FreeGroup.mk [p]) = FreeGroup.mk [f p] := fun ⟨i, b⟩ ↦ by
    fin_cases i <;> cases b <;>
      simp only [freeGroup_mk_singleton2, Fin.zero_eta, Fin.mk_one, f] <;> simp
  have hf_inj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;> revert h <;> decide
  have hf_inv (p : Fin 2 × Bool) : f (p.1, !p.2) = ((f p).1, !(f p).2) := by
    rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  obtain ⟨x₁, hc, hcoc₁, hle1⟩ :=
    involution_letterMap_reduce deltaAut_sq hf_gen hf_inj hf_inv hcoc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hx1 : x₁ = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h0)
    simpa [hx1] using hc
  · obtain ⟨⟨i, b⟩, hword⟩ := List.length_eq_one_iff.mp h1
    have hu : x₁ = FreeGroup.mk [(i, b)] := by rw [← FreeGroup.mk_toWord (x := x₁), hword]
    rw [hu] at hcoc₁
    fin_cases i <;> cases b <;> {
      simp only [freeGroup_mk_singleton2, Fin.zero_eta, Fin.mk_one, map_inv, deltaAut_genU,
        deltaAut_genV] at hcoc₁
      simp only [genU_def, genV_def, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev,
        FreeGroup.mul_mk, List.map_singleton, List.reverse_singleton, List.cons_append] at hcoc₁
      have htw := congrArg FreeGroup.toWord hcoc₁; simp at htw }

private lemma iotaAut_mul_deltaAut_cocycle_isConj {x : FreeGroup (Fin 2)}
    (hcoc : x * (iotaAut * deltaAut) x = 1) :
    IsConj (MulAut.conj x * (iotaAut * deltaAut)) (iotaAut * deltaAut) ∨
      IsConj (MulAut.conj x * (iotaAut * deltaAut)) sdConjAut := by
  let f : Fin 2 × Bool → Fin 2 × Bool := fun p ↦ (p.1, if p.1 = 0 then !p.2 else p.2)
  have hf_gen :
      ∀ p, (iotaAut * deltaAut) (FreeGroup.mk [p]) = FreeGroup.mk [f p] := fun ⟨i, b⟩ ↦ by
    fin_cases i <;> cases b <;>
      simp only [freeGroup_mk_singleton2, Fin.zero_eta, Fin.mk_one, f] <;> simp
  have hf_inj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;> revert h <;> decide
  have hf_inv (p : Fin 2 × Bool) : f (p.1, !p.2) = ((f p).1, !(f p).2) := by
    rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> decide
  obtain ⟨x₁, hc, hcoc₁, hle1⟩ :=
    involution_letterMap_reduce iotaAut_mul_deltaAut_sq hf_gen hf_inj hf_inv hcoc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hx1 : x₁ = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h0)
    exact Or.inl (by simpa [hx1] using hc)
  · obtain ⟨⟨i, b⟩, hword⟩ := List.length_eq_one_iff.mp h1
    have hu : x₁ = FreeGroup.mk [(i, b)] := by rw [← FreeGroup.mk_toWord (x := x₁), hword]
    rw [hu] at hc hcoc₁
    fin_cases i <;> cases b
    · have hinv : IsConj (MulAut.conj genU⁻¹ * (iotaAut * deltaAut)) sdConjAut := by
        refine (isConj_iff.mpr ⟨sigmaAut, ?_⟩).symm
        have hsig_inv : sigmaAut⁻¹ = sigmaAut :=
          inv_eq_of_mul_eq_one_left (by rw [← sq, sigmaAut_sq])
        rw [hsig_inv]
        refine freeGroup2_mulAut_ext ?_ ?_
        · simp [MulAut.mul_apply, sdConjAut_genU]
        · simp [MulAut.mul_apply, sdConjAut_genV]; group
      have hc' : IsConj (MulAut.conj x * (iotaAut * deltaAut))
          (MulAut.conj genU⁻¹ * (iotaAut * deltaAut)) := by
        simpa [freeGroup_mk_singleton2] using hc
      exact Or.inr (hc'.trans hinv)
    · exact Or.inr (by simpa [freeGroup_mk_singleton2, ← sdConjAut_def] using hc)
    · simp only [freeGroup_mk_singleton2, Fin.mk_one, map_inv,
        iotaAut_mul_deltaAut_genV] at hcoc₁
      simp only [genV_def, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk,
        List.map_singleton, List.reverse_singleton, List.cons_append] at hcoc₁
      have htw := congrArg FreeGroup.toWord hcoc₁; simp at htw
    · simp only [freeGroup_mk_singleton2, Fin.mk_one,
        iotaAut_mul_deltaAut_genV] at hcoc₁
      simp only [genV_def, FreeGroup.of, FreeGroup.mul_mk, List.cons_append] at hcoc₁
      have htw := congrArg FreeGroup.toWord hcoc₁; simp at htw

private lemma isConj_autF2_of_gl2z_isConj (φ : MulAut (FreeGroup (Fin 2))) {R : GL (Fin 2) ℤ}
    (hMR : IsConj (autAbelianHom φ) R) :
    ∃ φ' : MulAut (FreeGroup (Fin 2)), IsConj φ φ' ∧ autAbelianHom φ' = R := by
  obtain ⟨C, hC⟩ := isConj_iff.mp hMR
  obtain ⟨u, rfl⟩ := autAbelianHom_fin2_surjective C
  refine ⟨u * φ * u⁻¹, isConj_iff.mpr ⟨u, rfl⟩, ?_⟩
  rw [map_mul, map_mul, map_inv]; exact hC

/-- Every nontrivial finite-order automorphism `φ : Aut(F₂)` is conjugate in `Aut(F₂)` to one
of the six pairwise non-conjugate torsion representatives `sigmaAut`, `deltaAut`,
`iotaAut * deltaAut`, `sdConjAut`, `zetaAut`, or `iotaAut`. -/
theorem appendixD_cocorollary_autF2_isConj {φ : MulAut (FreeGroup (Fin 2))}
    (hfin : IsOfFinOrder φ) (hφ1 : φ ≠ 1) :
    IsConj φ sigmaAut ∨ IsConj φ deltaAut ∨ IsConj φ (iotaAut * deltaAut) ∨
      IsConj φ sdConjAut ∨ IsConj φ zetaAut ∨ IsConj φ iotaAut := by
  rcases autPlusF2_index_two φ with ⟨hplus, _⟩ | ⟨hplus_neg, _⟩
  · have hsub {a b : AutPlusF2} (h : IsConj a b) :
        IsConj (a : MulAut (FreeGroup (Fin 2))) (b : MulAut (FreeGroup (Fin 2))) :=
      isConj_map (Subgroup.subtype AutPlusF2) h
    have hiota_inv : IsConj iotaAut⁻¹ iotaAut :=
      (isConj_iff.mpr ⟨deltaAut, deltaAut_mul_iotaAut_mul_deltaAut_inv⟩).symm
    have hzeta_inv : IsConj zetaAut⁻¹ zetaAut :=
      (isConj_iff.mpr ⟨deltaAut * sigmaAut, deltaAut_sigmaAut_mul_zetaAut_inv⟩).symm
    rcases appendixC_cocorollary_autPlusF2_isConj hplus hfin hφ1 with h | h | h | h | h
    · exact Or.inl (hsub h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsub h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hsub h).trans hiota_inv)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsub h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hsub h).trans hzeta_inv)))))
  · have hdet : (autAbelianHom φ : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
      have hmul := (mem_autPlusF2_iff (φ * deltaAut)).mp hplus_neg
      rw [map_mul, Units.val_mul, Matrix.det_mul, autAbelianHom_deltaAut, matD_det, mul_neg_one]
        at hmul
      omega
    have hfin_gl : IsOfFinOrder (autAbelianHom φ) := by
      obtain ⟨k, hk, hφk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [← map_pow, hφk, map_one]⟩
    have hsq : φ ^ 2 = 1 := eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder
      (by rw [map_pow]; exact gl2z_sq_eq_one_of_det_neg_one hfin_gl hdet) hfin.pow
    have hlift_coc {τ : MulAut (FreeGroup (Fin 2))} {R : GL (Fin 2) ℤ}
        (hτ_ab : autAbelianHom τ = R) (hτ2 : τ ^ 2 = 1) (hc_gl : IsConj (autAbelianHom φ) R) :
        ∃ x : FreeGroup (Fin 2), IsConj φ (MulAut.conj x * τ) ∧ x * τ x = 1 := by
      obtain ⟨φ', hcφ, hφ'_ab⟩ := isConj_autF2_of_gl2z_isConj φ hc_gl
      have hker : φ' * τ⁻¹ ∈ MulAut.innerAut (FreeGroup (Fin 2)) := by
        rw [← nielsen_prime_part_iii, MonoidHom.mem_ker, map_mul, map_inv, hφ'_ab, hτ_ab,
          mul_inv_cancel]
      obtain ⟨x, hx⟩ := hker
      have hφ'_eq : φ' = MulAut.conj x * τ := mul_inv_eq_iff_eq_mul.mp hx.symm
      have hφ'2 : φ' ^ 2 = 1 := by
        obtain ⟨c, rfl⟩ := isConj_iff.mp hcφ; rw [conj_pow, hsq, mul_one, mul_inv_cancel]
      have hcoc : x * τ x = 1 := by
        refine eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl ?_
        calc MulAut.conj (x * τ x)
            = MulAut.conj (x * τ x) * (τ * τ) := by rw [← sq, hτ2, mul_one]
          _ = (MulAut.conj x * τ) * (MulAut.conj x * τ) :=
              (mulAut_conj_mul_semidirect x x τ τ).symm
          _ = (MulAut.conj x * τ) ^ 2 := (sq _).symm
          _ = 1 := by rw [← hφ'_eq, hφ'2]
      exact ⟨x, hφ'_eq ▸ hcφ, hcoc⟩
    rcases gl2z_isConj_matD_or_matSD_of_det_neg_one hfin_gl hdet with hD | hSD
    · obtain ⟨x, hc, hcoc⟩ := hlift_coc autAbelianHom_deltaAut deltaAut_sq hD
      exact Or.inr (Or.inl (hc.trans (deltaAut_cocycle_isConj hcoc)))
    · obtain ⟨x, hc, hcoc⟩ :=
        hlift_coc autAbelianHom_iotaAut_mul_deltaAut iotaAut_mul_deltaAut_sq hSD
      rcases iotaAut_mul_deltaAut_cocycle_isConj hcoc with h | h
      · exact Or.inr (Or.inr (Or.inl (hc.trans h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hc.trans h))))

/-- Every finite-order automorphism `φ : Aut(F₂)` has multiplicative order in `{1, 2, 3, 4}`. -/
theorem appendixD_cocorollary_autF2_orderOf_mem {φ : MulAut (FreeGroup (Fin 2))}
    (hfin : IsOfFinOrder φ) : orderOf φ ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  by_cases hφ1 : φ = 1
  · simp [hφ1]
  · rcases appendixD_cocorollary_autF2_isConj hfin hφ1 with hc | hc | hc | hc | hc | hc <;>
      rw [isConj_orderOf_eq hc]
    · rw [orderOf_sigmaAut]; decide
    · rw [orderOf_deltaAut]; decide
    · rw [orderOf_iotaAut_mul_deltaAut]; decide
    · rw [orderOf_sdConjAut]; decide
    · rw [orderOf_zetaAut]; decide
    · rw [orderOf_iotaAut]; decide

/-- **Appendix D Co-Corollary (ii) (final sentence)**: there is no element of multiplicative
order `6` in `Aut(F₂)`. -/
theorem appendixD_cocorollary_autF2_no_order_six (φ : MulAut (FreeGroup (Fin 2))) :
    orderOf φ ≠ 6 := by
  intro h6
  have hmem :=
    appendixD_cocorollary_autF2_orderOf_mem (orderOf_pos_iff.mp (by rw [h6]; decide))
  rw [h6] at hmem; simp at hmem

/-- **Sharp Appendix D Co-Corollary (ii)** (repairing `Aut⁺(F₂)` to `Aut(F₂)` and including
`sdConjAut`):
- Any finite-order lift `φ : Aut(F₂)` of an element of order `2`, `3`, or `4` in `GL(2, ℤ)`
  (necessarily having the same order as `autAbelianHom φ`) is conjugate in `Aut(F₂)` to
  `{sigmaAut, deltaAut, iotaAut * deltaAut, sdConjAut}`, `zetaAut`, or `iotaAut` respectively.
- Every lift of an element of order `6` in `GL(2, ℤ)` has infinite order (`¬IsOfFinOrder φ`). -/
theorem appendixD_cocorollary_autF2_lift_by_order (φ : MulAut (FreeGroup (Fin 2))) :
    (IsOfFinOrder φ → orderOf (autAbelianHom φ) = 2 →
        IsConj φ sigmaAut ∨ IsConj φ deltaAut ∨ IsConj φ (iotaAut * deltaAut) ∨
          IsConj φ sdConjAut) ∧
      (IsOfFinOrder φ → orderOf (autAbelianHom φ) = 3 → IsConj φ zetaAut) ∧
      (IsOfFinOrder φ → orderOf (autAbelianHom φ) = 4 → IsConj φ iotaAut) ∧
      (orderOf (autAbelianHom φ) = 6 → ¬IsOfFinOrder φ) := by
  have hord_eq (hfin : IsOfFinOrder φ) : orderOf φ = orderOf (autAbelianHom φ) :=
    (orderOf_autAbelianHom_eq_of_isOfFinOrder hfin).symm
  have hne1 {k : ℕ} (hk : k ≠ 1) (hfin : IsOfFinOrder φ) (h : orderOf (autAbelianHom φ) = k) :
      φ ≠ 1 := fun h1 ↦ hk (by simpa [h1] using ((hord_eq hfin).trans h).symm)
  have hbad {r : MulAut (FreeGroup (Fin 2))} {k : ℕ} (hc : IsConj φ r) (hr : orderOf r ≠ k)
      (hfin : IsOfFinOrder φ) (h : orderOf (autAbelianHom φ) = k) : False :=
    hr ((isConj_orderOf_eq hc).symm.trans ((hord_eq hfin).trans h))
  refine ⟨fun hfin h2 ↦ ?_, fun hfin h3 ↦ ?_, fun hfin h4 ↦ ?_, fun h6 hfin ↦ ?_⟩
  · rcases appendixD_cocorollary_autF2_isConj hfin (hne1 (by decide) hfin h2) with
      hc | hc | hc | hc | hc | hc
    exacts [Or.inl hc, Or.inr (Or.inl hc), Or.inr (Or.inr (Or.inl hc)), Or.inr (Or.inr (Or.inr hc)),
      absurd h2 (hbad hc (by rw [orderOf_zetaAut]; decide) hfin),
      absurd h2 (hbad hc (by rw [orderOf_iotaAut]; decide) hfin)]
  · rcases appendixD_cocorollary_autF2_isConj hfin (hne1 (by decide) hfin h3) with
      hc | hc | hc | hc | hc | hc
    exacts [absurd h3 (hbad hc (by rw [orderOf_sigmaAut]; decide) hfin),
      absurd h3 (hbad hc (by rw [orderOf_deltaAut]; decide) hfin),
      absurd h3 (hbad hc (by rw [orderOf_iotaAut_mul_deltaAut]; decide) hfin),
      absurd h3 (hbad hc (by rw [orderOf_sdConjAut]; decide) hfin), hc,
      absurd h3 (hbad hc (by rw [orderOf_iotaAut]; decide) hfin)]
  · rcases appendixD_cocorollary_autF2_isConj hfin (hne1 (by decide) hfin h4) with
      hc | hc | hc | hc | hc | hc
    exacts [absurd h4 (hbad hc (by rw [orderOf_sigmaAut]; decide) hfin),
      absurd h4 (hbad hc (by rw [orderOf_deltaAut]; decide) hfin),
      absurd h4 (hbad hc (by rw [orderOf_iotaAut_mul_deltaAut]; decide) hfin),
      absurd h4 (hbad hc (by rw [orderOf_sdConjAut]; decide) hfin),
      absurd h4 (hbad hc (by rw [orderOf_zetaAut]; decide) hfin), hc]
  · exact appendixD_cocorollary_autF2_no_order_six φ ((hord_eq hfin).trans h6)

end AppendixDCoCorollaryAutF2

end Papers.arxiv_2506_19371

