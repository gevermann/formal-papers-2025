module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.PositiveCFPositivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Rational Quantization Formulas and Worked Example `7 / 5`

Connects the quantized continued-fraction polynomial pairs `(U^♯, V^♯)` and `(U^♭, V^♭)` to the
rational quantizations `rightQRatVal` and `leftQRatVal` in `RatFunc ℚ` (`rightQRatVal_posCF`,
`leftQRatVal_posCF`), and verifies the worked example `7 / 5 = [1, 2, 1, 1] = [1, 2, 2]`.

## Main declarations

* `rightQRatVal_posCF`, `leftQRatVal_posCF`.
* `seven_fifths_even_matrix`, `seven_fifths_odd_matrix`, `rightQRatVal_seven_fifths`,
  `leftQRatVal_seven_fifths`.

## Source correspondence

* Section 2.2 (lines 706–804, `quantized_symmetriesv4.tex` of `arXiv:2503.02122v2`): rational
  quantization formulas `[r]^♯ = U^♯ / V^♯`, `[r]^♭ = U^♭ / V^♭` (from Propositions
  `\ref{prop_de_mgo}` and `\ref{prop:qmatrix_odd}`), and Example `7 / 5` (lines 783–804).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix
open scoped Matrix MatrixGroups OnePoint

/-! ### 1. Rational Quantizations via Continued Fractions -/

private lemma units_map_toRatFunc_qUnit :
    Units.map toRatFunc.toMonoidHom qUnit = qUnitRatFunc :=
  Units.ext (by simp)

private lemma pgl2qPerm_posCFGLProd_infty {l : List ℤ} (hl : IsPosCF l) :
    pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) •
      (∞ : OnePoint (RatFunc ℚ)) =
      if Even l.length then
        rightQRat ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ)
      else
        leftQRat ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) := by
  have hmk : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) =
      pglLambdaToRatFunc (pgl2qHom (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l))) := by
    rw [mk_posCFGLProd_eq_pgl2qHom]
  have hcl : ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) •
      (∞ : OnePoint ℚ) =
      ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) :=
    pgl2zToPGL2_continuantMatrixGL_smul_infty hl
  have hdet : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) =
      (-1 : ℤˣ) ^ l.length := by
    rw [ModularGroup.pglDet_mk, det_continuantMatrixGL]
  have hact : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) •
      (∞ : OnePoint (RatFunc ℚ)) =
      pgl2qPerm (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) (rightQRat ∞) := by
    rw [rightQRat_infty, pgl2qPerm_smul, hmk]
  rw [hact]
  by_cases hev : Even l.length
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim]
    have hd1 : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) = 1 := by
      rw [hdet]; exact Even.neg_one_zpow (Int.even_natCast l.length |>.mpr hev)
    rw [pgl2qPerm_rightQRat_of_det_eq_one hd1, hcl]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim]
    have hodd : Odd l.length := Nat.not_even_iff_odd.mp hev
    have hdm1 : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) = -1 := by
      rw [hdet]; exact Odd.neg_one_pow hodd
    rw [pgl2qPerm_rightQRat_of_det_eq_neg_one hdm1, hcl]

private lemma pgl2qPerm_posCFGLProd_inftyFlat {l : List ℤ} (hl : IsPosCF l) :
    pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) • inftyFlat =
      if Even l.length then
        leftQRat ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ)
      else
        rightQRat ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) := by
  have hmk : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) =
      pglLambdaToRatFunc (pgl2qHom (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l))) := by
    rw [mk_posCFGLProd_eq_pgl2qHom]
  have hcl : ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) •
      (∞ : OnePoint ℚ) =
      ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) :=
    pgl2zToPGL2_continuantMatrixGL_smul_infty hl
  have hdet : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) =
      (-1 : ℤˣ) ^ l.length := by
    rw [ModularGroup.pglDet_mk, det_continuantMatrixGL]
  have hact : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) • inftyFlat =
      pgl2qPerm (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) (leftQRat ∞) := by
    rw [leftQRat_infty, pgl2qPerm_smul, hmk]
  rw [hact]
  by_cases hev : Even l.length
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim]
    have hd1 : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) = 1 := by
      rw [hdet]; exact Even.neg_one_zpow (Int.even_natCast l.length |>.mpr hev)
    rw [pgl2qPerm_leftQRat_of_det_eq_one hd1, hcl]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim]
    have hodd : Odd l.length := Nat.not_even_iff_odd.mp hev
    have hdm1 : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) = -1 := by
      rw [hdet]; exact Odd.neg_one_pow hodd
    rw [pgl2qPerm_leftQRat_of_det_eq_neg_one hdm1, hcl]

private lemma smul_infty_sharp_mat_coe (u : LambdaRingˣ) (N D : ℤ[X])
    (hD : D.eval 1 ≠ 0) (G : GL (Fin 2) LambdaRing)
    (h00 : (G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 =
      (u : LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent N)))
    (h10 : (G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 =
      (u : LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent D))) :
    pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk G) • (∞ : OnePoint (RatFunc ℚ)) =
      ((polyIntToRatFunc N / polyIntToRatFunc D : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  have hu : toRatFunc (u : LambdaRing) ≠ 0 := by
    intro hz
    have h1 := congrArg toRatFunc (Units.mul_inv u)
    rw [map_mul, hz, zero_mul, map_one] at h1
    exact one_ne_zero h1.symm
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hD_ne : polyIntToRatFunc D ≠ 0 := polyIntToRatFunc_ne_zero_of_eval_one_ne_zero hD
  have h00' : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0) =
      (toRatFunc (u : LambdaRing) * RatFunc.X) * polyIntToRatFunc N := by
    rw [h00, map_mul, map_mul, toRatFunc_qElem, ← polyIntToRatFunc_eq_toRatFunc]; ring
  have h10' : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) =
      (toRatFunc (u : LambdaRing) * RatFunc.X) * polyIntToRatFunc D := by
    rw [h10, map_mul, map_mul, toRatFunc_qElem, ← polyIntToRatFunc_eq_toRatFunc]; ring
  have hs_ne : toRatFunc (u : LambdaRing) * RatFunc.X ≠ 0 := mul_ne_zero hu hX
  have hden_ne : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) ≠ 0 := by
    rw [h10']; exact mul_ne_zero hs_ne hD_ne
  rw [pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply, hden_ne, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [h00', h10', mul_div_mul_left _ _ hs_ne]

private lemma smul_inftyFlat_mat_coe (u : LambdaRingˣ) (A A' B B' : ℤ[X])
    (hden : (X * B + (1 - X) * B').eval 1 ≠ 0) (G : GL (Fin 2) LambdaRing)
    (h00 : (G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 =
      (u : LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent A)))
    (h01 : (G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1 =
      (u : LambdaRing) * laurentToLambda (Polynomial.toLaurent A'))
    (h10 : (G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 =
      (u : LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent B)))
    (h11 : (G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1 =
      (u : LambdaRing) * laurentToLambda (Polynomial.toLaurent B')) :
    pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk G) • inftyFlat =
      ((polyIntToRatFunc (X * A + (1 - X) * A') /
        polyIntToRatFunc (X * B + (1 - X) * B') : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  have hu : toRatFunc (u : LambdaRing) ≠ 0 := by
    intro hz
    have h1 := congrArg toRatFunc (Units.mul_inv u)
    rw [map_mul, hz, zero_mul, map_one] at h1
    exact one_ne_zero h1.symm
  have h1X : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
    exact RatFunc.algebraMap_ne_zero fun h ↦ by
      have hev := congrArg (Polynomial.eval (0 : ℚ)) h
      norm_num at hev
  have hden_rf : polyIntToRatFunc (X * B + (1 - X) * B') ≠ 0 :=
    polyIntToRatFunc_ne_zero_of_eval_one_ne_zero hden
  have h00' : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0) =
      toRatFunc (u : LambdaRing) * (RatFunc.X * polyIntToRatFunc A) := by
    rw [h00, map_mul, map_mul, toRatFunc_qElem, ← polyIntToRatFunc_eq_toRatFunc]
  have h01' : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1) =
      toRatFunc (u : LambdaRing) * polyIntToRatFunc A' := by
    rw [h01, map_mul, ← polyIntToRatFunc_eq_toRatFunc]
  have h10' : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) =
      toRatFunc (u : LambdaRing) * (RatFunc.X * polyIntToRatFunc B) := by
    rw [h10, map_mul, map_mul, toRatFunc_qElem, ← polyIntToRatFunc_eq_toRatFunc]
  have h11' : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1) =
      toRatFunc (u : LambdaRing) * polyIntToRatFunc B' := by
    rw [h11, map_mul, ← polyIntToRatFunc_eq_toRatFunc]
  have hnum_rf : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0) * (1 - RatFunc.X)⁻¹ +
      toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1) =
      (toRatFunc (u : LambdaRing) * (1 - RatFunc.X)⁻¹) *
        polyIntToRatFunc (X * A + (1 - X) * A') := by
    rw [h00', h01']
    simp only [map_add, map_mul, map_sub, map_one, polyIntToRatFunc_X]
    field_simp
  have hden_eq : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) * (1 - RatFunc.X)⁻¹ +
      toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1) =
      (toRatFunc (u : LambdaRing) * (1 - RatFunc.X)⁻¹) *
        polyIntToRatFunc (X * B + (1 - X) * B') := by
    rw [h10', h11']
    simp only [map_add, map_mul, map_sub, map_one, polyIntToRatFunc_X]
    field_simp
  have hs_ne : toRatFunc (u : LambdaRing) * (1 - RatFunc.X)⁻¹ ≠ 0 :=
    mul_ne_zero hu (inv_ne_zero h1X)
  have hden_ne : toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) * (1 - RatFunc.X)⁻¹ +
      toRatFunc ((G : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1) ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero hs_ne hden_rf
  rw [pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, inftyFlat_def, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply, hden_ne, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [hnum_rf, hden_eq, mul_div_mul_left _ _ hs_ne]

/-- Exact closed-form rational quantization `[r]^♯ = U^♯ / V^♯ ∈ ℚ(q)` for any positive continued
fraction `l` evaluating to `r`. -/
theorem rightQRatVal_posCF {l : List ℤ} (hl : IsPosCF l) :
    rightQRatVal (GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ))) =
      polyIntToRatFunc (posCFNumSharp l) / polyIntToRatFunc (posCFDenSharp l) := by
  rcases Nat.even_or_odd l.length with hev | ho
  · have hm := pgl2qPerm_posCFGLProd_infty hl
    rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, ← coe_rightQRatVal] at hm
    have hgl := prop_de_mgo_gl hl hev
    have h00 : (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 =
        ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
          LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent (posCFNumSharp l))) := by
      rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
    have h10 : (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 =
        ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
          LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent (posCFDenSharp l))) := by
      rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
    have hD_ne1 : (posCFDenSharp l).eval 1 ≠ 0 := (posCF_sharp_eval_one hl).2.2.ne'
    have hsmul := smul_infty_sharp_mat_coe _ _ _ hD_ne1 _ h00 h10
    exact OnePoint.coe_eq_coe.mp (hm.symm.trans hsmul)
  · rcases l with _ | ⟨a₁, rest⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · rcases rest with _ | ⟨a₂, tl⟩
      · simp only [List.map_singleton, GenContFract.evalCF_singleton,
          rightQRatVal_intCast_eq_toRatFunc]
        by_cases ha₁ : 0 ≤ a₁
        · have ha1 : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg ha₁
          rw [posCFNumSharp_singleton_nonneg ha₁, posCFDenSharp_singleton_nonneg ha₁,
            map_one, div_one, polyIntToRatFunc_eq_toRatFunc, toLaurent_polyQRight, ha1,
            laurentToLambda_qIntLaurent]
        · have hlt : a₁ < 0 := by omega
          have hk : ((-a₁).toNat : ℤ) = -a₁ := Int.toNat_of_nonneg (by omega)
          have hpow_neg : (RatFunc.X : RatFunc ℚ) ^ a₁ =
              ((RatFunc.X : RatFunc ℚ) ^ (-a₁).toNat)⁻¹ := by
            have ha1_eq : a₁ = -((-a₁).toNat : ℤ) := by omega
            conv_lhs => rhs; rw [ha1_eq]
            rw [_root_.zpow_neg, zpow_natCast]
          have h1 := congrArg toRatFunc (qIntZ_neg qUnit (-a₁))
          rw [neg_neg, map_neg, map_mul, ← laurentToLambda_T a₁, toRatFunc_laurentToLambda,
            laurentToRatFunc_T, hpow_neg, mul_comm ((RatFunc.X ^ (-a₁).toNat)⁻¹),
            ← div_eq_mul_inv] at h1
          rw [h1, posCFNumSharp_singleton_neg hlt, posCFDenSharp_singleton_neg hlt,
            map_neg, polyIntToRatFunc_eq_toRatFunc, polyIntToRatFunc_eq_toRatFunc,
            toLaurent_polyQRight, hk, laurentToLambda_qIntLaurent,
            toLaurent_X_pow, toRatFunc_laurentToLambda,
            laurentToRatFunc_T, zpow_natCast, neg_div]
      · obtain ⟨p, c, hp_ev, hpa⟩ := list_odd_split ho
        have hp_len : 2 ≤ p.length := length_ge_two_of_even_of_cons_cons hp_ev hpa
        have hlen3 : 3 ≤ (a₁ :: a₂ :: tl).length := by
          rcases ho with ⟨k, hk⟩; simp at hk ⊢; omega
        have hc_pos : 1 ≤ c := by
          have hmem : c ∈ (a₁ :: a₂ :: tl).tail := by
            rcases p with _ | ⟨x, xs⟩
            · simp at hp_len
            · have htail_eq : a₂ :: tl = xs ++ [c] :=
                (List.cons.inj (by simpa [List.cons_append] using hpa)).2
              change c ∈ a₂ :: tl; rw [htail_eq]; simp
          exact (isPosCF_cons_iff.mp hl) c hmem
        have hm := pgl2qPerm_posCFGLProd_inftyFlat hl
        have hnot : ¬ Even (a₁ :: a₂ :: tl).length := Nat.not_even_iff_odd.mpr ho
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ← coe_rightQRatVal] at hm
        have hgl := shape_matrix_positive_gl hl ho hlen3
        have h00 : (posCFGLProd (a₁ :: a₂ :: tl) : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 =
            ((qUnit ^ min 0 ((a₁ :: a₂ :: tl).head (isPosCF_ne_nil hl)) *
                tUnit ^ ((a₁ :: a₂ :: tl).length / 2) : LambdaRingˣ) : LambdaRing) *
              (qElem * laurentToLambda (Polynomial.toLaurent (posCFNumFlat (a₁ :: a₂ :: tl)))) := by
          rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
        have h01 : (posCFGLProd (a₁ :: a₂ :: tl) : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1 =
            ((qUnit ^ min 0 ((a₁ :: a₂ :: tl).head (isPosCF_ne_nil hl)) *
                tUnit ^ ((a₁ :: a₂ :: tl).length / 2) : LambdaRingˣ) : LambdaRing) *
              laurentToLambda
                (Polynomial.toLaurent (posCFNumFlat (a₁ :: a₂ :: tl).dropLast)) := by
          rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
        have h10 : (posCFGLProd (a₁ :: a₂ :: tl) : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 =
            ((qUnit ^ min 0 ((a₁ :: a₂ :: tl).head (isPosCF_ne_nil hl)) *
                tUnit ^ ((a₁ :: a₂ :: tl).length / 2) : LambdaRingˣ) : LambdaRing) *
              (qElem * laurentToLambda (Polynomial.toLaurent (posCFDenFlat (a₁ :: a₂ :: tl)))) := by
          rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
        have h11 : (posCFGLProd (a₁ :: a₂ :: tl) : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1 =
            ((qUnit ^ min 0 ((a₁ :: a₂ :: tl).head (isPosCF_ne_nil hl)) *
                tUnit ^ ((a₁ :: a₂ :: tl).length / 2) : LambdaRingˣ) : LambdaRing) *
              laurentToLambda
                (Polynomial.toLaurent (posCFDenFlat (a₁ :: a₂ :: tl).dropLast)) := by
          rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
        have hdrop : (a₁ :: a₂ :: tl).dropLast = p := by
          rw [hpa, dropLast_append_singleton_eq]
        have hnum_id : X * posCFNumFlat (a₁ :: a₂ :: tl) +
            (1 - X) * posCFNumFlat (a₁ :: a₂ :: tl).dropLast =
            tPoly * posCFNumSharp (a₁ :: a₂ :: tl) := by
          rw [hdrop, hpa, posCF_bbl_odd_sharp_num hp_ev hp_len hc_pos]
        have hden_id : X * posCFDenFlat (a₁ :: a₂ :: tl) +
            (1 - X) * posCFDenFlat (a₁ :: a₂ :: tl).dropLast =
            tPoly * posCFDenSharp (a₁ :: a₂ :: tl) := by
          rw [hdrop, hpa, posCF_bbl_odd_sharp_den hp_ev hp_len hc_pos]
        have ht1 : tPoly.eval 1 ≠ 0 := by rw [tPoly_eval_one]; decide
        have hden1 : (X * posCFDenFlat (a₁ :: a₂ :: tl) +
            (1 - X) * posCFDenFlat (a₁ :: a₂ :: tl).dropLast).eval 1 ≠ 0 := by
          rw [hden_id, Polynomial.eval_mul]
          exact mul_ne_zero ht1 (posCF_sharp_eval_one hl).2.2.ne'
        have hsmul := smul_inftyFlat_mat_coe _ _ _ _ _ hden1 _ h00 h01 h10 h11
        have hcoe := OnePoint.coe_eq_coe.mp (hm.symm.trans hsmul)
        have ht_rf : polyIntToRatFunc tPoly ≠ 0 := polyIntToRatFunc_ne_zero_of_eval_one_ne_zero ht1
        rw [hcoe, hnum_id, hden_id, map_mul, map_mul, mul_div_mul_left _ _ ht_rf]

/-- Exact closed-form rational quantization `[x]^♭ = U^♭ / V^♭ ∈ ℚ(q)` for any positive continued
fraction `l` evaluating to `x`. -/
theorem leftQRatVal_posCF {l : List ℤ} (hl : IsPosCF l) :
    leftQRatVal ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) =
      polyIntToRatFunc (posCFNumFlat l) / polyIntToRatFunc (posCFDenFlat l) := by
  rcases Nat.even_or_odd l.length with hev | ho
  · have hlen2 : 2 ≤ l.length := by
      rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩
      · exact absurd rfl (isPosCF_ne_nil hl)
      · simp at hev
      · simp
    have hm := pgl2qPerm_posCFGLProd_inftyFlat hl
    rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, ← coe_leftQRatVal] at hm
    have hgl := prop_de_mgo_gl hl hev
    have h00 : (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 =
        ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
          LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent (posCFNumSharp l))) := by
      rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
    have h01 : (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1 =
        ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
          LambdaRing) * laurentToLambda (Polynomial.toLaurent (posCFNumSharp l.dropLast)) := by
      rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
    have h10 : (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 =
        ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
          LambdaRing) * (qElem * laurentToLambda (Polynomial.toLaurent (posCFDenSharp l))) := by
      rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
    have h11 : (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1 =
        ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
          LambdaRing) * laurentToLambda (Polynomial.toLaurent (posCFDenSharp l.dropLast)) := by
      rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
    have hden1 : (X * posCFDenSharp l + (1 - X) * posCFDenSharp l.dropLast).eval 1 ≠ 0 := by
      rw [← posCF_bbl_den hev hlen2]
      exact (posCF_flat_eval_one hl).2.2.ne'
    have hsmul := smul_inftyFlat_mat_coe _ _ _ _ _ hden1 _ h00 h01 h10 h11
    have hcoe := OnePoint.coe_eq_coe.mp (hm.symm.trans hsmul)
    rw [hcoe, ← posCF_bbl_num hev hlen2, ← posCF_bbl_den hev hlen2]
  · rcases l with _ | ⟨a₁, rest⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · rcases rest with _ | ⟨a₂, tl⟩
      · simp only [List.map_singleton, GenContFract.evalCF_singleton, leftQRatVal_intCast]
        by_cases ha₁ : 1 ≤ a₁
        · have ha1 : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg (by omega)
          rw [posCFNumFlat_singleton_pos ha₁, posCFDenFlat_singleton_pos ha₁,
            map_one, div_one, polyIntToRatFunc_eq_toRatFunc, toLaurent_polyQLeft (by omega), ha1,
            laurentToLambda_qFlatLaurent, map_qFlatInt, units_map_toRatFunc_qUnit]
        · by_cases ha0 : a₁ = 0
          · subst ha0
            rw [posCFNumFlat_singleton_zero, posCFDenFlat_singleton_zero]
            simp only [map_sub, polyIntToRatFunc_X, map_one, qFlatInt_zero]
            have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
            change 1 - ((qUnitRatFunc⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
              (RatFunc.X - 1) / RatFunc.X
            rw [Units.val_inv_eq_inv_val, val_qUnitRatFunc]
            field_simp
          · have hlt : a₁ < 0 := by omega
            have hk1 : 1 ≤ (-a₁).toNat := by omega
            have hk_eq : ((-a₁).toNat : ℤ) = -a₁ := Int.toNat_of_nonneg (by omega)
            rw [posCFNumFlat_singleton_neg hlt, posCFDenFlat_singleton_neg hlt]
            have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
            have hX1 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
              rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
              exact RatFunc.algebraMap_ne_zero fun h ↦ by
                have hev := congrArg (Polynomial.eval (0 : ℚ)) h
                norm_num at hev
            have hq_rf : polyIntToRatFunc (polyQRight ((-a₁).toNat - 1)) =
                ((RatFunc.X : RatFunc ℚ) ^ ((-a₁).toNat - 1) - 1) / (RatFunc.X - 1) := by
              rw [polyIntToRatFunc_eq_toRatFunc, toLaurent_polyQRight,
                laurentToLambda_qIntLaurent, map_qIntZ, units_map_toRatFunc_qUnit, eq_div_iff hX1]
              have hs := sub_one_mul_qIntZ qUnitRatFunc (((-a₁).toNat - 1 : ℕ) : ℤ)
              rw [val_qUnitRatFunc, Units.val_zpow_eq_zpow_val, val_qUnitRatFunc, zpow_natCast]
                at hs
              linear_combination hs
            have hflat := sub_one_mul_qFlatInt_add_one qUnitRatFunc a₁
            rw [val_qUnitRatFunc, Units.val_zpow_eq_zpow_val, val_qUnitRatFunc] at hflat
            simp only [map_neg, map_add, map_one, map_mul, map_pow, polyIntToRatFunc_X, hq_rf]
            have hpow_k : (RatFunc.X : RatFunc ℚ) ^ ((-a₁).toNat + 1) =
                (RatFunc.X : RatFunc ℚ) ^ (-a₁ + 1) := by
              rw [← zpow_natCast]; congr 1; omega
            have hpow_km1 : (RatFunc.X : RatFunc ℚ) ^ ((-a₁).toNat - 1) =
                (RatFunc.X : RatFunc ℚ) ^ (-a₁ - 1) := by
              rw [← zpow_natCast]; congr 1; omega
            rw [hpow_k, hpow_km1]
            have hpow_a1 : (RatFunc.X : RatFunc ℚ) ^ (a₁ - 1) *
                (RatFunc.X : RatFunc ℚ) ^ (-a₁ + 1) = 1 := by
              rw [← zpow_add₀ hX, show (a₁ - 1) + (-a₁ + 1) = 0 by omega, zpow_zero]
            have hpow_2 : (RatFunc.X : RatFunc ℚ) ^ 2 *
                (RatFunc.X : RatFunc ℚ) ^ (-a₁ - 1) = (RatFunc.X : RatFunc ℚ) ^ (-a₁ + 1) := by
              rw [← zpow_natCast (RatFunc.X : RatFunc ℚ) 2, ← zpow_add₀ hX]
              congr 1; omega
            apply mul_left_cancel₀ hX1
            rw [mul_div_assoc', eq_div_iff (zpow_ne_zero _ hX)]
            field_simp [hX1]
            linear_combination ((RatFunc.X : RatFunc ℚ) ^ (-a₁ + 1)) * hflat +
              ((RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X + 1) * hpow_a1 + hpow_2
      · have hlen3 : 3 ≤ (a₁ :: a₂ :: tl).length := by
          rcases ho with ⟨k, hk⟩; simp at hk ⊢; omega
        have hm := pgl2qPerm_posCFGLProd_infty hl
        have hnot : ¬ Even (a₁ :: a₂ :: tl).length := Nat.not_even_iff_odd.mpr ho
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ← coe_leftQRatVal] at hm
        have hgl := shape_matrix_positive_gl hl ho hlen3
        have h00 : (posCFGLProd (a₁ :: a₂ :: tl) : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0 =
            ((qUnit ^ min 0 ((a₁ :: a₂ :: tl).head (isPosCF_ne_nil hl)) *
                tUnit ^ ((a₁ :: a₂ :: tl).length / 2) : LambdaRingˣ) : LambdaRing) *
              (qElem * laurentToLambda (Polynomial.toLaurent (posCFNumFlat (a₁ :: a₂ :: tl)))) := by
          rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
        have h10 : (posCFGLProd (a₁ :: a₂ :: tl) : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0 =
            ((qUnit ^ min 0 ((a₁ :: a₂ :: tl).head (isPosCF_ne_nil hl)) *
                tUnit ^ ((a₁ :: a₂ :: tl).length / 2) : LambdaRingˣ) : LambdaRing) *
              (qElem * laurentToLambda (Polynomial.toLaurent (posCFDenFlat (a₁ :: a₂ :: tl)))) := by
          rw [hgl]; simp [Matrix.smul_apply, smul_eq_mul]
        have hD_ne1 : (posCFDenFlat (a₁ :: a₂ :: tl)).eval 1 ≠ 0 := (posCF_flat_eval_one hl).2.2.ne'
        have hsmul := smul_infty_sharp_mat_coe _ _ _ hD_ne1 _ h00 h10
        exact OnePoint.coe_eq_coe.mp (hm.symm.trans hsmul)

/-! ### 2. Worked Example: `7 / 5 = [1, 2, 1, 1] = [1, 2, 2]` -/

private lemma evalCF_seven_fifths_even :
    GenContFract.evalCF (([1, 2, 1, 1] : List ℤ).map (Int.cast : ℤ → ℚ)) = 7 / 5 := by
  simp only [List.map_cons, List.map_nil, GenContFract.evalCF_cons_cons,
    GenContFract.evalCF_singleton, Int.cast_one, Int.cast_ofNat]
  norm_num

private lemma evalCF_seven_fifths_odd :
    GenContFract.evalCF (([1, 2, 2] : List ℤ).map (Int.cast : ℤ → ℚ)) = 7 / 5 := by
  simp only [List.map_cons, List.map_nil, GenContFract.evalCF_cons_cons,
    GenContFract.evalCF_singleton, Int.cast_one, Int.cast_ofNat]
  norm_num

private lemma poly_seven_fifths_even_vals :
    posCFNumSharp [1, 2, 1, 1] = 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 ∧
      posCFDenSharp [1, 2, 1, 1] = 1 + X + 2 * X ^ 2 + X ^ 3 ∧
      posCFNumSharp [1, 2, 1] = 1 + X + X ^ 2 + X ^ 3 ∧
      posCFDenSharp [1, 2, 1] = 1 + X + X ^ 2 := by
  have h1 : polyQRight 1 = 1 := polyQRight_one
  have h2 : polyQRight 2 = 1 + X := by rw [polyQRight_succ, h1]; ring
  have hc1 : (1 : ℤ).toNat = 1 := rfl
  have hc2 : (2 : ℤ).toNat = 2 := rfl
  simp only [posCFNumSharp_cons_cons, posCFDenSharp_cons_cons,
    posCFSharpHead_nonneg (by decide : (0 : ℤ) ≤ 1),
    posCFSharpPairAux_cons_cons, posCFSharpPairAux_singleton, posCFSharpPairAux_nil,
    hc1, hc2, h1, h2]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma poly_seven_fifths_odd_vals :
    posCFNumFlat [1, 2, 2] = 1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 ∧
      posCFDenFlat [1, 2, 2] = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 ∧
      posCFNumFlat [1, 2] = 1 + X ^ 2 + X ^ 3 ∧
      posCFDenFlat [1, 2] = 1 + X ^ 2 := by
  have h1 : polyQRight 1 = 1 := polyQRight_one
  have h2 : polyQRight 2 = 1 + X := by rw [polyQRight_succ, h1]; ring
  have hl2 : polyQLeft 2 = 1 + X ^ 2 := by rw [polyQLeft_def, h1]
  have hc1 : (1 : ℤ).toNat = 1 := rfl
  have hc2 : (2 : ℤ).toNat = 2 := rfl
  simp only [posCFNumFlat_cons_cons, posCFDenFlat_cons_cons,
    posCFSharpHead_nonneg (by decide : (0 : ℤ) ≤ 1),
    posCFFlatPairAux_singleton, posCFFlatPairAux_nil,
    hc1, hc2, h1, h2, hl2]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma T_nat_eq_pow (k : ℕ) : (T (k : ℤ) : ℤ[T;T⁻¹]) = T 1 ^ k := by
  rw [T_pow, mul_one]

/-- Even continued-fraction matrix for `7 / 5 = [1, 2, 1, 1]` over `ℤ[q, q⁻¹]` and in
`GL (Fin 2) LambdaRing`, including the exact scalar factor `t^2`. -/
theorem seven_fifths_even_matrix :
    posCFLaurProd [1, 2, 1, 1] =
      tLaurent ^ 2 • !![T 5 + 2 * T 4 + 2 * T 3 + T 2 + T 1, T 3 + T 2 + T 1 + 1;
        T 4 + 2 * T 3 + T 2 + T 1, T 2 + T 1 + 1] ∧
      (posCFGLProd [1, 2, 1, 1] : Matrix (Fin 2) (Fin 2) LambdaRing) =
        ((tUnit ^ 2 : LambdaRingˣ) : LambdaRing) •
          !![qElem ^ 5 + 2 * qElem ^ 4 + 2 * qElem ^ 3 + qElem ^ 2 + qElem,
             qElem ^ 3 + qElem ^ 2 + qElem + 1;
             qElem ^ 4 + 2 * qElem ^ 3 + qElem ^ 2 + qElem,
             qElem ^ 2 + qElem + 1] := by
  have hl : IsPosCF [1, 2, 1, 1] := by simp [isPosCF_cons_iff]
  have hev : Even ([1, 2, 1, 1] : List ℤ).length := ⟨2, rfl⟩
  have hm := prop_de_mgo hl hev
  obtain ⟨hu, hv, hu', hv'⟩ := poly_seven_fifths_even_vals
  have hdrop : ([1, 2, 1, 1] : List ℤ).dropLast = [1, 2, 1] := rfl
  have hmin : min 0 (([1, 2, 1, 1] : List ℤ).head (isPosCF_ne_nil hl)) = 0 := rfl
  rw [hmin, T_zero, one_mul, show ([1, 2, 1, 1] : List ℤ).length / 2 = 2 by decide, hdrop,
    hu, hv, hu', hv'] at hm
  have hT5 : (T 5 : ℤ[T;T⁻¹]) = T 1 ^ 5 := T_nat_eq_pow 5
  have hT4 : (T 4 : ℤ[T;T⁻¹]) = T 1 ^ 4 := T_nat_eq_pow 4
  have hT3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := T_nat_eq_pow 3
  have hT2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := T_nat_eq_pow 2
  have hL : posCFLaurProd [1, 2, 1, 1] =
      tLaurent ^ 2 • !![T 5 + 2 * T 4 + 2 * T 3 + T 2 + T 1, T 3 + T 2 + T 1 + 1;
        T 4 + 2 * T 3 + T 2 + T 1, T 2 + T 1 + 1] := by
    rw [hm, hT5, hT4, hT3, hT2]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, map_pow, map_one,
        map_ofNat, Polynomial.toLaurent_X] <;>
      ring
  refine ⟨hL, ?_⟩
  have hG := congrArg (Matrix.map · laurentToLambda) hL
  rw [← posCFGLProd_coe_eq_map] at hG
  rw [hG]
  have ht : laurentToLambda tLaurent = (tUnit : LambdaRing) := by rw [← tElem_def, ← val_tUnit]
  have hT (n : ℕ) : laurentToLambda (T (n : ℤ)) = qElem ^ n := by
    rw [laurentToLambda_T, zpow_natCast, Units.val_pow_eq_pow_val, val_qUnit]
  have hT5' : laurentToLambda (T 5) = qElem ^ 5 := hT 5
  have hT4' : laurentToLambda (T 4) = qElem ^ 4 := hT 4
  have hT3' : laurentToLambda (T 3) = qElem ^ 3 := hT 3
  have hT2' : laurentToLambda (T 2) = qElem ^ 2 := hT 2
  have hT1' : laurentToLambda (T 1) = qElem := by simp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_pow, map_add, map_one, map_ofNat, ht,
      Units.val_pow_eq_pow_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    simp only [hT5', hT4', hT3', hT2', hT1']

/-- Odd continued-fraction matrix for `7 / 5 = [1, 2, 2]` over `ℤ[q, q⁻¹]` and in
`GL (Fin 2) LambdaRing`, matching both the expanded and `t`-factored displays. -/
theorem seven_fifths_odd_matrix :
    posCFLaurProd [1, 2, 2] =
      !![T 8 + 2 * T 6 + 2 * T 4 + T 3 + T 1, T 5 + 2 * T 2 - T 1 + 1;
         T 7 + T 5 + T 4 + T 3 + T 1, T 4 - T 3 + 2 * T 2 - T 1 + 1] ∧
      posCFLaurProd [1, 2, 2] =
        tLaurent • !![T 6 + T 5 + 2 * T 4 + T 3 + T 2 + T 1, T 3 + T 2 + 1;
          T 5 + T 4 + T 3 + T 2 + T 1, T 2 + 1] ∧
      (posCFGLProd [1, 2, 2] : Matrix (Fin 2) (Fin 2) LambdaRing) =
        (tUnit : LambdaRing) •
          !![qElem ^ 6 + qElem ^ 5 + 2 * qElem ^ 4 + qElem ^ 3 + qElem ^ 2 + qElem,
             qElem ^ 3 + qElem ^ 2 + 1;
             qElem ^ 5 + qElem ^ 4 + qElem ^ 3 + qElem ^ 2 + qElem,
             qElem ^ 2 + 1] := by
  have hl : IsPosCF [1, 2, 2] := by simp [isPosCF_cons_iff]
  have ho : Odd ([1, 2, 2] : List ℤ).length := ⟨1, rfl⟩
  have hm := shape_matrix_positive hl ho (by decide)
  obtain ⟨hu, hv, hu', hv'⟩ := poly_seven_fifths_odd_vals
  have hdrop : ([1, 2, 2] : List ℤ).dropLast = [1, 2] := rfl
  have hmin : min 0 (([1, 2, 2] : List ℤ).head (isPosCF_ne_nil hl)) = 0 := rfl
  rw [hmin, T_zero, one_mul, show ([1, 2, 2] : List ℤ).length / 2 = 1 by decide, pow_one,
    hdrop, hu, hv, hu', hv'] at hm
  have hT8 : (T 8 : ℤ[T;T⁻¹]) = T 1 ^ 8 := T_nat_eq_pow 8
  have hT7 : (T 7 : ℤ[T;T⁻¹]) = T 1 ^ 7 := T_nat_eq_pow 7
  have hT6 : (T 6 : ℤ[T;T⁻¹]) = T 1 ^ 6 := T_nat_eq_pow 6
  have hT5 : (T 5 : ℤ[T;T⁻¹]) = T 1 ^ 5 := T_nat_eq_pow 5
  have hT4 : (T 4 : ℤ[T;T⁻¹]) = T 1 ^ 4 := T_nat_eq_pow 4
  have hT3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := T_nat_eq_pow 3
  have hT2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := T_nat_eq_pow 2
  have hfac : posCFLaurProd [1, 2, 2] =
      tLaurent • !![T 6 + T 5 + 2 * T 4 + T 3 + T 2 + T 1, T 3 + T 2 + 1;
        T 5 + T 4 + T 3 + T 2 + T 1, T 2 + 1] := by
    rw [hm, hT6, hT5, hT4, hT3, hT2]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, map_pow, map_one,
        map_ofNat, Polynomial.toLaurent_X] <;>
      ring
  have hexp : posCFLaurProd [1, 2, 2] =
      !![T 8 + 2 * T 6 + 2 * T 4 + T 3 + T 1, T 5 + 2 * T 2 - T 1 + 1;
         T 7 + T 5 + T 4 + T 3 + T 1, T 4 - T 3 + 2 * T 2 - T 1 + 1] := by
    rw [hfac, tLaurent_def, hT8, hT7, hT6, hT5, hT4, hT3, hT2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  refine ⟨hexp, hfac, ?_⟩
  have hG := congrArg (Matrix.map · laurentToLambda) hfac
  rw [← posCFGLProd_coe_eq_map] at hG
  rw [hG]
  have ht : laurentToLambda tLaurent = (tUnit : LambdaRing) := by rw [← tElem_def, ← val_tUnit]
  have hT (n : ℕ) : laurentToLambda (T (n : ℤ)) = qElem ^ n := by
    rw [laurentToLambda_T, zpow_natCast, Units.val_pow_eq_pow_val, val_qUnit]
  have hT6' : laurentToLambda (T 6) = qElem ^ 6 := hT 6
  have hT5' : laurentToLambda (T 5) = qElem ^ 5 := hT 5
  have hT4' : laurentToLambda (T 4) = qElem ^ 4 := hT 4
  have hT3' : laurentToLambda (T 3) = qElem ^ 3 := hT 3
  have hT2' : laurentToLambda (T 2) = qElem ^ 2 := hT 2
  have hT1' : laurentToLambda (T 1) = qElem := by simp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_add, map_one, map_ofNat, ht,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    simp only [hT6', hT5', hT4', hT3', hT2', hT1']

/-- Exact closed-form right quantization `[7 / 5]^♯` in `RatFunc ℚ`. -/
theorem rightQRatVal_seven_fifths :
    rightQRatVal (7 / 5 : ℚ) =
      (1 + RatFunc.X + 2 * RatFunc.X ^ 2 + 2 * RatFunc.X ^ 3 + RatFunc.X ^ 4) /
        (1 + RatFunc.X + 2 * RatFunc.X ^ 2 + RatFunc.X ^ 3) := by
  have hl : IsPosCF [1, 2, 1, 1] := by simp [isPosCF_cons_iff]
  have hq := rightQRatVal_posCF hl
  rw [evalCF_seven_fifths_even] at hq
  obtain ⟨hu, hv, _⟩ := poly_seven_fifths_even_vals
  rw [hq, hu, hv]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, polyIntToRatFunc_X]

/-- Exact closed-form left quantization `[7 / 5]^♭` in `RatFunc ℚ`. -/
theorem leftQRatVal_seven_fifths :
    leftQRatVal ((7 / 5 : ℚ) : OnePoint ℚ) =
      (1 + RatFunc.X + RatFunc.X ^ 2 + 2 * RatFunc.X ^ 3 + RatFunc.X ^ 4 + RatFunc.X ^ 5) /
        (1 + RatFunc.X + RatFunc.X ^ 2 + RatFunc.X ^ 3 + RatFunc.X ^ 4) := by
  have hl : IsPosCF [1, 2, 2] := by simp [isPosCF_cons_iff]
  have hq := leftQRatVal_posCF hl
  rw [evalCF_seven_fifths_odd] at hq
  obtain ⟨hu, hv, _⟩ := poly_seven_fifths_odd_vals
  rw [hq, hu, hv]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, polyIntToRatFunc_X]

end Papers.arxiv_2503_02122
