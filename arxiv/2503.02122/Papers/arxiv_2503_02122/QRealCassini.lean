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

public import Papers.arxiv_2503_02122.QRealEmbeddings
public import PaperLib.Algebra.ContinuedFractions.Evaluation

import Mathlib.Tactic.LinearCombination

/-!
# Convergent-Prefix Cassini Estimates and Bracketing for Continued Fractions

Establishes the convergent-prefix Cassini valuation bound `prefix_cassini_orderTop` for
both `[p ++ t]^\sharp - [p]^\sharp` and `[p ++ t]^\flat - [p]^\sharp`, together with the
convergent-bracketing lemma `exists_append_of_between_finEvalInt` expressing any rational
between `[a₀; a₁, …, a₂ₖ]` and `[a₀; a₁, …, a₂ₖ₊₁]` as an extension of the `(2k - 1)`-prefix.

## Main declarations

* `prefix_cassini_orderTop`: valuation lower bound `p.tail.sum - 1 ≥ p.length - 2` for
  extensions of an even-length prefix `p = [0, a₁, …, a₂ₖ₋₁]`.
* `finEvalRat`, `cast_finEvalRat`: rational continued-fraction convergents.
* `exists_append_of_between_finEvalInt`: bracketing between even and odd convergents yields a
  continued-fraction extension with nonempty positive tail.

## Source correspondence

* Section 4.1 (`\label{right_convergence}`, lines 1251–1258) of `arXiv:2503.02122v2`
  (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open HahnSeries
open scoped LaurentSeries OnePoint Polynomial LaurentPolynomial RatFunc

private lemma smul_posCFSharp_step_ratFunc {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length)
    (hhead : l.head (isPosCF_ne_nil hl) = 0) {z : RatFunc ℚ}
    (hz_den : RatFunc.X * polyIntToRatFunc (posCFDenSharp l) * z +
      polyIntToRatFunc (posCFDenSharp l.dropLast) ≠ 0) :
    pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd l)) • (z : OnePoint (RatFunc ℚ)) =
      (((RatFunc.X * polyIntToRatFunc (posCFNumSharp l) * z +
          polyIntToRatFunc (posCFNumSharp l.dropLast)) /
        (RatFunc.X * polyIntToRatFunc (posCFDenSharp l) * z +
          polyIntToRatFunc (posCFDenSharp l.dropLast)) : RatFunc ℚ) :
        OnePoint (RatFunc ℚ)) := by
  have hgl := prop_de_mgo_gl hl heven
  have hmin : min 0 (l.head (isPosCF_ne_nil hl)) = 0 := by rw [hhead]; simp
  set s : LambdaRing :=
    ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
      LambdaRing)
  have hs_ne : toRatFunc s ≠ 0 := by
    intro h0
    have h1 := congrArg toRatFunc
      (Units.mul_inv (qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2)))
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact one_ne_zero h1.symm
  have h00 : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0) =
      toRatFunc s * (RatFunc.X * polyIntToRatFunc (posCFNumSharp l)) := by
    simp only [hgl, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      map_mul, toRatFunc_qElem, ← polyIntToRatFunc_eq_toRatFunc]
  have h01 : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1) =
      toRatFunc s * polyIntToRatFunc (posCFNumSharp l.dropLast) := by
    simp only [hgl, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_mul, ← polyIntToRatFunc_eq_toRatFunc]
  have h10 : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) =
      toRatFunc s * (RatFunc.X * polyIntToRatFunc (posCFDenSharp l)) := by
    simp only [hgl, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, map_mul, toRatFunc_qElem, ← polyIntToRatFunc_eq_toRatFunc]
  have h11 : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1) =
      toRatFunc s * polyIntToRatFunc (posCFDenSharp l.dropLast) := by
    simp only [hgl, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, map_mul, ← polyIntToRatFunc_eq_toRatFunc]
  have hden_full : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) * z +
      toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1) =
      toRatFunc s * (RatFunc.X * polyIntToRatFunc (posCFDenSharp l) * z +
        polyIntToRatFunc (posCFDenSharp l.dropLast)) := by
    rw [h10, h11]; ring
  have hnum_full : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 0) * z +
      toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1) =
      toRatFunc s * (RatFunc.X * polyIntToRatFunc (posCFNumSharp l) * z +
        polyIntToRatFunc (posCFNumSharp l.dropLast)) := by
    rw [h00, h01]; ring
  rw [pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply]
  have hden_ne : toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) * z +
      toRatFunc ((posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) 1 1) ≠ 0 := by
    rw [hden_full]; exact mul_ne_zero hs_ne hz_den
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden_ne, hnum_full, hden_full,
    mul_div_mul_left _ _ hs_ne]

private lemma prefix_cassini_step {p : List ℤ} (hp : IsPosCF p) (hp_ev : Even p.length)
    (hp_len : 2 ≤ p.length) (hp_head : p.head (isPosCF_ne_nil hp) = 0)
    (w : LaurentSeries ℤ) (hw_nn : (0 : WithTop ℤ) ≤ w.orderTop) (z : RatFunc ℚ)
    (hz : intLaurentToRat w = (z : LaurentSeries ℚ)) (g : RatFunc ℚ)
    (hg : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd p)) •
      (z : OnePoint (RatFunc ℚ)) = (g : OnePoint (RatFunc ℚ)))
    (q_g : LaurentSeries ℤ) (hq_g : intLaurentToRat q_g = (g : LaurentSeries ℚ)) :
    (((p.map Int.natAbs).sum - 1 : ℕ) : WithTop ℤ) ≤
      (q_g - rightQIntLaurent (GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ)))).orderTop := by
  obtain ⟨W, rfl⟩ := powerSeries_of_orderTop_nonneg hw_nn
  set U_p := posCFNumSharp p
  set V_p := posCFDenSharp p
  set U_prev := posCFNumSharp p.dropLast
  set V_prev := posCFDenSharp p.dropLast
  have hvp_0 : V_p.eval 0 = 1 := (posCF_sharp_eval_zero hp).1 (by rw [hp_head])
  have hp_dl : IsPosCF p.dropLast := isPosCF_dropLast hp hp_len
  have hdl_head : 0 ≤ p.dropLast.head (isPosCF_ne_nil hp_dl) := by
    obtain ⟨a, tl₀, hp0⟩ := List.exists_cons_of_ne_nil (isPosCF_ne_nil hp)
    have htl0_ne : tl₀ ≠ [] := fun hnil ↦ by rw [hp0, hnil] at hp_len; simp at hp_len
    obtain ⟨b, rest, htl0⟩ := List.exists_cons_of_ne_nil htl0_ne
    have hp' : p = 0 :: b :: rest := by
      simp only [hp0, List.head_cons] at hp_head
      rw [hp0, htl0, hp_head]
    simp [hp']
  have hvprev_0 : V_prev.eval 0 = 1 := (posCF_sharp_eval_zero hp_dl).1 hdl_head
  let D : PowerSeries ℤ := PowerSeries.X * (V_p : PowerSeries ℤ) * W + (V_prev : PowerSeries ℤ)
  have hD_0 : PowerSeries.constantCoeff D = 1 := by
    simp [D, map_add, map_mul, Polynomial.coeff_zero_eq_eval_zero, hvprev_0]
  have hD_laur : intLaurentToRat ((D : PowerSeries ℤ) : LaurentSeries ℤ) =
      ((RatFunc.X * polyIntToRatFunc V_p * z + polyIntToRatFunc V_prev : RatFunc ℚ) :
        LaurentSeries ℚ) := by
    simp only [D, PowerSeries.coe_X, map_add, map_mul]
    rw [← polyToLaurentZ_apply, ← polyToLaurentZ_apply, intLaurentToRat_polyToLaurentZ,
      intLaurentToRat_polyToLaurentZ, ← polyToLaurentZ_X,
      intLaurentToRat_polyToLaurentZ, polyIntToRatFunc_X, hz]
  have hD_ne : RatFunc.X * polyIntToRatFunc V_p * z + polyIntToRatFunc V_prev ≠ 0 := by
    intro h0
    have hc : intLaurentToRat ((D : PowerSeries ℤ) : LaurentSeries ℤ) = 0 := by
      rw [hD_laur, h0, map_zero]
    have hD0 : ((D : PowerSeries ℤ) : LaurentSeries ℤ) = 0 :=
      intLaurentToRat_injective (by simpa using hc)
    have hc0 := congrArg (fun f : LaurentSeries ℤ ↦ f.coeff 0) hD0
    rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hD_0, HahnSeries.coeff_zero] at hc0
    exact one_ne_zero hc0
  have hsmul := smul_posCFSharp_step_ratFunc hp hp_ev hp_head hD_ne
  rw [hg, OnePoint.coe_eq_coe] at hsmul
  have hN_laur : intLaurentToRat
      (((PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ) : PowerSeries ℤ) :
        PowerSeries ℤ) : LaurentSeries ℤ) =
      ((RatFunc.X * polyIntToRatFunc U_p * z + polyIntToRatFunc U_prev : RatFunc ℚ) :
        LaurentSeries ℚ) := by
    simp only [PowerSeries.coe_X, map_add, map_mul]
    rw [← polyToLaurentZ_apply, ← polyToLaurentZ_apply, intLaurentToRat_polyToLaurentZ,
      intLaurentToRat_polyToLaurentZ, ← polyToLaurentZ_X,
      intLaurentToRat_polyToLaurentZ, polyIntToRatFunc_X, hz]
  have hrp : rightQRatVal (GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))) =
      polyIntToRatFunc U_p / polyIntToRatFunc V_p := rightQRatVal_posCF hp
  set k : ℕ := (p.map Int.natAbs).sum - 1
  have hcas_ps : (PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ)) *
      (V_p : PowerSeries ℤ) - (U_p : PowerSeries ℤ) * D = -(PowerSeries.X ^ k) := by
    have hcas := congrArg (Polynomial.coeToPowerSeries.ringHom : ℤ[X] →+* PowerSeries ℤ)
      (posCF_sharp_cassini hp hp_ev)
    simp only [map_sub, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X] at hcas
    change (U_p : PowerSeries ℤ) * (V_prev : PowerSeries ℤ) -
      (V_p : PowerSeries ℤ) * (U_prev : PowerSeries ℤ) = PowerSeries.X ^ k at hcas
    dsimp only [D]
    linear_combination -hcas
  let invD : PowerSeries ℤ := PowerSeries.invOfUnit D 1
  let invVp : PowerSeries ℤ := invPowerSeriesOfEvalZeroOne V_p
  have hD_inv : D * invD = 1 := PowerSeries.mul_invOfUnit D 1 hD_0
  have hVp_inv : (V_p : PowerSeries ℤ) * invVp = 1 := mul_invPowerSeriesOfEvalZeroOne hvp_0
  have hdiff_ps : (((PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ)) *
      invD - (U_p : PowerSeries ℤ) * invVp : PowerSeries ℤ) : LaurentSeries ℤ) =
      -((PowerSeries.X ^ k * invD * invVp : PowerSeries ℤ) : LaurentSeries ℤ) := by
    have h1 : (PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ)) * invD -
        (U_p : PowerSeries ℤ) * invVp =
        ((PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ)) *
          (V_p : PowerSeries ℤ) - (U_p : PowerSeries ℤ) * D) * invD * invVp := by
      calc
        _ = (PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ)) * invD *
              ((V_p : PowerSeries ℤ) * invVp) -
            (U_p : PowerSeries ℤ) * invVp * (D * invD) := by rw [hVp_inv, hD_inv, mul_one, mul_one]
        _ = ((PowerSeries.X * (U_p : PowerSeries ℤ) * W + (U_prev : PowerSeries ℤ)) *
              (V_p : PowerSeries ℤ) - (U_p : PowerSeries ℤ) * D) * invD * invVp := by ring
    rw [h1, hcas_ps]
    push_cast
    ring
  have hrat_eq :
      intLaurentToRat (q_g - rightQIntLaurent (GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ)))) =
      intLaurentToRat
        (-((PowerSeries.X ^ k * invD * invVp : PowerSeries ℤ) : LaurentSeries ℤ)) := by
    rw [← hdiff_ps, map_sub, hq_g, intLaurentToRat_rightQIntLaurent, hsmul, hrp]
    have hD_rat : intLaurentToRat ((invD : PowerSeries ℤ) : LaurentSeries ℤ) =
        (((RatFunc.X * polyIntToRatFunc V_p * z + polyIntToRatFunc V_prev : RatFunc ℚ) :
          LaurentSeries ℚ)⁻¹) := by
      have hmul : ((RatFunc.X * polyIntToRatFunc V_p * z + polyIntToRatFunc V_prev : RatFunc ℚ) :
          LaurentSeries ℚ) * intLaurentToRat ((invD : PowerSeries ℤ) : LaurentSeries ℤ) = 1 := by
        rw [← hD_laur, ← map_mul, ← PowerSeries.coe_mul, hD_inv, PowerSeries.coe_one, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
    rw [PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_mul, map_sub, map_mul, map_mul,
      hN_laur, hD_rat, ← polyToLaurentZ_apply, intLaurentToRat_polyToLaurentZ,
      intLaurentToRat_invPowerSeries hvp_0]
    dsimp only [U_p, V_p, U_prev, V_prev]
    simp only [map_mul, div_eq_mul_inv, map_inv₀]
  have hdiff_eq : q_g - rightQIntLaurent (GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))) =
      -((PowerSeries.X ^ k * invD * invVp : PowerSeries ℤ) : LaurentSeries ℤ) :=
    intLaurentToRat_injective hrat_eq
  rw [hdiff_eq, orderTop_neg_eq, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_X, mul_assoc]
  refine le_trans ?_ HahnSeries.orderTop_add_le_mul
  have hXk : (k : WithTop ℤ) ≤ ((HahnSeries.single (1 : ℤ) (1 : ℤ)) ^ k).orderTop := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
    exact le_rfl
  have hrem : (0 : WithTop ℤ) ≤
      (((invD : PowerSeries ℤ) : LaurentSeries ℤ) *
        ((invVp : PowerSeries ℤ) : LaurentSeries ℤ)).orderTop := by
    rw [← PowerSeries.coe_mul]
    exact orderTop_coe_powerSeries_nonneg _
  have hadd := add_le_add hXk hrem
  rwa [add_zero] at hadd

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
      rw [hdet]; exact Even.neg_one_zpow ((Int.even_natCast l.length).mpr hev)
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
      rw [hdet]; exact Even.neg_one_zpow ((Int.even_natCast l.length).mpr hev)
    rw [pgl2qPerm_leftQRat_of_det_eq_one hd1, hcl]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim]
    have hodd : Odd l.length := Nat.not_even_iff_odd.mp hev
    have hdm1 : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) = -1 := by
      rw [hdet]; exact Odd.neg_one_pow hodd
    rw [pgl2qPerm_leftQRat_of_det_eq_neg_one hdm1, hcl]

private lemma list_natAbs_sum_of_nonneg (l : List ℤ) (hl : ∀ x ∈ l, 0 ≤ x) :
    (l.map Int.natAbs).sum = l.sum.toNat := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := hl x List.mem_cons_self
    have hxs_mem : ∀ z ∈ xs, 0 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    have hxs : 0 ≤ xs.sum := List.sum_nonneg hxs_mem
    simp only [List.map_cons, List.sum_cons, ih hxs_mem]
    omega

private lemma list_length_le_sum_of_one_le (l : List ℤ) (hl : ∀ x ∈ l, 1 ≤ x) :
    (l.length : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hih := ih fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Convergent-prefix Cassini estimate**: if `p = 0 :: p_tail` has even length `≥ 2` and
positive tail, and `t` is nonempty with entries `≥ 1`, then both `[p ++ t]^♯ - [p]^♯` and
`[p ++ t]^♭ - [p]^♯` have `orderTop ≥ p.tail.sum - 1 ≥ p.length - 2`. -/
theorem prefix_cassini_orderTop {p t : List ℤ} (hp : IsPosCF p) (hp_ev : Even p.length)
    (hp_len : 2 ≤ p.length) (hp_head : p.head (isPosCF_ne_nil hp) = 0)
    (ht_ne : t ≠ []) (ht_pos : ∀ b ∈ t, 1 ≤ b) :
    let r := GenContFract.evalCF ((p ++ t).map (Int.cast : ℤ → ℚ))
    let r_p := GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))
    ((p.tail.sum - 1 : ℤ) : WithTop ℤ) ≤ (rightQIntLaurent r - rightQIntLaurent r_p).orderTop ∧
      ((p.tail.sum - 1 : ℤ) : WithTop ℤ) ≤
        (leftQIntLaurent (r : OnePoint ℚ) - rightQIntLaurent r_p).orderTop ∧
      ((p.length : ℤ) - 2 ≤ p.tail.sum - 1) := by
  set r := GenContFract.evalCF ((p ++ t).map (Int.cast : ℤ → ℚ))
  set r_p := GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))
  set y := GenContFract.evalCF (t.map (Int.cast : ℤ → ℚ))
  have ht_pos_cf : IsPosCF t :=
    (isPosCF_def t).mpr ⟨ht_ne, fun x hx ↦ ht_pos x (List.mem_of_mem_tail hx)⟩
  have hpt_pos : IsPosCF (p ++ t) := by
    rcases p with _ | ⟨a₀, rest⟩
    · simp at hp_len
    · rw [List.cons_append, isPosCF_cons_iff]
      intro x hx
      rcases List.mem_append.mp hx with hxr | hxt
      · exact (isPosCF_cons_iff.mp hp) x hxr
      · exact ht_pos x hxt
  have hy_ge1 : 1 ≤ y := by
    rcases t with _ | ⟨b₁, rest⟩
    · exact absurd rfl ht_ne
    · have hb₁ : 1 ≤ b₁ := ht_pos b₁ List.mem_cons_self
      cases rest with
      | nil =>
        have hy_eq : y = (b₁ : ℚ) := by simp [y]
        rw [hy_eq]; exact_mod_cast hb₁
      | cons b₂ tl =>
        have hpos_tail : 0 < GenContFract.evalCF ((b₂ :: tl).map (Int.cast : ℤ → ℚ)) :=
          GenContFract.evalCF_pos_of_pos (List.cons_ne_nil b₂ tl) fun x hx ↦ by
            have := ht_pos x (List.mem_cons_of_mem b₁ hx); omega
        have hcf : y = (b₁ : ℚ) +
            (GenContFract.evalCF ((b₂ :: tl).map (Int.cast : ℤ → ℚ)))⁻¹ := by
          simp [y, GenContFract.evalCF_cons_cons]
        have hb1q : (1 : ℚ) ≤ b₁ := by exact_mod_cast hb₁
        rw [hcf]; linarith [inv_pos.mpr hpos_tail]
  have hprod : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd (p ++ t))) =
      pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd p)) *
        pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd t)) := by
    rw [posCFGLProd_append, map_mul, map_mul]
  have hpt_inf := pgl2qPerm_posCFGLProd_infty hpt_pos
  have hpt_flat := pgl2qPerm_posCFGLProd_inftyFlat hpt_pos
  have ht_inf := pgl2qPerm_posCFGLProd_infty ht_pos_cf
  have ht_flat := pgl2qPerm_posCFGLProd_inftyFlat ht_pos_cf
  have hnat_sum : ((p.map Int.natAbs).sum - 1 : ℕ) = (p.tail.sum - 1 : ℤ) := by
    rcases p with _ | ⟨a₀, _ | ⟨a₁, rest⟩⟩
    · simp at hp_len
    · simp at hp_len
    · change a₀ = 0 at hp_head
      subst hp_head
      have ha1 : 1 ≤ a₁ := (isPosCF_cons_iff.mp hp) a₁ List.mem_cons_self
      have htl : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
        (isPosCF_cons_iff.mp hp) x (List.mem_cons_of_mem a₁ hx)
      have hmap : ((a₁ :: rest).map Int.natAbs).sum = ((a₁ :: rest).sum).toNat :=
        list_natAbs_sum_of_nonneg (a₁ :: rest) fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact le_trans (by norm_num) (htl x hx')
      have hsum_pos : 1 ≤ (a₁ :: rest).sum := by
        have hxs : 0 ≤ rest.sum := List.sum_nonneg fun z hz ↦ by have := htl z hz; omega
        simp only [List.sum_cons]; omega
      change ((((0 :: a₁ :: rest).map Int.natAbs).sum - 1 : ℕ) : ℤ) = (a₁ :: rest).sum - 1
      simp only [List.map_cons, Int.natAbs_zero, List.sum_cons, zero_add] at hmap ⊢
      rw [hmap]
      omega
  have hnat_wt : (((p.map Int.natAbs).sum - 1 : ℕ) : WithTop ℤ) =
      ((p.tail.sum - 1 : ℤ) : WithTop ℤ) := by
    exact_mod_cast hnat_sum
  have hlen_bound : (p.length : ℤ) - 2 ≤ p.tail.sum - 1 := by
    rcases p with _ | ⟨a₀, rest⟩
    · simp at hp_len
    · have htail_sum := list_length_le_sum_of_one_le rest (isPosCF_cons_iff.mp hp)
      simp only [List.length_cons, List.tail_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hsharp_t := zero_le_orderTop_rightQIntLaurent_of_one_le hy_ge1
  have hflat_t := zero_le_orderTop_leftQIntLaurent_of_one_le hy_ge1
  have hev_iff : Even (p ++ t).length ↔ Even t.length := by
    rw [List.length_append]
    exact Nat.even_add.trans (by simp [hp_ev])
  rcases Nat.even_or_odd t.length with hev_t | hodd_t
  · have hev_pt : Even (p ++ t).length := hev_iff.mpr hev_t
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev_pt h] at hpt_inf hpt_flat
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev_t h] at ht_inf ht_flat
    have hs1 : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd p)) •
        (rightQRatVal y : OnePoint (RatFunc ℚ)) = (rightQRatVal r : OnePoint (RatFunc ℚ)) := by
      rw [coe_rightQRatVal, coe_rightQRatVal, ← ht_inf, ← mul_smul, ← hprod, hpt_inf]
    have hf1 : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd p)) •
        (leftQRatVal (y : OnePoint ℚ) : OnePoint (RatFunc ℚ)) =
        (leftQRatVal (r : OnePoint ℚ) : OnePoint (RatFunc ℚ)) := by
      rw [coe_leftQRatVal, coe_leftQRatVal, ← ht_flat, ← mul_smul, ← hprod, hpt_flat]
    have hb1 := prefix_cassini_step hp hp_ev hp_len hp_head (rightQIntLaurent y) hsharp_t
      (rightQRatVal y) (intLaurentToRat_rightQIntLaurent y) (rightQRatVal r) hs1
      (rightQIntLaurent r) (intLaurentToRat_rightQIntLaurent r)
    have hb2 := prefix_cassini_step hp hp_ev hp_len hp_head (leftQIntLaurent (y : OnePoint ℚ))
      hflat_t (leftQRatVal (y : OnePoint ℚ)) (intLaurentToRat_leftQIntLaurent (y : OnePoint ℚ))
      (leftQRatVal (r : OnePoint ℚ)) hf1 (leftQIntLaurent (r : OnePoint ℚ))
      (intLaurentToRat_leftQIntLaurent (r : OnePoint ℚ))
    rw [hnat_wt] at hb1 hb2
    exact ⟨hb1, hb2, hlen_bound⟩
  · have hodd_pt : Odd (p ++ t).length :=
      Nat.not_even_iff_odd.mp (mt hev_iff.mp (Nat.not_even_iff_odd.mpr hodd_t))
    have hnot_t : ¬ Even t.length := Nat.not_even_iff_odd.mpr hodd_t
    have hnot_pt : ¬ Even (p ++ t).length := Nat.not_even_iff_odd.mpr hodd_pt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pt] at hpt_inf hpt_flat
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_t] at ht_inf ht_flat
    have hs1 : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd p)) •
        (rightQRatVal y : OnePoint (RatFunc ℚ)) = (rightQRatVal r : OnePoint (RatFunc ℚ)) := by
      rw [coe_rightQRatVal, coe_rightQRatVal, ← ht_flat, ← mul_smul, ← hprod, hpt_flat]
    have hf1 : pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk (posCFGLProd p)) •
        (leftQRatVal (y : OnePoint ℚ) : OnePoint (RatFunc ℚ)) =
        (leftQRatVal (r : OnePoint ℚ) : OnePoint (RatFunc ℚ)) := by
      rw [coe_leftQRatVal, coe_leftQRatVal, ← ht_inf, ← mul_smul, ← hprod, hpt_inf]
    have hb1 := prefix_cassini_step hp hp_ev hp_len hp_head (rightQIntLaurent y) hsharp_t
      (rightQRatVal y) (intLaurentToRat_rightQIntLaurent y) (rightQRatVal r) hs1
      (rightQIntLaurent r) (intLaurentToRat_rightQIntLaurent r)
    have hb2 := prefix_cassini_step hp hp_ev hp_len hp_head (leftQIntLaurent (y : OnePoint ℚ))
      hflat_t (leftQRatVal (y : OnePoint ℚ)) (intLaurentToRat_leftQIntLaurent (y : OnePoint ℚ))
      (leftQRatVal (r : OnePoint ℚ)) hf1 (leftQIntLaurent (r : OnePoint ℚ))
      (intLaurentToRat_leftQIntLaurent (r : OnePoint ℚ))
    rw [hnat_wt] at hb1 hb2
    exact ⟨hb1, hb2, hlen_bound⟩

/-- Rational `n`-th convergent `[a₀; a 1, …, a n] ∈ ℚ`. -/
noncomputable def finEvalRat (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) : ℚ :=
  GenContFract.evalCF ((a₀ :: (List.range n).map fun i ↦ (a (i + 1) : ℤ)).map Int.cast)

theorem finEvalRat_def (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    finEvalRat a₀ a n =
      GenContFract.evalCF ((a₀ :: (List.range n).map fun i ↦ (a (i + 1) : ℤ)).map Int.cast) := by
  rfl

private lemma evalCF_map_cast_real (l : List ℤ) :
    ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : ℝ) =
      GenContFract.evalCF (l.map (Int.cast : ℤ → ℝ)) := by
  induction l using List.rec with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rw [List.map_cons, List.map_cons, GenContFract.evalCF_cons_cons, Rat.cast_add, Rat.cast_inv,
        ← List.map_cons (f := (Int.cast : ℤ → ℚ)), ih]
      simp [GenContFract.evalCF_cons_cons]

private lemma finEvalTail_eq_inv_evalCF (l : List ℝ) (hl : l ≠ []) :
    GenContFract.finEvalTail l = (GenContFract.evalCF l)⁻¹ := by
  rcases l with _ | ⟨b, tl⟩
  · exact absurd rfl hl
  · clear hl
    induction tl generalizing b with
    | nil => simp [GenContFract.gaussBranch_eq_inv]
    | cons c rest ih =>
      rw [GenContFract.finEvalTail_cons, GenContFract.gaussBranch_eq_inv, ih c,
        GenContFract.evalCF_cons_cons]

theorem cast_finEvalRat (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (finEvalRat a₀ a n : ℝ) = GenContFract.finEvalInt a₀ a n := by
  rw [finEvalRat_def, evalCF_map_cast_real, GenContFract.finEvalInt_def,
    GenContFract.finEvalList_def]
  cases n with
  | zero => simp
  | succ m =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, finEvalTail_eq_inv_evalCF _ (List.cons_ne_nil _ _)]
    rw [GenContFract.evalCF_cons_cons]
    simp [Function.comp_def]

private lemma oddRegularCF_all_pos_of_one_le {y : ℚ} (hy : 1 ≤ y) :
    ∀ b ∈ GenContFract.oddRegularCF y, 1 ≤ b := by
  have hodd := GenContFract.isOddRegularCF_oddRegularCF y
  have heval := GenContFract.evalCF_oddRegularCF y
  rcases hsplit : GenContFract.oddRegularCF y with _ | ⟨a₀, rest⟩
  · exfalso
    rcases hodd.1 with ⟨k, hk⟩
    simp [hsplit] at hk
  · have hrest : ∀ b ∈ rest, 1 ≤ b := fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      have hj' : j + 1 < (GenContFract.oddRegularCF y).length := by rw [hsplit]; simp; omega
      have hpos := hodd.2 (j + 1) hj' (by omega)
      simp only [hsplit, List.getElem_cons_succ] at hpos
      exact hpos
    have ha0 : 1 ≤ a₀ := by
      cases rest with
      | nil =>
        rw [hsplit, List.map_singleton, GenContFract.evalCF_singleton] at heval
        have h1 : (1 : ℚ) ≤ a₀ := by linarith
        exact_mod_cast h1
      | cons b tl =>
        cases tl with
        | nil =>
          exfalso
          rcases hodd.1 with ⟨k, hk⟩
          simp [hsplit] at hk
        | cons c ds =>
          have hb : 1 ≤ b := hrest b List.mem_cons_self
          have hpos_c : 0 < GenContFract.evalCF ((c :: ds).map (Int.cast : ℤ → ℚ)) :=
            GenContFract.evalCF_pos_of_pos (List.cons_ne_nil c ds) fun x hx ↦ by
              have := hrest x (List.mem_cons_of_mem b hx); omega
          have hgt1 : 1 < GenContFract.evalCF ((b :: c :: ds).map (Int.cast : ℤ → ℚ)) := by
            have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
            simp only [List.map_cons, GenContFract.evalCF_cons_cons] at hpos_c ⊢
            linarith [inv_pos.mpr hpos_c]
          have hlt1 : (GenContFract.evalCF ((b :: c :: ds).map (Int.cast : ℤ → ℚ)))⁻¹ < 1 :=
            (inv_lt_one₀ (by linarith)).mpr hgt1
          rw [hsplit, List.map_cons, List.map_cons, GenContFract.evalCF_cons_cons] at heval
          have hsum : (a₀ : ℚ) +
              (GenContFract.evalCF ((b :: c :: ds).map (Int.cast : ℤ → ℚ)))⁻¹ = y := heval
          have ha0_pos : (0 : ℚ) < a₀ := by linarith
          have ha0_lt : 0 < a₀ := Int.cast_pos (R := ℚ).mp ha0_pos
          omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact ha0
    · exact hrest x hxr

private lemma evalCF_map_ratCast_real (l : List ℚ) :
    ((GenContFract.evalCF l : ℚ) : ℝ) = GenContFract.evalCF (List.map (Rat.cast : ℚ → ℝ) l) := by
  induction l using List.rec with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons z zs =>
      rw [GenContFract.evalCF_cons_cons, Rat.cast_add, Rat.cast_inv, ih]
      simp [GenContFract.evalCF_cons_cons]

/-- **Convergent-bracket lemma**: if `f ∈ [0, 1)` is irrational and `r : ℚ` lies strictly between
the `2k`-th and `(2k + 1)`-th convergents of `f` (`k ≥ 1`), then `r` evaluates a continued fraction
extending `[0, cfDigit f 1, …, cfDigit f (2k - 1)]` by a nonempty positive tail `t`. -/
theorem exists_append_of_between_finEvalInt {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (hf_irr : Irrational f) {k : ℕ} (hk : 1 ≤ k) {r : ℚ}
    (hlo : GenContFract.finEvalInt 0 (GenContFract.cfDigit f) (2 * k) < (r : ℝ))
    (hhi : (r : ℝ) < GenContFract.finEvalInt 0 (GenContFract.cfDigit f) (2 * k + 1)) :
    let p : List ℤ :=
      0 :: (List.range (2 * k - 1)).map fun i ↦ (GenContFract.cfDigit f (i + 1) : ℤ)
    ∃ t : List ℤ, t ≠ [] ∧ (∀ b ∈ t, 1 ≤ b) ∧
      r = GenContFract.evalCF ((p ++ t).map (Int.cast : ℤ → ℚ)) := by
  set a := GenContFract.cfDigit f
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hf0, hf1⟩).mp hf_irr
  set m := 2 * k - 1
  have hm_ge1 : 1 ≤ m := by omega
  set p_m2 : ℤ := GenContFract.cfNumSeqInt 0 a (m - 1)
  set q_m2 : ℕ := GenContFract.cfDenSeq a (m - 1)
  set p_m1 : ℤ := GenContFract.cfNumSeqInt 0 a m
  set q_m1 : ℕ := GenContFract.cfDenSeq a m
  set p_2k : ℤ := GenContFract.cfNumSeqInt 0 a (2 * k)
  set q_2k : ℕ := GenContFract.cfDenSeq a (2 * k)
  have hcas : p_m1 * (q_m2 : ℤ) - p_m2 * (q_m1 : ℤ) = 1 := by
    have h0 := GenContFract.cfNumSeqInt_mul_cfDenSeq_sub 0 a (m - 1)
    have hm_eq : m = 2 * (k - 1) + 1 := by omega
    rw [show m - 1 + 1 = m by omega] at h0
    conv_rhs at h0 => rw [hm_eq, pow_succ, show (-1 : ℤ) ^ (2 * (k - 1)) = 1 by simp [pow_mul]]
    linarith
  have hq2_pos : (0 : ℚ) < q_m2 :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hq1_pos : (0 : ℚ) < q_m1 :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hq2k_pos : (0 : ℚ) < q_2k :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hconv_2k : ((p_2k : ℚ) / q_2k : ℝ) < (r : ℝ) := by
    dsimp only [p_2k, q_2k]
    push_cast
    rwa [← GenContFract.finEvalInt_eq_div 0 fun j hj _ ↦ ha j hj]
  have hconv_odd : (r : ℝ) < ((p_m1 : ℚ) / q_m1 : ℝ) := by
    have hlt_odd : GenContFract.finEvalInt 0 a (2 * k + 1) < GenContFract.finEvalInt 0 a m := by
      have hsa := GenContFract.strictAnti_finEvalInt_odd 0 ha
      have hidx : 2 * (k - 1) + 1 = m := by omega
      rw [← hidx]
      exact hsa (Nat.lt_succ_self (k - 1) |>.trans_eq (by omega))
    have hlt' : (r : ℝ) < GenContFract.finEvalInt 0 a m := hhi.trans hlt_odd
    dsimp only [p_m1, q_m1]
    push_cast
    rwa [← GenContFract.finEvalInt_eq_div 0 fun j hj _ ↦ ha j hj]
  have hr_gt_2k : (p_2k : ℚ) / q_2k < r := by exact_mod_cast hconv_2k
  have hr_lt_m1 : r < (p_m1 : ℚ) / q_m1 := by exact_mod_cast hconv_odd
  have ha2k : (1 : ℚ) ≤ a (2 * k) := by exact_mod_cast ha (2 * k) (by omega)
  have hp2k_rec : p_2k = (a (2 * k) : ℤ) * p_m1 + p_m2 := by
    have hrec := GenContFract.cfNumSeqInt_add_two 0 a (m - 1)
    rwa [show m - 1 + 2 = 2 * k by omega, show m - 1 + 1 = m by omega] at hrec
  have hq2k_rec : (q_2k : ℤ) = (a (2 * k) : ℤ) * (q_m1 : ℤ) + (q_m2 : ℤ) := by
    have hrec := GenContFract.cfDenSeq_add_two a (m - 1)
    rw [show m - 1 + 2 = 2 * k by omega, show m - 1 + 1 = m by omega] at hrec
    exact_mod_cast hrec
  have hq12_pos : (0 : ℚ) < ((q_m1 + q_m2 : ℕ) : ℚ) := by
    push_cast
    exact add_pos hq1_pos hq2_pos
  have hbracket : ((p_m1 + p_m2 : ℤ) : ℚ) / ((q_m1 + q_m2 : ℕ) : ℚ) ≤ (p_2k : ℚ) / q_2k := by
    rw [div_le_div_iff₀ hq12_pos hq2k_pos]
    have hcas_q : (p_m1 : ℚ) * q_m2 - p_m2 * q_m1 = 1 := by exact_mod_cast hcas
    have hp2k_q : (p_2k : ℚ) = (a (2 * k) : ℚ) * p_m1 + p_m2 := by exact_mod_cast hp2k_rec
    have hq2k_q : (q_2k : ℚ) = (a (2 * k) : ℚ) * q_m1 + q_m2 := by exact_mod_cast hq2k_rec
    rw [hp2k_q, hq2k_q]
    push_cast
    nlinarith [ha2k, hcas_q]
  have hr_gt_sum : ((p_m1 + p_m2 : ℤ) : ℚ) / ((q_m1 + q_m2 : ℕ) : ℚ) < r :=
    lt_of_le_of_lt hbracket hr_gt_2k
  have hden_pos : (0 : ℚ) < p_m1 - q_m1 * r := by
    rw [lt_div_iff₀ hq1_pos] at hr_lt_m1
    linarith
  have hnum_gt_den : p_m1 - q_m1 * r < q_m2 * r - p_m2 := by
    rw [div_lt_iff₀ hq12_pos] at hr_gt_sum
    push_cast at hr_gt_sum
    linarith
  set y : ℚ := (q_m2 * r - p_m2) / (p_m1 - q_m1 * r)
  have hy_gt1 : 1 < y := by
    rw [one_lt_div hden_pos]
    exact hnum_gt_den
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by linarith : 0 < y)
  have hmob := GenContFract.add_finEvalTail_append_real_eq_mobius 0 (a := a) (n := 2 * k)
    (by omega) (fun j hj _ ↦ ha j hj) hy_pos
  rw [show 2 * k - 1 = m by omega, show 2 * k - 2 = m - 1 by omega] at hmob
  have hr_mob : ((y * p_m1 + p_m2 : ℚ) : ℝ) / (y * q_m1 + q_m2 : ℚ) = (r : ℝ) := by
    have hy_eq : y * (p_m1 - q_m1 * r) = q_m2 * r - p_m2 := div_mul_cancel₀ _ hden_pos.ne'
    have hden_y : (y : ℚ) * q_m1 + q_m2 ≠ 0 :=
      (add_pos (mul_pos (by linarith) hq1_pos) hq2_pos).ne'
    have htop : (y * p_m1 + p_m2 : ℚ) = r * (y * q_m1 + q_m2) := by
      apply mul_right_cancel₀ hden_pos.ne'
      linear_combination (p_m1 - r * q_m1) * hy_eq
    rw [htop]
    push_cast
    rw [mul_div_cancel_right₀]
    exact_mod_cast hden_y
  have hcf_y : GenContFract.evalCF
      (((0 : ℤ) :: (List.range m).map (fun i ↦ (a (i + 1) : ℤ))).map (Int.cast : ℤ → ℚ) ++ [y]) =
      r := by
    apply Rat.cast_injective (α := ℝ)
    rw [← hr_mob]
    have hl_real : ((GenContFract.evalCF
        (((0 : ℤ) :: (List.range m).map (fun i ↦ (a (i + 1) : ℤ))).map (Int.cast : ℤ → ℚ) ++
          [y]) : ℚ) : ℝ) =
        ((0 : ℤ) : ℝ) + GenContFract.finEvalTail
          (((List.range m).map fun i ↦ (a (i + 1) : ℝ)) ++ [(y : ℝ)]) := by
      have hcast_list : List.map (Rat.cast : ℚ → ℝ)
          (((0 : ℤ) :: (List.range m).map (fun i ↦ (a (i + 1) : ℤ))).map (Int.cast : ℤ → ℚ) ++
            [y]) =
          (0 : ℝ) :: (((List.range m).map fun i ↦ (a (i + 1) : ℝ)) ++ [(y : ℝ)]) := by
        simp [List.map_append, List.map_map, Function.comp_def]
      rw [evalCF_map_ratCast_real, hcast_list]
      clear hmob hr_mob
      set L := ((List.range m).map fun i ↦ (a (i + 1) : ℝ)) ++ [(y : ℝ)]
      have hL : L ≠ [] := by simp [L]
      rcases hL_eq : L with _ | ⟨c, cs⟩
      · exact absurd hL_eq hL
      · rw [GenContFract.evalCF_cons_cons, finEvalTail_eq_inv_evalCF _ (List.cons_ne_nil _ _)]
        simp
    rw [hl_real, hmob]
    push_cast
    rfl
  have hodd_ne : GenContFract.oddRegularCF y ≠ [] := by
    intro h0
    rcases (GenContFract.isOddRegularCF_oddRegularCF y).1 with ⟨c, hc⟩
    simp [h0] at hc
  refine ⟨GenContFract.oddRegularCF y, hodd_ne, oddRegularCF_all_pos_of_one_le hy_gt1.le, ?_⟩
  rw [List.map_append,
    ← GenContFract.evalCF_append_singleton_evalCF _ (mt List.map_eq_nil_iff.mp hodd_ne),
    GenContFract.evalCF_oddRegularCF]
  exact hcf_y.symm

end Papers.arxiv_2503_02122
