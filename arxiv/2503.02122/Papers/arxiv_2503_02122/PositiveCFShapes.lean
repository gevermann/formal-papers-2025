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

public import Papers.arxiv_2503_02122.PositiveCFPolynomials

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Quantized Continued-Fraction Matrix Formulas, `q = 1` Specialization, and Cassini Identities

Proves the Morier-Genoud--Ovsienko even-length matrix formula (`prop_de_mgo`, `prop_de_mgo_gl`),
the odd-length determinant-`-1` matrix formula (`shape_matrix_positive`,
`shape_matrix_positive_gl`), `q = 1` specialization to classical continuants
(`posCF_sharp_eval_one`, `posCF_flat_eval_one`), and the sharp, cross, and flat Cassini
determinant identities.

## Main declarations

* `prop_de_mgo`, `prop_de_mgo_gl`, `shape_matrix_positive`, `shape_matrix_positive_gl`.
* `posCF_sharp_eval_one`, `posCF_flat_eval_one`.
* `posCF_sharp_cassini`, `posCF_bbl_cross_cassini`, `posCF_flat_odd_sharp_cassini`,
  `posCF_flat_cassini`.

## Source correspondence

* Section 2.2 (lines 706–770): Proposition `\ref{prop_de_mgo}` and Proposition
  `\ref{prop:qmatrix_odd}` of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix
open scoped Matrix MatrixGroups OnePoint

/-! ### 1. Matrix Formulas (`prop_de_mgo` and `shape_matrix_positive`) -/

private noncomputable def sharpMat (u v u' v' : ℤ[X]) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T 1 * Polynomial.toLaurent u, Polynomial.toLaurent u';
     T 1 * Polynomial.toLaurent v, Polynomial.toLaurent v']

private lemma sharpMat_step_pair (u v u' v' : ℤ[X]) {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let u₃ := X * polyQRight a.toNat * u + u'
    let v₃ := X * polyQRight a.toNat * v + v'
    let u₄ := polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * u
    let v₄ := polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * v
    sharpMat u v u' v' * ((laurentRqPow a * laurentJq) * (laurentRqPow b * laurentJq)) =
      tLaurent • sharpMat u₄ v₄ u₃ v₃ := by
  rw [laurentRqPow_mul_laurentJq_pair, Matrix.mul_smul]
  congr 1
  have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hqa : qIntLaurent a = Polynomial.toLaurent (polyQRight a.toNat) := by
    rw [toLaurent_polyQRight, ha_eq]
  have hqb : qIntLaurent b = Polynomial.toLaurent (polyQRight b.toNat) := by
    rw [toLaurent_polyQRight, hb_eq]
  have hTmul : (T a : ℤ[T;T⁻¹]) * T b =
      Polynomial.toLaurent (X ^ a.toNat : ℤ[X]) * Polynomial.toLaurent (X ^ b.toNat : ℤ[X]) := by
    rw [toLaurent_X_pow, toLaurent_X_pow, ha_eq, hb_eq]
  have hX : Polynomial.toLaurent (X : ℤ[X]) = T 1 := Polynomial.toLaurent_X
  have hXab : Polynomial.toLaurent (X ^ (a.toNat + b.toNat) : ℤ[X]) =
      Polynomial.toLaurent (X ^ a.toNat : ℤ[X]) * Polynomial.toLaurent (X ^ b.toNat : ℤ[X]) := by
    rw [pow_add, map_mul]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sharpMat, laurentRqPow_def, laurentLqPow_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, hqa, hqb, hX, hXab]
  · linear_combination (T 1 * Polynomial.toLaurent u) * hTmul
  · ring
  · linear_combination (T 1 * Polynomial.toLaurent v) * hTmul
  · ring

private lemma prop_de_mgo_aux :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]),
      Even rest.length → (∀ x ∈ rest, 1 ≤ x) →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      sharpMat u₂ v₂ u₁ v₁ * posCFLaurProd rest =
        (tLaurent ^ (rest.length / 2)) • sharpMat p.1 p.2.1 p.2.2.1 p.2.2.2
  | [], _, _, _, _, _, _ => by rw [posCFSharpPairAux_nil]; simp
  | [_], _, _, _, _, hev, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: rest, u₂, v₂, u₁, v₁, hev, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have hrest_ev : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    have hcons : posCFLaurProd (a :: b :: rest) =
        ((laurentRqPow a * laurentJq) * (laurentRqPow b * laurentJq)) * posCFLaurProd rest := by
      rw [posCFLaurProd_cons, posCFLaurProd_cons]
      simp only [Matrix.mul_assoc]
    have hstep := sharpMat_step_pair u₂ v₂ u₁ v₁ ha hb
    set u₃ := X * polyQRight a.toNat * u₂ + u₁
    set v₃ := X * polyQRight a.toNat * v₂ + v₁
    set u₄ := polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * u₂
    set v₄ := polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * v₂
    have ih := prop_de_mgo_aux rest u₄ v₄ u₃ v₃ hrest_ev hrest_pos
    have hpow : tLaurent * tLaurent ^ (rest.length / 2) =
        tLaurent ^ ((a :: b :: rest).length / 2) := by
      rw [show (a :: b :: rest).length / 2 = rest.length / 2 + 1 by simp; omega, pow_succ']
    dsimp only at hstep ih ⊢
    rw [hcons, ← Matrix.mul_assoc, hstep, Matrix.smul_mul, ih, smul_smul, hpow,
      posCFSharpPairAux_cons_cons]

private lemma prop_de_mgo_base (a₁ : ℤ) {a₂ : ℤ} (ha₂ : 1 ≤ a₂) :
    let p₁ := posCFSharpHead a₁
    let u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
    let v₂ := polyQRight a₂.toNat * p₁.2
    posCFLaurProd [a₁, a₂] =
      (T (min 0 a₁) * tLaurent) • sharpMat u₂ v₂ p₁.1 p₁.2 := by
  have ha₂_eq : (a₂.toNat : ℤ) = a₂ := Int.toNat_of_nonneg (by omega)
  have hqa₂ : qIntLaurent a₂ = Polynomial.toLaurent (polyQRight a₂.toNat) := by
    rw [toLaurent_polyQRight, ha₂_eq]
  have hpair : posCFLaurProd [a₁, a₂] = tLaurent • (laurentRqPow a₁ * laurentLqPow a₂) := by
    rw [posCFLaurProd_cons, posCFLaurProd_cons, posCFLaurProd_nil, Matrix.mul_one,
      laurentRqPow_mul_laurentJq_pair]
  rw [hpair, mul_comm (T (min 0 a₁)) tLaurent]
  dsimp only
  rw [mul_smul]
  congr 1
  by_cases ha₁ : 0 ≤ a₁
  · have hmin : min 0 a₁ = 0 := min_eq_left ha₁
    have ha₁_eq : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg ha₁
    have hqa₁ : qIntLaurent a₁ = Polynomial.toLaurent (polyQRight a₁.toNat) := by
      rw [toLaurent_polyQRight, ha₁_eq]
    have hTexp : (T a₁ : ℤ[T;T⁻¹]) * T a₂ =
        T 1 * Polynomial.toLaurent (X ^ (a₁.toNat + a₂.toNat - 1) : ℤ[X]) := by
      rw [toLaurent_X_pow, ← T_add, ← T_add]; congr 1; omega
    have hT0 : (T (0 : ℤ) : ℤ[T;T⁻¹]) = 1 := T_zero
    rw [posCFSharpHead_nonneg ha₁]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentRqPow_def, laurentLqPow_def,
        sharpMat, hmin, hT0, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hqa₁, hqa₂, map_add, map_mul, map_one]
    · linear_combination hTexp
    · ring
    · ring
    · ring
  · have ha₁_lt : a₁ < 0 := by omega
    have hmin : min 0 a₁ = a₁ := min_eq_right ha₁_lt.le
    set k : ℕ := (-a₁).toNat
    have hk_eq : (k : ℤ) = -a₁ := Int.toNat_of_nonneg (by omega)
    have hqa₁ : qIntLaurent a₁ = -(T a₁ * Polynomial.toLaurent (polyQRight k)) := by
      have hneg : qIntLaurent (-(-a₁)) = -(T (-(-a₁)) * qIntLaurent (-a₁)) := by
        rw [qIntLaurent_def, qIntZ_neg, val_qLaurentUnit_zpow, qIntLaurent_def]
      rw [neg_neg] at hneg
      rw [hneg, toLaurent_polyQRight, hk_eq]
    have ha₁_toNat : a₁.toNat = 0 := by omega
    have hTexp : (T a₁ : ℤ[T;T⁻¹]) * T a₂ =
        T a₁ * (T 1 * Polynomial.toLaurent (X ^ (a₁.toNat + a₂.toNat - 1) : ℤ[X])) := by
      have ha₂1 : 1 ≤ a₂.toNat := by omega
      rw [ha₁_toNat, zero_add, toLaurent_X_pow, ← T_add, ← T_add,
        show (1 : ℤ) + ↑(a₂.toNat - 1) = a₂ by omega, T_add]
    have hTk : (T a₁ : ℤ[T;T⁻¹]) * Polynomial.toLaurent (X ^ (-a₁).toNat : ℤ[X]) = 1 := by
      rw [toLaurent_X_pow, hk_eq, ← T_add, add_neg_cancel, T_zero]
    rw [posCFSharpHead_neg ha₁_lt]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentRqPow_def, laurentLqPow_def,
        sharpMat, hmin, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hqa₁, hqa₂, map_add, map_mul, map_neg]
    · linear_combination hTexp
    · change T a₁ * 0 + -(T a₁ * Polynomial.toLaurent (polyQRight k)) * 1 =
        T a₁ * -Polynomial.toLaurent (polyQRight k)
      ring
    · linear_combination (T 1 * Polynomial.toLaurent (polyQRight a₂.toNat)) * hTk.symm
    · rw [zero_mul, zero_add, one_mul]; exact hTk.symm

/-- Even-length quantized continued-fraction matrix formula (Proposition `\ref{prop_de_mgo}`) over
`ℤ[q, q⁻¹]`. -/
theorem prop_de_mgo {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length) :
    posCFLaurProd l =
      (T (min 0 (l.head (isPosCF_ne_nil hl))) * tLaurent ^ (l.length / 2)) •
        !![T 1 * Polynomial.toLaurent (posCFNumSharp l),
           Polynomial.toLaurent (posCFNumSharp l.dropLast);
           T 1 * Polynomial.toLaurent (posCFDenSharp l),
           Polynomial.toLaurent (posCFDenSharp l.dropLast)] := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · simp at heven
  · have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
    have hrest_ev : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
    have hbase := prop_de_mgo_base a₁ ha₂
    have haux := prop_de_mgo_aux rest
      (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
      (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
      (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 hrest_ev hrest_pos
    have hsplit : posCFLaurProd (a₁ :: a₂ :: rest) =
        posCFLaurProd [a₁, a₂] * posCFLaurProd rest := by
      rw [← posCFLaurProd_append]; rfl
    have hprev := posCFSharpPair_prev_eq_dropLast a₁ a₂ rest
    have hpow : (T (min 0 a₁) * tLaurent) * tLaurent ^ (rest.length / 2) =
        T (min 0 a₁) * tLaurent ^ ((a₁ :: a₂ :: rest).length / 2) := by
      rw [show (a₁ :: a₂ :: rest).length / 2 = rest.length / 2 + 1 by simp; omega, pow_succ']
      ring
    dsimp only at hbase haux hprev ⊢
    rw [hsplit, hbase, Matrix.smul_mul, haux, smul_smul, hpow]
    congr 1
    rw [posCFNumSharp_cons_cons, posCFDenSharp_cons_cons, posCFNumSharp_def, posCFDenSharp_def,
      ← hprev]
    rfl

/-- Even-length quantized continued-fraction matrix formula in `GL (Fin 2) LambdaRing`. -/
theorem prop_de_mgo_gl {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length) :
    (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) =
      ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
        LambdaRing) •
        !![qElem * laurentToLambda (Polynomial.toLaurent (posCFNumSharp l)),
           laurentToLambda (Polynomial.toLaurent (posCFNumSharp l.dropLast));
           qElem * laurentToLambda (Polynomial.toLaurent (posCFDenSharp l)),
           laurentToLambda (Polynomial.toLaurent (posCFDenSharp l.dropLast))] := by
  have hm := congrArg (Matrix.map · laurentToLambda) (prop_de_mgo hl heven)
  rw [← posCFGLProd_coe_eq_map] at hm
  rw [hm]
  have ht : laurentToLambda tLaurent = (tUnit : LambdaRing) := by rw [← tElem_def, ← val_tUnit]
  have hq : laurentToLambda (T 1) = qElem := by rw [qElem_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_pow, ht, laurentToLambda_T, Units.val_mul,
      Units.val_pow_eq_pow_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hq]

/-- Odd-length quantized continued-fraction matrix formula (`shape_matrix_positive`) over
`ℤ[q, q⁻¹]` for `l` of odd length `≥ 3`. -/
theorem shape_matrix_positive {l : List ℤ} (hl : IsPosCF l) (hodd : Odd l.length)
    (hlen : 3 ≤ l.length) :
    posCFLaurProd l =
      (T (min 0 (l.head (isPosCF_ne_nil hl))) * tLaurent ^ (l.length / 2)) •
        !![T 1 * Polynomial.toLaurent (posCFNumFlat l),
           Polynomial.toLaurent (posCFNumFlat l.dropLast);
           T 1 * Polynomial.toLaurent (posCFDenFlat l),
           Polynomial.toLaurent (posCFDenFlat l.dropLast)] := by
  obtain ⟨p, a, hp_ev, rfl⟩ := list_odd_split hodd
  have hp_len : 2 ≤ p.length := by simp at hlen; omega
  have hp_pos : IsPosCF p := by
    have hdl := isPosCF_dropLast hl (by omega)
    rwa [dropLast_append_singleton_eq] at hdl
  have ha : 1 ≤ a := by
    rcases p with _ | ⟨b, bs⟩
    · simp at hp_len
    · exact (isPosCF_cons_iff.mp hl) a (by simp)
  have hhead : (p ++ [a]).head (isPosCF_ne_nil hl) = p.head (isPosCF_ne_nil hp_pos) := by
    rcases p with _ | ⟨b, bs⟩
    · exact absurd rfl (isPosCF_ne_nil hp_pos)
    · rfl
  have hdrop : (p ++ [a]).dropLast = p := dropLast_append_singleton_eq p a
  have hdiv : (p ++ [a]).length / 2 = p.length / 2 := by
    rcases hp_ev with ⟨k, hk⟩; simp [hk]; omega
  have hstep : laurentRqPow a * laurentJq =
      !![T 1 * Polynomial.toLaurent (polyQLeft a.toNat), 1; T 1, 1 - T 1] := by
    rw [laurentRqPow_mul_laurentJq, toLaurent_polyQLeft (by omega), Int.toNat_of_nonneg (by omega)]
  have hmat := prop_de_mgo hp_pos hp_ev
  rw [posCFLaurProd_append, posCFLaurProd_cons, posCFLaurProd_nil, Matrix.mul_one, hmat,
    Matrix.smul_mul, hhead, hdrop, hdiv, hstep]
  congr 1
  rw [posCF_odd_flat_num hp_ev hp_len, posCF_odd_flat_den hp_ev hp_len,
    posCF_bbl_num hp_ev hp_len, posCF_bbl_den hp_ev hp_len]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Odd-length quantized continued-fraction matrix formula in `GL (Fin 2) LambdaRing`. -/
theorem shape_matrix_positive_gl {l : List ℤ} (hl : IsPosCF l) (hodd : Odd l.length)
    (hlen : 3 ≤ l.length) :
    (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) =
      ((qUnit ^ min 0 (l.head (isPosCF_ne_nil hl)) * tUnit ^ (l.length / 2) : LambdaRingˣ) :
        LambdaRing) •
        !![qElem * laurentToLambda (Polynomial.toLaurent (posCFNumFlat l)),
           laurentToLambda (Polynomial.toLaurent (posCFNumFlat l.dropLast));
           qElem * laurentToLambda (Polynomial.toLaurent (posCFDenFlat l)),
           laurentToLambda (Polynomial.toLaurent (posCFDenFlat l.dropLast))] := by
  have hm := congrArg (Matrix.map · laurentToLambda) (shape_matrix_positive hl hodd hlen)
  rw [← posCFGLProd_coe_eq_map] at hm
  rw [hm]
  have ht : laurentToLambda tLaurent = (tUnit : LambdaRing) := by rw [← tElem_def, ← val_tUnit]
  have hq : laurentToLambda (T 1) = qElem := by rw [qElem_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_pow, ht, laurentToLambda_T, Units.val_mul,
      Units.val_pow_eq_pow_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hq]

/-! ### 2. Specialization at `q = 1` and Cassini Determinant Identities -/

private lemma continuant_append_dropLast (p : List ℤ) (c : ℤ) (hp : p ≠ []) :
    GenContFract.continuant (p ++ [c]) =
      c * GenContFract.continuant p + GenContFract.continuant p.dropLast := by
  rcases p.eq_nil_or_concat with hnil | ⟨q, z, hqz⟩
  · exact absurd hnil hp
  · rw [hqz, List.concat_eq_append, dropLast_append_singleton_eq, List.append_assoc,
      List.singleton_append, GenContFract.continuant_concat_two]
    ring

/-- At `q = 1`, `posCFNumSharp l` and `posCFDenSharp l` evaluate to the continuants
`continuant l` and `continuant l.tail > 0`. -/
theorem posCF_sharp_eval_one {l : List ℤ} (hl : IsPosCF l) :
    (posCFNumSharp l).eval 1 = GenContFract.continuant l ∧
      (posCFDenSharp l).eval 1 = GenContFract.continuant l.tail ∧
      0 < (posCFDenSharp l).eval 1 := by
  have htail_pos : 0 < GenContFract.continuant l.tail :=
    GenContFract.continuant_pos (isPosCF_tail hl)
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · by_cases ha₁ : 0 ≤ a₁
      · have ha1 : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg ha₁
        simp [posCFNumSharp_singleton_nonneg ha₁, posCFDenSharp_singleton_nonneg ha₁, ha1]
      · have hlt : a₁ < 0 := by omega
        have hk : ((-a₁).toNat : ℤ) = -a₁ := Int.toNat_of_nonneg (by omega)
        simp [posCFNumSharp_singleton_neg hlt, posCFDenSharp_singleton_neg hlt, hk]
    · have hc_ev : ∀ (p : List ℤ), IsPosCF p → Even p.length →
          (posCFNumSharp p).eval 1 = GenContFract.continuant p ∧
            (posCFDenSharp p).eval 1 = GenContFract.continuant p.tail ∧
            (posCFNumSharp p.dropLast).eval 1 = GenContFract.continuant p.dropLast ∧
            (posCFDenSharp p.dropLast).eval 1 = GenContFract.continuant p.tail.dropLast := by
        intro p hp hev
        have hmap := congrArg (Matrix.map · evalOneLaurent) (prop_de_mgo hp hev)
        rw [posCFLaurProd_map_evalOneLaurent] at hmap
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmap
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmap
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hmap
        have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hmap
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow,
          evalOneLaurent_T, evalOneLaurent_tLaurent, one_pow, mul_one, one_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          evalOneLaurent_toLaurent] at h00 h10 h01 h11
        rcases p with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd rfl (isPosCF_ne_nil hp)
        · simp at hev
        · rcases (y :: ys).eq_nil_or_concat with hnil | ⟨q, z, hqz⟩
          · exact absurd hnil (List.cons_ne_nil y ys)
          · have hq0 : (x :: y :: ys).dropLast = x :: q := by
              rw [hqz, List.concat_eq_append,
                List.dropLast_cons_of_ne_nil (by simp), dropLast_append_singleton_eq]
            have hq1 : (x :: y :: ys).tail = y :: ys := rfl
            have hq2 : (x :: y :: ys).tail.dropLast = q := by
              rw [hq1, hqz, List.concat_eq_append, dropLast_append_singleton_eq]
            have hq3 : x :: y :: ys = (x :: q) ++ [z] := by
              rw [hqz, List.concat_eq_append, List.cons_append]
            have hqz' : y :: ys = q ++ [z] := by rw [hqz, List.concat_eq_append]
            rw [hqz'] at h00 h10
            rw [GenContFract.continuantMatrix_zero_zero] at h00
            rw [GenContFract.continuantMatrix_one_zero] at h10
            rw [hq3, GenContFract.continuantMatrix_zero_one] at h01
            rw [hq3, GenContFract.continuantMatrix_one_one] at h11
            rw [← hqz'] at h00 h10
            rw [← hq3] at h01 h11
            rw [hq0] at h01 h11
            rw [hq2, hq0, hq1]
            exact ⟨h00.symm, h10.symm, h01.symm, h11.symm⟩
      rcases Nat.even_or_odd (a₁ :: a₂ :: tl).length with hev | ho
      · obtain ⟨hu, hv, _⟩ := hc_ev (a₁ :: a₂ :: tl) hl hev
        exact ⟨hu, hv, by rw [hv]; exact htail_pos⟩
      · obtain ⟨p, c, hp_ev, hpa⟩ := list_odd_split ho
        have hp_len : 2 ≤ p.length := length_ge_two_of_even_of_cons_cons hp_ev hpa
        have hp_pos : IsPosCF p := by
          have hdl := isPosCF_dropLast hl (by simp)
          rwa [hpa, dropLast_append_singleton_eq] at hdl
        rcases p with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · simp at hp_len
        · simp at hp_len
        · have htl : a₂ :: tl = (y :: ys) ++ [c] :=
            (List.cons.inj (by simpa [List.cons_append] using hpa)).2
          have hc_pos : 1 ≤ c := (isPosCF_cons_iff.mp hl) c (by rw [htl]; simp)
          have hc_nat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
          obtain ⟨hu_p, hv_p, hu_dl, hv_dl⟩ := hc_ev (x :: y :: ys) hp_pos hp_ev
          have hU : (posCFNumSharp (a₁ :: a₂ :: tl)).eval 1 =
              GenContFract.continuant (a₁ :: a₂ :: tl) := by
            rw [hpa, posCF_odd_sharp_num hp_ev hp_len, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_mul, Polynomial.eval_X, one_mul, polyQRight_eval_one, hc_nat,
              hu_p, hu_dl, continuant_append_dropLast _ c (isPosCF_ne_nil hp_pos)]
          have hV : (posCFDenSharp (a₁ :: a₂ :: tl)).eval 1 =
              GenContFract.continuant (a₁ :: a₂ :: tl).tail := by
            have htdl : (x :: y :: ys).tail.dropLast = (y :: ys).dropLast := rfl
            have htail_eq : ((x :: y :: ys) ++ [c]).tail = (y :: ys) ++ [c] := rfl
            rw [hpa, posCF_odd_sharp_den hp_ev hp_len, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_mul, Polynomial.eval_X, one_mul, polyQRight_eval_one, hc_nat,
              hv_p, hv_dl, htdl, show (x :: y :: ys).tail = y :: ys by rfl,
              ← continuant_append_dropLast (y :: ys) c (List.cons_ne_nil y ys), ← htail_eq]
          exact ⟨hU, hV, by rw [hV]; exact htail_pos⟩

/-- At `q = 1`, `posCFNumFlat l` and `posCFDenFlat l` evaluate to the continuants
`continuant l` and `continuant l.tail > 0`. -/
theorem posCF_flat_eval_one {l : List ℤ} (hl : IsPosCF l) :
    (posCFNumFlat l).eval 1 = GenContFract.continuant l ∧
      (posCFDenFlat l).eval 1 = GenContFract.continuant l.tail ∧
      0 < (posCFDenFlat l).eval 1 := by
  have htail_pos : 0 < GenContFract.continuant l.tail :=
    GenContFract.continuant_pos (isPosCF_tail hl)
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · by_cases ha₁ : 1 ≤ a₁
      · have hna : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg (by omega)
        simp [posCFNumFlat_singleton_pos ha₁, posCFDenFlat_singleton_pos ha₁,
          polyQLeft_eval_one (by omega : 1 ≤ a₁.toNat), hna]
      · by_cases ha0 : a₁ = 0
        · subst ha0; simp [posCFNumFlat_singleton_zero, posCFDenFlat_singleton_zero]
        · have hlt : a₁ < 0 := by omega
          have hk : ((-a₁).toNat : ℤ) = -a₁ := Int.toNat_of_nonneg (by omega)
          have h1 : 1 ≤ (-a₁).toNat := by omega
          have hq : (polyQRight ((-a₁).toNat - 1)).eval 1 = -a₁ - 1 := by
            rw [polyQRight_eval_one, Nat.cast_sub h1, Nat.cast_one, hk]
          rw [posCFNumFlat_singleton_neg hlt, posCFDenFlat_singleton_neg hlt]
          simp [hq]
    · rcases Nat.even_or_odd (a₁ :: a₂ :: tl).length with hev | ho
      · obtain ⟨hu, hv, _⟩ := posCF_sharp_eval_one hl
        rw [posCF_bbl_num hev (by simp), posCF_bbl_den hev (by simp)]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
          Polynomial.eval_one, sub_self, zero_mul, add_zero, one_mul, hu, hv, true_and]
        exact htail_pos
      · have hlen3 : 3 ≤ (a₁ :: a₂ :: tl).length := by
          rcases ho with ⟨k, hk⟩; simp at hk ⊢; omega
        have hmap := congrArg (Matrix.map · evalOneLaurent) (shape_matrix_positive hl ho hlen3)
        rw [posCFLaurProd_map_evalOneLaurent] at hmap
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmap
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmap
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow,
          evalOneLaurent_T, evalOneLaurent_tLaurent, one_pow, mul_one, one_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          evalOneLaurent_toLaurent, GenContFract.continuantMatrix_zero_zero,
          GenContFract.continuantMatrix_one_zero] at h00 h10
        exact ⟨h00.symm, h10.symm, by rw [← h10]; exact htail_pos⟩

private lemma posCFSharpPairAux_cassini :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]) (k₀ : ℕ),
      (∀ x ∈ rest, 1 ≤ x) → Even rest.length →
      u₂ * v₁ - v₂ * u₁ = X ^ k₀ →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = X ^ (k₀ + (rest.map Int.natAbs).sum)
  | [], _, _, _, _, k₀, _, _, h0 => by rw [posCFSharpPairAux_nil]; exact h0
  | [_], _, _, _, _, _, _, hev, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: rest, u₂, v₂, u₁, v₁, k₀, hpos, hev, h0 => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have hrest_ev : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    set u₃ := X * polyQRight a.toNat * u₂ + u₁
    set v₃ := X * polyQRight a.toNat * v₂ + v₁
    set u₄ := polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * u₂
    set v₄ := polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * v₂
    have hdet : u₄ * v₃ - v₄ * u₃ = X ^ (k₀ + (a.natAbs + b.natAbs)) := by
      have hab : a.toNat + b.toNat = a.natAbs + b.natAbs := by omega
      calc u₄ * v₃ - v₄ * u₃
          = X ^ (a.toNat + b.toNat) * (u₂ * v₃ - v₂ * u₃) := by simp only [u₄, v₄]; ring
        _ = X ^ (a.toNat + b.toNat) * (u₂ * v₁ - v₂ * u₁) := by simp only [u₃, v₃]; ring
        _ = X ^ (a.toNat + b.toNat) * X ^ k₀ := by rw [h0]
        _ = X ^ (k₀ + (a.natAbs + b.natAbs)) := by rw [← pow_add, hab, add_comm]
    have ih := posCFSharpPairAux_cassini rest u₄ v₄ u₃ v₃ (k₀ + (a.natAbs + b.natAbs))
      hrest_pos hrest_ev hdet
    have hsum : k₀ + (a.natAbs + b.natAbs) + (rest.map Int.natAbs).sum =
        k₀ + ((a :: b :: rest).map Int.natAbs).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [posCFSharpPairAux_cons_cons]
    simpa [hsum] using ih

/-- Cassini determinant identity for even-length positive continued fractions:
`U_{2m}^♯ V_{2m-1}^♯ - V_{2m}^♯ U_{2m-1}^♯ = X^{|a₁| + a₂ + ⋯ + a_{2m} - 1}`. -/
theorem posCF_sharp_cassini {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length) :
    posCFNumSharp l * posCFDenSharp l.dropLast -
      posCFDenSharp l * posCFNumSharp l.dropLast = X ^ ((l.map Int.natAbs).sum - 1) := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · simp at heven
  · have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
    have hrest_ev : Even rest.length := by
      rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
    set p₁ := posCFSharpHead a₁
    set u₂ := polyQRight a₂.toNat * p₁.1 + X ^ (a₁.toNat + a₂.toNat - 1)
    set v₂ := polyQRight a₂.toNat * p₁.2
    have h0 : u₂ * p₁.2 - v₂ * p₁.1 = X ^ (a₁.natAbs + a₂.natAbs - 1) := by
      by_cases ha₁ : 0 ≤ a₁
      · have hna₁ : a₁.toNat = a₁.natAbs := by omega
        have hna₂ : a₂.toNat = a₂.natAbs := by omega
        simp only [u₂, v₂, p₁, posCFSharpHead_nonneg ha₁, mul_one, hna₁, hna₂]
        ring
      · have hlt : a₁ < 0 := by omega
        have hk : (-a₁).toNat = a₁.natAbs := by omega
        have hna₁ : a₁.toNat = 0 := by omega
        have hna₂ : a₂.toNat = a₂.natAbs := by omega
        have hexp : a₂.natAbs - 1 + a₁.natAbs = a₁.natAbs + a₂.natAbs - 1 := by omega
        simp only [u₂, v₂, p₁, posCFSharpHead_neg hlt, hk, hna₁, hna₂, zero_add]
        calc (polyQRight a₂.natAbs * -polyQRight a₁.natAbs + X ^ (a₂.natAbs - 1)) *
              X ^ a₁.natAbs - polyQRight a₂.natAbs * X ^ a₁.natAbs * -polyQRight a₁.natAbs
            = X ^ (a₂.natAbs - 1) * X ^ a₁.natAbs := by ring
          _ = X ^ (a₁.natAbs + a₂.natAbs - 1) := by rw [← pow_add, hexp]
    have hcas := posCFSharpPairAux_cassini rest u₂ v₂ p₁.1 p₁.2 (a₁.natAbs + a₂.natAbs - 1)
      hrest_pos hrest_ev h0
    have hprev := posCFSharpPair_prev_eq_dropLast a₁ a₂ rest
    have hexp : a₁.natAbs + a₂.natAbs - 1 + (rest.map Int.natAbs).sum =
        ((a₁ :: a₂ :: rest).map Int.natAbs).sum - 1 := by
      have ha₂_abs : 1 ≤ a₂.natAbs := by omega
      simp only [List.map_cons, List.sum_cons]; omega
    dsimp only at hcas hprev ⊢
    rw [posCFNumSharp_cons_cons, posCFDenSharp_cons_cons, posCFNumSharp_def, posCFDenSharp_def,
      ← hprev]
    rw [hexp] at hcas
    exact hcas

/-- Cross Cassini identity between right and left even-length polynomials:
`U_{2m}^♯ V_{2m}^♭ - V_{2m}^♯ U_{2m}^♭ = (1 - X) X^{|a₁| + a₂ + ⋯ + a_{2m} - 1}`. -/
theorem posCF_bbl_cross_cassini {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length) :
    posCFNumSharp l * posCFDenFlat l - posCFDenSharp l * posCFNumFlat l =
      (1 - X) * X ^ ((l.map Int.natAbs).sum - 1) := by
  have hlen : 2 ≤ l.length := by
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · simp at heven
    · simp
  rw [posCF_bbl_num heven hlen, posCF_bbl_den heven hlen, ← posCF_sharp_cassini hl heven]
  ring

/-- Cross Cassini identity at odd length `2m + 1` (`m ≥ 1`):
`U_{2m+1}^♭ V_{2m}^♯ - V_{2m+1}^♭ U_{2m}^♯ = -X^{|a₁| + a₂ + ⋯ + a_{2m} - 1}`. -/
theorem posCF_flat_odd_sharp_cassini {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length)
    (a : ℤ) :
    posCFNumFlat (l ++ [a]) * posCFDenSharp l -
      posCFDenFlat (l ++ [a]) * posCFNumSharp l = -X ^ ((l.map Int.natAbs).sum - 1) := by
  have hlen : 2 ≤ l.length := by
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · simp at heven
    · simp
  rw [posCF_odd_flat_num heven hlen, posCF_odd_flat_den heven hlen,
    ← posCF_sharp_cassini hl heven]
  ring

/-- Cassini determinant identity for odd-length positive continued fractions (`m ≥ 1`):
`U_{2m+1}^♭ V_{2m}^♭ - V_{2m+1}^♭ U_{2m}^♭ = -(X^{|a₁| + a₂ + ⋯ + a_{2m+1} - 1} t(X))`. -/
theorem posCF_flat_cassini {l : List ℤ} (hl : IsPosCF l) (heven : Even l.length)
    {a : ℤ} (ha : 1 ≤ a) :
    posCFNumFlat (l ++ [a]) * posCFDenFlat l - posCFDenFlat (l ++ [a]) * posCFNumFlat l =
      -(X ^ (((l ++ [a]).map Int.natAbs).sum - 1) * tPoly) := by
  have hlen : 2 ≤ l.length := by
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · simp at heven
    · simp
  have hsum_ge : 1 ≤ (l.map Int.natAbs).sum := by
    rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · simp at heven
    · have hy : 1 ≤ y := (isPosCF_cons_iff.mp hl) y List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]; omega
  rw [posCF_odd_flat_num heven hlen, posCF_odd_flat_den heven hlen,
    posCF_bbl_num heven hlen, posCF_bbl_den heven hlen]
  have hcas := posCF_sharp_cassini hl heven
  have hpoly : X * (1 - X) * polyQLeft a.toNat - X = -(X ^ a.toNat * tPoly) := by
    have hsub : polyQRight (a.toNat - 1) * (X - 1) = X ^ (a.toNat - 1) - 1 := by
      simpa [polyQRight_def, QAnalogue.polyQInt_def] using
        QAnalogue.qInt_mul_sub_one (X : ℤ[X]) (a.toNat - 1)
    have ha1 : 1 ≤ a.toNat := by omega
    have hpow : X * X ^ (a.toNat - 1) = (X : ℤ[X]) ^ a.toNat := by
      rw [← pow_succ', Nat.sub_add_cancel ha1]
    rw [polyQLeft_def, tPoly_def]
    calc X * (1 - X) * (polyQRight (a.toNat - 1) + X ^ a.toNat) - X
        = -X * (polyQRight (a.toNat - 1) * (X - 1)) + X * (1 - X) * X ^ a.toNat - X := by ring
      _ = -X * (X ^ (a.toNat - 1) - 1) + X * (1 - X) * X ^ a.toNat - X := by rw [hsub]
      _ = -(X * X ^ (a.toNat - 1)) + X * (1 - X) * X ^ a.toNat := by ring
      _ = -X ^ a.toNat + X * (1 - X) * X ^ a.toNat := by rw [hpow]
      _ = -(X ^ a.toNat * (X ^ 2 - X + 1)) := by ring
  have hexp : (l.map Int.natAbs).sum - 1 + a.toNat = ((l ++ [a]).map Int.natAbs).sum - 1 := by
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hna : a.toNat = a.natAbs := by omega
    omega
  calc (X * polyQLeft a.toNat * posCFNumSharp l + posCFNumSharp l.dropLast) *
          (X * posCFDenSharp l + (1 - X) * posCFDenSharp l.dropLast) -
        (X * polyQLeft a.toNat * posCFDenSharp l + posCFDenSharp l.dropLast) *
          (X * posCFNumSharp l + (1 - X) * posCFNumSharp l.dropLast)
      = (X * (1 - X) * polyQLeft a.toNat - X) *
          (posCFNumSharp l * posCFDenSharp l.dropLast -
            posCFDenSharp l * posCFNumSharp l.dropLast) := by ring
    _ = -(X ^ a.toNat * tPoly) * X ^ ((l.map Int.natAbs).sum - 1) := by rw [hpoly, hcas]
    _ = -(X ^ ((l.map Int.natAbs).sum - 1) * X ^ a.toNat * tPoly) := by ring
    _ = -(X ^ (((l ++ [a]).map Int.natAbs).sum - 1) * tPoly) := by rw [← pow_add, hexp]

end Papers.arxiv_2503_02122
