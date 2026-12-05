module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.LLPYDecoderAlgebra

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Soundness and Unique-Decoding Specification for `llpyDualDecode` (Section 5)

This module proves the end-to-end soundness and exact unique-decoding correctness of
`llpyDualDecode` on `dualBitCode n` up to fractional block-Hamming radius `13 / 25` (`> 1 / 2`).

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpyDualDecode_spec`: if some `c ∈ dualBitCode n` lies within
  radius `13 / 25`, `llpyDualDecode n e` outputs a codeword in `dualBitCode n` within radius
  `13 / 25`.
* `Papers.arxiv_2504_19470.LLPY.llpyDualDecode_eq_of_unique`: exact unique recovery of `c`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Polynomial Finset
open scoped BigOperators

private theorem length_matSlice_eq {M : List Bool} {R C t r c : ℕ}
    (hM : M.length = R * C * t) (hr : r < R) (hc : c < C) :
    (matSlice M C t r c).length = t := by
  simp only [matSlice_eq]
  rw [List.length_take, List.length_drop, hM]
  have hrc : (r * C + c) + 1 ≤ R * C := by
    calc r * C + c + 1 ≤ r * C + C := Nat.add_le_add_left hc _
      _ = (r + 1) * C := by ring
      _ ≤ R * C := Nat.mul_le_mul_right C hr
  have hmul : (r * C + c) * t + t ≤ R * C * t := by
    rw [← add_one_mul]; exact Nat.mul_le_mul_right t hrc
  exact min_eq_left (Nat.le_sub_of_add_le' hmul)

private theorem coeff_poly_fin_sum {F : Type*} [Semiring F] {D : ℕ}
    (u : Fin D → F) (k : ℕ) :
    (∑ j : Fin D, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).coeff k =
      if hk : k < D then u ⟨k, hk⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin D)]
    · simp
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun h => hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk, Finset.sum_eq_zero]
    intro j _; simp [show k ≠ (j : ℕ) by omega]

private theorem poly_fin_sum_mem_degreeLT {F : Type*} [Semiring F] {D : ℕ} (u : Fin D → F) :
    (∑ k : Fin D, Polynomial.C (u k) * Polynomial.X ^ (k : ℕ)) ∈ Polynomial.degreeLT F D := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro k hk; rw [coeff_poly_fin_sum, dite_eq_right (by omega)]

private theorem llpyInterpSol_spec {n : ℕ} (hn : 1 ≤ n) (e : List Bool) :
    let g := FoldedRS.unscaleDual (injective_llpyGen_pow n)
      ((bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) e))
    let sol := llpyInterpSol n (llpyUnscaleWord n e)
    ∃ (A₀ A_0 A_1 : (llpyField n)[X]),
      A₀ ∈ Polynomial.degreeLT (llpyField n) (llpyIntD0 n) ∧
      A_0 ∈ Polynomial.degreeLT (llpyField n) (llpyIntD1 n) ∧
      A_1 ∈ Polynomial.degreeLT (llpyField n) (llpyIntD1 n) ∧
      (A₀ ≠ 0 ∨ A_0 ≠ 0 ∨ A_1 ≠ 0) ∧
      sol.length = llpyIntCols n * 1 * llpyT n ∧
      (∀ k : Fin (llpyIntD0 n), fieldOfBits n (matSlice sol 1 (llpyT n) k.1 0) = A₀.coeff k.1) ∧
      (∀ k : Fin (llpyIntD1 n),
        fieldOfBits n (matSlice sol 1 (llpyT n) (llpyIntD0 n + k.1) 0) = A_0.coeff k.1) ∧
      (∀ k : Fin (llpyIntD1 n),
        fieldOfBits n (matSlice sol 1 (llpyT n) (llpyIntD0 n + llpyIntD1 n + k.1) 0) =
          A_1.coeff k.1) ∧
      (∀ (i : Fin n) (j : Fin (llpyM n - 1)),
        A₀.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) +
          A_0.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) *
            g i ⟨j.1, by have := j.2; omega⟩ +
          A_1.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) *
            g i ⟨j.1 + 1, by have := j.2; omega⟩ = 0) := by
  intro g sol
  have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hp_len : (llpyIrredBits n).length = llpyT n := length_llpyIrredBits n
  have hm := llpyM_ge n
  set gFlat := llpyUnscaleWord n e
  let y_e := (bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) e)
  have hgFlat_spec : ∀ (i : Fin n) (j : Fin (llpyM n)),
      fieldOfBits n (matSlice gFlat (llpyM n) (llpyT n) i.1 j.1) = g i j := fun i j => by
    have hcell_len : ∀ i' < n, ∀ j' < llpyM n,
        (gf2FieldMul (llpyIrredBits n) (llpyDualUnscaleBits n (i' * llpyM n + j'))
          (llpyDualToPowerBits n (matSlice e (llpyM n) (llpyT n) i' j'))).length = llpyT n :=
      fun _ _ _ _ => by rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
    have hms := matSlice_matBuild hcell_len i.2 j.2
    change fieldOfBits n (matSlice (matBuild n (llpyM n) _) (llpyM n) (llpyT n) i.1 j.1) = _
    rw [hms, fieldOfBits_gf2FieldMul, fieldOfBits_llpyDualUnscaleBits n i j]
    have hdual : ∀ a : Fin (llpyT n),
        bitToZ2 ((matSlice e (llpyM n) (llpyT n) i.1 j.1).getD a.1 false) =
          (llpyDualBasis n).repr (y_e i j) a := fun a => by
      have hrepr := congrFun ((bitExpand n (llpyDualBasis n)).apply_symm_apply
        (vecOfBits (llpyWordBits n) e)) (wordBitEquiv n (i, j, a))
      rw [bitExpand_apply, vecOfBits_apply] at hrepr
      rw [hrepr, matSlice_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take, ite_eq_left a.2, List.getElem?_drop]
      congr 3; rw [wordBitEquiv_val]
    rw [llpyDualToPowerBits_spec n hdual]
    have hsym := FoldedRS.unscaleDual_symm_apply (injective_llpyGen_pow n) g i j
    rw [show (FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm g = y_e from
      (FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm_apply_apply y_e] at hsym
    rw [hsym, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  -- Step 2 correctness: `sol` decodes to a nonzero interpolation tuple `(A₀, A_0, A_1)`.
  let R := llpyIntRows n
  let C := llpyIntCols n
  let D₀ := llpyIntD0 n
  let D₁ := llpyIntD1 n
  have hC_def : C = D₀ + 2 * D₁ := rfl
  have hM_int_len : (llpyInterpMat n gFlat).length = R * C * llpyT n := by
    refine length_matBuild fun _ _ col _ => ?_
    split_ifs
    · exact length_llpyGenPowBits _ _
    · rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
    · rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
  have hspec_int := bitsRref_spec_llpyField n R C C le_rfl (llpyInterpMat n gFlat) hM_int_len
  set matInt : Fin R → Fin C → llpyField n :=
    fun r col => fieldOfBits n (matSlice (llpyInterpMat n gFlat) C (llpyT n) r.1 col.1)
  set stInt := matRref matInt C le_rfl
  have hinvInt := matRref_inv matInt le_rfl
  set resInt := bitsRref (llpyIrredBits n) R C C (llpyInterpMat n gFlat)
  have hresInt_nd : resInt.2.Nodup := by
    rw [hspec_int.2.1]
    simpa [List.map_map, Function.comp_def] using hinvInt.pivots_col_nodup.map Fin.val_injective
  have hresInt_len : resInt.2.length ≤ R := by
    rw [hspec_int.2.1, List.length_map, hinvInt.pivots_len]; exact hinvInt.nextRow_le
  have hex_free_int : ∃ c ∈ List.range C, !(findPos resInt.2 c).isSome = true := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range C) ⊆ resInt.2.toFinset := by
      intro c hc
      have h1 := hall c (List.mem_range.mpr (Finset.mem_range.mp hc))
      cases hf : findPos resInt.2 c with
      | none => simp [hf] at h1
      | some r =>
        obtain ⟨hr, rfl⟩ := (findPos_eq_some_iff hresInt_nd).mp hf
        exact List.mem_toFinset.mpr (List.getElem_mem hr)
    have hcard : C ≤ resInt.2.length :=
      (Finset.card_range C ▸ Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    have hRC := llpyIntRows_lt_llpyIntCols hn
    omega
  obtain ⟨cStar_val, hcStar_find⟩ : ∃ c0,
      (List.range C).find? (fun c => !(findPos resInt.2 c).isSome) = some c0 := by
    cases hf : (List.range C).find? (fun c => !(findPos resInt.2 c).isSome) with
    | some c0 => exact ⟨c0, rfl⟩
    | none =>
      obtain ⟨c, hc1, hc2⟩ := hex_free_int
      exact absurd hc2 (List.find?_eq_none.mp hf c hc1)
  have hcStar_lt : cStar_val < C := List.mem_range.mp (List.mem_of_find?_eq_some hcStar_find)
  have hcStar_free : (⟨cStar_val, hcStar_lt⟩ : Fin C) ∉ stInt.pivots.map Prod.snd := by
    have hp := List.find?_some hcStar_find
    cases hfp : findPos resInt.2 cStar_val with
    | some _ => simp [hfp] at hp
    | none =>
      have hnot := (findPos_eq_none_iff resInt.2 cStar_val).mp hfp
      intro hm
      rw [hspec_int.2.1] at hnot
      obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hm
      exact hnot (List.mem_map.mpr ⟨p, hp_mem, congrArg Fin.val hp_eq⟩)
  -- Check that `sol` matches `rrefFreeVec stInt ⟨cStar_val, hcStar_lt⟩`!
  have hsol_cell_len : ∀ c < C,
      ((if c = cStar_val then gf2One (llpyT n)
        else match findPos resInt.2 c with
        | some r => matSlice resInt.1 C (llpyT n) r cStar_val
        | none => gf2Zero (llpyT n)) : List Bool).length = llpyT n := fun c _ => by
    split_ifs
    · simp [gf2One_eq]; omega
    · cases hfp : findPos resInt.2 c with
      | none => simp [gf2Zero_eq]
      | some r =>
        obtain ⟨hr, _⟩ := (findPos_eq_some_iff hresInt_nd).mp hfp
        exact length_matSlice_eq hspec_int.1 (lt_of_lt_of_le hr hresInt_len) hcStar_lt
  have hsol_mb : sol = matBuild C 1 (fun c _ =>
      if c = cStar_val then gf2One (llpyT n)
      else match findPos resInt.2 c with
      | some r => matSlice resInt.1 C (llpyT n) r cStar_val
      | none => gf2Zero (llpyT n)) := by
    simp only [sol, llpyInterpSol_eq, matBuild_eq]
    change (List.range C).flatMap (fun c =>
      if c = ((List.range C).find? fun c => !(findPos resInt.2 c).isSome).getD 0 then
        gf2One (llpyT n)
      else match findPos resInt.2 c with
      | some r => matSlice resInt.1 C (llpyT n) r
          (((List.range C).find? fun c => !(findPos resInt.2 c).isSome).getD 0)
      | none => gf2Zero (llpyT n)) = _
    rw [hcStar_find, Option.getD_some]
    simp [List.range_one]
  have hsol_len : sol.length = C * 1 * llpyT n := by
    rw [hsol_mb]; exact length_matBuild fun c hc _ _ => hsol_cell_len c hc
  have hsol_slice : ∀ col : Fin C,
      fieldOfBits n (matSlice sol 1 (llpyT n) col.1 0) =
        rrefFreeVec stInt ⟨cStar_val, hcStar_lt⟩ col := by
    intro col
    rw [hsol_mb, matSlice_matBuild (fun c hc _ _ => hsol_cell_len c hc) col.2 (by omega)]
    simp only [rrefFreeVec_apply]
    by_cases hcc : col = ⟨cStar_val, hcStar_lt⟩
    · have hcv : col.1 = cStar_val := congrArg Fin.val hcc
      rw [ite_eq_left hcv, ite_eq_left hcc, fieldOfBits_gf2One]
    · have hcv : col.1 ≠ cStar_val := fun h => hcc (Fin.ext h)
      rw [ite_eq_right hcv, ite_eq_right hcc]
      cases hfp : findPos resInt.2 col.1 with
      | none =>
        have hnot := (findPos_eq_none_iff resInt.2 col.1).mp hfp
        have hfree : col ∉ stInt.pivots.map Prod.snd := by
          intro hm; obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hm
          rw [hspec_int.2.1] at hnot
          exact hnot (List.mem_map.mpr ⟨p, hp_mem, congrArg Fin.val hp_eq⟩)
        rw [pivotRowOfCol_none_iff.mpr hfree, fieldOfBits_gf2Zero]
      | some r =>
        obtain ⟨hr, hr_eq⟩ := (findPos_eq_some_iff hresInt_nd).mp hfp
        have hrR : r < R := lt_of_lt_of_le hr hresInt_len
        have hr_st : r < stInt.pivots.length := by
          rw [hspec_int.2.1, List.length_map] at hr; exact hr
        have hmem_st : stInt.pivots[r]'hr_st ∈ stInt.pivots := List.getElem_mem hr_st
        have hrow_st : (stInt.pivots[r]'hr_st).1 = ⟨r, hrR⟩ := Fin.ext (hinvInt.pivots_row r hr_st)
        have hcol_st : (stInt.pivots[r]'hr_st).2 = col := by
          have : (stInt.pivots.map fun p => (p.2 : ℕ))[r]'(by simpa using hr_st) = col.1 := by
            simpa [hspec_int.2.1] using hr_eq
          simp only [List.getElem_map] at this
          exact Fin.ext this
        have hpr := pivotRowOfCol_eq_some_of_mem hinvInt
          (show (⟨r, hrR⟩, col) ∈ stInt.pivots by rw [← hrow_st, ← hcol_st]; exact hmem_st)
        rw [hpr, hspec_int.2.2 ⟨r, hrR⟩ ⟨cStar_val, hcStar_lt⟩]
        have hchar : CharP (llpyField n) 2 :=
          charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2
        dsimp only
        rw [CharTwo.neg_eq]
  -- Define polynomials `A₀, A_0, A_1` from `sol`!
  let vInt : Fin C → llpyField n := rrefFreeVec stInt ⟨cStar_val, hcStar_lt⟩
  let A₀ : (llpyField n)[X] :=
    ∑ k : Fin D₀, Polynomial.C (vInt ⟨k.1, by omega⟩) * Polynomial.X ^ (k : ℕ)
  let A_0 : (llpyField n)[X] :=
    ∑ k : Fin D₁, Polynomial.C (vInt ⟨D₀ + k.1, by omega⟩) * Polynomial.X ^ (k : ℕ)
  let A_1 : (llpyField n)[X] :=
    ∑ k : Fin D₁,
      Polynomial.C (vInt ⟨D₀ + D₁ + k.1, by omega⟩) * Polynomial.X ^ (k : ℕ)
  have hA_ne : A₀ ≠ 0 ∨ A_0 ≠ 0 ∨ A_1 ≠ 0 := by
    have hv1 : vInt ⟨cStar_val, hcStar_lt⟩ = 1 := rrefFreeVec_self stInt ⟨cStar_val, hcStar_lt⟩
    by_cases h1 : cStar_val < D₀
    · left; intro h0
      have := congrArg (fun P : (llpyField n)[X] => P.coeff cStar_val) h0
      rw [coeff_poly_fin_sum, dite_eq_left h1, Polynomial.coeff_zero] at this
      exact one_ne_zero (hv1.symm.trans this)
    · by_cases h2 : cStar_val < D₀ + D₁
      · right; left; intro h0
        have := congrArg (fun P : (llpyField n)[X] => P.coeff (cStar_val - D₀)) h0
        rw [coeff_poly_fin_sum, dite_eq_left (by omega), Polynomial.coeff_zero] at this
        have hidx : (⟨D₀ + (cStar_val - D₀), by omega⟩ : Fin C) =
            ⟨cStar_val, hcStar_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hv1] at this
        exact one_ne_zero this
      · right; right; intro h0
        have := congrArg (fun P : (llpyField n)[X] => P.coeff (cStar_val - (D₀ + D₁))) h0
        rw [coeff_poly_fin_sum, dite_eq_left (by omega), Polynomial.coeff_zero] at this
        have hidx : (⟨D₀ + D₁ + (cStar_val - (D₀ + D₁)), by omega⟩ : Fin C) =
            ⟨cStar_val, hcStar_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, hv1] at this
        exact one_ne_zero this
  -- Interpolation equations `hΦ` follow from `rrefFreeVec_mem_ker`!
  have hΦ : ∀ (i : Fin n) (j : Fin (llpyM n - 1)),
      A₀.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) +
        A_0.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) *
          g i ⟨j.1, by have := j.2; omega⟩ +
        A_1.eval ((llpyGen n) ^ ((i : ℕ) * llpyM n + (j : ℕ))) *
          g i ⟨j.1 + 1, by have := j.2; omega⟩ = 0 := by
    intro i j
    let row : Fin R := ⟨i.1 * (llpyM n - 1) + j.1, by
      simp only [R, llpyIntRows_eq]; have := i.2; have := j.2; nlinarith⟩
    have hker := rrefFreeVec_mem_ker matInt le_rfl hcStar_lt hcStar_free row
    have hdiv : row.1 / (llpyM n - 1) = i.1 := by
      dsimp only [row]; rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt j.2, zero_add]
    have hmod : row.1 % (llpyM n - 1) = j.1 := by
      dsimp only [row]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hmatInt_entry : ∀ col : Fin C,
        matInt row col =
          if col.1 < D₀ then (llpyGen n) ^ ((i.1 * llpyM n + j.1) * col.1)
          else if col.1 < D₀ + D₁ then
            (llpyGen n) ^ ((i.1 * llpyM n + j.1) * (col.1 - D₀)) *
              g i ⟨j.1, by have := j.2; omega⟩
          else
            (llpyGen n) ^ ((i.1 * llpyM n + j.1) * (col.1 - (D₀ + D₁))) *
              g i ⟨j.1 + 1, by have := j.2; omega⟩ := fun col => by
      dsimp only [matInt]
      have hcell : ∀ r' < R, ∀ c' < C,
          (if c' < D₀ then
            llpyGenPowBits n ((r' / (llpyM n - 1) * llpyM n + r' % (llpyM n - 1)) * c')
           else if c' < D₀ + D₁ then
             gf2FieldMul (llpyIrredBits n)
               (llpyGenPowBits n ((r' / (llpyM n - 1) * llpyM n + r' % (llpyM n - 1)) * (c' - D₀)))
               (matSlice gFlat (llpyM n) (llpyT n) (r' / (llpyM n - 1)) (r' % (llpyM n - 1)))
           else
             gf2FieldMul (llpyIrredBits n)
               (llpyGenPowBits n
                 ((r' / (llpyM n - 1) * llpyM n + r' % (llpyM n - 1)) * (c' - (D₀ + D₁))))
               (matSlice gFlat (llpyM n) (llpyT n) (r' / (llpyM n - 1))
                 (r' % (llpyM n - 1) + 1))).length =
            llpyT n := fun _ _ _ _ => by
        split_ifs
        · exact length_llpyGenPowBits _ _
        · rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
        · rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
      have hms := matSlice_matBuild hcell row.2 col.2
      change fieldOfBits n (matSlice (matBuild R C _) C (llpyT n) row.1 col.1) = _
      rw [hms, hdiv, hmod]
      split_ifs
      · exact fieldOfBits_llpyGenPowBits _ _
      · rw [fieldOfBits_gf2FieldMul, fieldOfBits_llpyGenPowBits,
          hgFlat_spec i ⟨j.1, by have := j.2; omega⟩]
      · rw [fieldOfBits_gf2FieldMul, fieldOfBits_llpyGenPowBits,
          hgFlat_spec i ⟨j.1 + 1, by have := j.2; omega⟩]
    rw [← hker]
    -- Split `∑ col : Fin C` into `[0, D₀)`, `[D₀, D₀ + D₁)`, `[D₀ + D₁, D₀ + 2 D₁)`!
    have hsplit : ∑ col : Fin C, matInt row col * vInt col =
        (∑ k : Fin D₀, matInt row ⟨k.1, by omega⟩ * vInt ⟨k.1, by omega⟩) +
        (∑ k : Fin D₁, matInt row ⟨D₀ + k.1, by omega⟩ * vInt ⟨D₀ + k.1, by omega⟩) +
        (∑ k : Fin D₁, matInt row ⟨D₀ + D₁ + k.1, by omega⟩ * vInt ⟨D₀ + D₁ + k.1, by omega⟩) := by
      have h1 : ∀ (a b : ℕ) (f : Fin (a + b) → llpyField n),
          ∑ x : Fin (a + b), f x =
            (∑ x : Fin a, f ⟨x.1, by omega⟩) + ∑ x : Fin b, f ⟨a + x.1, by omega⟩ :=
        fun a b f => Fin.sum_univ_add f
      have hC_eq : C = (D₀ + D₁) + D₁ := by omega
      let f' : Fin ((D₀ + D₁) + D₁) → llpyField n :=
        fun x => matInt row ⟨x.1, by omega⟩ * vInt ⟨x.1, by omega⟩
      have heq0 : ∑ col : Fin C, matInt row col * vInt col = ∑ x : Fin ((D₀ + D₁) + D₁), f' x :=
        Finset.sum_equiv (finCongr hC_eq) (by simp) fun col _ => rfl
      rw [heq0, h1 (D₀ + D₁) D₁ f', h1 D₀ D₁ (fun x => f' ⟨x.1, by omega⟩)]
    rw [hsplit]
    have hev_sum : ∀ {D : ℕ} (u : Fin D → llpyField n) (x : llpyField n),
        (∑ k : Fin D, Polynomial.C (u k) * Polynomial.X ^ (k : ℕ)).eval x =
          ∑ k : Fin D, u k * x ^ (k : ℕ) := fun u x => by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    dsimp only [A₀, A_0, A_1]
    rw [hev_sum, hev_sum, hev_sum, Finset.sum_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmatInt_entry, ite_eq_left k.2, pow_mul, mul_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmatInt_entry]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, pow_mul]
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmatInt_entry]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, pow_mul]
      ring
  refine ⟨A₀, A_0, A_1, poly_fin_sum_mem_degreeLT _, poly_fin_sum_mem_degreeLT _,
    poly_fin_sum_mem_degreeLT _, hA_ne, hsol_len, ?_, ?_, ?_, hΦ⟩
  · intro k
    rw [hsol_slice ⟨k.1, by omega⟩, coeff_poly_fin_sum, dite_eq_left k.2]
  · intro k
    rw [hsol_slice ⟨D₀ + k.1, by omega⟩, coeff_poly_fin_sum, dite_eq_left k.2]
  · intro k
    rw [hsol_slice ⟨D₀ + D₁ + k.1, by omega⟩, coeff_poly_fin_sum, dite_eq_left k.2]

/-- **Main soundness theorem for `llpyDualDecode`**: for `n ≥ 1` and any `e` of length
`llpyWordBits n`, if there exists `c ∈ dualBitCode n` with block-Hamming distance `< 13 n / 25`
from `e`, then `llpyDualDecode n e` has length `llpyWordBits n`, decodes to a codeword
`c' ∈ dualBitCode n`, and has block-Hamming distance `< 13 n / 25` from `e`. -/
theorem llpyDualDecode_spec {n : ℕ} (hn : 1 ≤ n) {e : List Bool} (he : e.length = llpyWordBits n)
    (hex : ∃ c ∈ dualBitCode n, 25 * llpyBlockDist n (bitsOfVec c) e < 13 * n) :
    (llpyDualDecode n e).length = llpyWordBits n ∧
    vecOfBits (llpyWordBits n) (llpyDualDecode n e) ∈ dualBitCode n ∧
    25 * llpyBlockDist n (llpyDualDecode n e) e < 13 * n := by
  obtain ⟨c, hc_mem, hc_dist⟩ := hex
  have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hp_len : (llpyIrredBits n).length = llpyT n := length_llpyIrredBits n
  have hKb := llpyK_bounds hn
  have hK_le : llpyK n ≤ llpyM n * n := hKb.2.1.le
  set gFlat := llpyUnscaleWord n e
  set sol := llpyInterpSol n gFlat
  set fh := llpyRecAffine n sol
  let y_e := (bitExpand n (llpyDualBasis n)).symm (vecOfBits (llpyWordBits n) e)
  let g := FoldedRS.unscaleDual (injective_llpyGen_pow n) y_e
  let C := llpyIntCols n
  let D₀ := llpyIntD0 n
  let D₁ := llpyIntD1 n
  have hC_def : C = D₀ + 2 * D₁ := rfl
  obtain ⟨A₀, A_0, A_1, hA₀_deg, hA0_deg, hA1_deg, hA_ne, hsol_len, hsol0, hsol1, hsol2, hΦ⟩ :=
    llpyInterpSol_spec hn e
  -- Now extract the witness polynomial `f_c ∈ degreeLT (llpyDualK n)` for `c ∈ dualBitCode n`!
  obtain ⟨y_c, hy_c_mem, hy_c_eq⟩ := mem_dualBitCode.mp hc_mem
  have hy_c_frs := (FoldedRS.mem_frsDualCode_iff (injective_llpyGen_pow n) hK_le y_c).mp hy_c_mem
  obtain ⟨f_c, hf_c_deg, hf_c_enc⟩ := InformationTheory.mem_frsCode.mp hy_c_frs
  have hdist_f : 25 * hammingDist (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f_c) g <
      13 * n := by
    have hhd := llpyBlockDist_eq_hammingDist (length_bitsOfVec c) he
    rw [vecOfBits_bitsOfVec] at hhd
    have hyc : (bitExpand n (llpyDualBasis n)).symm c = y_c := by
      rw [← hy_c_eq]; exact (bitExpand n (llpyDualBasis n)).symm_apply_apply y_c
    rw [hyc, ← FoldedRS.hammingDist_unscaleDual (injective_llpyGen_pow n)] at hhd
    have henc_eq : InformationTheory.frsEncode (llpyGen n) (llpyM n) n f_c =
        FoldedRS.unscaleDual (injective_llpyGen_pow n) y_c := by
      ext i j; rw [InformationTheory.frsEncode_apply]; exact hf_c_enc i j
    rw [henc_eq, ← hhd]
    exact hc_dist
  have hrec_eq := k2_interp_vanishes hn g A₀ A_0 A_1 hA₀_deg hA0_deg hA1_deg hΦ
    hf_c_deg hdist_f
  have hA01_ne : A_0 ≠ 0 ∨ A_1 ≠ 0 := by
    rcases hA_ne with h0 | h | h
    · by_contra hboth; push Not at hboth
      rw [hboth.1, hboth.2, zero_mul, zero_mul, add_zero] at hrec_eq
      exact h0 hrec_eq.symm
    · exact Or.inl h
    · exact Or.inr h
  -- Step 3 correctness: `f_c` is a solution to the `D₀ × (K + 1)` linear system `llpyRecMat n sol`!
  let K := llpyDualK n
  have hrec_cell_len : ∀ r' < D₀, ∀ c' < K + 1,
      (if c' < K then
        if c' ≤ r' ∧ r' - c' < D₁ then
          gf2Add (matSlice sol 1 (llpyT n) (D₀ + (r' - c')) 0)
            (gf2FieldMul (llpyIrredBits n) (matSlice sol 1 (llpyT n) (D₀ + D₁ + (r' - c')) 0)
              (llpyGenPowBits n c'))
        else gf2Zero (llpyT n)
      else matSlice sol 1 (llpyT n) r' 0).length = llpyT n := fun r' hr' c' _ => by
    split_ifs with h1 h2
    · rw [length_gf2Add]
      exact length_matSlice_eq hsol_len (by omega : D₀ + (r' - c') < C) (by omega)
    · simp [gf2Zero_eq]
    · exact length_matSlice_eq hsol_len (by omega : r' < C) (by omega)
  have hrec_eq_mb : llpyRecMat n sol = matBuild D₀ (K + 1) (fun r' c' =>
      if c' < K then
        if c' ≤ r' ∧ r' - c' < D₁ then
          gf2Add (matSlice sol 1 (llpyT n) (D₀ + (r' - c')) 0)
            (gf2FieldMul (llpyIrredBits n) (matSlice sol 1 (llpyT n) (D₀ + D₁ + (r' - c')) 0)
              (llpyGenPowBits n c'))
        else gf2Zero (llpyT n)
      else matSlice sol 1 (llpyT n) r' 0) := rfl
  have hM_rec_len : (llpyRecMat n sol).length = D₀ * (K + 1) * llpyT n :=
    length_matBuild hrec_cell_len
  have hspec_rec := bitsRref_spec_llpyField n D₀ (K + 1) K (Nat.le_succ K)
    (llpyRecMat n sol) hM_rec_len
  set matRec : Fin D₀ → Fin (K + 1) → llpyField n :=
    fun r col => fieldOfBits n (matSlice (llpyRecMat n sol) (K + 1) (llpyT n) r.1 col.1)
  let B : Fin D₀ → Fin K → llpyField n := fun r c => matRec r c.castSucc
  let rhs : Fin D₀ → llpyField n := fun r => A₀.coeff r.1
  have hmatRec_eq : matRec = fun r => Fin.snoc (B r) (-rhs r) := by
    have hchar : CharP (llpyField n) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2
    ext r col
    refine Fin.lastCases ?_ (fun c => by simp [B]) col
    simp only [Fin.snoc_last, CharTwo.neg_eq, rhs, matRec]
    rw [hrec_eq_mb, matSlice_matBuild hrec_cell_len r.2 (Fin.last K).2, Fin.val_last,
      ite_eq_right (by omega), hsol0 r]
  have hB_entry : ∀ (r : Fin D₀) (c : Fin K),
      B r c = if c.1 ≤ r.1 ∧ r.1 - c.1 < D₁ then
          A_0.coeff (r.1 - c.1) + A_1.coeff (r.1 - c.1) * (llpyGen n) ^ c.1
        else 0 := fun r c => by
    dsimp only [B, matRec]
    rw [hrec_eq_mb, matSlice_matBuild hrec_cell_len r.2 c.castSucc.2, Fin.val_castSucc,
      ite_eq_left c.2]
    by_cases hrc : c.1 ≤ r.1 ∧ r.1 - c.1 < D₁
    · rw [ite_eq_left hrc, ite_eq_left hrc]
      have hl1 : (matSlice sol 1 (llpyT n) (D₀ + (r.1 - c.1)) 0).length = llpyT n :=
        length_matSlice_eq hsol_len (by omega : D₀ + (r.1 - c.1) < C) (by omega)
      have hl2 : (gf2FieldMul (llpyIrredBits n) (matSlice sol 1 (llpyT n) (D₀ + D₁ + (r.1 - c.1)) 0)
          (llpyGenPowBits n c.1)).length = llpyT n := by
        rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
      rw [fieldOfBits_gf2Add n hl1 hl2, fieldOfBits_gf2FieldMul,
        hsol1 ⟨r.1 - c.1, hrc.2⟩, hsol2 ⟨r.1 - c.1, hrc.2⟩, fieldOfBits_llpyGenPowBits]
    · rw [ite_eq_right hrc, ite_eq_right hrc, fieldOfBits_gf2Zero]
  -- Check that `B *ᵥ v` gives the coefficients of `A_0 * f + A_1 * f(γ X)`!
  have hB_mulVec : ∀ (v : Fin K → llpyField n) (r : Fin D₀),
      ∑ c : Fin K, B r c * v c =
        (A_0 * (∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)) +
          A_1 * (∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)).comp
            (Polynomial.C (llpyGen n) * Polynomial.X)).coeff r.1 := by
    intro v r
    let fv : (llpyField n)[X] := ∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)
    change _ = (A_0 * fv + A_1 * fv.comp (Polynomial.C (llpyGen n) * Polynomial.X)).coeff r.1
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => A_0.coeff p.1 * fv.coeff p.2),
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
        A_1.coeff p.1 * (fv.comp (Polynomial.C (llpyGen n) * Polynomial.X)).coeff p.2)]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a => A_0.coeff a * fv.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a =>
        A_1.coeff a * (fv.comp (Polynomial.C (llpyGen n) * Polynomial.X)).coeff b)]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ d ∈ Finset.range (r.1 + 1),
        A_0.coeff (r.1 - d) * fv.coeff d +
          A_1.coeff (r.1 - d) * (fv.comp (Polynomial.C (llpyGen n) * Polynomial.X)).coeff d =
        if hd : d < K then B r ⟨d, hd⟩ * v ⟨d, hd⟩ else 0 := fun d hd => by
      have hdr : d ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [coeff_comp_C_mul_X, coeff_poly_fin_sum v d]
      by_cases hdK : d < K
      · rw [dite_eq_left hdK, dite_eq_left hdK, hB_entry r ⟨d, hdK⟩]
        by_cases hlt : r.1 - d < D₁
        · rw [ite_eq_left ⟨hdr, hlt⟩]; ring
        · have hc0 : A_0.coeff (r.1 - d) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp hA0_deg).trans_le
              (by exact_mod_cast (by omega : D₁ ≤ r.1 - d)))
          have hc1 : A_1.coeff (r.1 - d) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp hA1_deg).trans_le
              (by exact_mod_cast (by omega : D₁ ≤ r.1 - d)))
          rw [ite_eq_right (fun h => hlt h.2), hc0, hc1]; ring
      · rw [dite_eq_right hdK, dite_eq_right hdK]; ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin K => c.1 ≤ r.1)]
    have hhi : ∑ c ∈ Finset.univ.filter (fun c : Fin K => ¬c.1 ≤ r.1), B r c * v c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hgt : ¬c.1 ≤ r.1 := (Finset.mem_filter.mp hc).2
      rw [hB_entry, ite_eq_right (by omega), zero_mul]
    rw [hhi, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r.1 + 1)) (fun d => d < K)]
    have hhi2 : ∑ d ∈ (Finset.range (r.1 + 1)).filter (fun d => ¬d < K),
        (if hd : d < K then B r ⟨d, hd⟩ * v ⟨d, hd⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [dite_eq_right (Finset.mem_filter.mp hd).2]
    rw [hhi2, add_zero]
    refine Finset.sum_bij (fun d hd => ⟨d, (Finset.mem_filter.mp hd).2⟩)
      (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun c hc => ⟨c.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hc).2), c.2⟩, rfl⟩)
      fun d hd => by rw [dite_eq_left (Finset.mem_filter.mp hd).2]
  -- Hence `c_vec := fun d => f_c.coeff d.1` satisfies `B *ᵥ c_vec = rhs`!
  let cVec : Fin K → llpyField n := fun d => f_c.coeff d.1
  have hfc_sum : f_c = ∑ d : Fin K, Polynomial.C (cVec d) * Polynomial.X ^ (d : ℕ) := by
    ext k; rw [coeff_poly_fin_sum cVec k]
    by_cases hk : k < K
    · rw [dite_eq_left hk]
    · rw [dite_eq_right hk]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hf_c_deg).trans_le (by exact_mod_cast (by omega : K ≤ k)))
  have hsol_c : ∀ r : Fin D₀, ∑ c : Fin K, B r c * cVec c = rhs r := fun r => by
    rw [hB_mulVec cVec r, ← hfc_sum, hrec_eq]
  -- Also `finrank (ker B) ≤ 1` by `finrank_ker_k2_le_one`!
  have hker_dim :
      Module.finrank (llpyField n) (LinearMap.ker (Matrix.mulVecLin (Matrix.of B))) ≤ 1 := by
    let L : (Fin K → llpyField n) →ₗ[llpyField n] (llpyField n)[X] :=
      { toFun := fun v =>
          let fv : (llpyField n)[X] := ∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)
          A_0 * fv + A_1 * fv.comp (Polynomial.C (llpyGen n) * Polynomial.X)
        map_add' := fun v₁ v₂ => by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Polynomial.add_comp,
            mul_add]
          abel
        map_smul' := fun α v => by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
            Polynomial.mul_comp, Polynomial.C_comp, RingHom.id_apply, Polynomial.smul_eq_C_mul]
          ring }
    have hker_le : LinearMap.ker (Matrix.mulVecLin (Matrix.of B)) ≤ LinearMap.ker L := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      ext r
      rw [Polynomial.coeff_zero]
      by_cases hr : r < D₀
      · have := congrFun hv ⟨r, hr⟩
        change ∑ c : Fin K, B ⟨r, hr⟩ c * v c = 0 at this
        rwa [hB_mulVec v ⟨r, hr⟩] at this
      · refine Polynomial.coeff_eq_zero_of_degree_lt ?_
        have hdeg_le' : ∀ {D : ℕ} {P : (llpyField n)[X]}, P.degree < (D : WithBot ℕ) →
            P.degree ≤ ((D - 1 : ℕ) : WithBot ℕ) := fun {D P} hP => by
          by_cases h0 : P = 0
          · simp [h0]
          · have hlt : P.natDegree < D := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
            rw [Polynomial.degree_eq_natDegree h0]
            exact_mod_cast (by omega : P.natDegree ≤ D - 1)
        have hdeg_L : (L v).degree < (D₀ : WithBot ℕ) := by
          have hd0 :
              (A_0 * ∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)).degree <
                (D₀ : WithBot ℕ) := by
            have h1 := Polynomial.mem_degreeLT.mp hA0_deg
            have h2 := Polynomial.mem_degreeLT.mp (poly_fin_sum_mem_degreeLT v)
            calc (A_0 * _).degree
                ≤ A_0.degree + (∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)).degree :=
                  Polynomial.degree_mul_le _ _
              _ ≤ ((D₁ - 1 : ℕ) : WithBot ℕ) + ((K - 1 : ℕ) : WithBot ℕ) :=
                  add_le_add (hdeg_le' h1) (hdeg_le' h2)
              _ < (D₀ : WithBot ℕ) := by
                  rw [← Nat.cast_add]
                  exact_mod_cast (by
                    unfold D₀ D₁ K; simp only [llpyIntD0_eq, llpyIntD1_eq]; omega)
          have hd1 : (A_1 * (∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)).comp
              (Polynomial.C (llpyGen n) * Polynomial.X)).degree < (D₀ : WithBot ℕ) := by
            have h1 := Polynomial.mem_degreeLT.mp hA1_deg
            have hcomp_lt : ((∑ d : Fin K, Polynomial.C (v d) * Polynomial.X ^ (d : ℕ)).comp
                (Polynomial.C (llpyGen n) * Polynomial.X)).degree < (K : WithBot ℕ) := by
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro d hd
              rw [coeff_comp_C_mul_X, coeff_poly_fin_sum v d, dite_eq_right (by omega), zero_mul]
            calc (A_1 * _).degree
                ≤ A_1.degree + _ := Polynomial.degree_mul_le _ _
              _ ≤ ((D₁ - 1 : ℕ) : WithBot ℕ) + ((K - 1 : ℕ) : WithBot ℕ) :=
                  add_le_add (hdeg_le' h1) (hdeg_le' hcomp_lt)
              _ < (D₀ : WithBot ℕ) := by
                  rw [← Nat.cast_add]
                  exact_mod_cast (by
                    unfold D₀ D₁ K; simp only [llpyIntD0_eq, llpyIntD1_eq]; omega)
          exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd0 hd1)
        exact hdeg_L.trans_le (by exact_mod_cast (by omega : D₀ ≤ r))
    have hinjK : Function.Injective fun d : Fin K => (llpyGen n) ^ (d : ℕ) := fun d₁ d₂ h => by
      have h1 : d₁.1 < llpyM n * n := lt_of_lt_of_le d₁.2 (Nat.sub_le _ _)
      have h2 : d₂.1 < llpyM n * n := lt_of_lt_of_le d₂.2 (Nat.sub_le _ _)
      have heq : (⟨d₁.1, h1⟩ : Fin (llpyM n * n)) = ⟨d₂.1, h2⟩ := injective_llpyGen_pow n h
      exact Fin.ext (congrArg (Fin.val (n := llpyM n * n)) heq)
    exact (Submodule.finrank_mono hker_le).trans (finrank_ker_k2_le_one hinjK A_0 A_1 hA01_ne)
  -- Relate free columns of `stRec = matRref matRec K (Nat.le_succ K)` to `matRref B K le_rfl`!
  set stRec := matRref matRec K (Nat.le_succ K)
  have hinvRec := matRref_inv matRec (Nat.le_succ K)
  set freeS := Finset.univ.filter fun c : Fin K => Fin.castSucc c ∉ stRec.pivots.map Prod.snd
  have hfree_card : freeS.card ≤ 1 := by
    -- The `freeS.card` vectors `rrefFreeVec stRec c.castSucc ∘ Fin.castSucc` are LI in `ker B`!
    have hli : LinearIndependent (llpyField n)
        (fun c : freeS =>
          (⟨fun j : Fin K => rrefFreeVec stRec (Fin.castSucc c.1) (Fin.castSucc j), by
            rw [LinearMap.mem_ker]
            ext r
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Pi.zero_apply]
            have hker := rrefFreeVec_mem_ker matRec (Nat.le_succ K) c.1.2
              (Finset.mem_filter.mp c.2).2 r
            rw [Fin.sum_univ_castSucc] at hker
            have hlast : rrefFreeVec stRec (Fin.castSucc c.1) (Fin.last K) = 0 := by
              refine rrefFreeVec_other_free (Fin.castSucc_ne_last c.1).symm ?_
              intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
              have := hinvRec.pivots_col_lt p hp; rw [hpe] at this; simp at this
            rw [hlast, mul_zero, add_zero] at hker
            exact hker⟩ : LinearMap.ker (Matrix.mulVecLin (Matrix.of B)))) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hval := congrFun (congrArg Subtype.val ha) i.1
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
      rw [Finset.sum_eq_single i] at hval
      · rw [rrefFreeVec_self, mul_one] at hval; exact hval
      · intro j _ hji
        have hne : Fin.castSucc i.1 ≠ Fin.castSucc j.1 := fun h =>
          hji (Subtype.ext (Fin.castSucc_injective K h).symm)
        rw [rrefFreeVec_other_free hne (Finset.mem_filter.mp i.2).2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    calc freeS.card = Fintype.card freeS := (Fintype.card_coe freeS).symm
      _ ≤ Module.finrank (llpyField n) (LinearMap.ker (Matrix.mulVecLin (Matrix.of B))) :=
          hli.fintype_card_le_finrank
      _ ≤ 1 := hker_dim
  -- By `matRref_affine_decomp`, `cVec = f₀_vec + α • h_vec` for some `α : llpyField n`!
  have hdecomp := matRref_affine_decomp B rhs cVec hsol_c
  rw [← hmatRec_eq] at hdecomp
  set resRec := bitsRref (llpyIrredBits n) D₀ (K + 1) K (llpyRecMat n sol)
  have hresRec_nd : resRec.2.Nodup := by
    rw [hspec_rec.2.1]
    simpa [List.map_map, Function.comp_def] using hinvRec.pivots_col_nodup.map Fin.val_injective
  have hresRec_len : resRec.2.length ≤ D₀ := by
    rw [hspec_rec.2.1, List.length_map, hinvRec.pivots_len]; exact hinvRec.nextRow_le
  have hf0_cell : ∀ c < K,
      ((match findPos resRec.2 c with
        | some r => matSlice resRec.1 (K + 1) (llpyT n) r K
        | none => gf2Zero (llpyT n)) : List Bool).length = llpyT n := fun c _ => by
    cases hfp : findPos resRec.2 c with
    | none => simp [gf2Zero_eq]
    | some r =>
      obtain ⟨hr, _⟩ := (findPos_eq_some_iff hresRec_nd).mp hfp
      exact length_matSlice_eq hspec_rec.1 (lt_of_lt_of_le hr hresRec_len) (Nat.lt_succ_self K)
  have hf0_mb : fh.1 = matBuild K 1 (fun c _ =>
      match findPos resRec.2 c with
      | some r => matSlice resRec.1 (K + 1) (llpyT n) r K
      | none => gf2Zero (llpyT n)) := by
    simp only [fh, llpyRecAffine_eq, matBuild_eq]
    change (List.range K).flatMap (fun c =>
      match findPos resRec.2 c with
      | some r => matSlice resRec.1 (K + 1) (llpyT n) r K
      | none => gf2Zero (llpyT n)) = _
    simp [List.range_one]
  have hfh1_len : fh.1.length = K * 1 * llpyT n := by
    rw [hf0_mb]; exact length_matBuild fun c hc _ _ => hf0_cell c hc
  have hf0_slice : ∀ d : Fin K,
      fieldOfBits n (matSlice fh.1 1 (llpyT n) d.1 0) =
        match pivotRowOfCol stRec (Fin.castSucc d) with
        | some r => -stRec.mat r (Fin.last K)
        | none => 0 := by
    intro d
    rw [hf0_mb, matSlice_matBuild (fun c hc _ _ => hf0_cell c hc) d.2 (by omega)]
    cases hfp : findPos resRec.2 d.1 with
    | none =>
      have hnot := (findPos_eq_none_iff resRec.2 d.1).mp hfp
      have hfree : Fin.castSucc d ∉ stRec.pivots.map Prod.snd := by
        intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        rw [hspec_rec.2.1] at hnot
        exact hnot (List.mem_map.mpr ⟨p, hp, congrArg Fin.val hpe⟩)
      rw [pivotRowOfCol_none_iff.mpr hfree, fieldOfBits_gf2Zero]
    | some r =>
      obtain ⟨hr, hr_eq⟩ := (findPos_eq_some_iff hresRec_nd).mp hfp
      have hrD : r < D₀ := lt_of_lt_of_le hr hresRec_len
      have hr_st : r < stRec.pivots.length := by rw [hspec_rec.2.1, List.length_map] at hr; exact hr
      have hmem_st : stRec.pivots[r]'hr_st ∈ stRec.pivots := List.getElem_mem hr_st
      have hrow_st : (stRec.pivots[r]'hr_st).1 = ⟨r, hrD⟩ := Fin.ext (hinvRec.pivots_row r hr_st)
      have hcol_st : (stRec.pivots[r]'hr_st).2 = Fin.castSucc d := by
        have : (stRec.pivots.map fun p => (p.2 : ℕ))[r]'(by simpa using hr_st) = d.1 := by
          simpa [hspec_rec.2.1] using hr_eq
        simp only [List.getElem_map] at this; exact Fin.ext this
      have hpr := pivotRowOfCol_eq_some_of_mem hinvRec
        (show (⟨r, hrD⟩, Fin.castSucc d) ∈ stRec.pivots by
          rw [← hrow_st, ← hcol_st]; exact hmem_st)
      have hval := hspec_rec.2.2 ⟨r, hrD⟩ (Fin.last K)
      dsimp only [Fin.val_last] at hval
      dsimp only
      rw [hpr, hval]
      have hchar : CharP (llpyField n) 2 :=
        charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2
      dsimp only
      rw [CharTwo.neg_eq]
  -- Pick `α : llpyField n` such that `f₀ + α • h = cVec`!
  have hex_α : ∃ α : llpyField n, ∀ d : Fin K,
      fieldOfBits n (matSlice fh.1 1 (llpyT n) d.1 0) +
        α * fieldOfBits n (matSlice fh.2 1 (llpyT n) d.1 0) = cVec d := by
    cases hfind : (List.range K).find? (fun c => !(findPos resRec.2 c).isSome) with
    | none =>
      refine ⟨0, fun d => ?_⟩
      rw [zero_mul, add_zero, hf0_slice d]
      have hempty : freeS = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hnot := List.find?_eq_none.mp hfind c.1 (List.mem_range.mpr c.2)
        cases hfp : findPos resRec.2 c.1 with
        | none => simp [hfp] at hnot
        | some r =>
          obtain ⟨hr, hr_eq⟩ := (findPos_eq_some_iff hresRec_nd).mp hfp
          have hmem := (Finset.mem_filter.mp hc).2
          have hr_st : r < stRec.pivots.length := by
            rw [hspec_rec.2.1, List.length_map] at hr; exact hr
          have hpe : (stRec.pivots[r]'hr_st).2 = Fin.castSucc c := by
            have : (stRec.pivots.map fun p => (p.2 : ℕ))[r]'(by simpa using hr_st) = c.1 := by
              simpa [hspec_rec.2.1] using hr_eq
            simp only [List.getElem_map] at this; exact Fin.ext this
          exact hmem (List.mem_map.mpr ⟨stRec.pivots[r]'hr_st, List.getElem_mem hr_st, hpe⟩)
      have hd := hdecomp d
      change cVec d = _ + ∑ c ∈ freeS, _ at hd
      rw [hempty, Finset.sum_empty, add_zero] at hd
      exact hd.symm
    | some c0_val =>
      have hc0_lt : c0_val < K := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      let c0 : Fin K := ⟨c0_val, hc0_lt⟩
      have hc0_mem : c0 ∈ freeS := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hp := List.find?_some hfind
        cases hfp : findPos resRec.2 c0_val with
        | some _ => simp [hfp] at hp
        | none =>
          have hnot := (findPos_eq_none_iff resRec.2 c0_val).mp hfp
          intro hm; obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hm
          rw [hspec_rec.2.1] at hnot
          exact hnot (List.mem_map.mpr ⟨p, hp_mem, congrArg Fin.val hp_eq⟩)
      have hfree_eq : freeS = {c0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hc0_mem, fun c hc => by
          by_contra hne
          have h2 : 2 ≤ freeS.card := Finset.one_lt_card.mpr ⟨c0, hc0_mem, c, hc, Ne.symm hne⟩
          omega⟩
      refine ⟨cVec c0, fun d => ?_⟩
      have hh_slice : fieldOfBits n (matSlice fh.2 1 (llpyT n) d.1 0) =
          rrefFreeVec stRec (Fin.castSucc c0) (Fin.castSucc d) := by
        have hcell : ∀ c < K,
            ((if c = c0_val then gf2One (llpyT n)
              else match findPos resRec.2 c with
              | some r => matSlice resRec.1 (K + 1) (llpyT n) r c0_val
              | none => gf2Zero (llpyT n)) : List Bool).length = llpyT n := fun c _ => by
          split_ifs
          · simp [gf2One_eq]; omega
          · cases hfp : findPos resRec.2 c with
            | none => simp [gf2Zero_eq]
            | some r =>
              obtain ⟨hr, _⟩ := (findPos_eq_some_iff hresRec_nd).mp hfp
              exact length_matSlice_eq hspec_rec.1 (lt_of_lt_of_le hr hresRec_len) (by omega)
        have hmb : fh.2 = matBuild K 1 (fun c _ =>
            if c = c0_val then gf2One (llpyT n)
            else match findPos resRec.2 c with
            | some r => matSlice resRec.1 (K + 1) (llpyT n) r c0_val
            | none => gf2Zero (llpyT n)) := by
          simp only [fh, llpyRecAffine_eq, matBuild_eq]
          change (match (List.range K).find? fun c => !(findPos resRec.2 c).isSome with
            | none => gf2Zero (K * llpyT n)
            | some c0 => (List.range K).flatMap fun c =>
                if c = c0 then gf2One (llpyT n)
                else match findPos resRec.2 c with
                | some r => matSlice resRec.1 (K + 1) (llpyT n) r c0
                | none => gf2Zero (llpyT n)) = _
          rw [hfind]; simp [List.range_one]
        rw [hmb, matSlice_matBuild (fun c hc _ _ => hcell c hc) d.2 (by omega)]
        simp only [rrefFreeVec_apply]
        by_cases hdc : d = c0
        · have hdv : d.1 = c0_val := congrArg Fin.val hdc
          rw [ite_eq_left hdv, ite_eq_left (congrArg Fin.castSucc hdc), fieldOfBits_gf2One]
        · have hdv : d.1 ≠ c0_val := fun h => hdc (Fin.ext h)
          rw [ite_eq_right hdv, ite_eq_right (Fin.castSucc_injective K |>.ne hdc)]
          cases hfp : findPos resRec.2 d.1 with
          | none =>
            have hnot := (findPos_eq_none_iff resRec.2 d.1).mp hfp
            have hfree : Fin.castSucc d ∉ stRec.pivots.map Prod.snd := by
              intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
              rw [hspec_rec.2.1] at hnot
              exact hnot (List.mem_map.mpr ⟨p, hp, congrArg Fin.val hpe⟩)
            rw [pivotRowOfCol_none_iff.mpr hfree, fieldOfBits_gf2Zero]
          | some r =>
            obtain ⟨hr, hr_eq⟩ := (findPos_eq_some_iff hresRec_nd).mp hfp
            have hrD : r < D₀ := lt_of_lt_of_le hr hresRec_len
            have hr_st : r < stRec.pivots.length := by
              rw [hspec_rec.2.1, List.length_map] at hr; exact hr
            have hmem_st : stRec.pivots[r]'hr_st ∈ stRec.pivots := List.getElem_mem hr_st
            have hrow_st : (stRec.pivots[r]'hr_st).1 = ⟨r, hrD⟩ :=
              Fin.ext (hinvRec.pivots_row r hr_st)
            have hcol_st : (stRec.pivots[r]'hr_st).2 = Fin.castSucc d := by
              have : (stRec.pivots.map fun p => (p.2 : ℕ))[r]'(by simpa using hr_st) = d.1 := by
                simpa [hspec_rec.2.1] using hr_eq
              simp only [List.getElem_map] at this; exact Fin.ext this
            have hpr := pivotRowOfCol_eq_some_of_mem hinvRec
              (show (⟨r, hrD⟩, Fin.castSucc d) ∈ stRec.pivots by
                rw [← hrow_st, ← hcol_st]; exact hmem_st)
            have hval := hspec_rec.2.2 ⟨r, hrD⟩ (Fin.castSucc c0)
            dsimp only [Fin.val_castSucc, c0] at hval
            dsimp only
            rw [hpr, hval]
            have hchar : CharP (llpyField n) 2 :=
              charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2
            dsimp only
            rw [CharTwo.neg_eq]
      rw [hf0_slice d, hh_slice]
      have hd := hdecomp d
      change cVec d = _ + ∑ c ∈ freeS, _ at hd
      rw [hfree_eq, Finset.sum_singleton] at hd
      exact hd.symm
  -- Therefore `bitsOfVec c` appears as `llpyCandWord n fh idx₀`
  -- for `bitsOfNat t idx₀ = bitsOfField α`!
  obtain ⟨α, hα⟩ := hex_α
  obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := exists_bitsOfNat_eq (bitsOfField n α)
  rw [length_bitsOfField] at hidx₀_lt hidx₀_eq
  have hcand_idx₀ : llpyCandWord n fh idx₀ = bitsOfVec c := by
    have hlen_c := length_llpyEncodeDualPoly n ((List.range K).flatMap fun d =>
      gf2Add (matSlice fh.1 1 (llpyT n) d 0)
        (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx₀) (matSlice fh.2 1 (llpyT n) d 0)))
    simp only [llpyCandWord_eq]
    rw [← bitsOfVec_vecOfBits hlen_c]
    congr 1
    rw [vecOfBits_llpyEncodeDualPoly hn]
    have hpoly_eq : (∑ d : Fin K, Polynomial.C (fieldOfBits n (matSlice
        ((List.range K).flatMap fun d' =>
          gf2Add (matSlice fh.1 1 (llpyT n) d' 0)
            (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx₀)
              (matSlice fh.2 1 (llpyT n) d' 0))) 1 (llpyT n) d.1 0)) * Polynomial.X ^ (d : ℕ)) =
        f_c := by
      rw [hfc_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 2
      have hcell : ∀ d' < K,
          (gf2Add (matSlice fh.1 1 (llpyT n) d' 0)
            (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx₀)
              (matSlice fh.2 1 (llpyT n) d' 0))).length = llpyT n := fun d' hd' => by
        rw [length_gf2Add]; exact length_matSlice_eq hfh1_len hd' (by omega)
      have hmb : ((List.range K).flatMap fun d' =>
          gf2Add (matSlice fh.1 1 (llpyT n) d' 0)
            (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx₀)
              (matSlice fh.2 1 (llpyT n) d' 0))) =
          matBuild K 1 (fun d' _ =>
            gf2Add (matSlice fh.1 1 (llpyT n) d' 0)
              (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx₀)
                (matSlice fh.2 1 (llpyT n) d' 0))) := by
        simp only [matBuild_eq]; simp [List.range_one]
      rw [hmb, matSlice_matBuild (fun d' hd' _ _ => hcell d' hd') d.2 (by omega)]
      have hl1 : (matSlice fh.1 1 (llpyT n) d.1 0).length = llpyT n :=
        length_matSlice_eq hfh1_len d.2 (by omega)
      have hl2 : (gf2FieldMul (llpyIrredBits n) (bitsOfNat (llpyT n) idx₀)
          (matSlice fh.2 1 (llpyT n) d.1 0)).length = llpyT n := by
        rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
      rw [fieldOfBits_gf2Add n hl1 hl2, fieldOfBits_gf2FieldMul, hidx₀_eq,
        fieldOfBits_bitsOfField, hα d]
    rw [hpoly_eq]
    have hyc_eq2 : (FoldedRS.unscaleDual (injective_llpyGen_pow n)).symm
        (InformationTheory.frsEncode (llpyGen n) (llpyM n) n f_c) = y_c := by
      apply (FoldedRS.unscaleDual (injective_llpyGen_pow n)).injective
      rw [LinearEquiv.apply_symm_apply]
      ext i j; rw [InformationTheory.frsEncode_apply]; exact hf_c_enc i j
    rw [hyc_eq2, hy_c_eq]
  -- Hence `(List.range (llpyQ n)).find? ...` succeeds with some `idxStar`!
  have hsome : ∃ idxStar, (List.range (llpyQ n)).find?
      (fun idx => decide (25 * llpyBlockDist n (llpyCandWord n fh idx) e < 13 * n)) =
      some idxStar := by
    cases h : (List.range (llpyQ n)).find?
        (fun idx => decide (25 * llpyBlockDist n (llpyCandWord n fh idx) e < 13 * n)) with
    | some idxStar => exact ⟨idxStar, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp h idx₀ (List.mem_range.mpr hidx₀_lt)
      rw [hcand_idx₀, decide_eq_true hc_dist] at hnone
      exact absurd rfl hnone
  obtain ⟨idxStar, hidxStar⟩ := hsome
  have hpred : 25 * llpyBlockDist n (llpyCandWord n fh idxStar) e < 13 * n := by
    have h := List.find?_some hidxStar
    simpa using h
  have hdec_eq : llpyDualDecode n e = llpyCandWord n fh idxStar := by
    simp only [llpyDualDecode_eq]
    rw [ite_eq_right (by omega : n ≠ 0)]
    rw [hidxStar]
  rw [hdec_eq]
  refine ⟨length_llpyEncodeDualPoly n _, ?_, hpred⟩
  rw [llpyCandWord_eq, vecOfBits_llpyEncodeDualPoly hn, mem_dualBitCode]
  refine ⟨_, ?_, rfl⟩
  rw [FoldedRS.mem_frsDualCode_iff (injective_llpyGen_pow n) hK_le]
  simp only [LinearEquiv.apply_symm_apply, InformationTheory.mem_frsCode]
  exact ⟨_, poly_fin_sum_mem_degreeLT _,
    fun _ _ => (InformationTheory.frsEncode_apply _ _ _ _ _ _).symm⟩

/-- **Exact unique-decoding theorem for `llpyDualDecode`**: if `c ∈ dualBitCode n` is the unique
dual codeword within fractional block-Hamming distance `< 13 / 25` from `e`, then
`llpyDualDecode n e = bitsOfVec c`. -/
theorem llpyDualDecode_eq_of_unique {n : ℕ} (hn : 1 ≤ n) {e : List Bool}
    (he : e.length = llpyWordBits n) {c : Fin (llpyWordBits n) → ZMod 2}
    (hc : c ∈ dualBitCode n) (hdist : 25 * llpyBlockDist n (bitsOfVec c) e < 13 * n)
    (huniq : ∀ c' ∈ dualBitCode n, 25 * llpyBlockDist n (bitsOfVec c') e < 13 * n → c' = c) :
    llpyDualDecode n e = bitsOfVec c := by
  obtain ⟨hlen, hmem, hdist'⟩ := llpyDualDecode_spec hn he ⟨c, hc, hdist⟩
  have heq_vec : vecOfBits (llpyWordBits n) (llpyDualDecode n e) = c :=
    huniq _ hmem (by rwa [bitsOfVec_vecOfBits hlen])
  rw [← bitsOfVec_vecOfBits hlen, heq_vec]


end LLPY

end Papers.arxiv_2504_19470
