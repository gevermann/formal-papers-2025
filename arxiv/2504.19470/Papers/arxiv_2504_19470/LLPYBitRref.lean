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

public import Papers.arxiv_2504_19470.LLPYRref

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Flat Bit-String RREF Over `𝔽_2` and `llpyField n` in Polynomial Time (Section 5)

This module gives the flat bit-string realization `bitsRref` of Gaussian elimination over both
`𝔽_2` (`p = [false]`, `t = 1`) and `llpyField n` (`p = llpyIrredBits n`, `t = llpyT n`), proves
exact simulation of the abstract field RREF `matRref`, and certifies `ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.matSlice`: extract the `t`-bit `(r, c)` entry of a flat matrix.
* `Papers.arxiv_2504_19470.LLPY.bitsRref`: flat bit-string RREF returning `(M_rref, pivCols)`.

## Main results

* `Papers.arxiv_2504_19470.LLPY.bitsRref_spec_llpyField`: exact correspondence with `matRref`
  over `llpyField n`.
* `Papers.arxiv_2504_19470.LLPY.bitsRref_spec_zmod2`: exact correspondence with `matRref` over
  `ZMod 2` at `p = [false]`.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_bitsRref`: polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Finset Turing.MultiTapeTM

/-! ### 1. Flat Bit-Matrix Representation and `bitsRref` -/

/-- Read the `t`-bit entry at `(r, c)` from a flat `R × C` bit-matrix of width `t`. -/
@[expose] def matSlice (M : List Bool) (C t r c : ℕ) : List Bool :=
  (M.drop ((r * C + c) * t)).take t

theorem matSlice_eq (M : List Bool) (C t r c : ℕ) :
    matSlice M C t r c = (M.drop ((r * C + c) * t)).take t := rfl

/-- Build a flat `R × C` bit-matrix from a `t`-bit entry function `f : ℕ → ℕ → List Bool`. -/
@[expose] def matBuild (R C : ℕ) (f : ℕ → ℕ → List Bool) : List Bool :=
  (List.range R).flatMap fun r => (List.range C).flatMap fun c => f r c

theorem matBuild_eq (R C : ℕ) (f : ℕ → ℕ → List Bool) :
    matBuild R C f = (List.range R).flatMap fun r => (List.range C).flatMap fun c => f r c := rfl

theorem length_matBuild {R C t : ℕ} {f : ℕ → ℕ → List Bool}
    (hf : ∀ r < R, ∀ c < C, (f r c).length = t) :
    (matBuild R C f).length = R * C * t := by
  unfold matBuild
  have hrow : ∀ r < R, ((List.range C).flatMap fun c => f r c).length = C * t := by
    intro r hr
    rw [List.length_flatMap]
    have hmap : ((List.range C).map fun c => (f r c).length) = List.replicate C t := by
      refine List.ext_getElem (by simp) fun j hj1 _ => ?_
      simp only [List.length_map, List.length_range] at hj1
      simp [hf r hr j hj1]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [List.length_flatMap]
  have hmap : ((List.range R).map fun r => ((List.range C).flatMap fun c => f r c).length) =
      List.replicate R (C * t) := by
    refine List.ext_getElem (by simp) fun j hj1 _ => ?_
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, hrow j hj1]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_assoc]

theorem matSlice_matBuild {R C t : ℕ} {f : ℕ → ℕ → List Bool}
    (hf : ∀ r < R, ∀ c < C, (f r c).length = t) {r c : ℕ} (hr : r < R) (hc : c < C) :
    matSlice (matBuild R C f) C t r c = f r c := by
  have hflat_slice : ∀ {n w : ℕ} (g : ℕ → List Bool),
      (∀ i < n, (g i).length = w) → ∀ i < n,
      (((List.range n).flatMap g).drop (i * w)).take w = g i := by
    intro n w g hg i hi
    have hsplit : List.range n =
      List.range i ++ i :: (List.range (n - i - 1)).map (· + (i + 1)) := by
      refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
      simp only [List.length_range] at hk1
      by_cases hki : k < i
      · rw [List.getElem_append_left (by simp [hki])]; simp
      · by_cases hke : k = i
        · subst hke; rw [List.getElem_append_right (by simp)]; simp
        · have hge : (List.range i).length ≤ k := by simp; omega
          rw [List.getElem_append_right hge]
          have hsub : k - (List.range i).length = (k - i - 1) + 1 := by simp; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    have hpre_len : ((List.range i).flatMap g).length = i * w := by
      rw [List.length_flatMap]
      have hm : ((List.range i).map fun k => (g k).length) = List.replicate i w := by
        refine List.ext_getElem (by simp) fun k hk1 _ => ?_
        simp only [List.length_map, List.length_range] at hk1
        simp [hg k (by omega)]
      rw [hm, List.sum_replicate, smul_eq_mul]
    rw [List.drop_append, List.drop_eq_nil_of_le hpre_len.le, List.nil_append, hpre_len,
      Nat.sub_self, List.drop_zero, List.take_append_of_le_length (hg i hi).ge,
      List.take_of_length_le (hg i hi).le]
  have hrow_len : ∀ r' < R, ((List.range C).flatMap fun c' => f r' c').length = C * t := by
    intro r' hr'
    rw [List.length_flatMap]
    have hm : ((List.range C).map fun c' => (f r' c').length) = List.replicate C t := by
      refine List.ext_getElem (by simp) fun j hj1 _ => ?_
      simp only [List.length_map, List.length_range] at hj1
      simp [hf r' hr' j hj1]
    rw [hm, List.sum_replicate, smul_eq_mul]
  unfold matSlice matBuild
  rw [Nat.add_mul, ← List.drop_drop]
  have h1 : (((List.range R).flatMap fun r' => (List.range C).flatMap fun c' => f r' c').drop
      (r * (C * t))).take (C * t) = (List.range C).flatMap fun c' => f r c' :=
    hflat_slice (fun r' => (List.range C).flatMap fun c' => f r' c') hrow_len r hr
  have h2 : ((((List.range R).flatMap fun r' => (List.range C).flatMap fun c' => f r' c').drop
      (r * (C * t))).drop (c * t)).take t =
      ((((List.range R).flatMap fun r' => (List.range C).flatMap fun c' => f r' c').drop
        (r * (C * t))).take (C * t) |>.drop (c * t)).take t := by
    have hle : t ≤ C * t - c * t := by
      have h1' : (c + 1) * t ≤ C * t := Nat.mul_le_mul_right t hc
      rw [Nat.add_mul, Nat.one_mul] at h1'
      omega
    rw [List.drop_take, List.take_take, Nat.min_eq_left hle]
  rw [show r * C * t = r * (C * t) by ring, h2, h1]
  exact hflat_slice (f r) (hf r hr) c hc

/-- One column elimination step of flat bit-string RREF over `𝔽_2[X] / (p)`. -/
@[expose] def bitsRrefStep (p : List Bool) (R C : ℕ) (st : List Bool × List ℕ) (c : ℕ) :
    List Bool × List ℕ :=
  let t := p.length
  let M := st.1
  let pivs := st.2
  let nr := pivs.length
  if nr < R then
    match (List.range R).find? fun r => decide (nr ≤ r) && !(matSlice M C t r c == gf2Zero t) with
    | none => st
    | some r0 =>
      let mSwap (r j : ℕ) : List Bool :=
        if r = nr then matSlice M C t r0 j
        else if r = r0 then matSlice M C t nr j
        else matSlice M C t r j
      let pivInv : List Bool := gf2FieldInv p (mSwap nr c)
      let mNorm (r j : ℕ) : List Bool :=
        if r = nr then gf2FieldMul p pivInv (mSwap nr j) else mSwap r j
      let mElim (r j : ℕ) : List Bool :=
        if r = nr then mNorm nr j
        else gf2Add (mNorm r j) (gf2FieldMul p (mNorm r c) (mNorm nr j))
      (matBuild R C mElim, pivs ++ [c])
  else st

/-- Run flat bit-string RREF across columns `0 .. elimCols - 1` (clamping `c` to `min c C`). -/
@[expose] def bitsRref (p : List Bool) (R C elimCols : ℕ) (M : List Bool) : List Bool × List ℕ :=
  (List.range elimCols).foldl (fun st c => bitsRrefStep p R C st (min c C)) (M, [])

/-! ### 2. Exact Simulation of Abstract `matRref` over `llpyField n` and `ZMod 2` -/

/-- Exact characteristic-2 correspondence: `a - b = a + b` in `llpyField n` and `ZMod 2`. -/
private theorem sub_eq_add_charTwo {F : Type*} [Ring F] [CharP F 2] (a b : F) : a - b = a + b := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

private instance instCharTwoLlpyField (n : ℕ) : CharP (llpyField n) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (llpyField n)).injective 2

/-- Simulation invariant between flat bit-state `(M, pivs)` and abstract `RrefState F R C`. -/
private def SimState {F : Type*} (decode : List Bool → F) (t : ℕ) {R C : ℕ}
    (bs : List Bool × List ℕ) (as : RrefState F R C) : Prop :=
  bs.1.length = R * C * t ∧
  bs.2.length = as.nextRow ∧
  bs.2 = as.pivots.map (fun p => (p.2 : ℕ)) ∧
  ∀ (r : Fin R) (c : Fin C), decode (matSlice bs.1 C t r.1 c.1) = as.mat r c

theorem bitsRref_spec_llpyField (n R C elimCols : ℕ) (he : elimCols ≤ C)
    (M : List Bool) (hM : M.length = R * C * llpyT n) :
    let mat : Fin R → Fin C → llpyField n :=
      fun r c => fieldOfBits n (matSlice M C (llpyT n) r.1 c.1)
    let bs := bitsRref (llpyIrredBits n) R C elimCols M
    let as := matRref mat elimCols he
    bs.1.length = R * C * llpyT n ∧
    bs.2 = as.pivots.map (fun p => (p.2 : ℕ)) ∧
    ∀ (r : Fin R) (c : Fin C), fieldOfBits n (matSlice bs.1 C (llpyT n) r.1 c.1) = as.mat r c := by
  intro mat bs as
  have ht_pos : 0 < llpyT n := by have := eight_le_llpyT n; omega
  have hp_len : (llpyIrredBits n).length = llpyT n := length_llpyIrredBits n
  have hstep : ∀ (bs' : List Bool × List ℕ) (as' : RrefState (llpyField n) R C) (c : Fin C),
      SimState (fieldOfBits n) (llpyT n) bs' as' →
      SimState (fieldOfBits n) (llpyT n)
        (bitsRrefStep (llpyIrredBits n) R C bs' c.1) (rrefStep as' c) := by
    intro bs' as' c ⟨hMlen, hnr_eq, hpiv_eq, hentry⟩
    by_cases hnr : as'.nextRow < R
    · have hslice_len : ∀ (r : ℕ) (j : ℕ), r < R → j < C →
          (matSlice bs'.1 C (llpyT n) r j).length = llpyT n := fun r j hr hj => by
        unfold matSlice
        rw [List.length_take, List.length_drop, hMlen]
        have h1 : (r * C + j) * llpyT n + llpyT n ≤ R * C * llpyT n := by
          have : r * C + j + 1 ≤ R * C := by
            have hr1 : r + 1 ≤ R := hr; nlinarith
          nlinarith
        omega
      have hfind_eq :
          (List.range R).find?
            (fun r => decide (as'.nextRow ≤ r) &&
              !(matSlice bs'.1 C (llpyT n) r c.1 == gf2Zero (llpyT n))) =
          (findPivotRow as'.mat as'.nextRow c).map Fin.val := by
        simp only [findPivotRow_eq]
        have hpred : ∀ r ∈ List.range R,
            (decide (as'.nextRow ≤ r) &&
              !(matSlice bs'.1 C (llpyT n) r c.1 == gf2Zero (llpyT n))) =
            (decide (as'.nextRow ≤ r) &&
              if hr : r < R then decide (as'.mat ⟨r, hr⟩ c ≠ 0) else false) := fun r hr => by
          have hrR : r < R := List.mem_range.mp hr
          rw [dite_eq_left hrR]
          congr 1
          rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
          rw [← hentry ⟨r, hrR⟩ c]
          constructor
          · intro hne h0
            have h1 := bitsOfField_fieldOfBits n (hslice_len r c.1 hrR c.2)
            have h2 := bitsOfField_fieldOfBits n (a := gf2Zero (llpyT n)) (by simp [gf2Zero_eq])
            rw [h0, ← fieldOfBits_gf2Zero n] at h1
            exact hne (h1.symm.trans h2)
          · intro hne heq; rw [heq, fieldOfBits_gf2Zero] at hne; exact hne rfl
        have hcongr : (List.range R).find?
            (fun r => decide (as'.nextRow ≤ r) &&
              !(matSlice bs'.1 C (llpyT n) r c.1 == gf2Zero (llpyT n))) =
            (List.range R).find?
              (fun r => decide (as'.nextRow ≤ r) &&
                if hr : r < R then decide (as'.mat ⟨r, hr⟩ c ≠ 0) else false) := by
          suffices ∀ (l : List ℕ) (p₁ p₂ : ℕ → Bool),
              (∀ r ∈ l, p₁ r = p₂ r) → l.find? p₁ = l.find? p₂ from
            this (List.range R) _ _ hpred
          intro l p₁ p₂
          induction l with
          | nil => intro _; rfl
          | cons a l ih =>
            intro hp
            simp only [List.find?_cons, hp a List.mem_cons_self]
            cases p₂ a
            · exact ih fun r hr => hp r (List.mem_cons_of_mem a hr)
            · rfl
        rw [hcongr]
        cases hf : (List.range R).find?
            (fun r => decide (as'.nextRow ≤ r) &&
              if hr : r < R then decide (as'.mat ⟨r, hr⟩ c ≠ 0) else false) with
        | none => rfl
        | some r =>
          have hrR : r < R := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp [hrR]
      cases hfp : findPivotRow as'.mat as'.nextRow c with
      | none =>
        have hbs_eq : bitsRrefStep (llpyIrredBits n) R C bs' c.1 = bs' := by
          unfold bitsRrefStep; dsimp only
          rw [hp_len, hnr_eq, ite_eq_left hnr, hfind_eq, hfp]
          rfl
        have has_eq : rrefStep as' c = as' := by
          simp only [rrefStep_eq]; rw [dite_eq_left hnr, hfp]
        rw [hbs_eq, has_eq]
        exact ⟨hMlen, hnr_eq, hpiv_eq, hentry⟩
      | some r0 =>
        let rPiv : Fin R := ⟨as'.nextRow, hnr⟩
        let mSwapB (r j : ℕ) : List Bool :=
          if r = as'.nextRow then matSlice bs'.1 C (llpyT n) r0.1 j
          else if r = r0.1 then matSlice bs'.1 C (llpyT n) as'.nextRow j
          else matSlice bs'.1 C (llpyT n) r j
        let pivInvB := gf2FieldInv (llpyIrredBits n) (mSwapB as'.nextRow c.1)
        let mNormB (r j : ℕ) : List Bool :=
          if r = as'.nextRow then gf2FieldMul (llpyIrredBits n) pivInvB (mSwapB as'.nextRow j)
          else mSwapB r j
        let mElimB (r j : ℕ) : List Bool :=
          if r = as'.nextRow then mNormB as'.nextRow j
          else gf2Add (mNormB r j)
            (gf2FieldMul (llpyIrredBits n) (mNormB r c.1) (mNormB as'.nextRow j))
        let mSwapA : Fin R → Fin C → llpyField n := fun r j =>
          if r = rPiv then as'.mat r0 j else if r = r0 then as'.mat rPiv j else as'.mat r j
        let mNormA : Fin R → Fin C → llpyField n := fun r j =>
          if r = rPiv then (mSwapA rPiv c)⁻¹ * mSwapA rPiv j else mSwapA r j
        let mElimA : Fin R → Fin C → llpyField n := fun r j =>
          if r = rPiv then mNormA rPiv j else mNormA r j - mNormA r c * mNormA rPiv j
        have hbs_eq : bitsRrefStep (llpyIrredBits n) R C bs' c.1 =
            (matBuild R C mElimB, bs'.2 ++ [c.1]) := by
          unfold bitsRrefStep; dsimp only
          rw [hp_len, hnr_eq, ite_eq_left hnr, hfind_eq, hfp]
          rfl
        have has_eq : rrefStep as' c = ⟨as'.nextRow + 1, mElimA, as'.pivots ++ [(rPiv, c)]⟩ := by
          rw [rrefStep_eq, dite_eq_left hnr, hfp]
        rw [hbs_eq, has_eq]
        have hmSwap_len : ∀ r < R, ∀ j < C, (mSwapB r j).length = llpyT n := fun r hr j hj => by
          dsimp only [mSwapB]; split_ifs
          · exact hslice_len r0.1 j r0.2 hj
          · exact hslice_len as'.nextRow j hnr hj
          · exact hslice_len r j hr hj
        have hmNorm_len : ∀ r < R, ∀ j < C, (mNormB r j).length = llpyT n := fun r hr j hj => by
          dsimp only [mNormB]; split_ifs
          · rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
          · exact hmSwap_len r hr j hj
        have hmElim_len : ∀ r < R, ∀ j < C, (mElimB r j).length = llpyT n := fun r hr j hj => by
          dsimp only [mElimB]; split_ifs
          · exact hmNorm_len as'.nextRow hnr j hj
          · rw [length_gf2Add]; exact hmNorm_len r hr j hj
        refine ⟨length_matBuild hmElim_len, by simp [hnr_eq], by simp [hpiv_eq], fun r j => ?_⟩
        dsimp only
        rw [matSlice_matBuild hmElim_len r.2 j.2]
        have hmSwap_eq : ∀ (r' : Fin R) (j' : Fin C),
            fieldOfBits n (mSwapB r'.1 j'.1) = mSwapA r' j' := fun r' j' => by
          dsimp only [mSwapB, mSwapA]
          by_cases h1 : r' = rPiv
          · subst h1; simp [rPiv, hentry]
          · have h1v : r'.1 ≠ as'.nextRow := fun h => h1 (Fin.ext h)
            by_cases h2 : r' = r0
            · subst h2
              rw [ite_eq_right h1v, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl]
              exact hentry rPiv j'
            · have h2v : r'.1 ≠ r0.1 := fun h => h2 (Fin.ext h)
              simp [h1, h1v, h2, h2v, hentry]
        have hpivInv_eq : fieldOfBits n pivInvB = (mSwapA rPiv c)⁻¹ := by
          dsimp only [pivInvB]
          rw [fieldOfBits_gf2FieldInv, show mSwapB as'.nextRow c.1 = mSwapB rPiv.1 c.1 from rfl,
            hmSwap_eq]
        have hmNorm_eq : ∀ (r' : Fin R) (j' : Fin C),
            fieldOfBits n (mNormB r'.1 j'.1) = mNormA r' j' := fun r' j' => by
          dsimp only [mNormB, mNormA]
          by_cases h1 : r' = rPiv
          · subst h1
            rw [ite_eq_left rfl, ite_eq_left rfl, fieldOfBits_gf2FieldMul, hpivInv_eq,
              show mSwapB as'.nextRow j'.1 = mSwapB rPiv.1 j'.1 from rfl, hmSwap_eq]
          · have h1v : r'.1 ≠ as'.nextRow := fun h => h1 (Fin.ext h)
            rw [ite_eq_right h1v, ite_eq_right h1, hmSwap_eq]
        dsimp only [mElimB, mElimA]
        by_cases h1 : r = rPiv
        · subst h1
          rw [ite_eq_left rfl, ite_eq_left rfl,
            show mNormB as'.nextRow j.1 = mNormB rPiv.1 j.1 from rfl, hmNorm_eq]
        · have h1v : r.1 ≠ as'.nextRow := fun h => h1 (Fin.ext h)
          rw [ite_eq_right h1v, ite_eq_right h1]
          have hmul_len : (gf2FieldMul (llpyIrredBits n) (mNormB r.1 c.1)
              (mNormB as'.nextRow j.1)).length = llpyT n := by
            rw [gf2FieldMul_eq, length_gf2Mod (by omega), hp_len]
          rw [fieldOfBits_gf2Add n (hmNorm_len r.1 r.2 j.1 j.2) hmul_len,
            fieldOfBits_gf2FieldMul, hmNorm_eq r j, hmNorm_eq r c,
            show mNormB as'.nextRow j.1 = mNormB rPiv.1 j.1 from rfl, hmNorm_eq rPiv j,
            sub_eq_add_charTwo]
    · have hbs_eq : bitsRrefStep (llpyIrredBits n) R C bs' c.1 = bs' := by
        unfold bitsRrefStep; dsimp only; rw [hnr_eq, ite_eq_right hnr]
      have has_eq : rrefStep as' c = as' := by
        simp only [rrefStep_eq]; rw [dite_eq_right hnr]
      rw [hbs_eq, has_eq]
      exact ⟨hMlen, hnr_eq, hpiv_eq, hentry⟩
  have hmain : ∀ (k : ℕ) (hk : k ≤ elimCols),
      SimState (fieldOfBits n) (llpyT n)
        ((List.range k).foldl (fun st c => bitsRrefStep (llpyIrredBits n) R C st (min c C)) (M, []))
        ((List.finRange k).foldl
          (fun s c => rrefStep s (Fin.castLE (hk.trans he) c)) ⟨0, mat, []⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hM, rfl, rfl, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.min_eq_left (by omega : k ≤ C)]
      have hfin : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        refine List.ext_getElem (by simp) fun i hi1 _ => ?_
        simp only [List.getElem_finRange]
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik])]; simp
        · have heq : i = k := by simp at hi1; omega
          subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
      rw [hfin, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap_fold :
          ((List.finRange k).map Fin.castSucc).foldl
            (fun s c => rrefStep s (Fin.castLE (hk.trans he) c)) ⟨0, mat, []⟩ =
          (List.finRange k).foldl
            (fun s c => rrefStep s (Fin.castLE ((Nat.le_succ k).trans hk |>.trans he) c))
            ⟨0, mat, []⟩ := by
        clear ih
        suffices ∀ (l : List (Fin k)) (init : RrefState (llpyField n) R C),
            (l.map Fin.castSucc).foldl
              (fun s c => rrefStep s (Fin.castLE (hk.trans he) c)) init =
            l.foldl
              (fun s c =>
                rrefStep s (Fin.castLE ((Nat.le_succ k).trans hk |>.trans he) c)) init from
          this (List.finRange k) ⟨0, mat, []⟩
        intro l; induction l with
        | nil => intro _; rfl
        | cons a l ih' => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih' _
      rw [hmap_fold]
      exact hstep _ _ (Fin.castLE (hk.trans he) (Fin.last k)) (ih ((Nat.le_succ k).trans hk))
  obtain ⟨h1, _, h3, h4⟩ := hmain elimCols le_rfl
  exact ⟨h1, h3, h4⟩

/-- Exact simulation of `matRref` over `ZMod 2` using `p = [false]` (`t = 1`). -/
theorem bitsRref_spec_zmod2 (R C elimCols : ℕ) (he : elimCols ≤ C)
    (M : List Bool) (hM : M.length = R * C) :
    let mat : Fin R → Fin C → ZMod 2 :=
      fun r c => bitToZ2 (M.getD (r.1 * C + c.1) false)
    let bs := bitsRref [false] R C elimCols M
    let as := matRref mat elimCols he
    bs.1.length = R * C ∧
    bs.2 = as.pivots.map (fun p => (p.2 : ℕ)) ∧
    ∀ (r : Fin R) (c : Fin C), bitToZ2 (bs.1.getD (r.1 * C + c.1) false) = as.mat r c := by
  intro mat bs as
  have hdec_slice : ∀ (L : List Bool) (k : ℕ), k < L.length →
      (L.drop k).take 1 = [L.getD k false] := fun L k hk => by
    refine List.ext_getElem (by simp; omega) fun j hj1 _ => ?_
    have hj0 : j = 0 := by simp at hj1; omega
    subst hj0
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hmul1 : ∀ a b : Bool, gf2FieldMul [false] [a] [b] = [a && b] := fun a b => by
    cases a <;> cases b <;> decide
  have hadd1 : ∀ a b : Bool, gf2Add [a] [b] = [xor a b] := fun a b => by
    cases a <;> cases b <;> decide
  have hinv1 : gf2FieldInv [false] [true] = [true] := by decide
  let dec1 : List Bool → ZMod 2 := fun l => bitToZ2 (l.getD 0 false)
  have hstep : ∀ (bs' : List Bool × List ℕ) (as' : RrefState (ZMod 2) R C) (c : Fin C),
      SimState dec1 1 bs' as' →
      SimState dec1 1 (bitsRrefStep [false] R C bs' c.1) (rrefStep as' c) := by
    intro bs' as' c ⟨hMlen, hnr_eq, hpiv_eq, hentry⟩
    by_cases hnr : as'.nextRow < R
    · have hslice_eq : ∀ (r j : ℕ), r < R → j < C →
          matSlice bs'.1 C 1 r j = [bs'.1.getD (r * C + j) false] := fun r j hr hj => by
        unfold matSlice
        rw [mul_one]
        have hr1 : r + 1 ≤ R := hr
        exact hdec_slice bs'.1 (r * C + j) (by rw [hMlen, mul_one]; nlinarith)
      have hfind_eq :
          (List.range R).find?
            (fun r => decide (as'.nextRow ≤ r) && !(matSlice bs'.1 C 1 r c.1 == gf2Zero 1)) =
          (findPivotRow as'.mat as'.nextRow c).map Fin.val := by
        simp only [findPivotRow_eq]
        have hpred : ∀ r ∈ List.range R,
            (decide (as'.nextRow ≤ r) && !(matSlice bs'.1 C 1 r c.1 == gf2Zero 1)) =
            (decide (as'.nextRow ≤ r) &&
              if hr : r < R then decide (as'.mat ⟨r, hr⟩ c ≠ 0) else false) := fun r hr => by
          have hrR : r < R := List.mem_range.mp hr
          rw [dite_eq_left hrR, hslice_eq r c.1 hrR c.2]
          congr 1
          have he := hentry ⟨r, hrR⟩ c
          rw [hslice_eq r c.1 hrR c.2] at he
          rw [← he]
          cases bs'.1.getD (r * C + c.1) false <;> decide
        have hcongr : (List.range R).find?
            (fun r => decide (as'.nextRow ≤ r) && !(matSlice bs'.1 C 1 r c.1 == gf2Zero 1)) =
            (List.range R).find?
              (fun r => decide (as'.nextRow ≤ r) &&
                if hr : r < R then decide (as'.mat ⟨r, hr⟩ c ≠ 0) else false) := by
          suffices ∀ (l : List ℕ) (p₁ p₂ : ℕ → Bool),
              (∀ r ∈ l, p₁ r = p₂ r) → l.find? p₁ = l.find? p₂ from
            this (List.range R) _ _ hpred
          intro l p₁ p₂
          induction l with
          | nil => intro _; rfl
          | cons a l ih =>
            intro hp
            simp only [List.find?_cons, hp a List.mem_cons_self]
            cases p₂ a
            · exact ih fun r hr => hp r (List.mem_cons_of_mem a hr)
            · rfl
        rw [hcongr]
        cases hf : (List.range R).find?
            (fun r => decide (as'.nextRow ≤ r) &&
              if hr : r < R then decide (as'.mat ⟨r, hr⟩ c ≠ 0) else false) with
        | none => rfl
        | some r =>
          have hrR : r < R := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp [hrR]
      cases hfp : findPivotRow as'.mat as'.nextRow c with
      | none =>
        have hbs_eq : bitsRrefStep [false] R C bs' c.1 = bs' := by
          unfold bitsRrefStep; dsimp only
          rw [List.length_singleton, hnr_eq, ite_eq_left hnr, hfind_eq, hfp]
          rfl
        have has_eq : rrefStep as' c = as' := by
          simp only [rrefStep_eq]; rw [dite_eq_left hnr, hfp]
        rw [hbs_eq, has_eq]
        exact ⟨hMlen, hnr_eq, hpiv_eq, hentry⟩
      | some r0 =>
        have hr0_ne : as'.mat r0 c ≠ 0 := (findPivotRow_some_spec hfp).2
        have hr0_bit : bs'.1.getD (r0.1 * C + c.1) false = true := by
          have he := hentry r0 c
          rw [hslice_eq r0.1 c.1 r0.2 c.2] at he
          cases hb : bs'.1.getD (r0.1 * C + c.1) false
          · rw [hb] at he; exact absurd he.symm hr0_ne
          · rfl
        let rPiv : Fin R := ⟨as'.nextRow, hnr⟩
        let mSwapB (r j : ℕ) : List Bool :=
          if r = as'.nextRow then matSlice bs'.1 C 1 r0.1 j
          else if r = r0.1 then matSlice bs'.1 C 1 as'.nextRow j
          else matSlice bs'.1 C 1 r j
        let pivInvB := gf2FieldInv [false] (mSwapB as'.nextRow c.1)
        let mNormB (r j : ℕ) : List Bool :=
          if r = as'.nextRow then gf2FieldMul [false] pivInvB (mSwapB as'.nextRow j)
          else mSwapB r j
        let mElimB (r j : ℕ) : List Bool :=
          if r = as'.nextRow then mNormB as'.nextRow j
          else gf2Add (mNormB r j) (gf2FieldMul [false] (mNormB r c.1) (mNormB as'.nextRow j))
        let mSwapA : Fin R → Fin C → ZMod 2 := fun r j =>
          if r = rPiv then as'.mat r0 j else if r = r0 then as'.mat rPiv j else as'.mat r j
        let mNormA : Fin R → Fin C → ZMod 2 := fun r j =>
          if r = rPiv then (mSwapA rPiv c)⁻¹ * mSwapA rPiv j else mSwapA r j
        let mElimA : Fin R → Fin C → ZMod 2 := fun r j =>
          if r = rPiv then mNormA rPiv j else mNormA r j - mNormA r c * mNormA rPiv j
        have hbs_eq : bitsRrefStep [false] R C bs' c.1 = (matBuild R C mElimB, bs'.2 ++ [c.1]) := by
          unfold bitsRrefStep; dsimp only
          rw [List.length_singleton, hnr_eq, ite_eq_left hnr, hfind_eq, hfp]
          rfl
        have has_eq : rrefStep as' c = ⟨as'.nextRow + 1, mElimA, as'.pivots ++ [(rPiv, c)]⟩ := by
          rw [rrefStep_eq, dite_eq_left hnr, hfp]
        rw [hbs_eq, has_eq]
        have hpiv_true : pivInvB = [true] := by
          dsimp only [pivInvB, mSwapB]
          rw [ite_eq_left rfl, hslice_eq r0.1 c.1 r0.2 c.2, hr0_bit, hinv1]
        have hmSwap_eq : ∀ (r : ℕ) (hr : r < R) (j : ℕ) (hj : j < C),
            mSwapB r j = [z2ToBit (mSwapA ⟨r, hr⟩ ⟨j, hj⟩)] := fun r hr j hj => by
          dsimp only [mSwapB, mSwapA]
          by_cases h1 : r = as'.nextRow
          · have hf1 : (⟨r, hr⟩ : Fin R) = rPiv := Fin.ext h1
            rw [ite_eq_left h1, ite_eq_left hf1, hslice_eq r0.1 j r0.2 hj]
            have he := hentry r0 ⟨j, hj⟩
            rw [hslice_eq r0.1 j r0.2 hj] at he
            simp [dec1, ← he]
          · have hf1 : (⟨r, hr⟩ : Fin R) ≠ rPiv := fun h => h1 (congrArg Fin.val h)
            by_cases h2 : r = r0.1
            · have hf2 : (⟨r, hr⟩ : Fin R) = r0 := Fin.ext h2
              rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hf1, ite_eq_left hf2,
                hslice_eq as'.nextRow j hnr hj]
              have he := hentry rPiv ⟨j, hj⟩
              rw [hslice_eq as'.nextRow j hnr hj] at he
              simp [dec1, ← he]
            · have hf2 : (⟨r, hr⟩ : Fin R) ≠ r0 := fun h => h2 (congrArg Fin.val h)
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hf1, ite_eq_right hf2,
                hslice_eq r j hr hj]
              have he := hentry ⟨r, hr⟩ ⟨j, hj⟩
              rw [hslice_eq r j hr hj] at he
              simp [dec1, ← he]
        have hr0_one : mSwapA rPiv c = 1 := by
          have : mSwapA rPiv c = as'.mat r0 c := by simp [mSwapA]
          rw [this]
          have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          exact h2 _ hr0_ne
        have hmNorm_eq : ∀ (r : ℕ) (hr : r < R) (j : ℕ) (hj : j < C),
            mNormB r j = [z2ToBit (mNormA ⟨r, hr⟩ ⟨j, hj⟩)] := fun r hr j hj => by
          dsimp only [mNormB, mNormA]
          by_cases h1 : r = as'.nextRow
          · have hf1 : (⟨r, hr⟩ : Fin R) = rPiv := Fin.ext h1
            rw [ite_eq_left h1, ite_eq_left hf1, hpiv_true, hmSwap_eq as'.nextRow hnr j hj]
            simp [hmul1, hr0_one, rPiv]
          · have hf1 : (⟨r, hr⟩ : Fin R) ≠ rPiv := fun h => h1 (congrArg Fin.val h)
            rw [ite_eq_right h1, ite_eq_right hf1, hmSwap_eq r hr j hj]
        have hmElim_len : ∀ r < R, ∀ j < C, (mElimB r j).length = 1 := fun r hr j hj => by
          dsimp only [mElimB]
          split_ifs
          · rw [hmNorm_eq as'.nextRow hnr j hj]; rfl
          · rw [hmNorm_eq r hr j hj, hmNorm_eq r hr c.1 c.2, hmNorm_eq as'.nextRow hnr j hj,
              hmul1, hadd1]; rfl
        refine ⟨length_matBuild hmElim_len, by simp [hnr_eq], by simp [hpiv_eq], fun r j => ?_⟩
        dsimp only
        rw [matSlice_matBuild hmElim_len r.2 j.2]
        dsimp only [mElimB, mElimA]
        by_cases h1 : r = rPiv
        · subst h1
          rw [ite_eq_left rfl, ite_eq_left rfl, hmNorm_eq as'.nextRow hnr j.1 j.2]
          simp [dec1, rPiv]
        · have h1v : r.1 ≠ as'.nextRow := fun h => h1 (Fin.ext h)
          rw [ite_eq_right h1v, ite_eq_right h1, hmNorm_eq r.1 r.2 j.1 j.2,
            hmNorm_eq r.1 r.2 c.1 c.2, hmNorm_eq as'.nextRow hnr j.1 j.2, hmul1, hadd1]
          simp only [dec1, List.getD_cons_zero, bitToZ2_xor, bitToZ2_and, bitToZ2_z2ToBit,
            sub_eq_add_charTwo, rPiv]
    · have hbs_eq : bitsRrefStep [false] R C bs' c.1 = bs' := by
        unfold bitsRrefStep; dsimp only; rw [hnr_eq, ite_eq_right hnr]
      have has_eq : rrefStep as' c = as' := by
        simp only [rrefStep_eq]; rw [dite_eq_right hnr]
      rw [hbs_eq, has_eq]
      exact ⟨hMlen, hnr_eq, hpiv_eq, hentry⟩
  have hmain : ∀ (k : ℕ) (hk : k ≤ elimCols),
      SimState dec1 1
        ((List.range k).foldl (fun st c => bitsRrefStep [false] R C st (min c C)) (M, []))
        ((List.finRange k).foldl
          (fun s c => rrefStep s (Fin.castLE (hk.trans he) c)) ⟨0, mat, []⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simpa using hM, rfl, rfl, fun r c => ?_⟩
      simp only [List.range_zero, List.foldl_nil, List.finRange_zero]
      unfold matSlice
      have hr1 : r.1 + 1 ≤ R := r.2
      have hc1 : c.1 < C := c.2
      rw [mul_one, hdec_slice M (r.1 * C + c.1) (by rw [hM]; nlinarith)]
      rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.min_eq_left (by omega : k ≤ C)]
      have hfin : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
        refine List.ext_getElem (by simp) fun i hi1 _ => ?_
        simp only [List.getElem_finRange]
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik])]; simp
        · have heq : i = k := by simp at hi1; omega
          subst heq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]
      rw [hfin, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmap_fold :
          ((List.finRange k).map Fin.castSucc).foldl
            (fun s c => rrefStep s (Fin.castLE (hk.trans he) c)) ⟨0, mat, []⟩ =
          (List.finRange k).foldl
            (fun s c => rrefStep s (Fin.castLE ((Nat.le_succ k).trans hk |>.trans he) c))
            ⟨0, mat, []⟩ := by
        clear ih
        suffices ∀ (l : List (Fin k)) (init : RrefState (ZMod 2) R C),
            (l.map Fin.castSucc).foldl
              (fun s c => rrefStep s (Fin.castLE (hk.trans he) c)) init =
            l.foldl
              (fun s c =>
                rrefStep s (Fin.castLE ((Nat.le_succ k).trans hk |>.trans he) c)) init from
          this (List.finRange k) ⟨0, mat, []⟩
        intro l; induction l with
        | nil => intro _; rfl
        | cons a l ih' => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih' _
      rw [hmap_fold]
      exact hstep _ _ (Fin.castLE (hk.trans he) (Fin.last k)) (ih ((Nat.le_succ k).trans hk))
  obtain ⟨h1, _, h3, h4⟩ := hmain elimCols le_rfl
  have hlen' : bs.1.length = R * C := by simpa [bs, bitsRref] using h1
  refine ⟨hlen', h3, fun r c => ?_⟩
  have h4' : dec1 (matSlice bs.1 C 1 r.1 c.1) = as.mat r c := h4 r c
  unfold matSlice at h4'
  have hr1 : r.1 + 1 ≤ R := r.2
  have hc1 : c.1 < C := c.2
  rw [mul_one, hdec_slice bs.1 (r.1 * C + c.1) (by rw [hlen']; nlinarith)] at h4'
  exact h4'

/-! ### 3. Polynomial-Time Certificate for `bitsRref` -/

theorem computableInPolyTime_matSlice {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List Bool} {C t r c : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encBits)
    (hC : ComputableInPolyTime C encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => matSlice (M x) (C x) (t x) (r x) (c x)) encIn encBits := by
  unfold matSlice
  have hoff : ComputableInPolyTime (fun x => (r x * C x + c x) * t x) encIn encUnary := by
    fun_prop
  have hdrop := ComputableInPolyTime.bitsDropWithInput hM hoff
  have htk : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.take p.2)
      (encPair encBits encUnary) encBits := by fun_prop
  exact htk.comp (hdrop.prod ht)

theorem computableInPolyTime_gf2FieldInv :
    ComputableInPolyTime (fun q : List Bool × List Bool => gf2FieldInv q.1 q.2)
      (encPair encBits encBits) encBits := by
  have hp := ComputableInPolyTime.fst encBits encBits
  have ht : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length)
      (encPair encBits encBits) encUnary := ComputableInPolyTime.length_bits.comp hp
  have hexp : ComputableInPolyTime (fun q : List Bool × List Bool => 2 ^ q.1.length - 2)
      (encPair encBits encBits) encNat :=
    ComputableInPolyTime.binary_sub.comp
      ((ComputableInPolyTime.binary_two_pow.comp ht).prod (ComputableInPolyTime.const 2))
  exact computableInPolyTime_gf2FieldPow.comp (ComputableInPolyTime.id'.prod hexp)

private def bitsRrefSwap (p : List Bool) (C : ℕ) (st : List Bool × List ℕ) (r0 r j : ℕ) :
    List Bool :=
  if r = st.2.length then matSlice st.1 C p.length r0 j
  else if r = r0 then matSlice st.1 C p.length st.2.length j
  else matSlice st.1 C p.length r j

private def bitsRrefNorm (p : List Bool) (C : ℕ) (st : List Bool × List ℕ) (c r0 r j : ℕ) :
    List Bool :=
  if r = st.2.length then
    gf2FieldMul p (gf2FieldInv p (bitsRrefSwap p C st r0 st.2.length c))
      (bitsRrefSwap p C st r0 st.2.length j)
  else bitsRrefSwap p C st r0 r j

private def bitsRrefElim (p : List Bool) (C : ℕ) (st : List Bool × List ℕ) (c r0 r j : ℕ) :
    List Bool :=
  if r = st.2.length then bitsRrefNorm p C st c r0 st.2.length j
  else gf2Add (bitsRrefNorm p C st c r0 r j)
    (gf2FieldMul p (bitsRrefNorm p C st c r0 r c) (bitsRrefNorm p C st c r0 st.2.length j))

private theorem computableInPolyTime_bitsRrefSwap :
    ComputableInPolyTime
      (fun u : ((((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
        bitsRrefSwap u.1.1.1.1.1 u.1.1.1.1.2.2 u.1.1.1.2 u.1.2 u.2.1 u.2.2)
      (encPair (encPair (encPair (encPair (encPair encBits (encPair encUnary encUnary))
        (encPair encBits (encList encUnary))) encUnary) encUnary) (encPair encUnary encUnary))
      encBits := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encSt := encPair encBits (encList encUnary)
  let encQ := encPair (encPair encPar encSt) encUnary
  let encQR := encPair encQ encUnary
  have hu1 := ComputableInPolyTime.fst encQR (encPair encUnary encUnary)
  have hu2 := ComputableInPolyTime.snd encQR (encPair encUnary encUnary)
  have hq' := (ComputableInPolyTime.fst encQ encUnary).comp hu1
  have hr0' := (ComputableInPolyTime.snd encQ encUnary).comp hu1
  have hr' := (ComputableInPolyTime.fst encUnary encUnary).comp hu2
  have hj' := (ComputableInPolyTime.snd encUnary encUnary).comp hu2
  have hq1' := (ComputableInPolyTime.fst (encPair encPar encSt) encUnary).comp hq'
  have hpar' := (ComputableInPolyTime.fst encPar encSt).comp hq1'
  have hst' := (ComputableInPolyTime.snd encPar encSt).comp hq1'
  have hp' := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hpar'
  have hC' := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hpar')
  have hM' := (ComputableInPolyTime.fst encBits (encList encUnary)).comp hst'
  have ht' : ComputableInPolyTime _ _ encUnary := ComputableInPolyTime.length_bits.comp hp'
  have hnr' : ComputableInPolyTime _ _ encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      ((ComputableInPolyTime.snd encBits (encList encUnary)).comp hst')
  have hs1 := computableInPolyTime_matSlice hM' hC' ht' hr0' hj'
  have hs2 := computableInPolyTime_matSlice hM' hC' ht' hnr' hj'
  have hs3 := computableInPolyTime_matSlice hM' hC' ht' hr' hj'
  have heq1 := hr'.decide_eq' hnr'
  have heq2 := hr'.decide_eq' hr0'
  exact (heq1.ite' hs1 (heq2.ite' hs2 hs3)).of_enc_eq fun u => by
    simp only [Function.comp_def, decide_eq_true_eq, bitsRrefSwap]

private theorem computableInPolyTime_bitsRrefNorm :
    ComputableInPolyTime
      (fun u : ((((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
        bitsRrefNorm u.1.1.1.1.1 u.1.1.1.1.2.2 u.1.1.1.2 u.1.1.2 u.1.2 u.2.1 u.2.2)
      (encPair (encPair (encPair (encPair (encPair encBits (encPair encUnary encUnary))
        (encPair encBits (encList encUnary))) encUnary) encUnary) (encPair encUnary encUnary))
      encBits := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encSt := encPair encBits (encList encUnary)
  let encQ := encPair (encPair encPar encSt) encUnary
  let encQR := encPair encQ encUnary
  have hqr1 := ComputableInPolyTime.fst encQ encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
  have hc := ComputableInPolyTime.snd (encPair encPar encSt) encUnary
  have hp := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp
    ((ComputableInPolyTime.fst encPar encSt).comp hq1)
  have hnr : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      ((ComputableInPolyTime.snd encBits (encList encUnary)).comp
        ((ComputableInPolyTime.snd encPar encSt).comp hq1))
  have hpivInv : ComputableInPolyTime
      (fun qr : (((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ =>
        gf2FieldInv qr.1.1.1.1
          (bitsRrefSwap qr.1.1.1.1 qr.1.1.1.2.2 qr.1.1.2 qr.2 qr.1.1.2.2.length qr.1.2))
      encQR encBits :=
    (computableInPolyTime_gf2FieldInv.comp
      ((hp.comp hqr1).prod (computableInPolyTime_bitsRrefSwap.comp
        (ComputableInPolyTime.id'.prod ((hnr.comp hqr1).prod (hc.comp hqr1)))))).of_enc_eq
      fun _ => by simp only [Function.comp_def]
  have hu1 := ComputableInPolyTime.fst encQR (encPair encUnary encUnary)
  have hu2 := ComputableInPolyTime.snd encQR (encPair encUnary encUnary)
  have hq' := hqr1.comp hu1
  have hr' := (ComputableInPolyTime.fst encUnary encUnary).comp hu2
  have hj' := (ComputableInPolyTime.snd encUnary encUnary).comp hu2
  have heq := hr'.decide_eq' (hnr.comp hq')
  have hrow_nr := computableInPolyTime_bitsRrefSwap.comp (hu1.prod ((hnr.comp hq').prod hj'))
  have hscaled := computableInPolyTime_gf2FieldMul.comp
    ((hp.comp hq').prod ((hpivInv.comp hu1).prod hrow_nr))
  exact (heq.ite' hscaled computableInPolyTime_bitsRrefSwap).of_enc_eq fun u => by
    simp only [Function.comp_def, decide_eq_true_eq, bitsRrefNorm]

private theorem computableInPolyTime_bitsRrefElim :
    ComputableInPolyTime
      (fun u : ((((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
        bitsRrefElim u.1.1.1.1.1 u.1.1.1.1.2.2 u.1.1.1.2 u.1.1.2 u.1.2 u.2.1 u.2.2)
      (encPair (encPair (encPair (encPair (encPair encBits (encPair encUnary encUnary))
        (encPair encBits (encList encUnary))) encUnary) encUnary) (encPair encUnary encUnary))
      encBits := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encSt := encPair encBits (encList encUnary)
  let encQ := encPair (encPair encPar encSt) encUnary
  let encQR := encPair encQ encUnary
  have hu1 := ComputableInPolyTime.fst encQR (encPair encUnary encUnary)
  have hu2 := ComputableInPolyTime.snd encQR (encPair encUnary encUnary)
  have hq' := (ComputableInPolyTime.fst encQ encUnary).comp hu1
  have hr' := (ComputableInPolyTime.fst encUnary encUnary).comp hu2
  have hj' := (ComputableInPolyTime.snd encUnary encUnary).comp hu2
  have hq1' := (ComputableInPolyTime.fst (encPair encPar encSt) encUnary).comp hq'
  have hc' := (ComputableInPolyTime.snd (encPair encPar encSt) encUnary).comp hq'
  have hp' := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp
    ((ComputableInPolyTime.fst encPar encSt).comp hq1')
  have hnr' : ComputableInPolyTime _ _ encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      ((ComputableInPolyTime.snd encBits (encList encUnary)).comp
        ((ComputableInPolyTime.snd encPar encSt).comp hq1'))
  have heq := hr'.decide_eq' hnr'
  have hnr_j := computableInPolyTime_bitsRrefNorm.comp (hu1.prod (hnr'.prod hj'))
  have hr_c := computableInPolyTime_bitsRrefNorm.comp (hu1.prod (hr'.prod hc'))
  have hmul := computableInPolyTime_gf2FieldMul.comp (hp'.prod (hr_c.prod hnr_j))
  have hsub := computableInPolyTime_gf2Add.comp (computableInPolyTime_bitsRrefNorm.prod hmul)
  exact (heq.ite' hnr_j hsub).of_enc_eq fun u => by
    simp only [Function.comp_def, decide_eq_true_eq, bitsRrefElim]

private def bitsRrefSomeBranch
    (q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) (r0 : ℕ) :
    List Bool × List ℕ :=
  (matBuild q.1.1.2.1 q.1.1.2.2 (bitsRrefElim q.1.1.1 q.1.1.2.2 q.1.2 q.2 r0),
    q.1.2.2 ++ [q.2])

private theorem bitsRrefStep_eq_elim (p : List Bool) (R C : ℕ) (st : List Bool × List ℕ) (c : ℕ) :
    bitsRrefStep p R C st c =
      if st.2.length < R then
        ((List.range R).find? fun r =>
          decide (st.2.length ≤ r) &&
            !(matSlice st.1 C p.length r c == gf2Zero p.length)).elim st
          (bitsRrefSomeBranch (((p, (R, C)), st), c))
      else st := by
  unfold bitsRrefStep bitsRrefSomeBranch
  by_cases h1 : st.2.length < R
  · rw [ite_eq_left h1, ite_eq_left h1]
    cases (List.range R).find? fun r =>
      decide (st.2.length ≤ r) &&
        !(matSlice st.1 C p.length r c == gf2Zero p.length) with
    | none => rfl
    | some r0 =>
      refine Prod.ext (congrArg (matBuild R C) (funext fun r => funext fun j => ?_)) rfl
      let mSwap (r' j' : ℕ) : List Bool :=
        if r' = st.2.length then matSlice st.1 C p.length r0 j'
        else if r' = r0 then matSlice st.1 C p.length st.2.length j'
        else matSlice st.1 C p.length r' j'
      have hswap : ∀ r' j', mSwap r' j' = bitsRrefSwap p C st r0 r' j' := fun _ _ => rfl
      let mNorm (r' j' : ℕ) : List Bool :=
        if r' = st.2.length then
          gf2FieldMul p (gf2FieldInv p (mSwap st.2.length c)) (mSwap st.2.length j')
        else mSwap r' j'
      have hnorm : ∀ r' j', mNorm r' j' = bitsRrefNorm p C st c r0 r' j' := fun r' j' => by
        dsimp only [mNorm]
        rw [bitsRrefNorm]
        by_cases hr : r' = st.2.length
        · rw [ite_eq_left hr, ite_eq_left hr, hswap, hswap]
        · rw [ite_eq_right hr, ite_eq_right hr, hswap]
      change (if r = st.2.length then mNorm st.2.length j
        else gf2Add (mNorm r j) (gf2FieldMul p (mNorm r c) (mNorm st.2.length j))) =
        bitsRrefElim p C st c r0 r j
      rw [bitsRrefElim]
      by_cases hr : r = st.2.length
      · rw [ite_eq_left hr, ite_eq_left hr, hnorm]
      · rw [ite_eq_right hr, ite_eq_right hr, hnorm, hnorm, hnorm]
  · rw [ite_eq_right h1, ite_eq_right h1]

private theorem computableInPolyTime_bitsRrefFind :
    ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ =>
        (List.range q.1.1.2.1).find? fun r =>
          decide (q.1.2.2.length ≤ r) &&
            !(matSlice q.1.2.1 q.1.1.2.2 q.1.1.1.length r q.2 == gf2Zero q.1.1.1.length))
      (encPair (encPair (encPair encBits (encPair encUnary encUnary))
        (encPair encBits (encList encUnary))) encUnary)
      (encOption encUnary) := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encSt := encPair encBits (encList encUnary)
  let encQ := encPair (encPair encPar encSt) encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
  have hc := ComputableInPolyTime.snd (encPair encPar encSt) encUnary
  have hpar := (ComputableInPolyTime.fst encPar encSt).comp hq1
  have hst := (ComputableInPolyTime.snd encPar encSt).comp hq1
  have hp := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hpar
  have hRC := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hpar
  have hR : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => q.1.1.2.1)
      encQ encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hRC
  have hC := (ComputableInPolyTime.snd encUnary encUnary).comp hRC
  have hM := (ComputableInPolyTime.fst encBits (encList encUnary)).comp hst
  have hpivs := (ComputableInPolyTime.snd encBits (encList encUnary)).comp hst
  have ht : ComputableInPolyTime _ encQ encUnary := ComputableInPolyTime.length_bits.comp hp
  have hnr : ComputableInPolyTime _ encQ encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hpivs
  have hz : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => gf2Zero q.1.1.1.length)
      encQ encBits :=
    (by simp only [gf2Zero_eq]; fun_prop :
      ComputableInPolyTime (fun t => gf2Zero t) encUnary encBits).comp ht
  have hpred : ComputableInPolyTime
      (fun s : (((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ =>
        decide (s.1.1.2.2.length ≤ s.2) &&
          !(matSlice s.1.1.2.1 s.1.1.1.2.2 s.1.1.1.1.length s.2 s.1.2 ==
            gf2Zero s.1.1.1.1.length))
      (encPair encQ encUnary) encBool := by
    have hs1 := ComputableInPolyTime.fst encQ encUnary
    have hr := ComputableInPolyTime.snd encQ encUnary
    have hle := ComputableInPolyTime.unary_le.comp ((hnr.comp hs1).prod hr)
    have hsl := computableInPolyTime_matSlice (hM.comp hs1) (hC.comp hs1) (ht.comp hs1) hr
      (hc.comp hs1)
    have hne := ComputableInPolyTime.bool_not.comp (hsl.beq (hz.comp hs1))
    exact ComputableInPolyTime.bool_and.comp (hle.prod hne)
  exact computableInPolyTime_findFirst_range hR hpred

private theorem computableInPolyTime_bitsRrefMatBuild :
    ComputableInPolyTime
      (fun qr : (((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ =>
        matBuild qr.1.1.1.2.1 qr.1.1.1.2.2
          (bitsRrefElim qr.1.1.1.1 qr.1.1.1.2.2 qr.1.1.2 qr.1.2 qr.2))
      (encPair (encPair (encPair (encPair encBits (encPair encUnary encUnary))
        (encPair encBits (encList encUnary))) encUnary) encUnary)
      encBits := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encSt := encPair encBits (encList encUnary)
  let encQ := encPair (encPair encPar encSt) encUnary
  let encQR := encPair encQ encUnary
  have hqr1 := ComputableInPolyTime.fst encQ encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
  have hpar := (ComputableInPolyTime.fst encPar encSt).comp hq1
  have hRC := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hpar
  have hR := (ComputableInPolyTime.fst encUnary encUnary).comp hRC
  have hC := (ComputableInPolyTime.snd encUnary encUnary).comp hRC
  have hrowBuild : ComputableInPolyTime
      (fun v : ((((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ =>
        (List.range v.1.1.1.1.2.2).flatMap fun j =>
          bitsRrefElim v.1.1.1.1.1 v.1.1.1.1.2.2 v.1.1.1.2 v.1.1.2 v.1.2 v.2 j)
      (encPair encQR encUnary) (encList encBool) := by
    let encV := encPair encQR encUnary
    have hv1 := ComputableInPolyTime.fst encQR encUnary
    have hcell : ComputableInPolyTime
        (fun w : (((((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
          bitsRrefElim w.1.1.1.1.1.1 w.1.1.1.1.1.2.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2)
        (encPair encV encUnary) (encList encBool) :=
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp
        (computableInPolyTime_bitsRrefElim.comp
          (((ComputableInPolyTime.fst encV encUnary).fst').prod
            (((ComputableInPolyTime.fst encV encUnary).snd').prod
              (ComputableInPolyTime.snd encV encUnary))))).of_enc_eq
        fun _ => by simp only [Function.comp_def]
    exact ComputableInPolyTime.flatMapWith hcell ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hC.comp (hqr1.comp hv1)))
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.flatMapWith hrowBuild ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hR.comp hqr1)))).of_enc_eq
    fun _ => congrArg encBits (by simp only [Function.comp_def, matBuild])

theorem computableInPolyTime_bitsRrefStep :
    ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ =>
        bitsRrefStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encBits (encPair encUnary encUnary))
        (encPair encBits (encList encUnary))) encUnary)
      (encPair encBits (encList encUnary)) := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encSt := encPair encBits (encList encUnary)
  let encQ := encPair (encPair encPar encSt) encUnary
  let encQR := encPair encQ encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
  have hc : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd (encPair encPar encSt) encUnary
  have hst : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => q.1.2) encQ encSt :=
    (ComputableInPolyTime.snd encPar encSt).comp hq1
  have hR : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => q.1.1.2.1) encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp
        ((ComputableInPolyTime.fst encPar encSt).comp hq1))
  have hpivs : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => q.1.2.2)
      encQ (encList encUnary) :=
    (ComputableInPolyTime.snd encBits (encList encUnary)).comp hst
  have hnr : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ => q.1.2.2.length)
      encQ encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hpivs
  have hqr1 := ComputableInPolyTime.fst encQ encUnary
  have hpivs' : ComputableInPolyTime
      (fun qr : (((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ =>
        qr.1.1.2.2 ++ [qr.1.2])
      encQR (encList encUnary) :=
    (ComputableInPolyTime.listAppend encUnary).comp
      ((hpivs.comp hqr1).prod
        ((ComputableInPolyTime.cons encUnary).comp
          ((hc.comp hqr1).prod (ComputableInPolyTime.const []))))
  have hsomeBranch : ComputableInPolyTime
      (fun p : ((((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ) × ℕ) =>
        bitsRrefSomeBranch p.1 p.2)
      (encPair encQ encUnary) encSt :=
    (computableInPolyTime_bitsRrefMatBuild.prod hpivs').of_enc_eq fun _ => rfl
  have hbody := ComputableInPolyTime.optionElimWithInput
    (encA := encQ) (encB := encUnary) (encC := encSt) (body := bitsRrefSomeBranch)
    computableInPolyTime_bitsRrefFind hst hsomeBranch
  have hlt : ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × (List Bool × List ℕ)) × ℕ =>
        decide (q.1.2.2.length < q.1.1.2.1))
      encQ encBool :=
    ComputableInPolyTime.unary_lt.comp (hnr.prod hR)
  refine (hlt.ite' hbody hst).of_enc_eq fun s => congrArg encSt ?_
  rw [bitsRrefStep_eq_elim]
  simp only [decide_eq_true_eq]

private theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ a ∈ l, f a ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    omega

private theorem length_matBuild_le {R C t : ℕ} {f : ℕ → ℕ → List Bool}
    (hf : ∀ r < R, ∀ c < C, (f r c).length ≤ t) :
    (matBuild R C f).length ≤ R * C * t := by
  unfold matBuild
  rw [List.length_flatMap]
  have hrow : ∀ r ∈ List.range R, ((List.range C).flatMap fun c => f r c).length ≤ C * t := by
    intro r hr
    rw [List.length_flatMap]
    have h1 := list_sum_map_le (List.range C) (fun c => (f r c).length) t fun c hc =>
      hf r (List.mem_range.mp hr) c (List.mem_range.mp hc)
    simpa [List.length_range] using h1
  have h2 := list_sum_map_le (List.range R)
    (fun r => ((List.range C).flatMap fun c => f r c).length) (C * t) hrow
  simpa [List.length_range, mul_assoc] using h2

theorem computableInPolyTime_bitsRref :
    ComputableInPolyTime
      (fun q : ((List Bool × (ℕ × ℕ)) × ℕ) × List Bool =>
        bitsRref q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encBits (encPair encUnary encUnary)) encUnary) encBits)
      (encPair encBits (encList encUnary)) := by
  let encPar := encPair encBits (encPair encUnary encUnary)
  let encQ := encPair (encPair encPar encUnary) encBits
  let encSt := encPair encBits (encList encUnary)
  have hq1 := ComputableInPolyTime.fst (encPair encPar encUnary) encBits
  have hM := ComputableInPolyTime.snd (encPair encPar encUnary) encBits
  have hpar := (ComputableInPolyTime.fst encPar encUnary).comp hq1
  have helim := (ComputableInPolyTime.snd encPar encUnary).comp hq1
  have hp := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hpar
  have hRC := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hpar
  have hR := (ComputableInPolyTime.fst encUnary encUnary).comp hRC
  have hC := (ComputableInPolyTime.snd encUnary encUnary).comp hRC
  have ht : ComputableInPolyTime _ encQ encUnary := ComputableInPolyTime.length_bits.comp hp
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (encB := encSt)
    (par := fun q : ((List Bool × (ℕ × ℕ)) × ℕ) × List Bool => q.1.1)
    (list := fun q => List.range q.1.2)
    (init := fun q => (q.2, []))
    (step := fun par st c => bitsRrefStep par.1 par.2.1 par.2.2 st (min c (par.2.2)))
    hpar
    (by fun_prop : ComputableInPolyTime (fun q : ((List Bool × (ℕ × ℕ)) × ℕ) × List Bool =>
      List.range q.1.2) encQ (encList encUnary))
    (hM.prod (ComputableInPolyTime.const []))
    (by
      let encS := encPair (encPair encPar encSt) encUnary
      have hs1 := ComputableInPolyTime.fst (encPair encPar encSt) encUnary
      have hs2 := ComputableInPolyTime.snd (encPair encPar encSt) encUnary
      have hC' := (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp
          ((ComputableInPolyTime.fst encPar encSt).comp hs1))
      exact computableInPolyTime_bitsRrefStep.comp
        (hs1.prod (ComputableInPolyTime.unary_min.comp (hs2.prod hC'))))
    (growth := fun q => 2 * (q.1.1.2.1 * q.1.1.2.2 * (q.1.1.1.length + 1) + q.2.length) +
      2 * (q.1.1.2.2 + 2) + 10)
    (by
      have hMl := ComputableInPolyTime.length_bits.comp hM
      fun_prop : ComputableInPolyTime
        (fun q : ((List Bool × (ℕ × ℕ)) × ℕ) × List Bool =>
          2 * (q.1.1.2.1 * q.1.1.2.2 * (q.1.1.1.length + 1) + q.2.length) +
            2 * (q.1.1.2.2 + 2) + 10) encQ encUnary).polyBounded
    (fun q st c _ => by
      simp only [encSt, length_encPair, encBits_apply]
      unfold bitsRrefStep
      dsimp only
      by_cases hlt : st.2.length < q.1.1.2.1
      · rw [ite_eq_left hlt]
        cases hfp : (List.range q.1.1.2.1).find? _ with
        | none => dsimp only; exact Nat.le_add_right _ _
        | some r0 =>
          dsimp only
          have hcombine : ∀ (a : List Bool) (b : List ℕ),
              a.length ≤ q.1.1.2.1 * q.1.1.2.2 * (q.1.1.1.length + 1) →
              (encList encUnary b).length ≤
                (encList encUnary st.2).length + 2 * (q.1.1.2.2 + 2) →
              2 * a.length + 1 + (encList encUnary b).length ≤
                2 * st.1.length + 1 + (encList encUnary st.2).length +
                  (2 * (q.1.1.2.1 * q.1.1.2.2 * (q.1.1.1.length + 1) + q.2.length) +
                    2 * (q.1.1.2.2 + 2) + 10) := fun _ _ ha hb => by omega
          apply hcombine
          · apply length_matBuild_le
            intro r _ j _
            have hslice_le : ∀ a b, (matSlice st.1 q.1.1.2.2 q.1.1.1.length a b).length ≤
                q.1.1.1.length + 1 := fun a b =>
              Nat.le_succ_of_le (List.length_take_le _ _)
            have hmul_le : ∀ u v, (gf2FieldMul q.1.1.1 u v).length ≤ q.1.1.1.length + 1 := by
              intro u v
              cases h0 : q.1.1.1.length with
              | zero =>
                have hn := List.eq_nil_of_length_eq_zero h0
                rw [gf2FieldMul_eq, gf2Mod_eq, hn]
                have hlen_nil : ∀ (l init : List Bool), init.length ≤ 1 →
                    (l.foldl (gf2ModStep []) init).length ≤ 1 := by
                  intro l
                  induction l with
                  | nil => intro init h; exact h
                  | cons b l ih =>
                    intro init _
                    apply ih
                    simp only [gf2ModStep_eq]
                    split_ifs <;> simp [length_gf2Add]
                exact hlen_nil _ _ (by simp)
              | succ d =>
                rw [gf2FieldMul_eq, length_gf2Mod (by omega), h0]
                omega
            by_cases h1 : r = st.2.length
            · rw [ite_eq_left h1, ite_eq_left rfl]; exact hmul_le _ _
            · simp only [h1, ↓reduceIte, length_gf2Add]
              split_ifs <;> exact hslice_le _ _
          · simp only [encList_append, List.length_append, encList_cons, encList_nil,
              List.length_nil, encUnary_apply, List.length_replicate, length_frame]
            have := Nat.min_le_right c q.1.1.2.2
            omega
      · rw [ite_eq_right hlt]; exact Nat.le_add_right _ _)
  exact hfold.of_enc_eq fun _ => rfl

end LLPY

end Papers.arxiv_2504_19470
