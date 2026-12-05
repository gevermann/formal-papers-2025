module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.IntegerPreprocess

/-!
# Baby-Steps-Giant-Steps Modular Interval Products for Integer Factoring

This module formalizes Section 5.2 (Lemma 5.4) and Appendix A.2 of Chris Umans and Siki Wang,
`arXiv:2511.10851`, proving the `ZMod d` bivariate difference-product bridge to
`PaperLib.Polynomial.fastBivariateDiffProd` and constructing `intBsgsIntervalProg`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.zmodBivDiffProd_eq_fastBivariateDiffProd_val`,
  `Papers.arxiv_2511_10851.zmodBivDiffProd_map_mod_eq_prod_mod`: algebraic equivalence between
  structured `zmodBivDiffProd`, `PaperLib.Polynomial.fastBivariateDiffProd`, and exact `ℕ` products
  modulo `d`.
* `Papers.arxiv_2511_10851.intDiffSeq`, `Papers.arxiv_2511_10851.intDiffSeq1`,
  `Papers.arxiv_2511_10851.strongDivisorPair_intDiffSeq1_bounds`,
  `Papers.arxiv_2511_10851.strongDivisorPair_dvd_prod_intDiffSeq1`: `0`/`1`-indexed difference
  sequences and divisibility coverage under `IsStrongDivisorPair`.
* `Papers.arxiv_2511_10851.intBsgsIntervalProg`,
  `Papers.arxiv_2511_10851.intBsgsIntervalProg_eval`,
  `Papers.arxiv_2511_10851.intBsgsIntervalProg_bitCost_le`,
  `Papers.arxiv_2511_10851.intBsgsIntervalProg_bitCost_strongDivisorPair`: baby-steps-giant-steps
  modular interval products over `ZMod d` (`\label{lem:int_bsgs}`, Appendix A.2).

-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Papers.arxiv_2511_10851.Computability ULift
open scoped BigOperators

/-! ### Section 3: Modular Difference Products & Baby-Steps-Giant-Steps (Lemma 5.4) -/

private def zmodDiffProd1 (d : ℕ) (sSlice : List ℕ) (tMod : ℕ) : ZMod d :=
  (sSlice.map fun (x : ℕ) ↦ (x : ZMod d) - (tMod : ZMod d)).prod

private def zmodDiffProd2 (d : ℕ) (sMods tMods : List ℕ) : ZMod d :=
  (sMods.map fun (x : ℕ) ↦ (tMods.map fun (y : ℕ) ↦ (x : ZMod d) - (y : ZMod d)).prod).prod

private lemma zmodBivDiffProd_of_ne_zero {d : ℕ} (hd : d ≠ 0) (sPts tPts : List ℕ) :
    zmodBivDiffProd d sPts tPts = (zmodDiffProd2 d sPts tPts).val := by
  have hm : ∀ l : List ℕ, (do let a ← l; pure (a : ZMod d)) = l.map Nat.cast := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
  have h1 : zmodDiffProd2 d sPts tPts =
      ((do let a ← sPts; pure (a : ZMod d)).map fun s ↦
        ((do let a ← tPts; pure (a : ZMod d)).map fun t ↦ s - t).prod).prod := by
    rw [hm sPts, hm tPts, zmodDiffProd2, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ ↦ ?_)
    dsimp only [Function.comp_def]; rw [List.map_map]; rfl
  have h0 : zmodBivDiffProd d sPts tPts = if d = 0 then 0 else (zmodDiffProd2 d sPts tPts).val :=
    if_congr Iff.rfl rfl (congrArg ZMod.val h1.symm)
  rw [h0]; split_ifs with h
  · exact absurd h hd
  · rfl

/-- For every `1 ≤ d`, `Computability.zmodBivDiffProd d sMods tMods` equals `.val` of
`PaperLib.Polynomial.fastBivariateDiffProd` over `ZMod d`. -/
theorem zmodBivDiffProd_eq_fastBivariateDiffProd_val {d : ℕ} (hd : 1 ≤ d) (sMods tMods : List ℕ) :
    zmodBivDiffProd d sMods tMods =
      (PaperLib.Polynomial.fastBivariateDiffProd (sMods.map (Nat.cast : ℕ → ZMod d))
        (tMods.map (Nat.cast : ℕ → ZMod d))).val := by
  rw [zmodBivDiffProd_of_ne_zero (by omega), PaperLib.Polynomial.fastBivariateDiffProd_eq_prod,
    zmodDiffProd2,
    List.map_map]
  congr 2; refine List.map_congr_left fun s _ ↦ ?_
  dsimp only [Function.comp_def]; rw [List.map_map]; rfl

private lemma zmod_natCast_mod (d m : ℕ) : ((m % d : ℕ) : ZMod d) = (m : ZMod d) := by
  conv_rhs => rw [← Nat.div_add_mod m d]
  push_cast; simp

/-- When `1 ≤ d` and `t ≤ s` for all `s ∈ sList` and `t ∈ tList`, evaluating `zmodBivDiffProd d` on
`sList.map (· % d)` and `tList.map (· % d)` recovers the exact natural-number product modulo `d`. -/
theorem zmodBivDiffProd_map_mod_eq_prod_mod {d : ℕ} (hd : 1 ≤ d) {sList tList : List ℕ}
    (hle : ∀ s ∈ sList, ∀ t ∈ tList, t ≤ s) :
    zmodBivDiffProd d (sList.map (· % d)) (tList.map (· % d)) =
      ((sList.map fun s ↦ (tList.map fun t ↦ s - t).prod).prod) % d := by
  have : NeZero d := ⟨by omega⟩; rw [zmodBivDiffProd_of_ne_zero (by omega)]
  have hcast : zmodDiffProd2 d (sList.map (· % d)) (tList.map (· % d)) =
      (((sList.map fun s ↦ (tList.map fun t ↦ s - t).prod).prod : ℕ) : ZMod d) := by
    rw [zmodDiffProd2, List.map_map, Nat.cast_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun s hs ↦ ?_)
    dsimp only [Function.comp_def]; rw [List.map_map, Nat.cast_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun t ht ↦ ?_)
    dsimp only [Function.comp_def]
    rw [zmod_natCast_mod, zmod_natCast_mod, Nat.cast_sub (hle s hs t ht)]
  rw [hcast, ZMod.val_natCast]

/-- `0`-indexed difference sequence `A_{j + ℓ |S|} = s_j - t_ℓ` for `i = j + ℓ |S|`. -/
@[expose] def intDiffSeq (sList tList : List ℕ) (i : ℕ) : ℕ :=
  sList.getD (i % sList.length) 0 - tList.getD (i / sList.length) 0

/-- Definitional expansion of `intDiffSeq`. -/
theorem intDiffSeq_def (sList tList : List ℕ) (i : ℕ) :
    intDiffSeq sList tList i =
      sList.getD (i % sList.length) 0 - tList.getD (i / sList.length) 0 := by rfl

/-- `1`-indexed difference sequence `A_i = intDiffSeq sList tList (i - 1)` for `1 ≤ i ≤ |S| |T|`. -/
@[expose] def intDiffSeq1 (sList tList : List ℕ) (i : ℕ) : ℕ := intDiffSeq sList tList (i - 1)

/-- Definitional expansion of `intDiffSeq1`. -/
theorem intDiffSeq1_def (sList tList : List ℕ) (i : ℕ) :
    intDiffSeq1 sList tList i = intDiffSeq sList tList (i - 1) := by rfl

/-- Under `IsStrongDivisorPair n α β δ S T`, every `s ∈ S.toFinset` and `t ∈ T.toFinset`
satisfies `t < s`, and every `intDiffSeq1 S.toList T.toList i` lies in `[1, exp(n ^ α)]`. -/
theorem strongDivisorPair_intDiffSeq1_bounds {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    (hST : IsStrongDivisorPair n α β δ S T) :
    (∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset, t < s) ∧
    ∀ i ∈ Finset.Icc 1 (S.prodSize * T.prodSize),
      1 ≤ intDiffSeq1 S.toList T.toList i ∧
      (intDiffSeq1 S.toList T.toList i : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := by
  obtain ⟨_, _, _, _, _, _, hvS, _, _, _, hdiv⟩ := isStrongDivisorPair_iff.mp hST
  have hlt : ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset, t < s := fun s hs t ht ↦ by
    have := hdiv.pos ⟨s, hs, t, ht, rfl⟩; omega
  refine ⟨hlt, fun i hi ↦ ?_⟩; rw [Finset.mem_Icc] at hi; let i0 := i - 1
  have hmS : 0 < S.toList.length := by simpa using S.prodSize_pos
  have hj : i0 % S.toList.length < S.toList.length := Nat.mod_lt _ hmS
  have hl : i0 / S.toList.length < T.toList.length := (Nat.div_lt_iff_lt_mul hmS).mpr (by
    rw [mul_comm, S.length_toList, T.length_toList]
    exact Nat.sub_lt_left_of_lt_add hi.1 (by omega))
  have hs_mem : S.toList[i0 % S.toList.length] ∈ S.toFinset := by
    rw [S.toFinset_eq_toList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hj)
  have ht_mem : T.toList[i0 / S.toList.length] ∈ T.toFinset := by
    rw [T.toFinset_eq_toList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hl)
  have hts := hlt _ hs_mem _ ht_mem
  rw [intDiffSeq1_def, intDiffSeq_def, int_getD_eq_getElem _ 0 hj, int_getD_eq_getElem _ 0 hl]
  exact ⟨by omega, (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hvS _ hs_mem).2⟩

/-- Under `IsStrongDivisorPair n α β δ S T`, every integer `m ∈ [1, n]` divides the product of
`intDiffSeq1 S.toList T.toList i` over `1 ≤ i ≤ S.prodSize * T.prodSize`. -/
theorem strongDivisorPair_dvd_prod_intDiffSeq1 {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    (hST : IsStrongDivisorPair n α β δ S T) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    m ∣ ∏ i ∈ Finset.Icc 1 (S.prodSize * T.prodSize), intDiffSeq1 S.toList T.toList i := by
  have hlt := (strongDivisorPair_intDiffSeq1_bounds hST).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdiv⟩ := isStrongDivisorPair_iff.mp hST
  obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, hdvdZ⟩ := hdiv.exists_dvd hm1 hmn
  have hdvd : m ∣ s - t :=
    Int.ofNat_dvd.mp (by simpa [Int.ofNat_sub (hlt s hs t ht).le] using hdvdZ)
  rw [S.toFinset_eq_toList_toFinset] at hs
  rw [T.toFinset_eq_toList_toFinset] at ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hs)
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
  let i0 := j + l * S.toList.length; have hmS : 0 < S.toList.length := Nat.zero_lt_of_lt hj
  have hi0_lt : i0 < S.prodSize * T.prodSize := by
    rw [← S.length_toList, ← T.length_toList, mul_comm]
    exact (by nlinarith : j + l * S.toList.length < (l + 1) * S.toList.length).trans_le
      (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl))
  have hval : intDiffSeq1 S.toList T.toList (i0 + 1) = S.toList[j] - T.toList[l] := by
    rw [intDiffSeq1_def, intDiffSeq_def, Nat.add_sub_cancel,
      show i0 % S.toList.length = j by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj],
      show i0 / S.toList.length = l by
        rw [Nat.add_mul_div_right _ _ hmS, Nat.div_eq_of_lt hj, zero_add],
      int_getD_eq_getElem _ 0 hj, int_getD_eq_getElem _ 0 hl]
  exact hdvd.trans (hval ▸ Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private def sliceDiffProdExpr {V : ValTy → Type} (d tMod : V .nat) (sSlice : V (.list .nat)) :
    AlgExpr V .nat :=
  .letBind (.natLit 1) fun one ↦ .letBind (.natMod one d) fun initAcc ↦
  .listFoldl sSlice initAcc fun acc sMod ↦ .letBind (.natAdd sMod d) fun sd ↦
  .letBind (.natSub sd tMod) fun diff ↦ .letBind (.natMod diff d) fun diffM ↦
  .letBind (.natMul acc diffM) fun pr ↦ .natMod pr d

private def bsgsSameBlockExpr {V : ValTy → Type} (d : V .nat) (sMods tMods : V (.list .nat))
    (a0 a1 b0 : V .nat) : AlgExpr V .nat :=
  .letBind (.natLit 0) fun z ↦ .letBind (.natLit 1) fun one ↦
  .letBind (.listGetD tMods a1 z) fun ta1 ↦ .letBind (.listDrop a0 sMods) fun sDrop ↦
  .letBind (.natAdd b0 one) fun b0p1 ↦ .letBind (.natSub b0p1 a0) fun len ↦
  .letBind (.listTake len sDrop) fun sSlice ↦ sliceDiffProdExpr d ta1 sSlice

private def bsgsLeftExpr {V : ValTy → Type} (d : V .nat) (sMods tMods : V (.list .nat))
    (a0 a1 : V .nat) : AlgExpr V .nat :=
  .letBind (.natLit 0) fun z ↦ .letBind (.listGetD tMods a1 z) fun ta1 ↦
  .letBind (.listDrop a0 sMods) fun sLeft ↦ sliceDiffProdExpr d ta1 sLeft

private def bsgsMidExpr {V : ValTy → Type} (d : V .nat) (sMods tMods : V (.list .nat))
    (a1 b1 : V .nat) : AlgExpr V .nat :=
  .letBind (.natLit 1) fun one ↦ .letBind (.natAdd a1 one) fun a1p1 ↦
  .letBind (.natSub b1 a1p1) fun midLen ↦ .letBind (.listDrop a1p1 tMods) fun tDrop ↦
  .letBind (.listTake midLen tDrop) fun tMid ↦ .zmodBivariateDiffProd d sMods tMid

private def bsgsRightExpr {V : ValTy → Type} (d : V .nat) (sMods tMods : V (.list .nat))
    (b0 b1 : V .nat) : AlgExpr V .nat :=
  .letBind (.natLit 0) fun z ↦ .letBind (.natLit 1) fun one ↦
  .letBind (.listGetD tMods b1 z) fun tb1 ↦ .letBind (.natAdd b0 one) fun b0p1 ↦
  .letBind (.listTake b0p1 sMods) fun sRight ↦ sliceDiffProdExpr d tb1 sRight

private def bsgsMultiBlockExpr {V : ValTy → Type} (d : V .nat) (sMods tMods : V (.list .nat))
    (a0 a1 b0 b1 : V .nat) : AlgExpr V .nat :=
  .letBind (bsgsLeftExpr d sMods tMods a0 a1) fun qL ↦
  .letBind (bsgsMidExpr d sMods tMods a1 b1) fun qM ↦
  .letBind (bsgsRightExpr d sMods tMods b0 b1) fun qR ↦
  .letBind (.natMul qL qM) fun pLM ↦ .letBind (.natMod pLM d) fun rLM ↦
  .letBind (.natMul rLM qR) fun pAll ↦ .natMod pAll d

private def bsgsBranchExpr {V : ValTy → Type} (d : V .nat) (sMods tMods : V (.list .nat))
    (a b m : V .nat) : AlgExpr V .nat :=
  .letBind (.natMod a m) fun a0 ↦ .letBind (.natDiv a m) fun a1 ↦
  .letBind (.natMod b m) fun b0 ↦ .letBind (.natDiv b m) fun b1 ↦
  .letBind (.natEq a1 b1) fun sameB ↦
  .ite sameB (bsgsSameBlockExpr d sMods tMods a0 a1 b0)
    (bsgsMultiBlockExpr d sMods tMods a0 a1 b0 b1)

/-- Deterministic structured integer program computing `(∏_{i=a}^b A_i) % d` from
`(d, ((sMods, tMods), (a, b)))` via a `3`-way baby-steps-giant-steps Euclidean block split and fast
multipoint evaluation over `ZMod d` (`\label{lem:int_bsgs}`, Appendix A.2). -/
def intBsgsIntervalProg :
    IntAlgProg (.prod .nat (.prod (.prod (.list .nat) (.list .nat)) (.prod .nat .nat))) .nat where
  expr inp :=
    .letBind (.fst inp) fun d ↦ .letBind (.snd inp) fun rest ↦
    .letBind (.fst rest) fun stPair ↦ .letBind (.snd rest) fun abPair ↦
    .letBind (.fst stPair) fun sMods ↦ .letBind (.snd stPair) fun tMods ↦
    .letBind (.fst abPair) fun a ↦ .letBind (.snd abPair) fun b ↦
    .letBind (.natLit 0) fun z ↦ .letBind (.listLength sMods) fun m ↦
    .letBind (.natEq m z) fun mZero ↦ .ite mZero (.natLit 0) (bsgsBranchExpr d sMods tMods a b m)

private lemma sliceDiffProdExpr_spec {d tMod : ℕ} (hd : 1 ≤ d) (ht : tMod < d) {sSlice : List ℕ}
    (hs : ∀ x ∈ sSlice, x < d) :
    have : NeZero d := ⟨by omega⟩
    intEvalAndCost (sliceDiffProdExpr (up d) (up tMod) (sSlice.map up))
      (up ((zmodDiffProd1 d sSlice tMod).val)) (60 * (sSlice.length + 1) * (bitLen d) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  have hd_max : d ≤ max (2 * d) (d * d) :=
    (Nat.le_mul_of_pos_left d (by decide)).trans (le_max_left _ _)
  have hbd_sq : bitLen d ≤ (bitLen d) ^ 2 := le_self_pow₀ (bitLen_pos d) (by decide)
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  have hinit_val : (1 % d) = (1 : ZMod d).val := by simpa using (ZMod.val_natCast (n := d) 1).symm
  let step : ValTy.Sem ℚ .nat → ValTy.Sem ℚ .nat → AlgExpr (ValTy.Sem ℚ) .nat := fun acc sMod ↦
    .letBind (.natAdd sMod (up d)) fun sd ↦ .letBind (.natSub sd (up tMod)) fun diff ↦
    .letBind (.natMod diff (up d)) fun diffM ↦
    .letBind (.natMul acc diffM) fun pr ↦ .natMod pr (up d)
  obtain ⟨_, ⟨accF, hsemF, haccF⟩, hfold_ec⟩ :=
    intEvalAndCost_listFoldl_const (sSlice.map up) (52 * (bitLen d) ^ 2) (up (1 % d)) step
      (fun pref sem ↦ ∃ acc : ℕ, sem = up acc ∧ acc = (zmodDiffProd1 d (pref.map down) tMod).val)
      ⟨1 % d, rfl, by simp [zmodDiffProd1, hinit_val]⟩
      fun pref xU _ _ hsplit ⟨acc, hsem, hacc_eq⟩ ↦ by
        subst hsem
        have hx_lt : xU.down < d := hs _ (by
          rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
            ⟨w, hw, rfl⟩; exact hw)
        have hacc_lt : acc < d := hacc_eq ▸ ZMod.val_lt _
        set diffM := (xU.down + d - tMod) % d; set nxt := (acc * diffM) % d
        have hdiff_lt : diffM < d := Nat.mod_lt _ hd
        have hnxt_eq : nxt = (zmodDiffProd1 d (pref.map down ++ [xU.down]) tMod).val := by
          have hz1 : (acc : ZMod d) = zmodDiffProd1 d (pref.map down) tMod := by
            rw [hacc_eq, ZMod.natCast_zmod_val]
          have hz2 : (diffM : ZMod d) = (xU.down : ZMod d) - (tMod : ZMod d) := by
            dsimp only [diffM]
            rw [zmod_natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
              add_zero]
          have hcast : ((acc * diffM : ℕ) : ZMod d) =
              zmodDiffProd1 d (pref.map down ++ [xU.down]) tMod := by
            rw [Nat.cast_mul, hz1, hz2, zmodDiffProd1, zmodDiffProd1, List.map_append,
              List.prod_append, List.map_singleton, List.prod_singleton]
          dsimp only [nxt]; rw [← ZMod.val_natCast (n := d) (acc * diffM), hcast]
        refine ⟨up nxt, ⟨nxt, rfl, by simpa [List.map_append] using hnxt_eq⟩, ?_⟩
        refine (intEvalAndCost_let_natAdd (intEvalAndCost_let_natSub (intEvalAndCost_let_natMod
          (intEvalAndCost_let_natMul (intEvalAndCost_natMod (acc * diffM) d))))).mono ?_
        have hb_2d := (int_bitLen_two_mul_le d).trans (Nat.mul_le_mul_left 2 hbd_sq)
        have := (max_le (bitLen_mono hx_lt.le) le_rfl).trans hbd_sq
        have : max (bitLen (xU.down + d)) (bitLen tMod) ≤ 2 * (bitLen d) ^ 2 :=
          max_le ((bitLen_mono (by omega : xU.down + d ≤ 2 * d)).trans hb_2d)
            ((bitLen_mono ht.le).trans (by omega))
        have := int_fastIntOpCost_mod_op_le
          ((by omega : xU.down + d - tMod ≤ 2 * d).trans (le_max_left _ _)) hd_max
        have := int_fastIntOpCost_mod_op_le (hacc_lt.le.trans hd_max) (hdiff_lt.le.trans hd_max)
        have := int_fastIntOpCost_mod_op_le
          ((Nat.mul_le_mul hacc_lt.le hdiff_lt.le).trans (le_max_right _ _)) hd_max
        linarith
  subst hsemF
  simp only [List.map_map, Function.comp_def, List.map_id', List.length_map] at haccF hfold_ec
  subst haccF; refine (intEvalAndCost_let_natLit (intEvalAndCost_let_natMod hfold_ec)).mono ?_
  rw [bitLen_one]
  have := (int_fastIntOpCost_mono hd le_rfl).trans (int_fastIntOpCost_diag_le_four_mul_sq d)
  nlinarith

private lemma prod_Icc_shift {R : Type*} [CommRing R] (f : ℕ → R) {lo hi : ℕ} (h : lo ≤ hi)
    (base : ℕ) :
    ∏ i ∈ Finset.Icc (lo + base) (hi + base), f i =
      ∏ k ∈ Finset.range (hi + 1 - lo), f (lo + k + base) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le h; rw [show lo + len + 1 - lo = len + 1 by omega]
  induction len with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc (lo + base) (lo + (k + 1) + base) =
        insert (lo + (k + 1) + base) (Finset.Icc (lo + base) (lo + k + base)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), Finset.prod_range_succ,
      ih (by omega), mul_comm]

private lemma prod_row_slice {d : ℕ} (sMods tMods : List ℕ) {lo hi l : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < sMods.length) :
    (∏ i ∈ Finset.Icc (lo + l * sMods.length) (hi + l * sMods.length),
      ((sMods.getD (i % sMods.length) 0 : ZMod d) - (tMods.getD (i / sMods.length) 0 : ZMod d))) =
      zmodDiffProd1 d ((sMods.drop lo).take (hi + 1 - lo)) (tMods.getD l 0) := by
  have hm : 0 < sMods.length := by omega
  have hdt : (sMods.drop lo).take (hi + 1 - lo) =
      (List.range (hi + 1 - lo)).map fun k ↦ sMods.getD (lo + k) 0 := by
    refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
    simp only [List.length_take, List.length_drop] at hk1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [int_getD_eq_getElem _ 0 (by omega)]
  have hpm : ∀ (f : ℕ → ZMod d) (len : ℕ), ((List.range len).map f).prod =
      ∏ k ∈ Finset.range len, f k := fun f len ↦ by
    induction len with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.prod_range_succ, ih]
  rw [prod_Icc_shift _ hlo, zmodDiffProd1, hdt, List.map_map, hpm]
  refine Finset.prod_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  dsimp only [Function.comp_def]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]

private lemma list_prod_map_mul {R : Type*} [CommRing R] (xs : List ℕ) (f g : ℕ → R) :
    (xs.map f).prod * (xs.map g).prod = (xs.map fun x ↦ f x * g x).prod := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ← ih]; ring

private lemma prod_mid_rows {d : ℕ} (sMods tMods : List ℕ) (hm : 0 < sMods.length)
    {loR hiR : ℕ} (hlo : loR ≤ hiR) (hhi : hiR ≤ tMods.length) :
    (∏ i ∈ Finset.Ico (loR * sMods.length) (hiR * sMods.length),
      ((sMods.getD (i % sMods.length) 0 : ZMod d) - (tMods.getD (i / sMods.length) 0 : ZMod d))) =
      zmodDiffProd2 d sMods ((tMods.drop loR).take (hiR - loR)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlo; rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp [zmodDiffProd2]
  | succ k ih =>
    have hk_lt : loR + k < tMods.length := by omega
    have hdisj : Disjoint (Finset.Ico (loR * sMods.length) ((loR + k) * sMods.length))
        (Finset.Icc (0 + (loR + k) * sMods.length)
          ((sMods.length - 1) + (loR + k) * sMods.length)) :=
      Finset.disjoint_iff_ne.mpr fun _ hx _ hy ↦ by
        rw [Finset.mem_Ico] at hx; rw [Finset.mem_Icc] at hy; omega
    have hle_mul := Nat.mul_le_mul_right sMods.length (Nat.le_add_right loR k)
    have hun : Finset.Ico (loR * sMods.length) ((loR + k) * sMods.length) ∪
        Finset.Icc (0 + (loR + k) * sMods.length) ((sMods.length - 1) + (loR + k) * sMods.length) =
        Finset.Ico (loR * sMods.length) ((loR + (k + 1)) * sMods.length) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      have : (loR + (k + 1)) * sMods.length = (loR + k) * sMods.length + sMods.length := by ring
      omega
    rw [← hun, Finset.prod_union hdisj, ih (by omega) (by omega),
      prod_row_slice sMods tMods (Nat.zero_le _) (by omega), zmodDiffProd1, zmodDiffProd2,
      zmodDiffProd2, List.drop_zero, show sMods.length - 1 + 1 - 0 = sMods.length by omega,
      List.take_length, list_prod_map_mul, List.take_succ_eq_append_getElem (by simp; omega)]
    refine congrArg List.prod (List.map_congr_left fun _ _ ↦ ?_)
    simp only [List.getElem_drop, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rw [int_getD_eq_getElem _ 0 hk_lt]

private lemma sliceDiffProdExpr_F {d tMod L : ℕ} (hd : 1 ≤ d) (ht : tMod < d) {sSlice : List ℕ}
    (hs : ∀ x ∈ sSlice, x < d) (hlen : sSlice.length + 1 ≤ L) (hL3 : 1 ≤ (bitLen L) ^ 3) :
    have : NeZero d := ⟨by omega⟩
    intEvalAndCost (sliceDiffProdExpr (up d) (up tMod) (sSlice.map up))
      (up (zmodDiffProd1 d sSlice tMod).val) (60 * (L * (bitLen L) ^ 3 * (bitLen d) ^ 2)) :=
  (sliceDiffProdExpr_spec hd ht hs).mono (((Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_left 60 hlen).trans (Nat.le_mul_of_pos_right _ hL3)))).trans_eq (by ring))

private lemma bsgsMultiBlockExpr_spec {d : ℕ} (hd : 1 ≤ d) {sMods tMods : List ℕ}
    {a0 a1 b0 b1 L : ℕ} (hmnL : sMods.length + tMods.length + 1 ≤ L)
    (ht_a : tMods.getD a1 0 < d) (ht_b : tMods.getD b1 0 < d) (ha0 : a0 < sMods.length)
    (hb0 : b0 < sMods.length) (ha1 : a1 < b1) (hb1 : b1 < tMods.length) (hs : ∀ x ∈ sMods, x < d)
    (hL3 : 1 ≤ (bitLen L) ^ 3) (hbitL : ∀ {x y : ℕ}, x ≤ L → y ≤ L →
      max (bitLen x) (bitLen y) ≤ L * (bitLen L) ^ 3 * (bitLen d) ^ 2)
    (h1d2 : 1 ≤ (bitLen d) ^ 2) :
    have : NeZero d := ⟨by omega⟩
    intEvalAndCost
      (bsgsMultiBlockExpr (up d) (sMods.map up) (tMods.map up) (up a0) (up a1) (up b0) (up b1))
      (up ((zmodDiffProd1 d (sMods.drop a0) (tMods.getD a1 0) *
        zmodDiffProd2 d sMods ((tMods.drop (a1 + 1)).take (b1 - (a1 + 1))) *
        zmodDiffProd1 d (sMods.take (b0 + 1)) (tMods.getD b1 0)).val))
      (205 * (L * (bitLen L) ^ 3 * (bitLen d) ^ 2)) := by
  have : NeZero d := ⟨by omega⟩; set F := L * (bitLen L) ^ 3 * (bitLen d) ^ 2
  have hd2_F : (bitLen d) ^ 2 ≤ F := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hL3)
  have hd_max : d ≤ max (2 * d) (d * d) :=
    (Nat.le_mul_of_pos_left d (by decide)).trans (le_max_left _ _)
  have hmL : sMods.length ≤ L := by omega
  have hnL : tMods.length ≤ L := by omega
  have hmF : sMods.length + 1 ≤ F := (by omega : sMods.length + 1 ≤ L).trans
    ((Nat.le_mul_of_pos_right L hL3).trans (Nat.le_mul_of_pos_right _ h1d2))
  have hnF : tMods.length + 1 ≤ F := (by omega : tMods.length + 1 ≤ L).trans
    ((Nat.le_mul_of_pos_right L hL3).trans (Nat.le_mul_of_pos_right _ h1d2))
  set zL := zmodDiffProd1 d (sMods.drop a0) (tMods.getD a1 0)
  set tMid := (tMods.drop (a1 + 1)).take (b1 - (a1 + 1))
  set zM := zmodDiffProd2 d sMods tMid
  set zR := zmodDiffProd1 d (sMods.take (b0 + 1)) (tMods.getD b1 0)
  have hL_ec : intEvalAndCost (bsgsLeftExpr (up d) (sMods.map up) (tMods.map up) (up a0) (up a1))
      (up zL.val) (63 * F) := by
    have hlen_drop : (sMods.drop a0).length + 1 ≤ L := by
      rw [List.length_drop]; exact (Nat.add_le_add_right (Nat.sub_le _ _) 1).trans (by omega)
    have hslice : intEvalAndCost
        (sliceDiffProdExpr (up d) (up (tMods.getD a1 0)) ((sMods.drop a0).map up))
        (up zL.val) (60 * F) :=
      sliceDiffProdExpr_F hd ht_a (fun x hx ↦ hs x (List.mem_of_mem_drop hx)) hlen_drop hL3
    have hdropF : (sMods.drop a0).length + 1 ≤ F := by rw [List.length_drop]; omega
    have := hbitL (ha0.le.trans hmL) (by omega : 1 ≤ L)
    refine (intEvalAndCost_let_natLit (intEvalAndCost_let_listGetD
      (intEvalAndCost_let_listDrop hslice))).mono ?_
    rw [bitLen_zero]; omega
  have hM_ec : intEvalAndCost (bsgsMidExpr (up d) (sMods.map up) (tMods.map up) (up a1) (up b1))
      (up zM.val) (8 * F) := by
    have hmL' : sMods.length + tMid.length + 1 ≤ L := by
      have : tMid.length ≤ tMods.length := (List.length_take_le' _ _).trans (by simp); omega
    have hz : intEvalAndCost (.zmodBivariateDiffProd (up d) (sMods.map up) (tMid.map up))
        (up zM.val) F := by
      have hz0 := (intEvalAndCost_zmodBiv d sMods tMid).mono
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hmL' (Nat.pow_le_pow_left (bitLen_mono hmL') 3)))
      rwa [zmodBivDiffProd_of_ne_zero (by omega)] at hz0
    refine (intEvalAndCost_let_natLit (intEvalAndCost_let_natAdd (intEvalAndCost_let_natSub
      (intEvalAndCost_let_listDrop (intEvalAndCost_let_listTake hz))))).mono ?_
    have := hbitL (by omega : a1 ≤ L) (by omega : 1 ≤ L)
    have := hbitL (hb1.le.trans hnL) (by omega : a1 + 1 ≤ L)
    have hdropF : (tMods.drop (a1 + 1)).length + 1 ≤ F := by rw [List.length_drop]; omega
    rw [bitLen_one]
    change 1 + (max (bitLen a1) 1 + (max (bitLen b1) (bitLen (a1 + 1)) +
      (tMods.length + 1 + ((tMods.drop (a1 + 1)).length + 1 + F)))) ≤ 8 * F
    omega
  have hR_ec : intEvalAndCost (bsgsRightExpr (up d) (sMods.map up) (tMods.map up) (up b0) (up b1))
      (up zR.val) (64 * F) := by
    have hlen : (sMods.take (b0 + 1)).length + 1 ≤ L := by
      have := List.length_take_le' (b0 + 1) sMods; omega
    have hslice : intEvalAndCost
        (sliceDiffProdExpr (up d) (up (tMods.getD b1 0)) ((sMods.take (b0 + 1)).map up))
        (up zR.val) (60 * F) :=
      sliceDiffProdExpr_F hd ht_b (fun x hx ↦ hs x (List.mem_of_mem_take hx)) hlen hL3
    refine (intEvalAndCost_let_natLit (intEvalAndCost_let_natLit (intEvalAndCost_let_listGetD
      (intEvalAndCost_let_natAdd (intEvalAndCost_let_listTake hslice))))).mono ?_
    have := hbitL (hb0.le.trans hmL) (by omega : 1 ≤ L)
    rw [bitLen_zero, bitLen_one]; omega
  have hmod_F : ∀ {x y : ℕ}, x ≤ max (2 * d) (d * d) → y ≤ max (2 * d) (d * d) →
      fastIntOpCost x y ≤ 16 * F := fun hx hy ↦
    (int_fastIntOpCost_mod_op_le hx hy).trans (Nat.mul_le_mul_left 16 hd2_F)
  have hc1 := hmod_F ((ZMod.val_lt zL).le.trans hd_max) ((ZMod.val_lt zM).le.trans hd_max)
  have hc2 := hmod_F
    ((Nat.mul_le_mul (ZMod.val_lt zL).le (ZMod.val_lt zM).le).trans (le_max_right _ _)) hd_max
  have hc3 := hmod_F
    ((Nat.mod_lt (zL.val * zM.val) hd).le.trans hd_max) ((ZMod.val_lt zR).le.trans hd_max)
  have hc4 := hmod_F ((Nat.mul_le_mul (Nat.mod_lt (zL.val * zM.val) hd).le
    (ZMod.val_lt zR).le).trans (le_max_right _ _)) hd_max
  have hcomb_val : (((zL.val * zM.val) % d) * zR.val) % d = (zL * zM * zR).val := by
    have hcast : (((((zL.val * zM.val) % d) * zR.val) : ℕ) : ZMod d) = zL * zM * zR := by
      push_cast; rw [zmod_natCast_mod]; simp
    rw [← ZMod.val_natCast (n := d) (((zL.val * zM.val) % d) * zR.val), hcast]
  have hmul3 : intEvalAndCost
      (.letBind (.natMul (up zL.val) (up zM.val)) fun pLM ↦ .letBind (.natMod pLM (up d)) fun rLM ↦
       .letBind (.natMul rLM (up zR.val)) fun pAll ↦ .natMod pAll (up d))
      (up (zL * zM * zR).val) (64 * F) := by
    rw [← hcomb_val]
    exact (intEvalAndCost_let_natMul (intEvalAndCost_let_natMod (intEvalAndCost_let_natMul
      (intEvalAndCost_natMod (((zL.val * zM.val) % d) * zR.val) d)))).mono (by omega)
  exact (intEvalAndCost_letBind hL_ec
    (intEvalAndCost_letBind hM_ec (intEvalAndCost_letBind hR_ec hmul3))).mono (by omega)

private lemma multi_block_prod_eq {d m a b : ℕ} (sMods tMods : List ℕ)
    (hm : 0 < m) (hm_eq : sMods.length = m) (ha_eq : a = a % m + (a / m) * m)
    (hb_eq : b = b % m + (b / m) * m) (hab : a / m < b / m) (hb0 : b % m < m)
    (hb1 : b / m < tMods.length) :
    (∏ i ∈ Finset.Icc a b, ((sMods.getD (i % m) 0 : ZMod d) - (tMods.getD (i / m) 0 : ZMod d))) =
    zmodDiffProd1 d (sMods.drop (a % m)) (tMods.getD (a / m) 0) *
      zmodDiffProd2 d sMods ((tMods.drop (a / m + 1)).take (b / m - (a / m + 1))) *
      zmodDiffProd1 d (sMods.take (b % m + 1)) (tMods.getD (b / m) 0) := by
  let a0 := a % m; let a1 := a / m; let b0 := b % m; let b1 := b / m
  have ha0 : a0 < m := Nat.mod_lt _ hm
  have hmul_a1 : (a1 + 1) * m = a1 * m + m := by ring
  have hle_ab1 : (a1 + 1) * m ≤ b1 * m := Nat.mul_le_mul_right m hab
  have hm_a1 : (m - 1) + a1 * m + 1 = (a1 + 1) * m := by omega
  have hd1 : Disjoint (Finset.Icc (a0 + a1 * m) ((m - 1) + a1 * m))
      (Finset.Ico ((a1 + 1) * m) (b1 * m)) := Finset.disjoint_iff_ne.mpr fun _ hx _ hy ↦ by
    rw [Finset.mem_Icc] at hx; rw [Finset.mem_Ico] at hy; omega
  have hd2 : Disjoint
      (Finset.Icc (a0 + a1 * m) ((m - 1) + a1 * m) ∪ Finset.Ico ((a1 + 1) * m) (b1 * m))
      (Finset.Icc (0 + b1 * m) (b0 + b1 * m)) := Finset.disjoint_iff_ne.mpr fun _ hx _ hy ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at hx hy; omega
  have hun : (Finset.Icc (a0 + a1 * m) ((m - 1) + a1 * m) ∪
      Finset.Ico ((a1 + 1) * m) (b1 * m)) ∪ Finset.Icc (0 + b1 * m) (b0 + b1 * m) =
      Finset.Icc a b := by
    have ha_ab : a0 + a1 * m = a := by dsimp only [a0, a1]; exact ha_eq.symm
    have hb_ab : b0 + b1 * m = b := by dsimp only [b0, b1]; exact hb_eq.symm
    have ha_le_b : a ≤ b := by
      have : a1 + 1 ≤ b1 := hab; have h1 : (a1 + 1) * m ≤ b1 * m := hle_ab1; omega
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> refine ⟨?_, ?_⟩ <;> omega
    · rintro ⟨hax, hxb⟩
      by_cases h1 : x < (a1 + 1) * m
      · left; left; exact ⟨by omega, by omega⟩
      · by_cases h2 : x < b1 * m <;>
          [exact Or.inl (Or.inr ⟨by omega, h2⟩); exact Or.inr ⟨by omega, by omega⟩]
  subst hm_eq
  rw [← hun, Finset.prod_union hd2, Finset.prod_union hd1,
    prod_row_slice sMods tMods (by omega : a0 ≤ sMods.length - 1) (by omega),
    prod_mid_rows sMods tMods hm hab hb1.le, prod_row_slice sMods tMods (Nat.zero_le _) hb0,
    List.take_of_length_le (l := sMods.drop a0) (by simp; omega), List.drop_zero, Nat.sub_zero]

private lemma intBsgsIntervalProg_zmod_evalAndCost {d a b : ℕ} (hd : 1 ≤ d)
    {sMods tMods : List ℕ} (hab : a ≤ b) (hb : b < sMods.length * tMods.length)
    (hs : ∀ x ∈ sMods, x < d) (ht : ∀ y ∈ tMods, y < d) :
    have : NeZero d := ⟨by omega⟩
    intEvalAndCost
      (intBsgsIntervalProg.expr (up d, ((sMods.map up, tMods.map up), (up a, up b))))
      (up ((∏ i ∈ Finset.Icc a b, ((sMods.getD (i % sMods.length) 0 : ZMod d) -
        (tMods.getD (i / sMods.length) 0 : ZMod d))).val))
      (260 * (sMods.length + tMods.length + 1) *
        (bitLen (sMods.length + tMods.length + 1)) ^ 3 * (bitLen d) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  let m := sMods.length; let nT := tMods.length; let L := m + nT + 1
  set F := L * (bitLen L) ^ 3 * (bitLen d) ^ 2
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [m, h0] at hb
  let a0 := a % m; let a1 := a / m; let b0 := b % m; let b1 := b / m
  have ha0 : a0 < m := Nat.mod_lt _ hm_pos; have hb0 : b0 < m := Nat.mod_lt _ hm_pos
  have ha_eq : a = a0 + a1 * m := by have := Nat.div_add_mod a m; dsimp only [a0, a1]; nlinarith
  have hb_eq : b = b0 + b1 * m := by have := Nat.div_add_mod b m; dsimp only [b0, b1]; nlinarith
  have hb1_lt : b1 < nT := (Nat.div_lt_iff_lt_mul hm_pos).mpr (mul_comm m nT ▸ hb)
  have ha1_le : a1 ≤ b1 := Nat.div_le_div_right hab
  have ha1_lt : a1 < nT := lt_of_le_of_lt ha1_le hb1_lt
  have hta1_lt : tMods.getD a1 0 < d := by
    rw [int_getD_eq_getElem _ 0 ha1_lt]; exact ht _ (List.getElem_mem _)
  have htb1_lt : tMods.getD b1 0 < d := by
    rw [int_getD_eq_getElem _ 0 hb1_lt]; exact ht _ (List.getElem_mem _)
  have h1_d2 : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  have h1_L3 : 1 ≤ (bitLen L) ^ 3 := one_le_pow₀ (bitLen_pos L)
  have hLd : L * (bitLen L) ^ 3 ≤ F := Nat.le_mul_of_pos_right _ h1_d2
  have hbitL : ∀ {x y : ℕ}, x ≤ L → y ≤ L → max (bitLen x) (bitLen y) ≤ F := fun hx hy ↦
    (max_le (bitLen_mono hx) (bitLen_mono hy)).trans
      ((int_bitLen_le_cube L).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < L)).trans hLd))
  have hc_LL : fastIntOpCost (L * L) (L * L) ≤ 8 * F := calc
    fastIntOpCost (L * L) (L * L) ≤ (bitLen (L * L)) ^ 3 := int_fastIntOpCost_le_cube le_rfl le_rfl
    _ ≤ (2 * bitLen L) ^ 3 := Nat.pow_le_pow_left (int_bitLen_mul_self_le L) 3
    _ = 8 * (bitLen L) ^ 3 := by ring
    _ ≤ 8 * F := Nat.mul_le_mul_left 8 ((Nat.le_mul_of_pos_left _ (by omega : 0 < L)).trans hLd)
  have hb_L2 : b ≤ L * L := hb.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have hm_L2 : m ≤ L * L := (by omega : m ≤ L).trans (Nat.le_mul_of_pos_right L (by omega))
  have hc_am := (int_fastIntOpCost_mono (hab.trans hb_L2) hm_L2).trans hc_LL
  have hc_bm := (int_fastIntOpCost_mono hb_L2 hm_L2).trans hc_LL
  have hmnL : sMods.length + tMods.length + 1 ≤ L := le_rfl
  have hmL : m ≤ L := by omega
  have hnL : nT ≤ L := by omega
  have hL_F : L ≤ F := (Nat.le_mul_of_pos_right L h1_L3).trans hLd
  have hbranch : intEvalAndCost
      (.ite (up (decide (a1 = b1)))
        (bsgsSameBlockExpr (up d) (sMods.map up) (tMods.map up) (up a0) (up a1) (up b0))
        (bsgsMultiBlockExpr (up d) (sMods.map up) (tMods.map up) (up a0) (up a1) (up b0) (up b1)))
      (up ((∏ i ∈ Finset.Icc a b,
        ((sMods.getD (i % m) 0 : ZMod d) - (tMods.getD (i / m) 0 : ZMod d))).val))
      (1 + 205 * F) := by
    by_cases hsame : a1 = b1
    · have ha0_b0 : a0 ≤ b0 := by rw [hsame] at ha_eq; omega
      have hprod_eq : (∏ i ∈ Finset.Icc a b,
          ((sMods.getD (i % m) 0 : ZMod d) - (tMods.getD (i / m) 0 : ZMod d))) =
          zmodDiffProd1 d ((sMods.drop a0).take (b0 + 1 - a0)) (tMods.getD a1 0) := by
        conv_lhs => rw [ha_eq, hb_eq, ← hsame]
        exact prod_row_slice sMods tMods ha0_b0 hb0
      have hsl_len : ((sMods.drop a0).take (b0 + 1 - a0)).length + 1 ≤ L := by
        have := List.length_take_le' (b0 + 1 - a0) (sMods.drop a0)
        rw [List.length_drop] at this; omega
      have hslice : intEvalAndCost (sliceDiffProdExpr (up d) (up (tMods.getD a1 0))
            (((sMods.drop a0).take (b0 + 1 - a0)).map up))
          (up (zmodDiffProd1 d ((sMods.drop a0).take (b0 + 1 - a0)) (tMods.getD a1 0)).val)
          (60 * F) :=
        sliceDiffProdExpr_F hd hta1_lt
          (fun x hx ↦ hs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hsl_len h1_L3
      have hsame_ec : intEvalAndCost
          (bsgsSameBlockExpr (up d) (sMods.map up) (tMods.map up) (up a0) (up a1) (up b0))
          (up (zmodDiffProd1 d ((sMods.drop a0).take (b0 + 1 - a0)) (tMods.getD a1 0)).val)
          (68 * F) := by
        refine (intEvalAndCost_let_natLit (intEvalAndCost_let_natLit (intEvalAndCost_let_listGetD
          (intEvalAndCost_let_listDrop (intEvalAndCost_let_natAdd (intEvalAndCost_let_natSub
            (intEvalAndCost_let_listTake hslice))))))).mono ?_
        have := hbitL (hb0.le.trans hmL) (by omega : 1 ≤ L)
        have := hbitL (by omega : b0 + 1 ≤ L) (ha0.le.trans hmL)
        have hmF : sMods.length + 1 ≤ F := (by omega : sMods.length + 1 ≤ L).trans hL_F
        have hdropF : (sMods.drop a0).length + 1 ≤ F := by rw [List.length_drop]; omega
        rw [bitLen_zero, bitLen_one]; omega
      rw [hprod_eq]; exact (intEvalAndCost_ite_pos hsame hsame_ec).mono (by omega)
    · have ha1_lt_b1 : a1 < b1 := lt_of_le_of_ne ha1_le hsame
      rw [multi_block_prod_eq sMods tMods hm_pos rfl ha_eq hb_eq ha1_lt_b1 hb0 hb1_lt]
      exact (intEvalAndCost_ite_neg hsame
        (bsgsMultiBlockExpr_spec hd hmnL hta1_lt htb1_lt ha0 hb0 ha1_lt_b1 hb1_lt hs h1_L3
          hbitL h1_d2)).mono (by omega)
  have hbr_full : intEvalAndCost
      (bsgsBranchExpr (up d) (sMods.map up) (tMods.map up) (up a) (up b) (up m))
      (up ((∏ i ∈ Finset.Icc a b,
        ((sMods.getD (i % m) 0 : ZMod d) - (tMods.getD (i / m) 0 : ZMod d))).val))
      (245 * F) := by
    refine (intEvalAndCost_let_natMod (intEvalAndCost_let_natDiv (intEvalAndCost_let_natMod
      (intEvalAndCost_let_natDiv (intEvalAndCost_let_natEq hbranch))))).mono ?_
    have hba1b1 := hbitL (ha1_lt.le.trans hnL) (hb1_lt.le.trans hnL)
    dsimp only [a1, b1] at hba1b1; omega
  have hstep0 : intEvalAndCost
      (intBsgsIntervalProg.expr (up d, ((sMods.map up, tMods.map up), (up a, up b))))
      (up ((∏ i ∈ Finset.Icc a b,
        ((sMods.getD (i % m) 0 : ZMod d) - (tMods.getD (i / m) 0 : ZMod d))).val))
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (bitLen 0 +
        (1 + (max (bitLen m) (bitLen 0) + (1 + 245 * F)))))))))))) := by
    dsimp only [intBsgsIntervalProg]
    exact intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_fst
      (intEvalAndCost_let_snd (intEvalAndCost_let_fst (intEvalAndCost_let_snd
      (intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_natLit
      (intEvalAndCost_let_listLength_nat
      (intEvalAndCost_let_natEq (intEvalAndCost_ite_neg (by omega : m ≠ 0) hbr_full)))))))))))
  refine hstep0.mono ?_
  have hbL := hbitL hmL (by omega : 0 ≤ L); rw [bitLen_zero] at hbL
  have h1F : 1 ≤ F := (by omega : 1 ≤ L).trans hL_F
  have h11 : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (bitLen 0 +
      (1 + (max (bitLen m) (bitLen 0) + (1 + 245 * F))))))))))) =
      11 + max (bitLen m) (bitLen 0) + 245 * F := by rw [bitLen_zero]; ring
  have hleF : 11 + max (bitLen m) (bitLen 0) + 245 * F ≤ 260 * F := by rw [bitLen_zero]; omega
  exact (h11.le.trans hleF).trans_eq (by dsimp only [F, L, m, nT]; ring)

/-- Joint evaluation-and-bit-cost specification for `intBsgsIntervalProg` on modular evaluations
`sList.map (· % d)` and `tList.map (· % d)`. -/
theorem intBsgsIntervalProg_evalAndCost {d a b : ℕ} (hd : 1 ≤ d) {sList tList : List ℕ}
    (hab : a ≤ b) (hb : b < sList.length * tList.length)
    (hle : ∀ s ∈ sList, ∀ t ∈ tList, t ≤ s) :
    intEvalAndCost
      (intBsgsIntervalProg.expr
        (up d, (((sList.map (· % d)).map up, (tList.map (· % d)).map up), (up a, up b))))
      (up ((∏ i ∈ Finset.Icc a b, intDiffSeq sList tList i) % d))
      (260 * (sList.length + tList.length + 1) *
        (bitLen (sList.length + tList.length + 1)) ^ 3 * (bitLen d) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  have hs_lt : ∀ x ∈ sList.map (· % d), x < d := fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hd
  have ht_lt : ∀ y ∈ tList.map (· % d), y < d := fun _ hy ↦ by
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hd
  have hec := intBsgsIntervalProg_zmod_evalAndCost hd hab (by simpa using hb) hs_lt ht_lt
  simp only [List.length_map] at hec
  have hm : 0 < sList.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb
  have hcast : (∏ i ∈ Finset.Icc a b,
      (((sList.map (· % d)).getD (i % sList.length) 0 : ZMod d) -
        ((tList.map (· % d)).getD (i / sList.length) 0 : ZMod d))) =
      (((∏ i ∈ Finset.Icc a b, intDiffSeq sList tList i) : ℕ) : ZMod d) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hj : i % sList.length < sList.length := Nat.mod_lt _ hm
    have hl : i / sList.length < tList.length :=
      (Nat.div_lt_iff_lt_mul hm).mpr (mul_comm sList.length tList.length ▸ lt_of_le_of_lt hi.2 hb)
    rw [int_getD_eq_getElem _ 0 (by simpa using hj), int_getD_eq_getElem _ 0 (by simpa using hl),
      List.getElem_map, List.getElem_map, zmod_natCast_mod, zmod_natCast_mod, intDiffSeq_def,
      int_getD_eq_getElem _ 0 hj, int_getD_eq_getElem _ 0 hl,
      Nat.cast_sub (hle _ (List.getElem_mem hj) _ (List.getElem_mem hl))]
  rw [hcast, ZMod.val_natCast] at hec; exact hec

/-- Algebraic correctness of `intBsgsIntervalProg`. -/
theorem intBsgsIntervalProg_eval {d a b : ℕ} (hd : 1 ≤ d) {sList tList : List ℕ}
    (hab : a ≤ b) (hb : b < sList.length * tList.length)
    (hle : ∀ s ∈ sList, ∀ t ∈ tList, t ≤ s) :
    intBsgsIntervalProg.evalInt (d, ((sList.map (· % d), tList.map (· % d)), (a, b))) =
      (∏ i ∈ Finset.Icc a b, intDiffSeq sList tList i) % d :=
  (int_prog_of_evalAndCost intBsgsIntervalProg
    (d, ((sList.map (· % d), tList.map (· % d)), (a, b))) _ _
    (intBsgsIntervalProg_evalAndCost hd hab hb hle)).1

/-- Explicit bit-cost bound for `intBsgsIntervalProg` valid for all `1 ≤ d` and residues `< d`. -/
theorem intBsgsIntervalProg_bitCost_le {d a b : ℕ} (hd : 1 ≤ d) {sMods tMods : List ℕ}
    (hab : a ≤ b) (hb : b < sMods.length * tMods.length)
    (hs : ∀ x ∈ sMods, x < d) (ht : ∀ y ∈ tMods, y < d) :
    intBsgsIntervalProg.bitCostInt (d, ((sMods, tMods), (a, b))) ≤
      260 * (sMods.length + tMods.length + 1) *
        (bitLen (sMods.length + tMods.length + 1)) ^ 3 * (bitLen d) ^ 2 :=
  (int_prog_of_evalAndCost intBsgsIntervalProg (d, ((sMods, tMods), (a, b))) _ _
    (intBsgsIntervalProg_zmod_evalAndCost hd hab hb hs ht)).2

/-- Lemma 5.4: under `IsStrongDivisorPair n α β δ S T` with `1 ≤ n`,
`1 ≤ d`, `0 ≤ β`, and `a ≤ b < S.prodSize * T.prodSize`, `intBsgsIntervalProg` computes the
interval product modulo `d` in deterministic time `O((bitLen d)² · n ^ β · (log (n + 2))³)`. -/
theorem intBsgsIntervalProg_bitCost_strongDivisorPair {n d a b : ℕ} {α β δ : ℝ}
    {S T : Nat.GeneralizedAP} (hn : 1 ≤ n) (hd : 1 ≤ d) (hβ : 0 ≤ β)
    (hST : IsStrongDivisorPair n α β δ S T) (hab : a ≤ b)
    (hb : b < S.prodSize * T.prodSize) :
    let sMods := S.toList.map (· % d)
    let tMods := T.toList.map (· % d)
    intBsgsIntervalProg.evalInt (d, ((sMods, tMods), (a, b))) =
      (∏ i ∈ Finset.Icc a b, intDiffSeq S.toList T.toList i) % d ∧
    (intBsgsIntervalProg.bitCostInt (d, ((sMods, tMods), (a, b))) : ℝ) ≤
      49920 * ((⌈β⌉₊ + 2 : ℕ) : ℝ) ^ 3 * (bitLen d : ℝ) ^ 2 *
        (n : ℝ) ^ β * (Real.log ((n : ℝ) + 2)) ^ 3 := by
  have hlt := (strongDivisorPair_intDiffSeq1_bounds hST).1
  obtain ⟨hev, hco⟩ := int_prog_of_evalAndCost intBsgsIntervalProg
    (d, ((S.toList.map (· % d), T.toList.map (· % d)), (a, b))) _ _
    (intBsgsIntervalProg_evalAndCost hd hab (by simpa using hb)
      fun s hs t ht ↦ (hlt s
        (by rw [S.toFinset_eq_toList_toFinset]; exact List.mem_toFinset.mpr hs) t
        (by rw [T.toFinset_eq_toList_toFinset]; exact List.mem_toFinset.mpr ht)).le)
  refine ⟨hev, ?_⟩; rw [S.length_toList, T.length_toList] at hco
  let L := S.prodSize + T.prodSize + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨_, _, _, _, _, _, _, _, hpS, hpT, _⟩ := isStrongDivisorPair_iff.mp hST
  have hL_le : (L : ℝ) ≤ 3 * (n : ℝ) ^ β := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ; push_cast [L]; linarith
  have hbL : (bitLen L : ℝ) ≤ 4 * ((⌈β⌉₊ + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
    linarith [int_bitLen_le_four_mul_log_add_two L,
      int_log_add_two_le_ceil_mul_log hn (Nat.cast_nonneg L) hL_le]
  have hcast : (intBsgsIntervalProg.bitCostInt
      (d, ((S.toList.map (· % d), T.toList.map (· % d)), (a, b))) : ℝ) ≤
      260 * (L : ℝ) * (bitLen L : ℝ) ^ 3 * (bitLen d : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hco).trans_eq (by push_cast [L]; ring)
  exact (hcast.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by positivity))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hbL 3) (by positivity) (by positivity))
    (by positivity))).trans_eq (by ring)

end Papers.arxiv_2511_10851
