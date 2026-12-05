module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SPMC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Log-Space Reduction from `sPCSP` to `sPMC` (`th:spcsp_to_spmc`, Direction 2)

This module completes **Theorem `th:spcsp_to_spmc`** (`logspace_sPCSP_to_sPMC`,
`logspaceEquiv_sPMC_sPCSP`, `main.tex:1142-1176`) and **Proposition `prop:PMC_reduction_warm-up`**
(`logspaceEquiv_sPCSPRelax_sPMC`, `main.tex:564-567`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Theorem `th:spcsp_to_spmc`, Direction 2: `sPCSP(F_M(A), B) ≤_L sPMC_N(M, Pol(A, B))` -/

section SPCSPtoSPMC

private def relOffset {sig : RelSig} (A I : FinRelStruct sig) (k : ℕ) : ℕ :=
  I.size + ((List.finRange (FinEnum.card sig.Sym)).take k).foldl
    (fun acc idx =>
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      if 0 < (A.rels R).length then acc + (I.rels R).length else acc) 0

private theorem foldl_add_init {α : Type*} (f : α → ℕ) (l : List α) (s : ℕ) :
    l.foldl (fun acc x => acc + f x) s = s + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (s + f a), ih (f a), Nat.add_assoc]

private theorem relOffset_succ {sig : RelSig} (A I : FinRelStruct sig) {k : ℕ}
    (hk : k < FinEnum.card sig.Sym) :
    let R := (FinEnum.equiv (α := sig.Sym)).symm ⟨k, hk⟩
    relOffset A I (k + 1) =
      relOffset A I k + if 0 < (A.rels R).length then (I.rels R).length else 0 := by
  simp only [relOffset]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_finRange]
  simp only [Fin.cast_mk]
  split_ifs <;> omega

private theorem relOffset_mono {sig : RelSig} (A I : FinRelStruct sig) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (h₂ : k₂ ≤ FinEnum.card sig.Sym) :
    relOffset A I k₁ ≤ relOffset A I k₂ := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := relOffset_succ A I (by omega : k < FinEnum.card sig.Sym)
      omega

private def sPCSPArList {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig) (hA : 0 < A.size)
    (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N)
    (I : FinRelStruct sig) : List {n : ℕ+ // n ≤ N} :=
  List.replicate I.size ⟨⟨A.size, hA⟩, hAN⟩ ++
  (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
    let R := (FinEnum.equiv (α := sig.Sym)).symm idx
    if hR : 0 < (A.rels R).length then
      List.replicate (I.rels R).length ⟨⟨(A.rels R).length, hR⟩, hRN R⟩
    else []

private theorem sPCSPArList_length {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig) (hA : 0 < A.size)
    (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N) (I : FinRelStruct sig) :
    (sPCSPArList A hA hAN hRN I).length = relOffset A I (FinEnum.card sig.Sym) := by
  have hflat : ∀ l : List (Fin (FinEnum.card sig.Sym)),
      (l.flatMap fun idx =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        if hR : 0 < (A.rels R).length then
          List.replicate (I.rels R).length
            (⟨⟨(A.rels R).length, hR⟩, hRN R⟩ : {n : ℕ+ // n ≤ N})
        else []).length =
      l.foldl (fun acc idx =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        if 0 < (A.rels R).length then acc + (I.rels R).length else acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons idx tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.foldl_cons, ih]
      have hstep : ∀ s : ℕ,
          tl.foldl (fun acc j =>
            let R' := (FinEnum.equiv (α := sig.Sym)).symm j
            if 0 < (A.rels R').length then acc + (I.rels R').length else acc) s =
          s + tl.foldl (fun acc j =>
            let R' := (FinEnum.equiv (α := sig.Sym)).symm j
            if 0 < (A.rels R').length then acc + (I.rels R').length else acc) 0 := by
        intro s
        simpa only [apply_ite, add_zero] using foldl_add_init
          (fun j => if 0 < (A.rels ((FinEnum.equiv (α := sig.Sym)).symm j)).length then
            (I.rels ((FinEnum.equiv (α := sig.Sym)).symm j)).length else 0) tl s
      split_ifs with hR
      · simp only [List.length_replicate, zero_add]; exact (hstep _).symm
      · simp
  have htake : (List.finRange (FinEnum.card sig.Sym)).take (FinEnum.card sig.Sym) =
      List.finRange (FinEnum.card sig.Sym) :=
    List.take_of_length_le (by simp)
  simp only [sPCSPArList, relOffset, List.length_append, List.length_replicate, hflat, htake]

private theorem sPCSPArList_getElem_var {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig)
    (hA : 0 < A.size) (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N)
    (I : FinRelStruct sig) (v : Fin I.size) :
    ∃ hlt : v.val < (sPCSPArList A hA hAN hRN I).length,
      ((sPCSPArList A hA hAN hRN I)[v.val]'hlt).1.val = A.size := by
  have hlt : v.val < (sPCSPArList A hA hAN hRN I).length := by
    rw [sPCSPArList_length]
    have hle : I.size ≤ relOffset A I (FinEnum.card sig.Sym) := by
      have h := relOffset_mono A I (Nat.zero_le (FinEnum.card sig.Sym)) le_rfl
      simp only [relOffset, List.take_zero, List.foldl_nil, add_zero] at h
      exact h
    omega
  refine ⟨hlt, ?_⟩
  simp only [sPCSPArList]
  rw [List.getElem_append_left (by simp [v.isLt]), List.getElem_replicate]
  rfl

private theorem sPCSPArList_getElem_rel {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig)
    (hA : 0 < A.size) (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N)
    (I : FinRelStruct sig) (idx : Fin (FinEnum.card sig.Sym))
    (hR : 0 < (A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length)
    (r : Fin (I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length) :
    ∃ hlt : relOffset A I idx.val + r.val < (sPCSPArList A hA hAN hRN I).length,
      ((sPCSPArList A hA hAN hRN I)[relOffset A I idx.val + r.val]'hlt).1.val =
        (A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length := by
  have hlt1 : relOffset A I idx.val + r.val < relOffset A I (idx.val + 1) := by
    rw [relOffset_succ A I idx.isLt]
    simp only [Fin.eta, hR, ↓reduceIte]
    have := r.isLt; omega
  have hlt2 : relOffset A I (idx.val + 1) ≤ relOffset A I (FinEnum.card sig.Sym) :=
    relOffset_mono A I idx.isLt le_rfl
  have hlt : relOffset A I idx.val + r.val < (sPCSPArList A hA hAN hRN I).length := by
    rw [sPCSPArList_length]; omega
  refine ⟨hlt, ?_⟩
  let block (j : Fin (FinEnum.card sig.Sym)) : List {n : ℕ+ // n ≤ N} :=
    let R := (FinEnum.equiv (α := sig.Sym)).symm j
    if hR' : 0 < (A.rels R).length then
      List.replicate (I.rels R).length ⟨⟨(A.rels R).length, hR'⟩, hRN R⟩
    else []
  let repA : List {n : ℕ+ // n ≤ N} := List.replicate I.size ⟨⟨A.size, hA⟩, hAN⟩
  have hsplit : List.finRange (FinEnum.card sig.Sym) =
      (List.finRange (FinEnum.card sig.Sym)).take idx.val ++
        idx :: (List.finRange (FinEnum.card sig.Sym)).drop (idx.val + 1) := by
    have h := List.take_append_drop idx.val (List.finRange (FinEnum.card sig.Sym))
    rw [List.drop_eq_getElem_cons (by simp [idx.isLt]), List.getElem_finRange] at h
    exact h.symm
  have hpref_len :
      (repA ++ ((List.finRange (FinEnum.card sig.Sym)).take idx.val).flatMap block).length =
      relOffset A I idx.val := by
    have hflat : ∀ l : List (Fin (FinEnum.card sig.Sym)),
        (l.flatMap block).length = l.foldl (fun acc j =>
          let R' := (FinEnum.equiv (α := sig.Sym)).symm j
          if 0 < (A.rels R').length then acc + (I.rels R').length else acc) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons j tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.foldl_cons, ih, block]
        have hstep : ∀ s : ℕ,
            tl.foldl (fun acc j' =>
              let R' := (FinEnum.equiv (α := sig.Sym)).symm j'
              if 0 < (A.rels R').length then acc + (I.rels R').length else acc) s =
            s + tl.foldl (fun acc j' =>
              let R' := (FinEnum.equiv (α := sig.Sym)).symm j'
              if 0 < (A.rels R').length then acc + (I.rels R').length else acc) 0 := by
          intro s
          simpa only [apply_ite, add_zero] using foldl_add_init
            (fun j' => if 0 < (A.rels ((FinEnum.equiv (α := sig.Sym)).symm j')).length then
              (I.rels ((FinEnum.equiv (α := sig.Sym)).symm j')).length else 0) tl s
        split_ifs with hR'
        · simp only [List.length_replicate, zero_add]; exact (hstep _).symm
        · simp
    simp only [relOffset, repA, List.length_append, List.length_replicate, hflat]
  let bigList : List {n : ℕ+ // n ≤ N} :=
    (repA ++ ((List.finRange (FinEnum.card sig.Sym)).take idx.val).flatMap block) ++
    (block idx ++ ((List.finRange (FinEnum.card sig.Sym)).drop (idx.val + 1)).flatMap block)
  have harEq : sPCSPArList A hA hAN hRN I = bigList := by
    change repA ++ (List.finRange (FinEnum.card sig.Sym)).flatMap block = _
    dsimp only [bigList]
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append, List.append_assoc]
  have hget_eq : ((sPCSPArList A hA hAN hRN I)[relOffset A I idx.val + r.val]'hlt) =
      (block idx)[r.val]'(by simp [block, hR, r.isLt]) := by
    have hlt' : relOffset A I idx.val + r.val < bigList.length := harEq ▸ hlt
    have h1 : ((sPCSPArList A hA hAN hRN I)[relOffset A I idx.val + r.val]'hlt) =
        bigList[relOffset A I idx.val + r.val]'hlt' := by
      generalize sPCSPArList A hA hAN hRN I = s at hlt harEq ⊢
      subst harEq; rfl
    rw [h1]
    dsimp only [bigList]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by
      simp only [hpref_len, Nat.add_sub_cancel_left, block, hR, ↓reduceDIte, List.length_replicate]
      exact r.isLt)]
    simp only [hpref_len, Nat.add_sub_cancel_left]
  rw [hget_eq]
  simp [block, hR]

private def sPCSPCond {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig) (hA : 0 < A.size)
    (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N)
    (I : FinRelStruct sig) : MinorCondition N where
  numVars := (sPCSPArList A hA hAN hRN I).length
  varAr i := (sPCSPArList A hA hAN hRN I)[i.val]'i.isLt
  eqns :=
    (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      if hR : 0 < (A.rels R).length then
        (List.finRange (I.rels R).length).flatMap fun r =>
          (List.finRange (sig.ar R)).map fun i =>
            let v := (I.rels R)[r.val] i
            let hvar := sPCSPArList_getElem_var A hA hAN hRN I v
            let hrel := sPCSPArList_getElem_rel A hA hAN hRN I idx hR r
            { lhs := ⟨v.val, hvar.1⟩
              rhs := ⟨relOffset A I idx.val + r.val, hrel.1⟩
              map := fun k =>
                have hk : k.val < (A.rels R).length := hrel.2 ▸ k.isLt
                ⟨(((A.rels R)[k.val]'hk) i).val,
                  hvar.2.symm ▸ (((A.rels R)[k.val]'hk) i).isLt⟩ }
      else []

private theorem sPCSPCond_eqns_raw {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig)
    (hA : 0 < A.size) (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N)
    (I : FinRelStruct sig) :
    (minorConditionToRaw (sPCSPCond A hA hAN hRN I)).2 =
      (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        if 0 < (A.rels R).length then
          (List.range (I.rels R).length).flatMap fun r =>
            (List.range (sig.ar R)).map fun iNat =>
              if hi : iNat < (sig.ar R : ℕ) then
                let tup := ((I.rels R).map fun t =>
                  (List.finRange (sig.ar R)).map fun j => (t j).val)[r]?.getD []
                ((tup[iNat]?.getD 0, relOffset A I idx.val + r),
                  (List.finRange (A.rels R).length).map fun k => ((A.rels R)[k.val] ⟨iNat, hi⟩).val)
              else ((0, 0), [])
        else [] := by
  rw [minorConditionToRaw_snd]
  dsimp only [sPCSPCond]
  rw [List.map_flatMap]
  refine List.flatMap_congr fun idx _ => ?_
  split_ifs with hR
  · rw [List.map_flatMap]
    have hrr :
        (List.finRange (I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length).map Fin.val =
        List.range (I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length :=
      List.ext_getElem (by simp) fun j _ _ => by simp
    rw [← hrr, List.flatMap_map]
    refine List.flatMap_congr fun r _ => ?_
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx) : ℕ) := by simpa using hi1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, hi, ↓reduceDIte,
      Function.comp_apply, Fin.cast_mk]
    have htup_get :
        ((I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).map fun t =>
          (List.finRange (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx))).map fun j =>
            (t j).val)[r.val]? =
        some ((List.finRange (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx))).map fun j =>
          ((I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx))[r.val] j).val) := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp
    have hi_get :
        ((List.finRange (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx))).map fun j =>
          ((I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx))[r.val] j).val)[i]? =
        some (((I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx))[r.val]) ⟨i, hi⟩).val := by
      rw [List.getElem?_eq_getElem (by simp [hi])]
      simp
    simp only [htup_get, Option.getD_some, hi_get]
    refine Prod.ext rfl ?_
    have hrel := sPCSPArList_getElem_rel A hA hAN hRN I idx hR r
    have hlen : ((sPCSPArList A hA hAN hRN I)[relOffset A I idx.val + r.val]'hrel.1).1.val =
        (A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length := hrel.2
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
    have hidx : ∀ (l : List (Fin (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx)) → Fin A.size))
        (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a = b →
        ((l[a]'ha) ⟨i, hi⟩).val = ((l[b]'hb) ⟨i, hi⟩).val := by
      rintro l a _ ha hb rfl; rfl
    simp only [List.getElem_map]
    exact hidx _ _ _ _ _ (by simp)
  · simp

private theorem logspace_sPCSPCond {sig : RelSig} {N : ℕ+} (A : FinRelStruct sig)
    (hA : 0 < A.size) (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N) :
    ComputableInLogSpace (sPCSPCond A hA hAN hRN) (encFinRelStruct sig) (encMinorCondition N) := by
  have hraw : ComputableInLogSpace (finRelStructToRaw (sig := sig)) (encFinRelStruct sig)
      (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInLogSpace.of_eq fun I => (encFinRelStruct_apply sig I).symm
  have hsize : ComputableInLogSpace (fun I : FinRelStruct sig => I.size)
      (encFinRelStruct sig) encUnary :=
    (ComputableInLogSpace.fst' hraw).congr_fun fun I => (finRelStructToRaw_fst I).symm
  have htables : ComputableInLogSpace (fun I : FinRelStruct sig => (finRelStructToRaw I).2)
      (encFinRelStruct sig) (encList (encList (encList encNat))) :=
    ComputableInLogSpace.snd' hraw
  have hrelTbl : ∀ idx : Fin (FinEnum.card sig.Sym),
      ComputableInLogSpace
        (fun I : FinRelStruct sig =>
          let R := (FinEnum.equiv (α := sig.Sym)).symm idx
          (I.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val)
        (encFinRelStruct sig) (encList (encList encNat)) := by
    intro idx
    refine ((ComputableInLogSpace.optionGetD []).comp
      (ComputableInLogSpace.getElem?' htables (ComputableInLogSpace.const idx.val))).congr_fun
        fun I => ?_
    dsimp only [Function.comp_apply]
    rw [finRelStructToRaw_snd, List.getElem?_eq_getElem (by simp [idx.isLt])]
    simp only [Option.getD_some, List.getElem_map]
    have hfin : (List.finRange (FinEnum.card sig.Sym))[idx.val]'(by simp [idx.isLt]) = idx := by
      simp
    exact (congrArg (fun j : Fin (FinEnum.card sig.Sym) =>
      (I.rels ((FinEnum.equiv (α := sig.Sym)).symm j)).map fun t =>
        (List.finRange (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm j))).map fun i =>
          (t i).val) hfin).symm
  have hrelLen : ∀ idx : Fin (FinEnum.card sig.Sym),
      ComputableInLogSpace
        (fun I : FinRelStruct sig => (I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length)
        (encFinRelStruct sig) encUnary := by
    intro idx
    exact (ComputableInLogSpace.listLength.comp' (hrelTbl idx)).congr_fun fun I => by simp
  have hoff : ∀ k : ℕ, k ≤ FinEnum.card sig.Sym →
      ComputableInLogSpace (fun I : FinRelStruct sig => relOffset A I k)
        (encFinRelStruct sig) encUnary := by
    intro k hk
    induction k with
    | zero => exact hsize.congr_fun fun I => by simp [relOffset]
    | succ k ih =>
      let idx : Fin (FinEnum.card sig.Sym) := ⟨k, hk⟩
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      by_cases hR : 0 < (A.rels R).length
      · exact (ComputableInLogSpace.unaryAdd (ih (by omega)) (hrelLen idx)).congr_fun fun I => by
          rw [relOffset_succ A I hk]; simp [R, idx, hR]
      · exact (ih (by omega)).congr_fun fun I => by
          rw [relOffset_succ A I hk]; simp [R, idx, hR]
  -- Part 1: `varAr` list in LogSpace.
  have harPart0 : ComputableInLogSpace
      (fun I : FinRelStruct sig => List.replicate I.size A.size)
      (encFinRelStruct sig) (encList encUnary) :=
    (logspace_map_range hsize (ComputableInLogSpace.const A.size)).congr_fun fun I => by
      simp
  have harRest : ∀ l : List (Fin (FinEnum.card sig.Sym)),
      ComputableInLogSpace
        (fun I : FinRelStruct sig => l.flatMap fun idx =>
          let R := (FinEnum.equiv (α := sig.Sym)).symm idx
          if 0 < (A.rels R).length then List.replicate (I.rels R).length (A.rels R).length else [])
        (encFinRelStruct sig) (encList encUnary) := by
    intro l
    induction l with
    | nil => exact ComputableInLogSpace.const []
    | cons idx tl ih =>
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      by_cases hR : 0 < (A.rels R).length
      · have hhd : ComputableInLogSpace
            (fun I : FinRelStruct sig => List.replicate (I.rels R).length (A.rels R).length)
            (encFinRelStruct sig) (encList encUnary) :=
          (logspace_map_range (hrelLen idx)
            (ComputableInLogSpace.const (A.rels R).length)).congr_fun
            fun I => by simp [R]
        exact (ComputableInLogSpace.listAppend hhd ih).congr_fun fun I => by simp [R, hR]
      · exact ih.congr_fun fun I => by simp [R, hR]
  have hvarAr : ComputableInLogSpace
      (fun I : FinRelStruct sig => (minorConditionToRaw (sPCSPCond A hA hAN hRN I)).1)
      (encFinRelStruct sig) (encList encUnary) := by
    refine (ComputableInLogSpace.listAppend harPart0
      (harRest (List.finRange (FinEnum.card sig.Sym)))).congr_fun fun I => ?_
    rw [minorConditionToRaw_fst]
    dsimp only [sPCSPCond]
    have hmap : ∀ l : List {n : ℕ+ // n ≤ N},
        (List.finRange l.length).map (fun i => (l[i.val]'i.isLt).1.val) =
          l.map (fun x => x.1.val) :=
      fun l => List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hmap]
    unfold sPCSPArList
    rw [List.map_append, List.map_replicate, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun idx _ => ?_
    by_cases hR : 0 < (A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length <;> simp [hR]
  -- Part 2: `eqns` list in LogSpace.
  let encEq : (ℕ × ℕ) × List ℕ ↪ List Bool :=
    encPair (encPair encNat encNat) (encList encUnary)
  have heqForSym : ∀ idx : Fin (FinEnum.card sig.Sym),
      ComputableInLogSpace
        (fun I : FinRelStruct sig =>
          let R := (FinEnum.equiv (α := sig.Sym)).symm idx
          if 0 < (A.rels R).length then
            (List.range (I.rels R).length).flatMap fun r =>
              (List.range (sig.ar R)).map fun iNat =>
                if hi : iNat < (sig.ar R : ℕ) then
                  let tup := ((I.rels R).map fun t =>
                    (List.finRange (sig.ar R)).map fun j => (t j).val)[r]?.getD []
                  ((tup[iNat]?.getD 0, relOffset A I idx.val + r),
                    (List.finRange (A.rels R).length).map fun k => ((A.rels R)[k.val] ⟨iNat,
                      hi⟩).val)
                else ((0, 0), [])
          else [])
        (encFinRelStruct sig) (encList encEq) := by
    intro idx
    let R := (FinEnum.equiv (α := sig.Sym)).symm idx
    by_cases hR : 0 < (A.rels R).length
    · have hperR : ComputableInLogSpace
          (fun p : FinRelStruct sig × ℕ =>
            (List.range (sig.ar R)).map fun iNat =>
              if hi : iNat < (sig.ar R : ℕ) then
                let tup := ((p.1.rels R).map fun t =>
                  (List.finRange (sig.ar R)).map fun j => (t j).val)[p.2]?.getD []
                ((tup[iNat]?.getD 0, relOffset A p.1 idx.val + p.2),
                  (List.finRange (A.rels R).length).map fun k => ((A.rels R)[k.val] ⟨iNat, hi⟩).val)
              else ((0, 0), []))
          (encPair (encFinRelStruct sig) encUnary) (encList encEq) := by
        let β := FinRelStruct sig × ℕ
        let encβ : β ↪ List Bool := encPair (encFinRelStruct sig) encUnary
        have hentry : ComputableInLogSpace
            (fun q : β × ℕ =>
              if hi : q.2 < (sig.ar R : ℕ) then
                let tup := ((q.1.1.rels R).map fun t =>
                  (List.finRange (sig.ar R)).map fun j => (t j).val)[q.1.2]?.getD []
                ((tup[q.2]?.getD 0, relOffset A q.1.1 idx.val + q.1.2),
                  (List.finRange (A.rels R).length).map fun k => ((A.rels R)[k.val] ⟨q.2, hi⟩).val)
              else ((0, 0), []))
            (encPair encβ encUnary) encEq := by
          have hp := ComputableInLogSpace.fst encβ encUnary
          have hiN := ComputableInLogSpace.snd encβ encUnary
          have hI := (ComputableInLogSpace.fst (encFinRelStruct sig) encUnary).comp hp
          have hr := (ComputableInLogSpace.snd (encFinRelStruct sig) encUnary).comp hp
          have htup : ComputableInLogSpace
              (fun q : β × ℕ =>
                ((q.1.1.rels R).map fun t =>
                  (List.finRange (sig.ar R)).map fun j => (t j).val)[q.1.2]?.getD [])
              (encPair encβ encUnary) (encList encNat) :=
            (ComputableInLogSpace.optionGetD []).comp
              (ComputableInLogSpace.getElem?' ((hrelTbl idx).comp hI) hr)
          have hlhs : ComputableInLogSpace
              (fun q : β × ℕ =>
                (((q.1.1.rels R).map fun t =>
                  (List.finRange (sig.ar R)).map fun j => (t j).val)[q.1.2]?.getD [])[q.2]?.getD 0)
              (encPair encβ encUnary) encNat :=
            (ComputableInLogSpace.optionGetD 0).comp (ComputableInLogSpace.getElem?' htup hiN)
          have hrhs : ComputableInLogSpace
              (fun q : β × ℕ => relOffset A q.1.1 idx.val + q.1.2)
              (encPair encβ encUnary) encNat :=
            ComputableInLogSpace.unaryToBinary
              (ComputableInLogSpace.unaryAdd ((hoff idx.val idx.isLt.le).comp hI) hr)
          let mapConst (iNat : ℕ) : List ℕ :=
            if hi : iNat < (sig.ar R : ℕ) then
              (List.finRange (A.rels R).length).map fun k => ((A.rels R)[k.val] ⟨iNat, hi⟩).val
            else []
          have hmap : ComputableInLogSpace
              (fun q : β × ℕ => mapConst (min q.2 (sig.ar R : ℕ)))
              (encPair encβ encUnary) (encList encUnary) :=
            (ComputableInLogSpace.unaryBoundedMap (sig.ar R : ℕ) mapConst).comp hiN
          have hilt := ComputableInLogSpace.unaryLt hiN (ComputableInLogSpace.const (sig.ar R : ℕ))
          exact (ComputableInLogSpace.ite_decide hilt ((hlhs.pair hrhs).pair hmap)
            (ComputableInLogSpace.const ((0, 0), []))).congr_fun fun q => by
              by_cases hi : q.2 < (sig.ar R : ℕ)
              · simp [hi, mapConst, Nat.min_eq_left hi.le]
              · simp [hi]
        exact ComputableInLogSpace.map_range_const (sig.ar R : ℕ) hentry
      exact (logspace_flatMap_range (hrelLen idx) hperR).congr_fun fun I => by simp [R, hR]
    · exact (ComputableInLogSpace.const []).congr_fun fun I => by simp [R, hR]
  have heqns : ComputableInLogSpace
      (fun I : FinRelStruct sig => (minorConditionToRaw (sPCSPCond A hA hAN hRN I)).2)
      (encFinRelStruct sig) (encList encEq) := by
    have hrec : ∀ l : List (Fin (FinEnum.card sig.Sym)),
        ComputableInLogSpace
          (fun I : FinRelStruct sig => l.flatMap fun idx =>
            let R := (FinEnum.equiv (α := sig.Sym)).symm idx
            if 0 < (A.rels R).length then
              (List.range (I.rels R).length).flatMap fun r =>
                (List.range (sig.ar R)).map fun iNat =>
                  if hi : iNat < (sig.ar R : ℕ) then
                    let tup := ((I.rels R).map fun t =>
                      (List.finRange (sig.ar R)).map fun j => (t j).val)[r]?.getD []
                    ((tup[iNat]?.getD 0, relOffset A I idx.val + r),
                      (List.finRange (A.rels R).length).map fun k => ((A.rels R)[k.val] ⟨iNat,
                        hi⟩).val)
                  else ((0, 0), [])
            else [])
          (encFinRelStruct sig) (encList encEq) := by
      intro l
      induction l with
      | nil => exact ComputableInLogSpace.const []
      | cons idx tl ih => exact ComputableInLogSpace.listAppend (heqForSym idx) ih
    exact (hrec (List.finRange (FinEnum.card sig.Sym))).congr_fun fun I =>
      sPCSPCond_eqns_raw A hA hAN hRN I
  exact (hvarAr.pair heqns).congr fun I => encMinorCondition_apply N _

/-- **Theorem `th:spcsp_to_spmc`, Direction 2** (`main.tex:1146-1176`):
If `N ≥ |A|` and `N ≥ |R^A|` for every relation symbol `R`, then `sPCSP(F_M(A), B)` reduces in
logarithmic space to `sPMC_N(M, Pol(A, B))`. -/
theorem logspace_sPCSP_to_sPMC {sig : RelSig} (M : Minion) (N : ℕ+) (A B : FinRelStruct sig)
    (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N) :
    LogSpacePromiseSearchRed (encFinRelStruct sig) (encMinorCondition N)
      (sPCSP (freeStruct M A) B) (sPMCPol (h := N) M A B) := by
  by_cases hA : 0 < A.size
  · let idCode : ℕ := encodeTuple A.size (id : Fin A.size → Fin A.size)
    let g (x : FinRelStruct sig × List Bool) : List Bool :=
      let fs := frames x.2
      encList encBits ((List.range x.1.size).map fun v =>
        (frames (fs[v]?.getD []))[idCode]?.getD [])
    have hg : ComputableInLogSpace g (encPair (encFinRelStruct sig) encBits) encBits := by
      let α := FinRelStruct sig × List Bool
      let encα : α ↪ List Bool := encPair (encFinRelStruct sig) encBits
      have hraw : ComputableInLogSpace (fun x : α => finRelStructToRaw x.1)
          encα (encPair encUnary (encList (encList (encList encNat)))) :=
        (ComputableInLogSpace.of_eq fun I => (encFinRelStruct_apply sig I).symm).comp
          (ComputableInLogSpace.fst _ _)
      have hsize : ComputableInLogSpace (fun x : α => x.1.size) encα encUnary :=
        (ComputableInLogSpace.fst' hraw).congr_fun fun x => (finRelStructToRaw_fst x.1).symm
      have hfs : ComputableInLogSpace (fun x : α => frames x.2) encα (encList encBits) :=
        logspace_frames.comp (ComputableInLogSpace.snd _ _)
      have hbody : ComputableInLogSpace
          (fun p : α × ℕ => (frames ((frames p.1.2)[p.2]?.getD []))[idCode]?.getD [])
          (encPair encα encUnary) encBits := by
        have htbl : ComputableInLogSpace
            (fun p : α × ℕ => (frames p.1.2)[p.2]?.getD [])
            (encPair encα encUnary) encBits :=
          (ComputableInLogSpace.optionGetD []).comp
            (ComputableInLogSpace.getElem?' (hfs.comp (ComputableInLogSpace.fst encα encUnary))
              (ComputableInLogSpace.snd encα encUnary))
        exact (ComputableInLogSpace.optionGetD []).comp
          (ComputableInLogSpace.getElem?' (logspace_frames.comp htbl)
            (ComputableInLogSpace.const idCode))
      exact (logspace_map_range hsize hbody).encoding_comp
    refine ⟨sPCSPCond A hA hAN hRN, g, logspace_sPCSPCond A hA hAN hRN, hg, ?_, ?_⟩
    -- Promise preservation: `I → F_M(A) → M ⊨ Φ_I`.
    · intro I ⟨F⟩
      -- Extract `g_{R, r} ∈ M(|R^A|)` for each `R` with `|R^A| > 0` and `r ∈ I.rels R`.
      have hwitness : ∀ (idx : Fin (FinEnum.card sig.Sym))
          (hR : 0 < (A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length)
          (r : Fin (I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length),
          ∃ p : M.Elem ⟨(A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length, hR⟩,
            ∀ i : Fin (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx)),
              freeStructDomEquiv M hA (F ((I.rels ((FinEnum.equiv (α :=
                sig.Sym)).symm idx))[r.val] i)) =
                M.minor (m := pnatOfPos A.size hA) p fun k =>
                  (A.rels ((FinEnum.equiv (α := sig.Sym)).symm idx))[k.val] i := by
        intro idx hR r
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        have hmem := F.map_rel R _ (List.getElem_mem r.isLt)
        obtain ⟨_, p, hp⟩ := (freeStruct_mem_rel_iff M hA R _).mp hmem
        exact ⟨p, hp⟩
      choose wit hwit using hwitness
      -- Build the assignment by locating each variable index in `arList`.
      let Φ := sPCSPCond A hA hAN hRN I
      let blockVal (idx : Fin (FinEnum.card sig.Sym)) :
          List (Σ n : {n : ℕ+ // n ≤ N}, M.Elem n.1) :=
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        if hR : 0 < (A.rels R).length then
          (List.finRange (I.rels R).length).map fun r =>
            ⟨⟨⟨(A.rels R).length, hR⟩, hRN R⟩, wit idx hR r⟩
        else []
      let allVals : List (Σ n : {n : ℕ+ // n ≤ N}, M.Elem n.1) :=
        (List.finRange I.size).map (fun v =>
          ⟨⟨⟨A.size, hA⟩, hAN⟩, freeStructDomEquiv M hA (F v)⟩) ++
        (List.finRange (FinEnum.card sig.Sym)).flatMap blockVal
      have hfst_eq : allVals.map Sigma.fst =
          (List.finRange Φ.numVars).map Φ.varAr := by
        have hmap_ar : (List.finRange Φ.numVars).map Φ.varAr =
            List.replicate I.size ⟨⟨A.size, hA⟩, hAN⟩ ++
            (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
              let R := (FinEnum.equiv (α := sig.Sym)).symm idx
              if hR : 0 < (A.rels R).length then
                List.replicate (I.rels R).length ⟨⟨(A.rels R).length, hR⟩, hRN R⟩
              else [] := by
          dsimp only [Φ, sPCSPCond, sPCSPArList]
          exact List.ext_getElem (by simp) fun j hj1 hj2 => by simp
        rw [hmap_ar]
        simp only [allVals, List.map_append, List.map_map, List.map_flatMap]
        congr 1
        · exact List.ext_getElem (by simp) fun j hj1 hj2 => by simp
        · refine List.flatMap_congr fun idx _ => ?_
          simp only [blockVal]
          split_ifs with hR
          · exact List.ext_getElem (by simp) fun j hj1 hj2 => by simp
          · rfl
      have hall_len : allVals.length = Φ.numVars := by
        have := congrArg List.length hfst_eq
        simpa using this
      have hall_fst : ∀ k : Fin Φ.numVars,
          (allVals[k.val]'(by rw [hall_len]; exact k.isLt)).1 = Φ.varAr k := by
        intro k
        have hk := (List.ext_getElem_iff.mp hfst_eq).2 k.val (by simp [hall_len, k.isLt])
          (by simp [k.isLt])
        simpa using hk
      let assignVal (k : Fin Φ.numVars) : M.Elem (Φ.varAr k).1 :=
        cast (congrArg (fun x : {n : ℕ+ // n ≤ N} => M.Elem x.1) (hall_fst k))
          (allVals[k.val]'(by rw [hall_len]; exact k.isLt)).2
      refine ⟨⟨assignVal, fun (e : MinorEq (fun i : Fin (sPCSPArList A hA hAN hRN I).length =>
          ((sPCSPArList A hA hAN hRN I)[i.val]'i.isLt).1)) he => ?_⟩⟩
      change e ∈ List.flatMap _ _ at he
      rw [List.mem_flatMap] at he
      obtain ⟨idx, _, he⟩ := he
      dsimp only at he
      split_ifs at he with hR
      · rw [List.mem_flatMap] at he
        obtain ⟨r, _, he⟩ := he
        rw [List.mem_map] at he
        obtain ⟨i, _, rfl⟩ := he
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        let v := (I.rels R)[r.val] i
        -- Identify `allVals[v.val]` and `allVals[relOffset A I idx.val + r.val]`.
        have hlhs_entry : ∀ hlt : v.val < allVals.length,
            allVals[v.val]'hlt = ⟨⟨⟨A.size, hA⟩, hAN⟩, freeStructDomEquiv M hA (F v)⟩ := by
          intro hlt
          dsimp only [allVals]
          rw [List.getElem_append_left (by simp [v.isLt])]
          simp
        have hrhs_entry : ∀ (hlt : relOffset A I idx.val + r.val < allVals.length),
            allVals[relOffset A I idx.val + r.val]'hlt =
              ⟨⟨⟨(A.rels R).length, hR⟩, hRN R⟩, wit idx hR r⟩ := by
          intro hlt
          have hsplit : List.finRange (FinEnum.card sig.Sym) =
              (List.finRange (FinEnum.card sig.Sym)).take idx.val ++
                idx :: (List.finRange (FinEnum.card sig.Sym)).drop (idx.val + 1) := by
            have h := List.take_append_drop idx.val (List.finRange (FinEnum.card sig.Sym))
            rw [List.drop_eq_getElem_cons (by simp [idx.isLt]), List.getElem_finRange] at h
            exact h.symm
          let aPos : ℕ+ := pnatOfPos A.size hA
          let aSub : {n : ℕ+ // n ≤ N} := ⟨aPos, hAN⟩
          let varVals : List (Σ n : {n : ℕ+ // n ≤ N}, M.Elem n.1) :=
            (List.finRange I.size).map fun (u : Fin I.size) =>
              ⟨aSub, freeStructDomEquiv M hA (F u)⟩
          have hpref :
              (varVals ++
                ((List.finRange (FinEnum.card sig.Sym)).take idx.val).flatMap blockVal).length =
              relOffset A I idx.val := by
            have hflat : ∀ l : List (Fin (FinEnum.card sig.Sym)),
                (l.flatMap blockVal).length = l.foldl (fun acc j =>
                  let R' := (FinEnum.equiv (α := sig.Sym)).symm j
                  if 0 < (A.rels R').length then acc + (I.rels R').length else acc) 0 := by
              intro l
              induction l with
              | nil => rfl
              | cons j tl ih =>
                simp only [List.flatMap_cons, List.length_append, List.foldl_cons, ih, blockVal]
                have hstep : ∀ s : ℕ,
                    tl.foldl (fun acc j' =>
                      let R' := (FinEnum.equiv (α := sig.Sym)).symm j'
                      if 0 < (A.rels R').length then acc + (I.rels R').length else acc) s =
                    s + tl.foldl (fun acc j' =>
                      let R' := (FinEnum.equiv (α := sig.Sym)).symm j'
                      if 0 < (A.rels R').length then acc + (I.rels R').length else acc) 0 := by
                  intro s
                  simpa only [apply_ite, add_zero] using foldl_add_init
                    (fun j' => if 0 < (A.rels ((FinEnum.equiv (α := sig.Sym)).symm j')).length then
                      (I.rels ((FinEnum.equiv (α := sig.Sym)).symm j')).length else 0) tl s
                split_ifs with hR'
                · simp only [List.length_map, List.length_finRange, zero_add]; exact (hstep _).symm
                · simp
            rw [List.length_append, hflat, relOffset]
            congr 1
            dsimp only [varVals]
            rw [List.length_map, List.length_finRange]
          let bigVals : List (Σ n : {n : ℕ+ // n ≤ N}, M.Elem n.1) :=
            (varVals ++ ((List.finRange (FinEnum.card sig.Sym)).take idx.val).flatMap blockVal) ++
            (blockVal idx ++
              ((List.finRange (FinEnum.card sig.Sym)).drop (idx.val + 1)).flatMap blockVal)
          have hallEq : allVals = bigVals := by
            change varVals ++ (List.finRange (FinEnum.card sig.Sym)).flatMap blockVal = _
            dsimp only [bigVals]
            conv_lhs => rw [hsplit]
            simp [List.flatMap_append, List.append_assoc]
          have hlt' : relOffset A I idx.val + r.val < bigVals.length := hallEq ▸ hlt
          have h1 : allVals[relOffset A I idx.val + r.val]'hlt =
              bigVals[relOffset A I idx.val + r.val]'hlt' := by
            generalize allVals = s at hlt hallEq ⊢
            subst hallEq; rfl
          rw [h1]
          dsimp only [bigVals]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by
            simp only [hpref, Nat.add_sub_cancel_left, blockVal, hR, ↓reduceDIte, List.length_map,
              List.length_finRange]; exact r.isLt)]
          simp [hpref, blockVal, hR, R]
        -- Finish the minor equation via dependent cast helper.
        have hcast_eq : ∀ {n₁ n₂ m₁ m₂ : ℕ+} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂)
            (x : M.Elem n₁) (y : M.Elem n₂) (π : Fin n₂ → Fin n₁) (π' : Fin m₂ → Fin m₁),
            x = M.minor y π →
            (∀ k : Fin n₂, (π k).val = (π' ⟨k.val, h₂ ▸ k.isLt⟩).val) →
            cast (congrArg M.Elem h₁) x = M.minor (cast (congrArg M.Elem h₂) y) π' := by
          rintro n₁ n₂ m₁ m₂ rfl rfl x y π π' hxy hm
          have : π = π' := funext fun k => Fin.ext (hm k)
          simpa [this] using hxy
        have hcast_sigma : ∀ {a b : {n : ℕ+ // n ≤ N}}
            {s : Σ n : {n : ℕ+ // n ≤ N}, M.Elem n.1} {y : M.Elem a.1}
            (hs : s = ⟨a, y⟩) (h1 : s.1 = b) (h2 : a = b),
            cast (congrArg (fun n : {n : ℕ+ // n ≤ N} => M.Elem n.1) h1) s.2 =
              cast (congrArg M.Elem (congrArg Subtype.val h2)) y := by
          rintro _ _ _ _ rfl _ rfl; rfl
        have h1 : ∀ (k : Fin Φ.numVars) (n0 : {n : ℕ+ // n ≤ N}) (x0 : M.Elem n0.1)
            (he : allVals[k.val]'(by rw [hall_len]; exact k.isLt) = ⟨n0, x0⟩),
            ∃ (hn : n0.1 = (Φ.varAr k).1), assignVal k = cast (congrArg M.Elem hn) x0 := by
          intro k n0 x0 he
          have hn : n0 = Φ.varAr k := by
            have := hall_fst k; rw [he] at this; exact this
          refine ⟨congrArg Subtype.val hn, ?_⟩
          exact hcast_sigma he (hall_fst k) hn
        obtain ⟨hn1, hval1⟩ := h1 ⟨v.val, (sPCSPArList_getElem_var A hA hAN hRN I v).1⟩
          ⟨⟨A.size, hA⟩, hAN⟩ (freeStructDomEquiv M hA (F v)) (hlhs_entry _)
        obtain ⟨hn2, hval2⟩ := h1
          ⟨relOffset A I idx.val + r.val, (sPCSPArList_getElem_rel A hA hAN hRN I idx hR r).1⟩
          ⟨⟨(A.rels R).length, hR⟩, hRN R⟩ (wit idx hR r) (hrhs_entry _)
        change assignVal ⟨v.val, (sPCSPArList_getElem_var A hA hAN hRN I v).1⟩ =
          M.minor (assignVal ⟨relOffset A I idx.val + r.val,
            (sPCSPArList_getElem_rel A hA hAN hRN I idx hR r).1⟩) _
        rw [hval1, hval2]
        exact hcast_eq hn1 hn2 _ _ _ _ (hwit idx hR r i) fun k => rfl
      · cases he
    -- Solution pullback: from `H : MinorAssignment Φ_I (Pol(A, B))` extract `F : I → B`.
    · intro I w hprom hw
      obtain ⟨F_free⟩ := hprom
      obtain ⟨a, rfl⟩ := hw
      have hv_lt : ∀ v : Fin I.size, v.val < (sPCSPCond A hA hAN hRN I).numVars := fun v =>
        (sPCSPArList_getElem_var A hA hAN hRN I v).1
      have hv_ar : ∀ v : Fin I.size,
          ((sPCSPCond A hA hAN hRN I).varAr ⟨v.val, hv_lt v⟩).1.val = A.size := fun v =>
        (sPCSPArList_getElem_var A hA hAN hRN I v).2
      let fDom (v : Fin I.size) : Fin B.size :=
        (a.val ⟨v.val, hv_lt v⟩).toFun
          (fun k => ⟨k.val, by rw [← hv_ar v]; exact k.isLt⟩)
      have hfRelIdx : ∀ (idx : Fin (FinEnum.card sig.Sym))
          (t : Fin (sig.ar ((FinEnum.equiv (α := sig.Sym)).symm idx)) → Fin I.size),
          t ∈ I.rels ((FinEnum.equiv (α := sig.Sym)).symm idx) →
          (fDom ∘ t) ∈ B.rels ((FinEnum.equiv (α := sig.Sym)).symm idx) := by
        intro idx t ht
        let R' := (FinEnum.equiv (α := sig.Sym)).symm idx
        obtain ⟨rIdx, hrIdx, rfl⟩ := List.mem_iff_getElem.mp ht
        have hR : 0 < (A.rels R').length :=
          ((freeStruct_mem_rel_iff M hA R' _).mp (F_free.map_rel R' _ (List.getElem_mem hrIdx))).1
        let r : Fin (I.rels R').length := ⟨rIdx, hrIdx⟩
        let hrel := sPCSPArList_getElem_rel A hA hAN hRN I idx hR r
        have heq_mem : ∀ i : Fin (sig.ar R'),
            fDom ((I.rels R')[r.val] i) =
              (a.val ⟨relOffset A I idx.val + r.val, hrel.1⟩).toFun
                (fun k => ((A.rels R')[k.val]'(hrel.2 ▸ k.isLt)) i) := by
          intro i
          let v := (I.rels R')[r.val] i
          let hvar := sPCSPArList_getElem_var A hA hAN hRN I v
          let e : MinorEq (fun i : Fin (sPCSPArList A hA hAN hRN I).length =>
              ((sPCSPArList A hA hAN hRN I)[i.val]'i.isLt).1) :=
            { lhs := ⟨v.val, hvar.1⟩
              rhs := ⟨relOffset A I idx.val + r.val, hrel.1⟩
              map := fun k =>
                have hk : k.val < (A.rels R').length := hrel.2 ▸ k.isLt
                ⟨(((A.rels R')[k.val]'hk) i).val,
                  hvar.2.symm ▸ (((A.rels R')[k.val]'hk) i).isLt⟩ }
          have he : e ∈ (sPCSPCond A hA hAN hRN I).eqns := by
            change e ∈ List.flatMap _ _
            rw [List.mem_flatMap]
            refine ⟨idx, List.mem_finRange idx, ?_⟩
            rw [dite_eq_left_of_eq_true (eq_true hR), List.mem_flatMap]
            refine ⟨r, List.mem_finRange r, ?_⟩
            rw [List.mem_map]
            exact ⟨i, List.mem_finRange i, rfl⟩
          have hsat := a.sat e he
          have harg := congrFun (congrArg RelHom.toFun hsat)
            (fun k => ⟨k.val, by rw [← hv_ar v]; exact k.isLt⟩)
          have hleft : fDom v =
              (a.val e.lhs).toFun (fun k => ⟨k.val, by rw [← hv_ar v]; exact k.isLt⟩) := rfl
          rw [hleft, harg]
          change (a.val e.rhs).toFun _ = (a.val e.rhs).toFun _
          congr 1
        let gPol := a.val ⟨relOffset A I idx.val + r.val, hrel.1⟩
        have hmat : (fun (i : Fin (sig.ar R'))
            (k : Fin ((sPCSPCond A hA hAN hRN I).varAr ⟨relOffset A I idx.val +
              r.val, hrel.1⟩).1.val) =>
            ((A.rels R')[k.val]'(hrel.2 ▸ k.isLt)) i) ∈ (A.toRelStruct.pow _).Rel R' :=
          fun k => List.getElem_mem (hrel.2 ▸ k.isLt)
        have hB := gPol.map_rel R' _ hmat
        have hfun : (fDom ∘ (I.rels R')[rIdx]) =
            (gPol.toFun ∘ fun (i : Fin (sig.ar R'))
              (k : Fin ((sPCSPCond A hA hAN hRN I).varAr
                ⟨relOffset A I idx.val + r.val, hrel.1⟩).1.val) =>
              ((A.rels R')[k.val]'(hrel.2 ▸ k.isLt)) i) :=
          funext fun i => heq_mem i
        change (fDom ∘ (I.rels R')[rIdx]) ∈ B.toRelStruct.Rel R'
        rw [hfun]
        exact hB
      have hfRel : ∀ (R : sig.Sym) (t : Fin (sig.ar R) → Fin I.size),
          t ∈ I.rels R → (fDom ∘ t) ∈ B.rels R := by
        intro R
        rw [← Equiv.symm_apply_apply (FinEnum.equiv (α := sig.Sym)) R]
        exact hfRelIdx (FinEnum.equiv (α := sig.Sym) R)
      let F_out : RelHom I.toRelStruct B.toRelStruct := ⟨fDom, hfRel⟩
      refine ⟨F_out, ?_⟩
      change encList encBits _ = encRelHom B F_out
      rw [encRelHom_eq_encList, encList_eq_encList_bits_map (enc := encNat)]
      apply congrArg (encList encBits)
      refine List.ext_getElem (by simp) fun v hv1 hv2 => ?_
      have hv : v < I.size := by simpa using hv1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk]
      have hfs_get : (frames (encMinorAssign (fun _ => encPolElem A B) a))[v]? =
          some (encPolElem A B (a.val ⟨v, hv_lt ⟨v, hv⟩⟩)) := by
        rw [frames_encMinorAssign, List.getElem?_eq_getElem (by simp [hv_lt ⟨v, hv⟩])]
        simp only [Option.some.injEq, List.getElem_map]
        have hfin : (List.finRange (sPCSPCond A hA hAN hRN I).numVars)[v]'(by
            simp [hv_lt ⟨v, hv⟩]) = ⟨v, hv_lt ⟨v, hv⟩⟩ := by simp
        exact congrArg
          (fun x : Fin (sPCSPCond A hA hAN hRN I).numVars => encPolElem A B (a.val x)) hfin
      rw [hfs_get, Option.getD_some, encPolElem_pos A B hA, frames_encList]
      have hid_lt : idCode < A.size ^ ((sPCSPCond A hA hAN hRN I).varAr ⟨v, hv_lt ⟨v,
        hv⟩⟩).1.val := by
        rw [hv_ar ⟨v, hv⟩]
        exact encodeTuple_lt A.size id
      rw [List.getElem?_eq_getElem (by simp [hid_lt]), Option.getD_some]
      simp only [List.getElem_map, List.getElem_range]
      congr 1; congr 1
      change (a.val ⟨v, hv_lt ⟨v, hv⟩⟩).toFun
          (decodeTuple A.size hA ((sPCSPCond A hA hAN hRN I).varAr ⟨v, hv_lt ⟨v,
            hv⟩⟩).1.val idCode) =
        fDom ⟨v, hv⟩
      dsimp only [fDom]
      congr 1
      funext k
      have hdec := congrFun (decodeTuple_encodeTuple A.size hA (id : Fin A.size → Fin A.size))
        ⟨k.val, by rw [← hv_ar ⟨v, hv⟩]; exact k.isLt⟩
      exact hdec
  -- Degenerate case `A.size = 0`.
  · have hA0 : A.size = 0 := by omega
    let emptyCond : MinorCondition N := ⟨0, fun i => Fin.elim0 i, []⟩
    refine ⟨fun _ => emptyCond, fun _ => [], ComputableInLogSpace.const emptyCond,
      ComputableInLogSpace.const [], ?_, ?_⟩
    · intro _ _
      exact ⟨⟨fun i => Fin.elim0 i, fun _ he => by cases he⟩⟩
    · intro I _ hprom _
      obtain ⟨F⟩ := hprom
      have hI0 : I.size = 0 := by
        by_contra hne
        have hpos : 0 < I.size := Nat.pos_of_ne_zero hne
        have x := F ⟨0, hpos⟩
        exact (freeStruct_dom_isEmpty M hA).false x
      rcases I with ⟨size, rels⟩
      dsimp only at hI0
      subst hI0
      refine ⟨⟨fun v => Fin.elim0 v,
        fun R t _ => Fin.elim0 (t ⟨0, (sig.ar R).pos⟩)⟩, ?_⟩
      simp [encRelHom_eq_encList]

end SPCSPtoSPMC

/-- **Theorem `th:spcsp_to_spmc`** (`main.tex:1142-1176`):
For any minion `M`, arity bound `N`, and finite template `(A, B)` with `N ≥ |A|` and `N ≥ |R^A|`
for every relation symbol `R`, the problems `sPMC_N(M, Pol(A, B))` and `sPCSP(F_M(A), B)` are
log-space equivalent. -/
theorem logspaceEquiv_sPMC_sPCSP {sig : RelSig} (M : Minion) (N : ℕ+) (A B : FinRelStruct sig)
    (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N) :
    LogSpacePromiseSearchEquiv (encMinorCondition N) (encFinRelStruct sig)
      (sPMCPol (h := N) M A B) (sPCSP (freeStruct M A) B) :=
  ⟨logspace_sPMC_to_sPCSP M N A B, logspace_sPCSP_to_sPMC M N A B hAN hRN⟩

/-- **Proposition `prop:PMC_reduction_warm-up`** (`main.tex:564-567`, generalized to all
`Q ∈ {AIP, BLP, BLP+AIP}`):
For any relaxation `Q ∈ {AIP, BLP, BLP+AIP}`, finite template `(A, B)`, and `N ≥ |A|, |R^A|`,
the rounding problem `sPCSP_Q(A, B)` is log-space equivalent to `sPMC_N(M_Q, Pol(A, B))`. -/
theorem logspaceEquiv_sPCSPRelax_sPMC {sig : RelSig} (Q : RelaxAlg) (N : ℕ+)
    (A B : FinRelStruct sig) (hAN : A.size ≤ N) (hRN : ∀ R : sig.Sym, (A.rels R).length ≤ N) :
    LogSpacePromiseSearchEquiv (encFinRelStruct sig) (encMinorCondition N)
      (sPCSPRelax Q A B) (sPMCPol (h := N) (relaxMinion Q) A B) := by
  rw [sPCSPRelax_eq_sPCSP_freeStruct Q A B]
  exact ⟨logspace_sPCSP_to_sPMC (relaxMinion Q) N A B hAN hRN,
    logspace_sPMC_to_sPCSP (relaxMinion Q) N A B⟩

end Papers.arxiv_2504_04639
