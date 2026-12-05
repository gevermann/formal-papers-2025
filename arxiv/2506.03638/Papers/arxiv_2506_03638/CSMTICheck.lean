module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03638.CSMTIHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# `(3,3)-COM-SMTI` Syntax Guard and Variable-Block Gadget Indexing

This module provides shared infrastructure for the Sections 3 and 4 reductions from
`(3,3)-COM-SMTI`:
* `csmtiSyntaxCheck`: a polynomial-time Boolean validity checker equivalent to `RawCSMTI.IsValid`.
* `manOffset`, `womanHospPref`, and variable-width `flatMap` indexing lemmas
  (`length_flatMap_manBlock`, `getD_flatMap_manBlock`, `exists_manBlock_of_lt`, `manBlock_unique`)
  shared by the tied/strict man gadgets in both Sections 3 and 4.
-/

public section

namespace Papers.arxiv_2506_03638

open Turing.MultiTapeTM

/-! ### Polynomial-Time `(3,3)-COM-SMTI` Syntax Checker -/

/-- Check whether a list of natural numbers is duplicate-free. -/
private def listNodupCheck (l : List ℕ) : Bool :=
  (List.range l.length).all fun i =>
    (List.range l.length).all fun j => !(i < j) || !(l.getD i 0 == l.getD j 0)

private theorem listNodupCheck_iff (l : List ℕ) : listNodupCheck l = true ↔ l.Nodup := by
  simp only [listNodupCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exfalso
      have := h i.val i.isLt j.val j.isLt
      rcases this with hnot | hne
      · exact hnot hlt
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt] at hne
        exact hne hij
    · exact Fin.ext heq
    · exfalso
      have := h j.val j.isLt i.val i.isLt
      rcases this with hnot | hne
      · exact hnot hgt
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem i.isLt] at hne
        exact hne hij.symm
  · intro hinj i hi j hj
    by_cases hlt : i < j
    · refine Or.inr ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      intro heq
      have := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hval : i = j := congrArg Fin.val this
      omega
    · exact Or.inl hlt

/-- Check validity of a single man's preference entry against common size `n`. -/
private def manPrefCheck (n : ℕ) (p : ManPref) : Bool :=
  match p with
  | .strict w₁ w₂ w₃ =>
    decide (w₁ < n) && decide (w₂ < n) && decide (w₃ < n) &&
      !(w₁ == w₂) && !(w₁ == w₃) && !(w₂ == w₃)
  | .tied w₁ w₂ =>
    decide (w₁ < n) && decide (w₂ < n) && decide (w₁ < w₂)

private theorem manPrefCheck_iff (n : ℕ) (p : ManPref) :
    manPrefCheck n p = true ↔
      p.women.Nodup ∧ (∀ w ∈ p.women, w < n) ∧
        match p with
        | .strict _ _ _ => True
        | .tied w₁ w₂ => w₁ < w₂ := by
  cases p with
  | strict w₁ w₂ w₃ =>
    simp only [manPrefCheck, ManPref.women_strict, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_eq_false_iff_ne, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
    tauto
  | tied w₁ w₂ =>
    simp only [manPrefCheck, ManPref.women_tied, Bool.and_eq_true, decide_eq_true_eq,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h12⟩
      exact ⟨⟨by omega, not_false⟩, ⟨h1, h2⟩, h12⟩
    · rintro ⟨_, ⟨h1, h2⟩, h12⟩
      exact ⟨⟨h1, h2⟩, h12⟩

/-- Check validity of a single woman's preference list against common size `n`. -/
private def womanPrefCheck (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length ≤ 3) && listNodupCheck l && l.all (fun m => decide (m < n))

private theorem womanPrefCheck_iff (n : ℕ) (l : List ℕ) :
    womanPrefCheck n l = true ↔ l.length ≤ 3 ∧ l.Nodup ∧ ∀ m ∈ l, m < n := by
  simp only [womanPrefCheck, Bool.and_eq_true, decide_eq_true_eq, listNodupCheck_iff,
    List.all_eq_true, and_assoc]

/-- Polynomial-time Boolean validity checker for `(3,3)-COM-SMTI` instances. All loops iterate
over `I.manPref.length` and `I.womanPref.length` (unary in the input size) rather than the
binary integer `I.num`. -/
def csmtiSyntaxCheck (I : RawCSMTI) : Bool :=
  (I.manPref.length == I.num) &&
  (I.womanPref.length == I.num) &&
  (List.range I.manPref.length).all (fun m => manPrefCheck I.num (I.manPref.getD m default)) &&
  (List.range I.womanPref.length).all (fun w => womanPrefCheck I.num (I.womanPref.getD w [])) &&
  (List.range I.manPref.length).all fun m =>
    (List.range I.womanPref.length).all fun w =>
      ((I.manPref.getD m default).women.any (· == w)) == ((I.womanPref.getD w []).any (· == m))

/-- `csmtiSyntaxCheck` is exact: it accepts `I` iff `I.IsValid`. -/
theorem csmtiSyntaxCheck_iff (I : RawCSMTI) : csmtiSyntaxCheck I = true ↔ I.IsValid := by
  simp only [csmtiSyntaxCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    manPrefCheck_iff, womanPrefCheck_iff]
  constructor
  · rintro ⟨⟨⟨⟨hm, hw⟩, hmv⟩, hwv⟩, hmut⟩
    refine ⟨hm, hw, fun m hml => hmv m (by omega), fun w hwl => hwv w (by omega), ?_⟩
    intro m hml w hwl
    have h := hmut m (by omega) w (by omega)
    constructor
    · intro hmem
      have hl : (I.manPref.getD m default).women.any (· == w) = true :=
        List.any_eq_true.2 ⟨w, hmem, beq_self_eq_true w⟩
      have hr : (I.womanPref.getD w []).any (· == m) = true := h.symm.trans hl
      obtain ⟨m', hm', heq⟩ := List.any_eq_true.1 hr
      exact (beq_iff_eq.1 heq) ▸ hm'
    · intro hmem
      have hr : (I.womanPref.getD w []).any (· == m) = true :=
        List.any_eq_true.2 ⟨m, hmem, beq_self_eq_true m⟩
      have hl : (I.manPref.getD m default).women.any (· == w) = true := h.trans hr
      obtain ⟨w', hw', heq⟩ := List.any_eq_true.1 hl
      exact (beq_iff_eq.1 heq) ▸ hw'
  · intro hv
    refine ⟨⟨⟨⟨hv.manPref_length, hv.womanPref_length⟩,
      fun m hm => hv.manPref_valid m (by rw [← hv.manPref_length]; exact hm)⟩,
      fun w hw => hv.womanPref_valid w (by rw [← hv.womanPref_length]; exact hw)⟩, ?_⟩
    intro m hm w hw
    have hml : m < I.num := by rw [← hv.manPref_length]; exact hm
    have hwl : w < I.num := by rw [← hv.womanPref_length]; exact hw
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, beq_iff_eq, exists_eq_right]
    exact hv.mutual_accept m hml w hwl

private theorem polyBoolAnd {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)

private theorem polyBoolOr {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun p : Bool × Bool => p.1 || p.2).comp (hf.prod hg)

private theorem polyBoolNot {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not).comp hf

/-- Computing `ManPref.women` is polynomial-time. -/
theorem computableInPolyTime_manPref_women :
    ComputableInPolyTime ManPref.women encManPref (encList encNat) := by
  have h := computableInPolyTime_manPref_cases
    (hp := ComputableInPolyTime.id' (encIn := encManPref))
    (hStrict := computableInPolyTime_list3
      ((ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp
        (ComputableInPolyTime.snd encManPref (encPair encNat (encPair encNat encNat))))
      ((ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp
          (ComputableInPolyTime.snd encManPref (encPair encNat (encPair encNat encNat)))))
      ((ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp
          (ComputableInPolyTime.snd encManPref (encPair encNat (encPair encNat encNat))))))
    (hTied := computableInPolyTime_list2
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd encManPref (encPair encNat encNat)))
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd encManPref (encPair encNat encNat))))
  convert h using 1
  funext x; cases x <;> rfl

private theorem computableInPolyTime_listNodupCheck :
    ComputableInPolyTime listNodupCheck (encList encNat) encBool := by
  have hlen : ComputableInPolyTime (fun l : List ℕ => l.length) (encList encNat) encUnary :=
    ComputableInPolyTime.length_list encNat
  have hrange : ComputableInPolyTime (fun l : List ℕ => List.range l.length)
      (encList encNat) (encList encUnary) :=
    computableInPolyTime_range_unary hlen
  let encQ := encPair (encPair (encList encNat) encUnary) encUnary
  have hinner : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        !(p.1.2 < p.2) || !(p.1.1.getD p.1.2 0 == p.1.1.getD p.2 0)) encQ encBool := by
    have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) encQ (encList encNat) :=
      (ComputableInPolyTime.fst (encList encNat) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encList encNat) encUnary) encUnary)
    have hi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd (encList encNat) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encList encNat) encUnary) encUnary)
    have hj : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encQ encUnary :=
      ComputableInPolyTime.snd (encPair (encList encNat) encUnary) encUnary
    have hlt := ComputableInPolyTime.unary_lt' hi hj
    have hgetI := ComputableInPolyTime.listGetDWithInput hl hi 0
    have hgetJ := ComputableInPolyTime.listGetDWithInput hl hj 0
    exact polyBoolOr (polyBoolNot hlt) (polyBoolNot (ComputableInPolyTime.beq hgetI hgetJ))
  have hall2 : ComputableInPolyTime
      (fun q : List ℕ × ℕ =>
        (List.range q.1.length).all fun j => !(q.2 < j) || !(q.1.getD q.2 0 == q.1.getD j 0))
      (encPair (encList encNat) encUnary) encBool :=
    ComputableInPolyTime.allWithInput
      (hrange.comp (ComputableInPolyTime.fst (encList encNat) encUnary)) hinner
  exact ComputableInPolyTime.allWithInput hrange hall2

private theorem computableInPolyTime_manPrefCheck :
    ComputableInPolyTime (fun p : ℕ × ManPref => manPrefCheck p.1 p.2)
      (encPair encNat encManPref) encBool := by
  let encS := encPair (encPair encNat encManPref) (encPair encNat (encPair encNat encNat))
  have hStrict : ComputableInPolyTime
      (fun q : (ℕ × ManPref) × (ℕ × ℕ × ℕ) =>
        decide (q.2.1 < q.1.1) && decide (q.2.2.1 < q.1.1) && decide (q.2.2.2 < q.1.1) &&
          !(q.2.1 == q.2.2.1) && !(q.2.1 == q.2.2.2) && !(q.2.2.1 == q.2.2.2)) encS encBool := by
    have hn : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ × ℕ) => q.1.1) encS encNat :=
      (ComputableInPolyTime.fst encNat encManPref).comp
        (ComputableInPolyTime.fst (encPair encNat encManPref)
          (encPair encNat (encPair encNat encNat)))
    have hsnd := ComputableInPolyTime.snd (encPair encNat encManPref)
      (encPair encNat (encPair encNat encNat))
    have hw1 : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ × ℕ) => q.2.1) encS encNat :=
      (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hsnd
    have hw2 : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ × ℕ) => q.2.2.1)
        encS encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hsnd)
    have hw3 : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ × ℕ) => q.2.2.2)
        encS encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hsnd)
    have b1 := ComputableInPolyTime.binary_lt.comp (hw1.prod hn)
    have b2 := ComputableInPolyTime.binary_lt.comp (hw2.prod hn)
    have b3 := ComputableInPolyTime.binary_lt.comp (hw3.prod hn)
    have b4 := polyBoolNot (ComputableInPolyTime.beq hw1 hw2)
    have b5 := polyBoolNot (ComputableInPolyTime.beq hw1 hw3)
    have b6 := polyBoolNot (ComputableInPolyTime.beq hw2 hw3)
    exact polyBoolAnd (polyBoolAnd (polyBoolAnd (polyBoolAnd (polyBoolAnd b1 b2) b3) b4) b5) b6
  let encT := encPair (encPair encNat encManPref) (encPair encNat encNat)
  have hTied : ComputableInPolyTime
      (fun q : (ℕ × ManPref) × (ℕ × ℕ) =>
        decide (q.2.1 < q.1.1) && decide (q.2.2 < q.1.1) && decide (q.2.1 < q.2.2))
      encT encBool := by
    have hn : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ) => q.1.1) encT encNat :=
      (ComputableInPolyTime.fst encNat encManPref).comp
        (ComputableInPolyTime.fst (encPair encNat encManPref) (encPair encNat encNat))
    have hsnd := ComputableInPolyTime.snd (encPair encNat encManPref) (encPair encNat encNat)
    have hw1 : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ) => q.2.1) encT encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp hsnd
    have hw2 : ComputableInPolyTime (fun q : (ℕ × ManPref) × (ℕ × ℕ) => q.2.2) encT encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp hsnd
    have b1 := ComputableInPolyTime.binary_lt.comp (hw1.prod hn)
    have b2 := ComputableInPolyTime.binary_lt.comp (hw2.prod hn)
    have b3 := ComputableInPolyTime.binary_lt.comp (hw1.prod hw2)
    exact polyBoolAnd (polyBoolAnd b1 b2) b3
  have h := computableInPolyTime_manPref_cases
    (hp := ComputableInPolyTime.snd encNat encManPref) hStrict hTied
  convert h using 1
  funext ⟨n, p⟩; cases p <;> rfl

private theorem computableInPolyTime_womanPrefCheck :
    ComputableInPolyTime (fun p : ℕ × List ℕ => womanPrefCheck p.1 p.2)
      (encPair encNat (encList encNat)) encBool := by
  have hn := ComputableInPolyTime.fst encNat (encList encNat)
  have hl := ComputableInPolyTime.snd encNat (encList encNat)
  have hle3 : ComputableInPolyTime (fun p : ℕ × List ℕ => decide (p.2.length ≤ 3))
      (encPair encNat (encList encNat)) encBool :=
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encNat).comp hl) (ComputableInPolyTime.const 3)
  have hnd := computableInPolyTime_listNodupCheck.comp hl
  have hall : ComputableInPolyTime
      (fun p : ℕ × List ℕ => p.2.all (fun m => decide (m < p.1)))
      (encPair encNat (encList encNat)) encBool :=
    ComputableInPolyTime.allWithInput hl
      (ComputableInPolyTime.binary_lt.comp
        ((ComputableInPolyTime.snd (encPair encNat (encList encNat)) encNat).prod
          (hn.comp (ComputableInPolyTime.fst (encPair encNat (encList encNat)) encNat))))
  exact polyBoolAnd (polyBoolAnd hle3 hnd) hall

/-- `csmtiSyntaxCheck` is computable in polynomial time. -/
theorem computableInPolyTime_csmtiSyntaxCheck :
    ComputableInPolyTime csmtiSyntaxCheck encRawCSMTI encBool := by
  have hnum := computableInPolyTime_rawCSMTI_num
  have hmp := computableInPolyTime_rawCSMTI_manPref
  have hwp := computableInPolyTime_rawCSMTI_womanPref
  have hmlenU := (ComputableInPolyTime.length_list encManPref).comp hmp
  have hwlenU := (ComputableInPolyTime.length_list (encList encNat)).comp hwp
  have hmlenB := computableInPolyTime_toNat hmlenU
  have hwlenB := computableInPolyTime_toNat hwlenU
  have c1 := ComputableInPolyTime.beq hmlenB hnum
  have c2 := ComputableInPolyTime.beq hwlenB hnum
  have hmrange := computableInPolyTime_range_unary hmlenU
  have hwrange := computableInPolyTime_range_unary hwlenU
  have c3 : ComputableInPolyTime
      (fun I : RawCSMTI =>
        (List.range I.manPref.length).all fun m => manPrefCheck I.num (I.manPref.getD m default))
      encRawCSMTI encBool :=
    ComputableInPolyTime.allWithInput hmrange
      (computableInPolyTime_manPrefCheck.comp
        ((hnum.comp (ComputableInPolyTime.fst encRawCSMTI encUnary)).prod
          (ComputableInPolyTime.listGetDWithInput
            (hmp.comp (ComputableInPolyTime.fst encRawCSMTI encUnary))
            (ComputableInPolyTime.snd encRawCSMTI encUnary) default)))
  have c4 : ComputableInPolyTime
      (fun I : RawCSMTI =>
        (List.range I.womanPref.length).all fun w => womanPrefCheck I.num (I.womanPref.getD w []))
      encRawCSMTI encBool :=
    ComputableInPolyTime.allWithInput hwrange
      (computableInPolyTime_womanPrefCheck.comp
        ((hnum.comp (ComputableInPolyTime.fst encRawCSMTI encUnary)).prod
          (ComputableInPolyTime.listGetDWithInput
            (hwp.comp (ComputableInPolyTime.fst encRawCSMTI encUnary))
            (ComputableInPolyTime.snd encRawCSMTI encUnary) [])))
  let encQ := encPair (encPair encRawCSMTI encUnary) encUnary
  have hmutInner : ComputableInPolyTime
      (fun q : (RawCSMTI × ℕ) × ℕ =>
        ((q.1.1.manPref.getD q.1.2 default).women.any (· == q.2)) ==
          ((q.1.1.womanPref.getD q.2 []).any (· == q.1.2))) encQ encBool := by
    have hI : ComputableInPolyTime (fun q : (RawCSMTI × ℕ) × ℕ => q.1.1) encQ encRawCSMTI :=
      (ComputableInPolyTime.fst encRawCSMTI encUnary).comp
        (ComputableInPolyTime.fst (encPair encRawCSMTI encUnary) encUnary)
    have hmU : ComputableInPolyTime (fun q : (RawCSMTI × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd encRawCSMTI encUnary).comp
        (ComputableInPolyTime.fst (encPair encRawCSMTI encUnary) encUnary)
    have hwU : ComputableInPolyTime (fun q : (RawCSMTI × ℕ) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd (encPair encRawCSMTI encUnary) encUnary
    have hmB := computableInPolyTime_toNat hmU
    have hwB := computableInPolyTime_toNat hwU
    have hmw : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × ℕ => (q.1.1.manPref.getD q.1.2 default).women) encQ
        (encList encNat) :=
      computableInPolyTime_manPref_women.comp
        (ComputableInPolyTime.listGetDWithInput (hmp.comp hI) hmU default)
    have hwl : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × ℕ => q.1.1.womanPref.getD q.2 []) encQ (encList encNat) :=
      ComputableInPolyTime.listGetDWithInput (hwp.comp hI) hwU []
    have hlhs : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × ℕ =>
          (q.1.1.manPref.getD q.1.2 default).women.any (· == q.2)) encQ encBool :=
      ComputableInPolyTime.anyWithInput hmw
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.snd encQ encNat) (hwB.comp (ComputableInPolyTime.fst encQ encNat)))
    have hrhs : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × ℕ =>
          (q.1.1.womanPref.getD q.2 []).any (· == q.1.2)) encQ encBool :=
      ComputableInPolyTime.anyWithInput hwl
        (ComputableInPolyTime.beq
          (ComputableInPolyTime.snd encQ encNat) (hmB.comp (ComputableInPolyTime.fst encQ encNat)))
    exact ComputableInPolyTime.beq hlhs hrhs
  have c5 : ComputableInPolyTime
      (fun I : RawCSMTI =>
        (List.range I.manPref.length).all fun m =>
          (List.range I.womanPref.length).all fun w =>
            ((I.manPref.getD m default).women.any (· == w)) ==
              ((I.womanPref.getD w []).any (· == m)))
      encRawCSMTI encBool :=
    ComputableInPolyTime.allWithInput hmrange
      (ComputableInPolyTime.allWithInput
        (hwrange.comp (ComputableInPolyTime.fst encRawCSMTI encUnary)) hmutInner)
  exact polyBoolAnd (polyBoolAnd (polyBoolAnd (polyBoolAnd c1 c2) c3) c4) c5

/-! ### Variable-Width Block Offsets for Tied/Strict Man Gadgets -/

/-- Prefix sum of gadget sizes over men `0, …, k - 1`, where each tied man contributes `tSz`
slots and each strict man contributes `sSz` slots. -/
@[expose] def manOffset (tSz sSz : ℕ) (I : RawCSMTI) (k : ℕ) : ℕ :=
  ((I.manPref.take k).map fun p => if p.isTied then tSz else sSz).sum

/-- Size of man `k`'s gadget block under `(tSz, sSz)`. -/
@[expose] def manBlockSize (tSz sSz : ℕ) (I : RawCSMTI) (k : ℕ) : ℕ :=
  if (I.manPref.getD k default).isTied then tSz else sSz

/-- `manBlockSize` evaluates to `tSz` on a tied man. -/
theorem manBlockSize_of_tied (tSz sSz : ℕ) (I : RawCSMTI) {k w₁ w₂ : ℕ}
    (h : I.manPref.getD k default = .tied w₁ w₂) : manBlockSize tSz sSz I k = tSz := by
  unfold manBlockSize; rw [h]; simp

/-- `manBlockSize` evaluates to `sSz` on a strict man. -/
theorem manBlockSize_of_strict (tSz sSz : ℕ) (I : RawCSMTI) {k w₁ w₂ w₃ : ℕ}
    (h : I.manPref.getD k default = .strict w₁ w₂ w₃) : manBlockSize tSz sSz I k = sSz := by
  unfold manBlockSize; rw [h]; simp

/-- `manOffset` at `0` is `0`. -/
@[simp] theorem manOffset_zero (tSz sSz : ℕ) (I : RawCSMTI) : manOffset tSz sSz I 0 = 0 := rfl

/-- Step recurrence for `manOffset`. -/
theorem manOffset_succ (tSz sSz : ℕ) (I : RawCSMTI) {k : ℕ} (hk : k < I.manPref.length) :
    manOffset tSz sSz I (k + 1) = manOffset tSz sSz I k + manBlockSize tSz sSz I k := by
  unfold manOffset manBlockSize
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- `manOffset` is monotone in `k` up to `I.manPref.length`. -/
theorem manOffset_mono (tSz sSz : ℕ) (I : RawCSMTI) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (hk₂ : k₂ ≤ I.manPref.length) :
    manOffset tSz sSz I k₁ ≤ manOffset tSz sSz I k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hk : k < I.manPref.length := by omega
      rw [manOffset_succ tSz sSz I hk]
      exact (ih (by omega) (by omega)).trans (Nat.le_add_right _ _)

/-- Length of `(List.range n).flatMap f` when each block `f k` has length
`manBlockSize tSz sSz I k`. -/
theorem length_flatMap_manBlock {β : Type*} (tSz sSz : ℕ) (I : RawCSMTI) (f : ℕ → List β)
    (hf : ∀ k < I.manPref.length, (f k).length = manBlockSize tSz sSz I k)
    {n : ℕ} (hn : n ≤ I.manPref.length) :
    ((List.range n).flatMap f).length = manOffset tSz sSz I n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k < I.manPref.length := by omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (by omega), hf k hk, manOffset_succ tSz sSz I hk]

/-- Indexing into `(List.range n).flatMap f` at offset `manOffset tSz sSz I k + r`. -/
theorem getD_flatMap_manBlock {β : Type*} (tSz sSz : ℕ) (I : RawCSMTI) (f : ℕ → List β) (d : β)
    (hf : ∀ k < I.manPref.length, (f k).length = manBlockSize tSz sSz I k)
    {n k r : ℕ} (hn : n ≤ I.manPref.length) (hk : k < n) (hr : r < manBlockSize tSz sSz I k) :
    ((List.range n).flatMap f).getD (manOffset tSz sSz I k + r) d = (f k).getD r d := by
  have hsplit : List.range n =
      List.range k ++ k :: (List.range (n - (k + 1))).map (· + (k + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hgt
        · simp
        · rw [List.getElem_cons]
          have hne : ¬ (i - k = 0) := by omega
          simp only [hne, ↓reduceDIte, List.getElem_map, List.getElem_range]
          omega
  have hlen_pre : ((List.range k).flatMap f).length = manOffset tSz sSz I k :=
    length_flatMap_manBlock tSz sSz I f hf (by omega)
  have hfk_len : (f k).length = manBlockSize tSz sSz I k := hf k (by omega)
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hlt_tot : manOffset tSz sSz I k + r <
      (((List.range k).flatMap f) ++
        (f k ++ ((List.range (n - (k + 1))).map (· + (k + 1))).flatMap f)).length := by
    simp only [List.length_append, hlen_pre, hfk_len]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_tot, Option.getD_some]
  rw [List.getElem_append_right (by omega)]
  have hsub0 : manOffset tSz sSz I k + r - ((List.range k).flatMap f).length = r := by omega
  simp only [hsub0]
  rw [List.getElem_append_left (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Every index `< manOffset tSz sSz I n` decomposes into `(k, r)` with `k < n` and
`r < manBlockSize tSz sSz I k`. -/
theorem exists_manBlock_of_lt (tSz sSz : ℕ) (I : RawCSMTI) {n i : ℕ}
    (hn : n ≤ I.manPref.length) (hi : i < manOffset tSz sSz I n) :
    ∃ k < n, ∃ r < manBlockSize tSz sSz I k, i = manOffset tSz sSz I k + r := by
  induction n with
  | zero => simp at hi
  | succ k ih =>
    have hk : k < I.manPref.length := by omega
    rw [manOffset_succ tSz sSz I hk] at hi
    by_cases hlt : i < manOffset tSz sSz I k
    · obtain ⟨k', hk', r, hr, heq⟩ := ih (by omega) hlt
      exact ⟨k', by omega, r, hr, heq⟩
    · exact ⟨k, by omega, i - manOffset tSz sSz I k, by omega, by omega⟩

/-- Uniqueness of block decomposition `(k, r)`. -/
theorem manBlock_unique (tSz sSz : ℕ) (I : RawCSMTI) {k₁ k₂ r₁ r₂ : ℕ}
    (hk₁ : k₁ < I.manPref.length) (hk₂ : k₂ < I.manPref.length)
    (hr₁ : r₁ < manBlockSize tSz sSz I k₁) (hr₂ : r₂ < manBlockSize tSz sSz I k₂)
    (heq : manOffset tSz sSz I k₁ + r₁ = manOffset tSz sSz I k₂ + r₂) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso
    have h1 := manOffset_succ tSz sSz I hk₁
    have h2 := manOffset_mono tSz sSz I (k₁ := k₁ + 1) (k₂ := k₂) (by omega) (by omega)
    omega
  · exact ⟨rfl, by omega⟩
  · exfalso
    have h1 := manOffset_succ tSz sSz I hk₂
    have h2 := manOffset_mono tSz sSz I (k₁ := k₂ + 1) (k₂ := k₁) (by omega) (by omega)
    omega

/-- `manOffset tSz sSz` is computable in polynomial time. -/
theorem computableInPolyTime_manOffset (tSz sSz : ℕ) :
    ComputableInPolyTime (fun p : RawCSMTI × ℕ => manOffset tSz sSz p.1 p.2)
      (encPair encRawCSMTI encNat) encNat := by
  have htake : ComputableInPolyTime (fun p : RawCSMTI × ℕ => p.1.manPref.take p.2)
      (encPair encRawCSMTI encNat) (encList encManPref) :=
    computableInPolyTime_listTake_nat
      (computableInPolyTime_rawCSMTI_manPref.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hmap : ComputableInPolyTime
      (fun p : RawCSMTI × ℕ =>
        (p.1.manPref.take p.2).map fun mp => if mp.isTied then tSz else sSz)
      (encPair encRawCSMTI encNat) (encList encNat) :=
    ComputableInPolyTime.mapWithInput htake
      ((computableInPolyTime_manPref_isTied.comp (ComputableInPolyTime.snd _ _)).ite
        (ComputableInPolyTime.const tSz) (ComputableInPolyTime.const sSz))
  exact ComputableInPolyTime.binary_sum.comp hmap

/-! ### Shared Woman-Hospital Preference Translation (Sections 3 and 4) -/

/-- Agent ID representing man `m` in woman `w`'s translated hospital preference list (`main.tex:327`
and `main.tex:518`): `a_s` (`offset + 0`) for strict men, `a_j^1` (`offset + 0`) if `w` is the
first woman in `m_j`'s tie, and `a_j^2` (`offset + 1`) otherwise. -/
@[expose] def manAgentForWoman (tSz sSz : ℕ) (I : RawCSMTI) (w m : ℕ) : ℕ :=
  match I.manPref.getD m default with
  | .strict _ _ _ => manOffset tSz sSz I m
  | .tied w₁ _ => if w == w₁ then manOffset tSz sSz I m else manOffset tSz sSz I m + 1

/-- Translated preference list of hospital `h_w` corresponding to woman `w`. -/
@[expose] def womanHospPref (tSz sSz : ℕ) (I : RawCSMTI) (w : ℕ) : List ℕ :=
  (I.womanPref.getD w []).map (manAgentForWoman tSz sSz I w)

/-- For a strict man, `manAgentForWoman` equals `manOffset`. -/
theorem manAgentForWoman_of_strict (tSz sSz : ℕ) (I : RawCSMTI) {w m w₁ w₂ w₃ : ℕ}
    (h : I.manPref.getD m default = .strict w₁ w₂ w₃) :
    manAgentForWoman tSz sSz I w m = manOffset tSz sSz I m := by
  unfold manAgentForWoman; rw [h]

/-- For a tied man `(w₁, w₂)` and woman `w = w₁`, `manAgentForWoman` equals `manOffset`. -/
theorem manAgentForWoman_of_tied_left (tSz sSz : ℕ) (I : RawCSMTI) {w m w₁ w₂ : ℕ}
    (h : I.manPref.getD m default = .tied w₁ w₂) (hw : w = w₁) :
    manAgentForWoman tSz sSz I w m = manOffset tSz sSz I m := by
  unfold manAgentForWoman; rw [h]; simp [hw]

/-- For a tied man `(w₁, w₂)` and woman `w ≠ w₁`, `manAgentForWoman` equals `manOffset + 1`. -/
theorem manAgentForWoman_of_tied_right (tSz sSz : ℕ) (I : RawCSMTI) {w m w₁ w₂ : ℕ}
    (h : I.manPref.getD m default = .tied w₁ w₂) (hw : w ≠ w₁) :
    manAgentForWoman tSz sSz I w m = manOffset tSz sSz I m + 1 := by
  unfold manAgentForWoman; rw [h]; simp [beq_false_of_ne hw]

/-- Map representation of `womanHospPref`. -/
theorem womanHospPref_eq_map (tSz sSz : ℕ) (I : RawCSMTI) (w : ℕ) :
    womanHospPref tSz sSz I w = (I.womanPref.getD w []).map (manAgentForWoman tSz sSz I w) := rfl

/-- `manAgentForWoman tSz sSz I w` is injective on `{m | m < I.manPref.length}` whenever
`2 ≤ tSz` and `1 ≤ sSz`. -/
theorem manAgentForWoman_inj (tSz sSz : ℕ) (htSz : 2 ≤ tSz) (hsSz : 1 ≤ sSz)
    (I : RawCSMTI) (w : ℕ) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < I.manPref.length) (hm₂ : m₂ < I.manPref.length)
    (heq : manAgentForWoman tSz sSz I w m₁ = manAgentForWoman tSz sSz I w m₂) :
    m₁ = m₂ := by
  have hdecomp : ∀ m < I.manPref.length,
      ∃ r < manBlockSize tSz sSz I m,
        manAgentForWoman tSz sSz I w m = manOffset tSz sSz I m + r := by
    intro m _
    cases hmp : I.manPref.getD m default with
    | strict _ _ _ =>
      exact ⟨0, by rw [manBlockSize_of_strict _ _ _ hmp]; omega,
        by rw [manAgentForWoman_of_strict _ _ _ hmp]; simp⟩
    | tied w₁ _ =>
      by_cases h : w = w₁
      · exact ⟨0, by rw [manBlockSize_of_tied _ _ _ hmp]; omega,
          by rw [manAgentForWoman_of_tied_left _ _ _ hmp h]; simp⟩
      · exact ⟨1, by rw [manBlockSize_of_tied _ _ _ hmp]; omega,
          by rw [manAgentForWoman_of_tied_right _ _ _ hmp h]⟩
  obtain ⟨r₁, hr₁, h1⟩ := hdecomp m₁ hm₁
  obtain ⟨r₂, hr₂, h2⟩ := hdecomp m₂ hm₂
  exact (manBlock_unique tSz sSz I hm₁ hm₂ hr₁ hr₂ (h1.symm.trans (heq.trans h2))).1

/-- `womanHospPref tSz sSz I w` is duplicate-free whenever `I.IsValid`, `w < I.num`, `2 ≤ tSz`,
`1 ≤ sSz`. -/
theorem womanHospPref_nodup (tSz sSz : ℕ) (htSz : 2 ≤ tSz) (hsSz : 1 ≤ sSz)
    (I : RawCSMTI) (hI : I.IsValid) {w : ℕ} (hw : w < I.num) :
    (womanHospPref tSz sSz I w).Nodup := by
  obtain ⟨_, hnd, hlt⟩ := hI.womanPref_valid w hw
  exact hnd.map_on fun m₁ hm₁ m₂ hm₂ heq =>
    manAgentForWoman_inj tSz sSz htSz hsSz I w
      (by rw [hI.manPref_length]; exact hlt m₁ hm₁)
      (by rw [hI.manPref_length]; exact hlt m₂ hm₂) heq

/-- Every entry of `womanHospPref tSz sSz I w` is `< manOffset tSz sSz I I.num`. -/
theorem womanHospPref_lt (tSz sSz : ℕ) (htSz : 2 ≤ tSz) (hsSz : 1 ≤ sSz)
    (I : RawCSMTI) (hI : I.IsValid) {w a : ℕ} (hw : w < I.num)
    (ha : a ∈ womanHospPref tSz sSz I w) :
    a < manOffset tSz sSz I I.num := by
  rw [womanHospPref, List.mem_map] at ha
  rcases ha with ⟨m, hm, rfl⟩
  have hm_lt : m < I.manPref.length := by
    rw [hI.manPref_length]; exact (hI.womanPref_valid w hw).2.2 m hm
  have hmono := manOffset_mono tSz sSz I (k₁ := m + 1) (k₂ := I.num)
    (by rw [← hI.manPref_length]; omega) (by rw [hI.manPref_length])
  have hsucc := manOffset_succ tSz sSz I hm_lt
  cases hmp : I.manPref.getD m default with
  | strict _ _ _ =>
    rw [manBlockSize_of_strict _ _ _ hmp] at hsucc
    rw [manAgentForWoman_of_strict _ _ _ hmp]
    omega
  | tied w₁ _ =>
    rw [manBlockSize_of_tied _ _ _ hmp] at hsucc
    by_cases h : w = w₁
    · rw [manAgentForWoman_of_tied_left _ _ _ hmp h]; omega
    · rw [manAgentForWoman_of_tied_right _ _ _ hmp h]; omega

/-- `womanHospPref tSz sSz` is computable in polynomial time. -/
theorem computableInPolyTime_womanHospPref (tSz sSz : ℕ) :
    ComputableInPolyTime (fun p : RawCSMTI × ℕ => womanHospPref tSz sSz p.1 p.2)
      (encPair encRawCSMTI encUnary) (encList encNat) := by
  have hI := ComputableInPolyTime.fst encRawCSMTI encUnary
  have hwU := ComputableInPolyTime.snd encRawCSMTI encUnary
  have hwl : ComputableInPolyTime (fun p : RawCSMTI × ℕ => p.1.womanPref.getD p.2 [])
      (encPair encRawCSMTI encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (computableInPolyTime_rawCSMTI_womanPref.comp hI) hwU []
  let encQ := encPair (encPair encRawCSMTI encUnary) encNat
  have hmapFn : ComputableInPolyTime
      (fun q : (RawCSMTI × ℕ) × ℕ => manAgentForWoman tSz sSz q.1.1 q.1.2 q.2) encQ encNat := by
    have hq1 := ComputableInPolyTime.fst (encPair encRawCSMTI encUnary) encNat
    have hqI : ComputableInPolyTime (fun q : (RawCSMTI × ℕ) × ℕ => q.1.1) encQ encRawCSMTI :=
      hI.comp hq1
    have hqm : ComputableInPolyTime (fun q : (RawCSMTI × ℕ) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.snd (encPair encRawCSMTI encUnary) encNat
    have hmp := computableInPolyTime_listGetD_nat default
      (computableInPolyTime_rawCSMTI_manPref.comp hqI) hqm
    have hoff : ComputableInPolyTime
        (fun q : (RawCSMTI × ℕ) × ℕ => manOffset tSz sSz q.1.1 q.2) encQ encNat :=
      (computableInPolyTime_manOffset tSz sSz).comp (hqI.prod hqm)
    have hStrict : ComputableInPolyTime
        (fun r : ((RawCSMTI × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => manOffset tSz sSz r.1.1.1 r.1.2)
        (encPair encQ (encPair encNat (encPair encNat encNat))) encNat :=
      hoff.comp (ComputableInPolyTime.fst encQ (encPair encNat (encPair encNat encNat)))
    have hTied : ComputableInPolyTime
        (fun r : ((RawCSMTI × ℕ) × ℕ) × (ℕ × ℕ) =>
          if r.1.1.2 == r.2.1 then manOffset tSz sSz r.1.1.1 r.1.2
          else manOffset tSz sSz r.1.1.1 r.1.2 + 1)
        (encPair encQ (encPair encNat encNat)) encNat := by
      have hr1 := ComputableInPolyTime.fst encQ (encPair encNat encNat)
      have hwB : ComputableInPolyTime
          (fun r : ((RawCSMTI × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2)
          (encPair encQ (encPair encNat encNat)) encNat :=
        computableInPolyTime_toNat (hwU.comp (hq1.comp hr1))
      have hw1 : ComputableInPolyTime
          (fun r : ((RawCSMTI × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1)
          (encPair encQ (encPair encNat encNat)) encNat :=
        (ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encQ (encPair encNat encNat))
      have hoff' := hoff.comp hr1
      exact (ComputableInPolyTime.beq hwB hw1).ite hoff'
        (ComputableInPolyTime.binary_add.comp (hoff'.prod (ComputableInPolyTime.const 1)))
    have hc := computableInPolyTime_manPref_cases hmp hStrict hTied
    convert hc using 1
    funext q; cases q.1.1.manPref.getD q.2 default <;> rfl
  exact ComputableInPolyTime.mapWithInput hwl hmapFn

end Papers.arxiv_2506_03638
