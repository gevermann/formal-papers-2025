module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCQTypes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for ALCQ Type Elimination and Satisfiability

This module proves polynomial-time multi-tape Turing machine computability (`ComputableInPolyTime`)
for the executable ALCQ subconcept extraction, capped-sum reachability closure (`reachVectors`),
type elimination (`alcqTypeElimExec`), and concept satisfiability oracle (`alcqSatExec`) defined
in `ALCQReach` and `ALCQTypes`.

## Main results

* `Papers.arxiv_2507_15689.computableInPolyTime_subListGen`: polynomial-time subconcept closure.
* `Papers.arxiv_2507_15689.computableInPolyTime_reachVectors`: polynomial-time capped-sum
  reachability closure.
* `Papers.arxiv_2507_15689.computableInPolyTime_alcqTypeElimExec`: polynomial-time ALCQ type
  elimination on unary-padded inputs `(inst, pad)`.
* `Papers.arxiv_2507_15689.computableInPolyTime_alcqSatExec`: polynomial-time ALCQ concept
  satisfiability decision procedure on unary-padded inputs `((cis, cToks), pad)`.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

/-! ### Local Fast PolyTime Combinators and Encoding-Length Lemmas -/

private theorem qId {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => x) enc enc :=
  ComputableInPolyTime.id'

private theorem qFst {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁ × β₂}
    (hf : ComputableInPolyTime f enc (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).1) enc enc₁ :=
  (ComputableInPolyTime.fst enc₁ enc₂).comp hf

private theorem qSnd {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁ × β₂}
    (hf : ComputableInPolyTime f enc (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).2) enc enc₂ :=
  (ComputableInPolyTime.snd enc₁ enc₂).comp hf

private theorem qPair {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime f enc enc₁) (hg : ComputableInPolyTime g enc enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) enc (encPair enc₁ enc₂) :=
  ComputableInPolyTime.pair (enc₁ := enc₁) (enc₂ := enc₂) hf hg

private theorem qConst {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (b : β) :
    ComputableInPolyTime (fun _ : α => b) encIn encOut :=
  ComputableInPolyTime.const b

private theorem qComp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => f (g x)) encA encC :=
  hf.comp hg

private theorem qEq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem qCons {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encIn encA)
    (ht : ComputableInPolyTime t encIn (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (qPair hh ht)

private theorem qAppend {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l₁ l₂ : α → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (qPair h₁ h₂)

private theorem qGetD {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    (d : β) {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  (ComputableInPolyTime.listGetD (encA := encA) d).comp (qPair hl hi)

private theorem qHeadD {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    (d : β) {l : α → List β}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).headD d) encIn encA :=
  (ComputableInPolyTime.headD (encA := encA) d).comp hl

private theorem qTail {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).tail) encIn (encList encA) :=
  (ComputableInPolyTime.listTail encA).comp hl

private theorem qLength {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableInPolyTime.length (enc := encA)).comp hl

private theorem qRange {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encUnary) :=
  ComputableInPolyTime.range.comp hn

private theorem qTestBit {α : Type} {encIn : α ↪ List Bool} {n i : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (n x).testBit (i x)) encIn encBool :=
  ComputableInPolyTime.unary_testBit' hn hi

private theorem qIdxOf {α β : Type} [BEq β] [LawfulBEq β]
    {encIn : α ↪ List Bool} {encA : β ↪ List Bool} {l : α → List β} {v : α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hv : ComputableInPolyTime v encIn encA) :
    ComputableInPolyTime (fun x => (l x).idxOf (v x)) encIn encUnary := by
  classical
  exact qEq ((ComputableInPolyTime.idxOf encA).comp (qPair hl hv)) fun a => by
    simp only [List.idxOf]
    congr 1; funext y; simp

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_size_self b))

private theorem length_encList_inBox_le {reqs : List (ℕ × ℕ × ℕ)} {v : List ℕ}
    (hv : InBox reqs v) : (encList encNat v).length ≤ (encList encReq reqs).length := by
  rcases inBox_iff.mp hv with ⟨hlen, hle⟩
  rw [length_encList, length_encList]
  have hsum : ∀ n (l₁ : List ℕ) (l₂ : List (ℕ × ℕ × ℕ)),
      l₁.length = n → l₂.length = n →
      (∀ k < n, l₁.getD k 0 ≤ (l₂.getD k (0, 0, 0)).1) →
      (l₁.map fun x => 2 * (encNat x).length + 1).sum ≤
        (l₂.map fun x => 2 * (encReq x).length + 1).sum := by
    intro n
    induction n with
    | zero =>
      intro l₁ l₂ h1 h2 _
      cases l₁ <;> cases l₂ <;> simp_all
    | succ n ih =>
      intro l₁ l₂ h1 h2 hbound
      cases l₁ with
      | nil => simp at h1
      | cons a as =>
        cases l₂ with
        | nil => simp at h2
        | cons b bs =>
          simp only [List.map_cons, List.sum_cons]
          have h0 : a ≤ b.1 := by simpa using hbound 0 (Nat.succ_pos n)
          have hlen0 : (encNat a).length ≤ (encReq b).length := by
            have hna := length_encNat_le_of_le h0
            rw [length_encReq]
            omega
          have htail := ih as bs (by simpa using h1) (by simpa using h2) fun k hk => by
            simpa using hbound (k + 1) (Nat.succ_lt_succ hk)
          omega
  exact hsum reqs.length v reqs hlen rfl hle

private theorem length_encList_of_mem_le {α : Type} (encA : α ↪ List Bool) {l : List α} {B : ℕ}
    (hB : ∀ x ∈ l, (encA x).length ≤ B) :
    (encList encA l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hB a List.mem_cons_self
    have has := ih fun x hx => hB x (List.mem_cons_of_mem a hx)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem mem_encList_length_le {α : Type} (encA : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (encA x).length ≤ (encList encA l).length := by
  rw [length_encList]
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private theorem length_le_encList_length {α : Type} (encA : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList encA l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-! ### PolyTime Certificates for Subconcepts, Local Consistency, and `reqsForRole` -/

theorem computableInPolyTime_rawSubListGen :
    ComputableInPolyTime rawSubListGen encRawALCQInst (encList (encList encToken)) := by
  have hraw := computableInPolyTime_rawSubTokens
  have hdedup := computableInPolyTime_dedupList (encList encToken)
  have hflat : ComputableInPolyTime
      (fun l : List (List ConceptToken × List ConceptToken) =>
        l.flatMap fun p => rawSubTokens p.1 ++ rawSubTokens p.2)
      (encList (encPair (encList encToken) (encList encToken)))
      (encList (encList encToken)) := by
    refine ComputableInPolyTime.flatMapWith (encP := encBool)
      (par := fun _ => false)
      (f := fun q : Bool × (List ConceptToken × List ConceptToken) =>
        rawSubTokens q.2.1 ++ rawSubTokens q.2.2)
      (qAppend (qComp hraw (qFst (qSnd (qId _)))) (qComp hraw (qSnd (qSnd (qId _)))))
      (qConst _ _ false) (qId _)
  exact qEq (qComp hdedup (qAppend (qAppend (qComp hraw (qFst (qSnd (qId _))))
    (qComp hraw (qSnd (qSnd (qId _))))) (qComp hflat (qFst (qId _))))) rawSubListGen_eq

theorem computableInPolyTime_subListGen :
    ComputableInPolyTime subListGen encRawALCQInst (encList (encList encToken)) := by
  have hraw := computableInPolyTime_rawSubListGen
  have hdot := computableInPolyTime_dotNegTokens
  have hdedup := computableInPolyTime_dedupList (encList encToken)
  have hmap : ComputableInPolyTime (fun l : List (List ConceptToken) => l.map dotNegTokens)
      (encList (encList encToken)) (encList (encList encToken)) :=
    ComputableInPolyTime.mapWithInput (encA := encList encToken) (encB := encList encToken)
      (f := fun _ w => dotNegTokens w) (qId _) (qComp hdot (qSnd (qId _)))
  exact qEq (qComp hdedup (qAppend hraw (qComp hmap hraw))) subListGen_eq

theorem computableInPolyTime_allRolesGen :
    ComputableInPolyTime allRolesGen (encList (encList encToken)) (encList encNat) := by
  have hdedup := computableInPolyTime_dedupList encNat
  have hflat : ComputableInPolyTime
      (fun l : List (List ConceptToken) =>
        l.flatMap fun w => if (w.headD (0, 0, 0)).1 == 4 then [(w.headD (0, 0, 0)).2.2] else [])
      (encList (encList encToken)) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWith (encP := encBool)
      (par := fun _ => false)
      (f := fun q : Bool × List ConceptToken =>
        if (q.2.headD (0, 0, 0)).1 == 4 then [(q.2.headD (0, 0, 0)).2.2] else [])
      ?_ (qConst _ _ false) (qId _)
    have hhd := qHeadD (0, 0, 0) (qSnd (qId (encPair encBool (encList encToken))))
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.beq (encB := encNat) (qFst hhd) (qConst _ _ 4))
      (qCons (qSnd (qSnd hhd)) (qConst _ _ []))
      (qConst _ _ [])
  exact qEq (qComp hdedup hflat) allRolesGen_eq

theorem computableInPolyTime_isLocConsGen :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken × List ConceptToken) ×
          List (List ConceptToken) × List (List ConceptToken)) × ℕ) =>
        isLocConsGen p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair
        (encPair (encList (encPair (encList encToken) (encList encToken)))
          (encPair (encList (encList encToken)) (encList (encList encToken))))
        encUnary)
      encBool := by
  let T := (List (List ConceptToken × List ConceptToken) ×
      List (List ConceptToken) × List (List ConceptToken)) × ℕ
  let encT : T ↪ List Bool :=
    encPair
      (encPair (encList (encPair (encList encToken) (encList encToken)))
        (encPair (encList (encList encToken)) (encList (encList encToken))))
      encUnary
  have hCis : ComputableInPolyTime (fun p : T => p.1.1) encT
      (encList (encPair (encList encToken) (encList encToken))) := qFst (qFst (qId encT))
  have hRaw : ComputableInPolyTime (fun p : T => p.1.2.1) encT (encList (encList encToken)) :=
    qFst (qSnd (qFst (qId encT)))
  have hSub : ComputableInPolyTime (fun p : T => p.1.2.2) encT (encList (encList encToken)) :=
    qSnd (qSnd (qFst (qId encT)))
  have hM : ComputableInPolyTime (fun p : T => p.2) encT encUnary := qSnd (qId encT)
  have htop : ComputableInPolyTime
      (fun p : T =>
        if p.1.2.1.contains [(0, 0, 0)] then p.2.testBit (p.1.2.2.idxOf [(0, 0, 0)]) else true)
      encT encBool :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.contains (encA := encList encToken) hRaw (qConst _ _ [(0, 0, 0)]))
      (qTestBit hM (qIdxOf hSub (qConst _ _ [(0, 0, 0)])))
      (qConst _ _ true)
  have hdotOk : ComputableInPolyTime
      (fun p : T => p.1.2.1.all fun w =>
        p.2.testBit (p.1.2.2.idxOf (dotNegTokens w)) == !(p.2.testBit (p.1.2.2.idxOf w)))
      encT encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encToken) hRaw ?_
    let enc1 := encPair encT (encList encToken)
    have hM1 := qComp hM (qFst (qId enc1))
    have hSub1 := qComp hSub (qFst (qId enc1))
    have hW := qSnd (qId enc1)
    exact ComputableInPolyTime.beq (encB := encBool)
      (qTestBit hM1 (qIdxOf hSub1 (qComp computableInPolyTime_dotNegTokens hW)))
      (qComp ComputableInPolyTime.bool_not (qTestBit hM1 (qIdxOf hSub1 hW)))
  have handOk : ComputableInPolyTime
      (fun p : T => p.1.2.1.all fun w1 => p.1.2.1.all fun w2 =>
        let conj := (3, 0, 0) :: (w1 ++ w2)
        if p.1.2.1.contains conj then
          p.2.testBit (p.1.2.2.idxOf conj) ==
            (p.2.testBit (p.1.2.2.idxOf w1) && p.2.testBit (p.1.2.2.idxOf w2))
        else true)
      encT encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encToken) hRaw ?_
    let enc1 := encPair encT (encList encToken)
    refine ComputableInPolyTime.allWithInput (encA := encList encToken)
      (qFst (qSnd (qFst (qFst (qId enc1))))) ?_
    let enc2 := encPair enc1 (encList encToken)
    have hT2 := qFst (qFst (qId enc2))
    have hRaw2 := qComp hRaw hT2
    have hSub2 := qComp hSub hT2
    have hM2 := qComp hM hT2
    have hW1 := qSnd (qFst (qId enc2))
    have hW2 := qSnd (qId enc2)
    have hConj := qCons (qConst enc2 encToken (3, 0, 0)) (qAppend hW1 hW2)
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.contains (encA := encList encToken) hRaw2 hConj)
      (ComputableInPolyTime.beq (encB := encBool)
        (qTestBit hM2 (qIdxOf hSub2 hConj))
        (ComputableInPolyTime.bool_and'
          (qTestBit hM2 (qIdxOf hSub2 hW1))
          (qTestBit hM2 (qIdxOf hSub2 hW2))))
      (qConst _ _ true)
  have hciOk : ComputableInPolyTime
      (fun p : T => p.1.1.all fun ci =>
        !(p.2.testBit (p.1.2.2.idxOf ci.1)) || p.2.testBit (p.1.2.2.idxOf ci.2))
      encT encBool := by
    refine ComputableInPolyTime.allWithInput
      (encA := encPair (encList encToken) (encList encToken)) hCis ?_
    let encCI := encPair encT (encPair (encList encToken) (encList encToken))
    have hM1 := qComp hM (qFst (qId encCI))
    have hSub1 := qComp hSub (qFst (qId encCI))
    exact ComputableInPolyTime.bool_or'
      (qComp ComputableInPolyTime.bool_not
        (qTestBit hM1 (qIdxOf hSub1 (qFst (qSnd (qId encCI))))))
      (qTestBit hM1 (qIdxOf hSub1 (qSnd (qSnd (qId encCI)))))
  simp_rw [isLocConsGen_eq]
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' htop hdotOk) handOk) hciOk

theorem computableInPolyTime_reqsForRole :
    ComputableInPolyTime
      (fun p : List (List ConceptToken) × ℕ => reqsForRole p.1 p.2)
      (encPair (encList (encList encToken)) encNat) (encList encReq) := by
  let encIn := encPair (encList (encList encToken)) encNat
  simp_rw [reqsForRole_eq]
  refine ComputableInPolyTime.flatMapWith (encP := encIn) (encA := encUnary) (encB := encReq)
    (par := fun p => p)
    (list := fun p => List.range p.1.length)
    (f := fun q : (List (List ConceptToken) × ℕ) × ℕ =>
      let w := q.1.1.getD q.2 []
      let hd := w.headD (0, 0, 0)
      if hd.1 == 4 && hd.2.2 == q.1.2 then [(hd.2.1, q.1.1.idxOf w.tail, q.2)] else [])
    ?_ (qId encIn) (qRange (qLength (qFst (qId encIn))))
  let encQ := encPair encIn encUnary
  have hSub := qFst (qFst (qId encQ))
  have hR := qSnd (qFst (qId encQ))
  have hI := qSnd (qId encQ)
  have hW := qGetD [] hSub hI
  have hHd := qHeadD (0, 0, 0) hW
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq (encB := encNat) (qFst hHd) (qConst _ _ 4))
      (ComputableInPolyTime.beq (encB := encNat) (qSnd (qSnd hHd)) hR))
    (qCons (qPair (qFst (qSnd hHd)) (qPair (qIdxOf hSub (qTail hW)) hI)) (qConst _ _ []))
    (qConst _ _ [])

/-! ### PolyTime Certificates for `reachVectors`, `alcqTypeElimExec`, and `alcqSatExec` -/

theorem computableInPolyTime_zeroVec :
    ComputableInPolyTime zeroVec (encList encReq) (encList encNat) := by
  have hEq : zeroVec = fun reqs => (List.range reqs.length).map (fun _ => 0) :=
    funext zeroVec_eq
  rw [hEq]
  exact ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun _ _ => 0) (qRange (qLength (qId _))) (qConst _ _ 0)

theorem computableInPolyTime_mrStep :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × List ℕ => mrStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encReq) encUnary) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair (encList encReq) encUnary) (encList encNat)
  simp_rw [mrStep_eq]
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
    (f := fun q k =>
      let req := q.1.1.getD k (0, 0, 0)
      let cur := q.2.getD k 0
      if q.1.2.testBit req.2.1 then
        if decide (cur < req.1) then cur + 1 else req.1
      else
        if decide (cur < req.1) then cur else req.1)
    (qRange (qLength (qFst (qFst (qId encIn))))) ?_
  let encQ := encPair encIn encUnary
  have hReqs := qFst (qFst (qFst (qId encQ)))
  have hMask := qSnd (qFst (qFst (qId encQ)))
  have hS := qSnd (qFst (qId encQ))
  have hK := qSnd (qId encQ)
  have hReq := qGetD (0, 0, 0) hReqs hK
  have hCur := qGetD 0 hS hK
  have hN := qFst hReq
  have hLt : ComputableInPolyTime (fun q : ((List (ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
      decide (q.1.2.getD q.2 0 < (q.1.1.1.getD q.2 (0, 0, 0)).1)) encQ encBool :=
    ComputableInPolyTime.binary_lt.comp (qPair hCur hN)
  have hInc : ComputableInPolyTime (fun q : ((List (ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
      q.1.2.getD q.2 0 + 1) encQ encNat :=
    ComputableInPolyTime.binary_add.comp (qPair hCur (qConst _ _ 1))
  exact ComputableInPolyTime.ite'
    (qTestBit hMask (qFst (qSnd hReq)))
    (ComputableInPolyTime.ite' hLt hInc hN)
    (ComputableInPolyTime.ite' hLt hCur hN)

theorem computableInPolyTime_reachAdd :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ => reachAdd p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encUnary (encList (encList encNat))) (encList encNat)
  have hPad := qFst (qFst (qId encIn))
  have hAcc := qSnd (qFst (qId encIn))
  have hV := qSnd (qId encIn)
  simp_rw [reachAdd_eq]
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (qLength hAcc) hPad)
      (qComp ComputableInPolyTime.bool_not
        (ComputableInPolyTime.contains (encA := encList encNat) hAcc hV)))
    (qAppend hAcc (qCons hV (qConst _ _ [])))
    hAcc

private theorem reach_size_arith (lenAcc lenReqs pad L : ℕ)
    (h1 : lenAcc ≤ L) (h2 : lenReqs ≤ L) (h3 : pad ≤ L) :
    (lenAcc + pad) * (2 * (lenAcc + lenReqs) + 1) ≤ 8 * (L + 1) ^ 2 := by
  nlinarith

theorem computableInPolyTime_reachAddFold :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ × ℕ) × ℕ × List ℕ) × List (List ℕ)) × List ℕ =>
        reachAddFold p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair
        (encPair (encPair (encList encReq) (encPair encUnary (encList encUnary)))
          (encList (encList encNat)))
        (encList encNat))
      (encList (encList encNat)) := by
  let Par := (List (ℕ × ℕ × ℕ) × ℕ) × List ℕ
  let encPar : Par ↪ List Bool :=
    encPair (encPair (encList encReq) encUnary) (encList encNat)
  let InTy := ((List (ℕ × ℕ × ℕ) × ℕ × List ℕ) × List (List ℕ)) × List ℕ
  let encIn : InTy ↪ List Bool :=
    encPair
      (encPair (encPair (encList encReq) (encPair encUnary (encList encUnary)))
        (encList (encList encNat)))
      (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : (Par × List (List ℕ)) × ℕ =>
        reachAdd q.1.1.1.2 q.1.2 (mrStep q.1.1.1.1 q.2 q.1.1.2))
      (encPair (encPair encPar (encList (encList encNat))) encUnary)
      (encList (encList encNat)) := by
    let encQ := encPair (encPair encPar (encList (encList encNat))) encUnary
    have hReqs := qFst (qFst (qFst (qFst (qId encQ))))
    have hPad := qSnd (qFst (qFst (qFst (qId encQ))))
    have hS := qSnd (qFst (qFst (qId encQ)))
    have hAcc := qSnd (qFst (qId encQ))
    have hT' := qSnd (qId encQ)
    exact qComp computableInPolyTime_reachAdd
      (qPair (qPair hPad hAcc)
        (qComp computableInPolyTime_mrStep (qPair (qPair hReqs hT') hS)))
  simp_rw [reachAddFold_eq]
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encList (encList encNat))
    (par := fun p : InTy => ((p.1.1.1, p.1.1.2.1), p.2))
    (list := fun p : InTy => p.1.1.2.2)
    (init := fun p : InTy => p.1.2)
    (step := fun par acc t' => reachAdd par.1.2 acc (mrStep par.1.1 t' par.2))
    (qPair (qPair (qFst (qFst (qFst (qId encIn)))) (qFst (qSnd (qFst (qFst (qId encIn))))))
      (qSnd (qId encIn)))
    (qSnd (qSnd (qFst (qFst (qId encIn)))))
    (qSnd (qFst (qId encIn)))
    hstep
    (invariant := fun p _ st =>
      st.length ≤ max p.1.2.length p.1.1.2.1 ∧
        ∀ v ∈ st, v ∈ p.1.2 ∨ InBox p.1.1.1 v)
    (fun p => ⟨le_max_left _ _, fun _ hv => Or.inl hv⟩)
    (fun p _ st t' _ hinv => by
      dsimp only
      refine ⟨(reachAdd_length_le _ _ _).trans (by omega),
        reachAdd_prop _ hinv.2 (Or.inr (mrStep_inBox _ _ _))⟩)
    (size := fun p => 8 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl)
    (fun p _ st _ hinv => by
      have hB : ∀ v ∈ st,
          (encList encNat v).length ≤
            (encList (encList encNat) p.1.2).length + (encList encReq p.1.1.1).length := by
        intro v hv
        rcases hinv.2 v hv with hmem | hbox
        · exact (mem_encList_length_le (encList encNat) hmem).trans (Nat.le_add_right _ _)
        · exact (length_encList_inBox_le hbox).trans (Nat.le_add_left _ _)
      have hlen1 := length_encList_of_mem_le (encList encNat) hB
      have hlenAcc := length_le_encList_length (encList encNat) p.1.2
      have hstLen : st.length ≤ (encList (encList encNat) p.1.2).length + p.1.1.2.1 := by omega
      have h0 : (encIn p).length =
          (encPair
            (encPair (encPair (encList encReq) (encPair encUnary (encList encUnary)))
              (encList (encList encNat)))
            (encList encNat) p).length := rfl
      have hL1 : (encList (encList encNat) p.1.2).length ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair]; omega
      have hL2 : (encList encReq p.1.1.1).length ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair]; omega
      have hL3 : p.1.1.2.1 ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      exact (hlen1.trans (Nat.mul_le_mul_right _ hstLen)).trans
        (reach_size_arith _ _ _ _ hL1 hL2 hL3))).1

theorem computableInPolyTime_reachRound :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × List ℕ × ℕ) × List (List ℕ) =>
        reachRound p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList encReq) (encPair (encList encUnary) encUnary))
        (encList (encList encNat)))
      (encList (encList encNat)) := by
  let Par := List (ℕ × ℕ × ℕ) × ℕ × List ℕ
  let encPar : Par ↪ List Bool :=
    encPair (encList encReq) (encPair encUnary (encList encUnary))
  let InTy := (List (ℕ × ℕ × ℕ) × List ℕ × ℕ) × List (List ℕ)
  let encIn : InTy ↪ List Bool :=
    encPair (encPair (encList encReq) (encPair (encList encUnary) encUnary))
      (encList (encList encNat))
  simp_rw [reachRound_eq]
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encList encNat) (encB := encList (encList encNat))
    (par := fun p : InTy => (p.1.1, p.1.2.2, p.1.2.1))
    (list := fun p : InTy => p.2)
    (init := fun p : InTy => p.2)
    (step := fun par acc s => reachAddFold par.1 par.2.1 par.2.2 acc s)
    (qPair (qFst (qFst (qId encIn)))
      (qPair (qSnd (qSnd (qFst (qId encIn)))) (qFst (qSnd (qFst (qId encIn))))))
    (qSnd (qId encIn)) (qSnd (qId encIn))
    computableInPolyTime_reachAddFold
    (invariant := fun p _ st =>
      st.length ≤ max p.2.length p.1.2.2 ∧
        ∀ v ∈ st, v ∈ p.2 ∨ InBox p.1.1 v)
    (fun p => ⟨le_max_left _ _, fun _ hv => Or.inl hv⟩)
    (fun p _ st s _ hinv => by
      dsimp only
      refine ⟨(reachAddFold_length_le _ _ _ _ _).trans (by omega), ?_⟩
      -- Every element added by `reachAddFold` satisfies `InBox p.1.1`.
      rw [reachAddFold_eq]
      suffices h : ∀ (l : List ℕ) (a : List (List ℕ)),
          (∀ v ∈ a, v ∈ p.2 ∨ InBox p.1.1 v) →
          ∀ v ∈ l.foldl (fun acc' t' => reachAdd p.1.2.2 acc' (mrStep p.1.1 t' s)) a,
            v ∈ p.2 ∨ InBox p.1.1 v from h p.1.2.1 st hinv.2
      intro l
      induction l with
      | nil => intro a ha; exact ha
      | cons t' ts ih =>
        intro a ha
        exact ih _ (reachAdd_prop _ ha (Or.inr (mrStep_inBox _ _ _))))
    (size := fun p => 8 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 fun _ => le_rfl)
    (fun p _ st _ hinv => by
      have hB : ∀ v ∈ st,
          (encList encNat v).length ≤
            (encList (encList encNat) p.2).length + (encList encReq p.1.1).length := by
        intro v hv
        rcases hinv.2 v hv with hmem | hbox
        · exact (mem_encList_length_le (encList encNat) hmem).trans (Nat.le_add_right _ _)
        · exact (length_encList_inBox_le hbox).trans (Nat.le_add_left _ _)
      have hlen1 := length_encList_of_mem_le (encList encNat) hB
      have hlenAcc := length_le_encList_length (encList encNat) p.2
      have hstLen : st.length ≤ (encList (encList encNat) p.2).length + p.1.2.2 := by omega
      have h0 : (encIn p).length =
          (encPair (encPair (encList encReq) (encPair (encList encUnary) encUnary))
            (encList (encList encNat)) p).length := rfl
      have hL1 : (encList (encList encNat) p.2).length ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair]; omega
      have hL2 : (encList encReq p.1.1).length ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair]; omega
      have hL3 : p.1.2.2 ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      exact (hlen1.trans (Nat.mul_le_mul_right _ hstLen)).trans
        (reach_size_arith _ _ _ _ hL1 hL2 hL3))).1

theorem computableInPolyTime_reachVectors :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ × ℕ) × List ℕ × ℕ => reachVectors p.1 p.2.1 p.2.2)
      (encPair (encList encReq) (encPair (encList encUnary) encUnary))
      (encList (encList encNat)) := by
  let InTy := List (ℕ × ℕ × ℕ) × List ℕ × ℕ
  let encIn : InTy ↪ List Bool :=
    encPair (encList encReq) (encPair (encList encUnary) encUnary)
  simp_rw [reachVectors_eq]
  refine ComputableInPolyTime.iterateWith
    (encIn := encIn) (encPar := encIn) (encState := encList (encList encNat))
    (par := fun p : InTy => p)
    (count := fun p : InTy => p.2.2)
    (init := fun p : InTy => [zeroVec p.1])
    (step := fun par reach => reachRound par.1 par.2.1 par.2.2 reach)
    (qId encIn) (qSnd (qSnd (qId encIn)))
    (qCons (qComp computableInPolyTime_zeroVec (qFst (qId encIn))) (qConst _ _ []))
    computableInPolyTime_reachRound
    (bound := fun p => 4 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ => le_rfl)
    (fun p i _ => by
      have hinv := reachVectors_iter_inv p.1 p.2.1 p.2.2 i
      have hB : ∀ v ∈ (reachRound p.1 p.2.1 p.2.2)^[i] [zeroVec p.1],
          (encList encNat v).length ≤ (encList encReq p.1).length := fun v hv =>
        length_encList_inBox_le (hinv.2.2.1 v hv)
      have hlen1 := length_encList_of_mem_le (encList encNat) hB
      have h0 : (encIn p).length =
          (encPair (encList encReq) (encPair (encList encUnary) encUnary) p).length := rfl
      have hL1 : (encList encReq p.1).length ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair]; omega
      have hL2 : p.2.2 ≤ (encIn p).length := by
        rw [h0]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      have hst : ((reachRound p.1 p.2.1 p.2.2)^[i] [zeroVec p.1]).length ≤
          (encIn p).length + 1 := by
        have := hinv.2.1; omega
      have hmul : ((reachRound p.1 p.2.1 p.2.2)^[i] [zeroVec p.1]).length *
          (2 * (encList encReq p.1).length + 1) ≤
          ((encIn p).length + 1) * (2 * (encIn p).length + 1) :=
        Nat.mul_le_mul hst (by omega)
      nlinarith)

theorem computableInPolyTime_matchesReach :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => matchesReach p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encReq) (encList (encList encNat))) encUnary) encBool := by
  let InTy := (List (ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ
  let encIn : InTy ↪ List Bool :=
    encPair (encPair (encList encReq) (encList (encList encNat))) encUnary
  simp_rw [matchesReach_eq]
  refine ComputableInPolyTime.anyWithInput (encA := encList encNat)
    (qSnd (qFst (qId encIn))) ?_
  let enc1 := encPair encIn (encList encNat)
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (qRange (qLength (qFst (qFst (qFst (qId enc1)))))) ?_
  let enc2 := encPair enc1 encUnary
  have hReqs := qFst (qFst (qFst (qFst (qId enc2))))
  have hMask := qSnd (qFst (qFst (qId enc2)))
  have hS := qSnd (qFst (qId enc2))
  have hK := qSnd (qId enc2)
  have hReq := qGetD (0, 0, 0) hReqs hK
  exact ComputableInPolyTime.beq (encB := encBool)
    (qTestBit hMask (qSnd (qSnd hReq)))
    (ComputableInPolyTime.beq (encB := encNat) (qGetD 0 hS hK) (qFst hReq))

theorem computableInPolyTime_alcqTypeElimStepExec :
    ComputableInPolyTime
      (fun p : (List (List ConceptToken) × List ℕ × ℕ) × List ℕ =>
        alcqTypeElimStepExec p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList (encList encToken)) (encPair (encList encNat) encUnary))
        (encList encUnary))
      (encList encUnary) := by
  let InTy := (List (List ConceptToken) × List ℕ × ℕ) × List ℕ
  let encIn : InTy ↪ List Bool :=
    encPair (encPair (encList (encList encToken)) (encPair (encList encNat) encUnary))
      (encList encUnary)
  let encPairRR : (List (ℕ × ℕ × ℕ) × List (List ℕ)) ↪ List Bool :=
    encPair (encList encReq) (encList (encList encNat))
  have hReaches : ComputableInPolyTime
      (fun p : InTy => p.1.2.1.map fun r =>
        let reqs := reqsForRole p.1.1 r
        (reqs, reachVectors reqs p.2 p.1.2.2))
      encIn (encList encPairRR) := by
    refine ComputableInPolyTime.mapWithInput (encA := encNat) (encB := encPairRR)
      (qFst (qSnd (qFst (qId encIn)))) ?_
    let encQ := encPair encIn encNat
    have hReqs := qComp computableInPolyTime_reqsForRole
      (qPair (qFst (qFst (qFst (qId encQ)))) (qSnd (qId encQ)))
    exact qPair hReqs
      (qComp computableInPolyTime_reachVectors
        (qPair hReqs (qPair (qSnd (qFst (qId encQ))) (qSnd (qSnd (qFst (qFst (qId encQ))))))))
  simp_rw [alcqTypeElimStepExec_eq]
  refine ComputableInPolyTime.filterWith (encP := encList encPairRR) (encA := encUnary)
    (par := fun p : InTy => p.1.2.1.map fun r =>
      let reqs := reqsForRole p.1.1 r
      (reqs, reachVectors reqs p.2 p.1.2.2))
    (list := fun p : InTy => p.2)
    (test := fun q => q.1.all fun rr => matchesReach rr.1 rr.2 q.2)
    ?_ hReaches (qSnd (qId encIn))
  refine ComputableInPolyTime.allWithInput (encA := encPairRR) (qFst (qId _)) ?_
  exact qComp computableInPolyTime_matchesReach
    (qPair (qSnd (qId _)) (qSnd (qFst (qId _))))

private theorem sublist_range_encList_unary_le {l : List ℕ} {n : ℕ}
    (hsub : l.Sublist (List.range n)) :
    (encList encUnary l).length ≤ n * (2 * n + 1) := by
  have hB : ∀ x ∈ l, (encUnary x).length ≤ n := fun x hx => by
    have hlt := List.mem_range.mp (hsub.subset hx)
    simp only [encUnary_apply, List.length_replicate]; omega
  exact (length_encList_of_mem_le encUnary hB).trans
    (Nat.mul_le_mul_right _ (by simpa using hsub.length_le))

theorem computableInPolyTime_alcqTypeElimExec :
    ComputableInPolyTime
      (fun p : RawALCQInst × ℕ => alcqTypeElimExec p.1 p.2)
      (encPair encRawALCQInst encUnary) (encList encUnary) := by
  let InTy := RawALCQInst × ℕ
  let encIn : InTy ↪ List Bool := encPair encRawALCQInst encUnary
  let Par := List (List ConceptToken) × List ℕ × ℕ
  let encPar : Par ↪ List Bool :=
    encPair (encList (encList encToken)) (encPair (encList encNat) encUnary)
  have hRaw := qComp computableInPolyTime_rawSubListGen (qFst (qId encIn))
  have hSub := qComp computableInPolyTime_subListGen (qFst (qId encIn))
  have hRoles := qComp computableInPolyTime_allRolesGen hSub
  have hPad := qSnd (qId encIn)
  have hNSub : ComputableInPolyTime (fun p : InTy => cappedTwoPow (subListGen p.1).length p.2)
      encIn encUnary :=
    qComp computableInPolyTime_cappedTwoPow (qPair (qLength hSub) hPad)
  have hInit : ComputableInPolyTime
      (fun p : InTy => (List.range (cappedTwoPow (subListGen p.1).length p.2)).filter
        (isLocConsGen p.1.1 (rawSubListGen p.1) (subListGen p.1)))
      encIn (encList encUnary) :=
    ComputableInPolyTime.filterWith
      (encP := encPair (encList (encPair (encList encToken) (encList encToken)))
        (encPair (encList (encList encToken)) (encList (encList encToken))))
      (encA := encUnary)
      (par := fun p : InTy => (p.1.1, rawSubListGen p.1, subListGen p.1))
      (list := fun p : InTy => List.range (cappedTwoPow (subListGen p.1).length p.2))
      (test := fun q => isLocConsGen q.1.1 q.1.2.1 q.1.2.2 q.2)
      computableInPolyTime_isLocConsGen
      (qPair (qFst (qFst (qId encIn))) (qPair hRaw hSub))
      (qRange hNSub)
  simp_rw [alcqTypeElimExec_eq]
  refine ComputableInPolyTime.iterateWith
    (encIn := encIn) (encPar := encPar) (encState := encList encUnary)
    (par := fun p : InTy => (subListGen p.1, allRolesGen (subListGen p.1), p.2))
    (count := fun p : InTy => ((List.range (cappedTwoPow (subListGen p.1).length p.2)).filter
      (isLocConsGen p.1.1 (rawSubListGen p.1) (subListGen p.1))).length)
    (init := fun p : InTy => (List.range (cappedTwoPow (subListGen p.1).length p.2)).filter
      (isLocConsGen p.1.1 (rawSubListGen p.1) (subListGen p.1)))
    (step := fun par active => alcqTypeElimStepExec par.1 par.2.1 par.2.2 active)
    (qPair hSub (qPair hRoles hPad))
    (qLength hInit) hInit
    computableInPolyTime_alcqTypeElimStepExec
    (bound := fun p => 4 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ => le_rfl)
    (fun p i _ => by
      have hsubAll : ∀ j,
          ((alcqTypeElimStepExec (subListGen p.1) (allRolesGen (subListGen p.1)) p.2)^[j]
            ((List.range (cappedTwoPow (subListGen p.1).length p.2)).filter
              (isLocConsGen p.1.1 (rawSubListGen p.1) (subListGen p.1)))).Sublist
            (List.range (cappedTwoPow (subListGen p.1).length p.2)) := by
        intro j
        induction j with
        | zero => exact List.filter_sublist
        | succ k ih =>
          rw [Function.iterate_succ_apply', alcqTypeElimStepExec_eq]
          exact List.filter_sublist.trans ih
      have hsub := hsubAll i
      have hcap : cappedTwoPow (subListGen p.1).length p.2 ≤ p.2 := cappedTwoPow_le _ _
      have h0 : (encIn p).length = (encPair encRawALCQInst encUnary p).length := rfl
      have hL : p.2 ≤ (encIn p).length := by
        rw [h0, length_encPair, encUnary_apply, List.length_replicate]; omega
      have h1 := sublist_range_encList_unary_le hsub
      nlinarith)

theorem computableInPolyTime_alcqSatExec :
    ComputableInPolyTime
      (fun p : (List (List ConceptToken × List ConceptToken) × List ConceptToken) × ℕ =>
        alcqSatExec p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair (encList encToken) (encList encToken)))
        (encList encToken)) encUnary)
      encBool := by
  let InTy := (List (List ConceptToken × List ConceptToken) × List ConceptToken) × ℕ
  let encIn : InTy ↪ List Bool :=
    encPair (encPair (encList (encPair (encList encToken) (encList encToken)))
      (encList encToken)) encUnary
  have hInst : ComputableInPolyTime
      (fun p : InTy => (p.1.1, (p.1.2, ([(0, 0, 0)] : List ConceptToken))))
      encIn encRawALCQInst :=
    qPair (qFst (qFst (qId encIn))) (qPair (qSnd (qFst (qId encIn))) (qConst _ _ [(0, 0, 0)]))
  have hSub := qComp computableInPolyTime_subListGen hInst
  have hCIdx := qIdxOf hSub (qSnd (qFst (qId encIn)))
  have hElim := qComp computableInPolyTime_alcqTypeElimExec (qPair hInst (qSnd (qId encIn)))
  simp_rw [alcqSatExec_eq]
  refine ComputableInPolyTime.anyWithInput (encA := encUnary) hElim ?_
  exact qTestBit (qSnd (qId _)) (qComp hCIdx (qFst (qId _)))

end Papers.arxiv_2507_15689
