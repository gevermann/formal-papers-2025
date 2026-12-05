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

public import Papers.arxiv_2507_15689.ALCQAlgorithm
import Papers.arxiv_2507_15689.ALCQTypesPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-Exponential Concept Size and 4-Exponential Time/Space for ALCQ Interpolants (Theorem 8)

This module certifies polynomial-time computability of the padded executable ALCQ general-separator
mosaic-elimination algorithm (`alcqInterpolantTokPad`) and the linear tower-height parameter
(`νALCQ`), composes them with the 4-exponential padding theorem `exists_computableInO_pad_tower4`,
and proves **Theorem 8 (`thm:constructionALCQ`, `main.tex:506--508`)**: for ALCQ ontologies,
whenever an `ALC(Σ)` interpolant exists it can be computed as an explicit concept of
3-exponential syntactic size in 4-exponential deterministic multi-tape Turing machine time and
space.

## Main results

* `Papers.arxiv_2507_15689.computableInPolyTime_alcqInterpolantTokPad`: polynomial-time
  certificate for `alcqInterpolantTokPad` on unary-padded inputs `(raw, pad)`.
* `Papers.arxiv_2507_15689.thm_construction_alcq`: Theorem 8 (`thm:constructionALCQ`) on
  canonical `ALCQQuery` inputs, providing 4-exponential multi-tape TM time and space bounds,
  3-exponential syntactic `wordSize` bound, and full `IsALCInterpolantALCQ` correctness.
* `Papers.arxiv_2507_15689.thm_construction_alcq_alc`: specialization to ALC query concepts
  `C₀, D₀` (`main.tex:507`).
* `Papers.arxiv_2507_15689.thm_construction_alcq_exists`: arbitrary-signature and
  universe-polymorphic existence of a 3-exponential-size `ALC(Σ)` interpolant for ALCQ.
-/

public section

namespace Papers.arxiv_2507_15689

universe u

open Turing.MultiTapeTM

/-! ### Local Fast PolyTime Combinators and Encoding-Length Lemmas -/

private abbrev encToks : List ConceptToken ↪ List Bool := encList encToken
private abbrev encCis : List (List ConceptToken × List ConceptToken) ↪ List Bool :=
  encList (encPair encToks encToks)
private abbrev encSub : List (List ConceptToken) ↪ List Bool := encList encToks
private abbrev ALCQMosState : Type := List ℕ × List (List ConceptToken)
private abbrev encALCQMosState : ALCQMosState ↪ List Bool := encPair (encList encUnary) encSub
private abbrev ALCQMosCtx : Type :=
  RawALCQ × (List (List ConceptToken) × (List ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
private abbrev encALCQMosCtx : ALCQMosCtx ↪ List Bool :=
  encPair encRawALCQ
    (encPair encSub
      (encPair (encList encUnary)
        (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))

private theorem cId {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => x) enc enc :=
  ComputableInPolyTime.id'

private theorem cFst {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁ × β₂}
    (hf : ComputableInPolyTime f enc (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).1) enc enc₁ :=
  (ComputableInPolyTime.fst enc₁ enc₂).comp hf

private theorem cSnd {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁ × β₂}
    (hf : ComputableInPolyTime f enc (encPair enc₁ enc₂)) :
    ComputableInPolyTime (fun x => (f x).2) enc enc₂ :=
  (ComputableInPolyTime.snd enc₁ enc₂).comp hf

private theorem cPair {α β₁ β₂ : Type} {enc : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime f enc enc₁) (hg : ComputableInPolyTime g enc enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) enc (encPair enc₁ enc₂) :=
  ComputableInPolyTime.pair (enc₁ := enc₁) (enc₂ := enc₂) hf hg

private theorem cConst {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (b : β) :
    ComputableInPolyTime (fun _ : α => b) encIn encOut :=
  ComputableInPolyTime.const b

private theorem cComp {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTime f encB encC) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x => f (g x)) encA encC :=
  hf.comp hg

private theorem cEq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem cCons {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {h : α → β} {t : α → List β}
    (hh : ComputableInPolyTime h encIn encA)
    (ht : ComputableInPolyTime t encIn (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (cPair hh ht)

private theorem cAppend {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l₁ l₂ : α → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (cPair h₁ h₂)

private theorem cGetD {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    (d : β) {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  (ComputableInPolyTime.listGetD (encA := encA) d).comp (cPair hl hi)

private theorem cHeadD {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    (d : β) {l : α → List β}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).headD d) encIn encA :=
  (ComputableInPolyTime.headD (encA := encA) d).comp hl

private theorem cLength {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableInPolyTime.length (enc := encA)).comp hl

private theorem cRange {α : Type} {encIn : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encUnary) :=
  ComputableInPolyTime.range.comp hn

private theorem cTestBit {α : Type} {encIn : α ↪ List Bool} {n i : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (n x).testBit (i x)) encIn encBool :=
  ComputableInPolyTime.unary_testBit' hn hi

private theorem cMap {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  ComputableInPolyTime.mapWithInput (f := fun x a => f (x, a)) hlist hf

private theorem cAny {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime test (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).any fun a => test (x, a)) encIn encBool :=
  ComputableInPolyTime.anyWithInput (test := fun x a => test (x, a)) hlist htest

private theorem cAll {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime test (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all fun a => test (x, a)) encIn encBool :=
  ComputableInPolyTime.allWithInput (test := fun x a => test (x, a)) hlist htest

private theorem cFilter {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime test (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).filter fun a => test (x, a)) encIn (encList encA) :=
  ComputableInPolyTime.filterWith (encP := encIn) (encA := encA) (test := test)
    htest (cId encIn) hlist

private theorem cIdxOf {α β : Type} [BEq β] [LawfulBEq β]
    {encIn : α ↪ List Bool} {encA : β ↪ List Bool} {l : α → List β} {v : α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hv : ComputableInPolyTime v encIn encA) :
    ComputableInPolyTime (fun x => (l x).idxOf (v x)) encIn encUnary := by
  classical
  exact cEq ((ComputableInPolyTime.idxOf encA).comp (cPair hl hv)) fun a => by
    simp only [List.idxOf]
    congr 1; funext y; simp

private theorem contains_eq_decide_idxOf_lt {β : Type*} [BEq β] [LawfulBEq β]
    (l : List β) (v : β) : l.contains v = decide (l.idxOf v < l.length) := by
  by_cases hv : v ∈ l
  · rw [List.contains_iff_mem.mpr hv, decide_eq_true (List.idxOf_lt_length_of_mem hv)]
  · have hnot : ¬ l.idxOf v < l.length := fun hlt =>
      hv (List.getElem_idxOf hlt ▸ List.getElem_mem hlt)
    have hcf : l.contains v = false := by
      cases hc : l.contains v
      · rfl
      · exact False.elim (hv (List.contains_iff_mem.mp hc))
    rw [hcf, decide_eq_false hnot]

private theorem cContains {α β : Type} [BEq β] [LawfulBEq β]
    {encIn : α ↪ List Bool} {encA : β ↪ List Bool} {l : α → List β} {v : α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hv : ComputableInPolyTime v encIn encA) :
    ComputableInPolyTime (fun x => (l x).contains (v x)) encIn encBool :=
  cEq (ComputableInPolyTime.unary_lt' (cIdxOf hl hv) (cLength hl))
    fun x => contains_eq_decide_idxOf_lt (l x) (v x)

private theorem cEqUnary {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => a x == b x) encIn encBool :=
  cEq (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_le' ha hb) (ComputableInPolyTime.unary_le' hb ha)) fun x => by
    by_cases h : a x = b x
    · simp [h]
    · have hlt : ¬ (a x ≤ b x ∧ b x ≤ a x) := fun ⟨h1, h2⟩ => h (Nat.le_antisymm h1 h2)
      have hbeq : (a x == b x) = false := beq_false_of_ne h
      rw [hbeq]
      by_cases h1 : a x ≤ b x
      · have h2 : ¬ b x ≤ a x := fun h2 => hlt ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]

private theorem flatMap_ite_singleton_eq_map_filter {α β : Type*} (l : List α) (P : α → Bool)
    (f : α → β) :
    (l.flatMap fun x => if P x then [f x] else []) = (l.filter P).map f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases P a <;> simp [ih]

private theorem computableInPolyTime_unaryAdd :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by
  have h := ComputableInPolyTime.iterate
    (encIn := encPair encUnary encUnary) (encState := encUnary)
    (count := fun p : ℕ × ℕ => p.2) (init := fun p : ℕ × ℕ => p.1)
    (step := Nat.succ)
    (cSnd (cId _)) (cFst (cId _))
    (cEq ComputableInDegree.unary_succ.computableInPolyTime fun _ => rfl)
    (bound := fun p => (encPair encUnary encUnary p).length) .self (fun p i hi => by
      simp only [Nat.succ_iterate, encUnary_apply, List.length_replicate, length_encPair]
      omega)
  exact cEq h fun p => by simp [Nat.succ_iterate]

private theorem length_encList_of_mem_le' {α : Type} (encA : α ↪ List Bool) {l : List α} {B : ℕ}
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

private theorem mem_encList_length_le' {α : Type} (encA : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (encA x).length ≤ (encList encA l).length := by
  rw [length_encList]
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private theorem length_le_encList_length' {α : Type} (encA : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList encA l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem length_encList_take_le {α : Type} (encA : α ↪ List Bool) (l : List α) (i : ℕ) :
    (encList encA (l.take i)).length ≤ (encList encA l).length := by
  rw [length_encList, length_encList]
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (ih i) _

/-! ### PolyTime Certificates for Token Builders (`tokTop` .. `tokBigOr`) -/

private theorem computableInPolyTime_tokAtom :
    ComputableInPolyTime tokAtom encNat encToks :=
  cEq (cCons (cPair (cConst encNat encNat 1) (cPair (cId encNat) (cConst encNat encNat 0)))
    (cConst encNat encToks [])) tokAtom_eq

private theorem computableInPolyTime_tokNeg :
    ComputableInPolyTime tokNeg encToks encToks :=
  cEq (cCons (cConst encToks encToken (2, 0, 0)) (cId encToks)) tokNeg_eq

private theorem computableInPolyTime_tokAnd :
    ComputableInPolyTime (fun p : List ConceptToken × List ConceptToken => tokAnd p.1 p.2)
      (encPair encToks encToks) encToks :=
  cEq (cCons (cConst _ encToken (3, 0, 0)) (cAppend (cFst (cId _)) (cSnd (cId _))))
    fun p => tokAnd_eq p.1 p.2

private theorem computableInPolyTime_tokOr :
    ComputableInPolyTime (fun p : List ConceptToken × List ConceptToken => tokOr p.1 p.2)
      (encPair encToks encToks) encToks :=
  cEq (cComp computableInPolyTime_tokNeg
    (cComp computableInPolyTime_tokAnd
      (cPair (cComp computableInPolyTime_tokNeg (cFst (cId _)))
        (cComp computableInPolyTime_tokNeg (cSnd (cId _))))))
    fun p => tokOr_eq p.1 p.2

private theorem computableInPolyTime_tokExists :
    ComputableInPolyTime (fun p : ℕ × List ConceptToken => tokExists p.1 p.2)
      (encPair encNat encToks) encToks :=
  cEq (cCons (cPair (cConst _ encNat 4) (cPair (cConst _ encNat 1) (cFst (cId _))))
    (cSnd (cId _))) fun p => tokExists_eq p.1 p.2

private theorem computableInPolyTime_tokForall :
    ComputableInPolyTime (fun p : ℕ × List ConceptToken => tokForall p.1 p.2)
      (encPair encNat encToks) encToks :=
  cEq (cComp computableInPolyTime_tokNeg
    (cComp computableInPolyTime_tokExists
      (cPair (cFst (cId _)) (cComp computableInPolyTime_tokNeg (cSnd (cId _))))))
    fun p => tokForall_eq p.1 p.2

private theorem length_encToks_cons (t : ConceptToken) (l : List ConceptToken) :
    (encToks (t :: l)).length = 2 * (encToken t).length + 1 + (encToks l).length := by
  simp only [encToks, length_encList, List.map_cons, List.sum_cons]

private theorem length_encToks_append (l₁ l₂ : List ConceptToken) :
    (encToks (l₁ ++ l₂)).length = (encToks l₁).length + (encToks l₂).length := by
  simp only [encToks, length_encList, List.map_append, List.sum_append]

private theorem length_encToken_const_le :
    (encToken (0, 0, 0)).length ≤ 10 ∧
    (encToken (2, 0, 0)).length ≤ 10 ∧
    (encToken (3, 0, 0)).length ≤ 10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [length_encToken, length_encNat_eq_size] <;> decide

private theorem length_encToks_foldl_tokAnd (acc : List ConceptToken)
    (cs : List (List ConceptToken)) :
    (encToks (cs.foldl tokAnd acc)).length ≤
      (encToks acc).length + (encSub cs).length + 21 * cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (encToks (tokAnd acc c)).length ≤
        (encToks acc).length + (encToks c).length + 21 := by
      rw [tokAnd_eq, length_encToks_cons, length_encToks_append]
      have h3 := length_encToken_const_le.2.2; omega
    have hcs : (encSub (c :: cs)).length = 2 * (encToks c).length + 1 + (encSub cs).length := by
      simp only [encSub, length_encList, List.map_cons, List.sum_cons]
    have htail := ih (tokAnd acc c)
    omega

private theorem length_encToks_foldl_tokOr (acc : List ConceptToken)
    (cs : List (List ConceptToken)) :
    (encToks (cs.foldl tokOr acc)).length ≤
      (encToks acc).length + (encSub cs).length + 100 * cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (encToks (tokOr acc c)).length ≤
        (encToks acc).length + (encToks c).length + 100 := by
      rw [tokOr_eq, tokNeg_eq, tokAnd_eq, tokNeg_eq, tokNeg_eq,
        length_encToks_cons, length_encToks_cons, length_encToks_append,
        length_encToks_cons, length_encToks_cons]
      have h2 := length_encToken_const_le.2.1
      have h3 := length_encToken_const_le.2.2
      omega
    have hcs : (encSub (c :: cs)).length = 2 * (encToks c).length + 1 + (encSub cs).length := by
      simp only [encSub, length_encList, List.map_cons, List.sum_cons]
    have htail := ih (tokOr acc c)
    omega

private theorem computableInPolyTime_tokBigAnd :
    ComputableInPolyTime tokBigAnd encSub encToks := by
  refine cEq ?_ tokBigAnd_eq
  refine ComputableInPolyTime.foldl' (encIn := encSub) (encA := encToks) (encB := encToks)
    (encL := encSub) (cId encSub) (cConst encSub encToks tokTop)
    computableInPolyTime_tokAnd
    (B := fun cs => 50 * ((encSub cs).length + 1))
    (PolyBounded.of_forall_le 50 1 fun _ => by simp) (fun cs i _ => ?_)
  have h1 := length_encToks_foldl_tokAnd tokTop (cs.take i)
  have h2 : (encSub (cs.take i)).length ≤ (encSub cs).length :=
    length_encList_take_le encToks cs i
  have h3 : (cs.take i).length ≤ (encSub cs).length :=
    (show (cs.take i).length ≤ cs.length by
      simp only [List.length_take]; exact Nat.min_le_right i cs.length).trans
      (length_le_encList_length' encToks cs)
  have htop : (encToks tokTop).length ≤ 21 := by
    rw [tokTop_eq, length_encToks_cons]
    have h0 := length_encToken_const_le.1
    have hnil : (encToks []).length = 0 := by simp [encToks]
    omega
  omega

private theorem computableInPolyTime_tokBigOr :
    ComputableInPolyTime tokBigOr encSub encToks := by
  refine cEq ?_ tokBigOr_eq
  refine ComputableInPolyTime.foldl' (encIn := encSub) (encA := encToks) (encB := encToks)
    (encL := encSub) (cId encSub) (cConst encSub encToks (tokNeg tokTop))
    computableInPolyTime_tokOr
    (B := fun cs => 150 * ((encSub cs).length + 1))
    (PolyBounded.of_forall_le 150 1 fun _ => by simp) (fun cs i _ => ?_)
  have h1 := length_encToks_foldl_tokOr (tokNeg tokTop) (cs.take i)
  have h2 : (encSub (cs.take i)).length ≤ (encSub cs).length :=
    length_encList_take_le encToks cs i
  have h3 : (cs.take i).length ≤ (encSub cs).length :=
    (show (cs.take i).length ≤ cs.length by
      simp only [List.length_take]; exact Nat.min_le_right i cs.length).trans
      (length_le_encList_length' encToks cs)
  have hbot : (encToks (tokNeg tokTop)).length ≤ 42 := by
    rw [tokNeg_eq, tokTop_eq, length_encToks_cons, length_encToks_cons]
    have h0 := length_encToken_const_le.1
    have h2' := length_encToken_const_le.2.1
    have hnil : (encToks []).length = 0 := by simp [encToks]
    omega
  omega

/-! ### PolyTime Certificates for ALCQ Mosaic Elimination Subroutines -/

private theorem computableInPolyTime_typeConjTok :
    ComputableInPolyTime (fun p : List (List ConceptToken) × ℕ => typeConjTok p.1 p.2)
      (encPair encSub encUnary) encToks := by
  refine cEq ?_ fun p => by
    rw [typeConjTok_eq, flatMap_ite_singleton_eq_map_filter]
  let encIn := encPair encSub encUnary
  let encQ := encPair encIn encUnary
  have hsub := cFst (cId encIn)
  have htMask := cSnd (cId encIn)
  have hFilt := cFilter (cRange (cLength hsub))
    (cTestBit (cComp htMask (cFst (cId encQ))) (cSnd (cId encQ)))
  have hMap := cMap hFilt (cGetD tokTop (cComp hsub (cFst (cId encQ))) (cSnd (cId encQ)))
  exact cComp computableInPolyTime_tokBigAnd hMap

private theorem computableInPolyTime_vPlusAtomTok :
    ComputableInPolyTime (fun p : List (List ConceptToken) × ℕ => vPlusAtomTok p.1 p.2)
      (encPair encSub encUnary) encToks := by
  refine cEq ?_ fun p => vPlusAtomTok_eq p.1 p.2
  let encIn := encPair encSub encUnary
  let encQ := encPair encIn encUnary
  have hsep := cFst (cId encIn)
  have hp := cSnd (cId encIn)
  have hMap := cMap (cRange (cLength hsep))
    (ComputableInPolyTime.ite'
      (cTestBit (cComp hp (cFst (cId encQ))) (cSnd (cId encQ)))
      (cGetD tokTop (cComp hsep (cFst (cId encQ))) (cSnd (cId encQ)))
      (cComp computableInPolyTime_tokNeg
        (cGetD tokTop (cComp hsep (cFst (cId encQ))) (cSnd (cId encQ)))))
  exact cComp computableInPolyTime_tokBigAnd hMap

private theorem computableInPolyTime_nablaTok :
    ComputableInPolyTime
      (fun p : (List (List ConceptToken) × ℕ) × (ℕ × ℕ) => nablaTok p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encSub encUnary) (encPair encNat encUnary)) encToks := by
  refine cEq ?_ fun p => by
    rw [nablaTok_eq, flatMap_ite_singleton_eq_map_filter, flatMap_ite_singleton_eq_map_filter]
  let encIn := encPair (encPair encSub encUnary) (encPair encNat encUnary)
  let encQ := encPair encIn encUnary
  have hsep := cFst (cFst (cId encIn))
  have hnV := cSnd (cFst (cId encIn))
  have hr := cFst (cSnd (cId encIn))
  have hb := cSnd (cSnd (cId encIn))
  have hFilt := cFilter (cRange hnV)
    (cTestBit (cComp hb (cFst (cId encQ))) (cSnd (cId encQ)))
  have hAtom := cComp computableInPolyTime_vPlusAtomTok
    (cPair (cComp hsep (cFst (cId encQ))) (cSnd (cId encQ)))
  have hPosList := cMap hFilt
    (cComp computableInPolyTime_tokExists (cPair (cComp hr (cFst (cId encQ))) hAtom))
  have hNegList := cMap hFilt hAtom
  exact cComp computableInPolyTime_tokAnd
    (cPair (cComp computableInPolyTime_tokBigAnd hPosList)
      (cComp computableInPolyTime_tokForall
        (cPair hr (cComp computableInPolyTime_tokBigOr hNegList))))

private theorem computableInPolyTime_satNabla :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken × List ConceptToken) × List (List ConceptToken)) ×
          (List (List ConceptToken) × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        satNabla p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encCis encSub) (encPair encSub encUnary))
        (encPair (encPair encNat encUnary) (encPair encUnary encUnary)))
      encBool := by
  refine cEq ?_ fun p =>
    satNabla_eq p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
  let encIn := encPair (encPair (encPair encCis encSub) (encPair encSub encUnary))
    (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
  have hcis := cFst (cFst (cFst (cId encIn)))
  have hsub := cSnd (cFst (cFst (cId encIn)))
  have hsep := cFst (cSnd (cFst (cId encIn)))
  have hnV := cSnd (cSnd (cFst (cId encIn)))
  have hr := cFst (cFst (cSnd (cId encIn)))
  have htMask := cSnd (cFst (cSnd (cId encIn)))
  have hbMask := cFst (cSnd (cSnd (cId encIn)))
  have hpad := cSnd (cSnd (cSnd (cId encIn)))
  have hTC := cComp computableInPolyTime_typeConjTok (cPair hsub htMask)
  have hNab := cComp computableInPolyTime_nablaTok (cPair (cPair hsep hnV) (cPair hr hbMask))
  exact cComp computableInPolyTime_alcqSatExec
    (cPair (cPair hcis (cComp computableInPolyTime_tokAnd (cPair hTC hNab))) hpad)

private theorem computableInPolyTime_deltaTok :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken × List ConceptToken) × List (List ConceptToken)) ×
          (List (List ConceptToken) × (ℕ × ℕ))) × ((ℕ × ℕ) × ℕ) =>
        deltaTok p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encCis encSub) (encPair encSub (encPair encUnary encUnary)))
        (encPair (encPair encNat encUnary) encUnary))
      encToks := by
  refine cEq ?_ fun p => by
    rw [deltaTok_eq, flatMap_ite_singleton_eq_map_filter]
  let encIn := encPair
    (encPair (encPair encCis encSub) (encPair encSub (encPair encUnary encUnary)))
    (encPair (encPair encNat encUnary) encUnary)
  let encQ := encPair encIn encUnary
  have hcis := cFst (cFst (cFst (cId encIn)))
  have hsub := cSnd (cFst (cFst (cId encIn)))
  have hsep := cFst (cSnd (cFst (cId encIn)))
  have hnV := cFst (cSnd (cSnd (cFst (cId encIn))))
  have hnSV := cSnd (cSnd (cSnd (cFst (cId encIn))))
  have hr := cFst (cFst (cSnd (cId encIn)))
  have htMask := cSnd (cFst (cSnd (cId encIn)))
  have hpad := cSnd (cSnd (cId encIn))
  have hq1 := cFst (cId encQ)
  have hq2 := cSnd (cId encQ)
  have hFilt := cFilter (cRange hnSV)
    (cComp computableInPolyTime_satNabla
      (cPair
        (cPair (cPair (cComp hcis hq1) (cComp hsub hq1))
          (cPair (cComp hsep hq1) (cComp hnV hq1)))
        (cPair (cPair (cComp hr hq1) (cComp htMask hq1))
          (cPair hq2 (cComp hpad hq1)))))
  have hMap := cMap hFilt
    (cComp computableInPolyTime_nablaTok
      (cPair (cPair (cComp hsep hq1) (cComp hnV hq1)) (cPair (cComp hr hq1) hq2)))
  exact cComp computableInPolyTime_tokBigOr hMap

private theorem computableInPolyTime_isBadAtomicALCQ :
    ComputableInPolyTime
      (fun p : (List (List ConceptToken) × List ℕ) × (ℕ × ℕ) =>
        isBadAtomicALCQ p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encSub (encList encUnary)) (encPair encUnary encNat))
      encBool := by
  refine cEq ?_ fun p => isBadAtomicALCQ_eq p.1.1 p.1.2 p.2.1 p.2.2
  let encIn := encPair (encPair encSub (encList encUnary)) (encPair encUnary encNat)
  let encQ := encPair encIn encUnary
  have hsub := cFst (cFst (cId encIn))
  have hrT := cSnd (cFst (cId encIn))
  have hm := cFst (cSnd (cId encIn))
  have hA := cSnd (cSnd (cId encIn))
  have haTok := cComp computableInPolyTime_tokAtom hA
  have hCont := cContains hsub haTok
  have haIdx := cIdxOf hsub haTok
  have hq1 := cFst (cId encQ)
  have hq2 := cSnd (cId encQ)
  have hBitM := cTestBit (cComp hm hq1) hq2
  have hBitA := cTestBit (cGetD 0 (cComp hrT hq1) hq2) (cComp haIdx hq1)
  have hAnyPos := cAny (cRange (cLength hrT)) (ComputableInPolyTime.bool_and' hBitM hBitA)
  have hAnyNeg := cAny (cRange (cLength hrT))
    (ComputableInPolyTime.bool_and' hBitM (cComp ComputableInPolyTime.bool_not hBitA))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hCont hAnyPos) hAnyNeg

private theorem computableInPolyTime_buildAtomicSepALCQ :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken) × List ℕ) × List (List ConceptToken)) × (ℕ × ℕ) =>
        buildAtomicSepALCQ p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encSub (encList encUnary)) encSub) (encPair encUnary encNat))
      encSub := by
  refine cEq ?_ fun p => buildAtomicSepALCQ_eq p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2
  let encIn := encPair (encPair (encPair encSub (encList encUnary)) encSub)
    (encPair encUnary encNat)
  let encQ := encPair encIn encUnary
  have hsub := cFst (cFst (cFst (cId encIn)))
  have hrT := cSnd (cFst (cFst (cId encIn)))
  have hsep := cSnd (cFst (cId encIn))
  have hm := cFst (cSnd (cId encIn))
  have hA := cSnd (cSnd (cId encIn))
  have haTok := cComp computableInPolyTime_tokAtom hA
  have haIdx := cIdxOf hsub haTok
  have hq1 := cFst (cId encQ)
  have hq2 := cSnd (cId encQ)
  have hcur := cGetD tokTop (cComp hsep hq1) hq2
  have haTok' := cComp haTok hq1
  have hsepT := ComputableInPolyTime.ite'
    (cTestBit (cGetD 0 (cComp hrT hq1) hq2) (cComp haIdx hq1))
    haTok' (cComp computableInPolyTime_tokNeg haTok')
  exact cMap (cRange (cLength hrT))
    (ComputableInPolyTime.ite' (cTestBit (cComp hm hq1) hq2)
      (cComp computableInPolyTime_tokAnd (cPair hsepT hcur)) hcur)

private theorem computableInPolyTime_isBadExALCQ :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken × List ConceptToken) × List (List ConceptToken)) ×
          (List (List ConceptToken) × List ℕ)) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) =>
        isBadExALCQ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encCis encSub) (encPair encSub (encList encUnary)))
        (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encNat)))
      encBool := by
  refine cEq ?_ fun p =>
    isBadExALCQ_eq p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2
  let encIn := encPair (encPair (encPair encCis encSub) (encPair encSub (encList encUnary)))
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encNat))
  let encQ := encPair encIn encUnary
  let encR := encPair encQ encUnary
  have hcis := cFst (cFst (cFst (cId encIn)))
  have hsub := cSnd (cFst (cFst (cId encIn)))
  have hsep := cFst (cSnd (cFst (cId encIn)))
  have hrT := cSnd (cSnd (cFst (cId encIn)))
  have hnV := cFst (cFst (cSnd (cId encIn)))
  have hnSV := cFst (cSnd (cFst (cSnd (cId encIn))))
  have hpad := cSnd (cSnd (cFst (cSnd (cId encIn))))
  have hm := cFst (cSnd (cSnd (cId encIn)))
  have hr := cSnd (cSnd (cSnd (cId encIn)))
  have hq1 := cFst (cId encQ)
  have hq2 := cSnd (cId encQ)
  have hr1 := cFst (cId encR)
  have hr11 := cFst hr1
  have hr12 := cSnd hr1
  have hr2 := cSnd (cId encR)
  have hAny := cAny (cRange (cLength hrT)) (cTestBit (cComp hm hq1) hq2)
  have hInner := cAll (cRange (cLength (cComp hrT hq1)))
    (ComputableInPolyTime.ite'
      (cTestBit (cComp hm hr11) hr2)
      (cComp computableInPolyTime_satNabla
        (cPair
          (cPair (cPair (cComp hcis hr11) (cComp hsub hr11))
            (cPair (cComp hsep hr11) (cComp hnV hr11)))
          (cPair (cPair (cComp hr hr11) (cGetD 0 (cComp hrT hr11) hr2))
            (cPair hr12 (cComp hpad hr11)))))
      (cConst _ encBool true))
  have hAllB := cAll (cRange hnSV) (cComp ComputableInPolyTime.bool_not hInner)
  exact ComputableInPolyTime.bool_and' hAny hAllB

private theorem computableInPolyTime_firstMemberIdx :
    ComputableInPolyTime (fun p : ℕ × ℕ => firstMemberIdx p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  refine cEq ?_ fun p => firstMemberIdx_eq p.1 p.2
  let encIn := encPair encUnary encUnary
  let encQ := encPair encIn encUnary
  have hFilt := cFilter (cRange (cFst (cId encIn)))
    (cTestBit (cSnd (cFst (cId encQ))) (cSnd (cId encQ)))
  exact cHeadD 0 hFilt

private theorem computableInPolyTime_buildExSepALCQ :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken × List ConceptToken) × List (List ConceptToken)) ×
          (List (List ConceptToken) × List ℕ)) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) =>
        buildExSepALCQ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encCis encSub) (encPair encSub (encList encUnary)))
        (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encNat)))
      encSub := by
  let encIn := encPair (encPair (encPair encCis encSub) (encPair encSub (encList encUnary)))
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encNat))
  let encQ := encPair encIn encUnary
  have hcis := cFst (cFst (cFst (cId encIn)))
  have hsub := cSnd (cFst (cFst (cId encIn)))
  have hsep := cFst (cSnd (cFst (cId encIn)))
  have hrT := cSnd (cSnd (cFst (cId encIn)))
  have hnV := cFst (cFst (cSnd (cId encIn)))
  have hnSV := cFst (cSnd (cFst (cSnd (cId encIn))))
  have hpad := cSnd (cSnd (cFst (cSnd (cId encIn))))
  have hm := cFst (cSnd (cSnd (cId encIn)))
  have hr := cSnd (cSnd (cSnd (cId encIn)))
  have hK := cLength hrT
  have hj0 := cComp computableInPolyTime_firstMemberIdx (cPair hK hm)
  have hq1 := cFst (cId encQ)
  have hq2 := cSnd (cId encQ)
  have hDeltas := cMap (cRange hK)
    (ComputableInPolyTime.ite'
      (cTestBit (cComp hm hq1) hq2)
      (cComp computableInPolyTime_deltaTok
        (cPair
          (cPair (cPair (cComp hcis hq1) (cComp hsub hq1))
            (cPair (cComp hsep hq1) (cPair (cComp hnV hq1) (cComp hnSV hq1))))
          (cPair (cPair (cComp hr hq1) (cGetD 0 (cComp hrT hq1) hq2)) (cComp hpad hq1))))
      (cConst encQ encToks tokTop))
  have hFiltJ := cFilter (cRange hK)
    (ComputableInPolyTime.bool_and'
      (cTestBit (cComp hm hq1) hq2)
      (cComp ComputableInPolyTime.bool_not (cEqUnary hq2 (cComp hj0 hq1))))
  have hMapJ := cMap hFiltJ (cGetD tokTop (cComp hDeltas hq1) hq2)
  have hSepJ0 := cComp computableInPolyTime_tokNeg (cComp computableInPolyTime_tokBigAnd hMapJ)
  have hcur := cGetD tokTop (cComp hsep hq1) hq2
  have hsepT := ComputableInPolyTime.ite'
    (cEqUnary hq2 (cComp hj0 hq1))
    (cComp hSepJ0 hq1)
    (cGetD tokTop (cComp hDeltas hq1) hq2)
  have hRes := cMap (cRange hK)
    (ComputableInPolyTime.ite' (cTestBit (cComp hm hq1) hq2)
      (cComp computableInPolyTime_tokAnd (cPair hsepT hcur)) hcur)
  exact cEq hRes fun p => by
    rw [buildExSepALCQ_eq]; dsimp only
    rw [flatMap_ite_singleton_eq_map_filter]

private theorem computableInPolyTime_alcqMosElimOneStep :
    ComputableInPolyTime
      (fun p : ALCQMosCtx × ALCQMosState =>
        alcqMosElimOneStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
          p.1.2.2.2.2.2.2 p.2)
      (encPair encALCQMosCtx encALCQMosState) encALCQMosState := by
  refine cEq ?_ fun p =>
    alcqMosElimOneStep_eq p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
      p.1.2.2.2.2.2.2 p.2
  let P := ALCQMosCtx × ALCQMosState
  let encP : P ↪ List Bool := encPair encALCQMosCtx encALCQMosState
  let encPU := encPair encP encUnary
  let encPUN := encPair encPU encNat
  let encPN := encPair encP encNat
  let encPT := encPair encP encToks
  have hctx := cFst (cId encP)
  have hst := cSnd (cId encP)
  have hraw := cFst hctx
  have hsub := cFst (cSnd hctx)
  have hrT := cFst (cSnd (cSnd hctx))
  have hnMos := cFst (cSnd (cSnd (cSnd hctx)))
  have hnV := cFst (cSnd (cSnd (cSnd (cSnd hctx))))
  have hnSV := cFst (cSnd (cSnd (cSnd (cSnd (cSnd hctx)))))
  have hpad := cSnd (cSnd (cSnd (cSnd (cSnd (cSnd hctx)))))
  have helim := cFst hst
  have hsep := cSnd hst
  have hcis := cFst hraw
  have hsigC := cFst (cSnd (cSnd hraw))
  have hsigR := cSnd (cSnd (cSnd hraw))
  have hpu1 := cFst (cId encPU)
  have hpu2 := cSnd (cId encPU)
  have hpun11 := cFst (cFst (cId encPUN))
  have hpun12 := cSnd (cFst (cId encPUN))
  have hpun2 := cSnd (cId encPUN)
  have hNotElim := cComp ComputableInPolyTime.bool_not (cContains (cComp helim hpu1) hpu2)
  -- Atomic candidates
  have hBadAtAny := cAny (cComp hsigC hpu1)
    (cComp computableInPolyTime_isBadAtomicALCQ
      (cPair (cPair (cComp hsub hpun11) (cComp hrT hpun11)) (cPair hpun12 hpun2)))
  have hCandAt := cFilter (cRange hnMos) (ComputableInPolyTime.bool_and' hNotElim hBadAtAny)
  have hCondAt := cComp ComputableInPolyTime.bool_not
    (cComp (ComputableInPolyTime.listIsEmpty' encUnary) hCandAt)
  have hmAt := cHeadD 0 hCandAt
  have hFiltA := cFilter hsigC
    (cComp computableInPolyTime_isBadAtomicALCQ
      (cPair (cPair (cComp hsub (cFst (cId encPN))) (cComp hrT (cFst (cId encPN))))
        (cPair (cComp hmAt (cFst (cId encPN))) (cSnd (cId encPN)))))
  have hA := cHeadD 0 hFiltA
  have hNextAt := cComp computableInPolyTime_buildAtomicSepALCQ
    (cPair (cPair (cPair hsub hrT) hsep) (cPair hmAt hA))
  have hGuardAt := cAll hNextAt
    (ComputableInPolyTime.unary_le' (cLength (cSnd (cId encPT)))
      (cComp hpad (cFst (cId encPT))))
  have hThenAt := ComputableInPolyTime.ite' hGuardAt (cPair (cCons hmAt helim) hNextAt) hst
  -- Existential candidates
  have hBadExAny := cAny (cComp hsigR hpu1)
    (cComp computableInPolyTime_isBadExALCQ
      (cPair
        (cPair (cPair (cComp hcis hpun11) (cComp hsub hpun11))
          (cPair (cComp hsep hpun11) (cComp hrT hpun11)))
        (cPair (cPair (cComp hnV hpun11) (cPair (cComp hnSV hpun11) (cComp hpad hpun11)))
          (cPair hpun12 hpun2))))
  have hCandEx := cFilter (cRange hnMos) (ComputableInPolyTime.bool_and' hNotElim hBadExAny)
  have hCondEx := cComp ComputableInPolyTime.bool_not
    (cComp (ComputableInPolyTime.listIsEmpty' encUnary) hCandEx)
  have hmEx := cHeadD 0 hCandEx
  have hpn1 := cFst (cId encPN)
  have hpn2 := cSnd (cId encPN)
  have hFiltR := cFilter hsigR
    (cComp computableInPolyTime_isBadExALCQ
      (cPair
        (cPair (cPair (cComp hcis hpn1) (cComp hsub hpn1))
          (cPair (cComp hsep hpn1) (cComp hrT hpn1)))
        (cPair (cPair (cComp hnV hpn1) (cPair (cComp hnSV hpn1) (cComp hpad hpn1)))
          (cPair (cComp hmEx hpn1) hpn2))))
  have hr := cHeadD 0 hFiltR
  have hNextEx := cComp computableInPolyTime_buildExSepALCQ
    (cPair (cPair (cPair hcis hsub) (cPair hsep hrT))
      (cPair (cPair hnV (cPair hnSV hpad)) (cPair hmEx hr)))
  have hGuardEx := cAll hNextEx
    (ComputableInPolyTime.unary_le' (cLength (cSnd (cId encPT)))
      (cComp hpad (cFst (cId encPT))))
  have hThenEx := ComputableInPolyTime.ite' hGuardEx (cPair (cCons hmEx helim) hNextEx) hst
  exact ComputableInPolyTime.ite' hCondAt hThenAt (ComputableInPolyTime.ite' hCondEx hThenEx hst)

/-! ### Token-Length Invariant and PolyTime Certificates for `alcqInterpolantTokPad` and `νALCQ` -/

private theorem tokPred_foldl_tokAnd {P : ConceptToken → Prop} (h3 : P (3, 0, 0))
    {acc : List ConceptToken} {cs : List (List ConceptToken)}
    (hacc : ∀ t ∈ acc, P t) (hcs : ∀ c ∈ cs, ∀ t ∈ c, P t) :
    ∀ t ∈ cs.foldl tokAnd acc, P t := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    simp only [List.foldl_cons]
    refine ih (fun t ht => ?_) (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    rw [tokAnd_eq, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h1 | h2
    · exact h3
    · exact hacc t h1
    · exact hcs c List.mem_cons_self t h2

private theorem tokPred_foldl_tokOr {P : ConceptToken → Prop}
    (h2 : P (2, 0, 0)) (h3 : P (3, 0, 0))
    {acc : List ConceptToken} {cs : List (List ConceptToken)}
    (hacc : ∀ t ∈ acc, P t) (hcs : ∀ c ∈ cs, ∀ t ∈ c, P t) :
    ∀ t ∈ cs.foldl tokOr acc, P t := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    simp only [List.foldl_cons]
    refine ih (fun t ht => ?_) (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    rw [tokOr_eq, tokNeg_eq, tokAnd_eq, tokNeg_eq, tokNeg_eq] at ht
    simp only [List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | rfl | (rfl | h1) | (rfl | h2')
    · exact h2
    · exact h3
    · exact h2
    · exact hacc t h1
    · exact h2
    · exact hcs c List.mem_cons_self t h2'

private theorem tokPred_tokBigAnd {P : ConceptToken → Prop}
    (h0 : P (0, 0, 0)) (h3 : P (3, 0, 0)) {cs : List (List ConceptToken)}
    (hcs : ∀ c ∈ cs, ∀ t ∈ c, P t) : ∀ t ∈ tokBigAnd cs, P t := by
  rw [tokBigAnd_eq]
  refine tokPred_foldl_tokAnd h3 (fun t ht => ?_) hcs
  rw [tokTop_eq] at ht; simp only [List.mem_singleton] at ht; exact ht ▸ h0

private theorem tokPred_tokBigOr {P : ConceptToken → Prop}
    (h0 : P (0, 0, 0)) (h2 : P (2, 0, 0)) (h3 : P (3, 0, 0)) {cs : List (List ConceptToken)}
    (hcs : ∀ c ∈ cs, ∀ t ∈ c, P t) : ∀ t ∈ tokBigOr cs, P t := by
  rw [tokBigOr_eq]
  refine tokPred_foldl_tokOr h2 h3 (fun t ht => ?_) hcs
  rw [tokNeg_eq, tokTop_eq] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact h2
  · exact h0

private theorem tokPred_getD {P : ConceptToken → Prop} (h0 : P (0, 0, 0))
    {sepList : List (List ConceptToken)} (hsep : ∀ c ∈ sepList, ∀ t ∈ c, P t) (j : ℕ) :
    ∀ t ∈ sepList.getD j tokTop, P t := by
  by_cases hj : j < sepList.length
  · have hget : sepList.getD j tokTop = sepList[j] := by simp [List.getD, hj]
    rw [hget]
    exact hsep _ (List.getElem_mem hj)
  · have hget : sepList.getD j tokTop = tokTop := by simp [List.getD, hj]
    rw [hget, tokTop_eq]
    intro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ h0

private theorem tokPred_vPlusAtomTok {P : ConceptToken → Prop}
    (h0 : P (0, 0, 0)) (h2 : P (2, 0, 0)) (h3 : P (3, 0, 0))
    {sepList : List (List ConceptToken)} (hsep : ∀ c ∈ sepList, ∀ t ∈ c, P t) (p : ℕ) :
    ∀ t ∈ vPlusAtomTok sepList p, P t := by
  rw [vPlusAtomTok_eq]
  refine tokPred_tokBigAnd h0 h3 fun c hc => ?_
  rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
  split_ifs
  · exact tokPred_getD h0 hsep j
  · intro t ht; rw [tokNeg_eq, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact h2
    · exact tokPred_getD h0 hsep j t ht'

private theorem tokPred_nablaTok {P : ConceptToken → Prop}
    (h0 : P (0, 0, 0)) (h2 : P (2, 0, 0)) (h3 : P (3, 0, 0)) {r : ℕ} (hr : P (4, 1, r))
    {sepList : List (List ConceptToken)} (hsep : ∀ c ∈ sepList, ∀ t ∈ c, P t) (nV bMask : ℕ) :
    ∀ t ∈ nablaTok sepList nV r bMask, P t := by
  rw [nablaTok_eq, tokAnd_eq]
  intro t ht
  simp only [List.mem_cons, List.mem_append] at ht
  rcases ht with rfl | h1 | h2'
  · exact h3
  · refine tokPred_tokBigAnd h0 h3 (fun c hc => ?_) t h1
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨p, _, hp⟩
    split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp
      intro x hx; rw [tokExists_eq, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hr
      · exact tokPred_vPlusAtomTok h0 h2 h3 hsep p x hx'
    · cases hp
  · rw [tokForall_eq, tokNeg_eq, tokExists_eq, tokNeg_eq] at h2'
    simp only [List.mem_cons] at h2'
    rcases h2' with rfl | rfl | rfl | hdisj
    · exact h2
    · exact hr
    · exact h2
    · refine tokPred_tokBigOr h0 h2 h3 (fun c hc => ?_) t hdisj
      rw [List.mem_flatMap] at hc
      rcases hc with ⟨p, _, hp⟩
      split_ifs at hp
      · simp only [List.mem_singleton] at hp; subst hp
        exact tokPred_vPlusAtomTok h0 h2 h3 hsep p
      · cases hp

private theorem headD_filter_mem_or_zero (l : List ℕ) (f : ℕ → Bool) :
    (l.filter f).headD 0 ∈ l ∨ (l.filter f).headD 0 = 0 := by
  cases h : l.filter f with
  | nil => exact Or.inr rfl
  | cons a as =>
    left
    have ha : a ∈ l.filter f := h ▸ List.mem_cons_self
    exact (List.mem_filter.mp ha).1

private theorem encToken_atom_le_raw (raw : RawALCQ) {A : ℕ} (hA : A ∈ raw.2.2.1 ∨ A = 0) :
    (encToken (1, A, 0)).length ≤ 2 * (encRawALCQ raw).length + 20 := by
  have h1 : (encNat A).length ≤ (encRawALCQ raw).length := by
    rcases hA with hmem | rfl
    · have ha := mem_encList_length_le' encNat hmem
      have hraw : (encRawALCQ raw).length =
          2 * (encList (encPair (encList encToken) (encList encToken)) raw.1).length + 1 +
            (2 * (2 * (encList encToken raw.2.1.1).length + 1 +
              (encList encToken raw.2.1.2).length) + 1 +
              (2 * (encList encNat raw.2.2.1).length + 1 +
                (encList encNat raw.2.2.2).length)) := by
        rw [length_encRawALCQ]
      omega
    · rw [length_encNat_eq_size, Nat.size_zero]; exact Nat.zero_le _
  have hlen1 : (encNat 1).length ≤ 4 := by simp only [length_encNat_eq_size]; decide
  have hlen0 : (encNat 0).length = 0 := by simp only [length_encNat_eq_size]; decide
  have htok : (encToken (1, A, 0)).length =
      2 * (encNat 1).length + 1 + (2 * (encNat A).length + 1 + (encNat 0).length) := by
    simp only [length_encToken]
  omega

private theorem encToken_exists_le_raw (raw : RawALCQ) {r : ℕ} (hr : r ∈ raw.2.2.2 ∨ r = 0) :
    (encToken (4, 1, r)).length ≤ 2 * (encRawALCQ raw).length + 20 := by
  have h1 : (encNat r).length ≤ (encRawALCQ raw).length := by
    rcases hr with hmem | rfl
    · have ha := mem_encList_length_le' encNat hmem
      have hraw : (encRawALCQ raw).length =
          2 * (encList (encPair (encList encToken) (encList encToken)) raw.1).length + 1 +
            (2 * (2 * (encList encToken raw.2.1.1).length + 1 +
              (encList encToken raw.2.1.2).length) + 1 +
              (2 * (encList encNat raw.2.2.1).length + 1 +
                (encList encNat raw.2.2.2).length)) := by
        rw [length_encRawALCQ]
      omega
    · rw [length_encNat_eq_size, Nat.size_zero]; exact Nat.zero_le _
  have hlen4 : (encNat 4).length ≤ 4 := by simp only [length_encNat_eq_size]; decide
  have hlen1 : (encNat 1).length ≤ 4 := by simp only [length_encNat_eq_size]; decide
  have htok : (encToken (4, 1, r)).length =
      2 * (encNat 4).length + 1 + (2 * (encNat 1).length + 1 + (encNat r).length) := by
    simp only [length_encToken]
  omega

private theorem alcqMosElimOneStep_iter_size_inv (raw : RawALCQ) (sub : List (List ConceptToken))
    (rTypes : List ℕ) (nMos nV nSV pad : ℕ) (i : ℕ) :
    let st := (alcqMosElimOneStep raw sub rTypes nMos nV nSV pad)^[i]
      ([], (List.range rTypes.length).map fun _ => tokTop)
    st.1.length ≤ i ∧ (∀ m ∈ st.1, m < nMos) ∧ st.2.length = rTypes.length ∧
      ∀ c ∈ st.2, c.length ≤ pad + 1 ∧
        ∀ t ∈ c, (encToken t).length ≤ 2 * (encRawALCQ raw).length + 20 := by
  let P : ConceptToken → Prop := fun t => (encToken t).length ≤ 2 * (encRawALCQ raw).length + 20
  have h0 : P (0, 0, 0) := by have := length_encToken_const_le.1; dsimp only [P]; omega
  have h2 : P (2, 0, 0) := by have := length_encToken_const_le.2.1; dsimp only [P]; omega
  have h3 : P (3, 0, 0) := by have := length_encToken_const_le.2.2; dsimp only [P]; omega
  induction i with
  | zero =>
    refine ⟨le_rfl, (fun _ h => by cases h), by simp, fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
    refine ⟨by simp [tokTop_eq], fun t ht => ?_⟩
    rw [tokTop_eq] at ht; simp only [List.mem_singleton] at ht; exact ht ▸ h0
  | succ k ih =>
    rcases ih with ⟨hLen1, hLt1, hLen2, hSep⟩
    rw [Function.iterate_succ_apply']
    set st := (alcqMosElimOneStep raw sub rTypes nMos nV nSV pad)^[k]
      ([], (List.range rTypes.length).map fun _ => tokTop)
    rw [alcqMosElimOneStep_eq]
    dsimp only
    split_ifs with hAt hGuardAt hEx hGuardEx
    · have hmLt : ((List.range nMos).filter fun mMask =>
          !st.1.contains mMask && raw.2.2.1.any fun A =>
            isBadAtomicALCQ sub rTypes mMask A).headD 0 < nMos := by
        cases h : (List.range nMos).filter fun mMask =>
            !st.1.contains mMask && raw.2.2.1.any fun A =>
              isBadAtomicALCQ sub rTypes mMask A with
        | nil => rw [h] at hAt; simp at hAt
        | cons a as =>
          have ha : a ∈ (List.range nMos).filter _ := h ▸ List.mem_cons_self
          exact List.mem_range.mp (List.mem_filter.mp ha).1
      set mMask := ((List.range nMos).filter fun mMask =>
        !st.1.contains mMask && raw.2.2.1.any fun A =>
          isBadAtomicALCQ sub rTypes mMask A).headD 0
      set A := (raw.2.2.1.filter fun A => isBadAtomicALCQ sub rTypes mMask A).headD 0
      have hPA : P (1, A, 0) := encToken_atom_le_raw raw (headD_filter_mem_or_zero _ _)
      refine ⟨by simp; omega, fun x hx => ?_, by rw [buildAtomicSepALCQ_eq]; simp, fun c hc => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmLt
        · exact hLt1 x hx'
      · have hclen : c.length ≤ pad := of_decide_eq_true (List.all_eq_true.mp hGuardAt c hc)
        refine ⟨by omega, fun t ht => ?_⟩
        rw [buildAtomicSepALCQ_eq] at hc
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        dsimp only at ht
        split_ifs at ht
        · rw [tokAnd_eq, tokAtom_eq] at ht
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | ht'
          · exact h3
          · exact hPA
          · exact tokPred_getD h0 (fun x hx => (hSep x hx).2) j t ht'
        · rw [tokAnd_eq, tokNeg_eq, tokAtom_eq] at ht
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | (rfl | rfl) | ht'
          · exact h3
          · exact h2
          · exact hPA
          · exact tokPred_getD h0 (fun x hx => (hSep x hx).2) j t ht'
        · exact tokPred_getD h0 (fun x hx => (hSep x hx).2) j t ht
    · exact ⟨by omega, hLt1, hLen2, hSep⟩
    · have hmLt : ((List.range nMos).filter fun mMask =>
          !st.1.contains mMask && raw.2.2.2.any fun r =>
            isBadExALCQ raw.1 sub st.2 rTypes nV nSV pad mMask r).headD 0 < nMos := by
        cases h : (List.range nMos).filter fun mMask =>
            !st.1.contains mMask && raw.2.2.2.any fun r =>
              isBadExALCQ raw.1 sub st.2 rTypes nV nSV pad mMask r with
        | nil => rw [h] at hEx; simp at hEx
        | cons a as =>
          have ha : a ∈ (List.range nMos).filter _ := h ▸ List.mem_cons_self
          exact List.mem_range.mp (List.mem_filter.mp ha).1
      set mMask := ((List.range nMos).filter fun mMask =>
        !st.1.contains mMask && raw.2.2.2.any fun r =>
          isBadExALCQ raw.1 sub st.2 rTypes nV nSV pad mMask r).headD 0
      set r := (raw.2.2.2.filter fun r =>
        isBadExALCQ raw.1 sub st.2 rTypes nV nSV pad mMask r).headD 0
      have hPr : P (4, 1, r) := encToken_exists_le_raw raw (headD_filter_mem_or_zero _ _)
      have hDeltaP : ∀ tMask, ∀ t ∈ deltaTok raw.1 sub st.2 nV nSV r tMask pad, P t := by
        intro tMask
        rw [deltaTok_eq]
        refine tokPred_tokBigOr h0 h2 h3 fun c hc => ?_
        rw [List.mem_flatMap] at hc
        rcases hc with ⟨bMask, _, hb⟩
        split_ifs at hb
        · simp only [List.mem_singleton] at hb; subst hb
          exact tokPred_nablaTok h0 h2 h3 hPr (fun x hx => (hSep x hx).2) nV bMask
        · cases hb
      refine ⟨by simp; omega, fun x hx => ?_, by rw [buildExSepALCQ_eq]; simp, fun c hc => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmLt
        · exact hLt1 x hx'
      · have hclen : c.length ≤ pad := of_decide_eq_true (List.all_eq_true.mp hGuardEx c hc)
        refine ⟨by omega, fun t ht => ?_⟩
        rw [buildExSepALCQ_eq] at hc
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        set deltas := (List.range rTypes.length).map fun j =>
          if mMask.testBit j then deltaTok raw.1 sub st.2 nV nSV r (rTypes.getD j 0) pad
          else tokTop
        have hDeltasP : ∀ d ∈ deltas, ∀ x ∈ d, P x := by
          intro d hd
          rcases List.mem_map.mp hd with ⟨u, _, rfl⟩
          split_ifs
          · exact hDeltaP _
          · intro x hx; rw [tokTop_eq] at hx; simp only [List.mem_singleton] at hx; exact hx ▸ h0
        have hSepJ0P : ∀ x ∈ tokNeg (tokBigAnd ((List.range rTypes.length).flatMap fun j =>
            if mMask.testBit j && !(j == firstMemberIdx rTypes.length mMask) then
              [deltas.getD j tokTop]
            else [])), P x := by
          intro x hx; rw [tokNeg_eq, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact h2
          · refine tokPred_tokBigAnd h0 h3 (fun d hd => ?_) x hx'
            rw [List.mem_flatMap] at hd
            rcases hd with ⟨u, _, hu⟩
            split_ifs at hu
            · simp only [List.mem_singleton] at hu; subst hu
              exact tokPred_getD h0 hDeltasP u
            · cases hu
        dsimp only at ht
        split_ifs at ht
        · rw [tokAnd_eq, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | h1 | h2'
          · exact h3
          · exact hSepJ0P t h1
          · exact tokPred_getD h0 (fun x hx => (hSep x hx).2) j t h2'
        · rw [tokAnd_eq, List.mem_cons, List.mem_append] at ht
          rcases ht with rfl | h1 | h2'
          · exact h3
          · exact tokPred_getD h0 hDeltasP j t h1
          · exact tokPred_getD h0 (fun x hx => (hSep x hx).2) j t h2'
        · exact tokPred_getD h0 (fun x hx => (hSep x hx).2) j t ht
    · exact ⟨by omega, hLt1, hLen2, hSep⟩
    · exact ⟨by omega, hLt1, hLen2, hSep⟩

private theorem computableInPolyTime_alcqAssembleFinal :
    ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × List (List ConceptToken) =>
        tokBigOr ((List.range q.1.1.length).flatMap fun j =>
          if (q.1.1.getD j 0).testBit q.1.2 then [q.2.getD j tokTop] else []))
      (encPair (encPair (encList encUnary) encUnary) encSub) (encList encToken) := by
  let encIn := encPair (encPair (encList encUnary) encUnary) encSub
  let encQ := encPair encIn encUnary
  have hrT := cFst (cFst (cId encIn))
  have hc0 := cSnd (cFst (cId encIn))
  have hsep := cSnd (cId encIn)
  have hq1 := cFst (cId encQ)
  have hq2 := cSnd (cId encQ)
  have hFilt := cFilter (cRange (cLength hrT))
    (cTestBit (cGetD 0 (cComp hrT hq1) hq2) (cComp hc0 hq1))
  have hMap := cMap hFilt (cGetD tokTop (cComp hsep hq1) hq2)
  exact cEq (cComp computableInPolyTime_tokBigOr hMap) fun q => by
    dsimp only; rw [flatMap_ite_singleton_eq_map_filter]

private theorem encALCQMosState_le_of_inv (st : ALCQMosState) (L nMos K pad rawLen i : ℕ)
    (hRawLe : rawLen ≤ L) (hPadLe : pad ≤ L) (hNMosLe : nMos ≤ L) (hKLe : K ≤ L) (hi : i ≤ nMos)
    (hLen1 : st.1.length ≤ i) (hLt1 : ∀ m ∈ st.1, m < nMos) (hLen2 : st.2.length = K)
    (hSep : ∀ c ∈ st.2, c.length ≤ pad + 1 ∧ ∀ t ∈ c, (encToken t).length ≤ 2 * rawLen + 20) :
    (encALCQMosState st).length ≤ 500 * (L + 1) ^ 3 := by
  have hEnc1 : (encList encUnary st.1).length ≤ 3 * (L + 1) ^ 2 := by
    have hfor : ∀ m ∈ st.1, (encUnary m).length ≤ L := fun m hm => by
      have hlt := hLt1 m hm
      simp only [encUnary_apply, List.length_replicate]; omega
    have h1 := length_encList_of_mem_le' encUnary hfor
    have h2 : st.1.length ≤ L := hLen1.trans (hi.trans hNMosLe)
    nlinarith
  have hEnc2 : (encSub st.2).length ≤ 100 * (L + 1) ^ 3 := by
    have hfor : ∀ c ∈ st.2, (encToks c).length ≤ (L + 1) * (4 * L + 41) := fun c hc => by
      rcases hSep c hc with ⟨hclen, hctok⟩
      have h1 := length_encList_of_mem_le' encToken (B := 2 * L + 20) fun t ht =>
        (hctok t ht).trans (by omega)
      have h2 : c.length ≤ L + 1 := by omega
      calc (encToks c).length ≤ c.length * (2 * (2 * L + 20) + 1) := h1
        _ ≤ (L + 1) * (4 * L + 41) := Nat.mul_le_mul h2 (by omega)
    have h1 := length_encList_of_mem_le' encToks hfor
    have h2 : st.2.length ≤ L + 1 := by omega
    have h3 : 2 * ((L + 1) * (4 * L + 41)) + 1 ≤ 100 * (L + 1) ^ 2 := by nlinarith
    calc (encSub st.2).length
        ≤ st.2.length * (2 * ((L + 1) * (4 * L + 41)) + 1) := h1
      _ ≤ (L + 1) * (100 * (L + 1) ^ 2) := Nat.mul_le_mul h2 h3
      _ = 100 * (L + 1) ^ 3 := by ring
  simp only [encALCQMosState, length_encPair]
  have hP2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos L) (by omega)
  have hP3 : 1 ≤ (L + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos L)
  omega

/-- **Polynomial-time certificate for `alcqInterpolantTokPad`**: on `(raw, pad)` with `pad`
encoded in unary, `alcqInterpolantTokPad` runs in polynomial time. -/
theorem computableInPolyTime_alcqInterpolantTokPad :
    ComputableInPolyTime (fun p : RawALCQ × ℕ => alcqInterpolantTokPad p.1 p.2)
      (encPair encRawALCQ encUnary) (encList encToken) := by
  let P := RawALCQ × ℕ
  let encP : P ↪ List Bool := encPair encRawALCQ encUnary
  let encPU := encPair encP encUnary
  have hraw := cFst (cId encP)
  have hpad := cSnd (cId encP)
  have hinst0 : ComputableInPolyTime
      (fun p : P => (p.1.1, (p.1.2.1.1, tokNeg p.1.2.1.2))) encP encRawALCQInst :=
    cPair (cFst hraw) (cPair (cFst (cFst (cSnd hraw)))
      (cComp computableInPolyTime_tokNeg (cSnd (cFst (cSnd hraw)))))
  have hsub := cComp computableInPolyTime_subListGen hinst0
  have hrT := cComp computableInPolyTime_alcqTypeElimExec (cPair hinst0 hpad)
  have hnMos := cComp computableInPolyTime_cappedTwoPow (cPair (cLength hrT) hpad)
  have hnSV := cComp computableInPolyTime_cappedTwoPow (cPair hnMos hpad)
  have hInitSep := cMap (cRange (cLength hrT)) (cConst encPU encToks tokTop)
  have hctx := cPair hraw (cPair hsub (cPair hrT (cPair hnMos (cPair hnMos (cPair hnSV hpad)))))
  have hIter : ComputableInPolyTime
      (fun p : P =>
        let inst0 : RawALCQInst := (p.1.1, (p.1.2.1.1, tokNeg p.1.2.1.2))
        let sub := subListGen inst0
        let rTypes := alcqTypeElimExec inst0 p.2
        let nMos := cappedTwoPow rTypes.length p.2
        let nSubsetsV := cappedTwoPow nMos p.2
        let initSep := (List.range rTypes.length).map fun _ => tokTop
        (alcqMosElimOneStep p.1 sub rTypes nMos nMos nSubsetsV p.2)^[nMos] ([], initSep))
      encP encALCQMosState := by
    refine ComputableInPolyTime.iterateWith
      (encIn := encP) (encPar := encALCQMosCtx) (encState := encALCQMosState)
      (par := fun p : P =>
        let inst0 : RawALCQInst := (p.1.1, (p.1.2.1.1, tokNeg p.1.2.1.2))
        let sub := subListGen inst0
        let rTypes := alcqTypeElimExec inst0 p.2
        let nMos := cappedTwoPow rTypes.length p.2
        let nSubsetsV := cappedTwoPow nMos p.2
        (p.1, (sub, (rTypes, (nMos, (nMos, (nSubsetsV, p.2)))))))
      (count := fun p : P =>
        cappedTwoPow (alcqTypeElimExec (p.1.1, (p.1.2.1.1, tokNeg p.1.2.1.2)) p.2).length p.2)
      (init := fun p : P =>
        (([] : List ℕ),
          (List.range (alcqTypeElimExec (p.1.1, (p.1.2.1.1, tokNeg p.1.2.1.2)) p.2).length).map
            fun _ => tokTop))
      (step := fun ctx st =>
        alcqMosElimOneStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2.1
          ctx.2.2.2.2.2.2 st)
      hctx hnMos (cPair (cConst encP (encList encUnary) []) hInitSep)
      computableInPolyTime_alcqMosElimOneStep
      (bound := fun p => 500 * ((encP p).length + 1) ^ 3)
      (PolyBounded.of_forall_le 500 3 fun _ => le_rfl)
      (fun p i hi => ?_)
    have hLdef : (encP p).length = 2 * (encRawALCQ p.1).length + 1 + p.2 := by
      have h0 : (encP p).length = (encPair encRawALCQ encUnary p).length := rfl
      rw [h0, length_encPair, encUnary_apply, List.length_replicate]
    have hRawLe : (encRawALCQ p.1).length ≤ (encP p).length := by omega
    have hPadLe : p.2 ≤ (encP p).length := by omega
    let inst0 : RawALCQInst := (p.1.1, (p.1.2.1.1, tokNeg p.1.2.1.2))
    let rTypes := alcqTypeElimExec inst0 p.2
    let nMos := cappedTwoPow rTypes.length p.2
    have hNMosLe : nMos ≤ (encP p).length := (cappedTwoPow_le _ _).trans hPadLe
    have hKLe : rTypes.length ≤ (encP p).length :=
      (length_alcqTypeElimExec_le inst0 p.2).trans ((cappedTwoPow_le _ _).trans hPadLe)
    rcases alcqMosElimOneStep_iter_size_inv p.1 (subListGen inst0) rTypes nMos nMos
      (cappedTwoPow nMos p.2) p.2 i with ⟨hLen1, hLt1, hLen2, hSep⟩
    exact encALCQMosState_le_of_inv _ (encP p).length nMos rTypes.length p.2
      (encRawALCQ p.1).length i hRawLe hPadLe hNMosLe hKLe hi hLen1 hLt1 hLen2 hSep
  have hc0Idx := cIdxOf hsub (cFst (cFst (cSnd hraw)))
  have hRes := cComp computableInPolyTime_alcqAssembleFinal
    (cPair (cPair hrT hc0Idx) (cSnd hIter))
  exact cEq hRes fun p => alcqInterpolantTokPad_eq p.1 p.2

private theorem computableInPolyTime_νALCQ :
    ComputableInPolyTime νALCQ encRawALCQ encUnary := by
  have hinst0 : ComputableInPolyTime
      (fun raw : RawALCQ => (raw.1, (raw.2.1.1, tokNeg raw.2.1.2)))
      encRawALCQ encRawALCQInst :=
    cPair (cFst (cId encRawALCQ))
      (cPair (cFst (cFst (cSnd (cId encRawALCQ))))
        (cComp computableInPolyTime_tokNeg (cSnd (cFst (cSnd (cId encRawALCQ))))))
  have hSubLen := cLength (cComp computableInPolyTime_subListGen hinst0)
  have hEncLen : ComputableInPolyTime (fun raw : RawALCQ => (encRawALCQ raw).length)
      encRawALCQ encUnary :=
    Internal.DecoderWords.unary_degree.computableInPolyTime.comp
      (ComputableInPolyTime.of_eq (encIn := encRawALCQ) (encOut := encBits)
        (f := fun raw => encRawALCQ raw) fun _ => rfl)
  have hSum1 : ComputableInPolyTime
      (fun raw : RawALCQ =>
        (subListGen (raw.1, (raw.2.1.1, tokNeg raw.2.1.2))).length + (encRawALCQ raw).length)
      encRawALCQ encUnary :=
    computableInPolyTime_unaryAdd.comp (cPair hSubLen hEncLen)
  have hSum2 : ComputableInPolyTime
      (fun raw : RawALCQ =>
        ((subListGen (raw.1, (raw.2.1.1, tokNeg raw.2.1.2))).length +
          (encRawALCQ raw).length) + 12)
      encRawALCQ encUnary :=
    computableInPolyTime_unaryAdd.comp (cPair hSum1 (cConst encRawALCQ encUnary 12))
  exact cEq hSum2 νALCQ_eq

/-! ### Theorem 8 (`thm:constructionALCQ`) -/

private theorem tower4_absorb (c C₀ a : ℕ) :
    c * (2 ^ (2 ^ (2 ^ (2 ^ (3202 * (a + 1) + 12 + C₀)))) + 1) ≤
      2 ^ (2 ^ (2 ^ (2 ^ ((c + C₀ + 3220) * (a + 1))))) := by
  set E := 3202 * (a + 1) + 12 + C₀
  have h1 : 1 ≤ 2 ^ (2 ^ (2 ^ (2 ^ E))) := Nat.one_le_two_pow
  have h2 : c * (2 ^ (2 ^ (2 ^ (2 ^ E))) + 1) ≤ 2 ^ c * (2 * 2 ^ (2 ^ (2 ^ (2 ^ E)))) :=
    Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (by omega)
  have h3 : 2 ^ c * (2 * 2 ^ (2 ^ (2 ^ (2 ^ E)))) = 2 ^ (c + 1 + 2 ^ (2 ^ (2 ^ E))) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have h4 : c + 1 + 2 ^ (2 ^ (2 ^ E)) ≤ 2 ^ (2 ^ (2 ^ (E + c + 4))) := by
    have hc : c + 1 ≤ 2 ^ (2 ^ (2 ^ (E + c + 3))) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans
        (((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self)).trans
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))))
    have hE : 2 ^ (2 ^ (2 ^ E)) ≤ 2 ^ (2 ^ (2 ^ (E + c + 3))) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsum : c + 1 + 2 ^ (2 ^ (2 ^ E)) ≤ 2 ^ (2 ^ (2 ^ (E + c + 3)) + 1) := by
      rw [Nat.pow_succ]; omega
    have hexp : 2 ^ (2 ^ (E + c + 3)) + 1 ≤ 2 ^ (2 ^ (E + c + 4)) := by
      have hpos : 1 ≤ 2 ^ (2 ^ (E + c + 3)) := Nat.one_le_two_pow
      have hstep : 2 ^ (2 ^ (E + c + 3)) + 2 ^ (2 ^ (E + c + 3)) =
          2 ^ (2 ^ (E + c + 3) + 1) := by rw [Nat.pow_succ]; omega
      have htop : 2 ^ (E + c + 3) + 1 ≤ 2 ^ (E + c + 4) := by
        have hpos' : 1 ≤ 2 ^ (E + c + 3) := Nat.one_le_two_pow
        have h4eq : E + c + 4 = (E + c + 3) + 1 := by omega
        rw [h4eq, Nat.pow_succ 2 (E + c + 3)]; omega
      exact (by omega : 2 ^ (2 ^ (E + c + 3)) + 1 ≤ 2 ^ (2 ^ (E + c + 3)) + 2 ^ (2 ^ (E + c + 3)))
        |>.trans (hstep.le.trans (Nat.pow_le_pow_right (by decide) htop))
    exact hsum.trans (Nat.pow_le_pow_right (by decide) hexp)
  have h5 : E + c + 4 ≤ (c + C₀ + 3220) * (a + 1) := by
    have hmul : (c + C₀ + 3220) * (a + 1) = (c + C₀) * (a + 1) + 3220 * (a + 1) := by ring
    have hge : c + C₀ ≤ (c + C₀) * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
    dsimp only [E]; omega
  calc c * (2 ^ (2 ^ (2 ^ (2 ^ E))) + 1)
      ≤ 2 ^ c * (2 * 2 ^ (2 ^ (2 ^ (2 ^ E)))) := h2
    _ = 2 ^ (c + 1 + 2 ^ (2 ^ (2 ^ E))) := h3
    _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ (E + c + 4)))) := Nat.pow_le_pow_right (by decide) h4
    _ ≤ 2 ^ (2 ^ (2 ^ (2 ^ ((c + C₀ + 3220) * (a + 1))))) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h5)))

private theorem toOntology_eq_cis (q : ALCQQuery) : q.toOntology = ⟨q.cis.toFinset⟩ := by
  cases h : q.toOntology with
  | mk cis =>
    have hcis := q.toOntology_cis
    rw [h] at hcis
    exact congrArg ALCQOntology.mk hcis

private theorem νALCQ_add_enc_le (q : ALCQQuery) :
    νALCQ q.toRaw + (encRawALCQ q.toRaw).length ≤ 3202 * (q.wordSize + 1) + 12 := by
  have hInst0Eq : (q.toRaw.1, (q.toRaw.2.1.1, tokNeg q.toRaw.2.1.2)) =
      toRawInst q.cis q.C₀ q.D₀.neg := by
    simp [toRawInst_eq, ALCQQuery.toRaw_eq, tokNeg_eq, Concept.toPrefixTokens_neg]
  have hSub : (subListGen (toRawInst q.cis q.C₀ q.D₀.neg)).length ≤ 2 * (q.wordSize + 1) := by
    have h1 := length_subListGen_eq_card q.cis q.C₀ q.D₀.neg
    have h2 := card_alcqSub_le q.toOntology q.C₀ q.D₀.neg
    rw [toOntology_eq_cis q] at h2
    have h3 : q.toOntology.wordSize + q.C₀.wordSize + q.D₀.neg.wordSize = q.wordSize + 1 := by
      rw [ALCQQuery.wordSize_eq, Concept.wordSize_neg]; omega
    have h4 : (⟨q.cis.toFinset⟩ : ALCQOntology ℕ ℕ).wordSize = q.toOntology.wordSize := by
      rw [← toOntology_eq_cis q]
    omega
  have hEnc := length_encALCQQuery_le q
  rw [encALCQQuery_apply] at hEnc
  rw [νALCQ_eq, hInst0Eq]
  omega

/-- **Theorem 8 (`thm:constructionALCQ`, `main.tex:506--508`)**: For ALCQ ontologies, `ALC(Σ)`
interpolants (whenever they exist) are computed by `alcqInterpolant` in 4-exponential deterministic
multi-tape Turing machine time and space, and have syntactic size (`Concept.wordSize`) at most
3-exponential in `‖O‖ + ‖C₀‖ + ‖D₀‖`. -/
theorem thm_construction_alcq :
    ∃ C : ℕ,
      Turing.MultiTapeTM.ComputableInTimeAndSpace alcqInterpolant encALCQQuery encConcept
        (fun q => 2 ^ (2 ^ (2 ^ (2 ^ (C * (q.wordSize + 1))))))
        (fun q => 2 ^ (2 ^ (2 ^ (2 ^ (C * (q.wordSize + 1)))))) ∧
      (∀ q : ALCQQuery,
        (alcqInterpolant q).wordSize ≤ 2 ^ (2 ^ (2 ^ (C * (q.wordSize + 1))))) ∧
      (∀ q : ALCQQuery,
        (∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature E) →
          IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature (alcqInterpolant q)) := by
  obtain ⟨C₀, hOraw⟩ := exists_computableInO_pad_tower4
    computableInPolyTime_alcqInterpolantTokPad computableInPolyTime_νALCQ
  have hOq : ComputableInO alcqInterpolant encALCQQuery encConcept
      (fun q => 2 ^ (2 ^ (2 ^ (2 ^ (νALCQ q.toRaw + (encRawALCQ q.toRaw).length + C₀)))))
      (fun q => 2 ^ (2 ^ (2 ^ (2 ^ (νALCQ q.toRaw + (encRawALCQ q.toRaw).length + C₀))))) := by
    have h1 := hOraw.of_encIn_eq (encD := encALCQQuery) ALCQQuery.toRaw
      (fun q => (encALCQQuery_apply q).symm)
    exact h1.of_enc_eq (encC := encConcept) (g := alcqInterpolant) fun q => by
      rw [encConcept_apply, alcqInterpolant_toPrefixTokens]; rfl
  rcases hOq with ⟨c, hTS, _⟩
  refine ⟨c + C₀ + 3220, ?_, ?_, fun q hEx => alcqInterpolant_correct.{u} q hEx⟩
  · refine hTS.mono (fun q => ?_) (fun q => ?_)
    · have hν := νALCQ_add_enc_le q
      have hmono :
          2 ^ (2 ^ (2 ^ (2 ^ (νALCQ q.toRaw + (encRawALCQ q.toRaw).length + C₀)))) ≤
          2 ^ (2 ^ (2 ^ (2 ^ (3202 * (q.wordSize + 1) + 12 + C₀)))) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))))
      exact (Nat.mul_le_mul_left c (Nat.add_le_add_right hmono 1)).trans
        (tower4_absorb c C₀ q.wordSize)
    · have hν := νALCQ_add_enc_le q
      have hmono :
          2 ^ (2 ^ (2 ^ (2 ^ (νALCQ q.toRaw + (encRawALCQ q.toRaw).length + C₀)))) ≤
          2 ^ (2 ^ (2 ^ (2 ^ (3202 * (q.wordSize + 1) + 12 + C₀)))) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))))
      exact (Nat.mul_le_mul_left c (Nat.add_le_add_right hmono 1)).trans
        (tower4_absorb c C₀ q.wordSize)
  · intro q
    refine (alcqInterpolant_wordSize_le q).trans ?_
    refine Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) ?_))
    have hmul : 8 * (q.wordSize + 1) ≤ (c + C₀ + 3220) * (q.wordSize + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact hmul

/-- **Theorem 8 (`thm:constructionALCQ`, ALC concept inputs)**: Specialization of
`thm_construction_alcq` matching `main.tex:507` when the query concepts `C₀, D₀` are ALC concepts
under an ALCQ ontology `O`. -/
theorem thm_construction_alcq_alc :
    ∃ C : ℕ,
      Turing.MultiTapeTM.ComputableInTimeAndSpace alcqInterpolant encALCQQuery encConcept
        (fun q => 2 ^ (2 ^ (2 ^ (2 ^ (C * (q.wordSize + 1))))))
        (fun q => 2 ^ (2 ^ (2 ^ (2 ^ (C * (q.wordSize + 1)))))) ∧
      (∀ q : ALCQQuery, q.C₀.IsALC → q.D₀.IsALC →
        (alcqInterpolant q).wordSize ≤ 2 ^ (2 ^ (2 ^ (C * (q.wordSize + 1))))) ∧
      (∀ q : ALCQQuery, q.C₀.IsALC → q.D₀.IsALC →
        (∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature E) →
          IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature (alcqInterpolant q)) := by
  obtain ⟨C, hTS, hSize, hCorr⟩ := thm_construction_alcq.{u}
  exact ⟨C, hTS, fun q _ _ => hSize q, fun q _ _ hEx => hCorr q hEx⟩

/-- **Theorem 8 (`thm:constructionALCQ`, arbitrary-signature existence)**: For any finite ALCQ
ontology `O`, concepts `C₀, D₀`, and arbitrary (possibly infinite) signature `sig` in any universe
`u`, if an `ALC(sig)` interpolant exists then there exists an `ALC(sig)` interpolant `E` of
3-exponential syntactic size `E.wordSize ≤ 2 ^ (2 ^ (2 ^ (C * (‖O‖ + ‖C₀‖ + ‖D₀‖ + 1))))`. -/
theorem thm_construction_alcq_exists :
    ∃ C : ℕ, ∀ (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ) (sig : Signature ℕ ℕ),
      (∃ E : Concept ℕ ℕ, IsALCInterpolantALCQ.{u} O C₀ D₀ sig E) →
        ∃ E : Concept ℕ ℕ,
          IsALCInterpolantALCQ.{u} O C₀ D₀ sig E ∧
          E.wordSize ≤ 2 ^ (2 ^ (2 ^ (C * (O.wordSize + C₀.wordSize + D₀.wordSize + 1)))) := by
  refine ⟨8, fun O C₀ D₀ sig hEx => ?_⟩
  let q := ALCQQuery.ofOntology O C₀ D₀ sig
  have hO : q.toOntology = O := ALCQQuery.ofOntology_toOntology O C₀ D₀ sig
  have hSig : q.toSignature = restrictSigALCQ O C₀ D₀ sig :=
    ALCQQuery.ofOntology_toSignature O C₀ D₀ sig
  have hC : q.C₀ = C₀ := ALCQQuery.ofOntology_C₀ O C₀ D₀ sig
  have hD : q.D₀ = D₀ := ALCQQuery.ofOntology_D₀ O C₀ D₀ sig
  have hExQ : ∃ E : Concept ℕ ℕ,
      IsALCInterpolantALCQ.{u} q.toOntology q.C₀ q.D₀ q.toSignature E := by
    rw [hO, hC, hD, hSig]
    exact (alcq_interpolant_iff_restrictSig.{u}).mp hEx
  have hInterpQ := alcqInterpolant_correct.{u} q hExQ
  rw [hO, hC, hD, hSig] at hInterpQ
  have hInterp : IsALCInterpolantALCQ.{u} O C₀ D₀ sig (alcqInterpolant q) :=
    isALCInterpolantALCQ_of_restrictSig hInterpQ
  have hSz : (alcqInterpolant q).wordSize ≤
      2 ^ (2 ^ (2 ^ (8 * (O.wordSize + C₀.wordSize + D₀.wordSize + 1)))) := by
    refine (alcqInterpolant_wordSize_le q).trans ?_
    refine Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) ?_))
    rw [ALCQQuery.wordSize_eq, hO, hC, hD]
  exact ⟨alcqInterpolant q, hInterp, hSz⟩

end Papers.arxiv_2507_15689
