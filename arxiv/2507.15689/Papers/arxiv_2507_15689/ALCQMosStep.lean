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
import Mathlib.Tactic.Ring

/-!
# Executable ALCQ Mosaic-Elimination Steps, Prefix-Token Builders, and Tower Bounds

This module defines the prefix-token concept constructors (`tokTop`, `tokAtom`, `tokNeg`, `tokAnd`,
`tokOr`, `tokExists`, `tokForall`, `tokBigAnd`, `tokBigOr`), the exact parser `parseConcept`, the
executable ALCQ general-separator mosaic elimination step (`alcqMosElimOneStep`), the padded
interpolant constructor (`alcqInterpolantTokPad`, `νALCQ`, `alcqInterpolant`), and the
3-exponential / 4-exponential arithmetic bounds used in Theorem 8 (`thm:constructionALCQ`).

## Main definitions

* `Papers.arxiv_2507_15689.parseConcept`: left inverse of `Concept.toPrefixTokens`.
* `Papers.arxiv_2507_15689.alcqMosElimOneStep`: one length-guarded step of executable ALCQ
  general-separator mosaic elimination on prefix-token lists.
* `Papers.arxiv_2507_15689.alcqInterpolantTokPad`: padded executable ALCQ interpolant
  constructor returning prefix tokens.
* `Papers.arxiv_2507_15689.νALCQ`: linear tower-height parameter for 4-exponential padding.
* `Papers.arxiv_2507_15689.alcqInterpolant`: concrete `Concept ℕ ℕ` interpolant constructor.
-/

public section

namespace Papers.arxiv_2507_15689

universe u

open Turing.MultiTapeTM

/-! ### Prefix-Token Concept Builders and Exact Parsing -/

/-- Prefix tokens for `⊤`. -/
def tokTop : List ConceptToken := [(0, 0, 0)]

/-- Prefix tokens for atomic concept `A`. -/
def tokAtom (A : ℕ) : List ConceptToken := [(1, A, 0)]

/-- Prefix tokens for `¬c`. -/
def tokNeg (c : List ConceptToken) : List ConceptToken := (2, 0, 0) :: c

/-- Prefix tokens for `c ⊓ d`. -/
def tokAnd (c d : List ConceptToken) : List ConceptToken := (3, 0, 0) :: (c ++ d)

/-- Prefix tokens for `c ⊔ d := ¬(¬c ⊓ ¬d)`. -/
def tokOr (c d : List ConceptToken) : List ConceptToken :=
  tokNeg (tokAnd (tokNeg c) (tokNeg d))

/-- Prefix tokens for `∃r.c := (≥ 1 r.c)`. -/
def tokExists (r : ℕ) (c : List ConceptToken) : List ConceptToken := (4, 1, r) :: c

/-- Prefix tokens for `∀r.c := ¬(∃r.¬c)`. -/
def tokForall (r : ℕ) (c : List ConceptToken) : List ConceptToken :=
  tokNeg (tokExists r (tokNeg c))

/-- Left-folded conjunction of prefix-token concepts starting from `⊤`. -/
def tokBigAnd (cs : List (List ConceptToken)) : List ConceptToken :=
  cs.foldl tokAnd tokTop

/-- Left-folded disjunction of prefix-token concepts starting from `⊥ := ¬⊤`. -/
def tokBigOr (cs : List (List ConceptToken)) : List ConceptToken :=
  cs.foldl tokOr (tokNeg tokTop)

/-- Definitional unfolding of `tokTop`. -/
theorem tokTop_eq : tokTop = [(0, 0, 0)] := by rfl

/-- Definitional unfolding of `tokAtom`. -/
theorem tokAtom_eq (A : ℕ) : tokAtom A = [(1, A, 0)] := by rfl

/-- Definitional unfolding of `tokNeg`. -/
theorem tokNeg_eq (c : List ConceptToken) : tokNeg c = (2, 0, 0) :: c := by rfl

/-- Definitional unfolding of `tokAnd`. -/
theorem tokAnd_eq (c d : List ConceptToken) : tokAnd c d = (3, 0, 0) :: (c ++ d) := by rfl

/-- Definitional unfolding of `tokOr`. -/
theorem tokOr_eq (c d : List ConceptToken) :
    tokOr c d = tokNeg (tokAnd (tokNeg c) (tokNeg d)) := by rfl

/-- Definitional unfolding of `tokExists`. -/
theorem tokExists_eq (r : ℕ) (c : List ConceptToken) : tokExists r c = (4, 1, r) :: c := by rfl

/-- Definitional unfolding of `tokForall`. -/
theorem tokForall_eq (r : ℕ) (c : List ConceptToken) :
    tokForall r c = tokNeg (tokExists r (tokNeg c)) := by rfl

/-- Definitional unfolding of `tokBigAnd`. -/
theorem tokBigAnd_eq (cs : List (List ConceptToken)) :
    tokBigAnd cs = cs.foldl tokAnd tokTop := by rfl

/-- Definitional unfolding of `tokBigOr`. -/
theorem tokBigOr_eq (cs : List (List ConceptToken)) :
    tokBigOr cs = cs.foldl tokOr (tokNeg tokTop) := by rfl

/-- Left-folded conjunction of concepts matching `tokBigAnd`. -/
def foldBigAnd (cs : List (Concept ℕ ℕ)) : Concept ℕ ℕ :=
  cs.foldl Concept.and Concept.top

/-- Left-folded disjunction of concepts matching `tokBigOr`. -/
def foldBigOr (cs : List (Concept ℕ ℕ)) : Concept ℕ ℕ :=
  cs.foldl Concept.or Concept.bot

private def parseConceptStep' (st : List (Concept ℕ ℕ)) (tok : ConceptToken) :
    List (Concept ℕ ℕ) :=
  if tok.1 == 0 then .top :: st
  else if tok.1 == 1 then .atom tok.2.1 :: st
  else if tok.1 == 2 then
    match st with | c :: rest => .neg c :: rest | [] => st
  else if tok.1 == 3 then
    match st with | c :: d :: rest => .and c d :: rest | _ => st
  else if tok.1 == 4 then
    match st with | c :: rest => .atLeast tok.2.1 tok.2.2 c :: rest | [] => st
  else st

/-- Left inverse of `Concept.toPrefixTokens`. -/
def parseConcept (toks : List ConceptToken) : Concept ℕ ℕ :=
  (toks.reverse.foldl parseConceptStep' []).headD .top

private theorem foldl_parseConceptStep' (C : Concept ℕ ℕ) (st : List (Concept ℕ ℕ)) :
    C.toPrefixTokens.reverse.foldl parseConceptStep' st = C :: st := by
  induction C generalizing st with
  | top => simp [parseConceptStep']
  | atom A => simp [parseConceptStep']
  | neg C ih => simp [List.foldl_append, ih, parseConceptStep']
  | and C D ihC ihD =>
    simp [List.reverse_append, List.foldl_append, ihD, ihC, parseConceptStep']
  | atLeast n r C ih =>
    simp [List.foldl_append, ih, parseConceptStep']

/-- Parsing the prefix tokens of `C` recovers `C`. -/
theorem parseConcept_toPrefixTokens (C : Concept ℕ ℕ) :
    parseConcept C.toPrefixTokens = C := by
  rw [parseConcept, foldl_parseConceptStep']; rfl

private theorem toPrefixTokens_foldl_and (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    (cs.foldl Concept.and acc).toPrefixTokens =
      (cs.map Concept.toPrefixTokens).foldl tokAnd acc.toPrefixTokens := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, Concept.toPrefixTokens_and, tokAnd_eq]

private theorem toPrefixTokens_foldl_or (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    (cs.foldl Concept.or acc).toPrefixTokens =
      (cs.map Concept.toPrefixTokens).foldl tokOr acc.toPrefixTokens := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    congr 1
    rw [Concept.or_eq]
    simp [tokOr, tokNeg, tokAnd]

/-- Prefix tokens of `foldBigAnd` equal `tokBigAnd` of mapped tokens. -/
theorem toPrefixTokens_foldBigAnd (cs : List (Concept ℕ ℕ)) :
    (foldBigAnd cs).toPrefixTokens = tokBigAnd (cs.map Concept.toPrefixTokens) := by
  simpa [foldBigAnd, tokBigAnd, tokTop] using toPrefixTokens_foldl_and .top cs

/-- Prefix tokens of `foldBigOr` equal `tokBigOr` of mapped tokens. -/
theorem toPrefixTokens_foldBigOr (cs : List (Concept ℕ ℕ)) :
    (foldBigOr cs).toPrefixTokens = tokBigOr (cs.map Concept.toPrefixTokens) := by
  simpa [foldBigOr, tokBigOr, Concept.bot_eq, tokNeg, tokTop] using toPrefixTokens_foldl_or .bot cs

private theorem mem_eval_foldl_and (I : Interpretation.{u} ℕ ℕ) (d : I.Domain)
    (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    d ∈ (cs.foldl Concept.and acc).eval I ↔ d ∈ acc.eval I ∧ ∀ c ∈ cs, d ∈ c.eval I := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, Concept.eval_and,
      Set.mem_inter_iff]
    tauto

/-- Evaluation semantics of `foldBigAnd`. -/
theorem mem_eval_foldBigAnd (I : Interpretation.{u} ℕ ℕ) (d : I.Domain)
    (cs : List (Concept ℕ ℕ)) :
    d ∈ (foldBigAnd cs).eval I ↔ ∀ c ∈ cs, d ∈ c.eval I := by
  simpa [foldBigAnd] using mem_eval_foldl_and I d .top cs

private theorem mem_eval_foldl_or (I : Interpretation.{u} ℕ ℕ) (d : I.Domain)
    (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    d ∈ (cs.foldl Concept.or acc).eval I ↔ d ∈ acc.eval I ∨ ∃ c ∈ cs, d ∈ c.eval I := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp, ih, Concept.eval_or,
      Set.mem_union]
    tauto

/-- Evaluation semantics of `foldBigOr`. -/
theorem mem_eval_foldBigOr (I : Interpretation.{u} ℕ ℕ) (d : I.Domain)
    (cs : List (Concept ℕ ℕ)) :
    d ∈ (foldBigOr cs).eval I ↔ ∃ c ∈ cs, d ∈ c.eval I := by
  simpa [foldBigOr] using mem_eval_foldl_or I d .bot cs

private theorem isALCSig_foldl_and {sig : Signature ℕ ℕ} {acc : Concept ℕ ℕ}
    {cs : List (Concept ℕ ℕ)} (hacc : acc.IsALCSig sig) (hcs : ∀ c ∈ cs, c.IsALCSig sig) :
    (cs.foldl Concept.and acc).IsALCSig sig := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    exact ih ⟨Concept.isALC_and_iff.mpr ⟨hacc.isALC, hc.isALC⟩,
      Concept.inSignature_and_iff.mpr ⟨hacc.inSignature, hc.inSignature⟩⟩
      fun x hx => hcs x (List.mem_cons_of_mem c hx)

/-- `foldBigAnd` preserves `IsALCSig`. -/
theorem isALCSig_foldBigAnd {sig : Signature ℕ ℕ} {cs : List (Concept ℕ ℕ)}
    (hcs : ∀ c ∈ cs, c.IsALCSig sig) : (foldBigAnd cs).IsALCSig sig :=
  isALCSig_foldl_and ⟨by simp, by simp⟩ hcs

private theorem isALCSig_foldl_or {sig : Signature ℕ ℕ} {acc : Concept ℕ ℕ}
    {cs : List (Concept ℕ ℕ)} (hacc : acc.IsALCSig sig) (hcs : ∀ c ∈ cs, c.IsALCSig sig) :
    (cs.foldl Concept.or acc).IsALCSig sig := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    exact ih ⟨Concept.isALC_or_iff.mpr ⟨hacc.isALC, hc.isALC⟩,
      Concept.inSignature_or_iff.mpr ⟨hacc.inSignature, hc.inSignature⟩⟩
      fun x hx => hcs x (List.mem_cons_of_mem c hx)

/-- `foldBigOr` preserves `IsALCSig`. -/
theorem isALCSig_foldBigOr {sig : Signature ℕ ℕ} {cs : List (Concept ℕ ℕ)}
    (hcs : ∀ c ∈ cs, c.IsALCSig sig) : (foldBigOr cs).IsALCSig sig :=
  isALCSig_foldl_or ⟨Concept.isALC_bot, Concept.inSignature_bot⟩ hcs

private theorem astSize_foldl_and (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    (cs.foldl Concept.and acc).astSize = acc.astSize + (cs.map fun c => c.astSize + 1).sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Concept.astSize_and]
    omega

private theorem sum_map_add_le_mul {α : Type*} (xs : List α) (f : α → ℕ) (L c : ℕ)
    (hL : ∀ x ∈ xs, f x ≤ L) :
    (xs.map fun x => f x + c).sum ≤ xs.length * (L + c) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := hL x List.mem_cons_self
    have hxs := ih fun y hy => hL y (List.mem_cons_of_mem x hy)
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Upper bound on `astSize` of `foldBigAnd`. -/
theorem astSize_foldBigAnd_le {cs : List (Concept ℕ ℕ)} {L : ℕ}
    (hL : ∀ c ∈ cs, c.astSize ≤ L) :
    (foldBigAnd cs).astSize ≤ 1 + cs.length * (L + 1) := by
  rw [foldBigAnd, astSize_foldl_and, Concept.astSize_top]
  have h := sum_map_add_le_mul cs Concept.astSize L 1 hL
  omega

private theorem astSize_or (C D : Concept ℕ ℕ) :
    (Concept.or C D).astSize = C.astSize + D.astSize + 4 := by
  rw [Concept.or_eq]; simp; omega

private theorem astSize_foldl_or (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    (cs.foldl Concept.or acc).astSize = acc.astSize + (cs.map fun c => c.astSize + 4).sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, astSize_or]
    omega

/-- Upper bound on `astSize` of `foldBigOr`. -/
theorem astSize_foldBigOr_le {cs : List (Concept ℕ ℕ)} {L : ℕ}
    (hL : ∀ c ∈ cs, c.astSize ≤ L) :
    (foldBigOr cs).astSize ≤ 2 + cs.length * (L + 4) := by
  rw [foldBigOr, astSize_foldl_or]
  have hbot : (Concept.bot : Concept ℕ ℕ).astSize = 2 := by rw [Concept.bot_eq]; simp
  rw [hbot]
  have h := sum_map_add_le_mul cs Concept.astSize L 4 hL
  omega

private theorem wordSize_foldl_and (acc : Concept ℕ ℕ) (cs : List (Concept ℕ ℕ)) :
    (cs.foldl Concept.and acc).wordSize = acc.wordSize + (cs.map fun c => c.wordSize + 1).sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Concept.wordSize_and]
    omega

/-- Upper bound on `wordSize` of `foldBigAnd`. -/
theorem wordSize_foldBigAnd_le {cs : List (Concept ℕ ℕ)} {L : ℕ}
    (hL : ∀ c ∈ cs, c.wordSize ≤ L) :
    (foldBigAnd cs).wordSize ≤ 1 + cs.length * (L + 1) := by
  rw [foldBigAnd, wordSize_foldl_and, Concept.wordSize_top]
  have h := sum_map_add_le_mul cs Concept.wordSize L 1 hL
  omega

/-! ### Executable ALCQ General-Separator Mosaic Elimination -/

/-- Prefix-token conjunction of all subconcepts whose bit is set in `tMask`. -/
def typeConjTok (sub : List (List ConceptToken)) (tMask : ℕ) : List ConceptToken :=
  tokBigAnd ((List.range sub.length).flatMap fun i =>
    if tMask.testBit i then [sub.getD i tokTop] else [])

/-- Definitional unfolding of `typeConjTok`. -/
theorem typeConjTok_eq (sub : List (List ConceptToken)) (tMask : ℕ) :
    typeConjTok sub tMask = tokBigAnd ((List.range sub.length).flatMap fun i =>
      if tMask.testBit i then [sub.getD i tokTop] else []) := by rfl

/-- Prefix-token `V⁺`-atom for bitmask `p` over current general-separator list `sepList`. -/
def vPlusAtomTok (sepList : List (List ConceptToken)) (p : ℕ) : List ConceptToken :=
  tokBigAnd ((List.range sepList.length).map fun j =>
    if p.testBit j then sepList.getD j tokTop else tokNeg (sepList.getD j tokTop))

/-- Definitional unfolding of `vPlusAtomTok`. -/
theorem vPlusAtomTok_eq (sepList : List (List ConceptToken)) (p : ℕ) :
    vPlusAtomTok sepList p = tokBigAnd ((List.range sepList.length).map fun j =>
      if p.testBit j then sepList.getD j tokTop else tokNeg (sepList.getD j tokTop)) := by rfl

/-- Prefix-token `∇_r(B)` formula for subset bitmask `bMask < 2 ^ nVPlus` (including `bMask = 0`
for `B = ∅`). -/
def nablaTok (sepList : List (List ConceptToken)) (nVPlus r bMask : ℕ) : List ConceptToken :=
  let pos := tokBigAnd ((List.range nVPlus).flatMap fun p =>
    if bMask.testBit p then [tokExists r (vPlusAtomTok sepList p)] else [])
  let neg := tokForall r (tokBigOr ((List.range nVPlus).flatMap fun p =>
    if bMask.testBit p then [vPlusAtomTok sepList p] else []))
  tokAnd pos neg

/-- Definitional unfolding of `nablaTok`. -/
theorem nablaTok_eq (sepList : List (List ConceptToken)) (nVPlus r bMask : ℕ) :
    nablaTok sepList nVPlus r bMask =
      tokAnd
        (tokBigAnd ((List.range nVPlus).flatMap fun p =>
          if bMask.testBit p then [tokExists r (vPlusAtomTok sepList p)] else []))
        (tokForall r (tokBigOr ((List.range nVPlus).flatMap fun p =>
          if bMask.testBit p then [vPlusAtomTok sepList p] else []))) := by rfl

/-- Executable satisfiability oracle for `typeConj(tMask) ⊓ ∇_r(bMask)` under ontology `cis`. -/
def satNabla (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (nVPlus r tMask bMask pad : ℕ) : Bool :=
  alcqSatExec cis (tokAnd (typeConjTok sub tMask) (nablaTok sepList nVPlus r bMask)) pad

/-- Definitional unfolding of `satNabla`. -/
theorem satNabla_eq (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (nVPlus r tMask bMask pad : ℕ) :
    satNabla cis sub sepList nVPlus r tMask bMask pad =
      alcqSatExec cis (tokAnd (typeConjTok sub tMask) (nablaTok sepList nVPlus r bMask)) pad := by
  rfl

/-- Executable `δ_r(tMask)` disjunction over all `bMask < nSubsetsV` where
`typeConj(tMask) ⊓ ∇_r(bMask)` is satisfiable (including `bMask = 0` for `B = ∅`). -/
def deltaTok (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (nVPlus nSubsetsV r tMask pad : ℕ) :
    List ConceptToken :=
  tokBigOr ((List.range nSubsetsV).flatMap fun bMask =>
    if satNabla cis sub sepList nVPlus r tMask bMask pad then
      [nablaTok sepList nVPlus r bMask]
    else [])

/-- Definitional unfolding of `deltaTok`. -/
theorem deltaTok_eq (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (nVPlus nSubsetsV r tMask pad : ℕ) :
    deltaTok cis sub sepList nVPlus nSubsetsV r tMask pad =
      tokBigOr ((List.range nSubsetsV).flatMap fun bMask =>
        if satNabla cis sub sepList nVPlus r tMask bMask pad then
          [nablaTok sepList nVPlus r bMask]
        else []) := by rfl

/-- Check whether signature concept name `A` witnesses an atomic consistency failure in mosaic
bitmask `mMask`. -/
def isBadAtomicALCQ (sub : List (List ConceptToken)) (rTypes : List ℕ) (mMask A : ℕ) : Bool :=
  let aTok : List ConceptToken := tokAtom A
  sub.contains aTok &&
    let aIdx := sub.idxOf aTok
    ((List.range rTypes.length).any fun j => mMask.testBit j && (rTypes.getD j 0).testBit aIdx) &&
    ((List.range rTypes.length).any fun j => mMask.testBit j && !((rTypes.getD j 0).testBit aIdx))

/-- Definitional unfolding of `isBadAtomicALCQ`. -/
theorem isBadAtomicALCQ_eq (sub : List (List ConceptToken)) (rTypes : List ℕ) (mMask A : ℕ) :
    isBadAtomicALCQ sub rTypes mMask A =
      (sub.contains (tokAtom A) &&
        ((List.range rTypes.length).any fun j =>
          mMask.testBit j && (rTypes.getD j 0).testBit (sub.idxOf (tokAtom A))) &&
        ((List.range rTypes.length).any fun j =>
          mMask.testBit j && !((rTypes.getD j 0).testBit (sub.idxOf (tokAtom A))))) := by
  unfold isBadAtomicALCQ
  simp [Bool.and_assoc]

/-- Update general separator list `sepList` after eliminating mosaic `mMask` via atomic witness
`A`. -/
def buildAtomicSepALCQ (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (sepList : List (List ConceptToken)) (mMask A : ℕ) : List (List ConceptToken) :=
  let aIdx := sub.idxOf (tokAtom A)
  (List.range rTypes.length).map fun j =>
    let cur := sepList.getD j tokTop
    if mMask.testBit j then
      let sepT := if (rTypes.getD j 0).testBit aIdx then tokAtom A else tokNeg (tokAtom A)
      tokAnd sepT cur
    else cur

/-- Definitional unfolding of `buildAtomicSepALCQ`. -/
theorem buildAtomicSepALCQ_eq (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (sepList : List (List ConceptToken)) (mMask A : ℕ) :
    buildAtomicSepALCQ sub rTypes sepList mMask A =
      ((List.range rTypes.length).map fun j =>
        let cur := sepList.getD j tokTop
        if mMask.testBit j then
          let sepT :=
            if (rTypes.getD j 0).testBit (sub.idxOf (tokAtom A)) then tokAtom A
            else tokNeg (tokAtom A)
          tokAnd sepT cur
        else cur) := by rfl

/-- Check whether nonempty mosaic `mMask` has no common satisfiable `∇_r(B)` across its types. -/
def isBadExALCQ (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (rTypes : List ℕ)
    (nVPlus nSubsetsV pad mMask r : ℕ) : Bool :=
  ((List.range rTypes.length).any fun j => mMask.testBit j) &&
  (List.range nSubsetsV).all fun bMask =>
    !((List.range rTypes.length).all fun j =>
      if mMask.testBit j then
        satNabla cis sub sepList nVPlus r (rTypes.getD j 0) bMask pad
      else true)

/-- Definitional unfolding of `isBadExALCQ`. -/
theorem isBadExALCQ_eq (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (rTypes : List ℕ)
    (nVPlus nSubsetsV pad mMask r : ℕ) :
    isBadExALCQ cis sub sepList rTypes nVPlus nSubsetsV pad mMask r =
      (((List.range rTypes.length).any fun j => mMask.testBit j) &&
        (List.range nSubsetsV).all fun bMask =>
          !((List.range rTypes.length).all fun j =>
            if mMask.testBit j then
              satNabla cis sub sepList nVPlus r (rTypes.getD j 0) bMask pad
            else true)) := by rfl

/-- First type index `j < K` with `mMask.testBit j = true` (defaulting to `0`). -/
def firstMemberIdx (K mMask : ℕ) : ℕ :=
  ((List.range K).filter fun j => mMask.testBit j).headD 0

/-- Definitional unfolding of `firstMemberIdx`. -/
theorem firstMemberIdx_eq (K mMask : ℕ) :
    firstMemberIdx K mMask = ((List.range K).filter fun j => mMask.testBit j).headD 0 := by rfl

/-- Update general separator list `sepList` after eliminating mosaic `mMask` via repaired Lemma 10
at role `r`. -/
def buildExSepALCQ (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (rTypes : List ℕ)
    (nVPlus nSubsetsV pad mMask r : ℕ) : List (List ConceptToken) :=
  let j0 := firstMemberIdx rTypes.length mMask
  let deltas := (List.range rTypes.length).map fun j =>
    if mMask.testBit j then
      deltaTok cis sub sepList nVPlus nSubsetsV r (rTypes.getD j 0) pad
    else tokTop
  let sepJ0 := tokNeg (tokBigAnd ((List.range rTypes.length).flatMap fun j =>
    if mMask.testBit j && !(j == j0) then [deltas.getD j tokTop] else []))
  (List.range rTypes.length).map fun j =>
    let cur := sepList.getD j tokTop
    if mMask.testBit j then
      let sepT := if j == j0 then sepJ0 else deltas.getD j tokTop
      tokAnd sepT cur
    else cur

/-- Definitional unfolding of `buildExSepALCQ`. -/
theorem buildExSepALCQ_eq (cis : List (List ConceptToken × List ConceptToken))
    (sub sepList : List (List ConceptToken)) (rTypes : List ℕ)
    (nVPlus nSubsetsV pad mMask r : ℕ) :
    buildExSepALCQ cis sub sepList rTypes nVPlus nSubsetsV pad mMask r =
      (let j0 := firstMemberIdx rTypes.length mMask
      let deltas := (List.range rTypes.length).map fun j =>
        if mMask.testBit j then
          deltaTok cis sub sepList nVPlus nSubsetsV r (rTypes.getD j 0) pad
        else tokTop
      let sepJ0 := tokNeg (tokBigAnd ((List.range rTypes.length).flatMap fun j =>
        if mMask.testBit j && !(j == j0) then [deltas.getD j tokTop] else []))
      (List.range rTypes.length).map fun j =>
        let cur := sepList.getD j tokTop
        if mMask.testBit j then
          let sepT := if j == j0 then sepJ0 else deltas.getD j tokTop
          tokAnd sepT cur
        else cur) := by rfl

/-- One length-guarded step of executable ALCQ mosaic elimination. -/
def alcqMosElimOneStep (raw : RawALCQ) (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (nMos nVPlus nSubsetsV pad : ℕ) (st : List ℕ × List (List ConceptToken)) :
    List ℕ × List (List ConceptToken) :=
  let elim := st.1
  let sepList := st.2
  let candAtom := (List.range nMos).filter fun mMask =>
    !elim.contains mMask && raw.2.2.1.any (fun A => isBadAtomicALCQ sub rTypes mMask A)
  if !candAtom.isEmpty then
    let mMask := candAtom.headD 0
    let A := (raw.2.2.1.filter (fun A => isBadAtomicALCQ sub rTypes mMask A)).headD 0
    let nextSep := buildAtomicSepALCQ sub rTypes sepList mMask A
    if nextSep.all (fun c => decide (c.length ≤ pad)) then
      (mMask :: elim, nextSep)
    else st
  else
    let candEx := (List.range nMos).filter fun mMask =>
      !elim.contains mMask && raw.2.2.2.any
        (fun r => isBadExALCQ raw.1 sub sepList rTypes nVPlus nSubsetsV pad mMask r)
    if !candEx.isEmpty then
      let mMask := candEx.headD 0
      let r := (raw.2.2.2.filter (fun r =>
        isBadExALCQ raw.1 sub sepList rTypes nVPlus nSubsetsV pad mMask r)).headD 0
      let nextSep := buildExSepALCQ raw.1 sub sepList rTypes nVPlus nSubsetsV pad mMask r
      if nextSep.all (fun c => decide (c.length ≤ pad)) then
        (mMask :: elim, nextSep)
      else st
    else st

/-- Definitional unfolding of `alcqMosElimOneStep`. -/
theorem alcqMosElimOneStep_eq (raw : RawALCQ) (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (nMos nVPlus nSubsetsV pad : ℕ) (st : List ℕ × List (List ConceptToken)) :
    alcqMosElimOneStep raw sub rTypes nMos nVPlus nSubsetsV pad st =
      (let elim := st.1
      let sepList := st.2
      let candAtom := (List.range nMos).filter fun mMask =>
        !elim.contains mMask && raw.2.2.1.any (fun A => isBadAtomicALCQ sub rTypes mMask A)
      if !candAtom.isEmpty then
        let mMask := candAtom.headD 0
        let A := (raw.2.2.1.filter (fun A => isBadAtomicALCQ sub rTypes mMask A)).headD 0
        let nextSep := buildAtomicSepALCQ sub rTypes sepList mMask A
        if nextSep.all (fun c => decide (c.length ≤ pad)) then
          (mMask :: elim, nextSep)
        else st
      else
        let candEx := (List.range nMos).filter fun mMask =>
          !elim.contains mMask && raw.2.2.2.any
            (fun r => isBadExALCQ raw.1 sub sepList rTypes nVPlus nSubsetsV pad mMask r)
        if !candEx.isEmpty then
          let mMask := candEx.headD 0
          let r := (raw.2.2.2.filter (fun r =>
            isBadExALCQ raw.1 sub sepList rTypes nVPlus nSubsetsV pad mMask r)).headD 0
          let nextSep := buildExSepALCQ raw.1 sub sepList rTypes nVPlus nSubsetsV pad mMask r
          if nextSep.all (fun c => decide (c.length ≤ pad)) then
            (mMask :: elim, nextSep)
          else st
        else st) := by rfl

/-- Padded executable ALCQ interpolant constructor producing prefix tokens. -/
def alcqInterpolantTokPad (raw : RawALCQ) (pad : ℕ) : List ConceptToken :=
  let inst0 : RawALCQInst := (raw.1, (raw.2.1.1, tokNeg raw.2.1.2))
  let sub := subListGen inst0
  let rTypes := alcqTypeElimExec inst0 pad
  let nMos := cappedTwoPow rTypes.length pad
  let nVPlus := nMos
  let nSubsetsV := cappedTwoPow nVPlus pad
  let initSep := (List.range rTypes.length).map fun _ => tokTop
  let finalSt :=
    (alcqMosElimOneStep raw sub rTypes nMos nVPlus nSubsetsV pad)^[nMos] ([], initSep)
  let c0Idx := sub.idxOf raw.2.1.1
  tokBigOr ((List.range rTypes.length).flatMap fun j =>
    if (rTypes.getD j 0).testBit c0Idx then [finalSt.2.getD j tokTop] else [])

/-- Definitional unfolding of `alcqInterpolantTokPad`. -/
theorem alcqInterpolantTokPad_eq (raw : RawALCQ) (pad : ℕ) :
    alcqInterpolantTokPad raw pad =
      (let inst0 : RawALCQInst := (raw.1, (raw.2.1.1, tokNeg raw.2.1.2))
      let sub := subListGen inst0
      let rTypes := alcqTypeElimExec inst0 pad
      let nMos := cappedTwoPow rTypes.length pad
      let nVPlus := nMos
      let nSubsetsV := cappedTwoPow nVPlus pad
      let initSep := (List.range rTypes.length).map fun _ => tokTop
      let finalSt :=
        (alcqMosElimOneStep raw sub rTypes nMos nVPlus nSubsetsV pad)^[nMos] ([], initSep)
      let c0Idx := sub.idxOf raw.2.1.1
      tokBigOr ((List.range rTypes.length).flatMap fun j =>
        if (rTypes.getD j 0).testBit c0Idx then [finalSt.2.getD j tokTop] else [])) := by rfl

/-- Linear tower-height parameter for 4-exponential padding on `RawALCQ`. -/
def νALCQ (raw : RawALCQ) : ℕ :=
  (subListGen (raw.1, (raw.2.1.1, tokNeg raw.2.1.2))).length + (encRawALCQ raw).length + 12

/-- Definitional unfolding of `νALCQ`. -/
theorem νALCQ_eq (raw : RawALCQ) :
    νALCQ raw =
      (subListGen (raw.1, (raw.2.1.1, tokNeg raw.2.1.2))).length +
        (encRawALCQ raw).length + 12 := by rfl

/-- Concrete ALCQ interpolant constructor returning a `Concept ℕ ℕ`. -/
def alcqInterpolant (q : ALCQQuery) : Concept ℕ ℕ :=
  parseConcept (alcqInterpolantTokPad q.toRaw (2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw)))))

/-- Definitional unfolding of `alcqInterpolant`. -/
theorem alcqInterpolant_eq (q : ALCQQuery) :
    alcqInterpolant q =
      parseConcept (alcqInterpolantTokPad q.toRaw (2 ^ (2 ^ (2 ^ (2 ^ νALCQ q.toRaw))))) := by
  rfl

/-! ### Encoding Lower Bounds, Signature `wordSize` Bound, and 3-EXP/4-EXP Arithmetic -/

private theorem bitLen_le_two_mul_encNat_add_one (n : ℕ) :
    Concept.bitLen n ≤ 2 * (encNat n).length + 1 := by
  rw [length_encNat_eq_size]
  have h := Concept.bitLen_le_of_lt_two_pow (Nat.lt_size_self n)
  omega

private theorem wordSize_le_encConcept_length (C : Concept ℕ ℕ) :
    C.wordSize ≤ (encConcept C).length := by
  rw [encConcept_apply, length_encList]
  induction C with
  | top =>
    simp only [Concept.wordSize_top, Concept.toPrefixTokens_top, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  | atom A =>
    simp only [Concept.wordSize_atom, Concept.toPrefixTokens_atom, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, length_encToken]
    have hA := bitLen_le_two_mul_encNat_add_one A
    omega
  | neg C ih =>
    simp only [Concept.wordSize_neg, Concept.toPrefixTokens_neg, List.map_cons, List.sum_cons]
    omega
  | and C D ihC ihD =>
    simp only [Concept.wordSize_and, Concept.toPrefixTokens_and, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append]
    omega
  | atLeast n r C ih =>
    have htok : (encToken (4, n, r)).length =
        2 * (encNat 4).length + 2 * (encNat n).length + (encNat r).length + 2 := by
      simp only [length_encToken]; omega
    simp only [Concept.wordSize_atLeast, Concept.toPrefixTokens_atLeast, List.map_cons,
      List.sum_cons]
    have hn := bitLen_le_two_mul_encNat_add_one n
    have hr := bitLen_le_two_mul_encNat_add_one r
    omega

/-- Lower bound on `(encRawALCQ q.toRaw).length` by `q.wordSize`. -/
theorem query_wordSize_le_encRawALCQ (q : ALCQQuery) :
    q.wordSize ≤ (encRawALCQ q.toRaw).length := by
  rw [ALCQQuery.wordSize_eq, ALCQQuery.toRaw_eq, ALCQOntology.wordSize_eq, ALCQQuery.toOntology_cis]
  have hcis : ∑ ci ∈ q.cis.toFinset, (ci.lhs.wordSize + ci.rhs.wordSize + 1) ≤
      (encList (encPair (encList encToken) (encList encToken))
        (q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens))).length := by
    suffices h : ∀ (l : List (ConceptInclusion ℕ ℕ)), l.Nodup →
        ∑ ci ∈ l.toFinset, (ci.lhs.wordSize + ci.rhs.wordSize + 1) ≤
          (encList (encPair (encList encToken) (encList encToken))
            (l.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens))).length from
      h q.cis q.cis_nodup
    intro l
    rw [length_encList, List.map_map]
    induction l with
    | nil => intro _; simp
    | cons ci cis ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1])]
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have hpair := length_encPair (enc₁ := encList encToken) (enc₂ := encList encToken)
        (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens)
      dsimp only at hpair
      have hl := wordSize_le_encConcept_length ci.lhs
      have hr := wordSize_le_encConcept_length ci.rhs
      rw [encConcept_apply] at hl hr
      have htail := ih hnd.2
      omega
  have hC := wordSize_le_encConcept_length q.C₀
  have hD := wordSize_le_encConcept_length q.D₀
  rw [encConcept_apply] at hC hD
  simp only [length_encRawALCQ]
  omega

private theorem mem_encList_nat_len_le {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    2 * (encNat x).length + 1 ≤ (encList encNat l).length := by
  rw [length_encList]
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private theorem wordSize_le_of_mem_rawSub {C E : Concept ℕ ℕ} (h : E ∈ C.rawSubconcepts) :
    E.wordSize ≤ C.wordSize := by
  induction C with
  | top =>
    simp only [Concept.rawSubconcepts_top, Finset.mem_singleton] at h; subst h; exact le_rfl
  | atom A =>
    simp only [Concept.rawSubconcepts_atom, Finset.mem_singleton] at h; subst h; exact le_rfl
  | neg C ih =>
    simp only [Concept.rawSubconcepts_neg, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (by simp)
  | and C D ihC ihD =>
    simp only [Concept.rawSubconcepts_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (ihC h).trans (by simp; omega)
    · exact (ihD h).trans (by simp; omega)
  | atLeast n r C ih =>
    simp only [Concept.rawSubconcepts_atLeast, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · exact (ih h).trans (by simp; omega)

/-- Every concept in `alcqSub O C₀ ¬D₀` has `wordSize ≤ q.wordSize + 2`. -/
theorem wordSize_le_of_mem_alcqSub (q : ALCQQuery) {E : Concept ℕ ℕ}
    (hE : E ∈ alcqSub q.toOntology q.C₀ q.D₀.neg) : E.wordSize ≤ q.wordSize + 2 := by
  have hraw : ∀ F ∈ alcqRawSub q.toOntology q.C₀ q.D₀.neg, F.wordSize ≤ q.wordSize + 1 := by
    intro F hF
    rw [alcqRawSub_eq] at hF
    simp only [Finset.mem_union, Finset.mem_biUnion] at hF
    rw [ALCQQuery.wordSize_eq]
    rcases hF with (h | h) | ⟨ci, hci, h | h⟩
    · exact (wordSize_le_of_mem_rawSub h).trans (by omega)
    · have := wordSize_le_of_mem_rawSub h; simp only [Concept.wordSize_neg] at this; omega
    · have h1 := wordSize_le_of_mem_rawSub h
      have h2 := Finset.single_le_sum (f := fun c : ConceptInclusion ℕ ℕ =>
        c.lhs.wordSize + c.rhs.wordSize + 1) (fun _ _ => Nat.zero_le _) hci
      rw [ALCQOntology.wordSize_eq]; omega
    · have h1 := wordSize_le_of_mem_rawSub h
      have h2 := Finset.single_le_sum (f := fun c : ConceptInclusion ℕ ℕ =>
        c.lhs.wordSize + c.rhs.wordSize + 1) (fun _ _ => Nat.zero_le _) hci
      rw [ALCQOntology.wordSize_eq]; omega
  rw [alcqSub_eq, Concept.mem_negClosure_iff] at hE
  rcases hE with h | ⟨F, hF, rfl⟩
  · exact (hraw E h).trans (Nat.le_succ _)
  · have hF' := hraw F hF
    cases F with
    | neg G => simp only [Concept.dotNeg_neg, Concept.wordSize_neg] at hF' ⊢; omega
    | top => simp only [Concept.dotNeg_top, Concept.wordSize_neg]; omega
    | atom A => simp only [Concept.dotNeg_atom, Concept.wordSize_neg]; omega
    | and C D => simp only [Concept.dotNeg_and, Concept.wordSize_neg]; omega
    | atLeast n r C => simp only [Concept.dotNeg_atLeast, Concept.wordSize_neg]; omega

private theorem bitLen_sigC_le (q : ALCQQuery) {A : ℕ} (hA : A ∈ q.sigC) :
    Concept.bitLen A ≤ 1600 * (q.wordSize + 1) := by
  have h1 := bitLen_le_two_mul_encNat_add_one A
  have h2 := mem_encList_nat_len_le hA
  have h3 := length_encALCQQuery_le q
  rw [encALCQQuery_apply, ALCQQuery.toRaw_eq] at h3
  simp only [length_encRawALCQ] at h3
  omega

private theorem bitLen_sigR_le (q : ALCQQuery) {r : ℕ} (hr : r ∈ q.sigR) :
    Concept.bitLen r ≤ 1600 * (q.wordSize + 1) := by
  have h1 := bitLen_le_two_mul_encNat_add_one r
  have h2 := mem_encList_nat_len_le hr
  have h3 := length_encALCQQuery_le q
  rw [encALCQQuery_apply, ALCQQuery.toRaw_eq] at h3
  simp only [length_encRawALCQ] at h3
  omega

/-- Every `ALC(q.toSignature)` concept satisfies
`wordSize ≤ (1600 * (q.wordSize + 1) + 2) * astSize`. -/
theorem wordSize_le_mul_astSize_of_isALCSig (q : ALCQQuery) {E : Concept ℕ ℕ}
    (hE : E.IsALCSig q.toSignature) :
    E.wordSize ≤ (1600 * (q.wordSize + 1) + 2) * E.astSize := by
  rcases hE with ⟨hALC, hSig⟩
  set K := 1600 * (q.wordSize + 1) + 2 with hK
  have hKge : 1600 * (q.wordSize + 1) + 2 ≤ K := hK ▸ le_rfl
  induction E with
  | top => simp; omega
  | atom A =>
    have hA : A ∈ q.sigC := (q.toSignature_concepts A).mp ((Concept.inSignature_atom A).mp hSig)
    have hb := bitLen_sigC_le q hA
    simp only [Concept.wordSize_atom, Concept.astSize_atom, mul_one]; omega
  | neg C ih =>
    have h1 := ih (Concept.isALC_neg.mp hALC) (Concept.inSignature_neg.mp hSig)
    simp only [Concept.wordSize_neg, Concept.astSize_neg, mul_add, mul_one]; omega
  | and C D ihC ihD =>
    have h1 := ihC (Concept.isALC_and_iff.mp hALC).1 (Concept.inSignature_and_iff.mp hSig).1
    have h2 := ihD (Concept.isALC_and_iff.mp hALC).2 (Concept.inSignature_and_iff.mp hSig).2
    simp only [Concept.wordSize_and, Concept.astSize_and, mul_add, mul_one]; omega
  | atLeast n r C ih =>
    rcases Concept.isALC_atLeast_iff.mp hALC with ⟨rfl, hC⟩
    rcases Concept.inSignature_atLeast_iff.mp hSig with ⟨hr, hCsig⟩
    have hr' : r ∈ q.sigR := (q.toSignature_roles r).mp hr
    have hb := bitLen_sigR_le q hr'
    have h1 := ih hC hCsig
    have hb1 : Concept.bitLen 1 = 1 := Concept.bitLen_one
    simp only [Concept.wordSize_atLeast, Concept.astSize_atLeast, hb1, mul_add, mul_one]
    omega

/-- Single-step existential size factor is at most `2 ^ (2 ^ (2 ^ (m + 2)))`. -/
theorem step_factor_le_two_pow (m K nVPlus nSubsetsV : ℕ)
    (hK : K ≤ 2 ^ m) (hV : nVPlus ≤ 2 ^ (2 ^ m)) (hS : nSubsetsV ≤ 2 ^ (2 ^ (2 ^ m))) :
    (2 * K + 4) * (4 * K + 23) * (nVPlus + 1) * (nSubsetsV + 1) ≤
      2 ^ (2 ^ (2 ^ (m + 2))) := by
  have h1 : 2 * K + 4 ≤ 2 ^ (m + 3) := by
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; ring
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have h2 : 4 * K + 23 ≤ 2 ^ (m + 5) := by
    have : 2 ^ (m + 5) = 32 * 2 ^ m := by rw [Nat.pow_add]; ring
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have h3 : nVPlus + 1 ≤ 2 ^ (2 ^ m + 1) := by
    have : 2 ^ (2 ^ m + 1) = 2 * 2 ^ (2 ^ m) := by rw [Nat.pow_succ]; ring
    have : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow; omega
  have h4 : nSubsetsV + 1 ≤ 2 ^ (2 ^ (2 ^ m) + 1) := by
    have : 2 ^ (2 ^ (2 ^ m) + 1) = 2 * 2 ^ (2 ^ (2 ^ m)) := by rw [Nat.pow_succ]; ring
    have : 1 ≤ 2 ^ (2 ^ (2 ^ m)) := Nat.one_le_two_pow; omega
  have hmul : (2 * K + 4) * (4 * K + 23) * (nVPlus + 1) * (nSubsetsV + 1) ≤
      2 ^ (2 * m + 10 + 2 ^ m + 2 ^ (2 ^ m)) := by
    calc (2 * K + 4) * (4 * K + 23) * (nVPlus + 1) * (nSubsetsV + 1)
        ≤ 2 ^ (m + 3) * 2 ^ (m + 5) * 2 ^ (2 ^ m + 1) * 2 ^ (2 ^ (2 ^ m) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = 2 ^ (2 * m + 10 + 2 ^ m + 2 ^ (2 ^ m)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  refine hmul.trans (Nat.pow_le_pow_right (by decide) ?_)
  cases m with
  | zero => decide
  | succ m' =>
    have h2m : 2 ≤ 2 ^ (m' + 1) := by
      have : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hlt1 : m' + 1 ≤ 2 ^ (m' + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hlt2 : 2 ^ (m' + 1) ≤ 2 ^ (2 ^ (m' + 1)) := Nat.le_of_lt Nat.lt_two_pow_self
    have hexp : 2 ^ (m' + 1) + 6 ≤ 2 ^ (m' + 1 + 2) := by
      have : 2 ^ (m' + 1 + 2) = 4 * 2 ^ (m' + 1) := by rw [Nat.pow_add]; ring
      omega
    have h64 : 64 * 2 ^ (2 ^ (m' + 1)) ≤ 2 ^ (2 ^ (m' + 1 + 2)) := by
      calc 64 * 2 ^ (2 ^ (m' + 1)) = 2 ^ (2 ^ (m' + 1) + 6) := by rw [Nat.pow_add]; ring
        _ ≤ 2 ^ (2 ^ (m' + 1 + 2)) := Nat.pow_le_pow_right (by decide) hexp
    omega

/-- Cumulative exponent `(k + 1) * 2 ^ (2 ^ (m + 2))` stays below `2 ^ (2 ^ (m + 3))`. -/
theorem k_mul_B_le_tower (m k nMos : ℕ) (hk : k ≤ nMos) (hM : nMos ≤ 2 ^ (2 ^ m)) :
    (k + 1) * 2 ^ (2 ^ (m + 2)) ≤ 2 ^ (2 ^ (m + 3)) := by
  have hk1 : k + 1 ≤ 2 ^ (2 ^ m + 1) := by
    have : 2 ^ (2 ^ m + 1) = 2 * 2 ^ (2 ^ m) := by rw [Nat.pow_succ]; ring
    have : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow; omega
  calc (k + 1) * 2 ^ (2 ^ (m + 2))
      ≤ 2 ^ (2 ^ m + 1) * 2 ^ (2 ^ (m + 2)) := Nat.mul_le_mul_right _ hk1
    _ = 2 ^ (2 ^ m + 1 + 2 ^ (m + 2)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ (m + 3)) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have h1 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_add]; ring
        have h2 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; ring
        have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega

/-- Upper bound on `nabla` AST size in 3-exponential form. -/
theorem nabla_astSize_le_tower (m K nVPlus L : ℕ)
    (hK : K ≤ 2 ^ m) (hV : nVPlus ≤ 2 ^ (2 ^ m)) (hL : L + 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3)))) :
    (nVPlus + 1) * (4 * K + 17) * (L + 1) ≤ 2 ^ (2 ^ (2 ^ (m + 4))) := by
  have h1 : nVPlus + 1 ≤ 2 ^ (2 ^ m + 1) := by
    have : 2 ^ (2 ^ m + 1) = 2 * 2 ^ (2 ^ m) := by rw [Nat.pow_succ]; ring
    have : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow; omega
  have h2 : 4 * K + 17 ≤ 2 ^ (m + 5) := by
    have : 2 ^ (m + 5) = 32 * 2 ^ m := by rw [Nat.pow_add]; ring
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  calc (nVPlus + 1) * (4 * K + 17) * (L + 1)
      ≤ 2 ^ (2 ^ m + 1) * 2 ^ (m + 5) * 2 ^ (2 ^ (2 ^ (m + 3))) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hL
    _ = 2 ^ (2 ^ m + m + 6 + 2 ^ (2 ^ (m + 3))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ (2 ^ (2 ^ (m + 4))) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have hm : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        have h3 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; ring
        have h1pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hsmall : 2 ^ m + m + 6 ≤ 2 ^ (2 ^ (m + 3)) :=
          (by omega : 2 ^ m + m + 6 ≤ 2 ^ (m + 3)).trans (Nat.le_of_lt Nat.lt_two_pow_self)
        have hdouble : 2 ^ (2 ^ (m + 3)) + 2 ^ (2 ^ (m + 3)) = 2 ^ (2 ^ (m + 3) + 1) := by
          rw [Nat.pow_succ]; omega
        have hexp : 2 ^ (m + 3) + 1 ≤ 2 ^ (m + 4) := by
          have : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ]; ring
          have : 1 ≤ 2 ^ (m + 3) := Nat.one_le_two_pow; omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        omega

/-- Upper bound on `satNabla` subconcept count in 3-exponential form. -/
theorem sat_query_size_le_tower (m W : ℕ) :
    2 * (W + (1 + m * (W + 3) +
        (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) + 1) + 1) ≤
      2 ^ (2 ^ (2 ^ (m + W + 7))) := by
  have h1 : 1 ≤ 2 ^ (2 ^ (2 ^ (m + 4))) := Nat.one_le_two_pow
  have hA : W + 1 + m * (W + 3) + 2 ≤ (m + 1) * (W + 4) := by nlinarith
  have hA' : W + 1 + m * (W + 3) + 2 ≤ (m + 1) * (W + 4) * 2 ^ (2 ^ (2 ^ (m + 4))) :=
    hA.trans (Nat.le_mul_of_pos_right _ h1)
  have hmul : 2 * (W + (1 + m * (W + 3) +
        (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) + 1) + 1) ≤
      (2 * m + 4) * (1600 * (W + 1) + 4) * 2 ^ (2 ^ (2 ^ (m + 4))) := by
    have hstep : 2 * (W + (1 + m * (W + 3) +
          (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) + 1) + 1) ≤
        2 * ((m + 1) * (W + 4) * 2 ^ (2 ^ (2 ^ (m + 4))) +
          (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4)))) := by omega
    have hWle : W + 4 ≤ 1600 * (W + 1) + 4 := by omega
    have hcoeff : 2 * ((m + 1) * (W + 4) + (1600 * (W + 1) + 2)) ≤
        (2 * m + 4) * (1600 * (W + 1) + 4) := by nlinarith
    calc 2 * (W + (1 + m * (W + 3) +
            (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) + 1) + 1)
        ≤ 2 * ((m + 1) * (W + 4) + (1600 * (W + 1) + 2)) * 2 ^ (2 ^ (2 ^ (m + 4))) := by
          nlinarith
      _ ≤ (2 * m + 4) * (1600 * (W + 1) + 4) * 2 ^ (2 ^ (2 ^ (m + 4))) :=
          Nat.mul_le_mul_right _ hcoeff
  have hfac1 : 2 * m + 4 ≤ 2 ^ (m + 3) := by
    have hm : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; ring
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have hfac2 : 1600 * (W + 1) + 4 ≤ 2 ^ (W + 12) := by
    have hW : W + 1 ≤ 2 ^ W := Nat.lt_two_pow_self
    have : 2 ^ (W + 12) = 4096 * 2 ^ W := by rw [Nat.pow_add]; ring
    omega
  calc 2 * (W + (1 + m * (W + 3) +
          (1600 * (W + 1) + 2) * 2 ^ (2 ^ (2 ^ (m + 4))) + 1) + 1)
      ≤ (2 * m + 4) * (1600 * (W + 1) + 4) * 2 ^ (2 ^ (2 ^ (m + 4))) := hmul
    _ ≤ 2 ^ (m + 3) * 2 ^ (W + 12) * 2 ^ (2 ^ (2 ^ (m + 4))) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hfac1 hfac2)
    _ = 2 ^ (m + W + 15 + 2 ^ (2 ^ (m + 4))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ (2 ^ (2 ^ (m + W + 7))) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have ha : m + W + 15 ≤ 2 ^ (2 ^ (m + W + 6)) := by
          have h1' : m + W + 15 ≤ 2 ^ (m + W + 6) := by
            have : m + W + 1 ≤ 2 ^ (m + W) := Nat.lt_two_pow_self
            have : 2 ^ (m + W + 6) = 64 * 2 ^ (m + W) := by rw [Nat.pow_add]; ring
            omega
          exact h1'.trans (Nat.le_of_lt Nat.lt_two_pow_self)
        have hb : 2 ^ (2 ^ (m + 4)) ≤ 2 ^ (2 ^ (m + W + 6)) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
        have hdbl : 2 ^ (2 ^ (m + W + 6)) + 2 ^ (2 ^ (m + W + 6)) =
            2 ^ (2 ^ (m + W + 6) + 1) := by rw [Nat.pow_succ]; omega
        have hexp : 2 ^ (m + W + 6) + 1 ≤ 2 ^ (m + W + 7) := by
          have : 2 ^ (m + W + 7) = 2 * 2 ^ (m + W + 6) := by rw [Nat.pow_succ]; ring
          have : 1 ≤ 2 ^ (m + W + 6) := Nat.one_le_two_pow; omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        omega

/-- Final interpolant `wordSize` fits in `2 ^ (2 ^ (2 ^ (8 * (W + 1))))`. -/
theorem final_wordSize_le_tower (m W K L : ℕ)
    (hm : m ≤ 2 * (W + 1)) (hK : K ≤ 2 ^ m) (hL : L + 1 ≤ 2 ^ (2 ^ (2 ^ (m + 3)))) :
    (1600 * (W + 1) + 2) * (2 + K * (L + 4)) ≤ 2 ^ (2 ^ (2 ^ (8 * (W + 1)))) := by
  have h1 : 2 + K * (L + 4) ≤ (4 * K + 2) * (L + 1) := by nlinarith
  have h2 : 4 * K + 2 ≤ 2 ^ (m + 3) := by
    have : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; ring
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have hW : 1600 * (W + 1) + 2 ≤ 2 ^ (W + 12) := by
    have : W + 1 ≤ 2 ^ W := Nat.lt_two_pow_self
    have : 2 ^ (W + 12) = 4096 * 2 ^ W := by rw [Nat.pow_add]; ring
    omega
  calc (1600 * (W + 1) + 2) * (2 + K * (L + 4))
      ≤ (1600 * (W + 1) + 2) * ((4 * K + 2) * (L + 1)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ (W + 12) * (2 ^ (m + 3) * 2 ^ (2 ^ (2 ^ (m + 3)))) :=
        Nat.mul_le_mul hW (Nat.mul_le_mul h2 hL)
    _ = 2 ^ (W + m + 15 + 2 ^ (2 ^ (m + 3))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ (2 ^ (2 ^ (8 * (W + 1)))) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have hM : m + 3 ≤ 7 * (W + 1) := by omega
        have ha : W + m + 15 ≤ 2 ^ (2 ^ (7 * (W + 1))) := by
          have h1' : W + m + 15 ≤ 2 ^ (7 * (W + 1)) := by
            have : W + 1 ≤ 2 ^ W := Nat.lt_two_pow_self
            have hpow7 : 128 * 2 ^ W ≤ 2 ^ (7 * (W + 1)) := by
              calc 128 * 2 ^ W = 2 ^ (W + 7) := by rw [Nat.pow_add]; ring
                _ ≤ 2 ^ (7 * (W + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          exact h1'.trans (Nat.le_of_lt Nat.lt_two_pow_self)
        have hb : 2 ^ (2 ^ (m + 3)) ≤ 2 ^ (2 ^ (7 * (W + 1))) :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hM)
        have hdbl : 2 ^ (2 ^ (7 * (W + 1))) + 2 ^ (2 ^ (7 * (W + 1))) =
            2 ^ (2 ^ (7 * (W + 1)) + 1) := by rw [Nat.pow_succ]; omega
        have hexp : 2 ^ (7 * (W + 1)) + 1 ≤ 2 ^ (8 * (W + 1)) := by
          have hstep : 7 * (W + 1) + 1 ≤ 8 * (W + 1) := by omega
          have : 2 ^ (7 * (W + 1)) + 1 ≤ 2 ^ (7 * (W + 1) + 1) := by
            rw [Nat.pow_succ]; have : 1 ≤ 2 ^ (7 * (W + 1)) := Nat.one_le_two_pow; omega
          exact this.trans (Nat.pow_le_pow_right (by decide) hstep)
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        omega


end Papers.arxiv_2507_15689
