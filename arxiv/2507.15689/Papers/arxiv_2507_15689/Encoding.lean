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

public import Papers.arxiv_2507_15689.DAG
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Tactic.PolyTime

/-!
# Binary Encodings and Iterated Exponential Padding for Turing Machine Bounds

This module defines canonical injective binary encodings for description logic concepts and DAG
representations using `Turing.MultiTapeTM` encodings from `Cslib` and `CslibFrontier`, together
with polynomial-time subconcept extraction, single negation, list deduplication, unary-capped
powers of two, and iterated exponential padding theorems used to certify the double-exponential
(Theorem 4) and 4-exponential (Theorem 8) multi-tape Turing machine time bounds.

## Main definitions

* `Papers.arxiv_2507_15689.ConceptToken`: flat prefix token `(tag, arg1, arg2)` for concepts.
* `Papers.arxiv_2507_15689.Concept.toPrefixTokens`: canonical prefix token serialization.
* `Papers.arxiv_2507_15689.encConcept`: injective binary encoding of `Concept ℕ ℕ`.
* `Papers.arxiv_2507_15689.encConceptDAG`: injective binary encoding of `ConceptDAG ℕ ℕ`.
* `Papers.arxiv_2507_15689.rawSubTokens`: polynomial-time extraction of raw subconcepts.
* `Papers.arxiv_2507_15689.dotNegTokens`: polynomial-time single negation on prefix tokens.
* `Papers.arxiv_2507_15689.dedupList`: polynomial-time list deduplication.
* `Papers.arxiv_2507_15689.cappedTwoPow`: unary-bounded `2 ^ k` computation.

## Main results

* `Papers.arxiv_2507_15689.computableInPolyTime_rawSubTokens`: polynomial-time certificate for
  subconcept extraction.
* `Papers.arxiv_2507_15689.computableInPolyTime_dotNegTokens`: polynomial-time certificate for
  single negation.
* `Papers.arxiv_2507_15689.exists_computableInO_pad_tower2`: polynomial time on double-exponential
  unary padding yields double-exponential `ComputableInO` time and space.
* `Papers.arxiv_2507_15689.exists_computableInO_pad_tower4`: polynomial time on 4-exponential
  unary padding yields 4-exponential `ComputableInO` time and space.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

/-! ### Prefix Token Representation and Binary Encodings -/

/-- A flat token `(tag, arg1, arg2)` in prefix serialization of `Concept ℕ ℕ`.
Tags: `0` = `top`, `1` = `atom arg1`, `2` = `neg`, `3` = `and`, `4` = `atLeast arg1 arg2`. -/
abbrev ConceptToken : Type := ℕ × ℕ × ℕ

/-- Canonical binary encoding of a `ConceptToken`. -/
abbrev encToken : ConceptToken ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Bit-length of an encoded `ConceptToken` triple `(a, b, c)`. -/
theorem length_encToken (t : ConceptToken) :
    (encToken t).length =
      2 * (encNat t.1).length + 1 +
        (2 * (encNat t.2.1).length + 1 + (encNat t.2.2).length) := by
  simp only [encToken, length_encPair]

/-- Prefix-order token serialization of a concept over `ℕ` names. -/
def Concept.toPrefixTokens : Concept ℕ ℕ → List ConceptToken
  | .top => [(0, 0, 0)]
  | .atom A => [(1, A, 0)]
  | .neg C => (2, 0, 0) :: C.toPrefixTokens
  | .and C D => (3, 0, 0) :: (C.toPrefixTokens ++ D.toPrefixTokens)
  | .atLeast n r C => (4, n, r) :: C.toPrefixTokens

@[simp] theorem Concept.toPrefixTokens_top :
    (Concept.top : Concept ℕ ℕ).toPrefixTokens = [(0, 0, 0)] := by simp [Concept.toPrefixTokens]
@[simp] theorem Concept.toPrefixTokens_atom (A : ℕ) :
    (Concept.atom A : Concept ℕ ℕ).toPrefixTokens = [(1, A, 0)] := by simp [Concept.toPrefixTokens]
@[simp] theorem Concept.toPrefixTokens_neg (C : Concept ℕ ℕ) :
    C.neg.toPrefixTokens = (2, 0, 0) :: C.toPrefixTokens := by simp [Concept.toPrefixTokens]
@[simp] theorem Concept.toPrefixTokens_and (C D : Concept ℕ ℕ) :
    (Concept.and C D).toPrefixTokens = (3, 0, 0) :: (C.toPrefixTokens ++ D.toPrefixTokens) := by
  simp [Concept.toPrefixTokens]
@[simp] theorem Concept.toPrefixTokens_atLeast (n r : ℕ) (C : Concept ℕ ℕ) :
    (Concept.atLeast n r C).toPrefixTokens = (4, n, r) :: C.toPrefixTokens := by
  simp [Concept.toPrefixTokens]

theorem Concept.length_toPrefixTokens (C : Concept ℕ ℕ) :
    C.toPrefixTokens.length = C.astSize := by
  induction C with
  | top | atom _ => simp [Concept.toPrefixTokens]
  | neg C ih => simp [Concept.toPrefixTokens, ih]
  | and C D ihC ihD => simp [Concept.toPrefixTokens, ihC, ihD]
  | atLeast n r C ih => simp [Concept.toPrefixTokens, ih]

private def parseConceptStep (st : List (Concept ℕ ℕ)) (tok : ConceptToken) :
    List (Concept ℕ ℕ) :=
  if tok.1 == 0 then .top :: st
  else if tok.1 == 1 then .atom tok.2.1 :: st
  else if tok.1 == 2 then
    match st with
    | c :: rest => .neg c :: rest
    | [] => st
  else if tok.1 == 3 then
    match st with
    | c :: d :: rest => .and c d :: rest
    | _ => st
  else if tok.1 == 4 then
    match st with
    | c :: rest => .atLeast tok.2.1 tok.2.2 c :: rest
    | [] => st
  else st

private theorem foldl_parseConceptStep (C : Concept ℕ ℕ) (st : List (Concept ℕ ℕ)) :
    C.toPrefixTokens.reverse.foldl parseConceptStep st = C :: st := by
  induction C generalizing st with
  | top => simp [Concept.toPrefixTokens, parseConceptStep]
  | atom A => simp [Concept.toPrefixTokens, parseConceptStep]
  | neg C ih =>
    simp [Concept.toPrefixTokens, List.foldl_append, ih, parseConceptStep]
  | and C D ihC ihD =>
    simp [Concept.toPrefixTokens, List.reverse_append, List.foldl_append, ihD, ihC,
      parseConceptStep]
  | atLeast n r C ih =>
    simp [Concept.toPrefixTokens, List.foldl_append, ih, parseConceptStep]

theorem Concept.toPrefixTokens_injective : Function.Injective Concept.toPrefixTokens := by
  intro C₁ C₂ hEq
  have h1 := foldl_parseConceptStep C₁ []
  have h2 := foldl_parseConceptStep C₂ []
  rw [hEq] at h1
  exact (List.cons.inj (h1.symm.trans h2)).1

/-- Canonical injective binary encoding of `Concept ℕ ℕ` via prefix tokens. -/
def encConcept : Concept ℕ ℕ ↪ List Bool :=
  ⟨fun C => encList encToken C.toPrefixTokens,
    (encList encToken).injective.comp Concept.toPrefixTokens_injective⟩

theorem encConcept_apply (C : Concept ℕ ℕ) :
    encConcept C = encList encToken C.toPrefixTokens := by
  simp [encConcept]

private theorem length_encNat_le_bitLen (n : ℕ) : (encNat n).length ≤ Concept.bitLen n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen n)

private theorem length_encToken_eq (a b c : ℕ) :
    (encToken (a, b, c)).length =
      2 * (encNat a).length + 2 * (encNat b).length + (encNat c).length + 2 := by
  simp only [encToken, length_encPair]
  omega

theorem length_encConcept_le (C : Concept ℕ ℕ) :
    (encConcept C).length ≤ 30 * C.wordSize := by
  rw [encConcept_apply, length_encList]
  have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
  have h1 : (encNat 1).length = 1 := by rw [length_encNat_eq_size]; decide
  have h2 : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
  have h3 : (encNat 3).length = 2 := by rw [length_encNat_eq_size]; decide
  have h4 : (encNat 4).length = 3 := by rw [length_encNat_eq_size]; decide
  induction C with
  | top =>
    have h := length_encToken_eq 0 0 0
    simp only [Concept.toPrefixTokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Concept.wordSize_top]
    omega
  | atom A =>
    have h := length_encToken_eq 1 A 0
    have hA := length_encNat_le_bitLen A
    simp only [Concept.toPrefixTokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Concept.wordSize_atom]
    omega
  | neg C ih =>
    have h := length_encToken_eq 2 0 0
    simp only [Concept.toPrefixTokens, List.map_cons, List.sum_cons, Concept.wordSize_neg]
    omega
  | and C D ihC ihD =>
    have h := length_encToken_eq 3 0 0
    simp only [Concept.toPrefixTokens, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, Concept.wordSize_and]
    omega
  | atLeast n r C ih =>
    have h := length_encToken_eq 4 n r
    have hn := length_encNat_le_bitLen n
    have hr := length_encNat_le_bitLen r
    simp only [Concept.toPrefixTokens, List.map_cons, List.sum_cons, Concept.wordSize_atLeast]
    omega

/-- Flat tuple encoding of a `DAGNode ℕ ℕ`.
Tags: `0` = `top`, `1` = `atom A`, `2` = `neg i`, `3` = `and i j`, `4` = `existsRole r i`. -/
def DAGNode.toTuple : DAGNode ℕ ℕ → ℕ × ℕ × ℕ
  | .top => (0, 0, 0)
  | .atom A => (1, A, 0)
  | .neg i => (2, i, 0)
  | .and i j => (3, i, j)
  | .existsRole r i => (4, r, i)

theorem DAGNode.toTuple_injective : Function.Injective DAGNode.toTuple := by
  intro a b h
  cases a <;> cases b <;> simp only [DAGNode.toTuple, Prod.mk.injEq] at h <;>
    first | rfl | omega | (rcases h with ⟨_, rfl, rfl⟩; rfl) | (rcases h with ⟨_, rfl, _⟩; rfl)

/-- Canonical injective binary encoding of `DAGNode ℕ ℕ`. -/
def encDAGNode : DAGNode ℕ ℕ ↪ List Bool :=
  ⟨fun n => encToken n.toTuple, encToken.injective.comp DAGNode.toTuple_injective⟩

@[simp] theorem encDAGNode_top : encDAGNode .top = encToken (0, 0, 0) := by
  simp [encDAGNode, DAGNode.toTuple]
@[simp] theorem encDAGNode_atom (A : ℕ) : encDAGNode (.atom A) = encToken (1, A, 0) := by
  simp [encDAGNode, DAGNode.toTuple]
@[simp] theorem encDAGNode_neg (i : ℕ) : encDAGNode (.neg i) = encToken (2, i, 0) := by
  simp [encDAGNode, DAGNode.toTuple]
@[simp] theorem encDAGNode_and (i j : ℕ) : encDAGNode (.and i j) = encToken (3, i, j) := by
  simp [encDAGNode, DAGNode.toTuple]
@[simp] theorem encDAGNode_existsRole (r i : ℕ) :
    encDAGNode (.existsRole r i) = encToken (4, r, i) := by
  simp [encDAGNode, DAGNode.toTuple]

/-- Canonical injective binary encoding of `ConceptDAG ℕ ℕ`. -/
def encConceptDAG : ConceptDAG ℕ ℕ ↪ List Bool :=
  ⟨fun d => encPair (encList encDAGNode) encNat (d.nodes, d.root), by
    intro d₁ d₂ h
    have hp := (encPair (encList encDAGNode) encNat).injective h
    cases d₁; cases d₂
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; rfl⟩

theorem encConceptDAG_apply (d : ConceptDAG ℕ ℕ) :
    encConceptDAG d = encPair (encList encDAGNode) encNat (d.nodes, d.root) := by
  simp [encConceptDAG]

/-! ### Polynomial-Time Subconcept Extraction and Single Negation -/

/-- One step of bottom-up prefix subconcept extraction on a reversed prefix token list. -/
def rawSubTokensStep (acc : List (List ConceptToken) × List (List ConceptToken))
    (tok : ConceptToken) : List (List ConceptToken) × List (List ConceptToken) :=
  let st := acc.1
  let subs := acc.2
  if tok.1 == 0 || tok.1 == 1 then
    ([tok] :: st, [tok] :: subs)
  else if tok.1 == 2 || tok.1 == 4 then
    if st.isEmpty then (st, subs)
    else
      let c := st.headD []
      let rest := st.tail
      ((tok :: c) :: rest, (tok :: c) :: subs)
  else if tok.1 == 3 then
    if st.isEmpty || st.tail.isEmpty then (st, subs)
    else
      let c := st.headD []
      let d := st.tail.headD []
      let rest := st.tail.tail
      ((tok :: (c ++ d)) :: rest, (tok :: (c ++ d)) :: subs)
  else (st, subs)

/-- Extract all raw subconcepts (each as a prefix token list) from a prefix token list. -/
def rawSubTokens (toks : List ConceptToken) : List (List ConceptToken) :=
  (toks.reverse.foldl rawSubTokensStep ([], [])).2

private def rawSubPrefixList : Concept ℕ ℕ → List (List ConceptToken)
  | .top => [Concept.top.toPrefixTokens]
  | .atom A => [(Concept.atom A).toPrefixTokens]
  | .neg C => (Concept.neg C).toPrefixTokens :: rawSubPrefixList C
  | .and C D => (Concept.and C D).toPrefixTokens :: (rawSubPrefixList C ++ rawSubPrefixList D)
  | .atLeast n r C => (Concept.atLeast n r C).toPrefixTokens :: rawSubPrefixList C

private theorem foldl_rawSubTokensStep (C : Concept ℕ ℕ)
    (st subs : List (List ConceptToken)) :
    C.toPrefixTokens.reverse.foldl rawSubTokensStep (st, subs) =
      (C.toPrefixTokens :: st, rawSubPrefixList C ++ subs) := by
  induction C generalizing st subs with
  | top => simp [Concept.toPrefixTokens, rawSubTokensStep, rawSubPrefixList]
  | atom A => simp [Concept.toPrefixTokens, rawSubTokensStep, rawSubPrefixList]
  | neg C ih =>
    simp [Concept.toPrefixTokens, List.foldl_append, ih, rawSubTokensStep, rawSubPrefixList]
  | and C D ihC ihD =>
    simp [Concept.toPrefixTokens, List.reverse_append, List.foldl_append, ihD, ihC,
      rawSubTokensStep, rawSubPrefixList, List.append_assoc]
  | atLeast n r C ih =>
    simp [Concept.toPrefixTokens, List.foldl_append, ih, rawSubTokensStep, rawSubPrefixList]

private theorem mem_rawSubPrefixList_iff (C E : Concept ℕ ℕ) :
    E.toPrefixTokens ∈ rawSubPrefixList C ↔ E ∈ C.rawSubconcepts := by
  induction C with
  | top =>
    simp only [rawSubPrefixList, List.mem_singleton, Concept.rawSubconcepts_top,
      Finset.mem_singleton]
    exact ⟨fun h => Concept.toPrefixTokens_injective h, fun h => by rw [h]⟩
  | atom A =>
    simp only [rawSubPrefixList, List.mem_singleton, Concept.rawSubconcepts_atom,
      Finset.mem_singleton]
    exact ⟨fun h => Concept.toPrefixTokens_injective h, fun h => by rw [h]⟩
  | neg C ih =>
    simp only [rawSubPrefixList, List.mem_cons, Concept.rawSubconcepts_neg, Finset.mem_insert, ih]
    exact ⟨fun h => h.imp (fun e => Concept.toPrefixTokens_injective e) id,
      fun h => h.imp (fun e => by rw [e]) id⟩
  | and C D ihC ihD =>
    simp only [rawSubPrefixList, List.mem_cons, List.mem_append, Concept.rawSubconcepts_and,
      Finset.mem_insert, Finset.mem_union, ihC, ihD]
    exact ⟨fun h => h.imp (fun e => Concept.toPrefixTokens_injective e) id,
      fun h => h.imp (fun e => by rw [e]) id⟩
  | atLeast n r C ih =>
    simp only [rawSubPrefixList, List.mem_cons, Concept.rawSubconcepts_atLeast, Finset.mem_insert,
      ih]
    exact ⟨fun h => h.imp (fun e => Concept.toPrefixTokens_injective e) id,
      fun h => h.imp (fun e => by rw [e]) id⟩

private theorem mem_rawSubPrefixList_exists (C : Concept ℕ ℕ) {w : List ConceptToken}
    (hw : w ∈ rawSubPrefixList C) : ∃ E ∈ C.rawSubconcepts, E.toPrefixTokens = w := by
  induction C with
  | top =>
    simp only [rawSubPrefixList, List.mem_singleton] at hw
    exact ⟨.top, Concept.self_mem_rawSubconcepts _, hw.symm⟩
  | atom A =>
    simp only [rawSubPrefixList, List.mem_singleton] at hw
    exact ⟨.atom A, Concept.self_mem_rawSubconcepts _, hw.symm⟩
  | neg C ih =>
    simp only [rawSubPrefixList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨.neg C, Concept.self_mem_rawSubconcepts _, rfl⟩
    · rcases ih hw with ⟨E, hE, rfl⟩
      exact ⟨E, Concept.rawSubconcepts_sub (Concept.mem_rawSubconcepts_neg C) hE, rfl⟩
  | and C D ihC ihD =>
    simp only [rawSubPrefixList, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · exact ⟨.and C D, Concept.self_mem_rawSubconcepts _, rfl⟩
    · rcases ihC hw with ⟨E, hE, rfl⟩
      exact ⟨E, Concept.rawSubconcepts_sub (Concept.mem_rawSubconcepts_and_left C D) hE, rfl⟩
    · rcases ihD hw with ⟨E, hE, rfl⟩
      exact ⟨E, Concept.rawSubconcepts_sub (Concept.mem_rawSubconcepts_and_right C D) hE, rfl⟩
  | atLeast n r C ih =>
    simp only [rawSubPrefixList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨.atLeast n r C, Concept.self_mem_rawSubconcepts _, rfl⟩
    · rcases ih hw with ⟨E, hE, rfl⟩
      exact ⟨E, Concept.rawSubconcepts_sub (Concept.mem_rawSubconcepts_atLeast n r C) hE, rfl⟩

theorem mem_rawSubTokens_iff (C E : Concept ℕ ℕ) :
    E.toPrefixTokens ∈ rawSubTokens C.toPrefixTokens ↔ E ∈ C.rawSubconcepts := by
  unfold rawSubTokens
  rw [foldl_rawSubTokensStep, List.append_nil]
  exact mem_rawSubPrefixList_iff C E

theorem mem_rawSubTokens_exists (C : Concept ℕ ℕ) {w : List ConceptToken}
    (hw : w ∈ rawSubTokens C.toPrefixTokens) : ∃ E ∈ C.rawSubconcepts, E.toPrefixTokens = w := by
  unfold rawSubTokens at hw
  rw [foldl_rawSubTokensStep, List.append_nil] at hw
  exact mem_rawSubPrefixList_exists C hw

private theorem encList_rawSubTokensStep_inv (l : List ConceptToken) :
    let res := l.foldl rawSubTokensStep ([], [])
    (res.1.map fun s => (encList encToken s).length).sum ≤ (encList encToken l).length ∧
      res.1.length ≤ l.length ∧
      res.2.length ≤ l.length ∧
      ∀ s ∈ res.2, (encList encToken s).length ≤ (encList encToken l).length := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [encList_nil]
  | append_singleton xs tok ih =>
    rcases ih with ⟨hsum, hstLen, hsubLen, hsubMem⟩
    have hl_enc : (encList encToken (xs ++ [tok])).length =
        (encList encToken xs).length + (2 * (encToken tok).length + 1) := by
      simp [encList_append, length_encList]
    have hfold : (xs ++ [tok]).foldl rawSubTokensStep ([], []) =
        rawSubTokensStep (xs.foldl rawSubTokensStep ([], [])) tok := by
      simp [List.foldl_append]
    set acc := xs.foldl rawSubTokensStep ([], []) with hacc
    have htok_enc : (encList encToken [tok]).length = 2 * (encToken tok).length + 1 := by simp
    have hxs_len : (xs ++ [tok]).length = xs.length + 1 := by simp
    rw [hfold]
    dsimp only [rawSubTokensStep]
    split_ifs with h01 h24 hEmpty24 h3 hEmpty3
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp; omega
      · simp; omega
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · omega
        · exact (hsubMem s hs).trans (by omega)
    · exact ⟨hsum.trans (by omega), hstLen.trans (by simp), hsubLen.trans (by simp),
        fun s hs => (hsubMem s hs).trans (by omega)⟩
    · cases hst : acc.1 with
      | nil => simp [hst] at hEmpty24
      | cons c rest =>
        simp only [hst, List.headD_cons, List.tail_cons, List.map_cons, List.sum_cons,
          List.length_cons] at hsum hstLen ⊢
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hc : (encList encToken (tok :: c)).length =
              2 * (encToken tok).length + 1 + (encList encToken c).length := by
            simp [length_encList]
          omega
        · omega
        · simp; omega
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · have hc : (encList encToken (tok :: c)).length =
                2 * (encToken tok).length + 1 + (encList encToken c).length := by
              simp [length_encList]
            omega
          · exact (hsubMem s hs).trans (by omega)
    · exact ⟨hsum.trans (by omega), hstLen.trans (by simp), hsubLen.trans (by simp),
        fun s hs => (hsubMem s hs).trans (by omega)⟩
    · cases hst : acc.1 with
      | nil => simp [hst] at hEmpty3
      | cons c rest =>
        cases rest with
        | nil => simp [hst] at hEmpty3
        | cons d rest' =>
          simp only [hst, List.headD_cons, List.tail_cons, List.map_cons, List.sum_cons,
            List.length_cons] at hsum hstLen ⊢
          refine ⟨?_, ?_, ?_, ?_⟩
          · have hcd : (encList encToken (tok :: (c ++ d))).length =
                2 * (encToken tok).length + 1 + (encList encToken c).length +
                  (encList encToken d).length := by
              simp [length_encList]; omega
            omega
          · omega
          · simp; omega
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · have hcd : (encList encToken (tok :: (c ++ d))).length =
                  2 * (encToken tok).length + 1 + (encList encToken c).length +
                    (encList encToken d).length := by
                simp [length_encList]; omega
              omega
            · exact (hsubMem s hs).trans (by omega)
    · exact ⟨hsum.trans (by omega), hstLen.trans (by simp), hsubLen.trans (by simp),
        fun s hs => (hsubMem s hs).trans (by omega)⟩

private theorem length_encList_sum_le {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = 2 * (l.map fun a => (enc a).length).sum + l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    have h1 : (encList enc (a :: as)).length =
        2 * (enc a).length + 1 + (encList enc as).length := by
      simp [length_encList]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have has := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem computableInPolyTime_rawSubTokens :
    ComputableInPolyTime rawSubTokens (encList encToken) (encList (encList encToken)) := by
  unfold rawSubTokens
  have hstep : ComputableInPolyTime
      (fun p : (List (List ConceptToken) × List (List ConceptToken)) × ConceptToken =>
        rawSubTokensStep p.1 p.2)
      (encPair (encPair (encList (encList encToken)) (encList (encList encToken))) encToken)
      (encPair (encList (encList encToken)) (encList (encList encToken))) := by
    polytime [rawSubTokensStep, encToken]
  have hrev : ComputableInPolyTime (List.reverse (α := ConceptToken))
      (encList encToken) (encList encToken) :=
    ComputableInPolyTime.listReverse encToken
  have hrev_len : ∀ l : List ConceptToken,
      (encList encToken l.reverse).length = (encList encToken l).length := by
    intro l
    rw [length_encList, length_encList, List.map_reverse, List.sum_reverse]
  have hlen_le_enc : ∀ l : List ConceptToken, l.length ≤ (encList encToken l).length := by
    intro l
    rw [length_encList_sum_le]
    omega
  have hfold : ComputableInPolyTime
      (fun toks : List ConceptToken => toks.reverse.foldl rawSubTokensStep ([], []))
      (encList encToken)
      (encPair (encList (encList encToken)) (encList (encList encToken))) := by
    refine ComputableInPolyTime.foldl'
      (encA := encToken)
      (encB := encPair (encList (encList encToken)) (encList (encList encToken)))
      (encL := encList encToken)
      hrev (ComputableInPolyTime.const ([], [])) hstep
      (B := fun toks => 10 * ((encList encToken toks).length + 1) ^ 2)
      (PolyBounded.of_forall_le 10 2 fun _ => le_rfl)
      (fun toks i _ => ?_)
    have hinv := encList_rawSubTokensStep_inv (toks.reverse.take i)
    rcases hinv with ⟨hsum, hstLen, hsubLen, hsubMem⟩
    have htake_enc : (encList encToken (toks.reverse.take i)).length ≤
        (encList encToken toks).length := by
      have hsp := congrArg (fun xs => (encList encToken xs).length)
        (List.take_append_drop i toks.reverse)
      rw [encList_append, List.length_append, hrev_len] at hsp
      omega
    have htake_len : (toks.reverse.take i).length ≤ (encList encToken toks).length :=
      (hlen_le_enc _).trans htake_enc
    have h1 : (encList (encList encToken)
        ((toks.reverse.take i).foldl rawSubTokensStep ([], [])).1).length ≤
        3 * (encList encToken toks).length := by
      rw [length_encList_sum_le]
      omega
    have h2 : (encList (encList encToken)
        ((toks.reverse.take i).foldl rawSubTokensStep ([], [])).2).length ≤
        (encList encToken toks).length * (2 * (encList encToken toks).length + 1) := by
      have hle := length_encList_le_mul (encList encToken)
        ((toks.reverse.take i).foldl rawSubTokensStep ([], [])).2
        (encList encToken toks).length (fun s hs => (hsubMem s hs).trans htake_enc)
      exact hle.trans (Nat.mul_le_mul_right _ (hsubLen.trans htake_len))
    simp only [length_encPair]
    nlinarith
  exact (ComputableInPolyTime.snd _ _).comp hfold

/-- Single negation on a prefix token list. -/
def dotNegTokens (toks : List ConceptToken) : List ConceptToken :=
  if (toks.headD (0, 0, 0)).1 == 2 then toks.tail else (2, 0, 0) :: toks

theorem dotNegTokens_toPrefixTokens (C : Concept ℕ ℕ) :
    dotNegTokens C.toPrefixTokens = (Concept.dotNeg C).toPrefixTokens := by
  cases C <;> simp [dotNegTokens, Concept.toPrefixTokens]

theorem computableInPolyTime_dotNegTokens :
    ComputableInPolyTime dotNegTokens (encList encToken) (encList encToken) := by
  have hhd : ComputableInPolyTime (fun toks : List ConceptToken => toks.headD (0, 0, 0))
      (encList encToken) encToken :=
    ComputableInPolyTime.headD (encA := encToken) (0, 0, 0)
  have hc2 : ComputableInPolyTime (fun _ : List ConceptToken => (2, 0, 0))
      (encList encToken) encToken :=
    ComputableInPolyTime.const (2, 0, 0)
  have h1 : ComputableInPolyTime (fun toks : List ConceptToken => (toks.headD (0, 0, 0)).1)
      (encList encToken) encNat := by
    polytime
  have hcond : ComputableInPolyTime (fun toks : List ConceptToken => (toks.headD (0, 0, 0)).1 == 2)
      (encList encToken) encBool := by
    polytime
  unfold dotNegTokens
  polytime

/-! ### Polynomial-Time Deduplication and Unary-Capped Powers of Two -/

/-- Deduplicate a list preserving membership. -/
def dedupList {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

theorem mem_dedupList_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  suffices ∀ (l acc : List α),
      x ∈ l.foldl (fun acc y => if acc.contains y then acc else y :: acc) acc ↔ x ∈ l ∨ x ∈ acc by
    simpa [dedupList] using this l []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases ha : acc.contains a
    · simp only [ha, ↓reduceIte]
      have haMem : a ∈ acc := List.contains_iff_mem.mp ha
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr haMem
        · exact Or.inl h
        · exact Or.inr h
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      tauto

theorem nodup_dedupList {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    (dedupList l).Nodup := by
  suffices ∀ (l acc : List α), acc.Nodup →
      (l.foldl (fun acc y => if acc.contains y then acc else y :: acc) acc).Nodup from
    this l [] List.nodup_nil
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    by_cases ha : acc.contains a
    · simp only [ha, ↓reduceIte]; exact ih acc h
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      apply ih
      exact List.nodup_cons.mpr ⟨fun hmem => ha (List.contains_iff_mem.mpr hmem), h⟩

theorem length_dedupList_le {α : Type} [BEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  suffices ∀ (l acc : List α),
      (l.foldl (fun acc y => if acc.contains y then acc else y :: acc) acc).length ≤
        l.length + acc.length by
    simpa [dedupList] using this l []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    split_ifs
    · have := ih acc; omega
    · have := ih (a :: acc); simp only [List.length_cons] at this; omega

theorem computableInPolyTime_dedupList {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (dedupList (α := α)) (encList enc) (encList enc) := by
  unfold dedupList
  have hstep : ComputableInPolyTime
      (fun p : List α × α => if p.1.contains p.2 then p.1 else p.2 :: p.1)
      (encPair (encList enc) enc) (encList enc) := by
    polytime
  have hlen : ∀ (l : List α) (i : ℕ), i ≤ l.length →
      (encList enc ((l.take i).foldl (fun acc x => if acc.contains x then acc else x :: acc)
        [])).length ≤ (encList enc l).length := by
    have hfold : ∀ (xs acc : List α),
        (encList enc (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc)
          acc)).length ≤ (encList enc xs).length + (encList enc acc).length := by
      intro xs
      induction xs with
      | nil => intro acc; simp [encList_nil]
      | cons a as iha =>
        intro acc
        simp only [List.foldl_cons]
        have hcons : (encList enc (a :: as)).length =
            2 * (enc a).length + 1 + (encList enc as).length := by
          simp [length_encList]
        split_ifs
        · have := iha acc; omega
        · have := iha (a :: acc)
          have hcons2 : (encList enc (a :: acc)).length =
              2 * (enc a).length + 1 + (encList enc acc).length := by
            simp [length_encList]
          omega
    intro l i hi
    have h1 := hfold (l.take i) []
    rw [encList_nil, List.length_nil, Nat.add_zero] at h1
    have htake : (encList enc (l.take i)).length ≤ (encList enc l).length := by
      have hsp := congrArg (fun xs => (encList enc xs).length) (List.take_append_drop i l)
      rw [encList_append, List.length_append] at hsp
      omega
    exact h1.trans htake
  exact ComputableInPolyTime.foldl'
    (encA := enc) (encB := encList enc) (encL := encList enc)
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
    (B := fun l => (encList enc l).length)
    (PolyBounded.of_forall_le 1 1 fun l => by simp) hlen

/-- Compute `min (2 ^ k) pad` by `k` unary-capped doublings. -/
def cappedTwoPow (k pad : ℕ) : ℕ :=
  (fun x => min (2 * x) pad)^[k] (min 1 pad)

theorem cappedTwoPow_le (k pad : ℕ) : cappedTwoPow k pad ≤ pad := by
  unfold cappedTwoPow
  induction k with
  | zero => exact Nat.min_le_right 1 pad
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.min_le_right _ pad

theorem cappedTwoPow_eq_of_le {k pad : ℕ} (h : 2 ^ k ≤ pad) :
    cappedTwoPow k pad = 2 ^ k := by
  unfold cappedTwoPow
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    exact Nat.min_eq_left h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hprev : 2 ^ k ≤ pad :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans h
    rw [ih hprev, Nat.mul_comm, ← pow_succ]
    exact Nat.min_eq_left h

theorem computableInPolyTime_cappedTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedTwoPow p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold cappedTwoPow
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => min (2 * p.2) p.1)
      (encPair encUnary encUnary) encUnary := by
    polytime
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min 1 p.2)
      (encPair encUnary encUnary) encUnary := by
    polytime
  have hbound : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p : ℕ × ℕ => p.2) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, one_mul, pow_one]
      omega
  exact ComputableInPolyTime.iterateWith
    (encPar := encUnary) (encState := encUnary)
    (par := fun p : ℕ × ℕ => p.2) (count := fun p : ℕ × ℕ => p.1)
    (init := fun p : ℕ × ℕ => min 1 p.2) (step := fun pad x => min (2 * x) pad)
    (by polytime) (by polytime) hinit hstep hbound (fun p i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact cappedTwoPow_le i p.2)

/-! ### Iterated Exponential Padding Theorems (2-EXP and 4-EXP) -/

private theorem two_pow_le_two_pow_add_right (a b : ℕ) : 2 ^ a ≤ 2 ^ (a + b) :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b)

private theorem le_two_pow_self_plus (n : ℕ) : n + 1 ≤ 2 ^ n :=
  Nat.lt_two_pow_self

private theorem mul_pow_le_two_pow (c d L : ℕ) :
    c * (L + 1) ^ d ≤ 2 ^ (c + d * L) := by
  have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hL : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  calc c * (L + 1) ^ d
      ≤ 2 ^ c * (2 ^ L) ^ d := Nat.mul_le_mul hc (Nat.pow_le_pow_left hL d)
    _ = 2 ^ c * 2 ^ (L * d) := by rw [← Nat.pow_mul]
    _ = 2 ^ (c + d * L) := by rw [← Nat.pow_add, Nat.mul_comm L d]

private theorem tower2_arith_bound (c₁ d₁ c₂ d₂ L n : ℕ) :
    L + (c₁ * (L + 1) ^ d₁ + (n + 1) * 2 ^ n + (2 ^ n + 1) * 2 ^ (2 ^ n)) +
        c₂ * (2 * L + 1 + 2 ^ (2 ^ n) + 1) ^ d₂ ≤
      2 ^ (2 ^ (n + L + (c₁ + c₂ + d₁ + d₂ + 14))) := by
  generalize hN1 : 2 ^ n = N₁
  generalize hN2 : 2 ^ N₁ = N₂
  let E := c₁ + c₂ + d₁ * L + d₂ * (N₁ + L + 3) + N₁ + n + L + 3
  have hN1_ge : n + 1 ≤ N₁ := hN1 ▸ Nat.lt_two_pow_self
  have h1 : L ≤ 2 ^ E :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
  have h2 : c₁ * (L + 1) ^ d₁ ≤ 2 ^ E :=
    (mul_pow_le_two_pow c₁ d₁ L).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
  have h3 : (n + 1) * N₁ ≤ 2 ^ E := by
    calc (n + 1) * N₁ ≤ N₁ * N₁ := Nat.mul_le_mul_right _ hN1_ge
      _ = 2 ^ (n + n) := by rw [← hN1, ← Nat.pow_add]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have h4 : (N₁ + 1) * N₂ ≤ 2 ^ E := by
    have hn : N₁ + 1 ≤ 2 ^ (n + 1) := by
      rw [← hN1, Nat.pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    calc (N₁ + 1) * N₂ ≤ 2 ^ (n + 1) * 2 ^ N₁ := by rw [← hN2]; exact Nat.mul_le_mul_right _ hn
      _ = 2 ^ (n + 1 + N₁) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have h5 : c₂ * (2 * L + 1 + N₂ + 1) ^ d₂ ≤ 2 ^ E := by
    have hbase : 2 * L + 1 + N₂ + 1 ≤ 2 ^ (N₁ + L + 3) := by
      have hL : 2 * L + 2 ≤ 2 ^ (L + 2) := by
        have hlt : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
        have : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_add]; ring
        omega
      have ha : 2 ^ (L + 2) ≤ 2 ^ (N₁ + L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : N₂ ≤ 2 ^ (N₁ + L + 2) := hN2 ▸ Nat.pow_le_pow_right (by decide) (by omega)
      have hc : 2 ^ (N₁ + L + 3) = 2 * 2 ^ (N₁ + L + 2) := by rw [Nat.pow_succ]; ring
      omega
    have hc₂ : c₂ ≤ 2 ^ c₂ := Nat.le_of_lt Nat.lt_two_pow_self
    calc c₂ * (2 * L + 1 + N₂ + 1) ^ d₂
        ≤ 2 ^ c₂ * (2 ^ (N₁ + L + 3)) ^ d₂ :=
          Nat.mul_le_mul hc₂ (Nat.pow_le_pow_left hbase d₂)
      _ = 2 ^ (c₂ + d₂ * (N₁ + L + 3)) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (N₁ + L + 3) d₂]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have hsum : L + (c₁ * (L + 1) ^ d₁ + (n + 1) * N₁ + (N₁ + 1) * N₂) +
      c₂ * (2 * L + 1 + N₂ + 1) ^ d₂ ≤ 2 ^ (E + 3) := by
    have hpow : 2 ^ (E + 3) = 8 * 2 ^ E := by rw [Nat.pow_add]; ring
    omega
  have hE_le : E + 3 ≤ 2 ^ (n + L + (c₁ + c₂ + d₁ + d₂ + 14)) := by
    have hfac1 : c₁ + c₂ + d₁ + d₂ + 10 ≤ 2 ^ (c₁ + c₂ + d₁ + d₂ + 10) :=
      Nat.le_of_lt Nat.lt_two_pow_self
    have hfac2 : N₁ + L + 3 ≤ 2 ^ (n + L + 4) := by
      have hL3 : L + 3 ≤ 2 ^ (L + 3) := Nat.le_of_lt Nat.lt_two_pow_self
      have ha : N₁ ≤ 2 ^ (n + L + 3) := hN1 ▸ Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2 ^ (L + 3) ≤ 2 ^ (n + L + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have hc : 2 ^ (n + L + 4) = 2 * 2 ^ (n + L + 3) := by rw [Nat.pow_succ]; ring
      omega
    have hE_mul : E + 3 ≤ (c₁ + c₂ + d₁ + d₂ + 10) * (N₁ + L + 3) := by
      dsimp only [E]
      have hpos : 1 ≤ N₁ + L + 3 := by omega
      have h1' : d₁ * L ≤ d₁ * (N₁ + L + 3) := Nat.mul_le_mul_left d₁ (by omega)
      have h2' : c₁ + c₂ + 6 ≤ (c₁ + c₂ + 6) * (N₁ + L + 3) :=
        Nat.le_mul_of_pos_right _ hpos
      have h3' : N₁ + n + L ≤ 4 * (N₁ + L + 3) := by omega
      nlinarith
    calc E + 3
        ≤ (c₁ + c₂ + d₁ + d₂ + 10) * (N₁ + L + 3) := hE_mul
      _ ≤ 2 ^ (c₁ + c₂ + d₁ + d₂ + 10) * 2 ^ (n + L + 4) := Nat.mul_le_mul hfac1 hfac2
      _ = 2 ^ (n + L + (c₁ + c₂ + d₁ + d₂ + 14)) := by rw [← Nat.pow_add]; congr 1; omega
  exact hsum.trans (Nat.pow_le_pow_right (by decide) hE_le)

/-- **Double-exponential padding theorem**: if `f(a, pad)` is computable in polynomial time with
`pad` in unary, and `ν a` is computable in unary in polynomial time, then `a ↦ f(a, 2^(2^(ν a)))`
is computable in `ComputableInO` time and space `2 ^ (2 ^ (ν a + |a| + C))`. -/
theorem exists_computableInO_pad_tower2 {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ C : ℕ, ComputableInO (fun a => f (a, 2 ^ (2 ^ ν a))) encIn encOut
      (fun a => 2 ^ (2 ^ (ν a + (encIn a).length + C)))
      (fun a => 2 ^ (2 ^ (ν a + (encIn a).length + C))) := by
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTν.exists_le
  obtain ⟨c₁', d₁', h₁'⟩ := hSν.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hTf.exists_le
  obtain ⟨c₂', d₂', h₂'⟩ := hSf.exists_le
  have h1 := ComputableInO.unary_two_pow.comp hνO
  have h2 := ComputableInO.unary_two_pow.comp h1
  have hpad := (ComputableInO.of_eq (f := fun a : α => a) (encMid := encIn) fun _ => rfl).prod h2
  have hcomp := hfO.comp hpad
  refine ⟨(c₁ + c₁') + (c₂ + c₂') + (d₁ + d₁') + (d₂ + d₂') + 14,
    hcomp.mono_le (fun a => ?_) (fun a => ?_)⟩
  · have hlen : (encPair encIn encUnary (a, 2 ^ (2 ^ ν a))).length =
        2 * (encIn a).length + 1 + 2 ^ (2 ^ ν a) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
    have ht1 : Tν a ≤ (c₁ + c₁') * ((encIn a).length + 1) ^ (d₁ + d₁') :=
      (h₁ a).trans (Nat.mul_le_mul (Nat.le_add_right c₁ c₁')
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₁ d₁')))
    have ht2 : Tf (a, 2 ^ (2 ^ ν a)) ≤
        (c₂ + c₂') * (2 * (encIn a).length + 1 + 2 ^ (2 ^ ν a) + 1) ^ (d₂ + d₂') := by
      have h := h₂ (a, 2 ^ (2 ^ ν a))
      rw [hlen] at h
      exact h.trans (Nat.mul_le_mul (Nat.le_add_right c₂ c₂')
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₂ d₂')))
    have hbd := tower2_arith_bound (c₁ + c₁') (d₁ + d₁') (c₂ + c₂') (d₂ + d₂')
      (encIn a).length (ν a)
    dsimp only [Function.comp_apply]
    omega
  · have hlen : (encPair encIn encUnary (a, 2 ^ (2 ^ ν a))).length =
        2 * (encIn a).length + 1 + 2 ^ (2 ^ ν a) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
    have hs1 : Sν a ≤ (c₁ + c₁') * ((encIn a).length + 1) ^ (d₁ + d₁') :=
      (h₁' a).trans (Nat.mul_le_mul (Nat.le_add_left c₁' c₁)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d₁' d₁)))
    have hs2 : Sf (a, 2 ^ (2 ^ ν a)) ≤
        (c₂ + c₂') * (2 * (encIn a).length + 1 + 2 ^ (2 ^ ν a) + 1) ^ (d₂ + d₂') := by
      have h := h₂' (a, 2 ^ (2 ^ ν a))
      rw [hlen] at h
      exact h.trans (Nat.mul_le_mul (Nat.le_add_left c₂' c₂)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d₂' d₂)))
    have ha : 2 ^ ν a ≤ (ν a + 1) * 2 ^ ν a := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hb : 2 ^ (2 ^ ν a) ≤ (2 ^ ν a + 1) * 2 ^ (2 ^ ν a) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hbd := tower2_arith_bound (c₁ + c₁') (d₁ + d₁') (c₂ + c₂') (d₂ + d₂')
      (encIn a).length (ν a)
    dsimp only [Function.comp_apply]
    omega

private theorem two_pow_add_le_two_pow_succ_max (a b : ℕ) :
    2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by
  have ha : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (le_max_left a b)
  have hb : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by decide) (le_max_right a b)
  have hc : 2 ^ (max a b + 1) = 2 * 2 ^ max a b := by rw [Nat.pow_succ]; ring
  omega

private theorem tower4_arith_bound (c₁ d₁ c₂ d₂ L n : ℕ) :
    L + (c₁ * (L + 1) ^ d₁ + (n + 1) * 2 ^ n + (2 ^ n + 1) * 2 ^ (2 ^ n) +
        (2 ^ (2 ^ n) + 1) * 2 ^ (2 ^ (2 ^ n)) +
        (2 ^ (2 ^ (2 ^ n)) + 1) * 2 ^ (2 ^ (2 ^ (2 ^ n)))) +
        c₂ * (2 * L + 1 + 2 ^ (2 ^ (2 ^ (2 ^ n))) + 1) ^ d₂ ≤
      2 ^ (2 ^ (2 ^ (2 ^ (n + L + (c₁ + c₂ + d₁ + d₂ + 20))))) := by
  generalize hN1 : 2 ^ n = N₁
  generalize hN2 : 2 ^ N₁ = N₂
  generalize hN3 : 2 ^ N₂ = N₃
  generalize hN4 : 2 ^ N₃ = N₄
  let E := c₁ + c₂ + d₁ * L + d₂ * (N₃ + L + 3) + N₃ + N₂ + L + 4
  have hN1_ge : n + 1 ≤ N₁ := hN1 ▸ Nat.lt_two_pow_self
  have hN2_ge : N₁ + 1 ≤ N₂ := hN2 ▸ Nat.lt_two_pow_self
  have hN3_ge : N₂ + 1 ≤ N₃ := hN3 ▸ Nat.lt_two_pow_self
  have h1 : L ≤ 2 ^ E :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
  have h2 : c₁ * (L + 1) ^ d₁ ≤ 2 ^ E :=
    (mul_pow_le_two_pow c₁ d₁ L).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega))
  have h3 : (n + 1) * N₁ ≤ 2 ^ E := by
    calc (n + 1) * N₁ ≤ N₁ * N₁ := Nat.mul_le_mul_right _ hN1_ge
      _ = 2 ^ (n + n) := by rw [← hN1, ← Nat.pow_add]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have h4 : (N₁ + 1) * N₂ ≤ 2 ^ E := by
    have hn : N₁ + 1 ≤ 2 ^ (n + 1) := by
      rw [← hN1, Nat.pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    calc (N₁ + 1) * N₂ ≤ 2 ^ (n + 1) * 2 ^ N₁ := by rw [← hN2]; exact Nat.mul_le_mul_right _ hn
      _ = 2 ^ (n + 1 + N₁) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have h5 : (N₂ + 1) * N₃ ≤ 2 ^ E := by
    have hn : N₂ + 1 ≤ 2 ^ (N₁ + 1) := by
      rw [← hN2, Nat.pow_succ]; have : 1 ≤ 2 ^ N₁ := Nat.one_le_two_pow; omega
    calc (N₂ + 1) * N₃ ≤ 2 ^ (N₁ + 1) * 2 ^ N₂ := by rw [← hN3]; exact Nat.mul_le_mul_right _ hn
      _ = 2 ^ (N₁ + 1 + N₂) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have h6 : (N₃ + 1) * N₄ ≤ 2 ^ E := by
    have hn : N₃ + 1 ≤ 2 ^ (N₂ + 1) := by
      rw [← hN3, Nat.pow_succ]; have : 1 ≤ 2 ^ N₂ := Nat.one_le_two_pow; omega
    calc (N₃ + 1) * N₄ ≤ 2 ^ (N₂ + 1) * 2 ^ N₃ := by rw [← hN4]; exact Nat.mul_le_mul_right _ hn
      _ = 2 ^ (N₂ + 1 + N₃) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have h7 : c₂ * (2 * L + 1 + N₄ + 1) ^ d₂ ≤ 2 ^ E := by
    have hbase : 2 * L + 1 + N₄ + 1 ≤ 2 ^ (N₃ + L + 3) := by
      have hL : 2 * L + 2 ≤ 2 ^ (L + 2) := by
        have hlt : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
        have : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_add]; ring
        omega
      have ha : 2 ^ (L + 2) ≤ 2 ^ (N₃ + L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : N₄ ≤ 2 ^ (N₃ + L + 2) := hN4 ▸ Nat.pow_le_pow_right (by decide) (by omega)
      have hc : 2 ^ (N₃ + L + 3) = 2 * 2 ^ (N₃ + L + 2) := by rw [Nat.pow_succ]; ring
      omega
    have hc₂ : c₂ ≤ 2 ^ c₂ := Nat.le_of_lt Nat.lt_two_pow_self
    calc c₂ * (2 * L + 1 + N₄ + 1) ^ d₂
        ≤ 2 ^ c₂ * (2 ^ (N₃ + L + 3)) ^ d₂ :=
          Nat.mul_le_mul hc₂ (Nat.pow_le_pow_left hbase d₂)
      _ = 2 ^ (c₂ + d₂ * (N₃ + L + 3)) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (N₃ + L + 3) d₂]
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)
  have hsum : L + (c₁ * (L + 1) ^ d₁ + (n + 1) * N₁ + (N₁ + 1) * N₂ + (N₂ + 1) * N₃ +
      (N₃ + 1) * N₄) + c₂ * (2 * L + 1 + N₄ + 1) ^ d₂ ≤ 2 ^ (E + 3) := by
    have hpow : 2 ^ (E + 3) = 8 * 2 ^ E := by rw [Nat.pow_add]; ring
    omega
  have hE_le : E + 3 ≤ 2 ^ (2 ^ (2 ^ (n + L + (c₁ + c₂ + d₁ + d₂ + 20)))) := by
    have hfac1 : c₁ + c₂ + d₁ + d₂ + 12 ≤ 2 ^ (c₁ + c₂ + d₁ + d₂ + 12) :=
      Nat.le_of_lt Nat.lt_two_pow_self
    have hfac2 : N₃ + L + 3 ≤ 2 ^ (N₂ + L + 4) := by
      have hL3 : L + 3 ≤ 2 ^ (L + 3) := Nat.le_of_lt Nat.lt_two_pow_self
      have ha : N₃ ≤ 2 ^ (N₂ + L + 3) := hN3 ▸ Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2 ^ (L + 3) ≤ 2 ^ (N₂ + L + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have hc : 2 ^ (N₂ + L + 4) = 2 * 2 ^ (N₂ + L + 3) := by rw [Nat.pow_succ]; ring
      omega
    have hE_mul : E + 3 ≤ (c₁ + c₂ + d₁ + d₂ + 12) * (N₃ + L + 3) := by
      dsimp only [E]
      have hpos : 1 ≤ N₃ + L + 3 := by omega
      have h1' : d₁ * L ≤ d₁ * (N₃ + L + 3) := Nat.mul_le_mul_left d₁ (by omega)
      have h2' : c₁ + c₂ + 7 ≤ (c₁ + c₂ + 7) * (N₃ + L + 3) := Nat.le_mul_of_pos_right _ hpos
      have h3' : N₃ + N₂ + L ≤ 4 * (N₃ + L + 3) := by omega
      nlinarith
    set M := n + L + (c₁ + c₂ + d₁ + d₂ + 18) with hM
    have hM2 : M + 2 = n + L + (c₁ + c₂ + d₁ + d₂ + 20) := by omega
    have hexp : (c₁ + c₂ + d₁ + d₂ + 12) + (N₂ + L + 4) ≤ 2 ^ (2 ^ (M + 2)) := by
      have hA : (c₁ + c₂ + d₁ + d₂ + 12) + L + 4 ≤ 2 ^ (2 ^ M) := by
        have h1' : (c₁ + c₂ + d₁ + d₂ + 12) + L + 4 ≤ M := by omega
        exact h1'.trans
          ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self))
      have hB : N₂ ≤ 2 ^ (2 ^ M) := by
        rw [← hN2, ← hN1]
        exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      have hdouble : 2 ^ (2 ^ M) + 2 ^ (2 ^ M) ≤ 2 ^ (2 ^ (M + 2)) := by
        have h1' : 2 ^ (2 ^ M) + 2 ^ (2 ^ M) = 2 ^ (2 ^ M + 1) := by rw [Nat.pow_succ]; omega
        rw [h1']
        refine Nat.pow_le_pow_right (by decide) ?_
        have h2' : 2 ^ M + 1 ≤ 2 ^ M + 2 ^ M := Nat.add_le_add_left Nat.one_le_two_pow _
        have h3' : 2 ^ M + 2 ^ M = 2 ^ (M + 1) := by rw [Nat.pow_succ]; omega
        exact (h2'.trans_eq h3').trans (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    rw [← hM2]
    calc E + 3
        ≤ (c₁ + c₂ + d₁ + d₂ + 12) * (N₃ + L + 3) := hE_mul
      _ ≤ 2 ^ (c₁ + c₂ + d₁ + d₂ + 12) * 2 ^ (N₂ + L + 4) := Nat.mul_le_mul hfac1 hfac2
      _ = 2 ^ ((c₁ + c₂ + d₁ + d₂ + 12) + (N₂ + L + 4)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ (2 ^ (M + 2))) := Nat.pow_le_pow_right (by decide) hexp
  exact hsum.trans (Nat.pow_le_pow_right (by decide) hE_le)

/-- **4-exponential padding theorem**: if `f(a, pad)` is computable in polynomial time with
`pad` in unary, and `ν a` is computable in unary in polynomial time, then
`a ↦ f(a, 2^(2^(2^(2^(ν a)))))` is computable in `ComputableInO` time and space
`2 ^ (2 ^ (2 ^ (2 ^ (ν a + |a| + C))))`. -/
theorem exists_computableInO_pad_tower4 {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) :
    ∃ C : ℕ, ComputableInO (fun a => f (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a))))) encIn encOut
      (fun a => 2 ^ (2 ^ (2 ^ (2 ^ (ν a + (encIn a).length + C)))))
      (fun a => 2 ^ (2 ^ (2 ^ (2 ^ (ν a + (encIn a).length + C))))) := by
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTν.exists_le
  obtain ⟨c₁', d₁', h₁'⟩ := hSν.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hTf.exists_le
  obtain ⟨c₂', d₂', h₂'⟩ := hSf.exists_le
  have h1 := ComputableInO.unary_two_pow.comp hνO
  have h2 := ComputableInO.unary_two_pow.comp h1
  have h3 := ComputableInO.unary_two_pow.comp h2
  have h4 := ComputableInO.unary_two_pow.comp h3
  have hpad := (ComputableInO.of_eq (f := fun a : α => a) (encMid := encIn) fun _ => rfl).prod h4
  have hcomp := hfO.comp hpad
  refine ⟨(c₁ + c₁') + (c₂ + c₂') + (d₁ + d₁') + (d₂ + d₂') + 20,
    hcomp.mono_le (fun a => ?_) (fun a => ?_)⟩
  · have hlen : (encPair encIn encUnary (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a))))).length =
        2 * (encIn a).length + 1 + 2 ^ (2 ^ (2 ^ (2 ^ ν a))) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
    have ht1 : Tν a ≤ (c₁ + c₁') * ((encIn a).length + 1) ^ (d₁ + d₁') :=
      (h₁ a).trans (Nat.mul_le_mul (Nat.le_add_right c₁ c₁')
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₁ d₁')))
    have ht2 : Tf (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a)))) ≤
        (c₂ + c₂') * (2 * (encIn a).length + 1 + 2 ^ (2 ^ (2 ^ (2 ^ ν a))) + 1) ^ (d₂ + d₂') := by
      have h := h₂ (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a))))
      rw [hlen] at h
      exact h.trans (Nat.mul_le_mul (Nat.le_add_right c₂ c₂')
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d₂ d₂')))
    have hbd := tower4_arith_bound (c₁ + c₁') (d₁ + d₁') (c₂ + c₂') (d₂ + d₂')
      (encIn a).length (ν a)
    dsimp only [Function.comp_apply]
    omega
  · have hlen : (encPair encIn encUnary (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a))))).length =
        2 * (encIn a).length + 1 + 2 ^ (2 ^ (2 ^ (2 ^ ν a))) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
    have hs1 : Sν a ≤ (c₁ + c₁') * ((encIn a).length + 1) ^ (d₁ + d₁') :=
      (h₁' a).trans (Nat.mul_le_mul (Nat.le_add_left c₁' c₁)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d₁' d₁)))
    have hs2 : Sf (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a)))) ≤
        (c₂ + c₂') * (2 * (encIn a).length + 1 + 2 ^ (2 ^ (2 ^ (2 ^ ν a))) + 1) ^ (d₂ + d₂') := by
      have h := h₂' (a, 2 ^ (2 ^ (2 ^ (2 ^ ν a))))
      rw [hlen] at h
      exact h.trans (Nat.mul_le_mul (Nat.le_add_left c₂' c₂)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d₂' d₂)))
    have ha : 2 ^ ν a ≤ (ν a + 1) * 2 ^ ν a := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hb : 2 ^ (2 ^ ν a) ≤ (2 ^ ν a + 1) * 2 ^ (2 ^ ν a) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hc : 2 ^ (2 ^ (2 ^ ν a)) ≤ (2 ^ (2 ^ ν a) + 1) * 2 ^ (2 ^ (2 ^ ν a)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hd : 2 ^ (2 ^ (2 ^ (2 ^ ν a))) ≤
        (2 ^ (2 ^ (2 ^ ν a)) + 1) * 2 ^ (2 ^ (2 ^ (2 ^ ν a))) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hbd := tower4_arith_bound (c₁ + c₁') (d₁ + d₁') (c₂ + c₂') (d₂ + d₂')
      (encIn a).length (ν a)
    dsimp only [Function.comp_apply]
    omega

end Papers.arxiv_2507_15689
