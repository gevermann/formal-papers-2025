module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Vanderkam, "A Computational Proof of
   the Highest-Scoring Boggle Board", arXiv:2507.02117, https://arxiv.org/abs/2507.02117.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02117.SumChoiceTree
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# NP-Hardness of Sum/Choice Tree Satisfiability (Theorem 2)

This module formalizes **Theorem 2** from Dan Vanderkam,
*"A Computational Proof of the Highest-Scoring Boggle Board"* (`arXiv:2507.02117`, Section
"Sum/Choice Satisfiability is NP-Hard"): determining whether there exists a board `B` such that
`F(T, B) ≥ S_high` (or `F(T, B) = S_high`) is **NP-hard**, via a polynomial-time Karp reduction
from `Cslib.Complexity.ThreeSAT`.

## Main definitions

- `SumChoiceSatInstance`, `SumChoiceSat`, `SumChoiceSatExact`: decision problems for Sum/Choice
  tree satisfiability (`∃ B, threshold ≤ F(T, B)` and `∃ B, F(T, B) = threshold`).
- `encodeSumNode`, `encodeChoiceNode`, `encSumNode`, `encChoiceNode`, `encSumChoiceSatInstance`,
  `encBoggleLetter`: injective framed binary encodings of arbitrary-depth Sum/Choice trees and
  satisfiability instances.
- `clauseToChoiceNode`, `threeSATToSumChoiceRaw`, `threeSATToSumChoice`: the paper's 1-, 2-, and
  3-layer `ChoiceNode` clause-gadget reduction from 3-CNF formulas to Sum/Choice tree instances.

## Main results

- `forceChoice_clauseToChoiceNode_le`, `forceChoice_clauseToChoiceNode_of_assignment`: exact
  semantics of the 1-, 2-, and 3-layer clause gadgets over any alphabet with two distinct letters.
- `mem_sumChoiceSat_threeSATToSumChoice_iff`, `mem_sumChoiceSatExact_threeSATToSumChoice_iff`:
  correctness of the 3-SAT reduction.
- `computableInPolyTime_threeSATToSumChoice`: polynomial-time computability of the reduction on
  multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`).
- `sumChoiceSat_npHard_of_ne`, `sumChoiceSatExact_npHard_of_ne`: general NP-hardness over any
  encoded alphabet containing two distinct symbols.
- `sumChoiceSat_npHard`, `sumChoiceSatExact_npHard`, `sumChoiceSatBoggle_npHard`,
  `sumChoiceSatExactBoggle_npHard`: NP-hardness for Boolean boards and 26-letter Boggle boards.
-/

public section

namespace Papers.arxiv_2507_02117

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

universe u v

/-! ### Decision Problem Definitions -/

/-- An instance of the Sum/Choice Tree Satisfiability problem: a Sum/Choice tree `tree` together
with a target score threshold `threshold` (`S_high`). -/
@[ext]
structure SumChoiceSatInstance (ι : Type u) (α : Type v) where
  /-- The Sum/Choice tree `T`. -/
  tree : SumNode ι α
  /-- The target score threshold `S_high`. -/
  threshold : ℕ

/-- **Sum/Choice Tree Satisfiability (threshold form):**
`⟨T, S_high⟩ ∈ SumChoiceSat ι α` iff there exists a board `B : Board ι α` with
`F(T, B) ≥ S_high`. -/
@[expose] def SumChoiceSat (ι : Type u) (α : Type v) [DecidableEq α] :
    Set (SumChoiceSatInstance ι α) :=
  { inst | ∃ B : Board ι α, inst.threshold ≤ forceSum inst.tree B }

/-- **Sum/Choice Tree Satisfiability (exact-value form):**
`⟨T, m⟩ ∈ SumChoiceSatExact ι α` iff there exists a board `B : Board ι α` with `F(T, B) = m`. -/
@[expose] def SumChoiceSatExact (ι : Type u) (α : Type v) [DecidableEq α] :
    Set (SumChoiceSatInstance ι α) :=
  { inst | ∃ B : Board ι α, forceSum inst.tree B = inst.threshold }

/-! ### Framed Binary Encodings of Arbitrary-Depth Sum/Choice Trees -/

mutual
  /-- Framed binary encoding of a `SumNode ι α`, coinciding with `encPair encNat (encList ...)`
  on `(points, children)`. -/
  @[expose] def encodeSumNode {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) : SumNode ι α → List Bool
    | .mk pts ch => frame (encNat pts) ++ encodeChoiceNodeList encCell encLetter ch

  /-- Framed binary encoding of a list of `ChoiceNode`s. -/
  @[expose] def encodeChoiceNodeList {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) : List (ChoiceNode ι α) → List Bool
    | [] => []
    | c :: rest =>
        frame (encodeChoiceNode encCell encLetter c) ++ encodeChoiceNodeList encCell encLetter rest

  /-- Framed binary encoding of a `ChoiceNode ι α`, coinciding with `encPair encCell (encList ...)`
  on `(cell, children)`. -/
  @[expose] def encodeChoiceNode {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) : ChoiceNode ι α → List Bool
    | .mk cell ch => frame (encCell cell) ++ encodeLetterList encCell encLetter ch

  /-- Framed binary encoding of a letter-branch association list `List (α × SumNode ι α)`. -/
  @[expose] def encodeLetterList {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) : List (α × SumNode ι α) → List Bool
    | [] => []
    | (l, s) :: rest =>
        frame (frame (encLetter l) ++ encodeSumNode encCell encLetter s) ++
          encodeLetterList encCell encLetter rest
end

private theorem frame_append_ne_nil (w rest : List Bool) : frame w ++ rest ≠ [] := by
  intro h
  have hlen : (frame w ++ rest).length = 0 := by simp [h]
  simp only [List.length_append, length_frame] at hlen
  omega

mutual
  /-- `encodeSumNode` is injective on `SumNode ι α`. -/
  theorem encodeSumNode_injective {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) :
      ∀ (a b : SumNode ι α),
        encodeSumNode encCell encLetter a = encodeSumNode encCell encLetter b → a = b
    | .mk p₁ c₁, .mk p₂ c₂, h => by
      simp only [encodeSumNode] at h
      have hpair := frame_append_inj h
      rw [encNat.injective hpair.1, encodeChoiceNodeList_injective encCell encLetter c₁ c₂ hpair.2]

  /-- `encodeChoiceNodeList` is injective on `List (ChoiceNode ι α)`. -/
  theorem encodeChoiceNodeList_injective {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) :
      ∀ (l₁ l₂ : List (ChoiceNode ι α)),
        encodeChoiceNodeList encCell encLetter l₁ = encodeChoiceNodeList encCell encLetter l₂ →
          l₁ = l₂
    | [], [], _ => rfl
    | [], c :: rest, h => by
      simp only [encodeChoiceNodeList] at h
      exact absurd h.symm (frame_append_ne_nil _ _)
    | c :: rest, [], h => by
      simp only [encodeChoiceNodeList] at h
      exact absurd h (frame_append_ne_nil _ _)
    | c₁ :: r₁, c₂ :: r₂, h => by
      simp only [encodeChoiceNodeList] at h
      have hpair := frame_append_inj h
      rw [encodeChoiceNode_injective encCell encLetter c₁ c₂ hpair.1,
        encodeChoiceNodeList_injective encCell encLetter r₁ r₂ hpair.2]

  /-- `encodeChoiceNode` is injective on `ChoiceNode ι α`. -/
  theorem encodeChoiceNode_injective {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) :
      ∀ (a b : ChoiceNode ι α),
        encodeChoiceNode encCell encLetter a = encodeChoiceNode encCell encLetter b → a = b
    | .mk cell₁ c₁, .mk cell₂ c₂, h => by
      simp only [encodeChoiceNode] at h
      have hpair := frame_append_inj h
      rw [encCell.injective hpair.1, encodeLetterList_injective encCell encLetter c₁ c₂ hpair.2]

  /-- `encodeLetterList` is injective on `List (α × SumNode ι α)`. -/
  theorem encodeLetterList_injective {ι α : Type*} (encCell : ι ↪ List Bool)
      (encLetter : α ↪ List Bool) :
      ∀ (l₁ l₂ : List (α × SumNode ι α)),
        encodeLetterList encCell encLetter l₁ = encodeLetterList encCell encLetter l₂ → l₁ = l₂
    | [], [], _ => rfl
    | [], (l, s) :: rest, h => by
      simp only [encodeLetterList] at h
      exact absurd h.symm (frame_append_ne_nil _ _)
    | (l, s) :: rest, [], h => by
      simp only [encodeLetterList] at h
      exact absurd h (frame_append_ne_nil _ _)
    | (l₁, s₁) :: r₁, (l₂, s₂) :: r₂, h => by
      simp only [encodeLetterList] at h
      have houter := frame_append_inj h
      have hinner := frame_append_inj houter.1
      rw [encLetter.injective hinner.1, encodeSumNode_injective encCell encLetter s₁ s₂ hinner.2,
        encodeLetterList_injective encCell encLetter r₁ r₂ houter.2]
end

/-- Injective binary encoding of `SumNode ι α`. -/
@[expose] def encSumNode {ι α : Type*} (encCell : ι ↪ List Bool)
    (encLetter : α ↪ List Bool) : SumNode ι α ↪ List Bool :=
  ⟨encodeSumNode encCell encLetter, encodeSumNode_injective encCell encLetter⟩

/-- Injective binary encoding of `ChoiceNode ι α`. -/
@[expose] def encChoiceNode {ι α : Type*} (encCell : ι ↪ List Bool)
    (encLetter : α ↪ List Bool) : ChoiceNode ι α ↪ List Bool :=
  ⟨encodeChoiceNode encCell encLetter, encodeChoiceNode_injective encCell encLetter⟩

private theorem encodeChoiceNodeList_eq_encList {ι α : Type*} (encCell : ι ↪ List Bool)
    (encLetter : α ↪ List Bool) (l : List (ChoiceNode ι α)) :
    encodeChoiceNodeList encCell encLetter l = encList (encChoiceNode encCell encLetter) l := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    simp only [encodeChoiceNodeList, encList_cons, ih]
    rfl

private theorem encodeLetterList_eq_encList {ι α : Type*} (encCell : ι ↪ List Bool)
    (encLetter : α ↪ List Bool) (l : List (α × SumNode ι α)) :
    encodeLetterList encCell encLetter l =
      encList (encPair encLetter (encSumNode encCell encLetter)) l := by
  induction l with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨x, s⟩
    simp only [encodeLetterList, encList_cons, encPair_apply, ih]
    rfl

/-- Injective binary encoding of `SumChoiceSatInstance ι α` as `(tree, threshold)`. -/
@[expose] def encSumChoiceSatInstance {ι α : Type*} (encCell : ι ↪ List Bool)
    (encLetter : α ↪ List Bool) : SumChoiceSatInstance ι α ↪ List Bool :=
  ⟨fun inst => encPair (encSumNode encCell encLetter) encNat (inst.tree, inst.threshold),
   fun a b h => by
     have hp := (encPair (encSumNode encCell encLetter) encNat).injective h
     exact SumChoiceSatInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Injective binary encoding of the 26-letter Boggle alphabet `BoggleLetter := Fin 26`. -/
@[expose] def encBoggleLetter : BoggleLetter ↪ List Bool :=
  ⟨fun c => encNat c.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

/-! ### 3-CNF to Sum/Choice Tree Clause Gadgets -/

/-- Maps a Boolean truth value into two distinct alphabet letters `aFalse ≠ aTrue`. -/
@[expose] def litToLetter {α : Type*} (aFalse aTrue : α) (b : Bool) : α :=
  if b then aTrue else aFalse

/-- 1-literal clause gadget: a single `ChoiceNode` on variable `l.1` awarding `1` if `l` holds. -/
@[expose] def clauseNode1 {α : Type*} (aFalse aTrue : α) (l : Literal ℕ) : ChoiceNode ℕ α :=
  ChoiceNode.mk l.1 [(litToLetter aFalse aTrue l.2, SumNode.mk 1 [])]

/-- 2-literal clause gadget: a 2-layer `ChoiceNode` awarding `1` if `l₁ ∨ l₂` holds. -/
@[expose] def clauseNode2 {α : Type*} (aFalse aTrue : α) (l₁ l₂ : Literal ℕ) : ChoiceNode ℕ α :=
  ChoiceNode.mk l₁.1
    [ (litToLetter aFalse aTrue l₁.2, SumNode.mk 1 []),
      (litToLetter aFalse aTrue (!l₁.2), SumNode.mk 0 [clauseNode1 aFalse aTrue l₂]) ]

/-- 3-literal clause gadget: a 3-layer `ChoiceNode` awarding `1` if `l₁ ∨ l₂ ∨ l₃` holds. -/
@[expose] def clauseNode3 {α : Type*} (aFalse aTrue : α) (l₁ l₂ l₃ : Literal ℕ) :
    ChoiceNode ℕ α :=
  ChoiceNode.mk l₁.1
    [ (litToLetter aFalse aTrue l₁.2, SumNode.mk 1 []),
      (litToLetter aFalse aTrue (!l₁.2), SumNode.mk 0 [clauseNode2 aFalse aTrue l₂ l₃]) ]

/-- Clause-to-`ChoiceNode` translation matching lines 513–517 of `paper.md`:
- `[]` → empty `ChoiceNode` (value `0`);
- `[l₁]` → 1-layer `ChoiceNode` (`clauseNode1`);
- `[l₁, l₂]` → 2-layer `ChoiceNode` (`clauseNode2`);
- `[l₁, l₂, l₃]` → 3-layer `ChoiceNode` (`clauseNode3`). -/
@[expose] def clauseToChoiceNode {α : Type*} (aFalse aTrue : α) (c : Clause ℕ) : ChoiceNode ℕ α :=
  if c.isEmpty then
    ChoiceNode.mk 0 []
  else if c.tail.isEmpty then
    clauseNode1 aFalse aTrue (c.headD (0, false))
  else if c.tail.tail.isEmpty then
    clauseNode2 aFalse aTrue (c.headD (0, false)) (c.tail.headD (0, false))
  else
    clauseNode3 aFalse aTrue (c.headD (0, false)) (c.tail.headD (0, false))
      (c.tail.tail.headD (0, false))

/-- Raw (unguarded) reduction mapping a CNF formula `φ` with `m` clauses to the root `SumNode`
having one clause-gadget `ChoiceNode` child per clause and threshold `m`. -/
@[expose] def threeSATToSumChoiceRaw {α : Type*} (aFalse aTrue : α) (φ : CNF ℕ) :
    SumChoiceSatInstance ℕ α :=
  ⟨SumNode.mk 0 (φ.map (clauseToChoiceNode aFalse aTrue)), φ.length⟩

/-- Syntactic width-3 guard checking `∀ c ∈ φ, c.length ≤ 3`. -/
@[expose] def isThreeCNF (φ : CNF ℕ) : Bool :=
  φ.all fun c => decide (c.length ≤ 3)

/-- Full guarded reduction from `ThreeSAT` to `SumChoiceSat`: sends malformed formulas (with a
clause of length `> 3`) to the fixed unsatisfiable instance `⟨SumNode.empty, 1⟩`. -/
@[expose] def threeSATToSumChoice {α : Type*} (aFalse aTrue : α) (φ : CNF ℕ) :
    SumChoiceSatInstance ℕ α :=
  if isThreeCNF φ then threeSATToSumChoiceRaw aFalse aTrue φ else ⟨SumNode.empty, 1⟩

/-! ### Correctness of the Clause Gadgets and Reduction -/

private theorem litToLetter_injective {α : Type*} {aFalse aTrue : α} (hne : aFalse ≠ aTrue) :
    Function.Injective (litToLetter aFalse aTrue) := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp only [litToLetter, Bool.false_eq_true, ↓reduceIte] at h
  · rfl
  · exact absurd h hne
  · exact absurd h.symm hne
  · rfl

private theorem litToLetter_ne_not {α : Type*} {aFalse aTrue : α} (hne : aFalse ≠ aTrue)
    (b : Bool) : litToLetter aFalse aTrue b ≠ litToLetter aFalse aTrue (!b) := by
  intro h
  have := litToLetter_injective hne h
  cases b <;> simp at this

private theorem forceChoice_clauseNode1_eq {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (l : Literal ℕ) (σ : ℕ → Bool) :
    forceChoice (clauseNode1 aFalse aTrue l) (fun v => litToLetter aFalse aTrue (σ v)) =
      if Literal.eval σ l then 1 else 0 := by
  rw [clauseNode1, forceChoice_eq_lookup, lookupChild_cons]
  by_cases h : σ l.1 = l.2
  · simp [h, forceSum, forceChoiceList]
  · have hne' : litToLetter aFalse aTrue l.2 ≠ litToLetter aFalse aTrue (σ l.1) :=
      fun heq => h (litToLetter_injective hne heq).symm
    simp [hne', h, Literal.eval]

private theorem forceChoice_clauseNode2_eq {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (l₁ l₂ : Literal ℕ) (σ : ℕ → Bool) :
    forceChoice (clauseNode2 aFalse aTrue l₁ l₂) (fun v => litToLetter aFalse aTrue (σ v)) =
      if Clause.eval σ [l₁, l₂] then 1 else 0 := by
  rw [clauseNode2, forceChoice_eq_lookup, lookupChild_cons]
  by_cases h1 : σ l₁.1 = l₁.2
  · simp [h1, Literal.eval, forceSum, forceChoiceList]
  · have hnot1 : σ l₁.1 = !l₁.2 := by
      cases hs : σ l₁.1 <;> cases hl : l₁.2 <;> simp_all
    have hne1 : litToLetter aFalse aTrue l₁.2 ≠ litToLetter aFalse aTrue (!l₁.2) :=
      litToLetter_ne_not hne l₁.2
    simp only [hnot1, hne1, ↓reduceIte, lookupChild_cons, forceSum, forceChoiceList, Nat.zero_add,
      Nat.add_zero]
    rw [forceChoice_clauseNode1_eq hne l₂ σ]
    simp [Clause.eval, Literal.eval, h1]

private theorem forceChoice_clauseNode3_eq {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (l₁ l₂ l₃ : Literal ℕ) (σ : ℕ → Bool) :
    forceChoice (clauseNode3 aFalse aTrue l₁ l₂ l₃) (fun v => litToLetter aFalse aTrue (σ v)) =
      if Clause.eval σ [l₁, l₂, l₃] then 1 else 0 := by
  rw [clauseNode3, forceChoice_eq_lookup, lookupChild_cons]
  by_cases h1 : σ l₁.1 = l₁.2
  · simp [h1, Literal.eval, forceSum, forceChoiceList]
  · have hnot1 : σ l₁.1 = !l₁.2 := by
      cases hs : σ l₁.1 <;> cases hl : l₁.2 <;> simp_all
    have hne1 : litToLetter aFalse aTrue l₁.2 ≠ litToLetter aFalse aTrue (!l₁.2) :=
      litToLetter_ne_not hne l₁.2
    simp only [hnot1, hne1, ↓reduceIte, lookupChild_cons, forceSum, forceChoiceList, Nat.zero_add,
      Nat.add_zero]
    rw [forceChoice_clauseNode2_eq hne l₂ l₃ σ]
    simp [Clause.eval, Literal.eval, h1]

/-- **Exact evaluation of clause gadgets on Boolean assignments:** for any clause `c` of length
`≤ 3` and Boolean assignment `σ : ℕ → Bool`, evaluating `clauseToChoiceNode aFalse aTrue c` on
`v ↦ litToLetter aFalse aTrue (σ v)` yields `1` if `c.eval σ = true` and `0` otherwise. -/
theorem forceChoice_clauseToChoiceNode_of_assignment {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) {c : Clause ℕ} (hlen : c.length ≤ 3)
    (σ : ℕ → Bool) :
    forceChoice (clauseToChoiceNode aFalse aTrue c) (fun v => litToLetter aFalse aTrue (σ v)) =
      if c.eval σ then 1 else 0 := by
  match c, hlen with
  | [], _ =>
    simp [clauseToChoiceNode, forceChoice_eq_lookup]
  | [l₁], _ =>
    simpa [clauseToChoiceNode, Clause.eval] using forceChoice_clauseNode1_eq hne l₁ σ
  | [l₁, l₂], _ =>
    simpa [clauseToChoiceNode] using forceChoice_clauseNode2_eq hne l₁ l₂ σ
  | [l₁, l₂, l₃], _ =>
    simpa [clauseToChoiceNode] using forceChoice_clauseNode3_eq hne l₁ l₂ l₃ σ

private theorem eval_of_eq_litToLetter {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) {B : Board ℕ α} {l : Literal ℕ}
    (heq : B l.1 = litToLetter aFalse aTrue l.2) :
    Literal.eval (fun v => decide (B v = aTrue)) l = true := by
  rw [Literal.eval_eq_true_iff]
  cases hb : l.2 with
  | true =>
    simp [litToLetter, hb] at heq
    simp [heq]
  | false =>
    simp [litToLetter, hb] at heq
    simp [heq, hne]

private theorem forceChoice_clauseNode1_le {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (l : Literal ℕ) (B : Board ℕ α) :
    forceChoice (clauseNode1 aFalse aTrue l) B ≤
      if Literal.eval (fun v => decide (B v = aTrue)) l then 1 else 0 := by
  rw [clauseNode1, forceChoice_eq_lookup, lookupChild_cons]
  by_cases h : litToLetter aFalse aTrue l.2 = B l.1
  · have hev := eval_of_eq_litToLetter hne h.symm
    simp [h, hev, forceSum, forceChoiceList]
  · simp [h]

private theorem forceChoice_clauseNode2_le {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (l₁ l₂ : Literal ℕ) (B : Board ℕ α) :
    forceChoice (clauseNode2 aFalse aTrue l₁ l₂) B ≤
      if Clause.eval (fun v => decide (B v = aTrue)) [l₁, l₂] then 1 else 0 := by
  rw [clauseNode2, forceChoice_eq_lookup, lookupChild_cons]
  by_cases h1 : litToLetter aFalse aTrue l₁.2 = B l₁.1
  · have hev := eval_of_eq_litToLetter hne h1.symm
    simp [h1, hev, Clause.eval, forceSum, forceChoiceList]
  · simp only [h1, ↓reduceIte, lookupChild_cons]
    by_cases h2 : litToLetter aFalse aTrue (!l₁.2) = B l₁.1
    · simp only [h2, ↓reduceIte, forceSum, forceChoiceList, Nat.zero_add, Nat.add_zero]
      have hle := forceChoice_clauseNode1_le hne l₂ B
      by_cases hev2 : Literal.eval (fun v => decide (B v = aTrue)) l₂ = true
      · simp [Clause.eval, hev2] at hle ⊢; omega
      · simp [Clause.eval, hev2] at hle ⊢; omega
    · simp [h2]

private theorem forceChoice_clauseNode3_le {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (l₁ l₂ l₃ : Literal ℕ) (B : Board ℕ α) :
    forceChoice (clauseNode3 aFalse aTrue l₁ l₂ l₃) B ≤
      if Clause.eval (fun v => decide (B v = aTrue)) [l₁, l₂, l₃] then 1 else 0 := by
  rw [clauseNode3, forceChoice_eq_lookup, lookupChild_cons]
  by_cases h1 : litToLetter aFalse aTrue l₁.2 = B l₁.1
  · have hev := eval_of_eq_litToLetter hne h1.symm
    simp [h1, hev, Clause.eval, forceSum, forceChoiceList]
  · simp only [h1, ↓reduceIte, lookupChild_cons]
    by_cases h2 : litToLetter aFalse aTrue (!l₁.2) = B l₁.1
    · simp only [h2, ↓reduceIte, forceSum, forceChoiceList, Nat.zero_add, Nat.add_zero]
      have hle := forceChoice_clauseNode2_le hne l₂ l₃ B
      rw [Clause.eval_cons]
      cases h23 : Clause.eval (fun v => decide (B v = aTrue)) [l₂, l₃] with
      | true => simp [h23] at hle ⊢; omega
      | false => simp [h23] at hle ⊢; omega
    · simp [h2]

/-- **Upper bound for arbitrary boards:** for ANY board `B : Board ℕ α` (even if `B` uses letters
outside `{aFalse, aTrue}`), evaluating `clauseToChoiceNode aFalse aTrue c` on `B` is bounded above
by the Boolean truth value of `c` under the induced assignment `v ↦ decide (B v = aTrue)`. -/
theorem forceChoice_clauseToChoiceNode_le {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) {c : Clause ℕ} (hlen : c.length ≤ 3)
    (B : Board ℕ α) :
    forceChoice (clauseToChoiceNode aFalse aTrue c) B ≤
      if c.eval (fun v => decide (B v = aTrue)) then 1 else 0 := by
  match c, hlen with
  | [], _ =>
    simp [clauseToChoiceNode, forceChoice_eq_lookup]
  | [l₁], _ =>
    simpa [clauseToChoiceNode, Clause.eval] using forceChoice_clauseNode1_le hne l₁ B
  | [l₁, l₂], _ =>
    simpa [clauseToChoiceNode] using forceChoice_clauseNode2_le hne l₁ l₂ B
  | [l₁, l₂, l₃], _ =>
    simpa [clauseToChoiceNode] using forceChoice_clauseNode3_le hne l₁ l₂ l₃ B

private theorem forceChoiceList_map_clauseToChoiceNode_le {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 3)
    (B : Board ℕ α) :
    forceChoiceList (φ.map (clauseToChoiceNode aFalse aTrue)) B ≤
      (φ.map fun c => if c.eval (fun v => decide (B v = aTrue)) then 1 else 0).sum := by
  induction φ with
  | nil => simp [forceChoiceList]
  | cons c rest ih =>
    simp only [List.map_cons, forceChoiceList, List.sum_cons]
    have hc := forceChoice_clauseToChoiceNode_le hne (hφ c List.mem_cons_self) B
    have hrest := ih fun d hd => hφ d (List.mem_cons_of_mem _ hd)
    omega

private theorem sum_ite_one_zero_le_length {β : Type*} (l : List β) (p : β → Bool) :
    (l.map fun x => if p x then 1 else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem all_eq_true_of_length_le_sum_ite {β : Type*} (l : List β) (p : β → Bool)
    (h : l.length ≤ (l.map fun x => if p x then 1 else 0).sum) :
    l.all p = true := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h
    have hrest_le := sum_ite_one_zero_le_length rest p
    cases hx : p x with
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      omega
    | true =>
      simp only [hx, ↓reduceIte] at h
      simp [hx, ih (by omega)]

private theorem forceChoiceList_map_clauseToChoiceNode_eq {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 3)
    (σ : ℕ → Bool) (hsat : φ.eval σ = true) :
    forceChoiceList (φ.map (clauseToChoiceNode aFalse aTrue))
        (fun v => litToLetter aFalse aTrue (σ v)) = φ.length := by
  induction φ with
  | nil => simp [forceChoiceList]
  | cons c rest ih =>
    simp only [CNF.eval_cons, Bool.and_eq_true] at hsat
    simp only [List.map_cons, forceChoiceList, List.length_cons]
    rw [forceChoice_clauseToChoiceNode_of_assignment hne (hφ c List.mem_cons_self) σ, hsat.1,
      ih (fun d hd => hφ d (List.mem_cons_of_mem _ hd)) hsat.2]
    simp [Nat.add_comm]

/-- On every width-3 formula, the raw reduction tree satisfies `F(T, B) ≤ φ.length` for all boards
`B`. -/
theorem forceSum_threeSATToSumChoiceRaw_le {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3)
    (B : Board ℕ α) :
    forceSum (threeSATToSumChoiceRaw aFalse aTrue φ).tree B ≤ φ.length := by
  simp only [threeSATToSumChoiceRaw, forceSum, Nat.zero_add]
  exact (forceChoiceList_map_clauseToChoiceNode_le hne φ hφ B).trans
    (sum_ite_one_zero_le_length φ _)

/-- **Correctness of the 3-SAT reduction (threshold form):**
`threeSATToSumChoice aFalse aTrue φ ∈ SumChoiceSat ℕ α ↔ φ ∈ ThreeSAT`. -/
theorem mem_sumChoiceSat_threeSATToSumChoice_iff {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (φ : CNF ℕ) :
    threeSATToSumChoice aFalse aTrue φ ∈ SumChoiceSat ℕ α ↔ φ ∈ ThreeSAT := by
  unfold threeSATToSumChoice
  by_cases hguard : isThreeCNF φ = true
  · have hwidth : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa [isThreeCNF, List.all_eq_true, decide_eq_true_eq] using hguard
    simp only [hguard, ↓reduceIte, SumChoiceSat, Set.mem_ofPred_eq, ThreeSAT]
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨hwidth, fun v => decide (B v = aTrue), ?_⟩
      simp only [threeSATToSumChoiceRaw, forceSum, Nat.zero_add] at hB
      have hle := forceChoiceList_map_clauseToChoiceNode_le hne φ hwidth B
      exact all_eq_true_of_length_le_sum_ite φ _ (hB.trans hle)
    · rintro ⟨_, σ, hσ⟩
      refine ⟨fun v => litToLetter aFalse aTrue (σ v), ?_⟩
      simp only [threeSATToSumChoiceRaw, forceSum, Nat.zero_add]
      rw [forceChoiceList_map_clauseToChoiceNode_eq hne φ hwidth σ hσ]
  · have hnotwidth : ¬ ∀ c ∈ φ, c.length ≤ 3 := by
      simpa [isThreeCNF, List.all_eq_true, decide_eq_true_eq] using hguard
    simp only [hguard, Bool.false_eq_true, ↓reduceIte, SumChoiceSat, Set.mem_ofPred_eq,
      ThreeSAT, forceSum_empty]
    constructor
    · rintro ⟨_, h⟩; omega
    · rintro ⟨hw, _⟩; exact absurd hw hnotwidth

/-- **Correctness of the 3-SAT reduction (exact-value form):**
`threeSATToSumChoice aFalse aTrue φ ∈ SumChoiceSatExact ℕ α ↔ φ ∈ ThreeSAT`. -/
theorem mem_sumChoiceSatExact_threeSATToSumChoice_iff {α : Type*} [DecidableEq α]
    {aFalse aTrue : α} (hne : aFalse ≠ aTrue) (φ : CNF ℕ) :
    threeSATToSumChoice aFalse aTrue φ ∈ SumChoiceSatExact ℕ α ↔ φ ∈ ThreeSAT := by
  rw [← mem_sumChoiceSat_threeSATToSumChoice_iff hne φ]
  unfold threeSATToSumChoice
  by_cases hguard : isThreeCNF φ = true
  · have hwidth : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa [isThreeCNF, List.all_eq_true, decide_eq_true_eq] using hguard
    simp only [hguard, ↓reduceIte, SumChoiceSatExact, SumChoiceSat, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, hB⟩; exact ⟨B, le_of_eq hB.symm⟩
    · rintro ⟨B, hB⟩
      have hle := forceSum_threeSATToSumChoiceRaw_le hne hwidth B
      exact ⟨B, Nat.le_antisymm hle hB⟩
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte, SumChoiceSatExact, SumChoiceSat,
      Set.mem_ofPred_eq, forceSum_empty]
    constructor
    · rintro ⟨_, h⟩; omega
    · rintro ⟨_, h⟩; omega

/-! ### Polynomial-Time Computability of the Reduction -/

section PolyTime

private theorem computableInPolyTime_sumNodeMk {α : Type} (encLetter : α ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × List (ChoiceNode ℕ α) => SumNode.mk p.1 p.2)
      (encPair encNat (encList (encChoiceNode encNat encLetter)))
      (encSumNode encNat encLetter) :=
  ComputableInPolyTime.of_eq fun p =>
    congrArg (frame (encNat p.1) ++ ·) (encodeChoiceNodeList_eq_encList encNat encLetter p.2)

private theorem computableInPolyTime_choiceNodeMk {α : Type} (encLetter : α ↪ List Bool) :
    ComputableInPolyTime
      (fun p : ℕ × List (α × SumNode ℕ α) => ChoiceNode.mk p.1 p.2)
      (encPair encNat (encList (encPair encLetter (encSumNode encNat encLetter))))
      (encChoiceNode encNat encLetter) :=
  ComputableInPolyTime.of_eq fun p =>
    congrArg (frame (encNat p.1) ++ ·) (encodeLetterList_eq_encList encNat encLetter p.2)

private theorem computableInPolyTime_instMk {α : Type} (encLetter : α ↪ List Bool) :
    ComputableInPolyTime
      (fun p : SumNode ℕ α × ℕ => SumChoiceSatInstance.mk p.1 p.2)
      (encPair (encSumNode encNat encLetter) encNat)
      (encSumChoiceSatInstance encNat encLetter) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_sumNodeMk' {γ α : Type} {encIn : γ ↪ List Bool}
    (encLetter : α ↪ List Bool) {pts : γ → ℕ} {ch : γ → List (ChoiceNode ℕ α)}
    (hpts : ComputableInPolyTime pts encIn encNat)
    (hch : ComputableInPolyTime ch encIn (encList (encChoiceNode encNat encLetter))) :
    ComputableInPolyTime (fun x => SumNode.mk (pts x) (ch x))
      encIn (encSumNode encNat encLetter) :=
  (computableInPolyTime_sumNodeMk encLetter).comp' (hpts.prod hch)

private theorem computableInPolyTime_choiceNodeMk' {γ α : Type} {encIn : γ ↪ List Bool}
    (encLetter : α ↪ List Bool) {cell : γ → ℕ} {ch : γ → List (α × SumNode ℕ α)}
    (hcell : ComputableInPolyTime cell encIn encNat)
    (hch : ComputableInPolyTime ch encIn
      (encList (encPair encLetter (encSumNode encNat encLetter)))) :
    ComputableInPolyTime (fun x => ChoiceNode.mk (cell x) (ch x))
      encIn (encChoiceNode encNat encLetter) :=
  (computableInPolyTime_choiceNodeMk encLetter).comp' (hcell.prod hch)

private theorem computableInPolyTime_instMk' {γ α : Type} {encIn : γ ↪ List Bool}
    (encLetter : α ↪ List Bool) {t : γ → SumNode ℕ α} {m : γ → ℕ}
    (ht : ComputableInPolyTime t encIn (encSumNode encNat encLetter))
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => SumChoiceSatInstance.mk (t x) (m x))
      encIn (encSumChoiceSatInstance encNat encLetter) :=
  (computableInPolyTime_instMk encLetter).comp' (ht.prod hm)

private theorem computableInPolyTime_litToLetter {α : Type} (encLetter : α ↪ List Bool)
    (aFalse aTrue : α) :
    ComputableInPolyTime (litToLetter aFalse aTrue) encBool encLetter :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_clauseNode1' {γ α : Type} {encIn : γ ↪ List Bool}
    (encLetter : α ↪ List Bool) (aFalse aTrue : α) {l : γ → Literal ℕ}
    (hl : ComputableInPolyTime l encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => clauseNode1 aFalse aTrue (l x))
      encIn (encChoiceNode encNat encLetter) := by
  have hvar : ComputableInPolyTime (fun x => (l x).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp' hl
  have hb : ComputableInPolyTime (fun x => (l x).2) encIn encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp' hl
  have hpol : ComputableInPolyTime (fun x => litToLetter aFalse aTrue (l x).2) encIn encLetter :=
    (computableInPolyTime_litToLetter encLetter aFalse aTrue).comp' hb
  have hleaf : ComputableInPolyTime (fun _ : γ => (SumNode.mk 1 [] : SumNode ℕ α))
      encIn (encSumNode encNat encLetter) := ComputableInPolyTime.const (SumNode.mk 1 [])
  have hnil : ComputableInPolyTime (fun _ : γ => ([] : List (α × SumNode ℕ α)))
      encIn (encList (encPair encLetter (encSumNode encNat encLetter))) :=
    ComputableInPolyTime.const []
  exact computableInPolyTime_choiceNodeMk' encLetter hvar ((hpol.prod hleaf).cons' hnil)

private theorem computableInPolyTime_clauseNode2' {γ α : Type} {encIn : γ ↪ List Bool}
    (encLetter : α ↪ List Bool) (aFalse aTrue : α) {l₁ l₂ : γ → Literal ℕ}
    (hl₁ : ComputableInPolyTime l₁ encIn (encPair encNat encBool))
    (hl₂ : ComputableInPolyTime l₂ encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => clauseNode2 aFalse aTrue (l₁ x) (l₂ x))
      encIn (encChoiceNode encNat encLetter) := by
  have hvar1 : ComputableInPolyTime (fun x => (l₁ x).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp' hl₁
  have hb1 : ComputableInPolyTime (fun x => (l₁ x).2) encIn encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp' hl₁
  have hlit1 : ComputableInPolyTime (fun x => litToLetter aFalse aTrue (l₁ x).2)
      encIn encLetter := (computableInPolyTime_litToLetter encLetter aFalse aTrue).comp' hb1
  have hlit1Not : ComputableInPolyTime (fun x => litToLetter aFalse aTrue (!(l₁ x).2))
      encIn encLetter :=
    (computableInPolyTime_litToLetter encLetter aFalse aTrue).comp'
      (ComputableInPolyTime.bool_not.comp' hb1)
  have hchild := computableInPolyTime_clauseNode1' encLetter aFalse aTrue hl₂
  have hnilCN : ComputableInPolyTime (fun _ : γ => ([] : List (ChoiceNode ℕ α)))
      encIn (encList (encChoiceNode encNat encLetter)) := ComputableInPolyTime.const []
  have hzero : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 0
  have hsubSum := computableInPolyTime_sumNodeMk' encLetter hzero (hchild.cons' hnilCN)
  have hleaf : ComputableInPolyTime (fun _ : γ => (SumNode.mk 1 [] : SumNode ℕ α))
      encIn (encSumNode encNat encLetter) := ComputableInPolyTime.const (SumNode.mk 1 [])
  have hnilE : ComputableInPolyTime (fun _ : γ => ([] : List (α × SumNode ℕ α)))
      encIn (encList (encPair encLetter (encSumNode encNat encLetter))) :=
    ComputableInPolyTime.const []
  exact computableInPolyTime_choiceNodeMk' encLetter hvar1
    ((hlit1.prod hleaf).cons' ((hlit1Not.prod hsubSum).cons' hnilE))

private theorem computableInPolyTime_clauseNode3' {γ α : Type} {encIn : γ ↪ List Bool}
    (encLetter : α ↪ List Bool) (aFalse aTrue : α) {l₁ l₂ l₃ : γ → Literal ℕ}
    (hl₁ : ComputableInPolyTime l₁ encIn (encPair encNat encBool))
    (hl₂ : ComputableInPolyTime l₂ encIn (encPair encNat encBool))
    (hl₃ : ComputableInPolyTime l₃ encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => clauseNode3 aFalse aTrue (l₁ x) (l₂ x) (l₃ x))
      encIn (encChoiceNode encNat encLetter) := by
  have hvar1 : ComputableInPolyTime (fun x => (l₁ x).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp' hl₁
  have hb1 : ComputableInPolyTime (fun x => (l₁ x).2) encIn encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp' hl₁
  have hlit1 : ComputableInPolyTime (fun x => litToLetter aFalse aTrue (l₁ x).2)
      encIn encLetter := (computableInPolyTime_litToLetter encLetter aFalse aTrue).comp' hb1
  have hlit1Not : ComputableInPolyTime (fun x => litToLetter aFalse aTrue (!(l₁ x).2))
      encIn encLetter :=
    (computableInPolyTime_litToLetter encLetter aFalse aTrue).comp'
      (ComputableInPolyTime.bool_not.comp' hb1)
  have hchild := computableInPolyTime_clauseNode2' encLetter aFalse aTrue hl₂ hl₃
  have hnilCN : ComputableInPolyTime (fun _ : γ => ([] : List (ChoiceNode ℕ α)))
      encIn (encList (encChoiceNode encNat encLetter)) := ComputableInPolyTime.const []
  have hzero : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 0
  have hsubSum := computableInPolyTime_sumNodeMk' encLetter hzero (hchild.cons' hnilCN)
  have hleaf : ComputableInPolyTime (fun _ : γ => (SumNode.mk 1 [] : SumNode ℕ α))
      encIn (encSumNode encNat encLetter) := ComputableInPolyTime.const (SumNode.mk 1 [])
  have hnilE : ComputableInPolyTime (fun _ : γ => ([] : List (α × SumNode ℕ α)))
      encIn (encList (encPair encLetter (encSumNode encNat encLetter))) :=
    ComputableInPolyTime.const []
  exact computableInPolyTime_choiceNodeMk' encLetter hvar1
    ((hlit1.prod hleaf).cons' ((hlit1Not.prod hsubSum).cons' hnilE))

/-- Translating a clause into its 1-, 2-, or 3-layer `ChoiceNode` gadget is polynomial-time. -/
theorem computableInPolyTime_clauseToChoiceNode {α : Type} (encLetter : α ↪ List Bool)
    (aFalse aTrue : α) :
    ComputableInPolyTime (clauseToChoiceNode aFalse aTrue)
      (encList (encPair encNat encBool)) (encChoiceNode encNat encLetter) := by
  have htail : ComputableInPolyTime (List.tail (α := Literal ℕ))
      (encList (encPair encNat encBool)) (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.listTail (encPair encNat encBool)
  have htail2 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.tail)
      (encList (encPair encNat encBool)) (encList (encPair encNat encBool)) :=
    htail.comp' htail
  have hhead : ComputableInPolyTime (fun c : Clause ℕ => c.headD (0, false))
      (encList (encPair encNat encBool)) (encPair encNat encBool) :=
    ComputableInPolyTime.headD (encA := encPair encNat encBool)
      (encL := encList (encPair encNat encBool)) (0, false)
  have hl1 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.headD (0, false))
      (encList (encPair encNat encBool)) (encPair encNat encBool) := hhead.comp' htail
  have hl2 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.tail.headD (0, false))
      (encList (encPair encNat encBool)) (encPair encNat encBool) := hhead.comp' htail2
  have hemp0 : ComputableInPolyTime (fun c : Clause ℕ => c.isEmpty)
      (encList (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)
  have hemp1 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.isEmpty)
      (encList (encPair encNat encBool)) encBool :=
    hemp0.comp' htail
  have hemp2 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.tail.isEmpty)
      (encList (encPair encNat encBool)) encBool :=
    hemp0.comp' htail2
  have hb0 : ComputableInPolyTime (fun _ : Clause ℕ => ChoiceNode.mk (α := α) 0 [])
      (encList (encPair encNat encBool)) (encChoiceNode encNat encLetter) :=
    ComputableInPolyTime.const _
  have hb1 := computableInPolyTime_clauseNode1' encLetter aFalse aTrue hhead
  have hb2 := computableInPolyTime_clauseNode2' encLetter aFalse aTrue hhead hl1
  have hb3 := computableInPolyTime_clauseNode3' encLetter aFalse aTrue hhead hl1 hl2
  exact hemp0.ite' hb0 (hemp1.ite' hb1 (hemp2.ite' hb2 hb3))

/-- Checking the 3-CNF clause-width bound `isThreeCNF` is polynomial-time. -/
theorem computableInPolyTime_isThreeCNF :
    ComputableInPolyTime isThreeCNF encCNF encBool := by
  have hlen : ComputableInPolyTime (fun c : Clause ℕ => c.length)
      (encList (encPair encNat encBool)) encUnary :=
    ComputableInPolyTime.length_list (encPair encNat encBool)
  have hle3 : ComputableInPolyTime (fun c : Clause ℕ => decide (c.length ≤ 3))
      (encList (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.unary_le' hlen (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.allWith
    (hle3.comp' (ComputableInPolyTime.snd encBool (encList (encPair encNat encBool))))
    (ComputableInPolyTime.const true)
    ComputableInPolyTime.id'

/-- **Polynomial-time computability of the 3-SAT reduction:** `threeSATToSumChoice aFalse aTrue`
runs in polynomial time from `encCNF` to `encSumChoiceSatInstance encNat encLetter`. -/
theorem computableInPolyTime_threeSATToSumChoice {α : Type} (encLetter : α ↪ List Bool)
    (aFalse aTrue : α) :
    ComputableInPolyTime (threeSATToSumChoice aFalse aTrue)
      encCNF (encSumChoiceSatInstance encNat encLetter) := by
  have hmap : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.map (clauseToChoiceNode aFalse aTrue))
      encCNF (encList (encChoiceNode encNat encLetter)) :=
    ComputableInPolyTime.mapWith
      ((computableInPolyTime_clauseToChoiceNode encLetter aFalse aTrue).comp'
        (ComputableInPolyTime.snd encBool (encList (encPair encNat encBool))))
      (ComputableInPolyTime.const true)
      ComputableInPolyTime.id'
  have hzero : ComputableInPolyTime (fun _ : CNF ℕ => (0 : ℕ)) encCNF encNat :=
    ComputableInPolyTime.const 0
  have htree := computableInPolyTime_sumNodeMk' encLetter hzero hmap
  have hthresh : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.length_list (encList (encPair encNat encBool)))
  have hraw := computableInPolyTime_instMk' encLetter htree hthresh
  have hbad : ComputableInPolyTime
      (fun _ : CNF ℕ => (SumChoiceSatInstance.mk SumNode.empty 1 : SumChoiceSatInstance ℕ α))
      encCNF (encSumChoiceSatInstance encNat encLetter) :=
    ComputableInPolyTime.const (SumChoiceSatInstance.mk SumNode.empty 1)
  exact computableInPolyTime_isThreeCNF.ite' hraw hbad

end PolyTime

/-! ### Theorem 2: NP-Hardness of Sum/Choice Tree Satisfiability -/

/-- Polynomial-time Karp reduction from `Cslib.Complexity.ThreeSAT` to `SumChoiceSat ℕ α` for any
encoded alphabet `α` containing two distinct letters `aFalse ≠ aTrue`. -/
theorem polyTimeReducible_threeSAT_sumChoiceSat {α : Type} [DecidableEq α]
    (encLetter : α ↪ List Bool) {aFalse aTrue : α} (hne : aFalse ≠ aTrue) :
    PolyTimeReducible encCNF (encSumChoiceSatInstance encNat encLetter)
      ThreeSAT (SumChoiceSat ℕ α) :=
  ⟨threeSATToSumChoice aFalse aTrue,
   computableInPolyTime_threeSATToSumChoice encLetter aFalse aTrue,
   fun φ => (mem_sumChoiceSat_threeSATToSumChoice_iff hne φ).symm⟩

/-- Polynomial-time Karp reduction from `Cslib.Complexity.ThreeSAT` to `SumChoiceSatExact ℕ α`. -/
theorem polyTimeReducible_threeSAT_sumChoiceSatExact {α : Type} [DecidableEq α]
    (encLetter : α ↪ List Bool) {aFalse aTrue : α} (hne : aFalse ≠ aTrue) :
    PolyTimeReducible encCNF (encSumChoiceSatInstance encNat encLetter)
      ThreeSAT (SumChoiceSatExact ℕ α) :=
  ⟨threeSATToSumChoice aFalse aTrue,
   computableInPolyTime_threeSATToSumChoice encLetter aFalse aTrue,
   fun φ => (mem_sumChoiceSatExact_threeSATToSumChoice_iff hne φ).symm⟩

/-- **Theorem 2 (general alphabet form):** for any encoded alphabet `α` with at least two distinct
letters, `SumChoiceSat ℕ α` is NP-hard. -/
theorem sumChoiceSat_npHard_of_ne {α : Type} [DecidableEq α]
    (encLetter : α ↪ List Bool) {aFalse aTrue : α} (hne : aFalse ≠ aTrue) :
    NPHard (encSumChoiceSatInstance encNat encLetter) (SumChoiceSat ℕ α) :=
  ThreeSAT_npHard.trans (polyTimeReducible_threeSAT_sumChoiceSat encLetter hne)

/-- **Theorem 2 (general alphabet, exact-value form):** for any encoded alphabet `α` with at least
two distinct letters, `SumChoiceSatExact ℕ α` is NP-hard. -/
theorem sumChoiceSatExact_npHard_of_ne {α : Type} [DecidableEq α]
    (encLetter : α ↪ List Bool) {aFalse aTrue : α} (hne : aFalse ≠ aTrue) :
    NPHard (encSumChoiceSatInstance encNat encLetter) (SumChoiceSatExact ℕ α) :=
  ThreeSAT_npHard.trans (polyTimeReducible_threeSAT_sumChoiceSatExact encLetter hne)

/-- **Theorem 2 (`Sum/Choice Satisfiability is NP-Hard`, Boolean alphabet):**
determining whether `∃ B : Board ℕ Bool, S_high ≤ F(T, B)` is NP-hard. -/
theorem sumChoiceSat_npHard :
    NPHard (encSumChoiceSatInstance encNat encBool) (SumChoiceSat ℕ Bool) :=
  sumChoiceSat_npHard_of_ne encBool (by decide : (false : Bool) ≠ true)

/-- **Theorem 2 (`Sum/Choice Satisfiability is NP-Hard`, exact-score Boolean form):**
determining whether `∃ B : Board ℕ Bool, F(T, B) = m` is NP-hard. -/
theorem sumChoiceSatExact_npHard :
    NPHard (encSumChoiceSatInstance encNat encBool) (SumChoiceSatExact ℕ Bool) :=
  sumChoiceSatExact_npHard_of_ne encBool (by decide : (false : Bool) ≠ true)

/-- **Theorem 2 (`Sum/Choice Satisfiability is NP-Hard`, 26-letter Boggle alphabet):**
determining whether `∃ B : Board ℕ BoggleLetter, S_high ≤ F(T, B)` is NP-hard. -/
theorem sumChoiceSatBoggle_npHard :
    NPHard (encSumChoiceSatInstance encNat encBoggleLetter) (SumChoiceSat ℕ BoggleLetter) :=
  sumChoiceSat_npHard_of_ne encBoggleLetter (by decide : (0 : BoggleLetter) ≠ 1)

/-- **Theorem 2 (exact-score 26-letter Boggle alphabet form):**
determining whether `∃ B : Board ℕ BoggleLetter, F(T, B) = m` is NP-hard. -/
theorem sumChoiceSatExactBoggle_npHard :
    NPHard (encSumChoiceSatInstance encNat encBoggleLetter) (SumChoiceSatExact ℕ BoggleLetter) :=
  sumChoiceSatExact_npHard_of_ne encBoggleLetter (by decide : (0 : BoggleLetter) ≠ 1)

/-! ### Non-Vacuity Witnesses for the 3-SAT Reduction -/

/-- Concrete satisfiable 3-CNF instance `(x₀ ∨ ¬x₁ ∨ x₂) ∧ (¬x₀ ∨ x₁) ∧ (x₂)` exercising all
three gadget layers (1-, 2-, and 3-literal clauses). -/
@[expose] def exSat3CNF : CNF ℕ :=
  [ [(0, true), (1, false), (2, true)], [(0, false), (1, true)], [(2, true)] ]

/-- Concrete unsatisfiable 3-CNF instance `(x₀) ∧ (¬x₀)`. -/
@[expose] def exUnsat3CNF : CNF ℕ :=
  [ [(0, true)], [(0, false)] ]

/-- Non-vacuity positive witness: `threeSATToSumChoice` maps `exSat3CNF` into both
`SumChoiceSat ℕ Bool` and `SumChoiceSat ℕ BoggleLetter`. -/
theorem example_3sat_reduction_sat :
    threeSATToSumChoice false true exSat3CNF ∈ SumChoiceSat ℕ Bool ∧
    threeSATToSumChoice (0 : BoggleLetter) 1 exSat3CNF ∈ SumChoiceSat ℕ BoggleLetter := by
  have h3sat : exSat3CNF ∈ ThreeSAT := by
    refine ⟨by decide, fun _ => true, by decide⟩
  exact ⟨(mem_sumChoiceSat_threeSATToSumChoice_iff (by decide) exSat3CNF).2 h3sat,
    (mem_sumChoiceSat_threeSATToSumChoice_iff (by decide) exSat3CNF).2 h3sat⟩

/-- Non-vacuity negative witness: `threeSATToSumChoice` maps `exUnsat3CNF` outside
`SumChoiceSat ℕ Bool` and `SumChoiceSat ℕ BoggleLetter`. -/
theorem example_3sat_reduction_unsat :
    threeSATToSumChoice false true exUnsat3CNF ∉ SumChoiceSat ℕ Bool ∧
    threeSATToSumChoice (0 : BoggleLetter) 1 exUnsat3CNF ∉ SumChoiceSat ℕ BoggleLetter := by
  have hunsat : exUnsat3CNF ∉ ThreeSAT := by
    rintro ⟨_, σ, hσ⟩
    simp [exUnsat3CNF, CNF.eval, Clause.eval, Literal.eval] at hσ
  exact ⟨fun h => hunsat ((mem_sumChoiceSat_threeSATToSumChoice_iff (by decide) _).1 h),
    fun h => hunsat ((mem_sumChoiceSat_threeSATToSumChoice_iff (by decide) _).1 h)⟩

end Papers.arxiv_2507_02117
