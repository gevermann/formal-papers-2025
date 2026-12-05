module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Recursive
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tseitin Elementary Quadratic System Definitions and Soundness for `ETR`

Defines the elementary quadratic (`ElemEq`) and bilinear (`BilinEq`) equation types, term token
stream inspection helpers (`termToken_ofFin_const`, `termToken_ofFin_var`, `termToken_ofFin_add`,
`termToken_ofFin_mul`, `formulaToken_encodeTerms_false`, `formulaToken_encodeTerms_eqZero`,
`formulaToken_encodeTerms_ltZero`, `formulaToken_encodeTerms_not`, `formulaToken_encodeTerms_and`,
`formulaToken_encodeTerms_or`), the fixed-block Tseitin encoding `etrToElemEqs`, Horner
binary-expansion lemmas, and Stage A soundness (`formula_eval_of_elemEqs`) for Proposition 1
(`theo:Nash-ExistRCom`).
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Cslib.Logic.RealArithmetic
open Turing.MultiTapeTM

/-! ### 1. Elementary Quadratic and Bilinear Equation Types -/

/-- An elementary quadratic equation over `ℕ`-indexed real variables:
either a 3-variable affine equation `a*y_i + b*y_j + c*y_k + d = 0` or a product equation
`y_k - y_i * y_j = 0`. -/
inductive ElemEq where
  /-- Affine relation `a * y i + b * y j + c * y k + d = 0`. -/
  | lin3 (a b c d : ℤ) (i j k : ℕ)
  /-- Product relation `y k - y i * y j = 0`. -/
  | mul (k i j : ℕ)
  deriving DecidableEq

/-- Real evaluation of an elementary quadratic equation. -/
@[expose] def ElemEq.eval (y : ℕ → ℝ) : ElemEq → ℝ
  | .lin3 a b c d i j k => (a : ℝ) * y i + (b : ℝ) * y j + (c : ℝ) * y k + (d : ℝ)
  | .mul k i j => y k - y i * y j

/-- Raw representation of `ElemEq` for polynomial-time encoding. -/
abbrev ElemEqRaw := (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℕ × ℕ) × ℕ)) ⊕ ((ℕ × ℕ) × ℕ)

/-- Convert an `ElemEq` to its sum-of-products raw encoding form. -/
@[expose] def ElemEq.toRaw : ElemEq → ElemEqRaw
  | .lin3 a b c d i j k => .inl (((a, b), (c, d)), ((i, j), k))
  | .mul k i j => .inr ((k, i), j)

/-- Inverse of `ElemEq.toRaw`. -/
@[expose] def ElemEq.ofRaw : ElemEqRaw → ElemEq
  | .inl (((a, b), (c, d)), ((i, j), k)) => .lin3 a b c d i j k
  | .inr ((k, i), j) => .mul k i j

/-- Binary encoding of `ElemEq` via binary integers and binary variable indices. -/
@[expose] def encElemEq : ElemEq ↪ List Bool :=
  ⟨fun e =>
      (encSum
        (encPair (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
          (encPair (encPair encNat encNat) encNat))
        (encPair (encPair encNat encNat) encNat)) e.toRaw,
    fun e₁ e₂ h => by
      have hraw := (encSum _ _).injective h
      cases e₁ <;> cases e₂ <;>
        simp only [ElemEq.toRaw, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hraw
      · rcases hraw with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩; rfl
      · rcases hraw with ⟨⟨rfl, rfl⟩, rfl⟩; rfl⟩

/-- A single bilinear term `c * p? * q?` over variables `p, q : ℕ → ℝ`. -/
abbrev BilinTerm := ℤ × (Option ℕ × Option ℕ)

/-- A bilinear equation `∑ t ∈ eq, t.eval p q = 0`. -/
abbrev BilinEq := List BilinTerm

/-- Encoding of a bilinear term with binary integer coefficient and binary optional indices. -/
abbrev encBilinTerm : BilinTerm ↪ List Bool :=
  encPair encIntBin (encPair (encOption encNat) (encOption encNat))

/-- Encoding of a bilinear equation as a framed list of bilinear terms. -/
abbrev encBilinEq : BilinEq ↪ List Bool := encList encBilinTerm

/-- Evaluate a single bilinear term at `(p, q)`. -/
@[expose] def evalBilinTerm (p q : ℕ → ℝ) (t : BilinTerm) : ℝ :=
  (t.1 : ℝ) * (match t.2.1 with | some α => p α | none => 1) *
    (match t.2.2 with | some β => q β | none => 1)

/-- Evaluate a bilinear equation at `(p, q)`. -/
@[expose] def evalBilinEq (p q : ℕ → ℝ) (eq : BilinEq) : ℝ :=
  (eq.map (evalBilinTerm p q)).sum

/-! ### 2. Term Token Stream Inspection and Subtree Child Indices -/

/-- Arity of a decoded real-arithmetic term token (`0` for constants/variables, `2` for `+`/`*`). -/
@[expose] def termTokenArity : TermToken → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 2

/-- `TermToken.ofFin` on a constant token. -/
theorem termToken_ofFin_const {n : ℕ} (z : ℤ) :
    TermToken.ofFin (n := n) (.inl z) = .inl z := rfl

/-- `TermToken.ofFin` on a variable token. -/
theorem termToken_ofFin_var {n : ℕ} (k : Fin n) :
    TermToken.ofFin (.inr (.inl k)) = .inr (.inl k.1) := rfl

/-- `TermToken.ofFin` on an addition token. -/
theorem termToken_ofFin_add {n : ℕ} :
    TermToken.ofFin (n := n) (.inr (.inr (.inl ()))) = .inr (.inr (.inl ())) := rfl

/-- `TermToken.ofFin` on a multiplication token. -/
theorem termToken_ofFin_mul {n : ℕ} :
    TermToken.ofFin (n := n) (.inr (.inr (.inr ()))) = .inr (.inr (.inr ())) := rfl

/-- `FormulaToken.encodeTerms` on a falsity token. -/
theorem formulaToken_encodeTerms_false {n : ℕ} :
    FormulaToken.encodeTerms (n := n) (.inl ()) = .inl () := rfl

/-- `FormulaToken.encodeTerms` on an equality-to-zero token. -/
theorem formulaToken_encodeTerms_eqZero {n : ℕ} (t : Term n) :
    FormulaToken.encodeTerms (.inr (.inl t)) = .inr (.inl (encTerm n t)) := rfl

/-- `FormulaToken.encodeTerms` on a strict-inequality token. -/
theorem formulaToken_encodeTerms_ltZero {n : ℕ} (t : Term n) :
    FormulaToken.encodeTerms (.inr (.inr (.inl t))) = .inr (.inr (.inl (encTerm n t))) := rfl

/-- `FormulaToken.encodeTerms` on a negation token. -/
theorem formulaToken_encodeTerms_not {n : ℕ} :
    FormulaToken.encodeTerms (n := n) (.inr (.inr (.inr (.inl ())))) =
      .inr (.inr (.inr (.inl ()))) := rfl

/-- `FormulaToken.encodeTerms` on a conjunction token. -/
theorem formulaToken_encodeTerms_and {n : ℕ} :
    FormulaToken.encodeTerms (n := n) (.inr (.inr (.inr (.inr (.inl ()))))) =
      .inr (.inr (.inr (.inr (.inl ())))) := rfl

/-- `FormulaToken.encodeTerms` on a disjunction token. -/
theorem formulaToken_encodeTerms_or {n : ℕ} :
    FormulaToken.encodeTerms (n := n) (.inr (.inr (.inr (.inr (.inr ()))))) =
      .inr (.inr (.inr (.inr (.inr ())))) := rfl

private theorem termTokenArity_ofFin {n : ℕ} (tok : ℤ ⊕ Fin n ⊕ Unit ⊕ Unit) :
    termTokenArity (TermToken.ofFin tok) = encTerm_arity n tok := by
  rcases tok with _ | (_ | (_ | _)) <;> rfl

private theorem termForest_map_ofFin {n roots : ℕ}
    (toks : List (ℤ ⊕ Fin n ⊕ Unit ⊕ Unit)) :
    RecursiveEncoding.Forest termTokenArity roots (toks.map TermToken.ofFin) ↔
      RecursiveEncoding.Forest (encTerm_arity n) roots toks := by
  induction toks generalizing roots with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil
  | cons tok toks ih =>
    simp only [List.map_cons]
    constructor
    · intro h; cases h with
      | cons h => rw [termTokenArity_ofFin] at h; exact .cons (ih.mp h)
    · intro h; cases h with
      | cons h => apply RecursiveEncoding.Forest.cons; rw [termTokenArity_ofFin]; exact ih.mpr h

/-- Decoded prefix token stream of a term word (empty if malformed). -/
@[expose] def termWordTokens (tw : List Bool) : List TermToken :=
  (termTokensDecoder.decode tw).getD []

/-- Decoding `encTerm n t` recovers the prefix token stream mapped via `TermToken.ofFin`. -/
theorem termWordTokens_encTerm {n : ℕ} (t : Term n) :
    termWordTokens (encTerm n t) = (encTerm_tokens n t).map TermToken.ofFin := by
  rw [termWordTokens, termTokensDecoder_decode_encTerm, Option.getD_some]

/-- The decoded term token count never exceeds the bit-length of the term word. -/
theorem termWordTokens_length_le (tw : List Bool) :
    (termWordTokens tw).length ≤ tw.length := by
  cases h : termTokensDecoder.decode tw with
  | none => simp [termWordTokens, h]
  | some toks =>
    rw [termWordTokens, h, Option.getD_some]
    have hword := (termTokensDecoder.decode_eq_some_iff _ _).mp h
    rw [← hword]
    exact SizedListEncoding.length_le (encA := encTermToken) (encL := encList encTermToken) toks

/-- Any constant token inside a decoded term word has bit-length strictly below `tw.length`. -/
theorem termTokenConst_bits_length_lt {tw : List Bool} {toks : List TermToken} {z : ℤ}
    (h : termTokensDecoder.decode tw = some toks) (hz : Sum.inl z ∈ toks) :
    z.natAbs.bits.length < tw.length := by
  rw [← (termTokensDecoder.decode_eq_some_iff _ _).mp h]
  have hlen := SizedListEncoding.length_elem_le (encA := encTermToken)
    (encL := encList encTermToken) toks (.inl z) hz
  change (false :: decide (z < 0) :: z.natAbs.bits).length ≤
    (encList encTermToken toks).length at hlen
  simp only [List.length_cons] at hlen
  omega

/-- Subtree token count starting at `idx` in a term word. -/
@[expose] def termSubtreeSizeAt (tw : List Bool) (idx : ℕ) : Option ℕ :=
  (RecursiveEncoding.splitTree termTokenArity ((termWordTokens tw).drop idx)).map fun s =>
    s.1.length

/-- Subtree span at the start of an encoded term token block equals its token length. -/
theorem termSubtreeSizeAt_of_prefix {n : ℕ} {tw : List Bool} (t : Term n)
    (before after : List TermToken)
    (h : termWordTokens tw = before ++ ((encTerm_tokens n t).map TermToken.ofFin ++ after)) :
    termSubtreeSizeAt tw before.length = some (encTerm_tokens n t).length := by
  have htree := (termForest_map_ofFin (encTerm_tokens n t)).mpr (encTerm_tokens_forest n t)
  rw [termSubtreeSizeAt, h, List.drop_left, RecursiveEncoding.splitTree_append htree,
    Option.map_some, List.length_map]

/-- Immediate child token indices of node `idx` in a term word. -/
@[expose] def termWordChildIndices (tw : List Bool) (idx : ℕ) : List ℕ :=
  let arity := termTokenArity ((termWordTokens tw).getD idx (.inl 0))
  let first := idx + 1
  if arity = 2 then
    (termSubtreeSizeAt tw first).elim [] fun span => [first, first + span]
  else []

/-- Child indices of an encoded term token block match its immediate left/right subterms. -/
theorem termWordChildIndices_of_prefix {n : ℕ} {tw : List Bool} (t : Term n)
    (before after : List TermToken)
    (h : termWordTokens tw = before ++ ((encTerm_tokens n t).map TermToken.ofFin ++ after)) :
    termWordChildIndices tw before.length =
      match t with
      | .add l _ | .mul l _ => [before.length + 1, before.length + 1 + (encTerm_tokens n l).length]
      | _ => [] := by
  have hget : ∀ {tok : TermToken} {rest : List TermToken},
      termWordTokens tw = before ++ tok :: rest →
      (termWordTokens tw).getD before.length (.inl 0) = tok := fun heq => by
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  cases t with
  | const z | var k =>
    simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
    rw [termWordChildIndices, hget h]
    rfl
  | add l r =>
    simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
      List.cons_append, List.append_assoc, termToken_ofFin_add] at h
    have hspan := termSubtreeSizeAt_of_prefix (tw := tw) l (before ++ [.inr (.inr (.inl ()))])
      ((encTerm_tokens n r).map TermToken.ofFin ++ after)
      (by simpa only [List.append_assoc, List.singleton_append] using h)
    simp only [List.length_append, List.length_singleton] at hspan
    rw [termWordChildIndices, hget h]
    simp [termTokenArity, hspan]
  | mul l r =>
    simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
      List.cons_append, List.append_assoc, termToken_ofFin_mul] at h
    have hspan := termSubtreeSizeAt_of_prefix (tw := tw) l (before ++ [.inr (.inr (.inr ()))])
      ((encTerm_tokens n r).map TermToken.ofFin ++ after)
      (by simpa only [List.append_assoc, List.singleton_append] using h)
    simp only [List.length_append, List.length_singleton] at hspan
    rw [termWordChildIndices, hget h]
    simp [termTokenArity, hspan]

/-! ### 3. Stage A: Fixed-Block Tseitin Reduction to Elementary Quadratic Equations -/

/-- Block scale `B := word.length + 1` for the fixed-layout Tseitin variables. -/
@[expose] def etrBlock (word : List Bool) : ℕ := word.length + 1

/-- Constant-zero sentinel variable index. -/
@[expose] def varZ0 (B : ℕ) : ℕ := B

/-- Gate variable index: `slot ∈ {0, …, 9}` for formula gate `g < B`. -/
@[expose] def varGate (B g slot : ℕ) : ℕ := B + 1 + 10 * g + slot

/-- Term AST node value variable for gate `g < B`, term token `t < B`. -/
@[expose] def varTerm (B g t : ℕ) : ℕ := 11 * B + 1 + g * B + t

/-- Horner binary-expansion variable for gate `g < B`, term token `t < B`, bit position `k ≤ B`. -/
@[expose] def varHorner (B g t k : ℕ) : ℕ :=
  11 * B + 1 + B * B + (g * B + t) * (B + 1) + k

/-- Total number of Tseitin variables for `word`. -/
@[expose] def etrNumVars (word : List Bool) : ℕ :=
  let B := etrBlock word
  11 * B + 1 + B * B + B * B * (B + 1)

/-- The constant-zero sentinel index lies below `etrNumVars word`. -/
theorem varZ0_lt (word : List Bool) : varZ0 (etrBlock word) < etrNumVars word := by
  unfold varZ0 etrNumVars etrBlock; nlinarith

/-- Any gate variable index with `g < B` and `slot < 10` lies below `etrNumVars word`. -/
theorem varGate_lt {word : List Bool} {g slot : ℕ} (hg : g < etrBlock word)
    (hs : slot < 10) : varGate (etrBlock word) g slot < etrNumVars word := by
  unfold varGate etrNumVars etrBlock at *; nlinarith

/-- Any term variable index with `g, t < B` lies below `etrNumVars word`. -/
theorem varTerm_lt {word : List Bool} {g t : ℕ} (hg : g < etrBlock word)
    (ht : t < etrBlock word) : varTerm (etrBlock word) g t < etrNumVars word := by
  unfold varTerm etrNumVars etrBlock at *
  set B := word.length + 1
  have h1 : g * B + t < B * B := by
    calc g * B + t < g * B + B := Nat.add_lt_add_left ht _
      _ = (g + 1) * B := by ring
      _ ≤ B * B := Nat.mul_le_mul_right _ hg
  nlinarith

/-- Any Horner variable index with `g, t < B` and `k ≤ B` lies below `etrNumVars word`. -/
theorem varHorner_lt {word : List Bool} {g t k : ℕ} (hg : g < etrBlock word)
    (ht : t < etrBlock word) (hk : k ≤ etrBlock word) :
    varHorner (etrBlock word) g t k < etrNumVars word := by
  unfold varHorner etrNumVars etrBlock at *
  set B := word.length + 1
  have hgt : g * B + t < B * B := by
    calc g * B + t < g * B + B := Nat.add_lt_add_left ht _
      _ = (g + 1) * B := by ring
      _ ≤ B * B := Nat.mul_le_mul_right _ hg
  have h2 : (g * B + t) * (B + 1) + k < B * B * (B + 1) := by
    calc (g * B + t) * (B + 1) + k
        < (g * B + t) * (B + 1) + (B + 1) := by omega
      _ = (g * B + t + 1) * (B + 1) := by ring
      _ ≤ B * B * (B + 1) := Nat.mul_le_mul_right _ hgt
  nlinarith

/-- Horner-chain equations encoding integer constant `z` at term node `(g, t)`. -/
@[expose] def hornerEqs (B g t : ℕ) (z : ℤ) : List ElemEq :=
  let bits := z.natAbs.bits
  let sgn : ℤ := if decide (z < 0) then 1 else -1
  [ElemEq.lin3 1 0 0 0 (varHorner B g t B) 0 0,
   ElemEq.lin3 1 sgn 0 0 (varTerm B g t) (varHorner B g t 0) 0] ++
    (List.range B).map fun k =>
      ElemEq.lin3 1 (-2) 0 (if bits.getD k false then -1 else 0)
        (varHorner B g t k) (varHorner B g t (k + 1)) 0

/-- Equations for term token `t` of term word `tw` at formula gate `g`. -/
@[expose] def termNodeEqs (B g : ℕ) (tw : List Bool) (t : ℕ) : List ElemEq :=
  match (termWordTokens tw).getD t (.inl 0) with
  | .inl z => hornerEqs B g t z
  | .inr (.inl k) => [ElemEq.lin3 1 (-1) 0 0 (varTerm B g t) k 0]
  | .inr (.inr (.inl _)) =>
    let cs := termWordChildIndices tw t
    [ElemEq.lin3 1 (-1) (-1) 0 (varTerm B g t) (varTerm B g (cs.getD 0 0))
      (varTerm B g (cs.getD 1 0))]
  | .inr (.inr (.inr _)) =>
    let cs := termWordChildIndices tw t
    [ElemEq.mul (varTerm B g t) (varTerm B g (cs.getD 0 0)) (varTerm B g (cs.getD 1 0))]

/-- All term equations for comparison gate `g` with term word `tw`. -/
@[expose] def termEqs (B g : ℕ) (tw : List Bool) : List ElemEq :=
  ((List.range (termWordTokens tw).length).map fun t => termNodeEqs B g tw t).flatten

/-- Gate equations for formula token `g` of `word`. -/
@[expose] def gateEqs (word : List Bool) (g : ℕ) : List ElemEq :=
  let B := etrBlock word
  let bg := varGate B g 0
  let nbg := varGate B g 1
  let z0 := varZ0 B
  let boolEqs : List ElemEq :=
    [ElemEq.mul bg bg bg, ElemEq.lin3 1 1 0 (-1) bg nbg 0]
  boolEqs ++
    match formulaWordTokenAt word g with
    | .inl _ => [ElemEq.lin3 1 0 0 0 bg 0 0]
    | .inr (.inl tw) =>
      let v := varTerm B g 0
      let s := varGate B g 2
      let u := varGate B g 3
      let u1 := varGate B g 4
      termEqs B g tw ++
        [ElemEq.mul z0 bg v, ElemEq.mul u v s,
         ElemEq.lin3 1 (-1) 0 1 u1 u 0, ElemEq.mul z0 nbg u1]
    | .inr (.inr (.inl tw)) =>
      let v := varTerm B g 0
      let s := varGate B g 2
      let w := varGate B g 3
      let u := varGate B g 4
      let u1 := varGate B g 5
      let r := varGate B g 6
      let q := varGate B g 7
      let vq := varGate B g 8
      termEqs B g tw ++
        [ElemEq.mul w s s, ElemEq.mul u v w, ElemEq.lin3 1 (-1) 0 (-1) u1 u 0,
         ElemEq.mul z0 bg u1, ElemEq.mul q r r, ElemEq.lin3 1 (-1) 1 0 vq v q,
         ElemEq.mul z0 nbg vq]
    | .inr (.inr (.inr (.inl _))) =>
      let c := (formulaWordChildIndices word g).getD 0 0
      [ElemEq.lin3 1 1 0 (-1) bg (varGate B c 0) 0]
    | .inr (.inr (.inr (.inr (.inl _)))) =>
      let cs := formulaWordChildIndices word g
      let l := cs.getD 0 0
      let r := cs.getD 1 0
      [ElemEq.mul bg (varGate B l 0) (varGate B r 0)]
    | .inr (.inr (.inr (.inr (.inr _)))) =>
      let cs := formulaWordChildIndices word g
      let l := cs.getD 0 0
      let r := cs.getD 1 0
      let p := varGate B g 2
      let s := varGate B g 3
      [ElemEq.mul p (varGate B l 0) (varGate B r 0),
       ElemEq.lin3 1 (-1) (-1) 0 s (varGate B l 0) (varGate B r 0),
       ElemEq.lin3 1 (-1) 1 0 bg s p]

/-- Complete list of elementary quadratic equations for `word`. -/
@[expose] def etrToElemEqs (word : List Bool) : List ElemEq :=
  let B := etrBlock word
  [ElemEq.lin3 1 0 0 0 (varZ0 B) 0 0,
   ElemEq.lin3 1 0 0 (-1) (varGate B 0 0) 0 0] ++
    ((List.range (formulaWordTokens word).length).map fun g => gateEqs word g).flatten

/-! #### Horner binary-expansion lemmas -/

/-- Little-endian natural number value of a bit list. -/
@[expose] def bitsVal (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

/-- Evaluating `n.bits` via `bitsVal` recovers `n`. -/
theorem bitsVal_bits (n : ℕ) : bitsVal n.bits = n := by
  have h := Nat.foldr_bit_bits n
  have hcongr : ∀ bs : List Bool,
      bs.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0 =
        bs.foldr Nat.bit 0 := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldr_cons, ih]
      cases b <;> simp [Nat.bit]
  rw [bitsVal, hcongr, h]

/-- One-step Horner recurrence for suffixes `bs.drop k`. -/
theorem bitsVal_drop_step (bs : List Bool) (k : ℕ) :
    bitsVal (bs.drop k) = 2 * bitsVal (bs.drop (k + 1)) + if bs.getD k false then 1 else 0 := by
  by_cases hk : k < bs.length
  · rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
    rfl
  · have hge : bs.length ≤ k := Nat.le_of_not_lt hk
    rw [List.drop_eq_nil_of_le hge, List.drop_eq_nil_of_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    rfl

private theorem horner_eval_unique {B g t : ℕ} {z : ℤ} {y : ℕ → ℝ}
    (hlen : z.natAbs.bits.length ≤ B)
    (heq : ∀ eq ∈ hornerEqs B g t z, eq.eval y = 0) :
    y (varTerm B g t) = (z : ℝ) := by
  have hB : y (varHorner B g t B) = 0 := by
    have h := heq (ElemEq.lin3 1 0 0 0 (varHorner B g t B) 0 0) (by simp [hornerEqs])
    simp [ElemEq.eval] at h
    linarith
  have hsgn : y (varTerm B g t) +
      ((if decide (z < 0) then (1 : ℤ) else -1 : ℤ) : ℝ) * y (varHorner B g t 0) = 0 := by
    have h := heq
      (ElemEq.lin3 1 (if decide (z < 0) then 1 else -1) 0 0 (varTerm B g t) (varHorner B g t 0) 0)
      (by simp [hornerEqs])
    simp only [ElemEq.eval, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at h
    linarith
  have hstep : ∀ k < B,
      y (varHorner B g t k) = 2 * y (varHorner B g t (k + 1)) +
        if z.natAbs.bits.getD k false then (1 : ℝ) else 0 := by
    intro k hk
    have hmem : ElemEq.lin3 1 (-2) 0 (if z.natAbs.bits.getD k false then -1 else 0)
        (varHorner B g t k) (varHorner B g t (k + 1)) 0 ∈ hornerEqs B g t z := by
      unfold hornerEqs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have h := heq _ hmem
    simp only [ElemEq.eval, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
      one_mul, zero_mul, add_zero] at h
    by_cases hb : z.natAbs.bits.getD k false = true
    · simp only [hb, ↓reduceIte, Int.cast_neg, Int.cast_one] at h ⊢; linarith
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.cast_zero] at h ⊢; linarith
  have hrec : ∀ d ≤ B, y (varHorner B g t (B - d)) =
      (bitsVal (z.natAbs.bits.drop (B - d)) : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, hB, List.drop_eq_nil_of_le hlen]
      simp [bitsVal]
    | succ d ih =>
      intro hd
      have hk : B - (d + 1) < B := by omega
      have hsucc : B - (d + 1) + 1 = B - d := by omega
      rw [hstep _ hk, hsucc, ih (by omega)]
      conv_rhs => rw [bitsVal_drop_step, hsucc]
      push_cast
      cases z.natAbs.bits.getD (B - (d + 1)) false <;> simp
  have h0 := hrec B le_rfl
  rw [Nat.sub_self, List.drop_zero, bitsVal_bits] at h0
  rw [h0] at hsgn
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte, Int.cast_one, one_mul] at hsgn
    have hna : (z.natAbs : ℝ) = -(z : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz.le, Int.cast_neg]
    linarith
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one] at hsgn
    have hna : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hz)]
    linarith

/-! #### Stage A Soundness -/

private theorem term_eval_of_elemEqs {n B g : ℕ} {tw : List Bool} {y : ℕ → ℝ}
    (hB : tw.length ≤ B)
    (hy : ∀ t < (termWordTokens tw).length, ∀ eq ∈ termNodeEqs B g tw t, eq.eval y = 0)
    (t : Term n) (before after : List TermToken)
    (htoks : termWordTokens tw = before ++ ((encTerm_tokens n t).map TermToken.ofFin ++ after)) :
    y (varTerm B g before.length) = t.eval (fun k => y k.1) := by
  have hget : ∀ (pref : List TermToken) {tok : TermToken} {rest : List TermToken},
      termWordTokens tw = pref ++ tok :: rest →
      pref.length < (termWordTokens tw).length ∧
        (termWordTokens tw).getD pref.length (.inl 0) = tok := fun pref _ _ heq => by
    refine ⟨by rw [heq]; simp, ?_⟩
    rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  induction t generalizing before after with
  | const z =>
    simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      termToken_ofFin_const] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have heq := hy before.length hlt
    simp only [termNodeEqs, htok] at heq
    have hdec : termTokensDecoder.decode tw = some (termWordTokens tw) := by
      cases hd : termTokensDecoder.decode tw with
      | none => simp [termWordTokens, hd] at hlt
      | some toks => simp [termWordTokens, hd]
    have hmem : Sum.inl z ∈ termWordTokens tw := by rw [htoks]; simp
    have hbits : z.natAbs.bits.length ≤ B :=
      (termTokenConst_bits_length_lt hdec hmem).le.trans hB
    simpa [Term.eval] using horner_eval_unique hbits heq
  | var k =>
    simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      termToken_ofFin_var] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have heq := hy before.length hlt
    simp only [termNodeEqs, htok] at heq
    have h := heq (ElemEq.lin3 1 (-1) 0 0 (varTerm B g before.length) k.1 0) (by simp)
    simp [ElemEq.eval, Term.eval] at h ⊢
    linarith
  | add l r ihl ihr =>
    have hchild := termWordChildIndices_of_prefix (.add l r) before after htoks
    simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
      List.cons_append, List.append_assoc, termToken_ofFin_add] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have heq := hy before.length hlt
    simp only [termNodeEqs, htok, hchild] at heq
    have h := heq
      (ElemEq.lin3 1 (-1) (-1) 0 (varTerm B g before.length)
        (varTerm B g ([before.length + 1,
          before.length + 1 + (encTerm_tokens n l).length].getD 0 0))
        (varTerm B g ([before.length + 1,
          before.length + 1 + (encTerm_tokens n l).length].getD 1 0))) (by simp)
    simp only [ElemEq.eval, List.getD_cons_zero, List.getD_cons_succ, Int.cast_one, Int.cast_neg,
      Int.cast_zero, one_mul, neg_mul, add_zero] at h
    have hl := ihl (before ++ [.inr (.inr (.inl ()))])
      ((encTerm_tokens n r).map TermToken.ofFin ++ after)
      (by simpa only [List.append_assoc, List.singleton_append] using htoks)
    have hr := ihr (before ++ [.inr (.inr (.inl ()))] ++ (encTerm_tokens n l).map TermToken.ofFin)
      after (by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using htoks)
    simp only [List.length_append, List.length_singleton, List.length_map] at hl hr
    simp only [Term.eval]
    linarith
  | mul l r ihl ihr =>
    have hchild := termWordChildIndices_of_prefix (.mul l r) before after htoks
    simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
      List.cons_append, List.append_assoc, termToken_ofFin_mul] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have heq := hy before.length hlt
    simp only [termNodeEqs, htok, hchild] at heq
    have h := heq
      (ElemEq.mul (varTerm B g before.length)
        (varTerm B g ([before.length + 1,
          before.length + 1 + (encTerm_tokens n l).length].getD 0 0))
        (varTerm B g ([before.length + 1,
          before.length + 1 + (encTerm_tokens n l).length].getD 1 0))) (by simp)
    simp only [ElemEq.eval, List.getD_cons_zero, List.getD_cons_succ] at h
    have hl := ihl (before ++ [.inr (.inr (.inr ()))])
      ((encTerm_tokens n r).map TermToken.ofFin ++ after)
      (by simpa only [List.append_assoc, List.singleton_append] using htoks)
    have hr := ihr (before ++ [.inr (.inr (.inr ()))] ++ (encTerm_tokens n l).map TermToken.ofFin)
      after (by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using htoks)
    simp only [List.length_append, List.length_singleton, List.length_map] at hl hr
    simp only [Term.eval]
    rw [hl, hr] at h
    linarith

/-- Soundness of the Tseitin gate equations: any real solution sets every subformula gate variable
to `{0, 1}` with value `1` iff the assignment satisfies that subformula. -/
theorem formula_eval_of_elemEqs {word : List Bool} {y : ℕ → ℝ}
    (hz0 : y (varZ0 (etrBlock word)) = 0)
    (hy : ∀ g < (formulaWordTokens word).length, ∀ eq ∈ gateEqs word g, eq.eval y = 0)
    (p : Formula word.length) (before after : List FormulaToken)
    (htoks : formulaWordTokens word =
      before ++ ((encFormula_tokens word.length p).map FormulaToken.encodeTerms ++ after)) :
    (y (varGate (etrBlock word) before.length 0) = 1 ↔
        (fun k : Fin word.length => y k.1) ∈ p.solutionSet) ∧
      (y (varGate (etrBlock word) before.length 0) = 0 ∨
        y (varGate (etrBlock word) before.length 0) = 1) := by
  set B := etrBlock word
  set x : Fin word.length → ℝ := fun k => y k.1
  have hget : ∀ (pref : List FormulaToken) {tok : FormulaToken} {rest : List FormulaToken},
      formulaWordTokens word = pref ++ tok :: rest →
      pref.length < (formulaWordTokens word).length ∧
        formulaWordTokenAt word pref.length = tok := fun pref _ _ heq => by
    refine ⟨by rw [heq]; simp, ?_⟩
    rw [formulaWordTokenAt, heq, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hbool : ∀ g < (formulaWordTokens word).length,
      (y (varGate B g 0) = 0 ∨ y (varGate B g 0) = 1) ∧
        y (varGate B g 1) = 1 - y (varGate B g 0) := fun g hg => by
    have h1 := hy g hg (ElemEq.mul (varGate B g 0) (varGate B g 0) (varGate B g 0))
      (by simp [gateEqs, B])
    have h2 := hy g hg (ElemEq.lin3 1 1 0 (-1) (varGate B g 0) (varGate B g 1) 0)
      (by simp [gateEqs, B])
    simp only [ElemEq.eval, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
      add_zero] at h1 h2
    refine ⟨?_, by linarith⟩
    have hfac : y (varGate B g 0) * (1 - y (varGate B g 0)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  induction p generalizing before after with
  | false =>
    simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      formulaToken_encodeTerms_false] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have h := hy before.length hlt (ElemEq.lin3 1 0 0 0 (varGate B before.length 0) 0 0)
      (by simp [gateEqs, htok, B])
    simp only [ElemEq.eval, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at h
    refine ⟨?_, Or.inl h⟩
    simp [Formula.solutionSet, h]
  | eqZero t =>
    have hreq := formulaWordComparisonRequest_of_prefix (.eqZero t) before after htoks
    simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      formulaToken_encodeTerms_eqZero] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    obtain ⟨hb01, hnb⟩ := hbool before.length hlt
    have hlen : (encTerm word.length t).length ≤ B :=
      (formulaWordComparisonRequest_termWord_length_lt hreq).le.trans (Nat.le_succ _)
    have hterm : y (varTerm B before.length 0) = t.eval x := by
      have hty : ∀ k < (termWordTokens (encTerm word.length t)).length,
          ∀ eq ∈ termNodeEqs B before.length (encTerm word.length t) k, eq.eval y = 0 := by
        intro k hk eq heq
        apply hy before.length hlt eq
        simp only [gateEqs, htok, List.mem_append]
        exact Or.inr (Or.inl (List.mem_flatten.mpr
          ⟨termNodeEqs B before.length (encTerm word.length t) k,
            List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, heq⟩))
      simpa using term_eval_of_elemEqs hlen hty t [] [] (by simp [termWordTokens_encTerm])
    have he1 : y (varZ0 B) - y (varGate B before.length 0) * y (varTerm B before.length 0) = 0 := by
      have h := hy before.length hlt
        (ElemEq.mul (varZ0 B) (varGate B before.length 0) (varTerm B before.length 0))
        (by simp [gateEqs, htok, B])
      simpa [ElemEq.eval] using h
    have he2 : y (varGate B before.length 3) -
        y (varTerm B before.length 0) * y (varGate B before.length 2) = 0 := by
      have h := hy before.length hlt
        (ElemEq.mul (varGate B before.length 3) (varTerm B before.length 0)
          (varGate B before.length 2))
        (by simp [gateEqs, htok, B])
      simpa [ElemEq.eval] using h
    have he3 : y (varGate B before.length 4) - y (varGate B before.length 3) + 1 = 0 := by
      have h := hy before.length hlt
        (ElemEq.lin3 1 (-1) 0 1 (varGate B before.length 4) (varGate B before.length 3) 0)
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul,
        zero_mul, add_zero] at h
      linarith
    have he4 : y (varZ0 B) - y (varGate B before.length 1) * y (varGate B before.length 4) = 0 := by
      have h := hy before.length hlt
        (ElemEq.mul (varZ0 B) (varGate B before.length 1) (varGate B before.length 4))
        (by simp [gateEqs, htok, B])
      simpa [ElemEq.eval] using h
    rw [hz0, hterm] at he1
    rw [hz0] at he4
    rw [hterm] at he2
    refine ⟨?_, hb01⟩
    simp only [Formula.solutionSet, Set.mem_ofPred_eq]
    rcases hb01 with h0 | h1
    · rw [h0] at hnb
      have hv_ne : t.eval x ≠ 0 := by
        intro hv0; rw [hv0, zero_mul] at he2; nlinarith
      simp [hv_ne, h0]
    · rw [h1] at he1
      have hv0 : t.eval x = 0 := by linarith
      simp [hv0, h1]
  | ltZero t =>
    have hreq := formulaWordComparisonRequest_of_prefix (.ltZero t) before after htoks
    simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      formulaToken_encodeTerms_ltZero] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    obtain ⟨hb01, hnb⟩ := hbool before.length hlt
    have hlen : (encTerm word.length t).length ≤ B :=
      (formulaWordComparisonRequest_termWord_length_lt hreq).le.trans (Nat.le_succ _)
    have hterm : y (varTerm B before.length 0) = t.eval x := by
      have hty : ∀ k < (termWordTokens (encTerm word.length t)).length,
          ∀ eq ∈ termNodeEqs B before.length (encTerm word.length t) k, eq.eval y = 0 := by
        intro k hk eq heq
        apply hy before.length hlt eq
        simp only [gateEqs, htok, List.mem_append]
        exact Or.inr (Or.inl (List.mem_flatten.mpr
          ⟨termNodeEqs B before.length (encTerm word.length t) k,
            List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, heq⟩))
      simpa using term_eval_of_elemEqs hlen hty t [] [] (by simp [termWordTokens_encTerm])
    have hw : y (varGate B before.length 3) =
        y (varGate B before.length 2) * y (varGate B before.length 2) := by
      have h := hy before.length hlt
        (ElemEq.mul (varGate B before.length 3) (varGate B before.length 2)
          (varGate B before.length 2))
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval] at h; linarith
    have hu : y (varGate B before.length 4) =
        t.eval x * y (varGate B before.length 3) := by
      have h := hy before.length hlt
        (ElemEq.mul (varGate B before.length 4) (varTerm B before.length 0)
          (varGate B before.length 3))
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval, hterm] at h; linarith
    have hu1 : y (varGate B before.length 5) = y (varGate B before.length 4) + 1 := by
      have h := hy before.length hlt
        (ElemEq.lin3 1 (-1) 0 (-1) (varGate B before.length 5) (varGate B before.length 4) 0)
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul,
        zero_mul, add_zero] at h
      linarith
    have hbu1 : y (varGate B before.length 0) * y (varGate B before.length 5) = 0 := by
      have h := hy before.length hlt
        (ElemEq.mul (varZ0 B) (varGate B before.length 0) (varGate B before.length 5))
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval, hz0] at h; linarith
    have hq : y (varGate B before.length 7) =
        y (varGate B before.length 6) * y (varGate B before.length 6) := by
      have h := hy before.length hlt
        (ElemEq.mul (varGate B before.length 7) (varGate B before.length 6)
          (varGate B before.length 6))
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval] at h; linarith
    have hvq : y (varGate B before.length 8) = t.eval x - y (varGate B before.length 7) := by
      have h := hy before.length hlt
        (ElemEq.lin3 1 (-1) 1 0 (varGate B before.length 8) (varTerm B before.length 0)
          (varGate B before.length 7))
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval, hterm, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul,
        add_zero] at h
      linarith
    have hnbvq : y (varGate B before.length 1) * y (varGate B before.length 8) = 0 := by
      have h := hy before.length hlt
        (ElemEq.mul (varZ0 B) (varGate B before.length 1) (varGate B before.length 8))
        (by simp [gateEqs, htok, B])
      simp only [ElemEq.eval, hz0] at h; linarith
    refine ⟨?_, hb01⟩
    simp only [Formula.solutionSet, Set.mem_ofPred_eq]
    rcases hb01 with h0 | h1
    · rw [h0] at hnb
      have hv_ge : 0 ≤ t.eval x := by nlinarith [sq_nonneg (y (varGate B before.length 6))]
      simp [not_lt.mpr hv_ge, h0]
    · have hv_lt : t.eval x < 0 := by
        by_contra hge
        have hge' : 0 ≤ t.eval x := not_lt.mp hge
        have hw0 : 0 ≤ y (varGate B before.length 3) := by
          rw [hw]; exact mul_self_nonneg _
        have hprod : 0 ≤ t.eval x * y (varGate B before.length 3) := mul_nonneg hge' hw0
        nlinarith
      simp [hv_lt, h1]
  | not q ih =>
    have hchild := formulaWordChildIndices_of_prefix (.not q) before after htoks
    simp only [encFormula_tokens, List.map_cons, List.cons_append, List.append_nil,
      formulaToken_encodeTerms_not] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have h := hy before.length hlt
      (ElemEq.lin3 1 1 0 (-1) (varGate B before.length 0)
        (varGate B ([before.length + 1].getD 0 0) 0) 0)
      (by simp [gateEqs, htok, hchild, B])
    simp only [ElemEq.eval, List.getD_cons_zero, Int.cast_one, Int.cast_zero, Int.cast_neg,
      one_mul, zero_mul, add_zero] at h
    obtain ⟨hq_iff, hq01⟩ := ih (before ++ [.inr (.inr (.inr (.inl ())))]) after
      (by simpa only [List.append_assoc, List.singleton_append] using htoks)
    simp only [List.length_append, List.length_singleton] at hq_iff hq01
    refine ⟨?_, (hbool before.length hlt).1⟩
    simp only [Formula.solutionSet, Set.mem_compl_iff]
    rcases hq01 with hq0 | hq1
    · have hnot : x ∉ q.solutionSet := fun hm => by linarith [hq_iff.mpr hm]
      have h1 : y (varGate B before.length 0) = 1 := by linarith
      simp [h1, hnot]
    · have hmem : x ∈ q.solutionSet := hq_iff.mp hq1
      have h0 : y (varGate B before.length 0) = 0 := by linarith
      simp [h0, hmem]
  | and l r ihl ihr =>
    have hchild := formulaWordChildIndices_of_prefix (.and l r) before after htoks
    simp only [encFormula_tokens, List.map_cons, List.map_append, List.append_nil,
      List.cons_append, List.append_assoc, formulaToken_encodeTerms_and] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have h := hy before.length hlt
      (ElemEq.mul (varGate B before.length 0)
        (varGate B ([before.length + 1,
          before.length + 1 + (encFormula_tokens word.length l).length].getD 0 0) 0)
        (varGate B ([before.length + 1,
          before.length + 1 + (encFormula_tokens word.length l).length].getD 1 0) 0))
      (by simp [gateEqs, htok, hchild, B])
    simp only [ElemEq.eval, List.getD_cons_zero, List.getD_cons_succ] at h
    obtain ⟨hl_iff, hl01⟩ := ihl (before ++ [.inr (.inr (.inr (.inr (.inl ()))))])
      ((encFormula_tokens word.length r).map FormulaToken.encodeTerms ++ after)
      (by simpa only [List.append_assoc, List.singleton_append] using htoks)
    obtain ⟨hr_iff, hr01⟩ := ihr (before ++ [.inr (.inr (.inr (.inr (.inl ()))))] ++
        (encFormula_tokens word.length l).map FormulaToken.encodeTerms)
      after (by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using htoks)
    simp only [List.length_append, List.length_singleton, List.length_map]
      at hl_iff hl01 hr_iff hr01
    refine ⟨?_, (hbool before.length hlt).1⟩
    simp only [Formula.solutionSet, Set.mem_inter_iff]
    rcases hl01 with hl0 | hl1 <;> rcases hr01 with hr0 | hr1
    · have : x ∉ l.solutionSet := fun hm => by linarith [hl_iff.mpr hm]
      have h0 : y (varGate B before.length 0) = 0 := by nlinarith
      simp [h0, this]
    · have : x ∉ l.solutionSet := fun hm => by linarith [hl_iff.mpr hm]
      have h0 : y (varGate B before.length 0) = 0 := by nlinarith
      simp [h0, this]
    · have : x ∉ r.solutionSet := fun hm => by linarith [hr_iff.mpr hm]
      have h0 : y (varGate B before.length 0) = 0 := by nlinarith
      simp [h0, this]
    · have h1 : y (varGate B before.length 0) = 1 := by nlinarith
      simp [h1, hl_iff.mp hl1, hr_iff.mp hr1]
  | or l r ihl ihr =>
    have hchild := formulaWordChildIndices_of_prefix (.or l r) before after htoks
    simp only [encFormula_tokens, List.map_cons, List.map_append, List.append_nil,
      List.cons_append, List.append_assoc, formulaToken_encodeTerms_or] at htoks
    obtain ⟨hlt, htok⟩ := hget before htoks
    have hp := hy before.length hlt
      (ElemEq.mul (varGate B before.length 2) (varGate B (before.length + 1) 0)
        (varGate B (before.length + 1 + (encFormula_tokens word.length l).length) 0))
      (by simp [gateEqs, htok, hchild, B])
    have hs := hy before.length hlt
      (ElemEq.lin3 1 (-1) (-1) 0 (varGate B before.length 3) (varGate B (before.length + 1) 0)
        (varGate B (before.length + 1 + (encFormula_tokens word.length l).length) 0))
      (by simp [gateEqs, htok, hchild, B])
    have hb := hy before.length hlt
      (ElemEq.lin3 1 (-1) 1 0 (varGate B before.length 0) (varGate B before.length 3)
        (varGate B before.length 2))
      (by simp [gateEqs, htok, hchild, B])
    simp only [ElemEq.eval, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul,
      add_zero] at hp hs hb
    obtain ⟨hl_iff, hl01⟩ := ihl (before ++ [.inr (.inr (.inr (.inr (.inr ()))))])
      ((encFormula_tokens word.length r).map FormulaToken.encodeTerms ++ after)
      (by simpa only [List.append_assoc, List.singleton_append] using htoks)
    obtain ⟨hr_iff, hr01⟩ := ihr (before ++ [.inr (.inr (.inr (.inr (.inr ()))))] ++
        (encFormula_tokens word.length l).map FormulaToken.encodeTerms)
      after (by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using htoks)
    simp only [List.length_append, List.length_singleton, List.length_map]
      at hl_iff hl01 hr_iff hr01
    refine ⟨?_, (hbool before.length hlt).1⟩
    simp only [Formula.solutionSet, Set.mem_union]
    rcases hl01 with hl0 | hl1 <;> rcases hr01 with hr0 | hr1
    · have hnl : x ∉ l.solutionSet := fun hm => by linarith [hl_iff.mpr hm]
      have hnr : x ∉ r.solutionSet := fun hm => by linarith [hr_iff.mpr hm]
      have h0 : y (varGate B before.length 0) = 0 := by nlinarith
      simp [h0, hnl, hnr]
    · have h1 : y (varGate B before.length 0) = 1 := by nlinarith
      simp [h1, hr_iff.mp hr1]
    · have h1 : y (varGate B before.length 0) = 1 := by nlinarith
      simp [h1, hl_iff.mp hl1]
    · have h1 : y (varGate B before.length 0) = 1 := by nlinarith
      simp [h1, hl_iff.mp hl1]

/-! ### Semantic Characterization Lemmas -/

/-- Evaluation of a 3-variable affine elementary equation. -/
theorem ElemEq.eval_lin3 (y : ℕ → ℝ) (a b c d : ℤ) (i j k : ℕ) :
    (ElemEq.lin3 a b c d i j k).eval y =
      (a : ℝ) * y i + (b : ℝ) * y j + (c : ℝ) * y k + (d : ℝ) := rfl

/-- Evaluation of a product elementary equation. -/
theorem ElemEq.eval_mul (y : ℕ → ℝ) (k i j : ℕ) :
    (ElemEq.mul k i j).eval y = y k - y i * y j := rfl

/-- Characterization of `evalBilinTerm`. -/
theorem evalBilinTerm_eq (p q : ℕ → ℝ) (t : BilinTerm) :
    evalBilinTerm p q t =
      (t.1 : ℝ) * (match t.2.1 with | some α => p α | none => 1) *
        (match t.2.2 with | some β => q β | none => 1) := rfl

/-- Characterization of `evalBilinEq`. -/
theorem evalBilinEq_eq (p q : ℕ → ℝ) (eq : BilinEq) :
    evalBilinEq p q eq = (eq.map (evalBilinTerm p q)).sum := rfl

/-- Characterization of `termTokenArity` on a constant token. -/
theorem termTokenArity_const (z : ℤ) : termTokenArity (.inl z) = 0 := rfl

/-- Characterization of `termTokenArity` on a variable token. -/
theorem termTokenArity_var (k : ℕ) : termTokenArity (.inr (.inl k)) = 0 := rfl

/-- Characterization of `termTokenArity` on an addition token. -/
theorem termTokenArity_add : termTokenArity (.inr (.inr (.inl ()))) = 2 := rfl

/-- Characterization of `termTokenArity` on a multiplication token. -/
theorem termTokenArity_mul : termTokenArity (.inr (.inr (.inr ()))) = 2 := rfl

/-- Characterization of `etrBlock`. -/
theorem etrBlock_eq (word : List Bool) : etrBlock word = word.length + 1 := rfl

/-- Characterization of `varZ0`. -/
theorem varZ0_eq (B : ℕ) : varZ0 B = B := rfl

/-- Characterization of `varGate`. -/
theorem varGate_eq (B g slot : ℕ) : varGate B g slot = B + 1 + 10 * g + slot := rfl

/-- Characterization of `varTerm`. -/
theorem varTerm_eq (B g t : ℕ) : varTerm B g t = 11 * B + 1 + g * B + t := rfl

/-- Characterization of `varHorner`. -/
theorem varHorner_eq (B g t k : ℕ) :
    varHorner B g t k = 11 * B + 1 + B * B + (g * B + t) * (B + 1) + k := rfl

/-- Characterization of `etrNumVars`. -/
theorem etrNumVars_eq (word : List Bool) :
    etrNumVars word =
      let B := etrBlock word
      11 * B + 1 + B * B + B * B * (B + 1) := rfl

/-- Characterization of `hornerEqs`. -/
theorem hornerEqs_eq (B g t : ℕ) (z : ℤ) :
    hornerEqs B g t z =
      let bits := z.natAbs.bits
      let sgn : ℤ := if decide (z < 0) then 1 else -1
      [ElemEq.lin3 1 0 0 0 (varHorner B g t B) 0 0,
       ElemEq.lin3 1 sgn 0 0 (varTerm B g t) (varHorner B g t 0) 0] ++
        (List.range B).map fun k =>
          ElemEq.lin3 1 (-2) 0 (if bits.getD k false then -1 else 0)
            (varHorner B g t k) (varHorner B g t (k + 1)) 0 := rfl

/-- Characterization of `termNodeEqs`. -/
theorem termNodeEqs_eq (B g : ℕ) (tw : List Bool) (t : ℕ) :
    termNodeEqs B g tw t =
      match (termWordTokens tw).getD t (.inl 0) with
      | .inl z => hornerEqs B g t z
      | .inr (.inl k) => [ElemEq.lin3 1 (-1) 0 0 (varTerm B g t) k 0]
      | .inr (.inr (.inl _)) =>
        let cs := termWordChildIndices tw t
        [ElemEq.lin3 1 (-1) (-1) 0 (varTerm B g t) (varTerm B g (cs.getD 0 0))
          (varTerm B g (cs.getD 1 0))]
      | .inr (.inr (.inr _)) =>
        let cs := termWordChildIndices tw t
        [ElemEq.mul (varTerm B g t) (varTerm B g (cs.getD 0 0))
          (varTerm B g (cs.getD 1 0))] := rfl

/-- Characterization of `gateEqs`. -/
theorem gateEqs_eq (word : List Bool) (g : ℕ) :
    gateEqs word g =
      let B := etrBlock word
      let bg := varGate B g 0
      let nbg := varGate B g 1
      let z0 := varZ0 B
      let boolEqs : List ElemEq :=
        [ElemEq.mul bg bg bg, ElemEq.lin3 1 1 0 (-1) bg nbg 0]
      boolEqs ++
        match formulaWordTokenAt word g with
        | .inl _ => [ElemEq.lin3 1 0 0 0 bg 0 0]
        | .inr (.inl tw) =>
          let v := varTerm B g 0
          let s := varGate B g 2
          let u := varGate B g 3
          let u1 := varGate B g 4
          termEqs B g tw ++
            [ElemEq.mul z0 bg v, ElemEq.mul u v s,
             ElemEq.lin3 1 (-1) 0 1 u1 u 0, ElemEq.mul z0 nbg u1]
        | .inr (.inr (.inl tw)) =>
          let v := varTerm B g 0
          let s := varGate B g 2
          let w := varGate B g 3
          let u := varGate B g 4
          let u1 := varGate B g 5
          let r := varGate B g 6
          let q := varGate B g 7
          let vq := varGate B g 8
          termEqs B g tw ++
            [ElemEq.mul w s s, ElemEq.mul u v w, ElemEq.lin3 1 (-1) 0 (-1) u1 u 0,
             ElemEq.mul z0 bg u1, ElemEq.mul q r r, ElemEq.lin3 1 (-1) 1 0 vq v q,
             ElemEq.mul z0 nbg vq]
        | .inr (.inr (.inr (.inl _))) =>
          let c := (formulaWordChildIndices word g).getD 0 0
          [ElemEq.lin3 1 1 0 (-1) bg (varGate B c 0) 0]
        | .inr (.inr (.inr (.inr (.inl _)))) =>
          let cs := formulaWordChildIndices word g
          let l := cs.getD 0 0
          let r := cs.getD 1 0
          [ElemEq.mul bg (varGate B l 0) (varGate B r 0)]
        | .inr (.inr (.inr (.inr (.inr _)))) =>
          let cs := formulaWordChildIndices word g
          let l := cs.getD 0 0
          let r := cs.getD 1 0
          let p := varGate B g 2
          let s := varGate B g 3
          [ElemEq.mul p (varGate B l 0) (varGate B r 0),
           ElemEq.lin3 1 (-1) (-1) 0 s (varGate B l 0) (varGate B r 0),
           ElemEq.lin3 1 (-1) 1 0 bg s p] := rfl

/-- Characterization of `etrToElemEqs`. -/
theorem etrToElemEqs_eq (word : List Bool) :
    etrToElemEqs word =
      let B := etrBlock word
      [ElemEq.lin3 1 0 0 0 (varZ0 B) 0 0,
       ElemEq.lin3 1 0 0 (-1) (varGate B 0 0) 0 0] ++
        ((List.range (formulaWordTokens word).length).map fun g => gateEqs word g).flatten := rfl

/-- Characterization of `bitsVal`. -/
theorem bitsVal_eq (bs : List Bool) :
    bitsVal bs = bs.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0 := rfl

end Papers.arxiv_2507_11509
