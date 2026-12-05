module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Radu Curticapean, Julian
   Dörfler, and Christian Ikenmeyer, "Which Graph Motif Parameters Count？", lipics-mfcs-2025-23,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_23.Defs
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith

/-!
# Type-2 counting complexity, Lemma 12, and the Set-Instantiator Lemma (Lemma 19)

Formalizes Definitions 6, 7, 8 (`#P^•`, `Eval_φ`, `Pr-#P^•`), Lemma 12 (`Eval_φ ∈ #P^•` when all
coefficients are nonnegative integers, both unordered and ordered), and Definitions 17–18 and
Lemma 19 (existence of set-instantiators for pure ordered graph motif parameters).
-/

public section

namespace Papers.lipics_mfcs_2025_23

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Graph oracles and fixed-width binary node encodings -/

/-- Canonical graph oracle on `Fin j`: accepts encoded pairs `(u.val, v.val)` iff `G.Adj u v`. -/
@[expose] def graphOracle {j : ℕ} (G : SimpleGraph (Fin j)) : Set (List Bool) :=
  { q | ∃ u v : Fin j, q = encPair encNat encNat (u.val, v.val) ∧ G.Adj u v }

/-- Repaired simple graph on `Fin j` induced by querying `min`/`max` pairs in oracle `O`. -/
@[expose] noncomputable def graphOfOracle (j : ℕ) (O : Set (List Bool)) :
    SimpleGraph (Fin j) where
  Adj u v := u ≠ v ∧ encPair encNat encNat (min u.val v.val, max u.val v.val) ∈ O
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Nat.min_comm, Nat.max_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma graphOfOracle_graphOracle {j : ℕ} (G : SimpleGraph (Fin j)) :
    graphOfOracle j (graphOracle G) = G := by
  ext u v
  simp only [graphOfOracle, graphOracle, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, u', v', hq, hadj⟩
    have hpair := (encPair encNat encNat).injective hq
    rcases Prod.ext_iff.mp hpair with ⟨hmin, hmax⟩
    rcases le_total u.val v.val with huv | hvu
    · rw [min_eq_left huv] at hmin
      rw [max_eq_right huv] at hmax
      have hu : u' = u := Fin.ext hmin.symm
      have hv : v' = v := Fin.ext hmax.symm
      subst hu; subst hv
      exact hadj
    · rw [min_eq_right hvu] at hmin
      rw [max_eq_left hvu] at hmax
      have hu : u' = v := Fin.ext hmin.symm
      have hv : v' = u := Fin.ext hmax.symm
      subst hu; subst hv
      exact (G.adj_comm u' v').mp hadj
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ?_⟩
    rcases le_total u.val v.val with huv | hvu
    · refine ⟨u, v, ?_, hadj⟩
      simp [min_eq_left huv, max_eq_right huv]
    · refine ⟨v, u, ?_, (G.adj_comm u v).mp hadj⟩
      simp [min_eq_right hvu, max_eq_left hvu]

/-- Fixed-width `b`-bit little-endian binary representation of `n : ℕ`. -/
@[expose] def padBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, n => n.bodd :: padBits b n.div2

@[simp] lemma padBits_length (b n : ℕ) : (padBits b n).length = b := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => simp [padBits, ih]

lemma ofBits_padBits {b n : ℕ} (hn : n < 2 ^ b) : ofBits (padBits b n) = n := by
  induction b generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst this; rfl
  | succ b ih =>
    simp only [padBits, ofBits, List.foldr_cons]
    have hdiv : n.div2 < 2 ^ b := by
      rw [Nat.div2_val]
      rw [pow_succ, mul_comm] at hn
      omega
    have hrec : (padBits b n.div2).foldr Nat.bit 0 = n.div2 := ih hdiv
    rw [hrec, Nat.bit_bodd_div2]

lemma ofBits_injective_of_length_eq {s₁ s₂ : List Bool}
    (hlen : s₁.length = s₂.length) (hval : ofBits s₁ = ofBits s₂) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons => simp at hlen
  | cons b₁ t₁ ih =>
    cases s₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [ofBits, List.foldr_cons] at hval
      have hb : b₁ = b₂ := by
        have := congrArg Nat.bodd hval
        simpa [Nat.bodd_bit] using this
      have ht : ofBits t₁ = ofBits t₂ := by
        have hdiv := congrArg Nat.div2 hval
        change Nat.div2 (Nat.bit b₁ (ofBits t₁)) = Nat.div2 (Nat.bit b₂ (ofBits t₂)) at hdiv
        simpa [Nat.div2_bit] using hdiv
      subst hb
      congr 1
      exact ih (Nat.succ.inj hlen) ht

lemma lt_two_pow_bits_length (j : ℕ) : j < 2 ^ j.bits.length := by
  calc j < 2 ^ j.size := Nat.lt_size_self j
  _ = 2 ^ j.bits.length := by rw [Nat.size_eq_bits_len]

/-! ### Definitions 6, 7, 8: Type-2 `#P^•` and `Pr-#P^•` -/

/-- A polynomial-time type-2 nondeterministic Turing machine (`Type2NTM`) models a
polynomial-time computable binary type-2 relation `R(j, y, O)` guessing witnesses `y` of
polynomial length `lenPoly(|encNat j|)` and checking them via an oracle PPT word-query
program `program`. -/
structure Type2NTM where
  /-- Polynomial witness length as a function of `|encNat j|`. -/
  lenPoly : Polynomial ℕ
  /-- Deterministic polynomial-time oracle verifier program. -/
  program : ℕ × List Bool → WordQueryComp Unit Bool
  /-- Uniform strict oracle PPT certificate across all stateful handlers. -/
  isPPT : IsOraclePPTOn (encPair encNat encBits) encBool
    (fun p => OracleComp.interpret ProbOracleComp.query (program p))

/-- Acceptance predicate of `M` on `(j, y)` with oracle `O`. -/
@[expose] noncomputable def Type2NTM.accepts (M : Type2NTM) (O : Set (List Bool)) (j : ℕ)
    (y : List Bool) : Bool :=
  OracleComp.interpret (m := Id) (languageOracle O) (M.program (j, y))

/-- Number of accepting paths `#acc_{M^O}(j)` on witness length `lenPoly(|encNat j|)`. -/
@[expose] noncomputable def Type2NTM.accCount (M : Type2NTM) (O : Set (List Bool)) (j : ℕ) : ℕ :=
  acceptCount (fun p => M.accepts O p.1 p.2) j (M.lenPoly.eval (encNat j).length)

lemma Type2NTM.accCount_eq (M : Type2NTM) (O : Set (List Bool)) (j : ℕ) :
    M.accCount O j =
      acceptCount (fun p => M.accepts O p.1 p.2) j (M.lenPoly.eval (encNat j).length) :=
  rfl

/-- **Definition 6 (`#P^•`)** specialized to graph evaluation functions: `F` has an unconditional
`Type2NTM` working on every repaired graph oracle `(j, O)` (empty "don't care" set). -/
@[expose] def InType2SharpP (F : ℕ → Set (List Bool) → ℕ) : Prop :=
  ∃ M : Type2NTM, ∀ (j : ℕ) (O : Set (List Bool)), M.accCount O j = F j O

/-- **Definition 8 (`Pr-#P^•`)** on valid graph encodings `{(j, graphOracle G)}`: `F` agrees with
some `Type2NTM` on all valid graph oracles `(j, graphOracle G)` (all malformed oracles lie in
the "don't care" set `D`). -/
@[expose] def InType2PromiseSharpP (F : ∀ j : ℕ, SimpleGraph (Fin j) → ℕ) : Prop :=
  ∃ M : Type2NTM, ∀ (j : ℕ) (G : SimpleGraph (Fin j)),
    M.accCount (graphOracle G) j = F j G

lemma InType2SharpP.toPromise {F : ℕ → Set (List Bool) → ℕ}
    (h : InType2SharpP F) :
    InType2PromiseSharpP (fun j G => F j (graphOracle G)) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun j G => hM j (graphOracle G)⟩

/-- Evaluation function `Eval_φ` of a `GraphMotifParam` when it takes natural number values. -/
@[expose] noncomputable def evalUnorderedNat (φ : GraphMotifParam) (j : ℕ)
    (O : Set (List Bool)) : ℕ :=
  Int.toNat (φ.eval (graphOfOracle j O)).num

lemma evalUnorderedNat_eq (φ : GraphMotifParam) (j : ℕ) (O : Set (List Bool)) :
    evalUnorderedNat φ j O = Int.toNat (φ.eval (graphOfOracle j O)).num :=
  rfl

/-- Evaluation function `Eval_φ` of an `OrderedGraphMotifParam` when it takes natural values. -/
@[expose] noncomputable def evalOrderedNat (φ : OrderedGraphMotifParam) (j : ℕ)
    (O : Set (List Bool)) : ℕ :=
  Int.toNat (φ.eval (graphOfOracle j O)).num

lemma evalOrderedNat_eq (φ : OrderedGraphMotifParam) (j : ℕ) (O : Set (List Bool)) :
    evalOrderedNat φ j O = Int.toNat (φ.eval (graphOfOracle j O)).num :=
  rfl

/-! ### Combinators on `Type2NTM` -/

private lemma computable_evalLenPoly (p : Polynomial ℕ) :
    ComputableInPolyTime (fun j : ℕ => p.eval (encNat j).length) encNat encUnary :=
  (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encNat)

/-- Zero-accepting-paths `Type2NTM`. -/
private noncomputable def Type2NTM.zero : Type2NTM where
  lenPoly := 0
  program := fun _ => pure false
  isPPT := (ComputableInPolyTime.const false).isOraclePPTOn

private lemma Type2NTM.zero_accCount (O : Set (List Bool)) (j : ℕ) :
    Type2NTM.zero.accCount O j = 0 := by
  simp only [Type2NTM.accCount, Type2NTM.zero, Type2NTM.accepts, Polynomial.eval_zero,
    acceptCount_zero, OracleComp.interpret_pure]
  change (if (false = true) then 1 else 0) = 0
  simp

/-- Sum combinator on `Type2NTM`s, matching `SharpPWithOracle.add_mem` via `sumVerifier`. -/
private noncomputable def Type2NTM.add (M₁ M₂ : Type2NTM) : Type2NTM where
  lenPoly := M₁.lenPoly + M₂.lenPoly + 1
  program := fun p =>
    if p.2.headD false then
      if (p.2.tail.drop (M₂.lenPoly.eval (encNat p.1).length)).any id then pure false
      else M₂.program (p.1, p.2.tail.take (M₂.lenPoly.eval (encNat p.1).length))
    else
      if (p.2.tail.drop (M₁.lenPoly.eval (encNat p.1).length)).any id then pure false
      else M₁.program (p.1, p.2.tail.take (M₁.lenPoly.eval (encNat p.1).length))
  isPPT := by
    have hk₁ : ComputableInPolyTime
        (fun p : ℕ × List Bool => M₁.lenPoly.eval (encNat p.1).length)
        (encPair encNat encBits) encUnary :=
      (computable_evalLenPoly M₁.lenPoly).comp (ComputableInPolyTime.fst encNat encBits)
    have hk₂ : ComputableInPolyTime
        (fun p : ℕ × List Bool => M₂.lenPoly.eval (encNat p.1).length)
        (encPair encNat encBits) encUnary :=
      (computable_evalLenPoly M₂.lenPoly).comp (ComputableInPolyTime.fst encNat encBits)
    have hrest : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.tail)
        (encPair encNat encBits) encBits := by
      have hsub : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.drop 1)
          (encPair encNat encBits) encBits :=
        ComputableInPolyTime.bitsDropWithInput
          (ComputableInPolyTime.snd encNat encBits) (ComputableInPolyTime.const 1)
      exact hsub.of_enc_eq fun p => by simp [List.drop_one]
    have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
        (encPair encNat encBits) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.snd encNat encBits) (ComputableInPolyTime.const 0) false |>.of_enc_eq
        fun p => by
          cases p.2 <;> simp
    have hfalse : IsOraclePPTOn (encPair encNat encBits) encBool
        (fun _ => OracleComp.interpret ProbOracleComp.query
          (pure false : WordQueryComp Unit Bool)) :=
      (ComputableInPolyTime.const false).isOraclePPTOn
    have hdrop₁ : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.2.tail.drop (M₁.lenPoly.eval (encNat p.1).length)).any id)
        (encPair encNat encBits) encBool := by fun_prop
    have hdrop₂ : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.2.tail.drop (M₂.lenPoly.eval (encNat p.1).length)).any id)
        (encPair encNat encBits) encBool := by fun_prop
    have htake₁ : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, p.2.tail.take (M₁.lenPoly.eval (encNat p.1).length)))
        (encPair encNat encBits) (encPair encNat encBits) := by fun_prop
    have htake₂ : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, p.2.tail.take (M₂.lenPoly.eval (encNat p.1).length)))
        (encPair encNat encBits) (encPair encNat encBits) := by fun_prop
    have hbranch₁ := IsOraclePPTOn.cond hdrop₁ hfalse (M₁.isPPT.preprocess htake₁)
    have hbranch₂ := IsOraclePPTOn.cond hdrop₂ hfalse (M₂.isPPT.preprocess htake₂)
    have hcond := IsOraclePPTOn.cond hhead hbranch₂ hbranch₁
    convert hcond using 1
    funext p
    by_cases h0 : p.2.headD false = true
    · simp only [h0, ↓reduceIte]
      split_ifs <;> simp
    · simp only [h0]
      split_ifs <;> simp

private lemma interpret_guard_eq (O : Set (List Bool)) (l : List Bool)
    (p : WordQueryComp Unit Bool) :
    OracleComp.interpret (m := Id) (languageOracle O) (if l.any id then pure false else p) =
      (OracleComp.interpret (m := Id) (languageOracle O) p && !l.any (fun b => b)) := by
  change OracleComp.interpret (m := Id) (languageOracle O)
      (if l.any id = true then pure false else p) =
    (OracleComp.interpret (m := Id) (languageOracle O) p && !l.any id)
  cases h : l.any id
  · simp
  · simp [OracleComp.interpret_pure]; rfl

private lemma Type2NTM.add_accCount (M₁ M₂ : Type2NTM) (O : Set (List Bool)) (j : ℕ) :
    (M₁.add M₂).accCount O j = M₁.accCount O j + M₂.accCount O j := by
  let k₁ := M₁.lenPoly.eval (encNat j).length
  let k₂ := M₂.lenPoly.eval (encNat j).length
  have hcongr : ∀ w : List Bool,
      (M₁.add M₂).accepts O j w =
        sumVerifier (fun j => M₁.lenPoly.eval (encNat j).length)
          (fun j => M₂.lenPoly.eval (encNat j).length)
          (fun p => M₁.accepts O p.1 p.2)
          (fun p => M₂.accepts O p.1 p.2) (j, w) := by
    intro w
    unfold Type2NTM.accepts Type2NTM.add sumVerifier selectVerifier padVerifier
      andVerifier allFalseVerifier
    dsimp only
    cases w.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact interpret_guard_eq O _ _
    · simp only [↓reduceIte]
      exact interpret_guard_eq O _ _
  change acceptCount (fun p => (M₁.add M₂).accepts O p.1 p.2) j
    ((M₁.lenPoly + M₂.lenPoly + 1).eval (encNat j).length) = _
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one]
  rw [acceptCount_congr (fun w => hcongr w) (k₁ + k₂ + 1)]
  exact acceptCount_sumVerifier _ _ _ _ j

private noncomputable def Type2NTM.nsmul (n : ℕ) (M : Type2NTM) : Type2NTM :=
  match n with
  | 0 => Type2NTM.zero
  | n + 1 => M.add (Type2NTM.nsmul n M)

private lemma Type2NTM.nsmul_accCount (n : ℕ) (M : Type2NTM) (O : Set (List Bool)) (j : ℕ) :
    (M.nsmul n).accCount O j = n * M.accCount O j := by
  induction n with
  | zero => simp [Type2NTM.nsmul, Type2NTM.zero_accCount]
  | succ n ih =>
    rw [Type2NTM.nsmul, Type2NTM.add_accCount, ih, Nat.succ_mul, Nat.add_comm]

/-! ### Lemma 12: Polynomial-time `#P^•` realization of nonnegative motif parameters -/

private lemma computable_const_all {ι α : Type} (l : List ι) {enc : α ↪ List Bool}
    {test : α → ι → Bool}
    (htest : ∀ i ∈ l, ComputableInPolyTime (fun a => test a i) enc encBool) :
    ComputableInPolyTime (fun a => l.all (test a)) enc encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons x rest ih =>
    have hhead := htest x List.mem_cons_self
    have htail := ih fun y hy => htest y (List.mem_cons_of_mem x hy)
    exact (ComputableInPolyTime.bool_and.comp (hhead.prod htail)).of_enc_eq fun a => by
      simp [List.all_cons]

private lemma computable_binary_min {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => min (f a) (g a)) enc encNat := by
  have hite : ComputableInPolyTime
      (fun a => if decide (f a < g a) then f a else g a) enc encNat := by fun_prop
  exact hite.of_enc_eq fun a => by
    by_cases h : f a < g a
    · simp [h, min_eq_left (le_of_lt h)]
    · simp [h, min_eq_right (le_of_not_gt h)]

private lemma computable_binary_max {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => max (f a) (g a)) enc encNat := by
  have hite : ComputableInPolyTime
      (fun a => if decide (f a < g a) then g a else f a) enc encNat := by fun_prop
  exact hite.of_enc_eq fun a => by
    by_cases h : f a < g a
    · simp [h, max_eq_right (le_of_lt h)]
    · simp [h, max_eq_left (le_of_not_gt h)]

private lemma computable_unary_const_mul (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => c * n) encUnary encUnary := by
  induction c with
  | zero => simpa using ComputableInPolyTime.const 0
  | succ c ih =>
    have h : ComputableInPolyTime (fun n : ℕ => c * n + n) encUnary encUnary := by fun_prop
    exact h.of_enc_eq fun n => by simp [Nat.succ_mul]

/-- Extract the `i`-th `b(j)`-bit vertex block from witness `(j, w)`. -/
private def decodeVertex (k : ℕ) (i : Fin k) (p : ℕ × List Bool) : ℕ :=
  let b := (encNat p.1).length
  ofBits ((p.2.drop (i.1 * b)).take b)

private lemma computable_decodeVertex (k : ℕ) (i : Fin k) :
    ComputableInPolyTime (decodeVertex k i) (encPair encNat encBits) encNat := by
  unfold decodeVertex
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => (encNat p.1).length)
      (encPair encNat encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp
      (ComputableInPolyTime.fst encNat encBits)
  have hoff : ComputableInPolyTime (fun p : ℕ × List Bool => i.1 * (encNat p.1).length)
      (encPair encNat encBits) encUnary :=
    (computable_unary_const_mul i.1).comp hb
  have hdrop : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.drop (i.1 * (encNat p.1).length))
      (encPair encNat encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd encNat encBits) hoff
  have htake : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.drop (i.1 * (encNat p.1).length)).take
        (encNat p.1).length)
      (encPair encNat encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hdrop hb
  exact ComputableInPolyTime.bitsToNat.comp htake

/-- Canonical ordered list of pairs `(i₁, i₂)` with `i₁ < i₂` in `Fin k`. -/
private def finPairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i₁ =>
    ((List.finRange k).filter fun i₂ => decide (i₁ < i₂)).map (i₁, ·)

private lemma mem_finPairs_iff {k : ℕ} {a b : Fin k} :
    (a, b) ∈ finPairs k ↔ a < b := by
  simp [finPairs]

/-- Sequentially query the repaired undirected edge oracle on a fixed list of vertex-index
pairs, returning the list of edge-existence bits. -/
private def queryEdgeList {k : ℕ} :
    List (Fin k × Fin k) → ℕ × List Bool → WordQueryComp Unit (List Bool)
  | [], _ => pure []
  | (i₁, i₂) :: rest, p => do
    let u := min (decodeVertex k i₁ p) (decodeVertex k i₂ p)
    let v := max (decodeVertex k i₁ p) (decodeVertex k i₂ p)
    let b ← queryBit (encPair encNat encNat (u, v))
    let bs ← queryEdgeList rest p
    pure (b :: bs)

private lemma isOraclePPTOn_queryEdgeList {k : ℕ} (ps : List (Fin k × Fin k)) :
    IsOraclePPTOn (encPair encNat encBits) (encList encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (queryEdgeList ps p)) := by
  induction ps with
  | nil =>
    exact (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
  | cons pr rest ih =>
    rcases pr with ⟨i₁, i₂⟩
    have hv₁ : ComputableInPolyTime (decodeVertex k i₁) (encPair encNat encBits) encNat :=
      computable_decodeVertex k i₁
    have hv₂ : ComputableInPolyTime (decodeVertex k i₂) (encPair encNat encBits) encNat :=
      computable_decodeVertex k i₂
    have hmin := computable_binary_min hv₁ hv₂
    have hmax := computable_binary_max hv₁ hv₂
    have hreq : ComputableInPolyTime
        (fun p : ℕ × List Bool => encPair encNat encNat
          (min (decodeVertex k i₁ p) (decodeVertex k i₂ p),
            max (decodeVertex k i₁ p) (decodeVertex k i₂ p)))
        (encPair encNat encBits) encBits := by
      have hp : ComputableInPolyTime
          (fun p : ℕ × List Bool =>
            (min (decodeVertex k i₁ p) (decodeVertex k i₂ p),
              max (decodeVertex k i₁ p) (decodeVertex k i₂ p)))
          (encPair encNat encBits) (encPair encNat encNat) := hmin.prod hmax
      exact (ComputableInPolyTime.of_eq (encIn := encPair encNat encNat)
        (encOut := encBits) fun _ => rfl).comp hp
    have hq : IsOraclePPTOn (encPair encNat encBits) encBool
        (fun p => OracleComp.interpret ProbOracleComp.query
          (queryBit (encPair encNat encNat
            (min (decodeVertex k i₁ p) (decodeVertex k i₂ p),
              max (decodeVertex k i₁ p) (decodeVertex k i₂ p))))) :=
      isOraclePPTOn_queryBit hreq
    have hcont : IsOraclePPTOn (encPair (encPair encNat encBits) encBool) (encList encBool)
        (fun q : (ℕ × List Bool) × Bool =>
          (fun bs : List Bool => q.2 :: bs) <$>
            OracleComp.interpret ProbOracleComp.query (queryEdgeList rest q.1)) := by
      refine (ih.preprocess (ComputableInPolyTime.fst _ _)).map_with ?_
      have hfst : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × Bool) × List Bool => x.1.2)
          (encPair (encPair (encPair encNat encBits) encBool) (encList encBool)) encBool :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hsnd : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × Bool) × List Bool => x.2)
          (encPair (encPair (encPair encNat encBits) encBool) (encList encBool))
          (encList encBool) :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.cons encBool).comp (hfst.prod hsnd)
    have hbind := hq.bind_with (second := fun p b =>
        (fun bs : List Bool => b :: bs) <$>
          OracleComp.interpret ProbOracleComp.query (queryEdgeList rest p)) hcont
    convert hbind using 1
    funext p
    simp only [queryEdgeList, OracleComp.interpret_bind, OracleComp.interpret_map,
      bind_pure_comp]

private lemma interpret_queryEdgeList {k : ℕ} (O : Set (List Bool)) (p : ℕ × List Bool)
    (ps : List (Fin k × Fin k)) :
    OracleComp.interpret (m := Id) (languageOracle O) (queryEdgeList ps p) =
      ps.map fun pr =>
        @decide (encPair encNat encNat
          (min (decodeVertex k pr.1 p) (decodeVertex k pr.2 p),
            max (decodeVertex k pr.1 p) (decodeVertex k pr.2 p)) ∈ O)
          (Classical.propDecidable _) := by
  induction ps with
  | nil => rfl
  | cons pr rest ih =>
    rcases pr with ⟨i₁, i₂⟩
    change OracleComp.interpret (m := Id) (languageOracle O)
      (do
        let b ← queryBit (encPair encNat encNat
          (min (decodeVertex k i₁ p) (decodeVertex k i₂ p),
            max (decodeVertex k i₁ p) (decodeVertex k i₂ p)))
        let bs ← queryEdgeList rest p
        pure (b :: bs)) = _
    simp only [OracleComp.interpret_bind, interpret_queryBit, OracleComp.interpret_pure, ih]
    rfl

/-- Encode `v : Fin k → ℕ` (with `v i < j`) into a `k * (encNat j).length`-bit witness. -/
private def encodeTuple (j k : ℕ) (v : Fin k → ℕ) : List Bool :=
  ((List.finRange k).map fun i => padBits (encNat j).length (v i)).flatten

private lemma encodeTuple_length (j k : ℕ) (v : Fin k → ℕ) :
    (encodeTuple j k v).length = k * (encNat j).length := by
  unfold encodeTuple
  rw [List.length_flatten, List.map_map]
  simp only [Function.comp_def, padBits_length]
  rw [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

private lemma decodeVertex_encodeTuple {j k : ℕ} (v : Fin k → ℕ)
    (hv : ∀ i, v i < j) (i : Fin k) :
    decodeVertex k i (j, encodeTuple j k v) = v i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have henc : encodeTuple j (k + 1) v =
        padBits (encNat j).length (v 0) ++ encodeTuple j k (fun t => v t.succ) := by
      simp [encodeTuple, List.finRange_succ, List.map_map, Function.comp_def]
    refine Fin.cases ?_ ?_ i
    · simp only [decodeVertex, henc, Fin.val_zero, Nat.zero_mul, List.drop_zero]
      have hlen : (padBits (encNat j).length (v 0)).length = (encNat j).length :=
        padBits_length _ _
      have htake : (padBits (encNat j).length (v 0) ++
          encodeTuple j k (fun t => v t.succ)).take (encNat j).length =
          padBits (encNat j).length (v 0) := by
        conv_lhs => arg 1; rw [← hlen]
        exact List.take_left
      rw [htake]
      exact ofBits_padBits ((hv 0).trans (lt_two_pow_bits_length j))
    · intro i'
      have hdrop : (padBits (encNat j).length (v 0) ++ encodeTuple j k (fun t => v t.succ)).drop
          ((i'.succ).1 * (encNat j).length) =
          (encodeTuple j k (fun t => v t.succ)).drop (i'.1 * (encNat j).length) := by
        rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, List.drop_append, padBits_length]
        have hnil : (padBits (encNat j).length (v 0)).drop
            ((encNat j).length + i'.1 * (encNat j).length) = [] :=
          List.drop_eq_nil_of_le (by simp)
        rw [hnil, List.nil_append, Nat.add_sub_cancel_left]
      have hres := ih (fun t => v t.succ) (fun t => hv t.succ) i'
      simpa only [decodeVertex, henc, hdrop] using hres

private lemma ofBits_lt_two_pow_length (s : List Bool) : ofBits s < 2 ^ s.length := by
  induction s with
  | nil => simp [ofBits]
  | cons b s ih =>
    simp only [List.length_cons, pow_succ]
    change Nat.bit b (ofBits s) < 2 ^ s.length * 2
    rw [Nat.bit_val]
    cases b <;> simp <;> omega

private lemma padBits_ofBits_eq_of_length {b : ℕ} {s : List Bool} (hs : s.length = b) :
    padBits b (ofBits s) = s := by
  refine ofBits_injective_of_length_eq (by rw [padBits_length, hs]) ?_
  refine ofBits_padBits ?_
  rw [← hs]
  exact ofBits_lt_two_pow_length s

private lemma flatten_slices_eq {b : ℕ} (k : ℕ) (w : List Bool) (hw : w.length = k * b) :
    ((List.finRange k).map fun i => (w.drop (i.1 * b)).take b).flatten = w := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hw
    simp [hw]
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, Function.comp_def,
      List.flatten_append, List.map_singleton, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hk_le : k * b ≤ (k + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ k)
    have hpre : (w.take (k * b)).length = k * b := by
      rw [List.length_take, hw]
      exact Nat.min_eq_left hk_le
    have hmap : ((List.finRange k).map fun i => (w.drop (i.1 * b)).take b) =
        ((List.finRange k).map fun i => ((w.take (k * b)).drop (i.1 * b)).take b) := by
      refine List.map_congr_left fun i _ => ?_
      rw [List.drop_take, List.take_take]
      have hle : (i.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.2
      have hsum : i.1 * b + b ≤ k * b := by
        calc i.1 * b + b = (i.1 + 1) * b := by ring
        _ ≤ k * b := hle
      have hmin : min b (k * b - i.1 * b) = b := Nat.min_eq_left (by omega)
      rw [hmin]
    have ihw := ih (w.take (k * b)) hpre
    have hleft : ((List.finRange k).map fun i : Fin k => (w.drop (i.1 * b)).take b).flatten =
        w.take (k * b) :=
      (congrArg List.flatten hmap).trans ihw
    rw [hleft]
    have hlast : (w.drop (k * b)).take b = w.drop (k * b) := by
      refine List.take_of_length_le ?_
      rw [List.length_drop, hw, Nat.succ_mul]
      omega
    rw [hlast, List.take_append_drop]

private lemma encodeTuple_decodeVertex {j k : ℕ} (w : List Bool)
    (hw : w.length = k * (encNat j).length) :
    encodeTuple j k (fun i => decodeVertex k i (j, w)) = w := by
  unfold encodeTuple decodeVertex
  set b := (encNat j).length
  have hmap : ((List.finRange k).map fun i => padBits b (ofBits ((w.drop (i.1 * b)).take b))) =
      ((List.finRange k).map fun i => (w.drop (i.1 * b)).take b) := by
    refine List.map_congr_left fun i _ => ?_
    refine padBits_ofBits_eq_of_length ?_
    rw [List.length_take, List.length_drop, hw]
    have hle : (i.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.2
    have hsum : i.1 * b + b ≤ k * b := by
      calc i.1 * b + b = (i.1 + 1) * b := by ring
      _ ≤ k * b := hle
    exact Nat.min_eq_left (by omega)
  rw [hmap]
  exact flatten_slices_eq k w hw

/-- Type-2 NTM checking induced occurrences of a fixed ordered pattern graph `H`. -/
private noncomputable def singleOrderedPatternNTM {k : ℕ} (H : SimpleGraph (Fin k)) :
    Type2NTM where
  lenPoly := Polynomial.C k * Polynomial.X
  program := fun p => do
    let inBounds := (List.finRange k).all fun i => decide (decodeVertex k i p < p.1)
    let strictInc := (finPairs k).all fun pr =>
      decide (decodeVertex k pr.1 p < decodeVertex k pr.2 p)
    if inBounds && strictInc then
      let bs ← queryEdgeList (finPairs k) p
      let target := (finPairs k).map fun pr =>
        @decide (H.Adj pr.1 pr.2) (Classical.propDecidable _)
      pure (decide (bs = target))
    else
      pure false
  isPPT := by
    have hin : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.finRange k).all fun i => decide (decodeVertex k i p < p.1))
        (encPair encNat encBits) encBool := by
      refine computable_const_all (List.finRange k) fun i _ => ?_
      have hv := computable_decodeVertex k i
      have hj : ComputableInPolyTime (Prod.fst : ℕ × List Bool → ℕ)
          (encPair encNat encBits) encNat := ComputableInPolyTime.fst encNat encBits
      exact ComputableInPolyTime.binary_lt' hv hj
    have hmono : ComputableInPolyTime
        (fun p : ℕ × List Bool => (finPairs k).all fun pr =>
          decide (decodeVertex k pr.1 p < decodeVertex k pr.2 p))
        (encPair encNat encBits) encBool := by
      refine computable_const_all (finPairs k) fun pr _ => ?_
      exact ComputableInPolyTime.binary_lt' (computable_decodeVertex k pr.1)
        (computable_decodeVertex k pr.2)
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          ((List.finRange k).all fun i => decide (decodeVertex k i p < p.1)) &&
            ((finPairs k).all fun pr =>
              decide (decodeVertex k pr.1 p < decodeVertex k pr.2 p)))
        (encPair encNat encBits) encBool :=
      ComputableInPolyTime.bool_and.comp (hin.prod hmono)
    let htarget : List Bool := (finPairs k).map fun pr =>
      @decide (H.Adj pr.1 pr.2) (Classical.propDecidable _)
    have hq := (isOraclePPTOn_queryEdgeList (finPairs k)).map
      (ComputableInPolyTime.id'.decide_eq' (ComputableInPolyTime.const htarget))
    have hfalse : IsOraclePPTOn (encPair encNat encBits) encBool
        (fun _ => OracleComp.interpret ProbOracleComp.query
          (pure false : WordQueryComp Unit Bool)) :=
      (ComputableInPolyTime.const false).isOraclePPTOn
    have hres := IsOraclePPTOn.cond hcond hq hfalse
    convert hres using 1
    funext p
    by_cases h :
        (((List.finRange k).all fun i => decide (decodeVertex k i p < p.1)) &&
          ((finPairs k).all fun pr =>
            decide (decodeVertex k pr.1 p < decodeVertex k pr.2 p))) = true
    · simp only [h, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_pure, htarget]
      rw [bind_pure_comp]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

private lemma singleOrderedPatternNTM_accepts_iff {k : ℕ} (H : SimpleGraph (Fin k))
    (O : Set (List Bool)) (j : ℕ) (w : List Bool) :
    (singleOrderedPatternNTM H).accepts O j w = true ↔
      ∃ f : H ↪og graphOfOracle j O, ∀ i : Fin k, (f i).val = decodeVertex k i (j, w) := by
  classical
  simp only [Type2NTM.accepts, singleOrderedPatternNTM]
  by_cases hcond :
      (((List.finRange k).all fun i => decide (decodeVertex k i (j, w) < j)) &&
        ((finPairs k).all fun pr =>
          decide (decodeVertex k pr.1 (j, w) < decodeVertex k pr.2 (j, w)))) = true
  · simp only [hcond, ↓reduceIte, OracleComp.interpret_bind, interpret_queryEdgeList,
      OracleComp.interpret_pure]
    change decide (_ = _) = true ↔ _
    rw [decide_eq_true_eq]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
      forall_true_left] at hcond
    rcases hcond with ⟨hbound, hmono⟩
    constructor
    · intro hlist
      let fn : Fin k → Fin j := fun i => ⟨decodeVertex k i (j, w), hbound i⟩
      have hstrict : StrictMono fn := fun a b hab =>
        Fin.mk_lt_mk.mpr (hmono (a, b) (mem_finPairs_iff.mpr hab))
      have heq_map : ∀ {a b : Fin k}, a < b →
          ((graphOfOracle j O).Adj (fn a) (fn b) ↔ H.Adj a b) := by
        intro a b hab
        have hmem : (a, b) ∈ finPairs k := mem_finPairs_iff.mpr hab
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hi1 : idx < (List.map (fun pr => decide (encPair encNat encNat
            (min (decodeVertex k pr.1 (j, w)) (decodeVertex k pr.2 (j, w)),
              max (decodeVertex k pr.1 (j, w)) (decodeVertex k pr.2 (j, w))) ∈ O))
            (finPairs k)).length := by simpa using hidx
        have hidx_eq := congrArg (fun l => l[idx]?.getD false) hlist
        have hi2 : idx < (List.map (fun pr => decide (H.Adj pr.1 pr.2)) (finPairs k)).length := by
          simpa using hidx
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          Option.getD_some, List.getElem_map, hget] at hidx_eq
        have hlt_v : decodeVertex k a (j, w) < decodeVertex k b (j, w) :=
          hmono (a, b) (mem_finPairs_iff.mpr hab)
        have hne : fn a ≠ fn b := ne_of_lt (Fin.mk_lt_mk.mpr hlt_v)
        simp only [graphOfOracle, ne_eq, hne, not_false_eq_true, true_and]
        exact (decide_eq_decide.mp hidx_eq.symm).symm
      refine ⟨{
        toFun := fn
        inj' := hstrict.injective
        map_rel_iff' := fun {a b} => hstrict.le_iff_le
        map_adj_iff' := fun {a b} => by
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact heq_map hab
          · simp [SimpleGraph.irrefl]
          · rw [(graphOfOracle j O).adj_comm, H.adj_comm]
            exact heq_map hba }, fun i => rfl⟩
    · rintro ⟨f, hf⟩
      refine List.map_congr_left fun pr hpr => ?_
      have hlt : pr.1 < pr.2 := mem_finPairs_iff.mp hpr
      have hne : f pr.1 ≠ f pr.2 := f.injective.ne (ne_of_lt hlt)
      have hlt_v : (f pr.1).val < (f pr.2).val := f.strictMono hlt
      have hiff : (f pr.1 ≠ f pr.2 ∧
          encPair encNat encNat (min (f pr.1).val (f pr.2).val,
            max (f pr.1).val (f pr.2).val) ∈ O) ↔ H.Adj pr.1 pr.2 := f.map_adj_iff
      have hlt_d : decodeVertex k pr.1 (j, w) < decodeVertex k pr.2 (j, w) := by
        rw [← hf pr.1, ← hf pr.2]; exact hlt_v
      rw [min_eq_left (le_of_lt hlt_d), max_eq_right (le_of_lt hlt_d), ← hf pr.1, ← hf pr.2]
      refine decide_eq_decide.mpr ⟨fun hmem => hiff.mp ⟨hne, ?_⟩, fun hadj => ?_⟩
      · rwa [min_eq_left (le_of_lt hlt_v), max_eq_right (le_of_lt hlt_v)]
      · have h2 := (hiff.mpr hadj).2
        rwa [min_eq_left (le_of_lt hlt_v), max_eq_right (le_of_lt hlt_v)] at h2
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
    change false = true ↔ _
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro f hf
    apply hcond
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
      forall_true_left]
    refine ⟨fun i => ?_, fun pr hpr => ?_⟩
    · rw [← hf i]; exact (f i).2
    · rw [← hf pr.1, ← hf pr.2]
      exact f.strictMono (mem_finPairs_iff.mp hpr)

private lemma singleOrderedPatternNTM_accCount {k : ℕ} (H : SimpleGraph (Fin k))
    (O : Set (List Bool)) (j : ℕ) :
    (singleOrderedPatternNTM H).accCount O j = orderedIndCount H (graphOfOracle j O) := by
  classical
  rw [orderedIndCount_eq_card_emb, Type2NTM.accCount, acceptCount]
  have hL : (singleOrderedPatternNTM H).lenPoly.eval (encNat j).length = k * (encNat j).length := by
    simp [singleOrderedPatternNTM]
  have : Finite (H ↪og graphOfOracle j O) :=
    Finite.of_injective (fun f : H ↪og graphOfOracle j O => (f : Fin k → Fin j))
      DFunLike.coe_injective
  have : Fintype (H ↪og graphOfOracle j O) :=
    Fintype.ofFinite (H ↪og graphOfOracle j O)
  rw [Nat.card_eq_fintype_card]
  refine Finset.card_bij
    (i := fun w hw =>
      Classical.choose ((singleOrderedPatternNTM_accepts_iff H O j (List.ofFn w)).mp
        (Finset.mem_filter.mp hw).2))
    (hi := fun _ _ => Finset.mem_univ _)
    (i_inj := fun w₁ hw₁ w₂ hw₂ h => by
      have h1 := Classical.choose_spec
        ((singleOrderedPatternNTM_accepts_iff H O j (List.ofFn w₁)).mp
          (Finset.mem_filter.mp hw₁).2)
      have h2 := Classical.choose_spec
        ((singleOrderedPatternNTM_accepts_iff H O j (List.ofFn w₂)).mp
          (Finset.mem_filter.mp hw₂).2)
      have hv : (fun i => decodeVertex k i (j, List.ofFn w₁)) =
          (fun i => decodeVertex k i (j, List.ofFn w₂)) := by
        funext i
        rw [← h1 i, ← h2 i, h]
      have hl1 : (List.ofFn w₁).length = k * (encNat j).length :=
        (List.length_ofFn).trans hL
      have hl2 : (List.ofFn w₂).length = k * (encNat j).length :=
        (List.length_ofFn).trans hL
      have hl : List.ofFn w₁ = List.ofFn w₂ := by
        rw [← encodeTuple_decodeVertex (List.ofFn w₁) hl1,
          ← encodeTuple_decodeVertex (List.ofFn w₂) hl2]
        exact congrArg (encodeTuple j k) hv
      exact List.ofFn_injective hl)
    (i_surj := fun f _ => by
      let w : Fin ((singleOrderedPatternNTM H).lenPoly.eval (encNat j).length) → Bool :=
        fun t => (encodeTuple j k (fun i => (f i).val))[t.1]'
          (by rw [encodeTuple_length, ← hL]; exact t.2)
      have hof : List.ofFn w = encodeTuple j k (fun i => (f i).val) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, encodeTuple_length, hL]
        · intro idx h₁ h₂
          simp [w]
      have hacc : (singleOrderedPatternNTM H).accepts O j (List.ofFn w) = true := by
        rw [hof, singleOrderedPatternNTM_accepts_iff]
        refine ⟨f, fun i => ?_⟩
        rw [decodeVertex_encodeTuple (fun t => (f t).val) (fun t => (f t).2)]
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hacc⟩, ?_⟩
      ext i
      have hspec := Classical.choose_spec
        ((singleOrderedPatternNTM_accepts_iff H O j (List.ofFn w)).mp hacc)
      rw [hspec i, hof, decodeVertex_encodeTuple (fun t => (f t).val) (fun t => (f t).2)])

/-- **Lemma 12 (Ordered)**: If all coefficients of an ordered graph motif parameter `φ` are
nonnegative integers (`αᵢ ∈ ℕ`), then `Eval_φ ∈ #P^•`. -/
theorem lemma_12_ordered (φ : OrderedGraphMotifParam)
    (hnonneg : φ.HasNonnegIntCoeffs) :
    InType2SharpP (evalOrderedNat φ) := by
  have haux : ∀ L : List (FinGraph × ℚ), (∀ t ∈ L, ∃ n : ℕ, t.2 = n) →
      ∃ M : Type2NTM, ∀ (j : ℕ) (O : Set (List Bool)),
        (M.accCount O j : ℚ) =
          (L.map fun t => t.2 * (orderedIndCount t.1.2 (graphOfOracle j O) : ℚ)).sum := by
    intro L hL
    induction L with
    | nil =>
      exact ⟨Type2NTM.zero, fun j O => by simp [Type2NTM.zero_accCount]⟩
    | cons hd tl ih =>
      obtain ⟨c, hc⟩ := hL hd List.mem_cons_self
      obtain ⟨Mtl, hMtl⟩ := ih fun t ht => hL t (List.mem_cons_of_mem hd ht)
      refine ⟨(singleOrderedPatternNTM hd.1.2).nsmul c |>.add Mtl, fun j O => ?_⟩
      rw [Type2NTM.add_accCount, Type2NTM.nsmul_accCount, singleOrderedPatternNTM_accCount]
      push_cast
      rw [hMtl j O, List.map_cons, List.sum_cons, hc]
  obtain ⟨M, hM⟩ := haux φ.terms hnonneg
  refine ⟨M, fun j O => ?_⟩
  have hq : (M.accCount O j : ℚ) = φ.eval (graphOfOracle j O) := hM j O
  unfold evalOrderedNat
  have hnum : (φ.eval (graphOfOracle j O)).num = (M.accCount O j : ℤ) := by
    rw [← hq]; rfl
  rw [hnum]
  simp

/-- **Lemma 12 (Unordered)**: If all coefficients of an unordered graph motif parameter `φ` are
nonnegative integers (`αᵢ ∈ ℕ`), then `Eval_φ ∈ #P^•`. -/
theorem lemma_12_unordered (φ : GraphMotifParam)
    (hnonneg : φ.HasNonnegIntCoeffs) :
    InType2SharpP (evalUnorderedNat φ) := by
  have hnonneg' : φ.toOrdered.HasNonnegIntCoeffs := by
    intro t ht
    simp only [GraphMotifParam.toOrdered_terms, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨⟨p, α⟩, hmem, F, _, rfl⟩ := ht
    exact hnonneg (p, α) hmem
  obtain ⟨M, hM⟩ := lemma_12_ordered φ.toOrdered hnonneg'
  refine ⟨M, fun j O => ?_⟩
  rw [hM j O]
  unfold evalOrderedNat evalUnorderedNat
  rw [φ.toOrdered_eval]

end Papers.lipics_mfcs_2025_23

