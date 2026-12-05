module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Defs
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Data.List.UnaryCode
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Encodings and Polynomial-Time Primitives for Generalised Reachability Games

This module defines canonical binary encodings for `GenReachGame` (`encGame`) and
`MaxGenReachInstance` (`encMaxGenReach`), matching the unary-header plus flat-matrix convention of
`Cslib.Complexity.encSTCON` and `Cslib.Complexity.encDigraph`:

* `encGame G` encodes `G` as
  `1^n 0 1^s 0 1^r 0 ++ adjBits ++ isEveBits ++ targetBits`,
  enabling both direct random-access indexing in logarithmic-space `CounterProgram`s and
  compositional `ComputableInPolyTime` certificates on multi-tape Turing machines.
* `encMaxGenReach x` encodes `(x.game, x.threshold)` via `encPair encGame encNat`
  (binary threshold).
* Executable bitvector attractor computation `attrBits` and polynomial-time syntactic predicates
  (`isEveOnlyBool`, `isAdamOnlyBool`, `allTargetsCardBool`, `distinctTargetRows`) proved
  `ComputableInPolyTime` and equivalent to the semantic definitions in `Defs.lean`.
-/

public section

namespace Papers.arxiv_2509_14091

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Bit-Level Encoding of `GenReachGame` -/

namespace GenReachGame

variable (G : GenReachGame)

/-- Flat adjacency matrix bits of length `n * n`, row by row. -/
@[expose]
def adjBits : List Bool :=
  adjacencyMatrix G.adj

/-- Ownership bitvector of length `n`: bit `u` is `G.isEve u`. -/
@[expose]
def isEveBits : List Bool :=
  (List.finRange G.numVerts).map G.isEve

/-- Target membership bitvector of length `r * n`, row by row. -/
@[expose]
def targetBits : List Bool :=
  (List.finRange G.numTargets).flatMap fun i => (List.finRange G.numVerts).map (G.targets i)

/-- Bit encoding of `G`: unary header `1^n 0 1^s 0 1^r 0`, followed by `adjBits` (`n * n` bits),
`isEveBits` (`n` bits), and `targetBits` (`r * n` bits). -/
@[expose]
def encode : List Bool :=
  List.replicate G.numVerts true ++ false ::
    (List.replicate G.start.val true ++ false ::
      (List.replicate G.numTargets true ++ false ::
        (G.adjBits ++ G.isEveBits ++ G.targetBits)))

theorem length_adjBits : G.adjBits.length = G.numVerts * G.numVerts :=
  length_adjacencyMatrix G.adj

theorem length_isEveBits : G.isEveBits.length = G.numVerts := by
  simp [isEveBits]

theorem length_targetBits : G.targetBits.length = G.numTargets * G.numVerts := by
  simp [targetBits, List.length_flatMap, List.map_const']

/-- Length of `G.encode`: `n + s + r + 3 + n^2 + n + r * n`. -/
theorem length_encode :
    G.encode.length =
      G.numVerts + G.start.val + G.numTargets + 3 +
        G.numVerts * G.numVerts + G.numVerts + G.numTargets * G.numVerts := by
  simp only [encode, List.length_append, List.length_replicate, List.length_cons,
    G.length_adjBits, G.length_isEveBits, G.length_targetBits]
  omega

theorem numVerts_le_length_encode : G.numVerts ≤ G.encode.length := by
  rw [G.length_encode]; omega

theorem numTargets_le_length_encode : G.numTargets ≤ G.encode.length := by
  rw [G.length_encode]; omega

theorem getD_adjBits (u v : Fin G.numVerts) :
    G.adjBits.getD (u.val * G.numVerts + v.val) false = G.adj u v :=
  getD_adjacencyMatrix G.adj u v

theorem getD_isEveBits (u : Fin G.numVerts) :
    G.isEveBits.getD u.val false = G.isEve u := by
  simp [isEveBits, List.getD_eq_getElem?_getD, u.isLt]

theorem getD_targetBits (i : Fin G.numTargets) (v : Fin G.numVerts) :
    G.targetBits.getD (i.val * G.numVerts + v.val) false = G.targets i v := by
  have hflat : ∀ (k : ℕ) (f : Fin k → List Bool),
      (∀ a, (f a).length = G.numVerts) →
      ∀ (a : Fin k) (b : Fin G.numVerts),
        ((List.finRange k).flatMap f).getD (a.val * G.numVerts + b.val) false =
          (f a).getD b.val false := by
    intro k
    induction k with
    | zero => intro _ _ a; exact Fin.elim0 a
    | succ k ih =>
      intro f hf a b
      rw [List.finRange_succ, List.flatMap_cons]
      cases a using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hf]; exact b.isLt)]
        rfl
      | succ a' =>
        simp only [Fin.val_succ, Nat.succ_mul]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hf]; omega), hf]
        have heq : a'.val * G.numVerts + G.numVerts + b.val - G.numVerts =
            a'.val * G.numVerts + b.val := by omega
        rw [heq, ← List.getD_eq_getElem?_getD, List.flatMap_map]
        exact ih (fun x => f x.succ) (fun x => hf x.succ) a' b
  have h := hflat G.numTargets (fun j => (List.finRange G.numVerts).map (G.targets j))
    (fun j => by simp) i v
  simpa [targetBits, List.getD_eq_getElem?_getD, v.isLt] using h

private theorem getElem?_encode {k : ℕ} (hk : k < G.encode.length) :
    G.encode[k]? = some (G.encode.getD k false) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- Header bit `i ≤ n`: `true` iff `i < n`. -/
theorem getElem?_encode_n {i : ℕ} (hi : i ≤ G.numVerts) :
    G.encode[i]? = some (decide (i < G.numVerts)) := by
  rw [G.getElem?_encode (by rw [G.length_encode]; omega), encode,
    List.getD_replicate_true_append_false_of_le _ hi]

/-- Header bit for `start`: at `n + 1 + i` (`i ≤ s`), `true` iff `i < s`. -/
theorem getElem?_encode_start {i : ℕ} (hi : i ≤ G.start.val) :
    G.encode[G.numVerts + 1 + i]? = some (decide (i < G.start.val)) := by
  rw [G.getElem?_encode (by rw [G.length_encode]; omega), encode,
    List.getD_replicate_true_append_false_add,
    List.getD_replicate_true_append_false_of_le _ hi]

/-- Header bit for `numTargets`: at `n + s + 2 + i` (`i ≤ r`), `true` iff `i < r`. -/
theorem getElem?_encode_numTargets {i : ℕ} (hi : i ≤ G.numTargets) :
    G.encode[G.numVerts + G.start.val + 2 + i]? = some (decide (i < G.numTargets)) := by
  rw [G.getElem?_encode (by rw [G.length_encode]; omega), encode,
    show G.numVerts + G.start.val + 2 + i = G.numVerts + 1 + (G.start.val + 1 + i) by omega,
    List.getD_replicate_true_append_false_add,
    List.getD_replicate_true_append_false_add,
    List.getD_replicate_true_append_false_of_le _ hi]

/-- Offset where the flat body (`adjBits ++ isEveBits ++ targetBits`) begins. -/
@[expose]
def bodyOffset : ℕ := G.numVerts + G.start.val + G.numTargets + 3

theorem bodyOffset_eq : G.bodyOffset = G.numVerts + G.start.val + G.numTargets + 3 := rfl

theorem encode_eq_append :
    G.encode =
      List.replicate G.numVerts true ++ false ::
      (List.replicate G.start.val true ++ false ::
      (List.replicate G.numTargets true ++ false ::
      (G.adjBits ++ G.isEveBits ++ G.targetBits))) := rfl

theorem adjBits_eq_adjacencyMatrix : G.adjBits = adjacencyMatrix G.adj := rfl

theorem isEveBits_eq_map : G.isEveBits = (List.finRange G.numVerts).map G.isEve := rfl

private theorem getD_encode_body (k : ℕ) :
    G.encode.getD (G.bodyOffset + k) false =
      (G.adjBits ++ G.isEveBits ++ G.targetBits).getD k false := by
  rw [encode, bodyOffset,
    show G.numVerts + G.start.val + G.numTargets + 3 + k =
      G.numVerts + 1 + (G.start.val + 1 + (G.numTargets + 1 + k)) by omega,
    List.getD_replicate_true_append_false_add,
    List.getD_replicate_true_append_false_add,
    List.getD_replicate_true_append_false_add]

/-- Adjacency matrix entry `(u, v)` at `bodyOffset + u * n + v`. -/
theorem getElem?_encode_adj {u v : ℕ} (hu : u < G.numVerts) (hv : v < G.numVerts) :
    G.encode[G.bodyOffset + (u * G.numVerts + v)]? = some (G.adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  have hlt : u * G.numVerts + v < G.numVerts * G.numVerts := by
    rw [Nat.mul_comm u]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hu hv
  rw [G.getElem?_encode (by rw [G.length_encode, bodyOffset]; omega), G.getD_encode_body,
    List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [G.length_adjBits]; exact hlt),
    ← List.getD_eq_getElem?_getD, G.getD_adjBits ⟨u, hu⟩ ⟨v, hv⟩]

/-- Ownership bit `isEve u` at `bodyOffset + n * n + u`. -/
theorem getElem?_encode_isEve {u : ℕ} (hu : u < G.numVerts) :
    G.encode[G.bodyOffset + G.numVerts * G.numVerts + u]? = some (G.isEve ⟨u, hu⟩) := by
  rw [Nat.add_assoc, G.getElem?_encode (by rw [G.length_encode, bodyOffset]; omega),
    G.getD_encode_body, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [G.length_adjBits]; omega),
    G.length_adjBits, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [G.length_isEveBits]; exact hu),
    ← List.getD_eq_getElem?_getD, G.getD_isEveBits ⟨u, hu⟩]

/-- Target membership bit `targets i v` at `bodyOffset + n * n + n + (i * n + v)`. -/
theorem getElem?_encode_target {i v : ℕ} (hi : i < G.numTargets) (hv : v < G.numVerts) :
    G.encode[G.bodyOffset + G.numVerts * G.numVerts + G.numVerts + (i * G.numVerts + v)]? =
      some (G.targets ⟨i, hi⟩ ⟨v, hv⟩) := by
  have hlt : i * G.numVerts + v < G.numTargets * G.numVerts := by
    calc i * G.numVerts + v < i * G.numVerts + G.numVerts := Nat.add_lt_add_left hv _
      _ = (i + 1) * G.numVerts := by ring
      _ ≤ G.numTargets * G.numVerts := Nat.mul_le_mul_right _ hi
  have hidx : G.bodyOffset + G.numVerts * G.numVerts + G.numVerts + (i * G.numVerts + v) =
      G.bodyOffset + (G.numVerts * G.numVerts + G.numVerts + (i * G.numVerts + v)) := by omega
  rw [hidx, G.getElem?_encode (by rw [G.length_encode, bodyOffset]; omega),
    G.getD_encode_body, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [G.length_adjBits, G.length_isEveBits]),
    List.length_append, G.length_adjBits, G.length_isEveBits, Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD, G.getD_targetBits ⟨i, hi⟩ ⟨v, hv⟩]

/-- `GenReachGame.encode` is injective. -/
theorem encode_injective : Function.Injective encode := by
  rintro ⟨n₁, adj₁, df₁, eve₁, s₁, r₁, t₁⟩ ⟨n₂, adj₂, df₂, eve₂, s₂, r₂, t₂⟩ h
  simp only [encode] at h
  obtain ⟨rfl, h⟩ := List.replicate_true_append_false_inj h
  obtain ⟨hs, h⟩ := List.replicate_true_append_false_inj h
  obtain ⟨rfl, h⟩ := List.replicate_true_append_false_inj h
  have hs' : s₁ = s₂ := Fin.ext hs
  subst hs'
  have hlen12 : (adjacencyMatrix adj₁ ++ (List.finRange n₁).map eve₁).length =
      (adjacencyMatrix adj₂ ++ (List.finRange n₁).map eve₂).length := by
    simp [length_adjacencyMatrix]
  obtain ⟨h12, ht⟩ := List.append_inj h hlen12
  have hlen1 : (adjacencyMatrix adj₁).length = (adjacencyMatrix adj₂).length := by
    simp [length_adjacencyMatrix]
  obtain ⟨hadj, heve⟩ := List.append_inj h12 hlen1
  have hadj' : adj₁ = adj₂ := adjacencyMatrix_injective hadj
  subst hadj'
  have heve' : eve₁ = eve₂ := by
    funext u
    have h1 := getD_isEveBits ⟨n₁, adj₁, df₁, eve₁, s₁, r₁, t₁⟩ u
    have h2 := getD_isEveBits ⟨n₁, adj₁, df₂, eve₂, s₁, r₁, t₂⟩ u
    exact h1.symm.trans ((congrArg (fun l : List Bool => l.getD u.val false) heve).trans h2)
  subst heve'
  have ht' : t₁ = t₂ := by
    funext i v
    have h1 := getD_targetBits ⟨n₁, adj₁, df₁, eve₁, s₁, r₁, t₁⟩ i v
    have h2 := getD_targetBits ⟨n₁, adj₁, df₂, eve₁, s₁, r₁, t₂⟩ i v
    exact h1.symm.trans
      ((congrArg (fun l : List Bool => l.getD (i.val * n₁ + v.val) false) ht).trans h2)
  subst ht'
  rfl

end GenReachGame

/-- Canonical binary encoding of `GenReachGame`. -/
@[expose]
def encGame : GenReachGame ↪ List Bool :=
  ⟨GenReachGame.encode, GenReachGame.encode_injective⟩

@[simp]
theorem encGame_apply (G : GenReachGame) : encGame G = G.encode := rfl

/-- Canonical binary encoding of `MaxGenReachInstance` pairing `encGame` with binary `encNat`. -/
@[expose]
def encMaxGenReach : MaxGenReachInstance ↪ List Bool :=
  ⟨fun x => encPair encGame encNat (x.game, x.threshold), fun x y h => by
    have h' := (encPair encGame encNat).injective h
    exact MaxGenReachInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

@[simp]
theorem encMaxGenReach_apply (x : MaxGenReachInstance) :
    encMaxGenReach x = encPair encGame encNat (x.game, x.threshold) := rfl

/-- `GenReach` restricted to games with at most `c * Nat.log 2 (encGame G).length` non-singleton
target sets (Corollary 1, `main.tex:532–534`). -/
@[expose]
def GenReachLogNonSingleton (c : ℕ) : Set GenReachGame :=
  {G | G.nonSingletonTargets.card ≤ c * Nat.log 2 (encGame G).length ∧ G.EvWinsGenReach}

theorem mem_GenReachLogNonSingleton_iff {c : ℕ} {G : GenReachGame} :
    G ∈ GenReachLogNonSingleton c ↔
      G.nonSingletonTargets.card ≤ c * Nat.log 2 (encGame G).length ∧ G.EvWinsGenReach := Iff.rfl

/-! ### Polynomial-Time Extractors and Constructors for `encGame` and `encMaxGenReach` -/

section PolyTimeGame

open ComputableInPolyTime

private theorem drop_replicate_true_append_false (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).drop (n + 1) = rest := by
  rw [List.drop_append]
  simp

private theorem idxOf_false_replicate_true_append_false (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).idxOf false = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]

private theorem computableInPolyTime_idxOf_false :
    ComputableInPolyTime (fun w : List Bool => w.idxOf false) encBits encUnary :=
  (idxOf encBool).comp ((bitsToList.comp id').prod (const false))

/-- `G ↦ G.encode` is computable in polynomial time from `encGame` to `encBits`. -/
@[fun_prop]
theorem computableInPolyTime_encode :
    ComputableInPolyTime GenReachGame.encode encGame encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `G ↦ G.numVerts` is computable in polynomial time (into unary). -/
@[fun_prop]
theorem computableInPolyTime_numVerts :
    ComputableInPolyTime GenReachGame.numVerts encGame encUnary :=
  (computableInPolyTime_idxOf_false.comp computableInPolyTime_encode).of_enc_eq fun G =>
    congrArg encUnary (idxOf_false_replicate_true_append_false G.numVerts _).symm

/-- `G ↦ G.start.val` is computable in polynomial time (into unary). -/
@[fun_prop]
theorem computableInPolyTime_startVal :
    ComputableInPolyTime (fun G : GenReachGame => G.start.val) encGame encUnary := by
  have hdrop : ComputableInPolyTime (fun G : GenReachGame => G.encode.drop (G.numVerts + 1))
      encGame encBits :=
    bitsDropWithInput computableInPolyTime_encode
      (unary_add.comp (computableInPolyTime_numVerts.prod (const 1)))
  refine (computableInPolyTime_idxOf_false.comp hdrop).of_enc_eq fun G => congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [GenReachGame.encode, drop_replicate_true_append_false,
    idxOf_false_replicate_true_append_false]

/-- `G ↦ G.numTargets` is computable in polynomial time (into unary). -/
@[fun_prop]
theorem computableInPolyTime_numTargets :
    ComputableInPolyTime GenReachGame.numTargets encGame encUnary := by
  have hofs : ComputableInPolyTime (fun G : GenReachGame => G.numVerts + G.start.val + 2)
      encGame encUnary := by
    have h1 := unary_add.comp (computableInPolyTime_numVerts.prod computableInPolyTime_startVal)
    exact unary_add.comp (h1.prod (const 2))
  have hdrop : ComputableInPolyTime
      (fun G : GenReachGame => G.encode.drop (G.numVerts + G.start.val + 2)) encGame encBits :=
    bitsDropWithInput computableInPolyTime_encode hofs
  refine (computableInPolyTime_idxOf_false.comp hdrop).of_enc_eq fun G => congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [GenReachGame.encode,
    show G.numVerts + G.start.val + 2 = (G.numVerts + 1) + (G.start.val + 1) by omega,
    ← List.drop_drop, drop_replicate_true_append_false, drop_replicate_true_append_false,
    idxOf_false_replicate_true_append_false]

/-- `G ↦ G.bodyOffset` is computable in polynomial time (into unary). -/
@[fun_prop]
theorem computableInPolyTime_bodyOffset :
    ComputableInPolyTime GenReachGame.bodyOffset encGame encUnary := by
  have h1 := unary_add.comp (computableInPolyTime_numVerts.prod computableInPolyTime_startVal)
  have h2 := unary_add.comp (h1.prod computableInPolyTime_numTargets)
  exact unary_add.comp (h2.prod (const 3))

private theorem drop_bodyOffset (G : GenReachGame) :
    G.encode.drop G.bodyOffset = G.adjBits ++ G.isEveBits ++ G.targetBits := by
  rw [GenReachGame.encode, GenReachGame.bodyOffset,
    show G.numVerts + G.start.val + G.numTargets + 3 =
      ((G.numVerts + 1) + (G.start.val + 1)) + (G.numTargets + 1) by omega,
    ← List.drop_drop (i := G.numTargets + 1),
    ← List.drop_drop (i := G.start.val + 1),
    drop_replicate_true_append_false, drop_replicate_true_append_false,
    drop_replicate_true_append_false]

/-- `G ↦ G.adjBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_adjBits :
    ComputableInPolyTime GenReachGame.adjBits encGame encBits := by
  have hbody := bitsDropWithInput computableInPolyTime_encode computableInPolyTime_bodyOffset
  have hlen := unary_mul.comp (computableInPolyTime_numVerts.prod computableInPolyTime_numVerts)
  refine (bitsTakeWithInput hbody hlen).of_enc_eq fun G => congrArg encBits ?_
  dsimp only [Function.comp_apply]
  rw [drop_bodyOffset, List.append_assoc, List.take_left' G.length_adjBits]

/-- `G ↦ G.isEveBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isEveBits :
    ComputableInPolyTime GenReachGame.isEveBits encGame encBits := by
  have hofs := unary_add.comp (computableInPolyTime_bodyOffset.prod
    (unary_mul.comp (computableInPolyTime_numVerts.prod computableInPolyTime_numVerts)))
  have hdrop := bitsDropWithInput computableInPolyTime_encode hofs
  refine (bitsTakeWithInput hdrop computableInPolyTime_numVerts).of_enc_eq fun G =>
    congrArg encBits ?_
  dsimp only [Function.comp_apply]
  rw [← List.drop_drop, drop_bodyOffset, List.append_assoc,
    List.drop_left' G.length_adjBits, List.take_left' G.length_isEveBits]

/-- `G ↦ G.targetBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_targetBits :
    ComputableInPolyTime GenReachGame.targetBits encGame encBits := by
  have h1 := unary_mul.comp (computableInPolyTime_numVerts.prod computableInPolyTime_numVerts)
  have h2 := unary_add.comp (h1.prod computableInPolyTime_numVerts)
  have hofs := unary_add.comp (computableInPolyTime_bodyOffset.prod h2)
  refine (bitsDropWithInput computableInPolyTime_encode hofs).of_enc_eq fun G =>
    congrArg encBits ?_
  dsimp only [Function.comp_apply]
  rw [← List.drop_drop, drop_bodyOffset, List.drop_left' (by
    simp [G.length_adjBits, G.length_isEveBits])]

/-- Constructor lemma: a map `f : α → GenReachGame` is polynomial-time whenever its six encoded
components (`numVerts`, `start`, `numTargets`, `adjBits`, `isEveBits`, `targetBits`) are
polynomial-time. -/
theorem computableInPolyTime_toGame {α : Type} {encIn : α ↪ List Bool} {f : α → GenReachGame}
    (hn : ComputableInPolyTime (fun a => (f a).numVerts) encIn encUnary)
    (hs : ComputableInPolyTime (fun a => (f a).start.val) encIn encUnary)
    (hr : ComputableInPolyTime (fun a => (f a).numTargets) encIn encUnary)
    (hadj : ComputableInPolyTime (fun a => (f a).adjBits) encIn encBits)
    (heve : ComputableInPolyTime (fun a => (f a).isEveBits) encIn encBits)
    (htgt : ComputableInPolyTime (fun a => (f a).targetBits) encIn encBits) :
    ComputableInPolyTime f encIn encGame := by
  have hconsF : ComputableInPolyTime (fun w : List Bool => false :: w) encBits encBits :=
    bitsAppend (const [false]) id'
  have h1 : ComputableInPolyTime (fun a => (f a).adjBits ++ (f a).isEveBits ++ (f a).targetBits)
      encIn encBits :=
    bitsAppend (bitsAppend hadj heve) htgt
  have h2 : ComputableInPolyTime
      (fun a => List.replicate (f a).numTargets true ++
        false :: ((f a).adjBits ++ (f a).isEveBits ++ (f a).targetBits)) encIn encBits :=
    bitsAppend ((bitsReplicate true).comp hr) (hconsF.comp h1)
  have h3 : ComputableInPolyTime
      (fun a => List.replicate (f a).start.val true ++
        false :: (List.replicate (f a).numTargets true ++
          false :: ((f a).adjBits ++ (f a).isEveBits ++ (f a).targetBits))) encIn encBits :=
    bitsAppend ((bitsReplicate true).comp hs) (hconsF.comp h2)
  have h4 : ComputableInPolyTime (fun a => (f a).encode) encIn encBits :=
    bitsAppend ((bitsReplicate true).comp hn) (hconsF.comp h3)
  exact h4.of_enc_eq fun _ => rfl

/-- Projection `x ↦ x.game` is polynomial-time from `encMaxGenReach` to `encGame`. -/
@[fun_prop]
theorem computableInPolyTime_maxGenReach_game :
    ComputableInPolyTime MaxGenReachInstance.game encMaxGenReach encGame := by
  have hpair : ComputableInPolyTime (fun x : MaxGenReachInstance => (x.game, x.threshold))
      encMaxGenReach (encPair encGame encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (fst encGame encNat).comp hpair

/-- Projection `x ↦ x.threshold` is polynomial-time from `encMaxGenReach` to `encNat`. -/
@[fun_prop]
theorem computableInPolyTime_maxGenReach_threshold :
    ComputableInPolyTime MaxGenReachInstance.threshold encMaxGenReach encNat := by
  have hpair : ComputableInPolyTime (fun x : MaxGenReachInstance => (x.game, x.threshold))
      encMaxGenReach (encPair encGame encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (snd encGame encNat).comp hpair

/-- Constructor `⟨g a, k a⟩` is polynomial-time into `encMaxGenReach`. -/
theorem computableInPolyTime_maxGenReach_mk {α : Type} {encIn : α ↪ List Bool}
    {g : α → GenReachGame} {k : α → ℕ}
    (hg : ComputableInPolyTime g encIn encGame)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun a => (⟨g a, k a⟩ : MaxGenReachInstance)) encIn encMaxGenReach :=
  (hg.prod hk).of_enc_eq fun _ => rfl

/-! ### Executable Bitvector Queries and Attractor Computation in Polynomial Time -/

/-- Executable edge test on natural vertex indices. -/
@[expose]
def adjAt (G : GenReachGame) (u v : ℕ) : Bool :=
  G.adjBits.getD (u * G.numVerts + v) false

theorem adjAt_eq (G : GenReachGame) (u v : Fin G.numVerts) :
    adjAt G u.val v.val = G.adj u v :=
  G.getD_adjBits u v

/-- Executable ownership test on natural vertex indices. -/
@[expose]
def isEveAt (G : GenReachGame) (u : ℕ) : Bool :=
  G.isEveBits.getD u false

theorem isEveAt_eq (G : GenReachGame) (u : Fin G.numVerts) :
    isEveAt G u.val = G.isEve u :=
  G.getD_isEveBits u

/-- Executable `i`-th target set as a bitvector of length `G.numVerts`. -/
@[expose]
def targetRow (G : GenReachGame) (i : ℕ) : List Bool :=
  (G.targetBits.drop (i * G.numVerts)).take G.numVerts

theorem length_targetRow {G : GenReachGame} {i : ℕ} (hi : i < G.numTargets) :
    (targetRow G i).length = G.numVerts := by
  simp only [targetRow, List.length_take, List.length_drop, G.length_targetBits]
  have hle : (i + 1) * G.numVerts ≤ G.numTargets * G.numVerts := Nat.mul_le_mul_right _ hi
  have : G.numVerts ≤ G.numTargets * G.numVerts - i * G.numVerts := by
    rw [Nat.succ_mul] at hle; omega
  exact Nat.min_eq_left this

theorem getD_targetRow (G : GenReachGame) (i : Fin G.numTargets) (v : Fin G.numVerts) :
    (targetRow G i.val).getD v.val false = G.targets i v := by
  rw [targetRow, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt v.isLt, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD]
  exact G.getD_targetBits i v

theorem targetRow_eq_iff (G : GenReachGame) (i j : Fin G.numTargets) :
    targetRow G i.val = targetRow G j.val ↔ G.targetSet i = G.targetSet j := by
  constructor
  · intro h
    ext v
    simp only [GenReachGame.mem_targetSet, ← getD_targetRow G i v, ← getD_targetRow G j v, h]
  · intro h
    refine List.ext_getElem
      (by rw [length_targetRow i.isLt, length_targetRow j.isLt]) fun v hv _ => ?_
    rw [length_targetRow i.isLt] at hv
    have hmem : (⟨v, hv⟩ : Fin G.numVerts) ∈ G.targetSet i ↔
        (⟨v, hv⟩ : Fin G.numVerts) ∈ G.targetSet j := by rw [h]
    simp only [GenReachGame.mem_targetSet, ← getD_targetRow, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_targetRow i.isLt]; exact hv),
      List.getElem?_eq_getElem (by rw [length_targetRow j.isLt]; exact hv),
      Option.getD_some] at hmem
    exact Bool.eq_iff_iff.mpr hmem

/-- Count of `true` bits in a bitvector. -/
@[expose]
def popcount (w : List Bool) : ℕ :=
  w.countP id

theorem popcount_targetRow (G : GenReachGame) (i : Fin G.numTargets) :
    popcount (targetRow G i.val) = (G.targetSet i).card := by
  have h1 : targetRow G i.val = (List.finRange G.numVerts).map (G.targets i) := by
    refine List.ext_getElem (by simp [length_targetRow i.isLt]) fun v hv _ => ?_
    rw [length_targetRow i.isLt] at hv
    have hget := getD_targetRow G i ⟨v, hv⟩
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_targetRow i.isLt]; exact hv),
      Option.getD_some] at hget
    simpa [hv] using hget
  rw [popcount, h1, List.countP_map, G.targetSet_eq_filter]
  have h2 : (List.finRange G.numVerts).countP (id ∘ G.targets i) =
      ((List.finRange G.numVerts).filter (fun v => G.targets i v)).length := by
    rw [List.countP_eq_length_filter]; rfl
  rw [h2, ← List.toFinset_card_of_nodup ((List.nodup_finRange G.numVerts).filter _)]
  congr 1
  ext v
  simp

/-- One step of Eve-attractor on a bitvector `S` of length `G.numVerts`. -/
@[expose]
def attrStepBits (G : GenReachGame) (S : List Bool) : List Bool :=
  (List.range G.numVerts).map fun u =>
    S.getD u false ||
      if isEveAt G u then
        (List.range G.numVerts).any fun v => adjAt G u v && S.getD v false
      else
        (List.range G.numVerts).all fun v => !adjAt G u v || S.getD v false

/-- `k`-step Eve-attractor on a bitvector `S` of length `G.numVerts`. -/
@[expose]
def attrBits (G : GenReachGame) (S : List Bool) : List Bool :=
  (attrStepBits G)^[G.numVerts] S

/-- Bitvector characteristic function of a `Finset (Fin G.numVerts)`. -/
@[expose]
def finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) : List Bool :=
  (List.finRange G.numVerts).map fun u => decide (u ∈ S)

theorem length_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) :
    (finsetToBits G S).length = G.numVerts := by
  simp [finsetToBits]

theorem getD_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) (u : Fin G.numVerts) :
    (finsetToBits G S).getD u.val false = decide (u ∈ S) := by
  simp [finsetToBits, List.getD_eq_getElem?_getD, u.isLt]

theorem getElem_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) {u : ℕ}
    (hu : u < (finsetToBits G S).length) :
    (finsetToBits G S)[u]'hu = decide (⟨u, by rwa [length_finsetToBits] at hu⟩ ∈ S) := by
  simp [finsetToBits]

theorem popcount_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) :
    popcount (finsetToBits G S) = S.card := by
  rw [popcount, finsetToBits, List.countP_map]
  have h1 : (List.finRange G.numVerts).countP (id ∘ fun w => decide (w ∈ S)) =
      ((List.finRange G.numVerts).filter (fun w => decide (w ∈ S))).length := by
    rw [List.countP_eq_length_filter]; rfl
  rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange G.numVerts).filter _)]
  congr 1; ext x; simp

theorem attrStepBits_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) :
    attrStepBits G (finsetToBits G S) = finsetToBits G (G.attrStep S) := by
  refine List.ext_getElem (by simp [attrStepBits, finsetToBits]) fun u hu _ => ?_
  simp only [attrStepBits, List.length_map, List.length_range] at hu
  have hL : (attrStepBits G (finsetToBits G S))[u] =
      ((finsetToBits G S).getD u false ||
        if isEveAt G u then
          (List.range G.numVerts).any fun v => adjAt G u v && (finsetToBits G S).getD v false
        else
          (List.range G.numVerts).all fun v =>
            !adjAt G u v || (finsetToBits G S).getD v false) := by
    simp [attrStepBits]
  have hR : (finsetToBits G (G.attrStep S))[u] = decide (⟨u, hu⟩ ∈ G.attrStep S) := by
    simp [finsetToBits]
  rw [hL, hR, getD_finsetToBits G S ⟨u, hu⟩, isEveAt_eq G ⟨u, hu⟩]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, G.mem_attrStep]
  apply or_congr_right
  cases he : G.isEve ⟨u, hu⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', false_and, true_and, false_or]
    constructor
    · intro h v hadj
      have hv := h v.val v.isLt
      rw [adjAt_eq G ⟨u, hu⟩ v, getD_finsetToBits, hadj] at hv
      simpa using hv
    · intro h v hv
      rw [adjAt_eq G ⟨u, hu⟩ ⟨v, hv⟩, getD_finsetToBits G S ⟨v, hv⟩]
      cases hadj : G.adj ⟨u, hu⟩ ⟨v, hv⟩
      · exact Or.inl rfl
      · exact Or.inr (decide_eq_true (h ⟨v, hv⟩ hadj))
  · simp only [↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro ⟨v, hv, hadj, hS⟩
      rw [adjAt_eq G ⟨u, hu⟩ ⟨v, hv⟩] at hadj
      rw [getD_finsetToBits G S ⟨v, hv⟩, decide_eq_true_eq] at hS
      exact ⟨⟨v, hv⟩, hadj, hS⟩
    · rintro ⟨v, hadj, hS⟩
      refine ⟨v.val, v.isLt, ?_, ?_⟩
      · rwa [adjAt_eq G ⟨u, hu⟩ v]
      · rw [getD_finsetToBits]; exact decide_eq_true hS

/-- `attrBits` computes the exact characteristic bitvector of `G.attr S`. -/
theorem attrBits_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts)) :
    attrBits G (finsetToBits G S) = finsetToBits G (G.attr S) := by
  have hiter : ∀ k, (attrStepBits G)^[k] (finsetToBits G S) = finsetToBits G (G.attrIter S k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, attrStepBits_finsetToBits, G.attrIter_succ]
  exact hiter G.numVerts

theorem getD_attrBits_finsetToBits (G : GenReachGame) (S : Finset (Fin G.numVerts))
    (u : Fin G.numVerts) :
    (attrBits G (finsetToBits G S)).getD u.val false = decide (u ∈ G.attr S) := by
  rw [attrBits_finsetToBits, getD_finsetToBits]

theorem targetRow_eq_finsetToBits (G : GenReachGame) (i : Fin G.numTargets) :
    targetRow G i.val = finsetToBits G (G.targetSet i) := by
  refine List.ext_getElem (by rw [length_targetRow i.isLt, length_finsetToBits]) fun v hv _ => ?_
  rw [length_targetRow i.isLt] at hv
  have h1 := getD_targetRow G i ⟨v, hv⟩
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_targetRow i.isLt]; exact hv), Option.getD_some] at h1
  simp [finsetToBits, h1]

@[fun_prop]
theorem computableInPolyTime_adjAt :
    ComputableInPolyTime (fun p : (GenReachGame × ℕ) × ℕ => adjAt p.1.1 p.1.2 p.2)
      (encPair (encPair encGame encUnary) encUnary) encBool := by
  have hG : ComputableInPolyTime (fun p : (GenReachGame × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGame encUnary) encUnary) encGame := (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : (GenReachGame × ℕ) × ℕ => p.1.2)
      (encPair (encPair encGame encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (GenReachGame × ℕ) × ℕ => p.2)
      (encPair (encPair encGame encUnary) encUnary) encUnary := snd _ _
  have hidx := unary_add.comp
    ((unary_mul.comp (hu.prod (computableInPolyTime_numVerts.comp hG))).prod hv)
  exact bitsGetDWithInput (computableInPolyTime_adjBits.comp hG) hidx false

@[fun_prop]
theorem computableInPolyTime_isEveAt :
    ComputableInPolyTime (fun p : GenReachGame × ℕ => isEveAt p.1 p.2)
      (encPair encGame encUnary) encBool :=
  bitsGetDWithInput (computableInPolyTime_isEveBits.comp (fst _ _)) (snd _ _) false

@[fun_prop]
theorem computableInPolyTime_targetRow :
    ComputableInPolyTime (fun p : GenReachGame × ℕ => targetRow p.1 p.2)
      (encPair encGame encUnary) encBits := by
  have hG : ComputableInPolyTime (fun p : GenReachGame × ℕ => p.1)
      (encPair encGame encUnary) encGame := fst _ _
  have hi : ComputableInPolyTime (fun p : GenReachGame × ℕ => p.2)
      (encPair encGame encUnary) encUnary := snd _ _
  have hofs := unary_mul.comp (hi.prod (computableInPolyTime_numVerts.comp hG))
  exact bitsTakeWithInput (bitsDropWithInput (computableInPolyTime_targetBits.comp hG) hofs)
    (computableInPolyTime_numVerts.comp hG)

@[fun_prop]
theorem computableInPolyTime_popcount :
    ComputableInPolyTime popcount encBits encUnary :=
  bitsCountPWithInput id' (snd _ _)

@[fun_prop]
theorem computableInPolyTime_attrStepBits :
    ComputableInPolyTime (fun p : GenReachGame × List Bool => attrStepBits p.1 p.2)
      (encPair encGame encBits) encBits := by
  have hG : ComputableInPolyTime (fun p : GenReachGame × List Bool => p.1)
      (encPair encGame encBits) encGame := fst _ _
  have hS : ComputableInPolyTime (fun p : GenReachGame × List Bool => p.2)
      (encPair encGame encBits) encBits := snd _ _
  have hrng : ComputableInPolyTime (fun p : GenReachGame × List Bool => List.range p.1.numVerts)
      (encPair encGame encBits) (encList encUnary) :=
    range.comp (computableInPolyTime_numVerts.comp hG)
  refine mapToBitsWithInput hrng ?_
  -- Inner callback on `q : (GenReachGame × List Bool) × ℕ`
  have hqG : ComputableInPolyTime (fun q : (GenReachGame × List Bool) × ℕ => q.1.1)
      (encPair (encPair encGame encBits) encUnary) encGame := (fst _ _).comp (fst _ _)
  have hqS : ComputableInPolyTime (fun q : (GenReachGame × List Bool) × ℕ => q.1.2)
      (encPair (encPair encGame encBits) encUnary) encBits := (snd _ _).comp (fst _ _)
  have hqu : ComputableInPolyTime (fun q : (GenReachGame × List Bool) × ℕ => q.2)
      (encPair (encPair encGame encBits) encUnary) encUnary := snd _ _
  have hSu := bitsGetDWithInput hqS hqu false
  have heve := computableInPolyTime_isEveAt.comp (hqG.prod hqu)
  have hqrng : ComputableInPolyTime
      (fun q : (GenReachGame × List Bool) × ℕ => List.range q.1.1.numVerts)
      (encPair (encPair encGame encBits) encUnary) (encList encUnary) :=
    range.comp (computableInPolyTime_numVerts.comp hqG)
  have hany : ComputableInPolyTime
      (fun q : (GenReachGame × List Bool) × ℕ =>
        (List.range q.1.1.numVerts).any fun v => adjAt q.1.1 q.2 v && q.1.2.getD v false)
      (encPair (encPair encGame encBits) encUnary) encBool := by
    refine anyWithInput hqrng ?_
    let encR := encPair (encPair (encPair encGame encBits) encUnary) encUnary
    have hrG : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.1.1.1)
        encR encGame :=
      ((fst encGame encBits).comp (fst (encPair encGame encBits) encUnary)).comp
        (fst (encPair (encPair encGame encBits) encUnary) encUnary)
    have hrS : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.1.1.2)
        encR encBits :=
      ((snd encGame encBits).comp (fst (encPair encGame encBits) encUnary)).comp
        (fst (encPair (encPair encGame encBits) encUnary) encUnary)
    have hru : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.1.2)
        encR encUnary :=
      (snd (encPair encGame encBits) encUnary).comp
        (fst (encPair (encPair encGame encBits) encUnary) encUnary)
    have hrv : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.2)
        encR encUnary :=
      snd (encPair (encPair encGame encBits) encUnary) encUnary
    exact bool_and.comp
      ((computableInPolyTime_adjAt.comp ((hrG.prod hru).prod hrv)).prod
        (bitsGetDWithInput hrS hrv false))
  have hall : ComputableInPolyTime
      (fun q : (GenReachGame × List Bool) × ℕ =>
        (List.range q.1.1.numVerts).all fun v => !adjAt q.1.1 q.2 v || q.1.2.getD v false)
      (encPair (encPair encGame encBits) encUnary) encBool := by
    refine allWithInput hqrng ?_
    let encR := encPair (encPair (encPair encGame encBits) encUnary) encUnary
    have hrG : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.1.1.1)
        encR encGame :=
      ((fst encGame encBits).comp (fst (encPair encGame encBits) encUnary)).comp
        (fst (encPair (encPair encGame encBits) encUnary) encUnary)
    have hrS : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.1.1.2)
        encR encBits :=
      ((snd encGame encBits).comp (fst (encPair encGame encBits) encUnary)).comp
        (fst (encPair (encPair encGame encBits) encUnary) encUnary)
    have hru : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.1.2)
        encR encUnary :=
      (snd (encPair encGame encBits) encUnary).comp
        (fst (encPair (encPair encGame encBits) encUnary) encUnary)
    have hrv : ComputableInPolyTime (fun r : ((GenReachGame × List Bool) × ℕ) × ℕ => r.2)
        encR encUnary :=
      snd (encPair (encPair encGame encBits) encUnary) encUnary
    exact bool_or.comp
      ((bool_not.comp (computableInPolyTime_adjAt.comp ((hrG.prod hru).prod hrv))).prod
        (bitsGetDWithInput hrS hrv false))
  exact bool_or.comp (hSu.prod (ite heve hany hall))

/-- `attrBits` is computable in polynomial time on `(G, S)`. -/
@[fun_prop]
theorem computableInPolyTime_attrBits :
    ComputableInPolyTime (fun p : GenReachGame × List Bool => attrBits p.1 p.2)
      (encPair encGame encBits) encBits := by
  have hcount : ComputableInPolyTime (fun p : GenReachGame × List Bool => p.1.numVerts)
      (encPair encGame encBits) encUnary :=
    computableInPolyTime_numVerts.comp (fst encGame encBits)
  have hinit : ComputableInPolyTime (fun p : GenReachGame × List Bool => p.2)
      (encPair encGame encBits) encBits := snd encGame encBits
  have hstep : ComputableInPolyTime
      (fun q : (GenReachGame × List Bool) × List Bool => attrStepBits q.1.1 q.2)
      (encPair (encPair encGame encBits) encBits) encBits :=
    computableInPolyTime_attrStepBits.comp
      (((fst encGame encBits).comp (fst (encPair encGame encBits) encBits)).prod
        (snd (encPair encGame encBits) encBits))
  refine iterateWithInput_of_bounded_growth hcount hinit hstep
    (growth := fun p => p.1.numVerts) ⟨?_, fun p S => ?_⟩
  · refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have h1 := p.1.numVerts_le_length_encode
    have h2 : (encGame p.1).length ≤ (encPair encGame encBits p).length := by
      have := length_le_encPair_left encGame encBits p
      simpa using this
    simp only [one_mul, pow_one, encGame_apply] at h2 ⊢
    omega
  · simp only [encBits_apply, attrStepBits, List.length_map, List.length_range]
    omega

/-! ### Executable Syntactic Predicates in Polynomial Time -/

/-- Executable check for `G.IsEveOnly`. -/
@[expose]
def isEveOnlyBool (G : GenReachGame) : Bool :=
  G.isEveBits.all id

theorem isEveOnlyBool_eq_true_iff (G : GenReachGame) :
    isEveOnlyBool G = true ↔ G.IsEveOnly := by
  simp only [isEveOnlyBool, GenReachGame.isEveBits, List.all_map, List.all_eq_true,
    List.mem_finRange, Function.comp_apply, id_eq, forall_const, G.isEveOnly_iff]

@[fun_prop]
theorem computableInPolyTime_isEveOnlyBool :
    ComputableInPolyTime isEveOnlyBool encGame encBool :=
  bitsAllWithInput computableInPolyTime_isEveBits (snd _ _)

/-- Executable check for `G.IsAdamOnly`. -/
@[expose]
def isAdamOnlyBool (G : GenReachGame) : Bool :=
  G.isEveBits.all fun b => !b

theorem isAdamOnlyBool_eq_true_iff (G : GenReachGame) :
    isAdamOnlyBool G = true ↔ G.IsAdamOnly := by
  simp only [isAdamOnlyBool, GenReachGame.isEveBits, List.all_map, List.all_eq_true,
    List.mem_finRange, Function.comp_apply, Bool.not_eq_true', forall_const,
    G.isAdamOnly_iff]

@[fun_prop]
theorem computableInPolyTime_isAdamOnlyBool :
    ComputableInPolyTime isAdamOnlyBool encGame encBool :=
  bitsAllWithInput computableInPolyTime_isEveBits (bool_not.comp (snd _ _))

/-- Executable check for `G.AllTargetsCard c`. -/
@[expose]
def allTargetsCardBool (c : ℕ) (G : GenReachGame) : Bool :=
  (List.range G.numTargets).all fun i => popcount (targetRow G i) == c

theorem allTargetsCardBool_eq_true_iff (c : ℕ) (G : GenReachGame) :
    allTargetsCardBool c G = true ↔ G.AllTargetsCard c := by
  simp only [allTargetsCardBool, List.all_eq_true, List.mem_range, beq_iff_eq,
    G.allTargetsCard_iff]
  constructor
  · intro h F hF
    obtain ⟨i, rfl⟩ := G.mem_targetFamily.mp hF
    rw [← popcount_targetRow G i]
    exact h i.val i.isLt
  · intro h i hi
    rw [popcount_targetRow G ⟨i, hi⟩]
    exact h _ (G.mem_targetFamily.mpr ⟨⟨i, hi⟩, rfl⟩)

@[fun_prop]
theorem computableInPolyTime_allTargetsCardBool (c : ℕ) :
    ComputableInPolyTime (allTargetsCardBool c) encGame encBool := by
  refine allWithInput (range.comp computableInPolyTime_numTargets) ?_
  exact unary_beq (computableInPolyTime_popcount.comp computableInPolyTime_targetRow) (const c)

/-- Bitvector equality test `w₁ = w₂` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitsEq :
    ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool :=
  decide_eq' (fst encBits encBits) (snd encBits encBits)

/-- First-occurrence indices of distinct target rows of `G`. -/
@[expose]
def distinctTargetIndices (G : GenReachGame) : List ℕ :=
  (List.range G.numTargets).filter fun i =>
    (List.range i).all fun j => !decide (targetRow G j = targetRow G i)

theorem mem_distinctTargetIndices_iff {G : GenReachGame} {i : ℕ} :
    i ∈ distinctTargetIndices G ↔
      i < G.numTargets ∧ ∀ j < i, targetRow G j ≠ targetRow G i := by
  simp [distinctTargetIndices]

theorem nodup_distinctTargetIndices (G : GenReachGame) : (distinctTargetIndices G).Nodup :=
  (List.nodup_range).filter _

/-- Mapping `distinctTargetIndices G` to `G.targetSet` gives a bijection onto `G.targetFamily`. -/
theorem distinctTargetIndices_length_eq_card (G : GenReachGame) :
    (distinctTargetIndices G).length = G.targetFamily.card := by
  classical
  have hsub : ∀ i ∈ distinctTargetIndices G, i < G.numTargets := fun i hi =>
    (mem_distinctTargetIndices_iff.mp hi).1
  let S : Finset (Fin G.numTargets) :=
    Finset.univ.filter fun i => i.val ∈ distinctTargetIndices G
  have hcardS : S.card = (distinctTargetIndices G).length := by
    have hbij : (distinctTargetIndices G).toFinset.card = S.card := by
      refine Finset.card_bij (fun a ha => ⟨a, hsub a (List.mem_toFinset.mp ha)⟩)
        (fun a ha => by simp [S, List.mem_toFinset.mp ha])
        (fun a₁ _ a₂ _ h => congrArg Fin.val h)
        (fun b hb => ⟨b.val, List.mem_toFinset.mpr (by simpa [S] using hb), rfl⟩)
    rw [← hbij, List.toFinset_card_of_nodup (nodup_distinctTargetIndices G)]
  rw [← hcardS]
  refine Finset.card_bij (fun i _ => G.targetSet i)
    (fun i _ => G.mem_targetFamily.mpr ⟨i, rfl⟩)
    (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    (fun F hF => ?_)
  · have h1 := (mem_distinctTargetIndices_iff.mp (by simpa [S] using hi₁)).2
    have h2 := (mem_distinctTargetIndices_iff.mp (by simpa [S] using hi₂)).2
    have hrow : targetRow G i₁.val = targetRow G i₂.val := (targetRow_eq_iff G i₁ i₂).mpr heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h2 i₁.val hlt hrow
    · exact h1 i₂.val hgt hrow.symm
  · obtain ⟨i₀, rfl⟩ := G.mem_targetFamily.mp hF
    have hex : ∃ k < G.numTargets, targetRow G k = targetRow G i₀.val :=
      ⟨i₀.val, i₀.isLt, rfl⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hmin : ∀ j < k, targetRow G j ≠ targetRow G i₀.val := fun j hj hEq =>
      Nat.find_min hex hj ⟨hj.trans hk.1, hEq⟩
    refine ⟨⟨k, hk.1⟩, ?_, (targetRow_eq_iff G ⟨k, hk.1⟩ i₀).mp hk.2⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_distinctTargetIndices_iff]
    exact ⟨hk.1, fun j hj heq => hmin j hj (heq.trans hk.2)⟩

/-- `distinctTargetIndices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_distinctTargetIndices :
    ComputableInPolyTime distinctTargetIndices encGame (encList encUnary) := by
  refine filterWithInput (range.comp computableInPolyTime_numTargets) ?_
  have hG : ComputableInPolyTime (fun p : GenReachGame × ℕ => p.1)
      (encPair encGame encUnary) encGame := fst encGame encUnary
  have hi : ComputableInPolyTime (fun p : GenReachGame × ℕ => p.2)
      (encPair encGame encUnary) encUnary := snd encGame encUnary
  refine allWithInput (range.comp hi) ?_
  have hqG : ComputableInPolyTime (fun q : (GenReachGame × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGame encUnary) encUnary) encGame :=
    hG.comp (fst (encPair encGame encUnary) encUnary)
  have hqi : ComputableInPolyTime (fun q : (GenReachGame × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGame encUnary) encUnary) encUnary :=
    hi.comp (fst (encPair encGame encUnary) encUnary)
  have hqj : ComputableInPolyTime (fun q : (GenReachGame × ℕ) × ℕ => q.2)
      (encPair (encPair encGame encUnary) encUnary) encUnary :=
    snd (encPair encGame encUnary) encUnary
  exact bool_not.comp (computableInPolyTime_bitsEq.comp
    ((computableInPolyTime_targetRow.comp (hqG.prod hqj)).prod
      (computableInPolyTime_targetRow.comp (hqG.prod hqi))))

/-- Distinct non-singleton target indices of `G`. -/
@[expose]
def nonSingletonIndices (G : GenReachGame) : List ℕ :=
  (distinctTargetIndices G).filter fun i => popcount (targetRow G i) != 1

theorem nonSingletonIndices_length_eq_card (G : GenReachGame) :
    (nonSingletonIndices G).length = G.nonSingletonTargets.card := by
  classical
  have hsub : ∀ i ∈ nonSingletonIndices G, i < G.numTargets := fun i hi =>
    (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp hi).1).1
  have hnd : (nonSingletonIndices G).Nodup := (nodup_distinctTargetIndices G).filter _
  let S : Finset (Fin G.numTargets) :=
    Finset.univ.filter fun i => i.val ∈ nonSingletonIndices G
  have hcardS : S.card = (nonSingletonIndices G).length := by
    have hbij : (nonSingletonIndices G).toFinset.card = S.card := by
      refine Finset.card_bij (fun a ha => ⟨a, hsub a (List.mem_toFinset.mp ha)⟩)
        (fun a ha => by simp [S, List.mem_toFinset.mp ha])
        (fun a₁ _ a₂ _ h => congrArg Fin.val h)
        (fun b hb => ⟨b.val, List.mem_toFinset.mpr (by simpa [S] using hb), rfl⟩)
    rw [← hbij, List.toFinset_card_of_nodup hnd]
  rw [← hcardS]
  refine Finset.card_bij (fun i _ => G.targetSet i)
    (fun i hi => ?_)
    (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    (fun F hF => ?_)
  · have hi' : i.val ∈ nonSingletonIndices G := by simpa [S] using hi
    have hmem := List.mem_filter.mp hi'
    rw [G.mem_nonSingletonTargets]
    refine ⟨G.mem_targetFamily.mpr ⟨i, rfl⟩, ?_⟩
    rw [← popcount_targetRow G i]
    simpa using hmem.2
  · have hi₁' : i₁.val ∈ nonSingletonIndices G := by simpa [S] using hi₁
    have hi₂' : i₂.val ∈ nonSingletonIndices G := by simpa [S] using hi₂
    have h1 := (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp hi₁').1).2
    have h2 := (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp hi₂').1).2
    have hrow : targetRow G i₁.val = targetRow G i₂.val := (targetRow_eq_iff G i₁ i₂).mpr heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h2 i₁.val hlt hrow
    · exact h1 i₂.val hgt hrow.symm
  · rw [G.mem_nonSingletonTargets] at hF
    obtain ⟨i₀, rfl⟩ := G.mem_targetFamily.mp hF.1
    have hex : ∃ k < G.numTargets, targetRow G k = targetRow G i₀.val :=
      ⟨i₀.val, i₀.isLt, rfl⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hmin : ∀ j < k, targetRow G j ≠ targetRow G i₀.val := fun j hj hEq =>
      Nat.find_min hex hj ⟨hj.trans hk.1, hEq⟩
    have hset : G.targetSet ⟨k, hk.1⟩ = G.targetSet i₀ :=
      (targetRow_eq_iff G ⟨k, hk.1⟩ i₀).mp hk.2
    refine ⟨⟨k, hk.1⟩, ?_, hset⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, nonSingletonIndices,
      List.mem_filter, mem_distinctTargetIndices_iff, bne_iff_ne]
    refine ⟨⟨hk.1, fun j hj heq => hmin j hj (heq.trans hk.2)⟩, ?_⟩
    rw [popcount_targetRow G ⟨k, hk.1⟩, hset]
    exact hF.2

/-- `nonSingletonIndices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nonSingletonIndices :
    ComputableInPolyTime nonSingletonIndices encGame (encList encUnary) := by
  refine filterWithInput computableInPolyTime_distinctTargetIndices ?_
  exact (bool_not.comp (unary_beq (computableInPolyTime_popcount.comp
    computableInPolyTime_targetRow) (const 1))).of_enc_eq fun _ => rfl

end PolyTimeGame

end Papers.arxiv_2509_14091
