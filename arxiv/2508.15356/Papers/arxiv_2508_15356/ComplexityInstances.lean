module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
public import Papers.arxiv_2508_15356.FloatingPoint
public import Papers.arxiv_2508_15356.PolySystemBall
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.Tactic

/-!
# Encodable Rational Stochastic Game and Floating-Point MDP Instances

This module defines concrete bit-string encodable instances for the decision, search, and promise
problems studied in Asadi, Brice, Chatterjee, and Thejaswini (`arXiv:2508.15356`):

* `BinRat`: nonnegative rational numbers `num / den` encoded in binary (`encBinRat`, `decBinRat`).
* `encFloatNum`, `decFloatNum`: binary-mantissa, binary-exponent encoding of `FloatNum`.
* `GameInstance` (`encGameInstance`, `decGameInstance`): finite multi-player stochastic graph game
  with rational transition probabilities, terminal payoffs, threshold vectors `lower`/`upper`, and
  approximation tolerance `eps`, together with `GameInstance.WellFormed`,
  `GameInstance.toStochasticGame`, and `GameInstance.hasRationalBitSize`.
* `constrainedNEProblem` (`Problem 1`, `main.tex:506-514`) and `approxConstrainedNEProblem`
  (`Problem 2`, `main.tex:517-525`).
* `MDPThresholdInstance` (`encMDPThreshold`, `decMDPThreshold`) and `approxMDPProblem`
  (`Result:Approximate_MDPs`, `main.tex:811-822`).
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoding length helpers -/

/-- The encoded length of any list member is at most the encoded length of the framed list. -/
theorem length_enc_le_encList_of_mem {α : Type*} (enc : α ↪ List Bool) {a : α} {l : List α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · exact (ih hxs).trans (by omega)

/-- The length of an encoded list is at most `∑ a ∈ l, (2 * (enc a).length + 1)`. -/
theorem length_encList_eq {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons, ih]

/-- If every entry of `l` has encoded length at most `B`, then `(encList enc l).length` is at most
`l.length * (2 * B + 1)`. -/
theorem length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool) {l : List α} {B : ℕ}
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have hx := hB x (List.mem_cons_self ..)
    have hxs := ih fun a ha => hB a (List.mem_cons_of_mem _ ha)
    omega

private theorem list_getD_mem {α : Type*} {l : List α} {i : ℕ} {d : α} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-! ### Nonnegative binary rationals `BinRat` -/

/-- A nonnegative rational number `num / den` with binary-encoded numerator and denominator. -/
@[ext]
structure BinRat where
  /-- Nonnegative integer numerator. -/
  num : ℕ
  /-- Positive integer denominator (for valid rationals). -/
  den : ℕ
  deriving DecidableEq, Repr

namespace BinRat

/-- The rational number `0 = 0 / 1`. -/
@[expose] def zero : BinRat := ⟨0, 1⟩

/-- The rational number `1 = 1 / 1`. -/
@[expose] def one : BinRat := ⟨1, 1⟩

/-- Real value `num / den` of a `BinRat`. -/
@[expose] noncomputable def val (q : BinRat) : ℝ := (q.num : ℝ) / (q.den : ℝ)

/-- Exact cross-multiplied `≤` test for valid `BinRat`s. -/
@[expose] def leBool (a b : BinRat) : Bool := decide (a.num * b.den ≤ b.num * a.den)

/-- Exact cross-multiplied `<` test for valid `BinRat`s. -/
@[expose] def ltBool (a b : BinRat) : Bool := decide (a.num * b.den < b.num * a.den)

/-- Exact cross-multiplied `=` test for valid `BinRat`s. -/
@[expose] def eqBool (a b : BinRat) : Bool := decide (a.num * b.den = b.num * a.den)

/-- Exact addition of `BinRat`s. -/
@[expose] def add (a b : BinRat) : BinRat := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

/-- Exact multiplication of `BinRat`s. -/
@[expose] def mul (a b : BinRat) : BinRat := ⟨a.num * b.num, a.den * b.den⟩

/-- Exact sum of a list of `BinRat`s. -/
@[expose] def sumList (l : List BinRat) : BinRat := l.foldl BinRat.add BinRat.zero

theorem val_nonneg (q : BinRat) : 0 ≤ q.val := by
  unfold val; positivity

theorem val_le_one {q : BinRat} (hden : 0 < q.den) (hle : q.num ≤ q.den) : q.val ≤ 1 := by
  unfold val
  have hpos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hden
  rw [div_le_one hpos]
  exact_mod_cast hle

theorem val_zero : zero.val = 0 := by simp [zero, val]

theorem val_one : one.val = 1 := by simp [one, val]

theorem val_eq_div (q : BinRat) : q.val = (q.num : ℝ) / (q.den : ℝ) := rfl

theorem val_mk (n d : ℕ) : (BinRat.mk n d).val = (n : ℝ) / (d : ℝ) := rfl

theorem zero_num : zero.num = 0 := rfl

theorem zero_den : zero.den = 1 := rfl

theorem one_num : one.num = 1 := rfl

theorem one_den : one.den = 1 := rfl

theorem leBool_eq_true_iff {a b : BinRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.leBool b = true ↔ a.val ≤ b.val := by
  unfold leBool val
  have ha' : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr hb
  rw [decide_eq_true_eq, div_le_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

theorem ltBool_eq_true_iff {a b : BinRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.ltBool b = true ↔ a.val < b.val := by
  unfold ltBool val
  have ha' : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr hb
  rw [decide_eq_true_eq, div_lt_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

theorem eqBool_eq_true_iff {a b : BinRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.eqBool b = true ↔ a.val = b.val := by
  unfold eqBool val
  have ha' : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr hb
  rw [decide_eq_true_eq, div_eq_div_iff ha'.ne' hb'.ne']
  exact_mod_cast Iff.rfl

theorem add_den_pos {a b : BinRat} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.add b).den :=
  Nat.mul_pos ha hb

theorem add_val {a b : BinRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.add b).val = a.val + b.val := by
  unfold add val
  have ha' : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast
  field_simp [ha', hb']

theorem mul_val (a b : BinRat) : (a.mul b).val = a.val * b.val := by
  unfold mul val
  push_cast
  ring

theorem sumList_spec (l : List BinRat) (hl : ∀ q ∈ l, 0 < q.den) :
    0 < (sumList l).den ∧ (sumList l).val = (l.map BinRat.val).sum := by
  suffices h : ∀ (acc : BinRat), 0 < acc.den →
      0 < (l.foldl BinRat.add acc).den ∧
      (l.foldl BinRat.add acc).val = acc.val + (l.map BinRat.val).sum by
    have h0 := h BinRat.zero Nat.one_pos
    simpa [sumList, val_zero] using h0
  induction l with
  | nil => intro acc hacc; exact ⟨hacc, by simp⟩
  | cons x xs ih =>
    intro acc hacc
    have hx : 0 < x.den := hl x (List.mem_cons_self ..)
    have hxs : ∀ q ∈ xs, 0 < q.den := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have h1 := ih hxs (acc.add x) (add_den_pos hacc hx)
    refine ⟨h1.1, ?_⟩
    rw [List.foldl_cons, h1.2, add_val hacc hx, List.map_cons, List.sum_cons, add_assoc]

end BinRat

/-- Binary encoding of `BinRat` as a framed pair `(num, den)` of binary naturals. -/
@[expose] def encBinRat : BinRat ↪ List Bool :=
  ⟨fun q => encPair encNat encNat (q.num, q.den), fun a b h => by
    have h' := (encPair encNat encNat).injective h
    exact BinRat.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- Polynomial-time decoder for `encBinRat`. -/
@[expose] def decBinRat : Decoder encBinRat :=
  Decoder.map (Decoder.pair Decoder.nat Decoder.nat)
    (fun p => ⟨p.1, p.2⟩) (fun q => (q.num, q.den)) (fun _ => rfl) (fun _ => rfl)

theorem length_encBinRat (q : BinRat) :
    (encBinRat q).length = 2 * q.num.size + 1 + q.den.size := by
  change (encPair encNat encNat (q.num, q.den)).length = _
  rw [length_encPair]
  simp [encNat_apply, Nat.size_eq_bits_len]

theorem num_lt_two_pow_encBinRat (q : BinRat) : q.num < 2 ^ (encBinRat q).length := by
  have h1 : q.num < 2 ^ q.num.size := Nat.lt_size_self q.num
  have h2 : q.num.size ≤ (encBinRat q).length := by rw [length_encBinRat]; omega
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) h2)

theorem den_lt_two_pow_encBinRat (q : BinRat) : q.den < 2 ^ (encBinRat q).length := by
  have h1 : q.den < 2 ^ q.den.size := Nat.lt_size_self q.den
  have h2 : q.den.size ≤ (encBinRat q).length := by rw [length_encBinRat]; omega
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) h2)

@[fun_prop]
theorem computableInPolyTime_binRat_num {α : Type} {enc : α ↪ List Bool} {f : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).num) enc encNat := by
  have hpair : ComputableInPolyTime (fun q : BinRat => (q.num, q.den))
      encBinRat (encPair encNat encNat) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encNat encNat).comp (hpair.comp hf)

@[fun_prop]
theorem computableInPolyTime_binRat_den {α : Type} {enc : α ↪ List Bool} {f : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).den) enc encNat := by
  have hpair : ComputableInPolyTime (fun q : BinRat => (q.num, q.den))
      encBinRat (encPair encNat encNat) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encNat encNat).comp (hpair.comp hf)

@[fun_prop]
theorem computableInPolyTime_binRat_mk {α : Type} {enc : α ↪ List Bool} {num den : α → ℕ}
    (hnum : ComputableInPolyTime num enc encNat) (hden : ComputableInPolyTime den enc encNat) :
    ComputableInPolyTime (fun a => BinRat.mk (num a) (den a)) enc encBinRat := by
  have hmk : ComputableInPolyTime (fun p : ℕ × ℕ => BinRat.mk p.1 p.2)
      (encPair encNat encNat) encBinRat := ComputableInPolyTime.of_eq fun _ => rfl
  exact hmk.comp (hnum.prod hden)

@[fun_prop]
theorem computableInPolyTime_binRat_leBool {α : Type} {enc : α ↪ List Bool} {f g : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) (hg : ComputableInPolyTime g enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).leBool (g a)) enc encBool := by
  unfold BinRat.leBool; fun_prop

@[fun_prop]
theorem computableInPolyTime_binRat_ltBool {α : Type} {enc : α ↪ List Bool} {f g : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) (hg : ComputableInPolyTime g enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).ltBool (g a)) enc encBool := by
  unfold BinRat.ltBool; fun_prop

@[fun_prop]
theorem computableInPolyTime_binRat_eqBool {α : Type} {enc : α ↪ List Bool} {f g : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) (hg : ComputableInPolyTime g enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).eqBool (g a)) enc encBool := by
  unfold BinRat.eqBool; fun_prop

@[fun_prop]
theorem computableInPolyTime_binRat_add {α : Type} {enc : α ↪ List Bool} {f g : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) (hg : ComputableInPolyTime g enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).add (g a)) enc encBinRat := by
  unfold BinRat.add; fun_prop

@[fun_prop]
theorem computableInPolyTime_binRat_mul {α : Type} {enc : α ↪ List Bool} {f g : α → BinRat}
    (hf : ComputableInPolyTime f enc encBinRat) (hg : ComputableInPolyTime g enc encBinRat) :
    ComputableInPolyTime (fun a => (f a).mul (g a)) enc encBinRat := by
  unfold BinRat.mul; fun_prop

/-! ### Binary floating-point encoding `encFloatNum` -/

/-- Encoding of `FloatNum` as `(mantissa, exp)` with binary natural mantissa and signed binary
integer exponent. -/
@[expose] def encFloatNum : FloatNum ↪ List Bool :=
  ⟨fun x => encPair encNat encIntBin (x.mantissa, x.exp), fun a b h => by
    have h' := (encPair encNat encIntBin).injective h
    exact FloatNum.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- Polynomial-time decoder for `encFloatNum`. -/
@[expose] def decFloatNum : Decoder encFloatNum :=
  Decoder.map (Decoder.pair Decoder.nat Decoder.intBin)
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.mantissa, x.exp)) (fun _ => rfl) (fun _ => rfl)

theorem length_encFloatNum (x : FloatNum) :
    (encFloatNum x).length = 2 * x.mantissa.size + x.exp.natAbs.size + 2 := by
  change (encPair encNat encIntBin (x.mantissa, x.exp)).length = _
  rw [length_encPair, length_encIntBin]
  simp only [encNat_apply, Nat.size_eq_bits_len]
  omega

@[fun_prop]
theorem computableInPolyTime_floatNum_mantissa {α : Type} {enc : α ↪ List Bool} {f : α → FloatNum}
    (hf : ComputableInPolyTime f enc encFloatNum) :
    ComputableInPolyTime (fun a => (f a).mantissa) enc encNat := by
  have hpair : ComputableInPolyTime (fun x : FloatNum => (x.mantissa, x.exp))
      encFloatNum (encPair encNat encIntBin) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encNat encIntBin).comp (hpair.comp hf)

@[fun_prop]
theorem computableInPolyTime_floatNum_exp {α : Type} {enc : α ↪ List Bool} {f : α → FloatNum}
    (hf : ComputableInPolyTime f enc encFloatNum) :
    ComputableInPolyTime (fun a => (f a).exp) enc encIntBin := by
  have hpair : ComputableInPolyTime (fun x : FloatNum => (x.mantissa, x.exp))
      encFloatNum (encPair encNat encIntBin) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encNat encIntBin).comp (hpair.comp hf)

@[fun_prop]
theorem computableInPolyTime_floatNum_mk {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {e : α → ℤ} (hm : ComputableInPolyTime m enc encNat)
    (he : ComputableInPolyTime e enc encIntBin) :
    ComputableInPolyTime (fun a => FloatNum.mk (m a) (e a)) enc encFloatNum := by
  have hmk : ComputableInPolyTime (fun p : ℕ × ℤ => FloatNum.mk p.1 p.2)
      (encPair encNat encIntBin) encFloatNum := ComputableInPolyTime.of_eq fun _ => rfl
  exact hmk.comp (hm.prod he)

/-! ### Encodable rational stochastic game instances (`GameInstance`) -/

/-- Concrete bit-string encodable instance of a finite multi-player stochastic graph game with
rational transition probabilities, terminal payoffs, threshold vectors `lower`/`upper`, and
approximation parameter `eps`. Vertex and player indices are in `0 .. numVertices - 1` and
`0 .. numPlayers - 1`. -/
@[ext]
structure GameInstance where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Number of players `|Π|`. -/
  numPlayers : ℕ
  /-- Initial vertex index `v₀ < numVertices`. -/
  init : ℕ
  /-- Vertex ownership list: `none` for stochastic vertices, `some p` for player `p`. -/
  owners : List (Option ℕ)
  /-- Adjacency lists `edges[v]`; terminal vertices have empty list `[]`. -/
  edges : List (List ℕ)
  /-- Stochastic transition matrix `probs[v][w]` (used on stochastic nonterminal vertices). -/
  probs : List (List BinRat)
  /-- Terminal payoff table `payoffs[v][p] ∈ [0, 1]`. -/
  payoffs : List (List BinRat)
  /-- Lower payoff constraints `x_p ∈ [0, 1]`. -/
  lower : List BinRat
  /-- Upper payoff constraints `y_p ∈ [0, 1]`. -/
  upper : List BinRat
  /-- Approximation tolerance `ε > 0`. -/
  eps : BinRat
  deriving DecidableEq

/-- Balanced depth-4 tuple representation of `GameInstance` for modular encoding and `fun_prop`. -/
private abbrev GameInstanceTuple :=
  (((ℕ × ℕ) × (ℕ × List (Option ℕ))) × (List (List ℕ) × List (List BinRat))) ×
  ((List (List BinRat) × List BinRat) × (List BinRat × BinRat))

private def GameInstance.toTuple (g : GameInstance) : GameInstanceTuple :=
  ((((g.numVertices, g.numPlayers), (g.init, g.owners)), (g.edges, g.probs)),
    ((g.payoffs, g.lower), (g.upper, g.eps)))

private def GameInstance.ofTuple (t : GameInstanceTuple) : GameInstance :=
  ⟨t.1.1.1.1, t.1.1.1.2, t.1.1.2.1, t.1.1.2.2, t.1.2.1, t.1.2.2,
    t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2⟩

private abbrev encGameInstanceTuple : GameInstanceTuple ↪ List Bool :=
  encPair
    (encPair
      (encPair (encPair encUnary encUnary) (encPair encUnary (encList (encOption encUnary))))
      (encPair (encList (encList encUnary)) (encList (encList encBinRat))))
    (encPair
      (encPair (encList (encList encBinRat)) (encList encBinRat))
      (encPair (encList encBinRat) encBinRat))

/-- Bit-string encoding of `GameInstance` (unary vertex/player indices, binary rationals). -/
def encGameInstance : GameInstance ↪ List Bool :=
  ⟨fun g => encGameInstanceTuple g.toTuple, fun a b h => by
    have h' := encGameInstanceTuple.injective h
    exact congrArg GameInstance.ofTuple h'⟩

/-- Polynomial-time decoder for `encGameInstance`. -/
def decGameInstance : Decoder encGameInstance :=
  Decoder.map
    (Decoder.pair
      (Decoder.pair
        (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
          (Decoder.pair Decoder.unary (Decoder.list (Decoder.option Decoder.unary))))
        (Decoder.pair (Decoder.list (Decoder.list Decoder.unary))
          (Decoder.list (Decoder.list decBinRat))))
      (Decoder.pair
        (Decoder.pair (Decoder.list (Decoder.list decBinRat)) (Decoder.list decBinRat))
        (Decoder.pair (Decoder.list decBinRat) decBinRat)))
    GameInstance.ofTuple GameInstance.toTuple (fun _ => rfl) (fun _ => rfl)

private theorem computableInPolyTime_gameInstance_toTuple :
    ComputableInPolyTime GameInstance.toTuple encGameInstance encGameInstanceTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_gameInstance_ofTuple :
    ComputableInPolyTime GameInstance.ofTuple encGameInstanceTuple encGameInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_game_numVertices {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).numVertices) enc encUnary := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.numVertices)
      encGameInstance encUnary :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        computableInPolyTime_gameInstance_toTuple))))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_numPlayers {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).numPlayers) enc encUnary := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.numPlayers)
      encGameInstance encUnary :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        computableInPolyTime_gameInstance_toTuple))))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_init {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).init) enc encUnary := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.init)
      encGameInstance encUnary :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        computableInPolyTime_gameInstance_toTuple))))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_owners {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).owners) enc (encList (encOption encUnary)) := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.owners)
      encGameInstance (encList (encOption encUnary)) :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        computableInPolyTime_gameInstance_toTuple))))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_edges {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).edges) enc (encList (encList encUnary)) := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.edges)
      encGameInstance (encList (encList encUnary)) :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_gameInstance_toTuple)))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_probs {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).probs) enc (encList (encList encBinRat)) := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.probs)
      encGameInstance (encList (encList encBinRat)) :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_gameInstance_toTuple)))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_payoffs {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).payoffs) enc (encList (encList encBinRat)) := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.payoffs)
      encGameInstance (encList (encList encBinRat)) :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_gameInstance_toTuple)))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_lower {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).lower) enc (encList encBinRat) := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.lower)
      encGameInstance (encList encBinRat) :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_gameInstance_toTuple)))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_upper {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).upper) enc (encList encBinRat) := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.upper)
      encGameInstance (encList encBinRat) :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_gameInstance_toTuple)))
  exact h.comp hf

@[fun_prop]
theorem computableInPolyTime_game_eps {α : Type} {enc : α ↪ List Bool}
    {f : α → GameInstance} (hf : ComputableInPolyTime f enc encGameInstance) :
    ComputableInPolyTime (fun a => (f a).eps) enc encBinRat := by
  have h : ComputableInPolyTime (fun g : GameInstance => g.eps)
      encGameInstance encBinRat :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_gameInstance_toTuple)))
  exact h.comp hf

theorem computableInPolyTime_game_mk {α : Type} {enc : α ↪ List Bool}
    {nV nP init : α → ℕ} {owners : α → List (Option ℕ)} {edges : α → List (List ℕ)}
    {probs payoffs : α → List (List BinRat)} {lower upper : α → List BinRat}
    {eps : α → BinRat}
    (hV : ComputableInPolyTime nV enc encUnary)
    (hP : ComputableInPolyTime nP enc encUnary)
    (hi : ComputableInPolyTime init enc encUnary)
    (ho : ComputableInPolyTime owners enc (encList (encOption encUnary)))
    (he : ComputableInPolyTime edges enc (encList (encList encUnary)))
    (hpr : ComputableInPolyTime probs enc (encList (encList encBinRat)))
    (hpa : ComputableInPolyTime payoffs enc (encList (encList encBinRat)))
    (hlo : ComputableInPolyTime lower enc (encList encBinRat))
    (hup : ComputableInPolyTime upper enc (encList encBinRat))
    (hep : ComputableInPolyTime eps enc encBinRat) :
    ComputableInPolyTime (fun a => GameInstance.mk (nV a) (nP a) (init a) (owners a)
      (edges a) (probs a) (payoffs a) (lower a) (upper a) (eps a)) enc encGameInstance := by
  have hL : ComputableInPolyTime
      (fun a => (((nV a, nP a), (init a, owners a)), (edges a, probs a))) enc
      (encPair (encPair (encPair encUnary encUnary)
          (encPair encUnary (encList (encOption encUnary))))
        (encPair (encList (encList encUnary)) (encList (encList encBinRat)))) :=
    ((hV.prod hP).prod (hi.prod ho)).prod (he.prod hpr)
  have hR : ComputableInPolyTime
      (fun a => ((payoffs a, lower a), (upper a, eps a))) enc
      (encPair (encPair (encList (encList encBinRat)) (encList encBinRat))
        (encPair (encList encBinRat) encBinRat)) :=
    (hpa.prod hlo).prod (hup.prod hep)
  exact (hL.prod hR).of_enc_eq fun _ => rfl

/-- Structural well-formedness of a `GameInstance`. -/
structure GameInstance.WellFormed (g : GameInstance) : Prop where
  /-- At least one vertex. -/
  numVertices_pos : 0 < g.numVertices
  /-- At least one player. -/
  numPlayers_pos : 0 < g.numPlayers
  /-- Valid initial vertex. -/
  init_lt : g.init < g.numVertices
  /-- Ownership list has length `numVertices`. -/
  owners_len : g.owners.length = g.numVertices
  /-- Every player owner is `< numPlayers`. -/
  owners_lt : ∀ o ∈ g.owners, ∀ p, o = some p → p < g.numPlayers
  /-- Edge list has length `numVertices`. -/
  edges_len : g.edges.length = g.numVertices
  /-- Every edge target is `< numVertices`. -/
  edges_lt : ∀ r ∈ g.edges, ∀ w ∈ r, w < g.numVertices
  /-- Probability matrix has `numVertices` rows. -/
  probs_len : g.probs.length = g.numVertices
  /-- Every probability row has length `numVertices`. -/
  probs_row_len : ∀ r ∈ g.probs, r.length = g.numVertices
  /-- Every probability denominator is positive. -/
  probs_den_pos : ∀ r ∈ g.probs, ∀ q ∈ r, 0 < q.den
  /-- On stochastic nonterminal vertices, non-edges have zero probability. -/
  probs_support : ∀ v : Fin g.numVertices, g.owners.getD v.1 none = none →
    g.edges.getD v.1 [] ≠ [] → ∀ w : Fin g.numVertices, w.1 ∉ g.edges.getD v.1 [] →
      ((g.probs.getD v.1 []).getD w.1 BinRat.zero).num = 0
  /-- On stochastic nonterminal vertices, outgoing probabilities sum to `1`. -/
  probs_sum_one : ∀ v : Fin g.numVertices, g.owners.getD v.1 none = none →
    g.edges.getD v.1 [] ≠ [] →
      ∑ w : Fin g.numVertices, ((g.probs.getD v.1 []).getD w.1 BinRat.zero).val = 1
  /-- Payoff table has `numVertices` rows. -/
  payoffs_len : g.payoffs.length = g.numVertices
  /-- Every payoff row has length `numPlayers`. -/
  payoffs_row_len : ∀ r ∈ g.payoffs, r.length = g.numPlayers
  /-- Every payoff rational lies in `[0, 1]` with positive denominator. -/
  payoffs_valid : ∀ r ∈ g.payoffs, ∀ q ∈ r, 0 < q.den ∧ q.num ≤ q.den
  /-- Nonterminal vertices have zero payoff. -/
  payoffs_nonterm : ∀ v : Fin g.numVertices, g.edges.getD v.1 [] ≠ [] →
    ∀ p : Fin g.numPlayers, ((g.payoffs.getD v.1 []).getD p.1 BinRat.zero).num = 0
  /-- Lower-bound vector has length `numPlayers`. -/
  lower_len : g.lower.length = g.numPlayers
  /-- Upper-bound vector has length `numPlayers`. -/
  upper_len : g.upper.length = g.numPlayers
  /-- Every lower bound lies in `[0, 1]` with positive denominator. -/
  lower_valid : ∀ q ∈ g.lower, 0 < q.den ∧ q.num ≤ q.den
  /-- Every upper bound lies in `[0, 1]` with positive denominator. -/
  upper_valid : ∀ q ∈ g.upper, 0 < q.den ∧ q.num ≤ q.den
  /-- Approximation denominator is positive. -/
  eps_den_pos : 0 < g.eps.den

namespace GameInstance

/-- Helper converting a list row `g.edges.getD v.1 []` to a `Finset (Fin g.numVertices)`. -/
@[expose] def edgeFinset (g : GameInstance) (v : Fin g.numVertices) : Finset (Fin g.numVertices) :=
  Finset.univ.filter fun w => w.1 ∈ g.edges.getD v.1 []

theorem mem_edgeFinset (g : GameInstance) (v w : Fin g.numVertices) :
    w ∈ g.edgeFinset v ↔ w.1 ∈ g.edges.getD v.1 [] := by
  simp [edgeFinset]

theorem edgeFinset_nonempty_iff {g : GameInstance} (hg : g.WellFormed) (v : Fin g.numVertices) :
    (g.edgeFinset v).Nonempty ↔ g.edges.getD v.1 [] ≠ [] := by
  constructor
  · rintro ⟨w, hw⟩ hnil
    rw [mem_edgeFinset, hnil] at hw
    exact List.not_mem_nil hw
  · intro hne
    have hv : v.1 < g.edges.length := by rw [hg.edges_len]; exact v.2
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    have hrow : g.edges.getD v.1 [] ∈ g.edges := list_getD_mem hv
    exact ⟨⟨w, hg.edges_lt _ hrow w hw⟩, (mem_edgeFinset g v _).mpr hw⟩

/-- The finite `StochasticGame` denoted by a well-formed `GameInstance`. -/
noncomputable def toStochasticGame (g : GameInstance) (hg : g.WellFormed) :
    StochasticGame (Fin g.numVertices) (Fin g.numPlayers) where
  edges v := g.edgeFinset v
  owner v :=
    match g.owners.getD v.1 none with
    | none => none
    | some p =>
      if hp : p < g.numPlayers then some ⟨p, hp⟩ else none
  prob v w :=
    if g.owners.getD v.1 none = none ∧ g.edges.getD v.1 [] ≠ [] then
      ((g.probs.getD v.1 []).getD w.1 BinRat.zero).val
    else 0
  prob_nonneg v w := by
    split_ifs
    · exact BinRat.val_nonneg _
    · exact le_rfl
  prob_eq_zero_of_not_mem v w hw := by
    split_ifs with h
    · have hw' : w.1 ∉ g.edges.getD v.1 [] := fun hm => hw ((mem_edgeFinset g v w).mpr hm)
      have h0 := hg.probs_support v h.1 h.2 w hw'
      rw [BinRat.val, h0, Nat.cast_zero, zero_div]
    · rfl
  prob_sum_eq_one v ho hne := by
    have hne' : g.edges.getD v.1 [] ≠ [] := (edgeFinset_nonempty_iff hg v).mp hne
    have ho' : g.owners.getD v.1 none = none := by
      cases h : g.owners.getD v.1 none with
      | none => rfl
      | some p =>
        have hv : v.1 < g.owners.length := by rw [hg.owners_len]; exact v.2
        have hmem : some p ∈ g.owners := by rw [← h]; exact list_getD_mem hv
        have hp : p < g.numPlayers := hg.owners_lt _ hmem p rfl
        exfalso
        have ho2 : (match g.owners.getD v.1 none with
            | none => none
            | some p => if hp : p < g.numPlayers then some (⟨p, hp⟩ : Fin g.numPlayers) else none)
            = none := ho
        rw [h] at ho2
        simp [hp] at ho2
    simp only [ho', hne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hsub : ∑ w ∈ g.edgeFinset v, ((g.probs.getD v.1 []).getD w.1 BinRat.zero).val =
        ∑ w : Fin g.numVertices, ((g.probs.getD v.1 []).getD w.1 BinRat.zero).val := by
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have hw' : w.1 ∉ g.edges.getD v.1 [] := fun hm => hw ((mem_edgeFinset g v w).mpr hm)
      rw [BinRat.val, hg.probs_support v ho' hne' w hw', Nat.cast_zero, zero_div]
    rw [hsub, hg.probs_sum_one v ho' hne']
  payoff v p := ((g.payoffs.getD v.1 []).getD p.1 BinRat.zero).val
  payoff_nonneg v p := BinRat.val_nonneg _
  payoff_le_one v p := by
    have hv : v.1 < g.payoffs.length := by rw [hg.payoffs_len]; exact v.2
    have hrow : g.payoffs.getD v.1 [] ∈ g.payoffs := list_getD_mem hv
    have hp : p.1 < (g.payoffs.getD v.1 []).length := by rw [hg.payoffs_row_len _ hrow]; exact p.2
    have hmem : (g.payoffs.getD v.1 []).getD p.1 BinRat.zero ∈ g.payoffs.getD v.1 [] :=
      list_getD_mem hp
    have hval := hg.payoffs_valid _ hrow _ hmem
    exact BinRat.val_le_one hval.1 hval.2
  payoff_eq_zero_of_nonterminal v p hne := by
    have hne' : g.edges.getD v.1 [] ≠ [] := (edgeFinset_nonempty_iff hg v).mp hne
    rw [BinRat.val, hg.payoffs_nonterm v hne' p, Nat.cast_zero, zero_div]
  init := ⟨g.init, hg.init_lt⟩

/-- Lower payoff constraint vector `x : Fin g.numPlayers → ℝ`. -/
noncomputable def lowerVec (g : GameInstance) (_hg : g.WellFormed) : Fin g.numPlayers → ℝ :=
  fun p => (g.lower.getD p.1 BinRat.zero).val

/-- Upper payoff constraint vector `y : Fin g.numPlayers → ℝ`. -/
noncomputable def upperVec (g : GameInstance) (_hg : g.WellFormed) : Fin g.numPlayers → ℝ :=
  fun p => (g.upper.getD p.1 BinRat.one).val

theorem lowerVec_apply (g : GameInstance) (hg : g.WellFormed) (p : Fin g.numPlayers) :
    g.lowerVec hg p = (g.lower.getD p.1 BinRat.zero).val := by
  unfold lowerVec; rfl

theorem upperVec_apply (g : GameInstance) (hg : g.WellFormed) (p : Fin g.numPlayers) :
    g.upperVec hg p = (g.upper.getD p.1 BinRat.one).val := by
  unfold upperVec; rfl

theorem toStochasticGame_edges (g : GameInstance) (hg : g.WellFormed) (v : Fin g.numVertices) :
    (g.toStochasticGame hg).edges v = g.edgeFinset v := by
  unfold toStochasticGame; rfl

theorem toStochasticGame_init (g : GameInstance) (hg : g.WellFormed) :
    (g.toStochasticGame hg).init = ⟨g.init, hg.init_lt⟩ := by
  unfold toStochasticGame; rfl

theorem toStochasticGame_payoff (g : GameInstance) (hg : g.WellFormed) (v : Fin g.numVertices)
    (p : Fin g.numPlayers) :
    (g.toStochasticGame hg).payoff v p = ((g.payoffs.getD v.1 []).getD p.1 BinRat.zero).val := by
  unfold toStochasticGame; rfl

theorem toStochasticGame_prob (g : GameInstance) (hg : g.WellFormed) (v w : Fin g.numVertices) :
    (g.toStochasticGame hg).prob v w =
      if g.owners.getD v.1 none = none ∧ g.edges.getD v.1 [] ≠ [] then
        ((g.probs.getD v.1 []).getD w.1 BinRat.zero).val
      else 0 := by
  unfold toStochasticGame; rfl

theorem game_numVertices_le_encLen (g : GameInstance) :
    g.numVertices ≤ (encGameInstance g).length := by
  change g.numVertices ≤ (encGameInstanceTuple g.toTuple).length
  have h1 : (encUnary g.numVertices).length ≤ (encGameInstanceTuple g.toTuple).length := by
    simp only [encGameInstanceTuple, toTuple, length_encPair]; omega
  rw [encUnary_apply, List.length_replicate] at h1
  exact h1

theorem game_numPlayers_le_encLen (g : GameInstance) :
    g.numPlayers ≤ (encGameInstance g).length := by
  change g.numPlayers ≤ (encGameInstanceTuple g.toTuple).length
  have h1 : (encUnary g.numPlayers).length ≤ (encGameInstanceTuple g.toTuple).length := by
    simp only [encGameInstanceTuple, toTuple, length_encPair]; omega
  rw [encUnary_apply, List.length_replicate] at h1
  exact h1

theorem game_eps_den_size_le_encLen (g : GameInstance) :
    g.eps.den.size ≤ (encGameInstance g).length := by
  change g.eps.den.size ≤ (encGameInstanceTuple g.toTuple).length
  have h1 : (encBinRat g.eps).length ≤ (encGameInstanceTuple g.toTuple).length := by
    simp only [encGameInstanceTuple, toTuple, length_encPair]; omega
  rw [length_encBinRat] at h1; omega

theorem toStochasticGame_owner_none_iff (g : GameInstance) (hg : g.WellFormed)
    (v : Fin g.numVertices) :
    (g.toStochasticGame hg).owner v = none ↔ g.owners.getD v.1 none = none := by
  dsimp only [toStochasticGame]
  cases h : g.owners.getD v.1 none with
  | none => simp
  | some p =>
    have hv : v.1 < g.owners.length := by rw [hg.owners_len]; exact v.2
    have hmem : some p ∈ g.owners := by rw [← h]; exact list_getD_mem hv
    have hp : p < g.numPlayers := hg.owners_lt _ hmem p rfl
    simp [hp]

theorem toStochasticGame_owner_some_iff (g : GameInstance) (hg : g.WellFormed)
    (v : Fin g.numVertices) (p : Fin g.numPlayers) :
    (g.toStochasticGame hg).owner v = some p ↔ g.owners.getD v.1 none = some p.1 := by
  dsimp only [toStochasticGame]
  cases h : g.owners.getD v.1 none with
  | none => simp
  | some q =>
    have hv : v.1 < g.owners.length := by rw [hg.owners_len]; exact v.2
    have hmem : some q ∈ g.owners := by rw [← h]; exact list_getD_mem hv
    have hq : q < g.numPlayers := hg.owners_lt _ hmem q rfl
    simp [hq, Fin.ext_iff]

/-- Every probability, payoff, and constraint rational of a well-formed `GameInstance` has
bit-size bounded by the total bit-length `(encGameInstance g).length`. -/
theorem hasRationalBitSize (g : GameInstance) (hg : g.WellFormed) :
    HasRationalBitSize (g.toStochasticGame hg) (g.lowerVec hg) (g.upperVec hg)
      (encGameInstance g).length := by
  set τ := (encGameInstance g).length
  have hlen_eps : (encBinRat g.eps).length ≤ τ := by
    change (encBinRat g.eps).length ≤ (encGameInstanceTuple g.toTuple).length
    simp only [encGameInstanceTuple, toTuple, length_encPair]
    omega
  have hτ1 : 1 ≤ τ := by
    have := length_encBinRat g.eps
    omega
  have hlen_probs : (encList (encList encBinRat) g.probs).length ≤ τ := by
    change _ ≤ (encGameInstanceTuple g.toTuple).length
    simp only [encGameInstanceTuple, toTuple, length_encPair]
    omega
  have hlen_payoffs : (encList (encList encBinRat) g.payoffs).length ≤ τ := by
    change _ ≤ (encGameInstanceTuple g.toTuple).length
    simp only [encGameInstanceTuple, toTuple, length_encPair]
    omega
  have hlen_lower : (encList encBinRat g.lower).length ≤ τ := by
    change _ ≤ (encGameInstanceTuple g.toTuple).length
    simp only [encGameInstanceTuple, toTuple, length_encPair]
    omega
  have hlen_upper : (encList encBinRat g.upper).length ≤ τ := by
    change _ ≤ (encGameInstanceTuple g.toTuple).length
    simp only [encGameInstanceTuple, toTuple, length_encPair]
    omega
  have hrat_of : ∀ (q : BinRat), (encBinRat q).length ≤ τ → 0 < q.den →
      ∃ r : ℚ, (r : ℝ) = q.val ∧ r.num.natAbs ≤ 2 ^ τ ∧ r.den ≤ 2 ^ τ := by
    intro q hlen hd
    let d := Nat.gcd q.num q.den
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hd
    have hden_pos : 0 < q.den / d :=
      Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hd_pos
    let r : ℚ := ⟨((q.num / d : ℕ) : ℤ), q.den / d, by omega,
      by rw [Int.natAbs_natCast]; exact Nat.coprime_div_gcd_div_gcd hd_pos⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [Rat.cast_def]
      change ((q.num / d : ℕ) : ℝ) / ((q.den / d : ℕ) : ℝ) = (q.num : ℝ) / (q.den : ℝ)
      have hnum_eq : ((q.num / d : ℕ) : ℝ) * (d : ℝ) = (q.num : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q.num q.den)
      have hden_eq : ((q.den / d : ℕ) : ℝ) * (d : ℝ) = (q.den : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right q.num q.den)
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hdenR : (q.den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hdenR' : ((q.den / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      rw [div_eq_div_iff hdenR' hdenR]
      calc ((q.num / d : ℕ) : ℝ) * (q.den : ℝ)
          = ((q.num / d : ℕ) : ℝ) * (((q.den / d : ℕ) : ℝ) * (d : ℝ)) := by rw [hden_eq]
        _ = (((q.num / d : ℕ) : ℝ) * (d : ℝ)) * ((q.den / d : ℕ) : ℝ) := by ring
        _ = (q.num : ℝ) * ((q.den / d : ℕ) : ℝ) := by rw [hnum_eq]
    · have h1 : r.num.natAbs ≤ q.num := by
        change ((q.num / d : ℕ) : ℤ).natAbs ≤ q.num
        rw [Int.natAbs_natCast]
        exact Nat.div_le_self _ _
      exact (h1.trans (num_lt_two_pow_encBinRat q).le).trans
        (Nat.pow_le_pow_right (by omega) hlen)
    · have h2 : r.den ≤ q.den := Nat.div_le_self _ _
      exact (h2.trans (den_lt_two_pow_encBinRat q).le).trans
        (Nat.pow_le_pow_right (by omega) hlen)
  refine ⟨hτ1, fun v ho hne w _ => ?_, fun v _ p => ?_, fun p => ?_⟩
  · have ho' : g.owners.getD v.1 none = none := (toStochasticGame_owner_none_iff g hg v).mp ho
    have hne' : g.edges.getD v.1 [] ≠ [] := (edgeFinset_nonempty_iff hg v).mp hne
    have hprob : (g.toStochasticGame hg).prob v w =
        ((g.probs.getD v.1 []).getD w.1 BinRat.zero).val := by
      unfold toStochasticGame
      simp only [ho', hne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [hprob]
    have hv : v.1 < g.probs.length := by rw [hg.probs_len]; exact v.2
    have hrow : g.probs.getD v.1 [] ∈ g.probs := list_getD_mem hv
    have hw : w.1 < (g.probs.getD v.1 []).length := by rw [hg.probs_row_len _ hrow]; exact w.2
    set q := (g.probs.getD v.1 []).getD w.1 BinRat.zero
    have hqmem : q ∈ g.probs.getD v.1 [] := list_getD_mem hw
    have hqlen : (encBinRat q).length ≤ τ :=
      (length_enc_le_encList_of_mem encBinRat hqmem).trans
        ((length_enc_le_encList_of_mem (encList encBinRat) hrow).trans hlen_probs)
    exact hrat_of q hqlen (hg.probs_den_pos _ hrow _ hqmem)
  · rw [toStochasticGame_payoff]
    have hv : v.1 < g.payoffs.length := by rw [hg.payoffs_len]; exact v.2
    have hrow : g.payoffs.getD v.1 [] ∈ g.payoffs := list_getD_mem hv
    have hp : p.1 < (g.payoffs.getD v.1 []).length := by rw [hg.payoffs_row_len _ hrow]; exact p.2
    set q := (g.payoffs.getD v.1 []).getD p.1 BinRat.zero
    have hqmem : q ∈ g.payoffs.getD v.1 [] := list_getD_mem hp
    have hqlen : (encBinRat q).length ≤ τ :=
      (length_enc_le_encList_of_mem encBinRat hqmem).trans
        ((length_enc_le_encList_of_mem (encList encBinRat) hrow).trans hlen_payoffs)
    exact hrat_of q hqlen (hg.payoffs_valid _ hrow _ hqmem).1
  · constructor
    · have hp : p.1 < g.lower.length := by rw [hg.lower_len]; exact p.2
      set q := g.lower.getD p.1 BinRat.zero
      have hqmem : q ∈ g.lower := list_getD_mem hp
      have hqlen : (encBinRat q).length ≤ τ :=
        (length_enc_le_encList_of_mem encBinRat hqmem).trans hlen_lower
      exact hrat_of q hqlen (hg.lower_valid _ hqmem).1
    · have hp : p.1 < g.upper.length := by rw [hg.upper_len]; exact p.2
      set q := g.upper.getD p.1 BinRat.one
      have hqmem : q ∈ g.upper := list_getD_mem hp
      have hqlen : (encBinRat q).length ≤ τ :=
        (length_enc_le_encList_of_mem encBinRat hqmem).trans hlen_upper
      exact hrat_of q hqlen (hg.upper_valid _ hqmem).1

theorem numVertices_le_encLength (g : GameInstance) :
    g.numVertices ≤ (encGameInstance g).length := by
  change g.numVertices ≤ (encGameInstanceTuple g.toTuple).length
  simp only [encGameInstanceTuple, toTuple, length_encPair, encUnary_apply, List.length_replicate]
  omega

theorem numPlayers_le_encLength (g : GameInstance) :
    g.numPlayers ≤ (encGameInstance g).length := by
  change g.numPlayers ≤ (encGameInstanceTuple g.toTuple).length
  simp only [encGameInstanceTuple, toTuple, length_encPair, encUnary_apply, List.length_replicate]
  omega

end GameInstance

/-- **Problem 1 (`prob:CENE`, `main.tex:506-514`)**: Exact constrained stationary Nash equilibrium
existence in multi-player stochastic graph games. -/
@[expose] def constrainedNEProblem : Set GameInstance :=
  {g | ∃ hg : g.WellFormed, ∃ σ,
    (g.toStochasticGame hg).IsConstrainedNashEquilibrium (g.lowerVec hg) (g.upperVec hg) σ}

/-- **Problem 2 (`prob:approx-CENE`, `main.tex:517-525`)**: The `ε`-constrained stationary Nash
equilibrium promise problem. Yes-instances admit an exact constrained stationary NE; no-instances
admit no `ε`-constrained stationary NE. -/
@[expose] def approxConstrainedNEProblem : PromiseProblem GameInstance where
  yes := {g | ∃ hg : g.WellFormed, 0 < g.eps.val ∧ ∃ σ,
    (g.toStochasticGame hg).IsConstrainedNashEquilibrium (g.lowerVec hg) (g.upperVec hg) σ}
  no := {g | ∃ hg : g.WellFormed, 0 < g.eps.val ∧ ∀ σ,
    ¬ (g.toStochasticGame hg).IsEpsConstrainedNashEquilibrium g.eps.val
        (g.lowerVec hg) (g.upperVec hg) σ}
  disjoint := Set.disjoint_left.mpr fun g hyes hno => by
    obtain ⟨hg, hε, σ, hNE, hC⟩ := hyes
    obtain ⟨_, _, hno'⟩ := hno
    exact hno' σ ⟨fun p σ' => by linarith [hNE p σ'], fun p =>
      ⟨by linarith [(hC p).1], by linarith [(hC p).2]⟩⟩

/-! ### Encodable floating-point MDP threshold instances (`Result:Approximate_MDPs`) -/

/-- Concrete bit-string encodable instance for `Result:Approximate_MDPs` (`main.tex:811-822`):
an MDP whose stochastic vertices carry floating-point weight distributions in `𝒟(prec)`, terminal
rewards `payoffs ∈ [0, 1]`, initial vertex `init`, threshold `alpha ∈ [0, 1]`, additive error
`2^{-kappa}`, and floating-point precision `prec ≥ 1000 * numVertices^2 + kappa`. -/
@[ext]
structure MDPThresholdInstance where
  /-- Number of vertices `n`. -/
  numVertices : ℕ
  /-- Starting vertex `v < numVertices`. -/
  init : ℕ
  /-- Player-owned indicator (`true` for the single player, `false` for stochastic/terminal). -/
  isPlayer : List Bool
  /-- Outgoing edge lists; terminal vertices have empty list `[]`. -/
  edges : List (List ℕ)
  /-- Floating-point weight matrix `W[v][w]` for stochastic vertices. -/
  weights : List (List FloatNum)
  /-- Terminal rewards `μ(v) ∈ [0, 1]`. -/
  payoffs : List BinRat
  /-- Payoff threshold `α ∈ [0, 1]`. -/
  alpha : BinRat
  /-- Unary error parameter `κ` (`ε = 2^{-κ}`). -/
  kappa : ℕ
  /-- Unary floating-point precision `ℓ ≥ 1000 n^2 + κ`. -/
  prec : ℕ
  deriving DecidableEq

private abbrev MDPThresholdTuple :=
  (((((((ℕ × ℕ) × List Bool) × List (List ℕ)) × List (List FloatNum)) ×
    List BinRat) × BinRat) × ℕ) × ℕ

private def MDPThresholdInstance.toTuple (m : MDPThresholdInstance) : MDPThresholdTuple :=
  ((((((((m.numVertices, m.init), m.isPlayer), m.edges), m.weights),
    m.payoffs), m.alpha), m.kappa), m.prec)

private def MDPThresholdInstance.ofTuple (t : MDPThresholdTuple) : MDPThresholdInstance :=
  ⟨t.1.1.1.1.1.1.1.1, t.1.1.1.1.1.1.1.2, t.1.1.1.1.1.1.2, t.1.1.1.1.1.2,
    t.1.1.1.1.2, t.1.1.1.2, t.1.1.2, t.1.2, t.2⟩

private abbrev encMDPThresholdTuple : MDPThresholdTuple ↪ List Bool :=
  encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encPair encUnary encUnary)
    (encList encBool))
    (encList (encList encUnary)))
    (encList (encList encFloatNum)))
    (encList encBinRat))
    encBinRat)
    encUnary)
    encUnary

/-- Bit-string encoding of `MDPThresholdInstance`. -/
def encMDPThreshold : MDPThresholdInstance ↪ List Bool :=
  ⟨fun m => encMDPThresholdTuple m.toTuple, fun _ _ h =>
    congrArg MDPThresholdInstance.ofTuple (encMDPThresholdTuple.injective h)⟩

/-- Polynomial-time decoder for `encMDPThreshold`. -/
def decMDPThreshold : Decoder encMDPThreshold :=
  Decoder.map
    (Decoder.pair (Decoder.pair (Decoder.pair (Decoder.pair (Decoder.pair (Decoder.pair
      (Decoder.pair
        (Decoder.pair Decoder.unary Decoder.unary)
        (Decoder.list Decoder.bool))
        (Decoder.list (Decoder.list Decoder.unary)))
        (Decoder.list (Decoder.list decFloatNum)))
        (Decoder.list decBinRat))
        decBinRat)
        Decoder.unary)
        Decoder.unary)
    MDPThresholdInstance.ofTuple MDPThresholdInstance.toTuple (fun _ => rfl) (fun _ => rfl)

private theorem computableInPolyTime_mdp_toTuple :
    ComputableInPolyTime MDPThresholdInstance.toTuple encMDPThreshold encMDPThresholdTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_mdp_ofTuple :
    ComputableInPolyTime MDPThresholdInstance.ofTuple encMDPThresholdTuple encMDPThreshold :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_mdp_numVertices {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).numVertices) enc encUnary :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    computableInPolyTime_mdp_toTuple)))))))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_init {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).init) enc encUnary :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    computableInPolyTime_mdp_toTuple)))))))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_isPlayer {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).isPlayer) enc (encList encBool) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_mdp_toTuple))))))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_edges {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).edges) enc (encList (encList encUnary)) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    computableInPolyTime_mdp_toTuple)))))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_weights {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).weights) enc (encList (encList encFloatNum)) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_mdp_toTuple))))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_payoffs {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).payoffs) enc (encList encBinRat) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    computableInPolyTime_mdp_toTuple)))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_alpha {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).alpha) enc encBinRat :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_mdp_toTuple))).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_kappa {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).kappa) enc encUnary :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    computableInPolyTime_mdp_toTuple)).comp hf

@[fun_prop]
theorem computableInPolyTime_mdp_prec {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => (f a).prec) enc encUnary :=
  ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_mdp_toTuple).comp hf

/-- Structural well-formedness of an `MDPThresholdInstance` matching `Result:Approximate_MDPs`
(`main.tex:811-822`). -/
structure MDPThresholdInstance.WellFormed (m : MDPThresholdInstance) : Prop where
  /-- At least one vertex. -/
  numVertices_pos : 0 < m.numVertices
  /-- Valid starting vertex. -/
  init_lt : m.init < m.numVertices
  /-- Player indicator list length. -/
  isPlayer_len : m.isPlayer.length = m.numVertices
  /-- Adjacency list length. -/
  edges_len : m.edges.length = m.numVertices
  /-- All edge endpoints are `< numVertices`. -/
  edges_lt : ∀ r ∈ m.edges, ∀ w ∈ r, w < m.numVertices
  /-- Weight matrix row count. -/
  weights_len : m.weights.length = m.numVertices
  /-- Weight matrix row lengths. -/
  weights_row_len : ∀ r ∈ m.weights, r.length = m.numVertices
  /-- Every weight belongs to `ℱ(prec)` (mantissa `< 2 ^ prec`). -/
  weights_prec : ∀ r ∈ m.weights, ∀ x ∈ r, FloatNum.IsPrec m.prec x
  /-- Stochastic nonterminal rows have strictly positive total weight (so `p(v, ·) ∈ 𝒟(prec)`). -/
  weights_rowpos : ∀ v : Fin m.numVertices, m.isPlayer.getD v.1 false = false →
    m.edges.getD v.1 [] ≠ [] →
      0 < ∑ w : Fin m.numVertices, ((m.weights.getD v.1 []).getD w.1 ⟨0, 0⟩).val
  /-- Stochastic nonterminal rows have zero weight outside `edges[v]`. -/
  weights_support : ∀ v : Fin m.numVertices, m.isPlayer.getD v.1 false = false →
    m.edges.getD v.1 [] ≠ [] → ∀ w : Fin m.numVertices, w.1 ∉ m.edges.getD v.1 [] →
      ((m.weights.getD v.1 []).getD w.1 ⟨0, 0⟩).mantissa = 0
  /-- Payoff list length. -/
  payoffs_len : m.payoffs.length = m.numVertices
  /-- Payoff rationals lie in `[0, 1]`. -/
  payoffs_valid : ∀ q ∈ m.payoffs, 0 < q.den ∧ q.num ≤ q.den
  /-- Nonterminal vertices have zero payoff. -/
  payoffs_nonterm : ∀ v : Fin m.numVertices, m.edges.getD v.1 [] ≠ [] →
    (m.payoffs.getD v.1 BinRat.zero).num = 0
  /-- Threshold `α ∈ [0, 1]`. -/
  alpha_valid : 0 < m.alpha.den ∧ m.alpha.num ≤ m.alpha.den
  /-- Precision requirement `ℓ ≥ 1000 n^2 + κ` (`main.tex:815`). -/
  prec_ge : 1000 * m.numVertices ^ 2 + m.kappa ≤ m.prec

namespace MDPThresholdInstance

/-- Edge set of vertex `v` in `m`. -/
@[expose] def edgeFinset (m : MDPThresholdInstance) (v : Fin m.numVertices) :
    Finset (Fin m.numVertices) :=
  Finset.univ.filter fun w => w.1 ∈ m.edges.getD v.1 []

theorem mem_edgeFinset (m : MDPThresholdInstance) (v w : Fin m.numVertices) :
    w ∈ m.edgeFinset v ↔ w.1 ∈ m.edges.getD v.1 [] := by
  simp [edgeFinset]

theorem edgeFinset_nonempty_iff {m : MDPThresholdInstance} (hm : m.WellFormed)
    (v : Fin m.numVertices) :
    (m.edgeFinset v).Nonempty ↔ m.edges.getD v.1 [] ≠ [] := by
  constructor
  · rintro ⟨w, hw⟩ hnil
    rw [mem_edgeFinset, hnil] at hw
    exact List.not_mem_nil hw
  · intro hne
    have hv : v.1 < m.edges.length := by rw [hm.edges_len]; exact v.2
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    have hrow : m.edges.getD v.1 [] ∈ m.edges := list_getD_mem hv
    exact ⟨⟨w, hm.edges_lt _ hrow w hw⟩, (mem_edgeFinset m v _).mpr hw⟩

/-- The `MarkovDecisionProcess` denoted by a well-formed `MDPThresholdInstance`. -/
noncomputable def toMDP (m : MDPThresholdInstance) (hm : m.WellFormed) :
    MarkovDecisionProcess (Fin m.numVertices) where
  edges v := m.edgeFinset v
  owner v := if m.isPlayer.getD v.1 false then some () else none
  prob v w :=
    if m.isPlayer.getD v.1 false = false ∧ m.edges.getD v.1 [] ≠ [] then
      ((m.weights.getD v.1 []).getD w.1 ⟨0, 0⟩).val /
        ∑ u : Fin m.numVertices, ((m.weights.getD v.1 []).getD u.1 ⟨0, 0⟩).val
    else 0
  prob_nonneg v w := by
    split_ifs with h
    · exact div_nonneg (FloatNum.val_nonneg _) (hm.weights_rowpos v h.1 h.2).le
    · exact le_rfl
  prob_eq_zero_of_not_mem v w hw := by
    split_ifs with h
    · have hw' : w.1 ∉ m.edges.getD v.1 [] := fun hmem => hw ((mem_edgeFinset m v w).mpr hmem)
      have hm0 := hm.weights_support v h.1 h.2 w hw'
      rw [(FloatNum.val_eq_zero_iff _).mpr hm0, zero_div]
    · rfl
  prob_sum_eq_one v ho hne := by
    have hne' : m.edges.getD v.1 [] ≠ [] := (edgeFinset_nonempty_iff hm v).mp hne
    have ho' : m.isPlayer.getD v.1 false = false := by
      cases hb : m.isPlayer.getD v.1 false
      · rfl
      · exfalso
        rw [hb] at ho
        simp at ho
    simp only [ho', hne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hpos := hm.weights_rowpos v ho' hne'
    rw [← Finset.sum_div]
    have hsub : ∑ w ∈ m.edgeFinset v, ((m.weights.getD v.1 []).getD w.1 ⟨0, 0⟩).val =
        ∑ w : Fin m.numVertices, ((m.weights.getD v.1 []).getD w.1 ⟨0, 0⟩).val := by
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have hw' : w.1 ∉ m.edges.getD v.1 [] := fun hmem => hw ((mem_edgeFinset m v w).mpr hmem)
      exact (FloatNum.val_eq_zero_iff _).mpr (hm.weights_support v ho' hne' w hw')
    rw [hsub, div_self hpos.ne']
  payoff v _ := (m.payoffs.getD v.1 BinRat.zero).val
  payoff_nonneg v _ := BinRat.val_nonneg _
  payoff_le_one v _ := by
    have hv : v.1 < m.payoffs.length := by rw [hm.payoffs_len]; exact v.2
    have hmem : m.payoffs.getD v.1 BinRat.zero ∈ m.payoffs := list_getD_mem hv
    have hval := hm.payoffs_valid _ hmem
    exact BinRat.val_le_one hval.1 hval.2
  payoff_eq_zero_of_nonterminal v _ hne := by
    have hne' : m.edges.getD v.1 [] ≠ [] := (edgeFinset_nonempty_iff hm v).mp hne
    rw [BinRat.val, hm.payoffs_nonterm v hne', Nat.cast_zero, zero_div]
  init := ⟨m.init, hm.init_lt⟩

theorem toMDP_edges (m : MDPThresholdInstance) (hm : m.WellFormed) (v : Fin m.numVertices) :
    (m.toMDP hm).edges v = m.edgeFinset v := by
  unfold toMDP; rfl

theorem toMDP_owner (m : MDPThresholdInstance) (hm : m.WellFormed) (v : Fin m.numVertices) :
    (m.toMDP hm).owner v = if m.isPlayer.getD v.1 false then some () else none := by
  unfold toMDP; rfl

theorem toMDP_prob (m : MDPThresholdInstance) (hm : m.WellFormed) (v w : Fin m.numVertices) :
    (m.toMDP hm).prob v w =
      if m.isPlayer.getD v.1 false = false ∧ m.edges.getD v.1 [] ≠ [] then
        ((m.weights.getD v.1 []).getD w.1 ⟨0, 0⟩).val /
          ∑ u : Fin m.numVertices, ((m.weights.getD v.1 []).getD u.1 ⟨0, 0⟩).val
      else 0 := by
  unfold toMDP; rfl

theorem toMDP_payoff (m : MDPThresholdInstance) (hm : m.WellFormed) (v : Fin m.numVertices) :
    (m.toMDP hm).payoff v () = (m.payoffs.getD v.1 BinRat.zero).val := by
  unfold toMDP; rfl

theorem toMDP_init (m : MDPThresholdInstance) (hm : m.WellFormed) :
    (m.toMDP hm).init = ⟨m.init, hm.init_lt⟩ := by
  unfold toMDP; rfl

theorem mdp_numVertices_le_encLen (m : MDPThresholdInstance) :
    m.numVertices ≤ (encMDPThreshold m).length := by
  change m.numVertices ≤ (encMDPThresholdTuple m.toTuple).length
  have h1 : (encUnary m.numVertices).length ≤ (encMDPThresholdTuple m.toTuple).length := by
    simp only [encMDPThresholdTuple, toTuple, length_encPair]; omega
  rw [encUnary_apply, List.length_replicate] at h1
  exact h1

end MDPThresholdInstance

/-- **Promise problem for `Result:Approximate_MDPs` (`main.tex:811-822`)**:
Deciding whether the optimal MDP value `val = sup_σ E(σ)[μ]` satisfies `val ≤ α - 2^{-κ}` (yes:
`α ≥ val + ε`) versus `val ≥ α + 2^{-κ}` (no: `α ≤ val - ε`). -/
@[expose] def approxMDPProblem : PromiseProblem MDPThresholdInstance where
  yes := {m | ∃ hm : m.WellFormed,
    have : Nonempty (Fin m.numVertices) := ⟨⟨0, hm.numVertices_pos⟩⟩
    (m.toMDP hm).mdpVal ⟨m.init, hm.init_lt⟩ + (2 : ℝ) ^ (-(m.kappa : ℤ)) ≤ m.alpha.val}
  no := {m | ∃ hm : m.WellFormed,
    have : Nonempty (Fin m.numVertices) := ⟨⟨0, hm.numVertices_pos⟩⟩
    m.alpha.val ≤ (m.toMDP hm).mdpVal ⟨m.init, hm.init_lt⟩ - (2 : ℝ) ^ (-(m.kappa : ℤ))}
  disjoint := Set.disjoint_left.mpr fun m hyes hno => by
    obtain ⟨hm, h1⟩ := hyes
    obtain ⟨_, h2⟩ := hno
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m.kappa : ℤ)) := zpow_pos (by norm_num) _
    linarith

end Papers.arxiv_2508_15356
