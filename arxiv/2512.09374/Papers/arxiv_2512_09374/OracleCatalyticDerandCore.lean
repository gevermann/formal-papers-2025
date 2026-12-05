module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDefs
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import Papers.arxiv_2512_09374.OracleCatalyticZPPBase
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.Schedule
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Counting
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.AffineDisperser.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness-versus-Randomness Core and `MA ⊆ ZPP^{NP}` (`lemma:wig`, `oracle.tex:277-288`)

This module provides the shared Nisan–Wigderson and Sudan–Trevisan–Vadhan hardness-vs-randomness
machinery parameterized by an explicit truth table `T : List Bool`, and proves Theorem `lemma:wig`
(`oracle.tex:285-288`):

* `ttBoolFun`, `ttLang`, `ttEval`, `ttCountAgree`, `ttAllMatch`: explicit truth-table semantics
  and polynomial-time circuit agreement/exact-match checkers.
* `card_strongAvgHard_ge_half`: at least half of all `2 ^ n`-bit truth tables (`n = 40 τ`,
  `τ ≥ 10`) have strong average-case hardness against circuits of size `2 ^ (4 τ)`.
* `nwDesignBounds`, `nwGenTT`, `seedDecider_nwGenTT_eq_of_boundedError`: Nisan–Wigderson generator
  and seed-enumeration derandomization parameterized by a runtime truth table `T`.
* `stvEvalTT`, `stv_isAverageCaseHard_of_no_small_circuit`, `stv_certLength_lt_half`: STV
  worst-case-to-average-case amplification and compression bounds for `M = 81, b = 200 τ`.
* `MA_subset_ZPPWithNP` (`lemma:wig`, `oracle.tex:285-288`) and `BPP_subset_ZPPWithNP`:
  `MA ⊆ ZPP^{NP}` and `BPP ⊆ ZPP^{NP}`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.PRG.NisanWigderson
open Cslib.HardnessEncoding Cslib.BinaryField Cslib.AffineDisperser
open Finset

section TruthTables

/-- The Boolean function on `n` bits read from a truth table `T : List Bool` via
`Cslib.BitString.equivFin n`. -/
@[expose] def ttBoolFun (n : ℕ) (T : List Bool) : BooleanFunction n :=
  fun x => T.getD (BitString.equivFin n x).val false

theorem ttBoolFun_eq (n : ℕ) (T : List Bool) (x : BitString n) :
    ttBoolFun n T x = T.getD (BitString.equivFin n x).val false := rfl

/-- The formal language whose `n`-bit slice is `ttBoolFun n T` and whose other slices are
`false`. -/
@[expose] def ttLang (n : ℕ) (T : List Bool) : Language Bool :=
  Language.ofSlices fun m =>
    if h : m = n then fun x => ttBoolFun n T (h ▸ x) else fun _ => false

theorem slice_ttLang (n : ℕ) (T : List Bool) : (ttLang n T).slice n = ttBoolFun n T := by
  simp [ttLang]

/-- Polynomial-time truth-table lookup matching `ttBoolFun n T` on `n`-bit inputs. -/
@[expose] def ttEval (n : ℕ) (T : List Bool) (x : List Bool) : Bool :=
  T.getD ((BitString.enumList n).idxOf (x.take n)) false

private theorem idxOf_enumList_ofFn (n : ℕ) (x : BitString n) :
    (BitString.enumList n).idxOf (List.ofFn x) = (BitString.equivFin n x).val := by
  have hmem : List.ofFn x ∈ BitString.enumList n := BitString.mem_enumList.mpr (by simp)
  have hlt : (BitString.enumList n).idxOf (List.ofFn x) < (BitString.enumList n).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hget : (BitString.enumList n).getD ((BitString.enumList n).idxOf (List.ofFn x)) [] =
      List.ofFn x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_idxOf hlt
  have hlt' : (BitString.enumList n).idxOf (List.ofFn x) < 2 ^ n := by
    simpa [BitString.length_enumList] using hlt
  set k := (BitString.enumList n).idxOf (List.ofFn x)
  have hget2 : (BitString.enumList n).getD k [] =
      List.ofFn ((BitString.equivFin n).symm ⟨k, hlt'⟩) := by
    rw [BitString.enumList_eq_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hlt']
  have hfn : (BitString.equivFin n).symm ⟨k, hlt'⟩ = x :=
    List.ofFn_injective (hget2.symm.trans hget)
  have heq := congrArg (fun u => (BitString.equivFin n u).val) hfn
  simpa using heq

theorem ttEval_ofFn (n : ℕ) (T : List Bool) (x : BitString n) :
    ttEval n T (List.ofFn x) = ttBoolFun n T x := by
  unfold ttEval ttBoolFun
  rw [List.take_of_length_le (by simp), idxOf_enumList_ofFn]

theorem ttEval_mem_ttLang_iff (n : ℕ) (T : List Bool) (x : List Bool) (hx : x.length = n) :
    x ∈ ttLang n T ↔ ttEval n T x = true := by
  have hof : x = List.ofFn (fun i : Fin n => x[i.val]'(hx ▸ i.isLt)) :=
    List.ext_getElem (by simp [hx]) fun i h1 h2 => by simp
  conv_lhs => rw [hof]
  conv_rhs => rw [hof]
  rw [ttEval_ofFn, ← Language.slice_eq_true_iff, slice_ttLang]

/-- Count how many `n`-bit inputs `x` satisfy `evalOutput x gates o = ttBoolFun n T x`. -/
@[expose] def ttCountAgree (n : ℕ) (T : List Bool) (gates : List (Op × List ℕ)) (o : ℕ) : ℕ :=
  let E := BitString.enumList n
  ((List.range E.length).filter fun i => evalOutput (E.getD i []) gates o == T.getD i false).length

/-- Decide whether `evalOutput x gates o = ttBoolFun n T x` on all `2 ^ n` inputs of length `n`. -/
@[expose] def ttAllMatch (n : ℕ) (T : List Bool) (gates : List (Op × List ℕ)) (o : ℕ) : Bool :=
  let E := BitString.enumList n
  (List.range E.length).all fun i => evalOutput (E.getD i []) gates o == T.getD i false

/-- Any gate list passing `codeCheck signature n gates` with output wire `o < n + gates.length`
decodes to a genuine De Morgan `Circuit signature n 1` of size `gates.length`. -/
theorem exists_circuit_of_codeCheck {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hchk : codeCheck signature n gates = true) (ho : o < n + gates.length) :
    ∃ c : Circuit signature n 1, c.size = gates.length ∧
      ∀ x : BitString n, evalOutput (List.ofFn x) gates o = c.eval interpretation x 0 := by
  have his : (Circuit.ofCode (σ := signature) n 1 (gates, [o])).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    exact ⟨codeCheck_eq_true_iff.mp hchk, rfl, fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi; exact ho⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp his
  have hcode : c.code = (gates, [o]) := Circuit.code_of_ofCode_eq_some hc
  have hfst : c.code.1 = gates := congrArg Prod.fst hcode
  have hsnd : c.code.2 = [o] := congrArg Prod.snd hcode
  have ho_eq : (c.outputs 0).toNat = o := by
    have h0 := congrArg (fun l => l.getD 0 0) hsnd
    simpa [Circuit.code] using h0
  refine ⟨c, by rw [← Circuit.length_code_fst c, hfst], fun x => ?_⟩
  rw [c.eval_eq_evalOutput, hfst, ho_eq]

theorem ttCountAgree_eq_card {n : ℕ} (T : List Bool) (gates : List (Op × List ℕ)) (o : ℕ) :
    ttCountAgree n T gates o =
      #{x : BitString n | evalOutput (List.ofFn x) gates o = ttBoolFun n T x} := by
  unfold ttCountAgree; dsimp only
  rw [BitString.length_enumList]
  have hlist : ((List.range (2 ^ n)).filter fun i =>
      evalOutput ((BitString.enumList n).getD i []) gates o == T.getD i false).length =
      #{i : Fin (2 ^ n) |
        evalOutput ((BitString.enumList n).getD i.val []) gates o = T.getD i.val false} := by
    rw [← List.countP_eq_length_filter]
    have hmr : (List.finRange (2 ^ n)).map Fin.val = List.range (2 ^ n) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    have hfin : (List.range (2 ^ n)).countP (fun i =>
        evalOutput ((BitString.enumList n).getD i []) gates o == T.getD i false) =
        ((List.finRange (2 ^ n)).countP fun i : Fin (2 ^ n) =>
          evalOutput ((BitString.enumList n).getD i.val []) gates o == T.getD i.val false) := by
      rw [← hmr, List.countP_map]; rfl
    rw [hfin, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp [beq_iff_eq]
  rw [hlist]
  refine Finset.card_equiv (BitString.equivFin n).symm fun i => ?_
  have hget : (BitString.enumList n).getD i.val [] = List.ofFn ((BitString.equivFin n).symm i) := by
    rw [BitString.enumList_eq_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [i.isLt]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ttBoolFun, Equiv.apply_symm_apply]
  rw [hget]

theorem ttCountAgree_code {n : ℕ} (c : Circuit signature n 1) (T : List Bool) :
    ttCountAgree n T c.code.1 (c.outputs 0).toNat =
      #{x : BitString n | c.eval interpretation x 0 = ttBoolFun n T x} := by
  rw [ttCountAgree_eq_card]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  rw [c.eval_eq_evalOutput]

theorem ttAllMatch_iff {n : ℕ} (T : List Bool) (gates : List (Op × List ℕ)) (o : ℕ) :
    ttAllMatch n T gates o = true ↔
      ∀ x : BitString n, evalOutput (List.ofFn x) gates o = ttBoolFun n T x := by
  unfold ttAllMatch; dsimp only
  rw [BitString.length_enumList, List.all_eq_true]
  constructor
  · intro h x
    have hi := h (BitString.equivFin n x).val (List.mem_range.mpr (BitString.equivFin n x).isLt)
    have hget : (BitString.enumList n).getD (BitString.equivFin n x).val [] = List.ofFn x := by
      rw [BitString.enumList_eq_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [(BitString.equivFin n x).isLt]
    rw [hget] at hi
    exact beq_iff_eq.mp hi
  · intro h i hi
    have hilt : i < 2 ^ n := List.mem_range.mp hi
    have hget : (BitString.enumList n).getD i [] =
        List.ofFn ((BitString.equivFin n).symm ⟨i, hilt⟩) := by
      rw [BitString.enumList_eq_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hilt]
    rw [hget, beq_iff_eq]
    simpa [ttBoolFun] using h ((BitString.equivFin n).symm ⟨i, hilt⟩)

theorem ttAllMatch_code_iff {n : ℕ} (c : Circuit signature n 1) (T : List Bool) :
    ttAllMatch n T c.code.1 (c.outputs 0).toNat = true ↔
      ∀ x : BitString n, c.eval interpretation x 0 = ttBoolFun n T x := by
  rw [ttAllMatch_iff]
  refine forall_congr' fun x => ?_
  rw [c.eval_eq_evalOutput]

section PolyTimeTT

attribute [local irreducible] ComputableInPolyTime

open ComputableInPolyTime

theorem computableInPolyTime_ttEval {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {T x : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits)
    (hbudget : PolyBounded (fun a => (encIn a).length) fun a => 2 ^ n a) :
    ComputableInPolyTime (fun a => ttEval (n a) (T a) (x a)) encIn encBool := by
  unfold ttEval
  have hE : ComputableInPolyTime (fun a => BitString.enumList (n a)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hn hbudget
  have htake : ComputableInPolyTime (fun a => (x a).take (n a)) encIn encBits :=
    bitsTakeWithInput hx hn
  have hidx : ComputableInPolyTime (fun a => (BitString.enumList (n a)).idxOf ((x a).take (n a)))
      encIn encUnary := by
    have hbeq : (List.instBEq : BEq (List Bool)) = instBEqOfDecidableEq := by
      change BEq.mk _ = BEq.mk _
      congr 1; funext u v
      induction u generalizing v with
      | nil => cases v <;> rfl
      | cons a u ih =>
        cases v with
        | nil => rfl
        | cons b v => cases a <;> cases b <;> simp [List.beq, ih]
    have hfn : (fun a => @List.idxOf (List Bool) List.instBEq ((x a).take (n a))
          (BitString.enumList (n a))) =
        (fun a => @List.idxOf (List Bool) instBEqOfDecidableEq ((x a).take (n a))
          (BitString.enumList (n a))) := by rw [hbeq]
    change ComputableInPolyTime
      (fun a => @List.idxOf (List Bool) List.instBEq ((x a).take (n a))
        (BitString.enumList (n a))) encIn encUnary
    rw [hfn]
    exact idxOfWithInput hE htake
  exact bitsGetDWithInput hT hidx false

theorem computableInPolyTime_ttCountAgree {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {T : γ → List Bool} {gates : γ → List (Op × List ℕ)} {o : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hgates : ComputableInPolyTime gates encIn (encList encGate))
    (ho : ComputableInPolyTime o encIn encNat)
    (hbudget : PolyBounded (fun a => (encIn a).length) fun a => 2 ^ n a) :
    ComputableInPolyTime (fun a => ttCountAgree (n a) (T a) (gates a) (o a)) encIn encUnary := by
  unfold ttCountAgree
  have hE : ComputableInPolyTime (fun a => BitString.enumList (n a)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hn hbudget
  have hR : ComputableInPolyTime (fun a => List.range (BitString.enumList (n a)).length)
      encIn (encList encUnary) :=
    unary_range' ((length_list encBits).comp hE)
  have hpred : ComputableInPolyTime
      (fun p : γ × ℕ =>
        evalOutput ((BitString.enumList (n p.1)).getD p.2 []) (gates p.1) (o p.1) ==
          (T p.1).getD p.2 false)
      (encPair encIn encUnary) encBool := by
    have hE1 : ComputableInPolyTime (fun p : γ × ℕ => BitString.enumList (n p.1))
        (encPair encIn encUnary) (encList encBits) := hE.comp (fst encIn encUnary)
    have hgetE : ComputableInPolyTime (fun p : γ × ℕ => (BitString.enumList (n p.1)).getD p.2 [])
        (encPair encIn encUnary) encBits :=
      listGetDWithInput hE1 (snd encIn encUnary) []
    have hev : ComputableInPolyTime
        (fun p : γ × ℕ =>
          evalOutput ((BitString.enumList (n p.1)).getD p.2 []) (gates p.1) (o p.1))
        (encPair encIn encUnary) encBool :=
      computableInPolyTime_evalOutput hgetE (hgates.comp (fst encIn encUnary))
        (ho.comp (fst encIn encUnary))
    have hgetT : ComputableInPolyTime (fun p : γ × ℕ => (T p.1).getD p.2 false)
        (encPair encIn encUnary) encBool :=
      bitsGetDWithInput (hT.comp (fst encIn encUnary)) (snd encIn encUnary) false
    exact ComputableInPolyTime.beq hev hgetT
  exact (length_list encUnary).comp (filterWithInput hR hpred)

theorem computableInPolyTime_ttAllMatch {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {T : γ → List Bool} {gates : γ → List (Op × List ℕ)} {o : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hgates : ComputableInPolyTime gates encIn (encList encGate))
    (ho : ComputableInPolyTime o encIn encNat)
    (hbudget : PolyBounded (fun a => (encIn a).length) fun a => 2 ^ n a) :
    ComputableInPolyTime (fun a => ttAllMatch (n a) (T a) (gates a) (o a)) encIn encBool := by
  unfold ttAllMatch
  have hE : ComputableInPolyTime (fun a => BitString.enumList (n a)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hn hbudget
  have hR : ComputableInPolyTime (fun a => List.range (BitString.enumList (n a)).length)
      encIn (encList encUnary) :=
    unary_range' ((length_list encBits).comp hE)
  have hpred : ComputableInPolyTime
      (fun p : γ × ℕ =>
        evalOutput ((BitString.enumList (n p.1)).getD p.2 []) (gates p.1) (o p.1) ==
          (T p.1).getD p.2 false)
      (encPair encIn encUnary) encBool := by
    have hE1 : ComputableInPolyTime (fun p : γ × ℕ => BitString.enumList (n p.1))
        (encPair encIn encUnary) (encList encBits) := hE.comp (fst encIn encUnary)
    have hgetE : ComputableInPolyTime (fun p : γ × ℕ => (BitString.enumList (n p.1)).getD p.2 [])
        (encPair encIn encUnary) encBits :=
      listGetDWithInput hE1 (snd encIn encUnary) []
    have hev : ComputableInPolyTime
        (fun p : γ × ℕ =>
          evalOutput ((BitString.enumList (n p.1)).getD p.2 []) (gates p.1) (o p.1))
        (encPair encIn encUnary) encBool :=
      computableInPolyTime_evalOutput hgetE (hgates.comp (fst encIn encUnary))
        (ho.comp (fst encIn encUnary))
    have hgetT : ComputableInPolyTime (fun p : γ × ℕ => (T p.1).getD p.2 false)
        (encPair encIn encUnary) encBool :=
      bitsGetDWithInput (hT.comp (fst encIn encUnary)) (snd encIn encUnary) false
    exact ComputableInPolyTime.beq hev hgetT
  exact allWithInput hR hpred

end PolyTimeTT

end TruthTables

/-! ### 2. Strong Average-Case Hardness and Half-Density Counting Bound -/

section AvgHardCounting

/-- Strict integer form of average-case hardness matching the Hoeffding bad set: every function
of circuit complexity at most `S` satisfies `2 * S * #{x | g x = f x} < (S + 2) * 2 ^ n`. -/
@[expose] def StrongAvgHard (n S : ℕ) (f : BooleanFunction n) : Prop :=
  ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
    2 * S * #{x | g x = f x} < (S + 2) * 2 ^ n

theorem StrongAvgHard.isAverageCaseHard {n S : ℕ} {f : BooleanFunction n} (hS : 0 < S)
    (hf : StrongAvgHard n S f) : IsAverageCaseHard f S := by
  intro g hg
  have hlt : ((2 * S * #{x | g x = f x} : ℕ) : ℝ) < ((S + 2) * 2 ^ n : ℕ) := by
    exact_mod_cast hf g hg
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2n]
  push_cast at hlt
  have hdiv : (1 / 2 + 1 / (S : ℝ)) * 2 ^ n = ((S : ℝ) + 2) * 2 ^ n / (2 * S) := by
    field_simp
  rw [hdiv, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * S)]
  linarith

/-- Characterization of `¬ StrongAvgHard n S (ttBoolFun n T)` by existence of a circuit
certificate of length `certLength n S`. -/
theorem not_strongAvgHard_iff_exists_cert {n S : ℕ} {T : List Bool} :
    ¬ StrongAvgHard n S (ttBoolFun n T) ↔
      ∃ w : List Bool, w.length = certLength n S ∧
        let (gates, o) := readCertificate n S w
        codeCheck signature n gates = true ∧ o < n + gates.length ∧
          (S + 2) * 2 ^ n ≤ 2 * S * ttCountAgree n T gates o := by
  constructor
  · intro hnot
    unfold StrongAvgHard at hnot
    push Not at hnot
    obtain ⟨g, hgS, hge⟩ := hnot
    obtain ⟨c, hcComp, hcSize⟩ := Cslib.Circuits.complexity_le_iff.mp hgS
    have hgeq : ∀ x, c.eval interpretation x 0 = g x := fun x => congrFun (hcComp x) 0
    refine ⟨certificate n S c.code.1 (c.outputs 0).toNat, length_certificate_code c hcSize, ?_⟩
    have hread : readCertificate n S (certificate n S c.code.1 (c.outputs 0).toNat) =
        (c.code.1, (c.outputs 0).toNat) := by
      simpa using readCertificate_certificate_code_append c hcSize []
    rw [hread]
    refine ⟨codeCheck_eq_true_iff.mpr c.isCodeFrom_code,
      by rw [Circuit.length_code_fst]; exact (c.outputs 0).toNat_lt, ?_⟩
    rw [ttCountAgree_code]
    have hcard : #{x : BitString n | c.eval interpretation x 0 = ttBoolFun n T x} =
        #{x : BitString n | g x = ttBoolFun n T x} :=
      congrArg Finset.card (Finset.filter_congr fun x _ => by rw [hgeq x])
    rw [hcard]; exact hge
  · rintro ⟨w, -, hchk, ho, hge⟩ hstrong
    change codeCheck signature n (readCertificate n S w).1 = true at hchk
    change (readCertificate n S w).2 < n + (readCertificate n S w).1.length at ho
    change (S + 2) * 2 ^ n ≤
      2 * S * ttCountAgree n T (readCertificate n S w).1 (readCertificate n S w).2 at hge
    obtain ⟨c, hcSize, hcEval⟩ := exists_circuit_of_codeCheck hchk ho
    have hlen : c.size ≤ S := hcSize ▸ length_readCertificate_le n S w
    let g : BooleanFunction n := fun x => c.eval interpretation x 0
    have hgS : complexity interpretation (single g) ≤ S :=
      Cslib.Circuits.complexity_le_iff.mpr ⟨c, fun x => funext fun j => by
        fin_cases j; rfl, hlen⟩
    have hlt := hstrong g hgS
    rw [ttCountAgree_eq_card] at hge
    have hcard : #{x : BitString n |
        evalOutput (List.ofFn x) (readCertificate n S w).1 (readCertificate n S w).2 =
          ttBoolFun n T x} =
        #{x : BitString n | g x = ttBoolFun n T x} :=
      congrArg Finset.card (Finset.filter_congr fun x _ => by rw [hcEval x])
    rw [hcard] at hge
    omega

private theorem forty_mul_le_two_pow_four_mul (τ : ℕ) (hτ : 10 ≤ τ) : 40 * τ ≤ 2 ^ (4 * τ) := by
  have h1 : 4 * τ ≤ 2 ^ (2 * τ) := by
    have : 2 * τ < 2 ^ (2 * τ) := Nat.lt_two_pow_self
    have : 2 * τ ≤ 2 ^ (2 * τ) := this.le
    have hpow : 2 ^ τ ≥ 1024 := by
      calc 2 ^ τ ≥ 2 ^ 10 := Nat.pow_le_pow_right two_pos hτ
        _ = 1024 := by norm_num
    have hmul : 2 ^ (2 * τ) = 2 ^ τ * 2 ^ τ := by rw [two_mul, pow_add]
    have hτle : τ < 2 ^ τ := Nat.lt_two_pow_self
    nlinarith
  have h2 : 10 ≤ 2 ^ (2 * τ) := by
    calc 10 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * τ) := Nat.pow_le_pow_right two_pos (by omega)
  have hmul : 2 ^ (4 * τ) = 2 ^ (2 * τ) * 2 ^ (2 * τ) := by
    rw [show 4 * τ = 2 * τ + 2 * τ by ring, pow_add]
  nlinarith

/-- **Half-density counting bound (`lemma:wig` core)**: for `τ ≥ 10`, `n = 40 τ`, `S = 2 ^ (4 τ)`,
at least half of all `2 ^ n`-bit truth tables satisfy `StrongAvgHard n S`. -/
theorem card_strongAvgHard_ge_half {τ : ℕ} (hτ : 10 ≤ τ) :
    2 ^ 2 ^ (40 * τ) ≤
      2 * (@Finset.filter _ (fun r : Fin (2 ^ (40 * τ)) → Bool =>
          StrongAvgHard (40 * τ) (2 ^ (4 * τ)) (ttBoolFun (40 * τ) (List.ofFn r)))
        (fun _ => Classical.propDecidable _) Finset.univ).card := by
  classical
  set n := 40 * τ
  set S := 2 ^ (4 * τ)
  have hnS : n ≤ S := forty_mul_le_two_pow_four_mul τ hτ
  have hS16 : 16 ≤ S := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * τ) := Nat.pow_le_pow_right two_pos (by omega)
  have h2n_eq : 2 ^ n = S ^ 10 := by
    dsimp only [n, S]; rw [← pow_mul]; congr 1; ring
  set L := computableFunctionsLogBound n S
  have hL : L ≤ 9 * S ^ 2 := by
    refine (computableFunctionsLogBound_le_poly n S).trans ?_
    nlinarith
  have hS8 : 9 * S ^ 2 + 1 < 2 * S ^ 8 := by
    have h1 : 16 ^ 6 ≤ S ^ 6 := Nat.pow_le_pow_left hS16 6
    have h2 : 0 < S ^ 2 := by positivity
    have h3 : S ^ 8 = S ^ 2 * S ^ 6 := by ring
    nlinarith
  set t : ℝ := (2 : ℝ) ^ n / S
  have ht : 0 ≤ t := by positivity
  have hexp_half : (2 : ℝ) ^ L * Real.exp (-(2 * t ^ 2 / 2 ^ n)) < 1 / 2 := by
    have hLt : (L : ℝ) + 1 < 2 * t ^ 2 / 2 ^ n := by
      have heq : 2 * t ^ 2 / (2 : ℝ) ^ n = 2 * ((S : ℝ) ^ 8) := by
        simp only [t]
        have h2nR : ((2 : ℝ) ^ n) = (S : ℝ) ^ 10 := by exact_mod_cast h2n_eq
        have hSR : (S : ℝ) ≠ 0 := by positivity
        rw [h2nR]; field_simp
      rw [heq]
      cast_nlinarith [hL, hS8]
    have h2exp : (2 : ℝ) ≤ Real.exp 1 :=
      (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
    have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) h2exp
    calc (2 : ℝ) ^ L * Real.exp (-(2 * t ^ 2 / 2 ^ n))
        ≤ Real.exp L * Real.exp (-(2 * t ^ 2 / 2 ^ n)) := by
          gcongr
          calc (2 : ℝ) ^ L ≤ Real.exp 1 ^ L := by gcongr
            _ = Real.exp L := by rw [← Real.exp_nat_mul, mul_one]
      _ = Real.exp ((L : ℝ) - 2 * t ^ 2 / 2 ^ n) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ 1 / 2 := hexp_neg1
  have hfin := (computableFunctions n S).toFinite
  let bad : Finset (BooleanFunction n) := hfin.toFinset.biUnion fun g =>
    {f | (2 : ℝ) ^ n / 2 + t ≤ #{x | g x = f x}}
  have hbad : (#bad : ℝ) < (2 : ℝ) ^ 2 ^ n / 2 := by
    have hU : #bad ≤ ∑ g ∈ hfin.toFinset,
        #{f : BooleanFunction n | (2 : ℝ) ^ n / 2 + t ≤ #{x | g x = f x}} := card_biUnion_le
    calc (#bad : ℝ) ≤ ∑ g ∈ hfin.toFinset,
          (#{f : BooleanFunction n | (2 : ℝ) ^ n / 2 + t ≤ #{x | g x = f x}} : ℝ) := by
          exact_mod_cast hU
      _ ≤ ∑ _g ∈ hfin.toFinset, (2 : ℝ) ^ 2 ^ n * Real.exp (-(2 * t ^ 2 / 2 ^ n)) :=
          sum_le_sum fun g _ => card_filter_add_le_card_agree_le g ht
      _ = ((computableFunctions n S).ncard : ℝ) *
            ((2 : ℝ) ^ 2 ^ n * Real.exp (-(2 * t ^ 2 / 2 ^ n))) := by
          rw [sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ 2 ^ n * Real.exp (-(2 * t ^ 2 / 2 ^ n))) := by
          gcongr
          exact_mod_cast card_computableFunctions_le_two_pow n S
      _ = (2 : ℝ) ^ 2 ^ n * ((2 : ℝ) ^ L * Real.exp (-(2 * t ^ 2 / 2 ^ n))) := by ring
      _ < (2 : ℝ) ^ 2 ^ n * (1 / 2) := by gcongr
      _ = (2 : ℝ) ^ 2 ^ n / 2 := by ring
  have hbad_nat : 2 * #bad < 2 ^ 2 ^ n := by
    have : (2 * #bad : ℝ) < (2 : ℝ) ^ 2 ^ n := by linarith
    exact_mod_cast this
  let e : (Fin (2 ^ n) → Bool) ≃ BooleanFunction n :=
    { toFun := fun r => ttBoolFun n (List.ofFn r)
      invFun := fun f i => f ((BitString.equivFin n).symm i)
      left_inv := fun r => funext fun i => by
        simp [ttBoolFun, List.getD_eq_getElem?_getD, i.isLt]
      right_inv := fun f => funext fun x => by
        simp [ttBoolFun, List.getD_eq_getElem?_getD, (BitString.equivFin n x).isLt] }
  have hgood_card :
      #{r : Fin (2 ^ n) → Bool | StrongAvgHard n S (ttBoolFun n (List.ofFn r))} =
        #{f : BooleanFunction n | StrongAvgHard n S f} :=
    Finset.card_equiv e fun r => by simp [e]
  have hsub : univ \ bad ⊆ univ.filter (fun f : BooleanFunction n => StrongAvgHard n S f) := by
    intro f hf
    simp only [mem_sdiff, mem_univ, true_and, mem_filter] at hf ⊢
    intro g hg
    have hnot : ¬ ((2 : ℝ) ^ n / 2 + t ≤ #{x | g x = f x}) := fun hle =>
      hf (mem_biUnion.mpr ⟨g, hfin.mem_toFinset.mpr
        (mem_computableFunctions_iff_complexity_le.mpr hg), by simpa using hle⟩)
    have hltR : (#{x | g x = f x} : ℝ) < (2 : ℝ) ^ n / 2 + t := lt_of_not_ge hnot
    have hSR : (0 : ℝ) < S := by positivity
    have hmulR : (2 * S * #{x | g x = f x} : ℝ) < ((S + 2) * 2 ^ n : ℝ) := by
      have h1 : 2 * (S : ℝ) * ((2 : ℝ) ^ n / 2 + t) = ((S : ℝ) + 2) * (2 : ℝ) ^ n := by
        simp only [t]; field_simp
      nlinarith
    exact_mod_cast hmulR
  have hcard_sdiff : 2 ^ 2 ^ n - #bad ≤ #{f : BooleanFunction n | StrongAvgHard n S f} := by
    calc 2 ^ 2 ^ n - #bad = #(univ : Finset (BooleanFunction n)) - #bad := by
          simp [BooleanFunction, BitString]
      _ = #(univ \ bad) := (card_sdiff_of_subset (subset_univ bad)).symm
      _ ≤ #{f : BooleanFunction n | StrongAvgHard n S f} := card_le_card hsub
  rw [hgood_card]
  omega

end AvgHardCounting

/-! ### 3. Nisan–Wigderson Design & Generator on an Explicit Truth Table `T` -/

section NWOnTruthTable

/-- Copy-adapted greedy-design and circuit-reconstruction size bounds from
`CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization`. -/
theorem nwDesignBounds {c m Tc τ : ℕ} (hc : 0 < c) (hτ3 : 3 ≤ τ)
    (hBτ : 8 * (m + Tc + 5) ≤ 2 ^ τ) :
    m ≤ (greedyMasks ((2 ^ (8 * c + 1) + 1) * τ) (c * (4 * τ)) (τ - 1)).length ∧
    Tc + 2 + 1 + m * (2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1) + 1 ≤ 2 ^ (4 * τ) ∧
    (m : ℝ) < 1 / 6 * ((2 ^ (4 * τ) : ℕ) : ℝ) := by
  set b := 2 ^ (8 * c + 1) with hb
  set P := 2 ^ τ with hP
  have hP8 : 8 ≤ P := (Nat.pow_le_pow_right two_pos hτ3).trans_eq' rfl
  have hc4 : c * 4 ≤ b + 1 := by
    have h₁ : c < 2 ^ c := Nat.lt_two_pow_self
    have h₂ : 2 ^ c * 4 ≤ b := by
      rw [hb, show 2 ^ c * 4 = 2 ^ (c + 2) by rw [pow_add]; rfl]
      exact Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hlen : m ≤ (greedyMasks ((b + 1) * τ) (c * (4 * τ)) (τ - 1)).length := by
    refine le_length_greedyMasks (by omega) (by nlinarith) (by nlinarith) ?_
    calc 4 ^ (c * (4 * τ)) * m ≤ 4 ^ (c * (4 * τ)) * P := Nat.mul_le_mul_left _ (by omega)
      _ = b ^ τ := by
        rw [hb, hP, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]; ring_nf
  have hY : 2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1 ≤ P ^ 2 := by
    have hQ : 2 ^ (τ - 1) * 2 = P := by rw [hP, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have := Nat.lt_two_pow_self (n := τ - 1)
    have := @Nat.one_le_two_pow (τ - 1)
    rw [← hQ]; nlinarith
  have h₂ : 8 * (m * P ^ 2) ≤ P ^ 3 :=
    calc 8 * (m * P ^ 2) = 8 * m * P ^ 2 := by ring
      _ ≤ P * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = P ^ 3 := by ring
  have h₃ : 8 * P ^ 3 ≤ P ^ 4 := by
    rw [pow_succ P 3, mul_comm (P ^ 3)]; exact Nat.mul_le_mul_right _ hP8
  have h₄ : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have h₁ := Nat.mul_le_mul_left m hY
  have h6m : 6 * m < 2 ^ (4 * τ) := by rw [mul_comm 4 τ, pow_mul, ← hP]; omega
  refine ⟨hlen, by rw [mul_comm 4 τ, pow_mul, ← hP]; omega, ?_⟩
  have h6m' : (6 * m : ℝ) < ((2 ^ (4 * τ) : ℕ) : ℝ) := by exact_mod_cast h6m
  linarith

/-- Nisan–Wigderson generator evaluated on a runtime-supplied truth table `T` on `n` bits. -/
@[expose] def nwGenTT (n : ℕ) (T : List Bool) (seed overlap out : ℕ) (z : List Bool) : List Bool :=
  listGenerator (ttEval n T) n ((greedyMasks seed n overlap).take out) z

/-- Nisan–Wigderson generator evaluated on the STV low-degree-extension encoding of a runtime truth
table `T` on `M * b` bits. -/
@[expose] def stvEvalTT (M b : ℕ) (T : List Bool) (y : List Bool) : Bool :=
  encodedProgramAt M (ttEval (M * b) T) y b

/-- Nisan–Wigderson generator over `stvEvalTT M b T`. -/
@[expose] def nwGenSTV (M b : ℕ) (T : List Bool) (seed overlap out : ℕ) (z : List Bool) :
    List Bool :=
  listGenerator (stvEvalTT M b T) (4 * (M + 1) * b)
    ((greedyMasks seed (4 * (M + 1) * b) overlap).take out) z

theorem nwGenSTV_eq (M b : ℕ) (T : List Bool) (seed overlap out : ℕ) (z : List Bool) :
    nwGenSTV M b T seed overlap out z =
      listGenerator (stvEvalTT M b T) (4 * (M + 1) * b)
        ((greedyMasks seed (4 * (M + 1) * b) overlap).take out) z := rfl

private theorem computableInPolyTime_restrictMask' :
    ComputableInPolyTime (fun p : List Bool × List Bool => restrictMask p.1 p.2)
      (encPair encBits encBits) encBits := by
  unfold restrictMask; fun_prop

section PolyTimeNW

attribute [local irreducible] ComputableInPolyTime

open ComputableInPolyTime

theorem computableInPolyTime_nwGenTT {γ : Type} {encIn : γ ↪ List Bool}
    {n seed overlap out : γ → ℕ} {T : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hseed : ComputableInPolyTime seed encIn encUnary)
    (hoverlap : ComputableInPolyTime overlap encIn encUnary)
    (hout : ComputableInPolyTime out encIn encUnary)
    (hseedBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ seed x)
    (hnBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ n x) :
    ComputableInPolyTime
      (fun p : γ × List Bool => nwGenTT (n p.1) (T p.1) (seed p.1) (overlap p.1) (out p.1) p.2)
      (encPair encIn encBits) encBits := by
  unfold nwGenTT listGenerator
  have hfst : ∀ {u : γ → ℕ}, PolyBounded (fun x => (encIn x).length) u →
      PolyBounded (fun p : γ × List Bool => (encPair encIn encBits p).length) fun p => u p.1 :=
    fun hu => hu.comp (PolyBounded.self.mono fun p => by simp [length_frame]; omega)
  have hmasks : ComputableInPolyTime
      (fun p : γ × List Bool => (greedyMasks (seed p.1) (n p.1) (overlap p.1)).take (out p.1))
      (encPair encIn encBits) (encList encBits) := by
    have hgm := computableInPolyTime_greedyMasks (hseed.comp (fst encIn encBits))
      (hn.comp (fst encIn encBits)) (hoverlap.comp (fst encIn encBits)) (hfst hseedBudget)
    exact listTakeWithInput hgm (hout.comp (fst encIn encBits))
  have hread : ComputableInPolyTime
      (fun q : (γ × List Bool) × List Bool => (restrictMask q.2 q.1.2).take (n q.1.1))
      (encPair (encPair encIn encBits) encBits) encBits := by
    have hr := computableInPolyTime_restrictMask'.comp
      ((snd (encPair encIn encBits) encBits).prod
        ((snd encIn encBits).comp (fst (encPair encIn encBits) encBits)))
    exact bitsTakeWithInput hr (hn.comp ((fst encIn encBits).comp (fst _ _)))
  have hfn : ComputableInPolyTime
      (fun q : (γ × List Bool) × List Bool =>
        ttEval (n q.1.1) (T q.1.1) ((restrictMask q.2 q.1.2).take (n q.1.1)))
      (encPair (encPair encIn encBits) encBits) encBool :=
    computableInPolyTime_ttEval
      (hn.comp ((fst encIn encBits).comp (fst _ _)))
      (hT.comp ((fst encIn encBits).comp (fst _ _)))
      hread
      ((hfst hnBudget).comp (PolyBounded.self.mono fun q => by simp [length_frame]; omega))
  exact mapToBitsWithInput hmasks hfn

theorem computableInPolyTime_stvEvalTT {γ : Type} {encIn : γ ↪ List Bool} (M : ℕ)
    {b : γ → ℕ} {T y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hMbBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (M * b x))
    (h4bBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (4 * b x)) :
    ComputableInPolyTime (fun x => stvEvalTT M (b x) (T x) (y x)) encIn encBool := by
  have hbBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ b x :=
    h4bBudget.mono fun x => Nat.pow_le_pow_right two_pos (by omega)
  have h4b : ComputableInPolyTime (fun x => 4 * b x) encIn encUnary :=
    unary_mul.comp ((const 4).prod hb)
  have hMb : ComputableInPolyTime (fun x => M * b x) encIn encUnary :=
    unary_mul.comp ((const M).prod hb)
  have hE : ComputableInPolyTime (fun x => BitString.enumList (b x)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hb hbBudget
  have hEn : ComputableInPolyTime (fun x => BitString.enumList (M * b x)) encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hMb hMbBudget
  have htest : ComputableInPolyTime
      (fun q : γ × List Bool => ttEval (M * b q.1) (T q.1) (q.2.take (M * b q.1)))
      (encPair encIn encBits) encBool :=
    computableInPolyTime_ttEval
      (hMb.comp (fst encIn encBits)) (hT.comp (fst encIn encBits))
      (bitsTakeWithInput (snd encIn encBits) (hMb.comp (fst encIn encBits)))
      (hMbBudget.comp (PolyBounded.self.mono fun q => by simp [length_frame]; omega))
  have hpts : ComputableInPolyTime
      (fun x => (BitString.enumList (M * b x)).filter
        fun z => ttEval (M * b x) (T x) (z.take (M * b x)))
      encIn (encList encBits) :=
    filterWithInput hEn htest
  have h4b1 : ComputableInPolyTime (fun x => 4 * b x + 1) encIn encUnary :=
    unary_add.comp (h4b.prod (const 1))
  obtain ⟨C4, d4, hC4⟩ := h4bBudget.exists_le
  have hpow : ComputableInPolyTime (fun x => 2 ^ (4 * b x + 1)) encIn encUnary := by
    refine binary_to_unary_bounded (binary_two_pow.comp h4b1)
      (bound := fun x => 2 * (C4 * ((encIn x).length + 1) ^ d4)) ?_ fun x => ?_
    · have hlen := encoding_length encIn
      have hp : ∀ k : ℕ, ComputableInPolyTime (fun x => ((encIn x).length + 1) ^ k)
          encIn encUnary := fun k => by
        induction k with
        | zero => simpa using (const 1 : ComputableInPolyTime _ encIn encUnary)
        | succ d ih =>
          simpa [pow_succ, Function.comp_def] using unary_mul.comp
            (ComputableInPolyTime.prod ih (unary_add.comp (hlen.prod (const 1))))
      exact unary_mul.comp ((const 2).prod (unary_mul.comp ((const C4).prod (hp d4))))
    · rw [pow_succ]; have := hC4 x; omega
  have hmod : ComputableInPolyTime (fun x => modulusBits (4 * b x)) encIn encBits := by
    simpa only [modulusBits, Function.comp_def] using
      computableInPolyTime_bits_unary.comp
        (computableInPolyTime_leastIrreducibleCode.comp (hpow.prod h4b))
  have htab : ComputableInPolyTime (fun x => fieldTable (4 * b x)) encIn encTable := by
    unfold fieldTable; exact computableInPolyTime_powerMulTable.comp hmod
  have h4bp : ComputableInPolyTime (fun q : γ × ℕ => 4 * b q.1) (encPair encIn encUnary) encUnary :=
    h4b.comp (fst encIn encUnary)
  have hxs : ComputableInPolyTime
      (fun x => (List.range M).map fun i => ((y x).drop (i * (4 * b x))).take (4 * b x))
      encIn (encList encBits) :=
    mapWithInput (unary_range' (const M))
      (bitsTakeWithInput
        (bitsDropWithInput (hy.comp (fst encIn encUnary))
          (unary_mul.comp ((snd encIn encUnary).prod h4bp)))
        h4bp)
  have helse : ComputableInPolyTime
      (fun x =>
        traceBit (((y x).drop (M * (4 * b x))).take (4 * b x))
          (ldeVal (fieldTable (4 * b x)) (4 * b x) (b x) M (BitString.enumList (b x))
            ((BitString.enumList (M * b x)).filter
              fun z => ttEval (M * b x) (T x) (z.take (M * b x)))
            ((List.range M).map fun i => ((y x).drop (i * (4 * b x))).take (4 * b x))))
      encIn encBool :=
    computableInPolyTime_traceBit'
      (bitsTakeWithInput (bitsDropWithInput hy (unary_mul.comp ((const M).prod h4b))) h4b)
      (computableInPolyTime_ldeVal' htab h4b hb (const M) hE hpts hxs)
  unfold stvEvalTT encodedProgramAt
  exact ite_decide (decide_eq' hb (const 0)) (const false) helse

theorem computableInPolyTime_nwGenSTV {γ : Type} {encIn : γ ↪ List Bool} (M : ℕ)
    {b seed overlap out : γ → ℕ} {T : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hseed : ComputableInPolyTime seed encIn encUnary)
    (hoverlap : ComputableInPolyTime overlap encIn encUnary)
    (hout : ComputableInPolyTime out encIn encUnary)
    (hseedBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ seed x)
    (hMbBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (M * b x))
    (h4bBudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (4 * b x)) :
    ComputableInPolyTime
      (fun p : γ × List Bool => nwGenSTV M (b p.1) (T p.1) (seed p.1) (overlap p.1) (out p.1) p.2)
      (encPair encIn encBits) encBits := by
  unfold nwGenSTV listGenerator
  have hfst : ∀ {u : γ → ℕ}, PolyBounded (fun x => (encIn x).length) u →
      PolyBounded (fun p : γ × List Bool => (encPair encIn encBits p).length) fun p => u p.1 :=
    fun hu => hu.comp (PolyBounded.self.mono fun p => by simp [length_frame]; omega)
  have hblk : ComputableInPolyTime (fun x => 4 * (M + 1) * b x) encIn encUnary :=
    unary_mul.comp ((const (4 * (M + 1))).prod hb)
  have hmasks : ComputableInPolyTime
      (fun p : γ × List Bool =>
        (greedyMasks (seed p.1) (4 * (M + 1) * b p.1) (overlap p.1)).take (out p.1))
      (encPair encIn encBits) (encList encBits) := by
    have hgm := computableInPolyTime_greedyMasks (hseed.comp (fst encIn encBits))
      (hblk.comp (fst encIn encBits)) (hoverlap.comp (fst encIn encBits)) (hfst hseedBudget)
    exact listTakeWithInput hgm (hout.comp (fst encIn encBits))
  have hread : ComputableInPolyTime
      (fun q : (γ × List Bool) × List Bool =>
        (restrictMask q.2 q.1.2).take (4 * (M + 1) * b q.1.1))
      (encPair (encPair encIn encBits) encBits) encBits := by
    have hr := computableInPolyTime_restrictMask'.comp
      ((snd (encPair encIn encBits) encBits).prod
        ((snd encIn encBits).comp (fst (encPair encIn encBits) encBits)))
    exact bitsTakeWithInput hr (hblk.comp ((fst encIn encBits).comp (fst _ _)))
  have hfn : ComputableInPolyTime
      (fun q : (γ × List Bool) × List Bool =>
        stvEvalTT M (b q.1.1) (T q.1.1) ((restrictMask q.2 q.1.2).take (4 * (M + 1) * b q.1.1)))
      (encPair (encPair encIn encBits) encBits) encBool :=
    computableInPolyTime_stvEvalTT M
      (hb.comp ((fst encIn encBits).comp (fst _ _)))
      (hT.comp ((fst encIn encBits).comp (fst _ _)))
      hread
      ((hfst hMbBudget).comp (PolyBounded.self.mono fun q => by simp [length_frame]; omega))
      ((hfst h4bBudget).comp (PolyBounded.self.mono fun q => by simp [length_frame]; omega))
  exact mapToBitsWithInput hmasks hfn

end PolyTimeNW

/-- Correctness of `seedDecider` with `listGenerator g (c * (4 * τ))` whenever `g` matches an
average-case hard Boolean function `f` on `c * (4 * τ)` bits. -/
theorem seedDecider_nwGen_eq_of_isAverageCaseHard {α : Type} {V : α × List Bool → Bool}
    {x : α} {m Tc c τ : ℕ} {ans : Bool}
    {g : List Bool → Bool} {f : BooleanFunction (c * (4 * τ))}
    (hc : 0 < c) (hτ3 : 3 ≤ τ) (hBτ : 8 * (m + Tc + 5) ≤ 2 ^ τ)
    (hf : IsAverageCaseHard f (2 ^ (4 * τ)))
    (hgf : ∀ u : BitString (c * (4 * τ)), g (List.ofFn u) = f u)
    (htest : complexity interpretation (single (fun r : BitString m => V (x, List.ofFn r))) ≤
      Tc + 2)
    (htrue : ans = true → 2 * 2 ^ m ≤ 3 * acceptCount V x m)
    (hfalse : ans = false → 3 * acceptCount V x m ≤ 2 ^ m) :
    let seedLen := (2 ^ (8 * c + 1) + 1) * τ
    seedDecider V
      (fun _ => listGenerator g (c * (4 * τ))
        ((greedyMasks seedLen (c * (4 * τ)) (τ - 1)).take m))
      (fun _ => seedLen) x = ans := by
  intro seedLen
  obtain ⟨hlen, hs, hεs⟩ := nwDesignBounds hc hτ3 hBτ
  set test : BooleanFunction m := fun r => V (x, List.ofFn r) with htest_def
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy seedLen (c * (4 * τ)) (τ - 1) m hlen)
    hf hs hεs test htest
  refine seedDecider_eq_of_boundedError htrue hfalse _ _ ?_
  have hseeds : #{z : Fin seedLen → Bool |
      V (x, listGenerator g (c * (4 * τ))
        ((greedyMasks seedLen (c * (4 * τ)) (τ - 1)).take m) (List.ofFn z)) = true} =
      #{z | test (generator (Design.greedy seedLen (c * (4 * τ)) (τ - 1) m hlen) f z) = true} := by
    refine congrArg _ (Finset.filter_congr fun z _ => ?_)
    rw [htest_def, listGenerator_take_greedyMasks hlen]
    have hfun : (fun u : BitString (c * (4 * τ)) => g (List.ofFn u)) = f := funext hgf
    rw [hfun]
  rw [hseeds]
  exact hgap

/-- Exact evaluation equivalence between `stvEvalTT M b T` on length `4 * (M + 1) * b` and
`encodedSlice (ttLang (M * b) T) M (4 * (M + 1) * b)`. -/
theorem stvEvalTT_ofFn (M b : ℕ) (T : List Bool) (y : BitString (4 * (M + 1) * b)) :
    stvEvalTT M b T (List.ofFn y) = encodedSlice (ttLang (M * b) T) M (4 * (M + 1) * b) y := by
  unfold stvEvalTT
  have hblk : blockLength M (4 * (M + 1) * b) = b := by
    unfold blockLength
    exact Nat.mul_div_cancel_left b (by omega)
  have hprog := encodedProgram_eq (L := ttLang (M * b) T)
    (gL := fun z => decide (z.length = M * b) && ttEval (M * b) T z)
    (fun z => by
      by_cases hz : z.length = M * b
      · simp only [hz, decide_true, Bool.true_and]; exact ttEval_mem_ttLang_iff (M * b) T z hz
      · simp only [hz, decide_false, Bool.false_and, Bool.false_eq_true, iff_false]
        intro hmem
        have hslice := (Language.slice_eq_true_iff (L := ttLang (M * b) T)
          (x := fun i : Fin z.length => z[i.val]'i.isLt)).mpr (by
            have : List.ofFn (fun i : Fin z.length => z[i.val]'i.isLt) = z :=
              List.ext_getElem (by simp) fun _ _ _ => by simp
            simpa [this] using hmem)
        simp [ttLang, hz] at hslice)
    M (List.ofFn y)
  have hrhs : encodedSlice (ttLang (M * b) T) M (List.ofFn y).length
      (fun i => (List.ofFn y)[i]) = encodedSlice (ttLang (M * b) T) M (4 * (M + 1) * b) y := by
    have haux : ∀ (m : ℕ) (hm : m = 4 * (M + 1) * b) (f : BitString m),
        (∀ i : Fin m, f i = y ⟨i.val, hm ▸ i.isLt⟩) →
        encodedSlice (ttLang (M * b) T) M m f =
          encodedSlice (ttLang (M * b) T) M (4 * (M + 1) * b) y := by
      rintro m rfl f hf
      congr 1; funext i; exact hf i
    exact haux (List.ofFn y).length List.length_ofFn (fun i => (List.ofFn y)[i])
      (fun i => by simp)
  conv_lhs at hprog => rw [encodedProgram, List.length_ofFn, hblk]
  rw [← hrhs, ← hprog]
  unfold encodedProgramAt
  split_ifs with hb0
  · rfl
  · congr 2
    refine List.filter_congr fun z hz => ?_
    have hzl : z.length = M * b := BitString.length_of_mem_enumList hz
    have htake : (z.take (M * b)).length = M * b := by simp [List.length_take, hzl]
    simp [htake]

/-- Numeric threshold inequality for `isAverageCaseHard_encodedSlice_of` with `M = 81`, `b = 200 τ`
(`τ ≥ 3`). -/
theorem stv_hev_bound {τ : ℕ} (hτ : 3 ≤ τ) :
    (2 ^ 27 * 81 ^ 3 + 4608 * 81 + 128) * (200 * τ) ^ 6 ≤ 2 ^ ((200 * τ) / 4) := by
  have hc : 2 ^ 27 * 81 ^ 3 + 4608 * 81 + 128 ≤ 2 ^ 47 := by norm_num
  have hτ2 : 200 * τ ≤ 2 ^ 8 * 2 ^ τ := by
    have h1 : τ ≤ 2 ^ τ := (Nat.lt_two_pow_self (n := τ)).le
    have h2 : 200 ≤ 2 ^ 8 := by norm_num
    exact Nat.mul_le_mul h2 h1
  have hpow6 : (200 * τ) ^ 6 ≤ 2 ^ (48 + 6 * τ) := by
    calc (200 * τ) ^ 6 ≤ (2 ^ 8 * 2 ^ τ) ^ 6 := Nat.pow_le_pow_left hτ2 6
      _ = (2 ^ 8) ^ 6 * (2 ^ τ) ^ 6 := mul_pow ..
      _ = 2 ^ (48 + 6 * τ) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hdiv : (200 * τ) / 4 = 50 * τ := by omega
  rw [hdiv]
  calc (2 ^ 27 * 81 ^ 3 + 4608 * 81 + 128) * (200 * τ) ^ 6
      ≤ 2 ^ 47 * 2 ^ (48 + 6 * τ) := Nat.mul_le_mul hc hpow6
    _ = 2 ^ (95 + 6 * τ) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (50 * τ) := Nat.pow_le_pow_right two_pos (by omega)

/-- Compression margin for `M = 81`, `b ≥ 5`: every circuit certificate of size `≤ 2 ^ (40 * b)`
on `81 * b` inputs has strictly fewer than half as many bits as the truth table `2 ^ (81 * b)`. -/
theorem stv_certLength_lt_half {b : ℕ} (hb : 5 ≤ b) :
    2 * certLength (81 * b) (2 ^ (40 * b)) < 2 ^ (81 * b) := by
  have hlin : 81 * b + 1 ≤ 2 ^ (40 * b) := by
    have h1 : 40 * b < 2 ^ (40 * b) := Nat.lt_two_pow_self
    have h2 : 2 ^ (40 * b) ≥ 2 ^ 200 := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 81 * b + 1 ≤ 3 * (40 * b) := by omega
    have h4 : 3 * (40 * b) ≤ 2 ^ (40 * b) := by
      have : 40 * b < 2 ^ (20 * b) := by
        have hlt : 20 * b < 2 ^ (20 * b) := Nat.lt_two_pow_self
        have hsq : 2 ^ (20 * b) = 2 ^ (10 * b) * 2 ^ (10 * b) := by
          rw [← pow_add]; congr 1; omega
        have h10 : 2 ^ (10 * b) ≥ 2 ^ 50 := Nat.pow_le_pow_right two_pos (by omega)
        have : 10 * b < 2 ^ (10 * b) := Nat.lt_two_pow_self
        nlinarith
      have hsq : 2 ^ (40 * b) = 2 ^ (20 * b) * 2 ^ (20 * b) := by
        rw [← pow_add]; congr 1; omega
      have h20 : 2 ^ (20 * b) ≥ 3 := by
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (20 * b) := Nat.pow_le_pow_right two_pos (by omega)
      nlinarith
    omega
  have hcert : certLength (81 * b) (2 ^ (40 * b)) ≤ 12 * 2 ^ (80 * b) := by
    calc certLength (81 * b) (2 ^ (40 * b))
        ≤ 3 * (81 * b + 2 ^ (40 * b) + 1) ^ 2 := certLength_le_three_mul_sq _ _
      _ ≤ 3 * (2 * 2 ^ (40 * b)) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2)
      _ = 12 * (2 ^ (40 * b)) ^ 2 := by ring
      _ = 12 * 2 ^ (80 * b) := by rw [← pow_mul]; congr 2; ring
  have h24 : 24 < 2 ^ b := by
    calc 24 < 2 ^ 5 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right two_pos hb
  have hmul : 2 ^ (81 * b) = 2 ^ b * 2 ^ (80 * b) := by rw [← pow_add]; congr 1; omega
  rw [hmul]
  have hpos : 0 < 2 ^ (80 * b) := Nat.two_pow_pos _
  nlinarith

/-- If no circuit of size `≤ 2 ^ (40 * (200 * τ))` computes `ttBoolFun (81 * (200 * τ)) T`, then
its STV encoding at length `N_enc = 4 * 82 * (200 * τ)` is average-case hard for `2 ^ (4 * τ)`. -/
theorem stv_isAverageCaseHard_of_no_small_circuit {τ : ℕ} (hτ : 3 ≤ τ) {T : List Bool}
    (hno : ∀ c : Circuit signature (81 * (200 * τ)) 1, c.size ≤ 2 ^ (40 * (200 * τ)) →
      ∃ x : BitString (81 * (200 * τ)),
        c.eval interpretation x 0 ≠ ttBoolFun (81 * (200 * τ)) T x) :
    IsAverageCaseHard (encodedSlice (ttLang (81 * (200 * τ)) T) 81 (4 * (81 + 1) * (200 * τ)))
      (2 ^ (4 * τ)) := by
  have hblk : blockLength 81 (4 * (81 + 1) * (200 * τ)) = 200 * τ := by
    unfold blockLength; exact Nat.mul_div_cancel_left (200 * τ) (by omega)
  refine isAverageCaseHard_encodedSlice_of (M := 81) (N := 4 * (81 + 1) * (200 * τ)) (σ := 4 * τ)
    (by omega) (by rw [hblk]; omega) (by rw [hblk]; exact stv_hev_bound hτ) (by rw [hblk]; omega) ?_
  rw [hblk, slice_ttLang]
  by_contra hlt
  push Not at hlt
  have hle : complexity interpretation (single (ttBoolFun (81 * (200 * τ)) T)) ≤
      2 ^ (40 * (200 * τ)) := hlt.le
  obtain ⟨c, hcComp, hcSize⟩ := Cslib.Circuits.complexity_le_iff.mp hle
  obtain ⟨x, hx⟩ := hno c hcSize
  exact hx (congrFun (hcComp x) 0)

end NWOnTruthTable

/-! ### 4. Theorem `lemma:wig` (`oracle.tex:285-288`): `MA ⊆ ZPP^{NP}` and `BPP ⊆ ZPP^{NP}` -/

section LemmaWig

private abbrev WigQ := Bool × List Bool × List Bool

private abbrev encWigQ : WigQ ↪ List Bool :=
  encPair encBool (encPair encBits encBits)

private def decWigQ : Decoder encWigQ := .pair .bool (.pair .bits .bits)

private theorem wig_np_verifier_poly (e : ℕ) (q p : Polynomial ℕ)
    {W : List Bool × List Bool → Bool}
    (hW : ComputableInPolyTime W (encPair encBits encBits) encBool) :
    let τFn : ℕ → ℕ := fun N => 10 + e * (Nat.log 2 N + 1)
    let bNW : ℕ := 2 ^ (8 * 10 + 1)
    let seedFn : ℕ → ℕ := fun N => (bNW + 1) * τFn N
    let nFn : ℕ → ℕ := fun N => 40 * τFn N
    let SFn : ℕ → ℕ := fun N => 2 ^ (4 * τFn N)
    let V_wig (pIn : WigQ × List Bool) : Bool :=
      let tag := pIn.1.1
      let x := pIn.1.2.1
      let T := pIn.1.2.2
      let N := x.length
      let w := pIn.2
      if !tag then
        let n := nFn N
        let S := SFn N
        let cert := readCertificate n S w
        codeCheck signature n cert.1 &&
          decide (cert.2 < n + cert.1.length) &&
          decide ((S + 2) * 2 ^ n ≤ 2 * S * ttCountAgree n T cert.1 cert.2)
      else
        let y := w.take (q.eval N)
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenTT (nFn N) T (seedFn N) (τFn N - 1) (p.eval N))
          (fun _ => seedFn N) (x, y)
    ComputableInPolyTime V_wig (encPair encWigQ encBits) encBool := by
  intro τFn bNW seedFn nFn SFn V_wig
  let encD := encPair encWigQ encBits
  have hx : ComputableInPolyTime (fun p : WigQ × List Bool => p.1.2.1) encD encBits := by fun_prop
  have hT : ComputableInPolyTime (fun p : WigQ × List Bool => p.1.2.2) encD encBits := by fun_prop
  have hw : ComputableInPolyTime (fun p : WigQ × List Bool => p.2) encD encBits := by fun_prop
  have hN : ComputableInPolyTime (fun p : WigQ × List Bool => p.1.2.1.length) encD encUnary :=
    ComputableInPolyTime.length_bits.comp hx
  have hlog : ComputableInPolyTime (fun p : WigQ × List Bool => Nat.log 2 p.1.2.1.length)
      encD encUnary :=
    ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hN)
  have hτ : ComputableInPolyTime (fun u : WigQ × List Bool => τFn u.1.2.1.length)
      encD encUnary := by
    dsimp only [τFn]; fun_prop
  have hn : ComputableInPolyTime (fun u : WigQ × List Bool => nFn u.1.2.1.length)
      encD encUnary := by
    dsimp only [nFn]; fun_prop
  have hseed : ComputableInPolyTime (fun u : WigQ × List Bool => seedFn u.1.2.1.length)
      encD encUnary := by
    dsimp only [seedFn]; fun_prop
  have hov : ComputableInPolyTime (fun u : WigQ × List Bool => τFn u.1.2.1.length - 1)
      encD encUnary := by fun_prop
  have hp : ComputableInPolyTime (fun u : WigQ × List Bool => p.eval u.1.2.1.length)
      encD encUnary :=
    (ComputableInPolyTime.unary_eval p).comp hN
  have hq : ComputableInPolyTime (fun u : WigQ × List Bool => q.eval u.1.2.1.length)
      encD encUnary :=
    (ComputableInPolyTime.unary_eval q).comp hN
  have hN_le : ∀ p : WigQ × List Bool, p.1.2.1.length ≤ (encD p).length := fun p => by
    simp only [encD, encWigQ, length_encPair, encBool_apply, encBits_apply, List.length_singleton]
    omega
  have h4τ_bd : PolyBounded (fun p : WigQ × List Bool => (encD p).length)
      (fun p => 2 ^ (4 * τFn p.1.2.1.length)) := by
    have h1 : PolyBounded (fun N : ℕ => N) (fun N => 2 ^ (4 * τFn N)) := by
      dsimp only [τFn]; growth_poly
    exact h1.comp (PolyBounded.self.mono hN_le)
  have hn_bd : PolyBounded (fun p : WigQ × List Bool => (encD p).length)
      (fun p => 2 ^ nFn p.1.2.1.length) := by
    have h1 : PolyBounded (fun N : ℕ => N) (fun N => 2 ^ nFn N) := by
      dsimp only [nFn, τFn]; growth_poly
    exact h1.comp (PolyBounded.self.mono hN_le)
  have hseed_bd : PolyBounded (fun p : WigQ × List Bool => (encD p).length)
      (fun p => 2 ^ seedFn p.1.2.1.length) := by
    have h1 : PolyBounded (fun N : ℕ => N) (fun N => 2 ^ seedFn N) := by
      dsimp only [seedFn, τFn]; growth_poly
    exact h1.comp (PolyBounded.self.mono hN_le)
  -- Unary `S = 2 ^ (4 * τ)` and `2 ^ n = 2 ^ (40 * τ)`.
  obtain ⟨CS, dS, hCS⟩ := h4τ_bd.exists_le
  have hS : ComputableInPolyTime (fun u : WigQ × List Bool => SFn u.1.2.1.length)
      encD encUnary := by
    refine ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_two_pow.comp (by fun_prop))
      (bound := fun u => CS * ((encD u).length + 1) ^ dS) ?_ hCS
    have hlen := ComputableInPolyTime.encoding_length encD
    have hpow : ∀ k : ℕ, ComputableInPolyTime (fun u => ((encD u).length + 1) ^ k)
        encD encUnary := fun k => by
      induction k with
      | zero => simpa using (ComputableInPolyTime.const 1 : ComputableInPolyTime _ encD encUnary)
      | succ d ih =>
        simpa [pow_succ, Function.comp_def] using ComputableInPolyTime.unary_mul.comp
          (ComputableInPolyTime.prod ih
            (ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 1))))
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const CS).prod (hpow dS))
  obtain ⟨Cn, dn, hCn⟩ := hn_bd.exists_le
  have h2n : ComputableInPolyTime (fun u : WigQ × List Bool => 2 ^ nFn u.1.2.1.length)
      encD encUnary := by
    refine ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_two_pow.comp hn)
      (bound := fun u => Cn * ((encD u).length + 1) ^ dn) ?_ hCn
    have hlen := ComputableInPolyTime.encoding_length encD
    have hpow : ∀ k : ℕ, ComputableInPolyTime (fun u => ((encD u).length + 1) ^ k)
        encD encUnary := fun k => by
      induction k with
      | zero => simpa using (ComputableInPolyTime.const 1 : ComputableInPolyTime _ encD encUnary)
      | succ d ih =>
        simpa [pow_succ, Function.comp_def] using ComputableInPolyTime.unary_mul.comp
          (ComputableInPolyTime.prod ih
            (ComputableInPolyTime.unary_add.comp (hlen.prod (ComputableInPolyTime.const 1))))
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const Cn).prod (hpow dn))
  -- Branch 1 (`tag = false`): circuit-hardness refutation check.
  have hbranch0 : ComputableInPolyTime
      (fun p : WigQ × List Bool =>
        let n := nFn p.1.2.1.length
        let S := SFn p.1.2.1.length
        let cert := readCertificate n S p.2
        codeCheck signature n cert.1 &&
          decide (cert.2 < n + cert.1.length) &&
          decide ((S + 2) * 2 ^ n ≤ 2 * S * ttCountAgree n p.1.2.2 cert.1 cert.2))
      encD encBool := by
    have hcert := computableInPolyTime_readCertificate hn hS hw
    have hgates := hcert.fst'
    have ho := hcert.snd'
    have hchk := computableInPolyTime_codeCheck hn hgates
    have hcnt := computableInPolyTime_ttCountAgree hn hT hgates ho hn_bd
    have hlenG : ComputableInPolyTime
        (fun p : WigQ × List Bool => (readCertificate (nFn p.1.2.1.length)
          (SFn p.1.2.1.length) p.2).1.length) encD encUnary :=
      (ComputableInPolyTime.length_list encGate).comp hgates
    have holt : ComputableInPolyTime
        (fun u : WigQ × List Bool =>
          decide ((readCertificate (nFn u.1.2.1.length) (SFn u.1.2.1.length) u.2).2 <
            nFn u.1.2.1.length +
              (readCertificate (nFn u.1.2.1.length) (SFn u.1.2.1.length) u.2).1.length))
        encD encBool :=
      ComputableInPolyTime.binary_lt' ho
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add.comp (hn.prod hlenG)))
    have hlhs : ComputableInPolyTime
        (fun u : WigQ × List Bool => (SFn u.1.2.1.length + 2) * 2 ^ nFn u.1.2.1.length)
        encD encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add.comp (hS.prod (ComputableInPolyTime.const 2))).prod h2n)
    have hrhs : ComputableInPolyTime
        (fun u : WigQ × List Bool =>
          2 * SFn u.1.2.1.length * ttCountAgree (nFn u.1.2.1.length) u.1.2.2
            (readCertificate (nFn u.1.2.1.length) (SFn u.1.2.1.length) u.2).1
            (readCertificate (nFn u.1.2.1.length) (SFn u.1.2.1.length) u.2).2)
        encD encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hS)).prod hcnt)
    have hineq : ComputableInPolyTime
        (fun p : WigQ × List Bool =>
          decide ((SFn p.1.2.1.length + 2) * 2 ^ nFn p.1.2.1.length ≤
            2 * SFn p.1.2.1.length * ttCountAgree (nFn p.1.2.1.length) p.1.2.2
              (readCertificate (nFn p.1.2.1.length) (SFn p.1.2.1.length) p.2).1
              (readCertificate (nFn p.1.2.1.length) (SFn p.1.2.1.length) p.2).2))
        encD encBool :=
      ComputableInPolyTime.unary_le' hlhs hrhs
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hchk.prod holt)).prod hineq)
  -- Branch 2 (`tag = true`): derandomized Merlin–Arthur verification via `seedDecider`.
  have hbranch1 : ComputableInPolyTime
      (fun u : WigQ × List Bool =>
        let N := u.1.2.1.length
        let y := u.2.take (q.eval N)
        seedDecider (fun (v : (List Bool × List Bool) × List Bool) => W (v.1.1, v.1.2 ++ v.2))
          (fun _ => nwGenTT (nFn N) u.1.2.2 (seedFn N) (τFn N - 1) (p.eval N))
          (fun _ => seedFn N) (u.1.2.1, y))
      encD encBool := by
    let Vwrap : (WigQ × List Bool) × List Bool → Bool :=
      fun v => W (v.1.1.2.1, v.1.2.take (q.eval v.1.1.2.1.length) ++ v.2)
    have hVwrap : ComputableInPolyTime Vwrap (encPair encD encBits) encBool := by
      have h1 : ComputableInPolyTime (fun v : (WigQ × List Bool) × List Bool => v.1.1.2.1)
          (encPair encD encBits) encBits := hx.comp (ComputableInPolyTime.fst encD encBits)
      have hy : ComputableInPolyTime
          (fun v : (WigQ × List Bool) × List Bool => v.1.2.take (q.eval v.1.1.2.1.length))
          (encPair encD encBits) encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (hw.comp (ComputableInPolyTime.fst encD encBits))
          (hq.comp (ComputableInPolyTime.fst encD encBits))
      have happ : ComputableInPolyTime
          (fun v : (WigQ × List Bool) × List Bool => v.1.2.take (q.eval v.1.1.2.1.length) ++ v.2)
          (encPair encD encBits) encBits :=
        ComputableInPolyTime.bitsAppend hy (ComputableInPolyTime.snd encD encBits)
      exact hW.comp (h1.prod happ)
    let Gwrap : (WigQ × List Bool) → List Bool → List Bool :=
      fun u s => nwGenTT (nFn u.1.2.1.length) u.1.2.2 (seedFn u.1.2.1.length)
        (τFn u.1.2.1.length - 1) (p.eval u.1.2.1.length) s
    have hgen : ComputableInPolyTime (fun v : (WigQ × List Bool) × List Bool => Gwrap v.1 v.2)
        (encPair encD encBits) encBits :=
      computableInPolyTime_nwGenTT hn hT hseed hov hp hseed_bd hn_bd
    have hsd := computableInPolyTime_seedDecider hVwrap hgen hseed hseed_bd
    exact hsd.of_enc_eq fun u => rfl
  unfold V_wig
  have htag : ComputableInPolyTime (fun p : WigQ × List Bool => !p.1.1) encD encBool := by
    have : ComputableInPolyTime (fun p : WigQ × List Bool => p.1.1) encD encBool := by fun_prop
    exact ComputableInPolyTime.bool_not.comp this
  exact ComputableInPolyTime.ite' htag hbranch0 hbranch1

/-- **Theorem `lemma:wig` (`oracle.tex:285-288`, Goldreich–Zuckerman)**: `MA ⊆ ZPP^{NP}`. -/
theorem MA_subset_ZPPWithNP {α : Type} (enc : α ↪ List Bool) : MA enc ⊆ ZPPWithNP enc := by
  classical
  rintro A hA
  obtain ⟨q, p, V, hV, hMA⟩ := mem_MA.mp hA
  obtain ⟨W, hW, hWV⟩ := hV.exists_pair_bool_extension
  -- Build the pair verifier `W_pair ((x, y), r) = W (x, y ++ r)` and its circuit complexity bound.
  let W_pair : (List Bool × List Bool) × List Bool → Bool := fun u => W (u.1.1, u.1.2 ++ u.2)
  have hW_pair : ComputableInPolyTime W_pair (encPair (encPair encBits encBits) encBits) encBool :=
    hW.comp (ComputableInPolyTime.prod (by fun_prop)
      (ComputableInPolyTime.bitsAppend (by fun_prop) (by fun_prop)))
  obtain ⟨L', hL', hWL'⟩ := PPoly.exists_of_polyTime hW_pair
  set Tc : ℕ → ℕ := fun N =>
    complexity interpretation (single (L'.slice (4 * N + 2 * q.eval N + 3 + p.eval N)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 4 * N + 2 * q.eval N + 3 + p.eval N) (by fun_prop)
  set B : ℕ → ℕ := fun N => p.eval N + Tc N + 5 with hB
  have hBpoly : PolynomiallyBounded B := by simp only [hB]; fun_prop
  obtain ⟨e, he⟩ := hBpoly.exists_clog_le_mul_log
  let τFn : ℕ → ℕ := fun N => 10 + e * (Nat.log 2 N + 1)
  let bNW : ℕ := 2 ^ (8 * 10 + 1)
  let seedFn : ℕ → ℕ := fun N => (bNW + 1) * τFn N
  let nFn : ℕ → ℕ := fun N => 40 * τFn N
  let SFn : ℕ → ℕ := fun N => 2 ^ (4 * τFn N)
  -- Combined NP oracle `O_wig` answering both circuit-hardness refutation (`tag = false`) and
  -- derandomized Merlin–Arthur verification (`tag = true`).
  let V_wig (pIn : WigQ × List Bool) : Bool :=
    let tag := pIn.1.1
    let x := pIn.1.2.1
    let T := pIn.1.2.2
    let N := x.length
    let w := pIn.2
    if !tag then
      let n := nFn N
      let S := SFn N
      let cert := readCertificate n S w
      codeCheck signature n cert.1 &&
        decide (cert.2 < n + cert.1.length) &&
        decide ((S + 2) * 2 ^ n ≤ 2 * S * ttCountAgree n T cert.1 cert.2)
    else
      let y := w.take (q.eval N)
      seedDecider (fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
        (fun _ => nwGenTT (nFn N) T (seedFn N) (τFn N - 1) (p.eval N))
        (fun _ => seedFn N) (x, y)
  have hV_wig_poly : ComputableInPolyTime V_wig (encPair encWigQ encBits) encBool :=
    wig_np_verifier_poly e q p hW
  -- Polynomial witness length upper-bounding both `certLength (nFn N) (SFn N)` and `q.eval N`.
  have h4τ_poly : PolyBounded (fun N : ℕ => N) (fun N => 2 ^ (4 * τFn N)) := by
    dsimp only [τFn]; growth_poly
  obtain ⟨CS, dS, hCS⟩ := h4τ_poly.exists_le
  have h40τ_poly : PolyBounded (fun N : ℕ => N) (fun N => 2 ^ (40 * τFn N)) := by
    dsimp only [τFn]; growth_poly
  obtain ⟨CT, dT, hCT⟩ := h40τ_poly.exists_le
  let pS : Polynomial ℕ := Polynomial.C CS * (Polynomial.X + Polynomial.C 1) ^ dS
  let pWit : Polynomial ℕ :=
    Polynomial.C 3 * (Polynomial.C 40 * (Polynomial.C 10 + Polynomial.C e * (Polynomial.X +
      Polynomial.C 1)) + pS + Polynomial.C 1) ^ 2 + q + Polynomial.C 1
  have hcert_le_pWit : ∀ N, certLength (nFn N) (SFn N) ≤ pWit.eval N := fun N => by
    have hlog_le : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
    have hτ_le : τFn N ≤ 10 + e * (N + 1) := by dsimp only [τFn]; gcongr
    have hS_le : SFn N ≤ pS.eval N := by
      simpa [SFn, pS] using hCS N
    have h1 := certLength_le_three_mul_sq (nFn N) (SFn N)
    have h2 : nFn N + SFn N + 1 ≤ 40 * (10 + e * (N + 1)) + pS.eval N + 1 := by
      dsimp only [nFn]; omega
    have h3 : 3 * (nFn N + SFn N + 1) ^ 2 ≤
        3 * (40 * (10 + e * (N + 1)) + pS.eval N + 1) ^ 2 :=
      Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2 2)
    have hev : pWit.eval N =
        3 * (40 * (10 + e * (N + 1)) + pS.eval N + 1) ^ 2 + q.eval N + 1 := by
      simp [pWit]
    omega
  have hq_le_pWit : ∀ N, q.eval N ≤ pWit.eval N := fun N => by simp [pWit]; omega
  let O_raw : Set WigQ :=
    { u | ∃ w : List Bool, w.length = pWit.eval (encWigQ u).length ∧ V_wig (u, w) = true }
  have hO_raw_NP : O_raw ∈ NP encWigQ := ⟨pWit, V_wig, hV_wig_poly, fun _ => Iff.rfl⟩
  let O : Set (List Bool) := encWigQ '' O_raw
  have hO_NP : O ∈ NP encBits := mem_NP_image decWigQ hO_raw_NP
  have hmem_O_iff : ∀ u : WigQ, encWigQ u ∈ O ↔ u ∈ O_raw := fun u =>
    ⟨fun ⟨u', hu', heq⟩ => encWigQ.injective heq ▸ hu', fun hu => ⟨u, hu, rfl⟩⟩
  have hlen_x_le : ∀ u : WigQ, u.2.1.length ≤ (encWigQ u).length := fun u => by
    simp only [encWigQ, length_encPair, encBool_apply, encBits_apply, List.length_singleton]
    omega
  have hpoly_mono : ∀ {a b : ℕ}, a ≤ b → pWit.eval a ≤ pWit.eval b := fun hab => by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
  -- Exact characterizations of Query 1 (`tag = false`) and Query 2 (`tag = true`).
  have hq1_iff : ∀ (x T : List Bool),
      encWigQ (false, x, T) ∈ O ↔ ¬ StrongAvgHard (nFn x.length) (SFn x.length)
        (ttBoolFun (nFn x.length) T) := by
    intro x T
    rw [hmem_O_iff, not_strongAvgHard_iff_exists_cert]
    constructor
    · rintro ⟨w, -, hVw⟩
      simp only [V_wig, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hVw
      obtain ⟨⟨hchk, ho⟩, hge⟩ := hVw
      set cert := readCertificate (nFn x.length) (SFn x.length) w
      have hlenG : cert.1.length ≤ SFn x.length := length_readCertificate_le _ _ _
      have hcode : Program.IsCodeFrom signature (nFn x.length) 0 cert.1 :=
        codeCheck_eq_true_iff.mp hchk
      have hgates : ∀ g ∈ cert.1, ∀ i ∈ g.2, i ≤ nFn x.length + SFn x.length := by
        intro g hg i hi
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
        have := (hcode.getElem j hj).2 i hi
        omega
      refine ⟨certificate (nFn x.length) (SFn x.length) cert.1 cert.2,
        length_certificate hlenG (by omega) hgates, ?_⟩
      have hread := readCertificate_certificate_append (n := nFn x.length) (s := SFn x.length)
        (output := cert.2) hcode hlenG (by omega) []
      simp only [List.append_nil] at hread
      rw [hread]
      exact ⟨hchk, ho, hge⟩
    · rintro ⟨w0, -, hchk, ho, hge⟩
      set n := nFn x.length
      set S := SFn x.length
      set cert := readCertificate n S w0
      change codeCheck signature n cert.1 = true at hchk
      change cert.2 < n + cert.1.length at ho
      change (S + 2) * 2 ^ n ≤ 2 * S * ttCountAgree n T cert.1 cert.2 at hge
      have hlenG : cert.1.length ≤ S := length_readCertificate_le n S w0
      have hcode : Program.IsCodeFrom signature n 0 cert.1 := codeCheck_eq_true_iff.mp hchk
      have hgates : ∀ g ∈ cert.1, ∀ i ∈ g.2, i ≤ n + S := by
        intro g hg i hi
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
        have := (hcode.getElem j hj).2 i hi
        omega
      have hle : certLength n S ≤ pWit.eval (encWigQ (false, x, T)).length :=
        (hcert_le_pWit x.length).trans (hpoly_mono (hlen_x_le (false, x, T)))
      let w1 := certificate n S cert.1 cert.2
      have hw1 : w1.length = certLength n S := length_certificate hlenG (by omega) hgates
      let extra := List.replicate (pWit.eval (encWigQ (false, x, T)).length - w1.length) false
      refine ⟨w1 ++ extra, by rw [List.length_append, List.length_replicate, hw1]; omega, ?_⟩
      simp only [V_wig, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have hread : readCertificate n S (w1 ++ extra) = (cert.1, cert.2) :=
        readCertificate_certificate_append (n := n) (s := S) (output := cert.2) hcode hlenG
          (by omega) extra
      rw [hread]
      exact ⟨⟨hchk, ho⟩, hge⟩
  have hq2_iff : ∀ (x T : List Bool),
      encWigQ (true, x, T) ∈ O ↔
        ∃ y : List Bool, y.length = q.eval x.length ∧
          seedDecider (fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
            (fun _ => nwGenTT (nFn x.length) T (seedFn x.length) (τFn x.length - 1)
              (p.eval x.length))
            (fun _ => seedFn x.length) (x, y) = true := by
    intro x T
    rw [hmem_O_iff]
    constructor
    · rintro ⟨w, hw, hVw⟩
      simp only [V_wig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVw
      have hqle : q.eval x.length ≤ w.length :=
        hw ▸ (hq_le_pWit x.length).trans (hpoly_mono (hlen_x_le (true, x, T)))
      exact ⟨w.take (q.eval x.length), by simp [List.length_take, hqle], hVw⟩
    · rintro ⟨y, hy, hsd⟩
      have hqle : q.eval x.length ≤ pWit.eval (encWigQ (true, x, T)).length :=
        (hq_le_pWit x.length).trans (hpoly_mono (hlen_x_le (true, x, T)))
      let pad := List.replicate (pWit.eval (encWigQ (true, x, T)).length - y.length) false
      refine ⟨y ++ pad, by rw [List.length_append, List.length_replicate, hy]; omega, ?_⟩
      simp only [V_wig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      exact hsd
  -- Random-string length polynomial `pRand.eval N ≥ 2 ^ (40 * τFn N)`.
  let pRand : Polynomial ℕ := Polynomial.C CT * (Polynomial.X + Polynomial.C 1) ^ dT
  have h2n_le_pRand : ∀ N, 2 ^ nFn N ≤ pRand.eval N := fun N => by
    simpa [nFn, pRand] using hCT N
  -- `ZPP^O` oracle program: slice `T = r.take (2 ^ nFn |enc a|)`, check hardness with Query 1,
  -- then decide via Query 2.
  let prog (x : α × List Bool) : WordQueryComp Unit (Option Bool) := do
    let T := x.2.take (2 ^ nFn (enc x.1).length)
    let bad ← queryBit (encWigQ (false, enc x.1, T))
    if bad then pure none
    else Option.some <$> queryBit (encWigQ (true, enc x.1, T))
  let Vz (x : α × List Bool) : Option Bool :=
    OracleComp.interpret (m := Id) (languageOracle O) (prog x)
  have hppt : IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x)) := by
    let encIn := encPair enc encBits
    have hx : ComputableInPolyTime (fun x : α × List Bool => enc x.1) encIn encBits :=
      ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
    have hN : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length) encIn encUnary :=
      ComputableInPolyTime.length_bits.comp hx
    have hlog : ComputableInPolyTime (fun x : α × List Bool => Nat.log 2 (enc x.1).length)
        encIn encUnary :=
      ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.unary_to_binary.comp hN)
    have hτ : ComputableInPolyTime (fun x : α × List Bool => τFn (enc x.1).length)
        encIn encUnary := by dsimp only [τFn]; fun_prop
    have hn : ComputableInPolyTime (fun x : α × List Bool => nFn (enc x.1).length)
        encIn encUnary := by dsimp only [nFn]; fun_prop
    have h2n : ComputableInPolyTime (fun x : α × List Bool => 2 ^ nFn (enc x.1).length)
        encIn encUnary := by
      refine ComputableInPolyTime.binary_to_unary_bounded
        (ComputableInPolyTime.binary_two_pow.comp hn)
        (bound := fun x => pRand.eval (enc x.1).length)
        ((ComputableInPolyTime.unary_eval pRand).comp hN) fun x => h2n_le_pRand _
    have hT : ComputableInPolyTime (fun x : α × List Bool => x.2.take (2 ^ nFn (enc x.1).length))
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) h2n
    have hq1P : ComputableInPolyTime
        (fun x : α × List Bool => encWigQ (false, enc x.1, x.2.take (2 ^ nFn (enc x.1).length)))
        encIn encBits :=
      ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.const false).prod (hx.prod hT))
    have hq2P : ComputableInPolyTime
        (fun z : (α × List Bool) × Bool =>
          encWigQ (true, enc z.1.1, z.1.2.take (2 ^ nFn (enc z.1.1).length)))
        (encPair encIn encBool) encBits :=
      ComputableInPolyTime.encoding_comp
        ((ComputableInPolyTime.const true).prod
          ((hx.comp (ComputableInPolyTime.fst encIn encBool)).prod
            (hT.comp (ComputableInPolyTime.fst encIn encBool))))
    have hsome : ComputableInPolyTime (Option.some : Bool → Option Bool) encBool
        (encOption encBool) := by fun_prop
    have hbranch : IsOraclePPTOn (encPair encIn encBool) (encOption encBool)
        (fun z =>
          if z.2 then pure none
          else Option.some <$> OracleComp.interpret ProbOracleComp.query
            (queryBit (encWigQ (true, enc z.1.1, z.1.2.take (2 ^ nFn (enc z.1.1).length))))) :=
      (IsOraclePPTOn.ite (condition := fun z : (α × List Bool) × Bool => z.2 = true)
        (ComputableInPolyTime.snd encIn encBool)
        (ComputableInPolyTime.const (none : Option Bool)).isOraclePPTOn
        ((isOraclePPTOn_queryBit hq2P).map hsome)).congr fun z St oracle s => by
          by_cases hz : z.2 = true <;> simp [hz]
    refine (IsOraclePPTOn.bind_with
        (second := fun x bad =>
          if bad then pure none
          else Option.some <$> OracleComp.interpret ProbOracleComp.query
            (queryBit (encWigQ (true, enc x.1, x.2.take (2 ^ nFn (enc x.1).length)))))
        (isOraclePPTOn_queryBit hq1P) hbranch).congr fun x St oracle s => ?_
    refine congrArg (fun c => ProbOracleComp.runWith oracle c s) ?_
    unfold prog
    rw [OracleComp.interpret_bind]
    refine congrArg (fun f => OracleComp.interpret ProbOracleComp.query _ >>= f)
      (funext fun bad => ?_)
    cases bad <;> simp [OracleComp.interpret_map, OracleComp.interpret_pure]
  refine mem_ZPPWithNP.mpr ⟨O, hO_NP, pRand, Vz, ⟨prog, hppt, fun _ => rfl⟩, fun a => ?_⟩
  set N := (enc a).length
  have hVz_eval : ∀ r : Fin (pRand.eval N) → Bool,
      let T := (List.ofFn r).take (2 ^ nFn N)
      Vz (a, List.ofFn r) =
        if decide (encWigQ (false, enc a, T) ∈ O) then none
        else some (decide (encWigQ (true, enc a, T) ∈ O)) := by
    intro r
    unfold Vz prog
    dsimp only [N]
    rw [OracleComp.interpret_bind, interpret_queryBit]
    cases decide (encWigQ (false, enc a, (List.ofFn r).take (2 ^ nFn (enc a).length)) ∈ O)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change Option.some (OracleComp.interpret (m := Id) (languageOracle O) (queryBit _)) = _
      rw [interpret_queryBit]
    · rfl
  -- Bounded-error derandomization holds for every `y` of length `q.eval N` whenever `T` is hard.
  have hderand : ∀ (T : List Bool),
      StrongAvgHard (nFn N) (SFn N) (ttBoolFun (nFn N) T) →
      ∀ (y : List Bool) (hy : y.length = q.eval N) (ans : Bool),
        BoundedErrorAt enc p (fun z => V (z.1, y ++ z.2)) a ans →
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenTT (nFn N) T (seedFn N) (τFn N - 1) (p.eval N))
          (fun _ => seedFn N) (enc a, y) = ans := by
    intro T hT y hy ans hans
    have hτ3 : 3 ≤ τFn N := by dsimp only [τFn]; omega
    have hBτ : 8 * (p.eval N + Tc N + 5) ≤ 2 ^ τFn N := by
      dsimp only [τFn]; rw [pow_add]
      exact Nat.mul_le_mul (by norm_num)
        ((Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (he N)))
    have hhard : IsAverageCaseHard (ttBoolFun (10 * (4 * τFn N)) T) (2 ^ (4 * τFn N)) := by
      have heq : 10 * (4 * τFn N) = nFn N := by dsimp only [nFn]; ring
      rw [heq]
      exact hT.isAverageCaseHard (Nat.two_pow_pos _)
    have htest : complexity interpretation
        (single (fun r : BitString (p.eval N) => W (enc a, y ++ List.ofFn r))) ≤ Tc N + 2 := by
      have hlen_f : (frame (encPair encBits encBits (enc a, y))).length =
          4 * N + 2 * q.eval N + 3 := by
        simp only [length_frame, length_encPair, encBits_apply, hy]; omega
      have hsub := complexity_le_of_append_take L' (frame (encPair encBits encBits (enc a, y)))
        le_rfl (f := fun r : BitString (p.eval N) => W (enc a, y ++ List.ofFn r)) fun r => by
          rw [List.take_of_length_le (by simp)]
          simpa [W_pair, encPair_apply, encBits_apply] using hWL' ((enc a, y), List.ofFn r)
      rwa [hlen_f] at hsub
    have hacc_eq : acceptCount (fun (u : (List Bool × List Bool) × List Bool) =>
        W (u.1.1, u.1.2 ++ u.2)) (enc a, y) (p.eval N) =
        acceptCount (fun z => V (z.1, y ++ z.2)) a (p.eval N) := by
      unfold acceptCount
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      simp [hWV]
    have hgf : ∀ u : BitString (10 * (4 * τFn N)),
        ttEval (10 * (4 * τFn N)) T (List.ofFn u) = ttBoolFun (10 * (4 * τFn N)) T u :=
      ttEval_ofFn (10 * (4 * τFn N)) T
    have hres := seedDecider_nwGen_eq_of_isAverageCaseHard (c := 10) (τ := τFn N)
      (V := fun (u : (List Bool × List Bool) × List Bool) => W (u.1.1, u.1.2 ++ u.2))
      (x := (enc a, y)) (m := p.eval N) (Tc := Tc N) (ans := ans)
      (g := ttEval (10 * (4 * τFn N)) T) (f := ttBoolFun (10 * (4 * τFn N)) T)
      (by omega) hτ3 hBτ hhard hgf htest
      (fun ht => by rw [hacc_eq]; exact boundedErrorAt_true_iff.1 (ht ▸ hans))
      (fun hf => by rw [hacc_eq]; exact boundedErrorAt_false_iff.1 (hf ▸ hans))
    have hnw : (fun _ : List Bool × List Bool =>
          nwGenTT (nFn N) T (seedFn N) (τFn N - 1) (p.eval N)) =
        (fun _ => listGenerator (ttEval (nFn N) T) (nFn N)
          ((greedyMasks (seedFn N) (nFn N) (τFn N - 1)).take (p.eval N))) := rfl
    rw [hnw]
    simpa only [seedFn, bNW, show 10 * (4 * τFn N) = nFn N by dsimp only [nFn]; ring] using hres
  constructor
  · -- Zero-error soundness.
    intro r b hb
    rw [hVz_eval r] at hb
    by_cases hbad : decide (encWigQ (false, enc a, (List.ofFn r).take (2 ^ nFn N)) ∈ O) = true
    · rw [hbad] at hb; simp at hb
    · rw [Bool.eq_false_iff.mpr hbad] at hb
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have hhard : StrongAvgHard (nFn N) (SFn N)
          (ttBoolFun (nFn N) ((List.ofFn r).take (2 ^ nFn N))) :=
        by_contra fun hnot => hbad (decide_eq_true ((hq1_iff _ _).mpr hnot))
      rw [decide_eq_true_eq, hq2_iff]
      constructor
      · rintro ⟨y, hy, hsd⟩
        by_contra haA
        have hfalse := (hMA a).2 haA (BitString.ofList (q.eval N) y)
        rw [BitString.ofFn_ofList hy] at hfalse
        have hsdF := hderand _ hhard y hy false hfalse
        exact Bool.noConfusion (hsdF.symm.trans hsd)
      · intro haA
        obtain ⟨y, hy⟩ := (hMA a).1 haA
        exact ⟨List.ofFn y, List.length_ofFn,
          hderand _ hhard (List.ofFn y) List.length_ofFn true hy⟩
  · -- Success probability ≥ 1/2 via `BitString.card_filter_take` + `card_strongAvgHard_ge_half`.
    have hcard_eq : #{r : Fin (pRand.eval N) → Bool | (Vz (a, List.ofFn r)).isSome = true} =
        #{r : Fin (pRand.eval N) → Bool |
          StrongAvgHard (nFn N) (SFn N) (ttBoolFun (nFn N) ((List.ofFn r).take (2 ^ nFn N)))} := by
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      rw [hVz_eval r]
      by_cases h : StrongAvgHard (nFn N) (SFn N)
        (ttBoolFun (nFn N) ((List.ofFn r).take (2 ^ nFn N)))
      · rw [decide_eq_false (fun hm => ((hq1_iff _ _).mp hm) h)]; simp [h]
      · rw [decide_eq_true ((hq1_iff _ _).mpr h)]; simp [h]
    unfold acceptCount
    rw [hcard_eq, BitString.card_filter_take (h2n_le_pRand N)
      (fun u => StrongAvgHard (nFn N) (SFn N) (ttBoolFun (nFn N) u))]
    have hhalf := card_strongAvgHard_ge_half (τ := τFn N) (by dsimp only [τFn]; omega)
    calc 2 ^ pRand.eval N = 2 ^ (pRand.eval N - 2 ^ nFn N) * 2 ^ 2 ^ nFn N := by
            rw [← pow_add, Nat.sub_add_cancel (h2n_le_pRand N)]
      _ ≤ 2 ^ (pRand.eval N - 2 ^ nFn N) * (2 * #{r : Fin (2 ^ nFn N) → Bool |
              StrongAvgHard (nFn N) (SFn N) (ttBoolFun (nFn N) (List.ofFn r))}) :=
            Nat.mul_le_mul_left _ hhalf
      _ = 2 * (2 ^ (pRand.eval N - 2 ^ nFn N) * #{r : Fin (2 ^ nFn N) → Bool |
              StrongAvgHard (nFn N) (SFn N) (ttBoolFun (nFn N) (List.ofFn r))}) := by ring

/-- Corollary of `lemma:wig`: `BPP ⊆ ZPP^{NP}` (`oracle.tex:283`). -/
theorem BPP_subset_ZPPWithNP {α : Type} (enc : α ↪ List Bool) : BPP enc ⊆ ZPPWithNP enc :=
  BPP_subset_MA.trans (MA_subset_ZPPWithNP enc)

end LemmaWig

end Papers.arxiv_2512_09374
