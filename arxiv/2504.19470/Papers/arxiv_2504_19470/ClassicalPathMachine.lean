module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.DistDefs

import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
public import Papers.arxiv_2504_19470.OraclePathSum

/-!
# Polynomial-Space Feynman Path-Sum Machine Infrastructure

This module constructs the generic structured polynomial-space oracle machine builder
(`mkStructuredOracleSpaceMachine`) and the reusable incremental Feynman path-sum evaluator
(`pathEvalStep`, `execPathEval_full_spec`, `pathEvalStep_preserves_inv`) over
`Papers.arxiv_2504_19470.OraclePathSum`.

## Main definitions

* `Papers.arxiv_2504_19470.bitsOfNat`: `k`-bit little-endian list of a natural number.
* `Papers.arxiv_2504_19470.mkStructuredOracleSpaceMachine`: generic structured-state
  polynomial-space classical oracle machine builder.
* `Papers.arxiv_2504_19470.pathEvalStep`, `Papers.arxiv_2504_19470.execPathEval`:
  incremental Feynman path-sum transition and execution engine.

## Main results

* `Papers.arxiv_2504_19470.sum_range_two_pow_bitsOfNat`: bijection between `Finset.range (2^k)`
  and `k`-bit strings.
* `Papers.arxiv_2504_19470.execPathEval_full_spec`: exact correctness of the incremental
  path-sum evaluator against `realOracleAcceptGap`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### Generic `OracleSpaceMachine` Helpers -/

theorem OracleSpaceMachine.runSteps_mono (M : OracleSpaceMachine) (O : ClassicalOracle)
    (x : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {mem : List Bool} {b : Bool}
    (h : M.runSteps O x t₁ mem = some b) : M.runSteps O x t₂ mem = some b := by
  induction t₁ generalizing t₂ mem with
  | zero => simp [OracleSpaceMachine.runSteps_zero] at h
  | succ t₁ ih =>
    obtain ⟨t₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t₂ by omega)
    simp only [OracleSpaceMachine.runSteps_succ] at h ⊢
    cases hstep : M.step (x, mem) with
    | halt r => rw [hstep] at h; exact h
    | next mem' => rw [hstep] at h; exact ih (by omega) h
    | query q m0 m1 => rw [hstep] at h; exact ih (by omega) h

/-- Clamp an `OracleSpaceAction` so emitted memories and queries have length `≤ bound`. -/
@[expose] def clampAction (bound : ℕ) : OracleSpaceAction → OracleSpaceAction
  | .halt b => .halt b
  | .next m => if m.length ≤ bound then .next m else .halt false
  | .query q m0 m1 =>
    if q.length ≤ bound ∧ m0.length ≤ bound ∧ m1.length ≤ bound then .query q m0 m1
    else .halt false

private theorem clampAction_eq_self {bound : ℕ} {a : OracleSpaceAction}
    (ha : match a with
      | .next m => m.length ≤ bound
      | .query q m0 m1 => q.length ≤ bound ∧ m0.length ≤ bound ∧ m1.length ≤ bound
      | .halt _ => True) :
    clampAction bound a = a := by
  cases a with
  | halt b => rfl
  | next m => simp only [clampAction, ha, ↓reduceIte]
  | query q m0 m1 =>
    rcases ha with ⟨h1, h2, h3⟩
    simp [clampAction, h1, h2, h3]

theorem computableInPolyTime_oracleSpaceAction_next {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => OracleSpaceAction.next (f a)) enc encOracleSpaceAction :=
  ((ComputableInPolyTime.sumInl encBits
    (encSum (encPair encBits (encPair encBits encBits)) encBool)).comp hf).of_enc_eq fun _ => rfl

theorem computableInPolyTime_oracleSpaceAction_query {α : Type} {enc : α ↪ List Bool}
    {q m0 m1 : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits)
    (hm0 : ComputableInPolyTime m0 enc encBits)
    (hm1 : ComputableInPolyTime m1 enc encBits) :
    ComputableInPolyTime (fun a => OracleSpaceAction.query (q a) (m0 a) (m1 a))
      enc encOracleSpaceAction :=
  ((ComputableInPolyTime.sumInr encBits
      (encSum (encPair encBits (encPair encBits encBits)) encBool)).comp
    ((ComputableInPolyTime.sumInl (encPair encBits (encPair encBits encBits)) encBool).comp
      (hq.prod (hm0.prod hm1)))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_oracleSpaceAction_halt {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => OracleSpaceAction.halt (b a)) enc encOracleSpaceAction :=
  ((ComputableInPolyTime.sumInr encBits
      (encSum (encPair encBits (encPair encBits encBits)) encBool)).comp
    ((ComputableInPolyTime.sumInr (encPair encBits (encPair encBits encBits)) encBool).comp
      hb)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_clampAction :
    ComputableInPolyTime (fun p : ℕ × OracleSpaceAction => clampAction p.1 p.2)
      (encPair encUnary encOracleSpaceAction) encOracleSpaceAction := by
  let encQ := encPair encBits (encPair encBits encBits)
  have hnext : ComputableInPolyTime
      (fun p : ℕ × List Bool => clampAction p.1 (.next p.2))
      (encPair encUnary encBits) encOracleSpaceAction := by
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ p.1))
        (encPair encUnary encBits) encBool := by fun_prop
    exact (hcond.ite'
      (computableInPolyTime_oracleSpaceAction_next (ComputableInPolyTime.snd encUnary encBits))
      (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const false))).of_enc_eq
        fun p => by simp [clampAction]
  have hquery : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool × List Bool) =>
        clampAction p.1 (.query p.2.1 p.2.2.1 p.2.2.2))
      (encPair encUnary encQ) encOracleSpaceAction := by
    have h1 : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) => decide (p.2.1.length ≤ p.1))
        (encPair encUnary encQ) encBool := by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) => decide (p.2.2.1.length ≤ p.1))
        (encPair encUnary encQ) encBool := by fun_prop
    have h3 : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) => decide (p.2.2.2.length ≤ p.1))
        (encPair encUnary encQ) encBool := by fun_prop
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) =>
          decide (p.2.1.length ≤ p.1) && (decide (p.2.2.1.length ≤ p.1) &&
            decide (p.2.2.2.length ≤ p.1)))
        (encPair encUnary encQ) encBool := by fun_prop
    have hq0 : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) => p.2.1)
        (encPair encUnary encQ) encBits := by fun_prop
    have hq1 : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) => p.2.2.1)
        (encPair encUnary encQ) encBits := by fun_prop
    have hq2 : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool × List Bool) => p.2.2.2)
        (encPair encUnary encQ) encBits := by fun_prop
    exact (hcond.ite'
      (computableInPolyTime_oracleSpaceAction_query hq0 hq1 hq2)
      (computableInPolyTime_oracleSpaceAction_halt (ComputableInPolyTime.const false))).of_enc_eq
        fun p => by simp [clampAction]
  have hhalt : ComputableInPolyTime
      (fun p : ℕ × Bool => clampAction p.1 (.halt p.2))
      (encPair encUnary encBool) encOracleSpaceAction :=
    computableInPolyTime_oracleSpaceAction_halt (by fun_prop)
  have hright := ComputableInPolyTime.sumElimSnd (ea := encQ) (eb := encBool) (eg := encUnary)
    (ed := encOracleSpaceAction)
    (left := fun b q => clampAction b (.query q.1 q.2.1 q.2.2))
    (right := fun b r => clampAction b (.halt r)) hquery hhalt
  have hall := ComputableInPolyTime.sumElimSnd (ea := encBits) (eb := encSum encQ encBool)
    (eg := encUnary) (ed := encOracleSpaceAction)
    (left := fun b m => clampAction b (.next m))
    (right := fun b s => s.elim (fun q => clampAction b (.query q.1 q.2.1 q.2.2))
      (fun r => clampAction b (.halt r)))
    hnext hright
  have hconv : ComputableInPolyTime
      (fun p : ℕ × OracleSpaceAction =>
        (p.1, match p.2 with
          | .next m => Sum.inl m
          | .query q m0 m1 => Sum.inr (Sum.inl (q, m0, m1))
          | .halt b => Sum.inr (Sum.inr b)))
      (encPair encUnary encOracleSpaceAction)
      (encPair encUnary (encSum encBits (encSum encQ encBool))) :=
    (ComputableInPolyTime.id' (encIn := encPair encUnary encOracleSpaceAction)).of_enc_eq
      fun ⟨_, a⟩ => by
        cases a <;> simp [encPair_apply, encOracleSpaceAction_next, encOracleSpaceAction_query,
          encOracleSpaceAction_halt, encQ]
  refine (hall.comp hconv).of_enc_eq fun p => ?_
  rcases p with ⟨b, a⟩
  cases a <;> rfl

/-- Structured transition outcome on state type `S`. -/
inductive StructuredAction (S : Type) where
  | next (s : S)
  | query (q : List Bool) (s0 s1 : S)
  | halt (b : Bool)

/-- Convert a `StructuredAction S` into an `OracleSpaceAction` via encoding `encS`. -/
@[expose] def StructuredAction.toRaw {S : Type} (encS : S ↪ List Bool) :
    StructuredAction S → OracleSpaceAction
  | .next s => .next (encS s)
  | .query q s0 s1 => .query q (encS s0) (encS s1)
  | .halt b => .halt b

theorem StructuredAction.toRaw_next {S : Type} (encS : S ↪ List Bool) (s : S) :
    (StructuredAction.next s).toRaw encS = .next (encS s) := rfl

theorem StructuredAction.toRaw_query {S : Type} (encS : S ↪ List Bool) (q : List Bool)
    (s0 s1 : S) :
    (StructuredAction.query q s0 s1).toRaw encS = .query q (encS s0) (encS s1) := rfl

theorem StructuredAction.toRaw_halt {S : Type} (encS : S ↪ List Bool) (b : Bool) :
    (StructuredAction.halt b).toRaw encS = .halt b := rfl

/-- Build an `OracleSpaceMachine` from a structured state type `S` with a polynomial-time decoder
and polynomial space bound, clamping malformed states automatically. -/
@[expose] def mkStructuredOracleSpaceMachine {S : Type} (encS : S ↪ List Bool) (decS : Decoder encS)
    (space : ℕ → ℕ)
    (hspace_pt : ComputableInPolyTime space encUnary encUnary)
    (hpolySpace : ∃ p : Polynomial ℕ, ∀ n, space n ≤ p.eval n)
    (initState : List Bool → S)
    (hinit_pt : ComputableInPolyTime initState encBits encS)
    (hinit_len : ∀ x, (encS (initState x)).length ≤ space x.length)
    (rawStep : List Bool × S → StructuredAction S)
    (hstep_pt : ComputableInPolyTime (fun p => (rawStep p).toRaw encS)
      (encPair encBits encS) encOracleSpaceAction) :
    OracleSpaceMachine where
  space := space
  initMem x := encS (initState x)
  step p := clampAction (space p.1.length) ((rawStep (p.1, decS.decode p.2)).toRaw encS)
  computableInPolyTime_initMem :=
    (ComputableInPolyTime.of_eq (encIn := encS) (encOut := encBits) (f := encS) fun _ => rfl).comp
      hinit_pt
  computableInPolyTime_step := by
    have hsp : ComputableInPolyTime (fun p : List Bool × List Bool => space p.1.length)
        (encPair encBits encBits) encUnary :=
      hspace_pt.comp (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _))
    have hdec : ComputableInPolyTime (fun p : List Bool × List Bool => (p.1, decS.decode p.2))
        (encPair encBits encBits) (encPair encBits encS) :=
      (ComputableInPolyTime.fst encBits encBits).prod
        (decS.computableInPolyTime.comp (ComputableInPolyTime.snd encBits encBits))
    exact computableInPolyTime_clampAction.comp (hsp.prod (hstep_pt.comp hdec))
  polySpace := hpolySpace
  initMem_len := hinit_len
  step_len x mem _ := by
    dsimp only
    cases (rawStep (x, decS.decode mem)).toRaw encS with
    | halt b => trivial
    | next m =>
      simp only [clampAction]
      split_ifs with h
      · exact h
      · trivial
    | query q m0 m1 =>
      simp only [clampAction]
      split_ifs with h
      · exact h
      · trivial

theorem mkStructured_space_eq {S : Type} (encS : S ↪ List Bool) (decS : Decoder encS)
    (space : ℕ → ℕ) (hspace_pt hpolySpace) (initState hinit_pt hinit_len)
    (rawStep hstep_pt) (n : ℕ) :
    (mkStructuredOracleSpaceMachine encS decS space hspace_pt hpolySpace initState hinit_pt
      hinit_len rawStep hstep_pt).space n = space n := rfl

theorem mkStructured_initMem_eq {S : Type} (encS : S ↪ List Bool) (decS : Decoder encS)
    (space : ℕ → ℕ) (hspace_pt hpolySpace) (initState hinit_pt hinit_len)
    (rawStep hstep_pt) (x : List Bool) :
    (mkStructuredOracleSpaceMachine encS decS space hspace_pt hpolySpace initState hinit_pt
      hinit_len rawStep hstep_pt).initMem x = encS (initState x) := rfl

theorem mkStructured_step_eq {S : Type} (encS : S ↪ List Bool) (decS : Decoder encS)
    (space : ℕ → ℕ) (hspace_pt hpolySpace) (initState hinit_pt hinit_len)
    (rawStep hstep_pt) (x : List Bool) (s : S)
    (hbound : match (rawStep (x, s)).toRaw encS with
      | .next m => m.length ≤ space x.length
      | .query q m0 m1 =>
        q.length ≤ space x.length ∧ m0.length ≤ space x.length ∧ m1.length ≤ space x.length
      | .halt _ => True) :
    (mkStructuredOracleSpaceMachine encS decS space hspace_pt hpolySpace initState hinit_pt
      hinit_len rawStep hstep_pt).step (x, encS s) = (rawStep (x, s)).toRaw encS := by
  simp only [mkStructuredOracleSpaceMachine, decS.decode_enc]
  exact clampAction_eq_self hbound

/-! ### Fixed-Width Binary Bit Vectors -/

/-- `k`-bit little-endian Boolean list representation of `c : ℕ`. -/
@[expose] def bitsOfNat (k c : ℕ) : List Bool :=
  (List.range k).map fun i => c.testBit i

theorem bitsOfNat_eq_map (k c : ℕ) :
    bitsOfNat k c = (List.range k).map fun i => c.testBit i := rfl

theorem length_bitsOfNat (k c : ℕ) : (bitsOfNat k c).length = k := by
  simp [bitsOfNat]

/-- Recover a natural number `< 2 ^ k` from its `k`-bit function. -/
private def natOfBits {k : ℕ} (f : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if f i then 2 ^ i.1 else 0

private theorem natOfBits_lt {k : ℕ} (f : Fin k → Bool) : natOfBits f < 2 ^ k := by
  induction k with
  | zero => simp [natOfBits]
  | succ k ih =>
    have hsplit : natOfBits f =
        natOfBits (fun i : Fin k => f i.castSucc) +
          if f (Fin.last k) then 2 ^ k else 0 := by
      simp only [natOfBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i : Fin k => f i.castSucc)
    rw [hsplit, pow_succ]
    split_ifs <;> omega

private theorem testBit_natOfBits {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    (natOfBits f).testBit i.1 = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hsplit : natOfBits f =
        natOfBits (fun j : Fin k => f j.castSucc) +
          if f (Fin.last k) then 2 ^ k else 0 := by
      simp only [natOfBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt := natOfBits_lt (fun j : Fin k => f j.castSucc)
    rw [hsplit]
    by_cases hi : i.1 < k
    · have hih := ih (fun j : Fin k => f j.castSucc) ⟨i.1, hi⟩
      have hcast : (⟨i.1, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [hcast] at hih
      cases hf : f (Fin.last k)
      · simpa using hih
      · simp only [↓reduceIte]
        have hdiv : (natOfBits (fun j : Fin k => f j.castSucc) + 2 ^ k) / 2 ^ i.1 =
            natOfBits (fun j : Fin k => f j.castSucc) / 2 ^ i.1 + 2 ^ (k - i.1) := by
          have hd : 2 ^ i.1 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
          rw [Nat.add_div_of_dvd_left hd, Nat.pow_div (by omega) (by positivity)]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.add_mod,
          show 2 ^ (k - i.1) % 2 = 0 by
            have hk1 : 1 ≤ k - i.1 := by omega
            rw [← Nat.sub_add_cancel hk1, pow_succ]; omega,
          add_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq, hih]
    · have hi_lt : i.1 < k + 1 := i.isLt
      have hik : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hik
      cases hf : f (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_last]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte, Fin.val_last]
        rw [Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_div_of_dvd_left (dvd_refl (2 ^ k)),
          Nat.div_eq_of_lt hlt, Nat.div_self (by positivity)]
        rfl

private theorem bitsOfNat_natOfBits {k : ℕ} (f : Fin k → Bool) :
    bitsOfNat k (natOfBits f) = List.ofFn f := by
  apply List.ext_getElem (by simp [bitsOfNat])
  intro i h1 h2
  have hi : i < k := by simpa [bitsOfNat] using h1
  simp only [bitsOfNat, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact testBit_natOfBits f ⟨i, hi⟩

private theorem natOfBits_eq_of_testBit {k c : ℕ} (hc : c < 2 ^ k) :
    natOfBits (fun i : Fin k => c.testBit i.1) = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact testBit_natOfBits (fun i : Fin k => c.testBit i.1) ⟨j, hj⟩
  · rw [Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le (Nat.pow_le_pow_right (by omega)
        (by omega))),
      Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Bijection between `c < 2 ^ k` and `k`-bit strings `Fin k → Bool` via `bitsOfNat`. -/
theorem sum_range_two_pow_bitsOfNat {α : Type*} [AddCommMonoid α] (k : ℕ) (f : List Bool → α) :
    ∑ c ∈ Finset.range (2 ^ k), f (bitsOfNat k c) =
      ∑ π : Fin k → Bool, f (List.ofFn π) := by
  refine Finset.sum_nbij'
    (fun c => fun i : Fin k => c.testBit i.1)
    (fun π => natOfBits π)
    (fun _ _ => Finset.mem_univ _)
    (fun π _ => Finset.mem_range.mpr (natOfBits_lt π))
    (fun c hc => natOfBits_eq_of_testBit (Finset.mem_range.mp hc))
    (fun π _ => funext fun i => testBit_natOfBits π i)
    (fun c _ => ?_)
  congr 1
  apply List.ext_getElem (by simp [bitsOfNat])
  intro i h1 _
  simp [bitsOfNat]

theorem computableInPolyTime_bitsOfNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitsOfNat p.1 p.2)
      (encPair encUnary encNat) encBits := by
  have hmap : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun i => p.2.testBit i)
      (encPair encUnary encNat) (encList encBool) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.binary_testBit (ComputableInPolyTime.fst encNat encUnary)
        (ComputableInPolyTime.snd encNat encUnary))
      (ComputableInPolyTime.snd encUnary encNat)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encNat))
  exact (bits_encList_polyTime encBool).2.comp hmap

/-! ### Reusable Polynomial-Space Feynman Path-Sum Evaluator -/

/-- State of the incremental path-sum evaluator for a fixed real oracle circuit:
`((c1, c2), (phase2, pc), (reg, piRest, sign), (savedReg, savedSign), (pos, neg))`. -/
abbrev PathEvalState :=
  (ℕ × ℕ) × (Bool × ℕ) × (List Bool × List Bool × Bool) × (List Bool × Bool) × (ℕ × ℕ)

/-- Binary encoding of `PathEvalState`. -/
abbrev encPathEvalState : PathEvalState ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encPair (encPair encBool encUnary)
      (encPair (encPair encBits (encPair encBits encBool))
        (encPair (encPair encBits encBool)
          (encPair encNat encNat))))

/-- Polynomial-time decoder inverting `encPathEvalState`. -/
@[expose] def decPathEvalState : Decoder encPathEvalState :=
  Decoder.pair (Decoder.pair Decoder.nat Decoder.nat)
    (Decoder.pair (Decoder.pair Decoder.bool Decoder.unary)
      (Decoder.pair (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bool))
        (Decoder.pair (Decoder.pair Decoder.bits Decoder.bool)
          (Decoder.pair Decoder.nat Decoder.nat))))

/-- Initial `PathEvalState` at path-pair `(0, 0)` with starting register `initReg` and counts
`(pos, neg)`. -/
@[expose] def initPathEvalState (initReg : List Bool) (h : ℕ) (pos neg : ℕ) : PathEvalState :=
  ((0, 0), (false, 0), (initReg, bitsOfNat h 0, false), ([], false), (pos, neg))

theorem initPathEvalState_eq (initReg : List Bool) (h : ℕ) (pos neg : ℕ) :
    initPathEvalState initReg h pos neg =
      ((0, 0), (false, 0), (initReg, bitsOfNat h 0, false), ([], false), (pos, neg)) := rfl

/-- Outcome of one step of the incremental path-sum evaluator: either continue with an updated
`PathEvalState`, issue a classical oracle query `q` branching on its answer, or finish with the
final accumulated counts `(pos, neg)`. -/
inductive PathStepResult where
  | cont (st : PathEvalState)
  | query (q : List Bool) (stFalse stTrue : PathEvalState)
  | done (pos neg : ℕ)

/-- Single deterministic step of the polynomial-space Feynman path-sum accumulator over gate list
`rgs` with `h` branching bits. -/
@[expose] def pathEvalStep (rgs : List RealOracleGateCode) (initReg : List Bool) (h : ℕ)
    (st : PathEvalState) : PathStepResult :=
  let c1 := st.1.1
  let c2 := st.1.2
  let phase2 := st.2.1.1
  let pc := st.2.1.2
  let reg := st.2.2.1.1
  let piRest := st.2.2.1.2.1
  let sign := st.2.2.1.2.2
  let savedReg := st.2.2.2.1.1
  let savedSign := st.2.2.2.1.2
  let pos := st.2.2.2.2.1
  let neg := st.2.2.2.2.2
  if pc < rgs.length then
    match rgs.getD pc (.gate (false, 0, [])) with
    | .gate gc =>
      let nxt := pathStep (reg, piRest, sign) gc
      .cont ((c1, c2), (phase2, pc + 1), nxt, (savedReg, savedSign), (pos, neg))
    | .oracle ctrl targets =>
      let active := ctrl.elim true fun c => reg.getD c false
      if active then
        let q := targets.map fun i => reg.getD i false
        .query q
          ((c1, c2), (phase2, pc + 1), (reg, piRest, sign), (savedReg, savedSign), (pos, neg))
          ((c1, c2), (phase2, pc + 1), (reg, piRest, !sign), (savedReg, savedSign), (pos, neg))
      else
        .cont ((c1, c2), (phase2, pc + 1), (reg, piRest, sign), (savedReg, savedSign), (pos, neg))
  else if !phase2 then
    .cont ((c1, c2), (true, 0), (initReg, bitsOfNat h c2, false), (reg, sign), (pos, neg))
  else
    let contrib := savedReg == reg && savedReg.headD false
    let pos' := if contrib && !(savedSign ^^ sign) then pos + 1 else pos
    let neg' := if contrib && (savedSign ^^ sign) then neg + 1 else neg
    if c2 + 1 < 2 ^ h then
      .cont ((c1, c2 + 1), (false, 0), (initReg, bitsOfNat h c1, false), ([], false), (pos', neg'))
    else if c1 + 1 < 2 ^ h then
      .cont ((c1 + 1, 0), (false, 0), (initReg, bitsOfNat h (c1 + 1), false), ([], false),
        (pos', neg'))
    else
      .done pos' neg'

theorem pathEvalStep_eq (rgs : List RealOracleGateCode) (initReg : List Bool) (h : ℕ)
    (st : PathEvalState) :
    pathEvalStep rgs initReg h st =
      (let c1 := st.1.1
      let c2 := st.1.2
      let phase2 := st.2.1.1
      let pc := st.2.1.2
      let reg := st.2.2.1.1
      let piRest := st.2.2.1.2.1
      let sign := st.2.2.1.2.2
      let savedReg := st.2.2.2.1.1
      let savedSign := st.2.2.2.1.2
      let pos := st.2.2.2.2.1
      let neg := st.2.2.2.2.2
      if pc < rgs.length then
        match rgs.getD pc (.gate (false, 0, [])) with
        | .gate gc =>
          let nxt := pathStep (reg, piRest, sign) gc
          .cont ((c1, c2), (phase2, pc + 1), nxt, (savedReg, savedSign), (pos, neg))
        | .oracle ctrl targets =>
          let active := ctrl.elim true fun c => reg.getD c false
          if active then
            let q := targets.map fun i => reg.getD i false
            .query q
              ((c1, c2), (phase2, pc + 1), (reg, piRest, sign), (savedReg, savedSign), (pos, neg))
              ((c1, c2), (phase2, pc + 1), (reg, piRest, !sign), (savedReg, savedSign), (pos, neg))
          else
            .cont ((c1, c2), (phase2, pc + 1), (reg, piRest, sign), (savedReg, savedSign),
              (pos, neg))
      else if !phase2 then
        .cont ((c1, c2), (true, 0), (initReg, bitsOfNat h c2, false), (reg, sign), (pos, neg))
      else
        let contrib := savedReg == reg && savedReg.headD false
        let pos' := if contrib && !(savedSign ^^ sign) then pos + 1 else pos
        let neg' := if contrib && (savedSign ^^ sign) then neg + 1 else neg
        if c2 + 1 < 2 ^ h then
          .cont ((c1, c2 + 1), (false, 0), (initReg, bitsOfNat h c1, false), ([], false),
            (pos', neg'))
        else if c1 + 1 < 2 ^ h then
          .cont ((c1 + 1, 0), (false, 0), (initReg, bitsOfNat h (c1 + 1), false), ([], false),
            (pos', neg'))
        else
          .done pos' neg') := rfl

/-- Binary encoding of `PathStepResult`. -/
abbrev encPathStepResult : PathStepResult ↪ List Bool :=
  encOfEquiv
    { toFun := fun
        | .cont st => Sum.inl st
        | .query q s0 s1 => Sum.inr (Sum.inl (q, s0, s1))
        | .done pos neg => Sum.inr (Sum.inr (pos, neg))
      invFun := fun
        | Sum.inl st => .cont st
        | Sum.inr (Sum.inl (q, s0, s1)) => .query q s0 s1
        | Sum.inr (Sum.inr (pos, neg)) => .done pos neg
      left_inv := fun r => by cases r <;> rfl
      right_inv := fun s => by rcases s with _ | ⟨⟨_, _, _⟩ | ⟨_, _⟩⟩ <;> rfl }
    (encSum encPathEvalState
      (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
        (encPair encNat encNat)))

theorem encPathStepResult_cont (st : PathEvalState) :
    encPathStepResult (.cont st) =
      encSum encPathEvalState
        (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
          (encPair encNat encNat)) (Sum.inl st) := rfl

theorem encPathStepResult_query (q : List Bool) (s0 s1 : PathEvalState) :
    encPathStepResult (.query q s0 s1) =
      encSum encPathEvalState
        (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
          (encPair encNat encNat)) (Sum.inr (Sum.inl (q, s0, s1))) := rfl

theorem encPathStepResult_done (pos neg : ℕ) :
    encPathStepResult (.done pos neg) =
      encSum encPathEvalState
        (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
          (encPair encNat encNat)) (Sum.inr (Sum.inr (pos, neg))) := rfl

theorem computableInPolyTime_pathStepResult_cont {α : Type} {enc : α ↪ List Bool}
    {f : α → PathEvalState} (hf : ComputableInPolyTime f enc encPathEvalState) :
    ComputableInPolyTime (fun a => PathStepResult.cont (f a)) enc encPathStepResult :=
  ((ComputableInPolyTime.sumInl encPathEvalState
    (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
      (encPair encNat encNat))).comp hf).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pathStepResult_query {α : Type} {enc : α ↪ List Bool}
    {q : α → List Bool} {s0 s1 : α → PathEvalState}
    (hq : ComputableInPolyTime q enc encBits)
    (hs0 : ComputableInPolyTime s0 enc encPathEvalState)
    (hs1 : ComputableInPolyTime s1 enc encPathEvalState) :
    ComputableInPolyTime (fun a => PathStepResult.query (q a) (s0 a) (s1 a))
      enc encPathStepResult :=
  ((ComputableInPolyTime.sumInr encPathEvalState
      (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
        (encPair encNat encNat))).comp
    ((ComputableInPolyTime.sumInl
        (encPair encBits (encPair encPathEvalState encPathEvalState))
        (encPair encNat encNat)).comp
      (hq.prod (hs0.prod hs1)))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pathStepResult_done {α : Type} {enc : α ↪ List Bool}
    {pos neg : α → ℕ}
    (hp : ComputableInPolyTime pos enc encNat)
    (hn : ComputableInPolyTime neg enc encNat) :
    ComputableInPolyTime (fun a => PathStepResult.done (pos a) (neg a)) enc encPathStepResult :=
  ((ComputableInPolyTime.sumInr encPathEvalState
      (encSum (encPair encBits (encPair encPathEvalState encPathEvalState))
        (encPair encNat encNat))).comp
    ((ComputableInPolyTime.sumInr
        (encPair encBits (encPair encPathEvalState encPathEvalState)) (encPair encNat encNat)).comp
      (hp.prod hn))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pathEvalStep :
    ComputableInPolyTime
      (fun p : ((List RealOracleGateCode × List Bool) × ℕ) × PathEvalState =>
        pathEvalStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList RealOracleGateCode.enc) encBits) encUnary)
        encPathEvalState)
      encPathStepResult := by
  let encIn := encPair (encPair (encPair (encList RealOracleGateCode.enc) encBits) encUnary)
    encPathEvalState
  let InTy := ((List RealOracleGateCode × List Bool) × ℕ) × PathEvalState
  have hrgs : ComputableInPolyTime (fun p : InTy => p.1.1.1) encIn
      (encList RealOracleGateCode.enc) := by fun_prop
  have hinitReg : ComputableInPolyTime (fun p : InTy => p.1.1.2) encIn encBits := by fun_prop
  have hh : ComputableInPolyTime (fun p : InTy => p.1.2) encIn encUnary := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : InTy => p.2.1.1) encIn encNat := by fun_prop
  have hc2 : ComputableInPolyTime (fun p : InTy => p.2.1.2) encIn encNat := by fun_prop
  have hph2 : ComputableInPolyTime (fun p : InTy => p.2.2.1.1) encIn encBool := by fun_prop
  have hpc : ComputableInPolyTime (fun p : InTy => p.2.2.1.2) encIn encUnary := by fun_prop
  have hreg : ComputableInPolyTime (fun p : InTy => p.2.2.2.1.1) encIn encBits := by fun_prop
  have hpi : ComputableInPolyTime (fun p : InTy => p.2.2.2.1.2.1) encIn encBits := by fun_prop
  have hsgn : ComputableInPolyTime (fun p : InTy => p.2.2.2.1.2.2) encIn encBool := by fun_prop
  have hsReg : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.1.1) encIn encBits := by fun_prop
  have hsSgn : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.1.2) encIn encBool := by fun_prop
  have hpos : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.2.1) encIn encNat := by fun_prop
  have hneg : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.2.2) encIn encNat := by fun_prop
  have hpc_lt : ComputableInPolyTime (fun p : InTy => decide (p.2.2.1.2 < p.1.1.1.length))
      encIn encBool := by fun_prop
  -- Branch 1: `pc < rgs.length`
  have hbranch1 : ComputableInPolyTime
      (fun p : InTy =>
        match p.1.1.1.getD p.2.2.1.2 (.gate (false, 0, [])) with
        | .gate gc =>
          PathStepResult.cont ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
            pathStep p.2.2.2.1 gc, p.2.2.2.2.1, p.2.2.2.2.2)
        | .oracle ctrl targets =>
          if ctrl.elim true fun c => p.2.2.2.1.1.getD c false then
            PathStepResult.query (targets.map fun i => p.2.2.2.1.1.getD i false)
              ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
                (p.2.2.2.1.1, p.2.2.2.1.2.1, p.2.2.2.1.2.2), p.2.2.2.2.1, p.2.2.2.2.2)
              ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
                (p.2.2.2.1.1, p.2.2.2.1.2.1, !p.2.2.2.1.2.2), p.2.2.2.2.1, p.2.2.2.2.2)
          else
            PathStepResult.cont ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
              (p.2.2.2.1.1, p.2.2.2.1.2.1, p.2.2.2.1.2.2), p.2.2.2.2.1, p.2.2.2.2.2))
      encIn encPathStepResult := by
    have hget : ComputableInPolyTime
        (fun p : InTy => p.1.1.1.getD p.2.2.1.2 (.gate (false, 0, [])))
        encIn RealOracleGateCode.enc :=
      ComputableInPolyTime.listGetDWithInput hrgs hpc _
    have hgate_case : ComputableInPolyTime
        (fun q : InTy × GateCode =>
          PathStepResult.cont ((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.1.1, q.1.2.2.1.2 + 1),
            pathStep q.1.2.2.2.1 q.2, q.1.2.2.2.2.1, q.1.2.2.2.2.2))
        (encPair encIn encGateCode) encPathStepResult := by
      have hps : ComputableInPolyTime (fun q : InTy × GateCode => pathStep q.1.2.2.2.1 q.2)
          (encPair encIn encGateCode) (encPair encBits (encPair encBits encBool)) :=
        computableInPolyTime_pathStep.comp
          (((ComputableInPolyTime.fst encIn encGateCode).snd'.snd'.snd'.fst').prod
            (ComputableInPolyTime.snd encIn encGateCode))
      refine computableInPolyTime_pathStepResult_cont ?_
      have h1 := ComputableInPolyTime.fst encIn encGateCode
      have hpc1 : ComputableInPolyTime (fun q : InTy × GateCode => q.1.2.2.1.2 + 1)
          (encPair encIn encGateCode) encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((hpc.comp h1).prod (ComputableInPolyTime.const 1))
      exact ((hc1.comp h1).prod (hc2.comp h1)).prod
        (((hph2.comp h1).prod hpc1).prod
          (hps.prod (((hsReg.comp h1).prod (hsSgn.comp h1)).prod
            ((hpos.comp h1).prod (hneg.comp h1)))))
    let encOrb := encPair (encOption encUnary) (encList encUnary)
    have horacle_case : ComputableInPolyTime
        (fun q : InTy × (Option ℕ × List ℕ) =>
          if q.2.1.elim true fun c => q.1.2.2.2.1.1.getD c false then
            PathStepResult.query (q.2.2.map fun i => q.1.2.2.2.1.1.getD i false)
              ((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.1.1, q.1.2.2.1.2 + 1),
                (q.1.2.2.2.1.1, q.1.2.2.2.1.2.1, q.1.2.2.2.1.2.2), q.1.2.2.2.2.1, q.1.2.2.2.2.2)
              ((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.1.1, q.1.2.2.1.2 + 1),
                (q.1.2.2.2.1.1, q.1.2.2.2.1.2.1, !q.1.2.2.2.1.2.2), q.1.2.2.2.2.1, q.1.2.2.2.2.2)
          else
            PathStepResult.cont ((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.1.1, q.1.2.2.1.2 + 1),
              (q.1.2.2.2.1.1, q.1.2.2.2.1.2.1, q.1.2.2.2.1.2.2), q.1.2.2.2.2.1, q.1.2.2.2.2.2))
        (encPair encIn encOrb) encPathStepResult := by
      have h1 := ComputableInPolyTime.fst encIn encOrb
      have h2 := ComputableInPolyTime.snd encIn encOrb
      have hact : ComputableInPolyTime
          (fun q : InTy × (Option ℕ × List ℕ) =>
            q.2.1.elim true fun c => q.1.2.2.2.1.1.getD c false)
          (encPair encIn encOrb) encBool :=
        ComputableInPolyTime.optionElimWithInput h2.fst' (ComputableInPolyTime.const true)
          (ComputableInPolyTime.bitsGetDWithInput
            ((hreg.comp h1).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) false)
      have hqbits : ComputableInPolyTime
          (fun q : InTy × (Option ℕ × List ℕ) =>
            q.2.2.map fun i => q.1.2.2.2.1.1.getD i false)
          (encPair encIn encOrb) encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.mapWith
            (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnary)
              (ComputableInPolyTime.snd encBits encUnary) false)
            (hreg.comp h1) h2.snd')
      have hpc1 : ComputableInPolyTime (fun q : InTy × (Option ℕ × List ℕ) => q.1.2.2.1.2 + 1)
          (encPair encIn encOrb) encUnary :=
        ComputableInPolyTime.unary_add.comp ((hpc.comp h1).prod (ComputableInPolyTime.const 1))
      have hst0 : ComputableInPolyTime
          (fun q : InTy × (Option ℕ × List ℕ) =>
            ((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.1.1, q.1.2.2.1.2 + 1),
              (q.1.2.2.2.1.1, q.1.2.2.2.1.2.1, q.1.2.2.2.1.2.2), q.1.2.2.2.2.1, q.1.2.2.2.2.2))
          (encPair encIn encOrb) encPathEvalState :=
        ((hc1.comp h1).prod (hc2.comp h1)).prod
          (((hph2.comp h1).prod hpc1).prod
            (((hreg.comp h1).prod ((hpi.comp h1).prod (hsgn.comp h1))).prod
              (((hsReg.comp h1).prod (hsSgn.comp h1)).prod
                ((hpos.comp h1).prod (hneg.comp h1)))))
      have hst1 : ComputableInPolyTime
          (fun q : InTy × (Option ℕ × List ℕ) =>
            ((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.1.1, q.1.2.2.1.2 + 1),
              (q.1.2.2.2.1.1, q.1.2.2.2.1.2.1, !q.1.2.2.2.1.2.2), q.1.2.2.2.2.1, q.1.2.2.2.2.2))
          (encPair encIn encOrb) encPathEvalState :=
        ((hc1.comp h1).prod (hc2.comp h1)).prod
          (((hph2.comp h1).prod hpc1).prod
            (((hreg.comp h1).prod ((hpi.comp h1).prod
                (ComputableInPolyTime.bool_not.comp (hsgn.comp h1)))).prod
              (((hsReg.comp h1).prod (hsSgn.comp h1)).prod
                ((hpos.comp h1).prod (hneg.comp h1)))))
      exact hact.ite' (computableInPolyTime_pathStepResult_query hqbits hst0 hst1)
        (computableInPolyTime_pathStepResult_cont hst0)
    have hsum := ComputableInPolyTime.sumElimSnd (ea := encGateCode) (eb := encOrb) (eg := encIn)
      (ed := encPathStepResult)
      (left := fun p gc => PathStepResult.cont ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
        pathStep p.2.2.2.1 gc, p.2.2.2.2.1, p.2.2.2.2.2))
      (right := fun p orb =>
        if orb.1.elim true fun c => p.2.2.2.1.1.getD c false then
          PathStepResult.query (orb.2.map fun i => p.2.2.2.1.1.getD i false)
            ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
              (p.2.2.2.1.1, p.2.2.2.1.2.1, p.2.2.2.1.2.2), p.2.2.2.2.1, p.2.2.2.2.2)
            ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
              (p.2.2.2.1.1, p.2.2.2.1.2.1, !p.2.2.2.1.2.2), p.2.2.2.2.1, p.2.2.2.2.2)
        else
          PathStepResult.cont ((p.2.1.1, p.2.1.2), (p.2.2.1.1, p.2.2.1.2 + 1),
            (p.2.2.2.1.1, p.2.2.2.1.2.1, p.2.2.2.1.2.2), p.2.2.2.2.1, p.2.2.2.2.2))
      hgate_case horacle_case
    have hconv : ComputableInPolyTime
        (fun p : InTy =>
          (p, match p.1.1.1.getD p.2.2.1.2 (.gate (false, 0, [])) with
            | .gate gc => Sum.inl gc
            | .oracle ctrl targets => Sum.inr (ctrl, targets)))
        encIn (encPair encIn (encSum encGateCode encOrb)) :=
      (ComputableInPolyTime.id' (encIn := encIn)).prod
        (hget.of_enc_eq fun p => by
          cases p.1.1.1.getD p.2.2.1.2 (.gate (false, 0, [])) <;>
            simp [RealOracleGateCode.enc_gate, RealOracleGateCode.enc_oracle,
              encOrb])
    refine (hsum.comp hconv).of_enc_eq fun p => ?_
    dsimp only [Function.comp_def]
    cases p.1.1.1.getD p.2.2.1.2 (.gate (false, 0, [])) <;> rfl
  -- Branch 2: `pc ≥ rgs.length`
  have hbranch2_false : ComputableInPolyTime
      (fun p : InTy => PathStepResult.cont ((p.2.1.1, p.2.1.2), (true, 0),
        (p.1.1.2, bitsOfNat p.1.2 p.2.1.2, false), (p.2.2.2.1.1, p.2.2.2.1.2.2), p.2.2.2.2.2))
      encIn encPathStepResult := by
    refine computableInPolyTime_pathStepResult_cont ?_
    have hbits2 := computableInPolyTime_bitsOfNat.comp (hh.prod hc2)
    exact (hc1.prod hc2).prod
      (((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const 0)).prod
        ((hinitReg.prod (hbits2.prod (ComputableInPolyTime.const false))).prod
          ((hreg.prod hsgn).prod (hpos.prod hneg))))
  have hbranch2_true : ComputableInPolyTime
      (fun p : InTy =>
        let contrib := p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false
        let pos' := if contrib && !(p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.1 + 1
          else p.2.2.2.2.2.1
        let neg' := if contrib && (p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.2 + 1
          else p.2.2.2.2.2.2
        if p.2.1.2 + 1 < 2 ^ p.1.2 then
          PathStepResult.cont ((p.2.1.1, p.2.1.2 + 1), (false, 0),
            (p.1.1.2, bitsOfNat p.1.2 p.2.1.1, false), ([], false), (pos', neg'))
        else if p.2.1.1 + 1 < 2 ^ p.1.2 then
          PathStepResult.cont ((p.2.1.1 + 1, 0), (false, 0),
            (p.1.1.2, bitsOfNat p.1.2 (p.2.1.1 + 1), false), ([], false), (pos', neg'))
        else PathStepResult.done pos' neg')
      encIn encPathStepResult := by
    have heq : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.1.1 == p.2.2.2.1.1)
        encIn encBool := by fun_prop
    have hhd : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.1.1.headD false) encIn encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hsReg
    have hcontrib : ComputableInPolyTime
        (fun p : InTy => p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false)
        encIn encBool :=
      ComputableInPolyTime.bool_and' heq hhd
    have hxor : ComputableInPolyTime (fun p : InTy => p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2)
        encIn encBool :=
      ComputableInPolyTime.bool_xor.comp (hsSgn.prod hsgn)
    have hpos' : ComputableInPolyTime
        (fun p : InTy =>
          if (p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false) &&
              !(p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.1 + 1 else p.2.2.2.2.2.1)
        encIn encNat :=
      (ComputableInPolyTime.bool_and' hcontrib (ComputableInPolyTime.bool_not.comp hxor)).ite'
        (ComputableInPolyTime.binary_add' hpos (ComputableInPolyTime.const 1)) hpos
    have hneg' : ComputableInPolyTime
        (fun p : InTy =>
          if (p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false) &&
              (p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.2 + 1 else p.2.2.2.2.2.2)
        encIn encNat :=
      (ComputableInPolyTime.bool_and' hcontrib hxor).ite'
        (ComputableInPolyTime.binary_add' hneg (ComputableInPolyTime.const 1)) hneg
    have hpow : ComputableInPolyTime (fun p : InTy => 2 ^ p.1.2) encIn encNat :=
      ComputableInPolyTime.binary_two_pow.comp hh
    have hc1p : ComputableInPolyTime (fun p : InTy => p.2.1.1 + 1) encIn encNat :=
      ComputableInPolyTime.binary_add' hc1 (ComputableInPolyTime.const 1)
    have hc2p : ComputableInPolyTime (fun p : InTy => p.2.1.2 + 1) encIn encNat :=
      ComputableInPolyTime.binary_add' hc2 (ComputableInPolyTime.const 1)
    have hlt2 : ComputableInPolyTime (fun p : InTy => decide (p.2.1.2 + 1 < 2 ^ p.1.2))
        encIn encBool := ComputableInPolyTime.binary_lt' hc2p hpow
    have hlt1 : ComputableInPolyTime (fun p : InTy => decide (p.2.1.1 + 1 < 2 ^ p.1.2))
        encIn encBool := ComputableInPolyTime.binary_lt' hc1p hpow
    have hb_c2 : ComputableInPolyTime
        (fun p : InTy => PathStepResult.cont ((p.2.1.1, p.2.1.2 + 1), (false, 0),
          (p.1.1.2, bitsOfNat p.1.2 p.2.1.1, false), ([], false),
          (if (p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false) &&
              !(p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.1 + 1 else p.2.2.2.2.2.1,
           if (p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false) &&
              (p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.2 + 1 else p.2.2.2.2.2.2)))
        encIn encPathStepResult :=
      computableInPolyTime_pathStepResult_cont
        ((hc1.prod hc2p).prod
          (((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const 0)).prod
            ((hinitReg.prod ((computableInPolyTime_bitsOfNat.comp (hh.prod hc1)).prod
                (ComputableInPolyTime.const false))).prod
              ((ComputableInPolyTime.const ([], false)).prod (hpos'.prod hneg')))))
    have hb_c1 : ComputableInPolyTime
        (fun p : InTy => PathStepResult.cont ((p.2.1.1 + 1, 0), (false, 0),
          (p.1.1.2, bitsOfNat p.1.2 (p.2.1.1 + 1), false), ([], false),
          (if (p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false) &&
              !(p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.1 + 1 else p.2.2.2.2.2.1,
           if (p.2.2.2.2.1.1 == p.2.2.2.1.1 && p.2.2.2.2.1.1.headD false) &&
              (p.2.2.2.2.1.2 ^^ p.2.2.2.1.2.2) then p.2.2.2.2.2.2 + 1 else p.2.2.2.2.2.2)))
        encIn encPathStepResult :=
      computableInPolyTime_pathStepResult_cont
        ((hc1p.prod (ComputableInPolyTime.const 0)).prod
          (((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const 0)).prod
            ((hinitReg.prod ((computableInPolyTime_bitsOfNat.comp (hh.prod hc1p)).prod
                (ComputableInPolyTime.const false))).prod
              ((ComputableInPolyTime.const ([], false)).prod (hpos'.prod hneg')))))
    have hb_done := computableInPolyTime_pathStepResult_done hpos' hneg'
    exact (hlt2.ite' hb_c2 (hlt1.ite' hb_c1 hb_done)).of_enc_eq fun p => by simp
  have hbranch2 := (ComputableInPolyTime.bool_not.comp hph2).ite' hbranch2_false hbranch2_true
  exact (hpc_lt.ite' hbranch1 hbranch2).of_enc_eq fun p => by simp [pathEvalStep]

/-- Upper bound on the encoded bit-length of any valid `PathEvalState` during evaluation. -/
@[expose] def pathEvalSpaceBound (regLen gsLen h maxPosBits : ℕ) : ℕ :=
  64 * (regLen + gsLen + h + maxPosBits + 8)

theorem pathEvalSpaceBound_eq (regLen gsLen h maxPosBits : ℕ) :
    pathEvalSpaceBound regLen gsLen h maxPosBits =
      64 * (regLen + gsLen + h + maxPosBits + 8) := rfl

theorem length_encPathEvalState_le {st : PathEvalState}
    {regLen gsLen h maxPosBits : ℕ}
    (hc1 : st.1.1 < 2 ^ h) (hc2 : st.1.2 < 2 ^ h) (hpc : st.2.1.2 ≤ gsLen)
    (hreg : st.2.2.1.1.length ≤ regLen) (hpi : st.2.2.1.2.1.length ≤ h)
    (hsReg : st.2.2.2.1.1.length ≤ regLen)
    (hpos : (encNat st.2.2.2.2.1).length ≤ maxPosBits)
    (hneg : (encNat st.2.2.2.2.2).length ≤ maxPosBits) :
    (encPathEvalState st).length ≤ pathEvalSpaceBound regLen gsLen h maxPosBits := by
  have h1 : (encNat st.1.1).length ≤ h := length_encNat_le_of_lt_two_pow hc1
  have h2 : (encNat st.1.2).length ≤ h := length_encNat_le_of_lt_two_pow hc2
  have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  simp only [encPathEvalState, length_encPair, encUnary_apply, List.length_replicate,
    encBits_apply, hb, pathEvalSpaceBound]
  omega

/-- Pure execution of `pathEvalStep` under oracle `O` for `t` steps, returning either the
intermediate state `Sum.inl st` or the final counts `Sum.inr (pos, neg)`. -/
@[expose] def execPathEval (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) : ℕ → PathEvalState → PathEvalState ⊕ (ℕ × ℕ)
  | 0, st => Sum.inl st
  | t + 1, st =>
    match pathEvalStep rgs initReg h st with
    | .cont st' => execPathEval O rgs initReg h t st'
    | .query q s0 s1 => execPathEval O rgs initReg h t (if O q then s1 else s0)
    | .done pos neg => Sum.inr (pos, neg)

theorem execPathEval_zero (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (st : PathEvalState) :
    execPathEval O rgs initReg h 0 st = Sum.inl st := rfl

theorem execPathEval_succ (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h t : ℕ) (st : PathEvalState) :
    execPathEval O rgs initReg h (t + 1) st =
      match pathEvalStep rgs initReg h st with
      | .cont st' => execPathEval O rgs initReg h t st'
      | .query q s0 s1 => execPathEval O rgs initReg h t (if O q then s1 else s0)
      | .done pos neg => Sum.inr (pos, neg) := rfl

theorem execPathEval_add (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (t₁ t₂ : ℕ) (st st' : PathEvalState)
    (h1 : execPathEval O rgs initReg h t₁ st = Sum.inl st') :
    execPathEval O rgs initReg h (t₁ + t₂) st = execPathEval O rgs initReg h t₂ st' := by
  induction t₁ generalizing st with
  | zero =>
    simp only [execPathEval, Sum.inl.injEq] at h1
    subst h1; simp
  | succ t₁ ih =>
    rw [Nat.succ_add]
    simp only [execPathEval] at h1 ⊢
    cases hst : pathEvalStep rgs initReg h st with
    | cont s => rw [hst] at h1; exact ih s h1
    | query q s0 s1 => rw [hst] at h1; exact ih (if O q then s1 else s0) h1
    | done pos neg => rw [hst] at h1; cases h1

/-- One-step correspondence between `pathEvalStep` and `realOraclePathStep` when
`pc < rgs.length`. -/
private theorem execPathEval_single_gate (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (c1 c2 : ℕ) (phase2 : Bool) (pc : ℕ) (hpc : pc < rgs.length)
    (reg piRest : List Bool) (sign : Bool) (saved : List Bool × Bool) (pn : ℕ × ℕ) :
    execPathEval O rgs initReg h 1 ((c1, c2), (phase2, pc), (reg, piRest, sign), saved, pn) =
      Sum.inl ((c1, c2), (phase2, pc + 1),
        realOraclePathStep O (reg, piRest, sign) (rgs.getD pc (.gate (false, 0, []))),
        saved, pn) := by
  simp only [execPathEval, pathEvalStep, hpc, ↓reduceIte]
  cases rgs.getD pc (.gate (false, 0, [])) with
  | gate gc => rfl
  | oracle ctrl targets =>
    simp only [realOraclePathStep_oracle]
    cases hact : ctrl.elim true fun c => reg.getD c false
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · simp only [↓reduceIte]
      cases hO : O (targets.map fun i => reg.getD i false) <;> simp

/-- Running `rgs.length - pc` steps of `execPathEval` folds `realOraclePathStep O` over
`rgs.drop pc`. -/
private theorem execPathEval_drop (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (c1 c2 : ℕ) (phase2 : Bool) :
    ∀ (k pc : ℕ), pc + k = rgs.length →
      ∀ (reg piRest : List Bool) (sign : Bool) (saved : List Bool × Bool) (pn : ℕ × ℕ),
      execPathEval O rgs initReg h k ((c1, c2), (phase2, pc), (reg, piRest, sign), saved, pn) =
        Sum.inl ((c1, c2), (phase2, rgs.length),
          (rgs.drop pc).foldl (realOraclePathStep O) (reg, piRest, sign), saved, pn)
  | 0, pc, hpc, reg, piRest, sign, saved, pn => by
    have heq : pc = rgs.length := by omega
    subst heq
    simp [execPathEval]
  | k + 1, pc, hpc, reg, piRest, sign, saved, pn => by
    have hlt : pc < rgs.length := by omega
    have hdrop : rgs.drop pc = rgs.getD pc (.gate (false, 0, [])) :: rgs.drop (pc + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.drop_eq_getElem_cons hlt]
    rw [show k + 1 = 1 + k by omega,
      execPathEval_add O rgs initReg h 1 k _ _
        (execPathEval_single_gate O rgs initReg h c1 c2 phase2 pc hlt reg piRest sign saved pn),
      hdrop, List.foldl_cons]
    exact execPathEval_drop O rgs initReg h c1 c2 phase2 k (pc + 1) (by omega) _ _ _ saved pn

/-- Running one full pair `(c1, c2)` takes exactly `2 * rgs.length + 2` steps and updates
`(pos, neg)` by `realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h c2)`. -/
private theorem execPathEval_pair (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (c1 c2 pos neg : ℕ) :
    let t := realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h c2)
    let pos' := if t = 1 then pos + 1 else pos
    let neg' := if t = -1 then neg + 1 else neg
    execPathEval O rgs initReg h (2 * rgs.length + 2)
      ((c1, c2), (false, 0), (initReg, bitsOfNat h c1, false), ([], false), (pos, neg)) =
      if c2 + 1 < 2 ^ h then
        Sum.inl ((c1, c2 + 1), (false, 0), (initReg, bitsOfNat h c1, false), ([], false),
          (pos', neg'))
      else if c1 + 1 < 2 ^ h then
        Sum.inl ((c1 + 1, 0), (false, 0), (initReg, bitsOfNat h (c1 + 1), false), ([], false),
          (pos', neg'))
      else
        Sum.inr (pos', neg') := by
  intro t pos' neg'
  have h1 := execPathEval_drop O rgs initReg h c1 c2 false rgs.length 0 (Nat.zero_add _)
    initReg (bitsOfNat h c1) false ([], false) (pos, neg)
  rw [List.drop_zero] at h1
  set r1 := rgs.foldl (realOraclePathStep O) (initReg, bitsOfNat h c1, false)
  have hswitch : execPathEval O rgs initReg h 1
      ((c1, c2), (false, rgs.length), r1, ([], false), (pos, neg)) =
      Sum.inl ((c1, c2), (true, 0), (initReg, bitsOfNat h c2, false), (r1.1, r1.2.2),
        (pos, neg)) := by
    simp [execPathEval, pathEvalStep]
  have h2 := execPathEval_drop O rgs initReg h c1 c2 true rgs.length 0 (Nat.zero_add _)
    initReg (bitsOfNat h c2) false (r1.1, r1.2.2) (pos, neg)
  rw [List.drop_zero] at h2
  set r2 := rgs.foldl (realOraclePathStep O) (initReg, bitsOfNat h c2, false)
  rw [show 2 * rgs.length + 2 = rgs.length + (1 + (rgs.length + 1)) by omega,
    execPathEval_add O rgs initReg h _ _ _ _ h1,
    execPathEval_add O rgs initReg h _ _ _ _ hswitch,
    execPathEval_add O rgs initReg h _ _ _ _ h2]
  simp only [execPathEval, pathEvalStep, lt_irrefl, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  have hpos_eq : (if ((r1.1 == r2.1 && r1.1.headD false) && !(r1.2.2 ^^ r2.2.2)) = true then
      pos + 1 else pos) = pos' := by
    simp only [pos', t, realOracleAcceptTerm_eq, realOraclePathRun_eq]
    change (if ((r1.1 == r2.1 && r1.1.headD false) && !(r1.2.2 ^^ r2.2.2)) = true then
        pos + 1 else pos) =
      if (if r1.1 = r2.1 ∧ r1.1.headD false = true then
          if (r1.2.2 ^^ r2.2.2) = true then (-1 : ℤ) else 1 else 0) = 1 then pos + 1 else pos
    by_cases he : r1.1 = r2.1 ∧ r1.1.headD false = true
    · rcases he with ⟨he1, he2⟩
      rw [he1] at he2
      simp only [he1, he2, beq_self_eq_true, Bool.and_true, and_self, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true (r1.2.2 ^^ r2.2.2) with hr | hr <;> simp [hr]
    · have hf : (r1.1 == r2.1 && r1.1.headD false) = false := by
        cases hbeq : (r1.1 == r2.1) <;> cases hhd : r1.1.headD false
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨beq_iff_eq.mp hbeq, hhd⟩ he
      rw [ite_eq_right he, hf]
      simp
  have hneg_eq : (if ((r1.1 == r2.1 && r1.1.headD false) && (r1.2.2 ^^ r2.2.2)) = true then
      neg + 1 else neg) = neg' := by
    simp only [neg', t, realOracleAcceptTerm_eq, realOraclePathRun_eq]
    change (if ((r1.1 == r2.1 && r1.1.headD false) && (r1.2.2 ^^ r2.2.2)) = true then
        neg + 1 else neg) =
      if (if r1.1 = r2.1 ∧ r1.1.headD false = true then
          if (r1.2.2 ^^ r2.2.2) = true then (-1 : ℤ) else 1 else 0) = -1 then neg + 1 else neg
    by_cases he : r1.1 = r2.1 ∧ r1.1.headD false = true
    · rcases he with ⟨he1, he2⟩
      rw [he1] at he2
      simp only [he1, he2, beq_self_eq_true, Bool.and_true, and_self, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true (r1.2.2 ^^ r2.2.2) with hr | hr <;> simp [hr]
    · have hf : (r1.1 == r2.1 && r1.1.headD false) = false := by
        cases hbeq : (r1.1 == r2.1) <;> cases hhd : r1.1.headD false
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨beq_iff_eq.mp hbeq, hhd⟩ he
      rw [ite_eq_right he, hf]
      simp
  rw [hpos_eq, hneg_eq]
  split_ifs <;> rfl

/-- Updating `(pos, neg)` by a single `realOracleAcceptTerm` adds that term to `(pos : ℤ) - neg`
and increases `pos + neg` by at most `1`. -/
private theorem acceptTerm_update_spec (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1) (pos neg : ℕ) :
    let pos' := if t = 1 then pos + 1 else pos
    let neg' := if t = -1 then neg + 1 else neg
    ((pos' : ℤ) - (neg' : ℤ) = (pos : ℤ) - (neg : ℤ) + t) ∧
    (pos' + neg' ≤ pos + neg + 1) := by
  rcases ht with rfl | rfl | rfl <;> simp <;> omega

private theorem realOracleAcceptTerm_mem (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg π π' : List Bool) :
    realOracleAcceptTerm O rgs initReg π π' = -1 ∨
      realOracleAcceptTerm O rgs initReg π π' = 0 ∨
      realOracleAcceptTerm O rgs initReg π π' = 1 := by
  simp only [realOracleAcceptTerm_eq]
  cases realOraclePathRun O rgs initReg π with
  | mk s σ =>
    cases realOraclePathRun O rgs initReg π' with
    | mk s' σ' =>
      dsimp only
      split_ifs <;> simp

/-- Full inner + outer loop correctness of `execPathEval` over all `(c1, c2) ∈ [0, 2^h)²`. -/
theorem execPathEval_full_spec (O : ClassicalOracle) (rgs : List RealOracleGateCode)
    (initReg : List Bool) (h : ℕ) (hh : h = realOracleHadamardCount rgs) (pos₀ neg₀ : ℕ) :
    ∃ pos neg : ℕ,
      execPathEval O rgs initReg h (2 ^ (2 * h) * (2 * rgs.length + 2))
        (initPathEvalState initReg h pos₀ neg₀) = Sum.inr (pos, neg) ∧
      (pos : ℤ) - (neg : ℤ) = (pos₀ : ℤ) - (neg₀ : ℤ) + realOracleAcceptGap O rgs initReg ∧
      pos + neg ≤ pos₀ + neg₀ + 2 ^ (2 * h) := by
  -- Helper: run the remaining `(c2..2^h-1)` for fixed `c1`, then remaining `(c1+1..2^h-1)`.
  have hrow : ∀ (rem2 c1 c2 pos neg : ℕ), c2 + rem2 = 2 ^ h → 0 < rem2 → c1 < 2 ^ h →
      ∃ pos' neg' : ℕ,
        execPathEval O rgs initReg h (rem2 * (2 * rgs.length + 2))
          ((c1, c2), (false, 0), (initReg, bitsOfNat h c1, false), ([], false), (pos, neg)) =
          (if c1 + 1 < 2 ^ h then
            Sum.inl ((c1 + 1, 0), (false, 0), (initReg, bitsOfNat h (c1 + 1), false), ([], false),
              (pos', neg'))
          else Sum.inr (pos', neg')) ∧
        (pos' : ℤ) - (neg' : ℤ) = (pos : ℤ) - (neg : ℤ) +
          ∑ j ∈ Finset.Ico c2 (2 ^ h),
            realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h j) ∧
        pos' + neg' ≤ pos + neg + rem2 := by
    intro rem2
    induction rem2 with
    | zero => intro _ _ _ _ _ h0 _; omega
    | succ rem2 ih =>
      intro c1 c2 pos neg hsum _ hc1
      have hpair := execPathEval_pair O rgs initReg h c1 c2 pos neg
      have hupd := acceptTerm_update_spec _
        (realOracleAcceptTerm_mem O rgs initReg (bitsOfNat h c1) (bitsOfNat h c2)) pos neg
      set pos1 := if realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h c2) = 1
        then pos + 1 else pos
      set neg1 := if realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h c2) = -1
        then neg + 1 else neg
      cases rem2 with
      | zero =>
        have hc2_last : ¬(c2 + 1 < 2 ^ h) := by omega
        simp only [hc2_last, ↓reduceIte] at hpair
        refine ⟨pos1, neg1, by simpa using hpair, ?_, by omega⟩
        have hIco : Finset.Ico c2 (2 ^ h) = {c2} := by
          rw [show 2 ^ h = c2 + 1 by omega, Nat.Ico_succ_singleton]
        rw [hIco, Finset.sum_singleton]
        exact hupd.1
      | succ rem2' =>
        have hc2_lt : c2 + 1 < 2 ^ h := by omega
        simp only [hc2_lt, ↓reduceIte] at hpair
        obtain ⟨pos', neg', hexec, hdiff, hcard⟩ :=
          ih c1 (c2 + 1) pos1 neg1 (by omega) (Nat.succ_pos _) hc1
        refine ⟨pos', neg', ?_, ?_, by omega⟩
        · rw [show (rem2' + 1 + 1) * (2 * rgs.length + 2) =
              (2 * rgs.length + 2) + (rem2' + 1) * (2 * rgs.length + 2) by ring,
            execPathEval_add O rgs initReg h _ _ _ _ hpair]
          exact hexec
        · have hIco : ∑ j ∈ Finset.Ico c2 (2 ^ h),
              realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h j) =
              realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h c2) +
                ∑ j ∈ Finset.Ico (c2 + 1) (2 ^ h),
                  realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h j) :=
            Finset.sum_eq_sum_Ico_succ_bot (by omega : c2 < 2 ^ h) _
          rw [hIco, hdiff, hupd.1]; ring
  have hgrid : ∀ (rem1 c1 pos neg : ℕ), c1 + rem1 = 2 ^ h → 0 < rem1 →
      ∃ pos' neg' : ℕ,
        execPathEval O rgs initReg h (rem1 * 2 ^ h * (2 * rgs.length + 2))
          ((c1, 0), (false, 0), (initReg, bitsOfNat h c1, false), ([], false), (pos, neg)) =
          Sum.inr (pos', neg') ∧
        (pos' : ℤ) - (neg' : ℤ) = (pos : ℤ) - (neg : ℤ) +
          ∑ i ∈ Finset.Ico c1 (2 ^ h), ∑ j ∈ Finset.range (2 ^ h),
            realOracleAcceptTerm O rgs initReg (bitsOfNat h i) (bitsOfNat h j) ∧
        pos' + neg' ≤ pos + neg + rem1 * 2 ^ h := by
    intro rem1
    induction rem1 with
    | zero => intro _ _ _ _ h0; omega
    | succ rem1 ih =>
      intro c1 pos neg hsum _
      obtain ⟨pos1, neg1, hrow_exec, hrow_diff, hrow_card⟩ :=
        hrow (2 ^ h) c1 0 pos neg (Nat.zero_add _) (by positivity) (by omega)
      rw [Nat.Ico_zero_eq_range] at hrow_diff
      cases rem1 with
      | zero =>
        have hc1_last : ¬(c1 + 1 < 2 ^ h) := by omega
        simp only [hc1_last, ↓reduceIte] at hrow_exec
        refine ⟨pos1, neg1, by simpa using hrow_exec, ?_, by simpa using hrow_card⟩
        have hIco : Finset.Ico c1 (2 ^ h) = {c1} := by
          rw [show 2 ^ h = c1 + 1 by omega, Nat.Ico_succ_singleton]
        rw [hIco, Finset.sum_singleton]
        exact hrow_diff
      | succ rem1' =>
        have hc1_lt : c1 + 1 < 2 ^ h := by omega
        simp only [hc1_lt, ↓reduceIte] at hrow_exec
        obtain ⟨pos', neg', hexec, hdiff, hcard⟩ :=
          ih (c1 + 1) pos1 neg1 (by omega) (Nat.succ_pos _)
        refine ⟨pos', neg', ?_, ?_, ?_⟩
        · rw [show (rem1' + 1 + 1) * 2 ^ h * (2 * rgs.length + 2) =
              2 ^ h * (2 * rgs.length + 2) + (rem1' + 1) * 2 ^ h * (2 * rgs.length + 2) by ring,
            execPathEval_add O rgs initReg h _ _ _ _ hrow_exec]
          exact hexec
        · have hIco : ∑ i ∈ Finset.Ico c1 (2 ^ h), ∑ j ∈ Finset.range (2 ^ h),
              realOracleAcceptTerm O rgs initReg (bitsOfNat h i) (bitsOfNat h j) =
              (∑ j ∈ Finset.range (2 ^ h),
                realOracleAcceptTerm O rgs initReg (bitsOfNat h c1) (bitsOfNat h j)) +
              ∑ i ∈ Finset.Ico (c1 + 1) (2 ^ h), ∑ j ∈ Finset.range (2 ^ h),
                realOracleAcceptTerm O rgs initReg (bitsOfNat h i) (bitsOfNat h j) :=
            Finset.sum_eq_sum_Ico_succ_bot (by omega : c1 < 2 ^ h) _
          rw [hIco, hdiff, hrow_diff]; ring
        · calc pos' + neg' ≤ pos1 + neg1 + (rem1' + 1) * 2 ^ h := hcard
            _ ≤ pos + neg + 2 ^ h + (rem1' + 1) * 2 ^ h := by omega
            _ = pos + neg + (rem1' + 1 + 1) * 2 ^ h := by ring
  obtain ⟨pos, neg, hexec, hdiff, hcard⟩ :=
    hgrid (2 ^ h) 0 pos₀ neg₀ (Nat.zero_add _) (by positivity)
  have h2pow : 2 ^ h * 2 ^ h = 2 ^ (2 * h) := by rw [← pow_add, two_mul]
  rw [h2pow] at hexec hcard
  rw [Nat.Ico_zero_eq_range] at hdiff
  refine ⟨pos, neg, hexec, ?_, hcard⟩
  have hgap : ∑ i ∈ Finset.range (2 ^ h), ∑ j ∈ Finset.range (2 ^ h),
      realOracleAcceptTerm O rgs initReg (bitsOfNat h i) (bitsOfNat h j) =
      realOracleAcceptGap O rgs initReg := by
    subst hh
    simp only [realOracleAcceptGap_eq]
    rw [sum_range_two_pow_bitsOfNat (realOracleHadamardCount rgs)
      (fun s => ∑ j ∈ Finset.range (2 ^ realOracleHadamardCount rgs),
        realOracleAcceptTerm O rgs initReg s (bitsOfNat (realOracleHadamardCount rgs) j))]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact sum_range_two_pow_bitsOfNat (realOracleHadamardCount rgs)
      (fun s' => realOracleAcceptTerm O rgs initReg (List.ofFn π) s')
  rw [hdiff, hgap]

/-- Invariant proving that every intermediate state and query during `execPathEval` respects the
space bound. -/
@[expose] def PathEvalInv (rgs : List RealOracleGateCode) (regLen h maxPosBits _maxQ : ℕ)
    (st : PathEvalState) : Prop :=
  st.1.1 < 2 ^ h ∧ st.1.2 < 2 ^ h ∧ st.2.1.2 ≤ rgs.length ∧
    st.2.2.1.1.length = regLen ∧ st.2.2.1.2.1.length ≤ h ∧
    (st.2.2.2.1.1.length = 0 ∨ st.2.2.2.1.1.length = regLen) ∧
    (encNat st.2.2.2.2.1).length ≤ maxPosBits ∧ (encNat st.2.2.2.2.2).length ≤ maxPosBits

theorem pathEvalStep_preserves_inv {rgs : List RealOracleGateCode} {initReg : List Bool}
    {h maxPosBits maxQ : ℕ}
    (hq_bound : ∀ g ∈ rgs, match g with | .oracle _ targets => targets.length ≤ maxQ | _ => True)
    {st : PathEvalState}
    (hinv : PathEvalInv rgs initReg.length h maxPosBits maxQ st)
    (hpos_lim : st.2.2.2.2.1 + 1 < 2 ^ maxPosBits)
    (hneg_lim : st.2.2.2.2.2 + 1 < 2 ^ maxPosBits) :
    match pathEvalStep rgs initReg h st with
    | .cont st' =>
      PathEvalInv rgs initReg.length h maxPosBits maxQ st' ∧
      st'.2.2.2.2.1 ≤ st.2.2.2.2.1 + 1 ∧ st'.2.2.2.2.2 ≤ st.2.2.2.2.2 + 1
    | .query q s0 s1 =>
      q.length ≤ maxQ ∧
      PathEvalInv rgs initReg.length h maxPosBits maxQ s0 ∧
      PathEvalInv rgs initReg.length h maxPosBits maxQ s1 ∧
      s0.2.2.2.2.1 = st.2.2.2.2.1 ∧ s0.2.2.2.2.2 = st.2.2.2.2.2 ∧
      s1.2.2.2.2.1 = st.2.2.2.2.1 ∧ s1.2.2.2.2.2 = st.2.2.2.2.2
    | .done _ _ => True := by
  rcases hinv with ⟨hc1, hc2, hpc, hreg, hpi, hsReg, hpos, hneg⟩
  by_cases hlt : st.2.1.2 < rgs.length
  · have hmem : rgs.getD st.2.1.2 (.gate (false, 0, [])) ∈ rgs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have hqg := hq_bound _ hmem
    simp only [pathEvalStep, hlt, ↓reduceIte]
    cases hg : rgs.getD st.2.1.2 (.gate (false, 0, [])) with
    | gate gc =>
      dsimp only [PathEvalInv]
      rcases gc with ⟨_ | _, t, cs⟩
      · refine ⟨⟨hc1, hc2, by omega, by simp [pathStep, hreg], hpi, hsReg, hpos, hneg⟩,
          by omega, by omega⟩
      · refine ⟨⟨hc1, hc2, by omega, by simp [pathStep, hreg],
          by simp only [pathStep, List.length_tail]; omega, hsReg, hpos, hneg⟩, by omega, by omega⟩
    | oracle ctrl targets =>
      rw [hg] at hqg
      dsimp only
      by_cases hact : (ctrl.elim true fun c => st.2.2.1.1.getD c false) = true
      · rw [ite_eq_left hact]
        dsimp only [PathEvalInv]
        refine ⟨by simpa using hqg,
          ⟨hc1, hc2, by omega, hreg, hpi, hsReg, hpos, hneg⟩,
          ⟨hc1, hc2, by omega, hreg, hpi, hsReg, hpos, hneg⟩,
          rfl, rfl, rfl, rfl⟩
      · rw [ite_eq_right hact]
        dsimp only [PathEvalInv]
        exact ⟨⟨hc1, hc2, by omega, hreg, hpi, hsReg, hpos, hneg⟩, by omega, by omega⟩
  · simp only [pathEvalStep, hlt, ↓reduceIte]
    by_cases hph : (!st.2.1.1) = true
    · rw [ite_eq_left hph]
      dsimp only [PathEvalInv]
      exact ⟨⟨hc1, hc2, Nat.zero_le _, rfl, by simp [length_bitsOfNat], Or.inr hreg, hpos, hneg⟩,
        by omega, by omega⟩
    · rw [ite_eq_right hph]
      have hpos'_le : (if ((st.2.2.2.1.1 == st.2.2.1.1 && st.2.2.2.1.1.headD false) &&
            !(st.2.2.2.1.2 ^^ st.2.2.1.2.2)) = true then st.2.2.2.2.1 + 1 else st.2.2.2.2.1) ≤
          st.2.2.2.2.1 + 1 := by split_ifs <;> omega
      have hneg'_le : (if ((st.2.2.2.1.1 == st.2.2.1.1 && st.2.2.2.1.1.headD false) &&
            (st.2.2.2.1.2 ^^ st.2.2.1.2.2)) = true then st.2.2.2.2.2 + 1 else st.2.2.2.2.2) ≤
          st.2.2.2.2.2 + 1 := by split_ifs <;> omega
      have hpos'_enc : (encNat (if ((st.2.2.2.1.1 == st.2.2.1.1 && st.2.2.2.1.1.headD false) &&
            !(st.2.2.2.1.2 ^^ st.2.2.1.2.2)) = true then st.2.2.2.2.1 + 1
          else st.2.2.2.2.1)).length ≤ maxPosBits :=
        length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hpos'_le hpos_lim)
      have hneg'_enc : (encNat (if ((st.2.2.2.1.1 == st.2.2.1.1 && st.2.2.2.1.1.headD false) &&
            (st.2.2.2.1.2 ^^ st.2.2.1.2.2)) = true then st.2.2.2.2.2 + 1
          else st.2.2.2.2.2)).length ≤ maxPosBits :=
        length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hneg'_le hneg_lim)
      by_cases h2 : st.1.2 + 1 < 2 ^ h
      · simp only [h2, ↓reduceIte]
        exact ⟨⟨hc1, h2, Nat.zero_le _, rfl, by simp [length_bitsOfNat], Or.inl rfl,
          hpos'_enc, hneg'_enc⟩, hpos'_le, hneg'_le⟩
      · simp only [h2, ↓reduceIte]
        by_cases h1 : st.1.1 + 1 < 2 ^ h
        · simp only [h1, ↓reduceIte]
          exact ⟨⟨h1, by positivity, Nat.zero_le _, rfl, by simp [length_bitsOfNat], Or.inl rfl,
            hpos'_enc, hneg'_enc⟩, hpos'_le, hneg'_le⟩
        · simp only [h1, ↓reduceIte]

/-! ### Helper Bounds for Uniform Circuits and Hadamard Counts -/

theorem realOracleHadamardCount_le_length (gs : List RealOracleGateCode) :
    realOracleHadamardCount gs ≤ gs.length := by
  rw [realOracleHadamardCount_eq_countP]
  exact List.countP_le_length

theorem computableInPolyTime_realOracleHadamardCount {γ : Type} {enc : γ ↪ List Bool}
    {gs : γ → List RealOracleGateCode}
    (hgs : ComputableInPolyTime gs enc (encList RealOracleGateCode.enc)) :
    ComputableInPolyTime (fun c => realOracleHadamardCount (gs c)) enc encUnary := by
  have hpred : ComputableInPolyTime
      (fun g : RealOracleGateCode => match g with | .gate (true, _, _) => true | _ => false)
      RealOracleGateCode.enc encBool := by
    have hgate : ComputableInPolyTime (fun gc : GateCode => gc.1) encGateCode encBool := by fun_prop
    have horb : ComputableInPolyTime (fun _ : Option ℕ × List ℕ => false)
        (encPair (encOption encUnary) (encList encUnary)) encBool :=
      ComputableInPolyTime.const false
    have hsum := ComputableInPolyTime.sumElim hgate horb
    have hconv : ComputableInPolyTime
        (fun g : RealOracleGateCode => match g with
          | .gate gc => Sum.inl gc
          | .oracle ctrl targets => Sum.inr (ctrl, targets))
        RealOracleGateCode.enc
        (encSum encGateCode (encPair (encOption encUnary) (encList encUnary))) :=
      (ComputableInPolyTime.id' (encIn := RealOracleGateCode.enc)).of_enc_eq fun g => by
        cases g <;> rfl
    refine (hsum.comp hconv).of_enc_eq fun g => ?_
    cases g with
    | gate gc => rcases gc with ⟨_ | _, _, _⟩ <;> rfl
    | oracle _ _ => rfl
  have hcount : ComputableInPolyTime
      (fun c => (gs c).countP fun g => match g with | .gate (true, _, _) => true | _ => false)
      enc encUnary :=
    ComputableInPolyTime.countPWithInput hgs
      (hpred.comp (ComputableInPolyTime.snd enc RealOracleGateCode.enc))
  exact hcount.of_enc_eq fun c => congrArg encUnary (realOracleHadamardCount_eq_countP (gs c))

theorem computableInPolyTime_inputBits {γ : Type} {enc : γ ↪ List Bool}
    {m : γ → ℕ} {x : γ → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun c => List.ofFn (inputState (m c) (x c))) enc encBits := by
  have heq (c : γ) : List.ofFn (inputState (m c) (x c)) =
      (List.range (m c)).map fun i => (x c).getD i false := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp [inputState]
  have hmap : ComputableInPolyTime
      (fun c => (List.range (m c)).map fun i => (x c).getD i false) enc (encList encBool) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary) false)
      hx (ComputableInPolyTime.range.comp hm)
  exact ((bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun c => by simp [heq]

theorem realifyOracleCodes_query_le {m : ℕ} {gs : List UnitaryOracleGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    ∀ g ∈ realifyOracleCodes m gs, match g with
      | .oracle _ targets => targets.length ≤ m
      | _ => True := by
  intro g hg
  obtain ⟨u, hu, hg⟩ := List.mem_flatMap.mp hg
  cases u with
  | gate c =>
    simp only [realifyOracleCode_gate, List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    trivial
  | oracle kind ctrl targets =>
    simp only [realifyOracleCode_oracle, List.mem_singleton] at hg
    subst hg
    have hwf := hgs _ hu
    cases ctrl with
    | none =>
      have hinj := (UnitaryOracleGateCode.wireEmb targets hwf.1 hwf.2).injective
      simpa using Fintype.card_le_of_injective _ hinj
    | some c =>
      have hinj := (UnitaryOracleGateCode.wireEmb (c :: targets) hwf.1 hwf.2).injective
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [List.length_cons, Fintype.card_fin] at hcard
      omega

theorem poly_bound_of_c_d (c d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, c * (n + 1) ^ d ≤ p.eval n := by
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n => ?_⟩
  simp


end Papers.arxiv_2504_19470
