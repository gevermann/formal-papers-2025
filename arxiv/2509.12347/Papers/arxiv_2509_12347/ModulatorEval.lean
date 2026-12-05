module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.ModulatorTables

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat-Array Pfaffian Circuit Evaluator

This module evaluates `pfaffianCircuit ℤ N` over `SubsetConvRing (Fin p) (ZMod q)` on a flat
`N × N` array of `2^p` tables in `O((|flatMat| + 2^p) · poly(N, p, log q, maxBits))` time and
space with zero `4^p` blowup:

* `evalPfaffianTables`, `evalPfaffianTables_eq_toTable`, `computableInO_evalPfaffianTables`.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### 5. Flat-Array Pfaffian Circuit Evaluator (`evalPfaffianTables`) -/

/-- Read wire `w`'s `2^p` table from a flat array of `numWires` concatenated `2^p` tables. -/
@[expose] def getWireTable (p twoPow numWires : ℕ) (flat : List ℕ) (w : ℕ) : List ℕ :=
  if w < numWires then sliceList (w * twoPow) twoPow flat else sqZero p

/-- Read argument `0` of a gate from `flat`, defaulting to `sqZero p` if missing/out-of-bounds. -/
@[expose] def getArg0Table (p twoPow numWires : ℕ) (flat : List ℕ) (args : List ℕ) : List ℕ :=
  if args.isEmpty then sqZero p else getWireTable p twoPow numWires flat (args.headD 0)

/-- Read argument `1` of a gate from `flat`, defaulting to `sqZero p` if missing/out-of-bounds. -/
@[expose] def getArg1Table (p twoPow numWires : ℕ) (flat : List ℕ) (args : List ℕ) : List ℕ :=
  if args.tail.isEmpty then sqZero p else getWireTable p twoPow numWires flat (args.tail.headD 0)

/-- Evaluate one encoded arithmetic gate `g : ArithOp ℤ × List ℕ` over
`SubsetConvRing (Fin p) (ZMod q)`. -/
@[expose] def evalFlatGate (q p twoPow numWires : ℕ) (flat : List ℕ)
    (g : ArithOp ℤ × List ℕ) : List ℕ :=
  if arithOpKind g.1 == 0 then
    sqAdd q p (getArg0Table p twoPow numWires flat g.2) (getArg1Table p twoPow numWires flat g.2)
  else if arithOpKind g.1 == 1 then
    sqMul q p (getArg0Table p twoPow numWires flat g.2) (getArg1Table p twoPow numWires flat g.2)
  else
    sqScalar q p (arithOpConstMod q g.1)

/-- Control part of the flat-array evaluator state: `(((q, p), (twoPow, numWires)), remGates)`. -/
private abbrev FlatCtrl := ((ℕ × ℕ) × (ℕ × ℕ)) × List (ArithOp ℤ × List ℕ)

/-- Full state of the flat-array circuit evaluator: `(ctrl, flatWires)`. -/
private abbrev FlatSt := FlatCtrl × List ℕ

/-- One gate-evaluation step on the flat wire array. -/
@[expose] def evalFlatStep
    (st : (((ℕ × ℕ) × (ℕ × ℕ)) × List (ArithOp ℤ × List ℕ)) × List ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × List (ArithOp ℤ × List ℕ)) × List ℕ :=
  if st.1.2.isEmpty then st
  else
    let ((q, p), (twoPow, numWires)) := st.1.1
    let g := st.1.2.headD (.const 0, [])
    ((((q, p), (twoPow, numWires + 1)), st.1.2.tail),
      st.2 ++ evalFlatGate q p twoPow numWires st.2 g)

/-- Evaluate `pfaffianCircuit ℤ N` over `SubsetConvRing (Fin p) (ZMod q)` on a flat `N × N` array
of `2^p` tables (row-major, matching `finProdFinEquiv`). -/
@[expose] def evalPfaffianTables (q p N : ℕ) (flatMat : List ℕ) : List ℕ :=
  if q == 0 then sqZero p
  else
    let code := pfaffianCode ℤ N
    let twoPow := 2 ^ p
    let finalSt := evalFlatStep^[code.1.length] ((((q, p), (twoPow, N * N)), code.1), flatMat)
    getWireTable p twoPow finalSt.1.1.2.2 finalSt.2 (code.2.headD 0)

private lemma sliceList_flatMap_const {α : Type*} (f : α → List ℕ) (B : ℕ)
    (hB : ∀ a, (f a).length = B) (vals : List α) {i : ℕ} (hi : i < vals.length) :
    sliceList (i * B) B (vals.flatMap f) = f vals[i] := by
  rw [sliceList_eq]
  induction vals generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hB]), List.take_of_length_le (by rw [hB])]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [Nat.succ_mul, Nat.add_comm, List.drop_append,
        List.drop_eq_nil_of_le (by rw [hB]; omega), List.nil_append, hB, Nat.add_sub_cancel_left]
      exact ih (by omega)

private lemma getWireTable_flatMap {q p : ℕ}
    (vals : List (SubsetConvRing (Fin p) (ZMod q))) (w : ℕ) :
    getWireTable p (2 ^ p) vals.length (vals.flatMap (toTable q p)) w =
      toTable q p (vals.getD w 0) := by
  unfold getWireTable
  split_ifs with hw
  · rw [sliceList_flatMap_const (toTable q p) (2 ^ p) (fun _ => length_tabulateLSB p _) vals hw,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      sqZero_eq_toTable q p]

private lemma evalFlatGate_flatMap {q p : ℕ} [NeZero q]
    (vals : List (SubsetConvRing (Fin p) (ZMod q))) (g : ArithOp ℤ × List ℕ) :
    evalFlatGate q p (2 ^ p) vals.length (vals.flatMap (toTable q p)) g =
      toTable q p (arithInterpretationWith ℤ (algebraMap ℤ (SubsetConvRing (Fin p) (ZMod q))) g.1
        fun a => g.2[a.val]?.elim 0 (vals.getD · 0)) := by
  rcases g with ⟨op, args⟩
  have harg0 : getArg0Table p (2 ^ p) vals.length (vals.flatMap (toTable q p)) args =
      toTable q p (args[0]?.elim 0 (vals.getD · 0)) := by
    cases args with
    | nil =>
      simp only [getArg0Table, List.isEmpty_nil, ↓reduceIte, List.getElem?_nil, Option.elim_none]
      exact sqZero_eq_toTable q p
    | cons a t => simp [getArg0Table, getWireTable_flatMap]
  have harg1 : getArg1Table p (2 ^ p) vals.length (vals.flatMap (toTable q p)) args =
      toTable q p (args[1]?.elim 0 (vals.getD · 0)) := by
    cases args with
    | nil =>
      simp only [getArg1Table, List.tail_nil, List.isEmpty_nil, ↓reduceIte, List.getElem?_nil,
        Option.elim_none]
      exact sqZero_eq_toTable q p
    | cons a t =>
      cases t with
      | nil =>
        simp only [getArg1Table, List.tail_cons, List.isEmpty_nil, ↓reduceIte, List.getElem?_cons,
          Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, List.getElem?_nil, Option.elim_none]
        exact sqZero_eq_toTable q p
      | cons b t' => simp [getArg1Table, getWireTable_flatMap]
  cases op with
  | add =>
    simp only [evalFlatGate, arithOpKind_add, beq_self_eq_true, ↓reduceIte, harg0, harg1,
      sqAdd_eq_toTable, arithInterpretationWith]
    rfl
  | mul =>
    simp only [evalFlatGate, arithOpKind_mul, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true,
      ↓reduceIte, harg0, harg1, sqMul_eq_toTable, arithInterpretationWith]
    rfl
  | const z =>
    simp only [evalFlatGate, arithOpKind_const, arithOpConstMod_const, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, sqScalar_eq_toTable, arithInterpretationWith]

/-- **Exact algebraic correctness of `evalPfaffianTables`**: on the flattened `N × N` tables of any
alternating matrix `A` over `SubsetConvRing (Fin p) (ZMod q)`, `evalPfaffianTables` outputs
`toTable q p (pfaffian A)`. -/
theorem evalPfaffianTables_eq_toTable {q p N : ℕ} [NeZero q]
    (A : Matrix (Fin N) (Fin N) (SubsetConvRing (Fin p) (ZMod q))) (hA : IsAlternating A) :
    evalPfaffianTables q p N
        ((List.ofFn fun idx : Fin (N * N) =>
          A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).flatMap (toTable q p)) =
      toTable q p (pfaffian A) := by
  let I := arithInterpretationWith ℤ (algebraMap ℤ (SubsetConvRing (Fin p) (ZMod q)))
  have hsteps : ∀ (gates : List (ArithOp ℤ × List ℕ))
      (vals : List (SubsetConvRing (Fin p) (ZMod q))),
      evalFlatStep^[gates.length]
          ((((q, p), (2 ^ p, vals.length)), gates), vals.flatMap (toTable q p)) =
        ((((q, p), (2 ^ p, (evalCode I 0 vals gates).length)), []),
          (evalCode I 0 vals gates).flatMap (toTable q p)) := by
    intro gates
    induction gates with
    | nil => intro vals; simp [evalCode]
    | cons g rest ih =>
      intro vals
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [evalFlatStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, evalFlatGate_flatMap]
      have happ : vals.flatMap (toTable q p) ++
          toTable q p (I g.1 fun a => g.2[a.val]?.elim 0 (vals.getD · 0)) =
          (evalCodeStep I 0 (vals, g)).flatMap (toTable q p) := by
        simp [evalCodeStep, List.flatMap_append]
      have hlen : vals.length + 1 = (evalCodeStep I 0 (vals, g)).length := by
        simp [evalCodeStep]
      rw [happ, hlen]
      simpa [evalCode] using ih (evalCodeStep I 0 (vals, g))
  have hq0 : (q == 0) = false := beq_false_of_ne (NeZero.ne q)
  rw [evalPfaffianTables, ite_eq_right (by simp [hq0])]
  dsimp only
  let x : Fin (N * N) → SubsetConvRing (Fin p) (ZMod q) :=
    fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hxlen : (List.ofFn x).length = N * N := List.length_ofFn
  have hrun := hsteps (pfaffianCode ℤ N).1 (List.ofFn x)
  rw [hxlen] at hrun
  rw [hrun]
  dsimp only
  rw [getWireTable_flatMap]
  have hcode : pfaffianCode ℤ N = (pfaffianCircuit ℤ N).code := (code_pfaffianCircuit ℤ N).symm
  have hout : (pfaffianCode ℤ N).2.headD 0 = ((pfaffianCircuit ℤ N).outputs 0).toNat := by
    rw [hcode, Circuit.code]; simp
  rw [hout, hcode, ← Circuit.eval_eq_getD (pfaffianCircuit ℤ N) I 0 x 0, eval_pfaffianCircuit hA]

private lemma polyTime_pfaffianCode :
    ComputableInPolyTime (pfaffianCode ℤ) encUnary (Circuit.encCode encArithOpInt) := by
  have hpair : ComputableInPolyTime (fun n : ℕ => (n * n, pfaffianCode ℤ n))
      encUnary (encPair encUnary (Circuit.encCode encArithOpInt)) := by
    obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := prop_Pfaffian_polyTime
    refine ⟨t, s, ht, hs, k, S, hfin, tm, fun n => ?_⟩
    simpa [Circuit.encCircuit_apply, code_pfaffianCircuit] using htm n
  exact (snd encUnary (Circuit.encCode encArithOpInt)).comp hpair

private lemma computableInO_getWireTable :
    ∃ d, ComputableInO
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ => getWireTable x.1.1.1 x.1.1.2 x.1.2.1 x.2 x.1.2.2)
      (encPair (encPair (encPair encUnary encNat) (encPair encNat encNat)) (encList encNat))
      (encList encNat)
      (fun x => (x.2.length + 2 ^ x.1.1.1 + 1) *
        (x.1.1.1 + (encNat x.1.1.2).length + (encNat x.1.2.1).length + (encNat x.1.2.2).length +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 2 ^ x.1.1.1 + 1) *
        (x.1.1.1 + (encNat x.1.1.2).length + (encNat x.1.2.1).length + (encNat x.1.2.2).length +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  let encCfg := encPair (encPair encUnary encNat) (encPair encNat encNat)
  let encIn := encPair encCfg (encList encNat)
  have hlt_p : ComputableInPolyTime (fun c : (ℕ × ℕ) × (ℕ × ℕ) => decide (c.2.2 < c.2.1))
      encCfg encBool :=
    ComputableInPolyTime.binary_lt.comp (((snd _ _).comp (snd _ _)).pair ((fst _ _).comp (snd _ _)))
  have hmul_p : ComputableInPolyTime
      (fun c : (ℕ × ℕ) × (ℕ × ℕ) => (c.2.2 * c.1.2, c.1.2)) encCfg (encPair encNat encNat) :=
    (ComputableInPolyTime.binary_mul' ((snd _ _).comp (snd _ _))
      ((snd _ _).comp (fst _ _))).pair ((snd _ _).comp (fst _ _))
  obtain ⟨dc, _, hdc⟩ := hlt_p.exists_degree
  obtain ⟨dm, _, hdm⟩ := hmul_p.exists_degree
  obtain ⟨ds, hslice⟩ := computableInO_sliceList
  obtain ⟨dz, hzero⟩ := computableInO_sqZero
  have hcfg := ComputableInO.fst encCfg (encList encNat)
  have hflat := ComputableInO.snd encCfg (encList encNat)
  have hp_o : ComputableInO (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ => x.1.1.1) encIn encUnary
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    ((ComputableInO.fst encUnary encNat).comp
      ((ComputableInO.fst (encPair encUnary encNat) (encPair encNat encNat)).comp hcfg)).mono 8
      (fun x => by
        dsimp only [Function.comp_def, encIn, encCfg]; rw [length_encPair, length_encPair]; omega)
      (fun x => by
        dsimp only [Function.comp_def, encIn, encCfg]; rw [length_encPair, length_encPair]; omega)
  have hcond := hdc.inO.comp hcfg
  have hthen := hslice.comp ((hdm.inO.comp hcfg).prod hflat)
  have helse := hzero.comp hp_o
  have hfull := hcond.ite hthen helse
  let D := max (max dc dm) (max ds dz) + 2
  refine ⟨D, (hfull.mono (64 * 12 ^ D + 64) (fun x => ?_) (fun x => ?_)).of_enc_eq fun x => by
    simp [getWireTable]⟩
  all_goals
    dsimp only [Function.comp_def, encIn, encCfg]
    set M := x.1.1.1 + (encNat x.1.1.2).length + (encNat x.1.2.1).length +
      (encNat x.1.2.2).length + (encNat x.2.length).length +
      listMax (fun n => (encNat n).length) x.2 + 1
    set L := x.2.length + 2 ^ x.1.1.1 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have hcfg_le : (encPair (encPair encUnary encNat) (encPair encNat encNat) x.1).length + 1 ≤
        8 * M := by
      rw [length_encPair, length_encPair, length_encPair, encUnary_apply, List.length_replicate]
      dsimp only [M]; omega
    have hflat_le : (encList encNat x.2).length ≤ 2 * ((x.2.length + 1) * M) :=
      (length_encList_le_listMax encNat x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
    have hin_le : (encPair (encPair (encPair encUnary encNat) (encPair encNat encNat))
        (encList encNat) x).length ≤ 16 * M + 2 * ((x.2.length + 1) * M) + 2 := by
      rw [length_encPair]; omega
    have hM_big : M ≤ L * M ^ D :=
      (Nat.le_self_pow (by dsimp only [D]; omega) _).trans (Nat.le_mul_of_pos_left _ hL1)
    have hLM_big : (x.2.length + 1) * M ≤ L * M ^ D :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_add_right x.2.length (2 ^ x.1.1.1)) 1)
        (Nat.le_self_pow (by dsimp only [D]; omega) _)
    have h1_big : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have h12D : 1 ≤ 12 ^ D := Nat.one_le_pow D 12 (by decide)
    have hcfg_pow : ∀ e ≤ D,
        ((encPair (encPair encUnary encNat) (encPair encNat encNat) x.1).length + 1) ^ e ≤
          12 ^ D * (L * M ^ D) := fun e he => by
      calc _ ≤ (8 * M) ^ e := Nat.pow_le_pow_left hcfg_le e
        _ = 8 ^ e * M ^ e := Nat.mul_pow 8 M e
        _ ≤ 12 ^ D * M ^ D := Nat.mul_le_mul
            ((Nat.pow_le_pow_left (by decide) e).trans (Nat.pow_le_pow_right (by decide) he))
            (hpowM e he)
        _ ≤ 12 ^ D * (L * M ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1)
    have hmul_len : (encNat (x.1.2.2 * x.1.1.2)).length ≤ M :=
      (length_encNat_mul_le x.1.2.2 x.1.1.2).trans (by dsimp only [M]; omega)
    have hslice_big : (x.2.length + 1) *
        ((encNat (x.1.2.2 * x.1.1.2)).length + (encNat x.1.1.2).length +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ ds ≤
        12 ^ D * (L * M ^ D) := by
      have hbase : (encNat (x.1.2.2 * x.1.1.2)).length + (encNat x.1.1.2).length +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1 ≤ 4 * M := by
        dsimp only [M] at hmul_len ⊢; omega
      have hp : _ ^ ds ≤ 12 ^ D * M ^ D :=
        (Nat.pow_le_pow_left hbase ds).trans
          ((Nat.mul_pow 4 M ds).symm ▸ Nat.mul_le_mul
            ((Nat.pow_le_pow_left (by decide) ds).trans
              (Nat.pow_le_pow_right (by decide) (by omega)))
            (hpowM ds (by omega)))
      calc _ ≤ L * (12 ^ D * M ^ D) :=
            Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_add_right x.2.length (2 ^ x.1.1.1)) 1) hp
        _ = 12 ^ D * (L * M ^ D) := by ring
    have hzero_big : 2 ^ x.1.1.1 * (x.1.1.1 + 1) ^ dz ≤ L * M ^ D :=
      Nat.mul_le_mul
        ((Nat.le_add_left (2 ^ x.1.1.1) x.2.length).trans (Nat.le_add_right _ 1))
        ((Nat.pow_le_pow_left (by dsimp only [M]; omega) dz).trans
          (hpowM dz (by dsimp only [D]; omega)))
    have hmul_12 : L * M ^ D ≤ 12 ^ D * (L * M ^ D) := Nat.le_mul_of_pos_left _ h12D
    have h1 := hcfg_pow dc (by dsimp only [D]; omega)
    have h2 := hcfg_pow dm (by dsimp only [D]; omega)
    have hrhs : (64 * 12 ^ D + 64) * (L * M ^ D + 1) =
        64 * (12 ^ D * (L * M ^ D)) + 64 * 12 ^ D + 64 * (L * M ^ D) + 64 := by ring
    rw [hrhs]
    split_ifs <;> linarith

private lemma length_sqZero (p : ℕ) : (sqZero p).length = 2 ^ p := by
  have h : ∀ k : ℕ, ((fun L : List ℕ => L ++ L)^[k] [0]).length = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', List.length_append, ih, pow_succ, Nat.mul_two]
  exact h p

private lemma mem_sqZero_eq_zero {p x : ℕ} (hx : x ∈ sqZero p) : x = 0 := by
  have h : ∀ k : ℕ, ∀ y ∈ (fun L : List ℕ => L ++ L)^[k] [0], y = 0 := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply', List.mem_append] at hy
      exact hy.elim (ih y) (ih y)
  exact h p x hx

private lemma getWireTable_bounds (p twoPow numWires : ℕ) (flat : List ℕ) (w : ℕ) :
    (getWireTable p twoPow numWires flat w).length ≤ max twoPow (2 ^ p) ∧
    (getWireTable p twoPow numWires flat w).length ≤ flat.length + 2 ^ p ∧
    listMax (fun n => (encNat n).length) (getWireTable p twoPow numWires flat w) ≤
      listMax (fun n => (encNat n).length) flat := by
  unfold getWireTable
  split_ifs
  · rw [sliceList_eq]
    refine ⟨(List.length_take_le _ _).trans (le_max_left _ _),
      ((List.length_take_le' _ _).trans (by simp : (flat.drop _).length ≤ flat.length)).trans
        (Nat.le_add_right _ _),
      listMax_le fun y hy =>
        le_listMax (f := fun n => (encNat n).length)
          (List.mem_of_mem_drop (List.mem_of_mem_take hy))⟩
  · rw [length_sqZero]
    refine ⟨le_max_right _ _, Nat.le_add_left _ _, listMax_le fun y hy => ?_⟩
    rw [mem_sqZero_eq_zero hy]; simp [encNat_apply]

private lemma getArg0Table_bounds (p twoPow numWires : ℕ) (flat args : List ℕ) :
    (getArg0Table p twoPow numWires flat args).length ≤ max twoPow (2 ^ p) ∧
    (getArg0Table p twoPow numWires flat args).length ≤ flat.length + 2 ^ p ∧
    listMax (fun n => (encNat n).length) (getArg0Table p twoPow numWires flat args) ≤
      listMax (fun n => (encNat n).length) flat := by
  unfold getArg0Table
  split_ifs
  · rw [length_sqZero]
    refine ⟨le_max_right _ _, Nat.le_add_left _ _, listMax_le fun y hy => ?_⟩
    rw [mem_sqZero_eq_zero hy]; simp [encNat_apply]
  · exact getWireTable_bounds p twoPow numWires flat (args.headD 0)

private lemma getArg1Table_bounds (p twoPow numWires : ℕ) (flat args : List ℕ) :
    (getArg1Table p twoPow numWires flat args).length ≤ max twoPow (2 ^ p) ∧
    (getArg1Table p twoPow numWires flat args).length ≤ flat.length + 2 ^ p ∧
    listMax (fun n => (encNat n).length) (getArg1Table p twoPow numWires flat args) ≤
      listMax (fun n => (encNat n).length) flat := by
  unfold getArg1Table
  split_ifs
  · rw [length_sqZero]
    refine ⟨le_max_right _ _, Nat.le_add_left _ _, listMax_le fun y hy => ?_⟩
    rw [mem_sqZero_eq_zero hy]; simp [encNat_apply]
  · exact getWireTable_bounds p twoPow numWires flat (args.tail.headD 0)

private lemma mem_evalFlatGate_lt {q p numWires : ℕ} (hq : 0 < q) (flat : List ℕ)
    (g : ArithOp ℤ × List ℕ) :
    (evalFlatGate q p (2 ^ p) numWires flat g).length ≤ 2 ^ p ∧
    ∀ y ∈ evalFlatGate q p (2 ^ p) numWires flat g, y < q := by
  have ha := (getArg0Table_bounds p (2 ^ p) numWires flat g.2).1
  have hb := (getArg1Table_bounds p (2 ^ p) numWires flat g.2).1
  rw [max_self] at ha hb
  unfold evalFlatGate
  split_ifs
  · refine ⟨by rw [length_sqAdd]; omega, fun y hy => ?_⟩
    obtain ⟨u, v, rfl⟩ := mem_zipTab_exists hy
    exact Nat.mod_lt _ hq
  · refine ⟨length_sqMul_le_of_le q p _ _ ha hb, fun y hy => ?_⟩
    obtain ⟨u, v, rfl⟩ := mem_zipTab_exists hy
    exact Nat.mod_lt _ hq
  · refine ⟨(length_sqScalar q p _).le, fun y hy => ?_⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    exact Nat.mod_lt _ hq

lemma evalPfaffianTables_bounds {q p N : ℕ} (hq : 0 < q) {flatMat : List ℕ}
    (hflat : ∀ y ∈ flatMat, y < q) :
    (evalPfaffianTables q p N flatMat).length ≤ 2 ^ p ∧
      ∀ y ∈ evalPfaffianTables q p N flatMat, y < q := by
  have hq0 : (q == 0) = false := beq_false_of_ne hq.ne'
  rw [evalPfaffianTables, ite_eq_right (by simp [hq0])]
  dsimp only
  have hzero : (sqZero p).length = 2 ^ p ∧ ∀ y ∈ sqZero p, y < q := by
    have hlen : ∀ k : ℕ, ((fun L : List ℕ => L ++ L)^[k] [0]).length = 2 ^ k ∧
        ∀ y ∈ ((fun L : List ℕ => L ++ L)^[k] [0]), y = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', List.length_append, ih.1, pow_succ, Nat.mul_two]
        exact ⟨rfl, fun y hy => (List.mem_append.mp hy).elim (ih.2 y) (ih.2 y)⟩
    exact ⟨(hlen p).1, fun y hy => by rw [(hlen p).2 y hy]; exact hq⟩
  have hcfg : ∀ j,
      let st := evalFlatStep^[j] ((((q, p), (2 ^ p, N * N)), (pfaffianCode ℤ N).1), flatMat)
      st.1.1.1 = (q, p) ∧ st.1.1.2.1 = 2 ^ p := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih => rw [Function.iterate_succ_apply', evalFlatStep]; split_ifs <;> exact ih
  have hstep : ∀ k, ∀ y ∈ (evalFlatStep^[k]
      ((((q, p), (2 ^ p, N * N)), (pfaffianCode ℤ N).1), flatMat)).2, y < q := by
    intro k
    induction k with
    | zero => exact hflat
    | succ k ih =>
      rw [Function.iterate_succ_apply', evalFlatStep]
      split_ifs
      · exact ih
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact ih y hy
        · obtain ⟨hqp, h2p⟩ := hcfg k
          rw [congrArg Prod.fst hqp, congrArg Prod.snd hqp, h2p] at hy
          exact (mem_evalFlatGate_lt hq _ _).2 y hy
  have hfinal := hstep (pfaffianCode ℤ N).1.length
  unfold getWireTable
  split_ifs
  · rw [sliceList_eq]
    exact ⟨List.length_take_le _ _,
      fun y hy => hfinal y (List.mem_of_mem_drop (List.mem_of_mem_take hy))⟩
  · exact ⟨hzero.1.le, hzero.2⟩

lemma mono_same {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T T' : α → ℕ}
    (h : ComputableInO f encIn encOut T T) (c : ℕ) (hc : ∀ x, T x ≤ c * (T' x + 1)) :
    ComputableInO f encIn encOut T' T' :=
  h.mono c hc hc

lemma mono_of_space_le {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T S T' : α → ℕ}
    (h : ComputableInO f encIn encOut T S) (hST : ∀ x, S x ≤ T x)
    (c : ℕ) (hc : ∀ x, T x ≤ c * (T' x + 1)) :
    ComputableInO f encIn encOut T' T' :=
  h.mono c hc fun x => (hST x).trans (hc x)

private lemma computableInO_evalFlatStep :
    ∃ d, ComputableInO evalFlatStep
      (encPair
        (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
          (encList (Circuit.encGate encArithOpInt)))
        (encList encNat))
      (encPair
        (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
          (encList (Circuit.encGate encArithOpInt)))
        (encList encNat))
      (fun st => (st.2.length + 2 ^ st.1.1.1.2 + 1) *
        ((encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
            (encList (Circuit.encGate encArithOpInt)) st.1).length +
          (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ d)
      (fun st => (st.2.length + 2 ^ st.1.1.1.2 + 1) *
        ((encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
            (encList (Circuit.encGate encArithOpInt)) st.1).length +
          (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ d) := by
  let encGate := Circuit.encGate encArithOpInt
  let encHdr := encPair (encPair encNat encUnary) (encPair encNat encNat)
  let encCtrl := encPair encHdr (encList encGate)
  let encSt := encPair encCtrl (encList encNat)
  let encCfg := encPair (encPair encUnary encNat) (encPair encNat encNat)
  have hhdr : ComputableInPolyTime (Prod.fst : FlatCtrl → (ℕ × ℕ) × (ℕ × ℕ)) encCtrl encHdr :=
    fst encHdr (encList encGate)
  have hQP_p : ComputableInPolyTime (fun c : FlatCtrl => c.1.1) encCtrl (encPair encNat encUnary) :=
    (fst (encPair encNat encUnary) (encPair encNat encNat)).comp hhdr
  have hP_p : ComputableInPolyTime (fun c : FlatCtrl => c.1.1.2) encCtrl encUnary :=
    (snd encNat encUnary).comp hQP_p
  have htw : ComputableInPolyTime (fun c : FlatCtrl => c.1.2.1) encCtrl encNat :=
    (fst encNat encNat).comp ((snd (encPair encNat encUnary) (encPair encNat encNat)).comp hhdr)
  have hnw : ComputableInPolyTime (fun c : FlatCtrl => c.1.2.2) encCtrl encNat :=
    (snd encNat encNat).comp ((snd (encPair encNat encUnary) (encPair encNat encNat)).comp hhdr)
  have hEmpty_p : ComputableInPolyTime (fun c : FlatCtrl => c.2.isEmpty) encCtrl encBool :=
    (ComputableInPolyTime.listIsEmpty' encGate).comp (snd _ _)
  have hNextCtrl_p : ComputableInPolyTime
      (fun c : FlatCtrl => (((c.1.1, (c.1.2.1, c.1.2.2 + 1)), c.2.tail))) encCtrl encCtrl := by
    have hnw1 : ComputableInPolyTime (fun c : FlatCtrl => c.1.2.2 + 1) encCtrl encNat :=
      ComputableInPolyTime.binary_add' hnw (const 1)
    have htail : ComputableInPolyTime (fun c : FlatCtrl => c.2.tail) encCtrl (encList encGate) :=
      (ComputableInPolyTime.listTail encGate).comp (snd encHdr (encList encGate))
    have hpair1 : ComputableInPolyTime (fun c : FlatCtrl => (c.1.2.1, c.1.2.2 + 1))
        encCtrl (encPair encNat encNat) := htw.pair hnw1
    have hpair2 : ComputableInPolyTime (fun c : FlatCtrl => (c.1.1, (c.1.2.1, c.1.2.2 + 1)))
        encCtrl encHdr := hQP_p.pair hpair1
    exact hpair2.pair htail
  have hHeadGate_p : ComputableInPolyTime (fun c : FlatCtrl => c.2.headD (.const 0, []))
      encCtrl encGate :=
    (ComputableInPolyTime.headD (encA := encGate) (.const 0, [])).comp (snd _ _)
  have hKind0_p : ComputableInPolyTime
      (fun c : FlatCtrl => arithOpKind (c.2.headD (.const 0, [])).1 == 0) encCtrl encBool :=
    ComputableInPolyTime.unary_beq
      (polyTime_arithOpKind.comp ((fst _ _).comp hHeadGate_p)) (const 0)
  have hKind1_p : ComputableInPolyTime
      (fun c : FlatCtrl => arithOpKind (c.2.headD (.const 0, [])).1 == 1) encCtrl encBool :=
    ComputableInPolyTime.unary_beq
      (polyTime_arithOpKind.comp ((fst _ _).comp hHeadGate_p)) (const 1)
  have hConst_p : ComputableInPolyTime
      (fun c : FlatCtrl => ((c.1.1.1, c.1.1.2), arithOpConstMod c.1.1.1 (c.2.headD (.const 0,
        [])).1))
      encCtrl (encPair (encPair encNat encUnary) encNat) :=
    hQP_p.pair (polyTime_arithOpConstMod.comp
      (((fst encNat encUnary).comp hQP_p).pair
        ((fst encArithOpInt (encList encNat)).comp hHeadGate_p)))
  have hArgs_p : ComputableInPolyTime (fun c : FlatCtrl => (c.2.headD (.const 0, [])).2)
      encCtrl (encList encNat) := (snd _ _).comp hHeadGate_p
  have hArg0Empty_p : ComputableInPolyTime
      (fun c : FlatCtrl => (c.2.headD (.const 0, [])).2.isEmpty) encCtrl encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hArgs_p
  have hArg1Empty_p : ComputableInPolyTime
      (fun c : FlatCtrl => (c.2.headD (.const 0, [])).2.tail.isEmpty) encCtrl encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp
      ((ComputableInPolyTime.listTail encNat).comp hArgs_p)
  have hp_tw : ComputableInPolyTime (fun c : FlatCtrl => (c.1.1.2, c.1.2.1))
      encCtrl (encPair encUnary encNat) := hP_p.pair htw
  have hCfg0_p : ComputableInPolyTime
      (fun c : FlatCtrl => ((c.1.1.2, c.1.2.1), (c.1.2.2, (c.2.headD (.const 0, [])).2.headD 0)))
      encCtrl encCfg := by
    have ha0 : ComputableInPolyTime (fun c : FlatCtrl => (c.2.headD (.const 0, [])).2.headD 0)
        encCtrl encNat := (ComputableInPolyTime.headD (encA := encNat) 0).comp hArgs_p
    have hr : ComputableInPolyTime (fun c : FlatCtrl => (c.1.2.2, (c.2.headD (.const 0,
      [])).2.headD 0))
        encCtrl (encPair encNat encNat) := hnw.pair ha0
    exact hp_tw.pair hr
  have hCfg1_p : ComputableInPolyTime
      (fun c : FlatCtrl =>
        ((c.1.1.2, c.1.2.1), (c.1.2.2, (c.2.headD (.const 0, [])).2.tail.headD 0)))
      encCtrl encCfg := by
    have ha1 : ComputableInPolyTime (fun c : FlatCtrl => (c.2.headD (.const 0, [])).2.tail.headD 0)
        encCtrl encNat := (ComputableInPolyTime.headD (encA := encNat) 0).comp
      ((ComputableInPolyTime.listTail encNat).comp hArgs_p)
    have hr : ComputableInPolyTime
        (fun c : FlatCtrl => (c.1.2.2, (c.2.headD (.const 0, [])).2.tail.headD 0))
        encCtrl (encPair encNat encNat) := hnw.pair ha1
    exact hp_tw.pair hr
  obtain ⟨dE, _, hE⟩ := hEmpty_p.exists_degree
  obtain ⟨dN, _, hN⟩ := hNextCtrl_p.exists_degree
  obtain ⟨dK0, _, hK0⟩ := hKind0_p.exists_degree
  obtain ⟨dK1, _, hK1⟩ := hKind1_p.exists_degree
  obtain ⟨dC, _, hC⟩ := hConst_p.exists_degree
  obtain ⟨dA0E, _, hA0E⟩ := hArg0Empty_p.exists_degree
  obtain ⟨dA1E, _, hA1E⟩ := hArg1Empty_p.exists_degree
  obtain ⟨dC0, _, hC0⟩ := hCfg0_p.exists_degree
  obtain ⟨dC1, _, hC1⟩ := hCfg1_p.exists_degree
  obtain ⟨dP, _, hP⟩ := hP_p.exists_degree
  obtain ⟨dQP, _, hQP⟩ := hQP_p.exists_degree
  obtain ⟨dw, hwire⟩ := computableInO_getWireTable
  obtain ⟨dz, hzero⟩ := computableInO_sqZero
  obtain ⟨da, hadd⟩ := computableInO_sqAdd
  obtain ⟨dm, hmul⟩ := computableInO_sqMul
  obtain ⟨dsc, hsc⟩ := computableInO_sqScalar
  have hctrl := ComputableInO.fst encCtrl (encList encNat)
  have hflat := ComputableInO.snd encCtrl (encList encNat)
  have harg0 := (hA0E.inO.comp hctrl).ite (hzero.comp (hP.inO.comp hctrl))
    (hwire.comp ((hC0.inO.comp hctrl).prod hflat))
  have harg1 := (hA1E.inO.comp hctrl).ite (hzero.comp (hP.inO.comp hctrl))
    (hwire.comp ((hC1.inO.comp hctrl).prod hflat))
  have hgate_add := hadd.comp ((hQP.inO.comp hctrl).prod (harg0.prod harg1))
  have hgate_mul := hmul.comp ((hQP.inO.comp hctrl).prod (harg0.prod harg1))
  have hgate_sc := hsc.comp (hC.inO.comp hctrl)
  have hgate := (hK0.inO.comp hctrl).ite hgate_add ((hK1.inO.comp hctrl).ite hgate_mul hgate_sc)
  have hfull := (hE.inO.comp hctrl).ite (ComputableInO.id' (encMid := encSt))
    ((hN.inO.comp hctrl).prod (ComputableInO.listAppend' hflat hgate))
  let D := dE + dN + dK0 + dK1 + dC + dA0E + dA1E + dC0 + dC1 + dP + dQP + dw + dz + da + dm +
    dsc + 2
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, (mono_same hfull (256 * 10 ^ D + 256) fun st => ?_).of_enc_eq fun st => by
    simp only [evalFlatStep, evalFlatGate, getArg0Table, getArg1Table, Function.comp_def]
    split_ifs <;> rfl⟩
  dsimp only [Function.comp_def, encSt, encCtrl, encHdr, encCfg]
  set C := (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
    (encList encGate) st.1).length + (encNat st.2.length).length +
    listMax (fun n => (encNat n).length) st.2 + 1
  set L := st.2.length + 2 ^ st.1.1.1.2 + 1
  have hC1 : 1 ≤ C := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hpowC : ∀ e ≤ D, C ^ e ≤ C ^ D := fun e he => Nat.pow_le_pow_right hC1 he
  have h10D : 1 ≤ 10 ^ D := Nat.one_le_pow D 10 (by decide)
  have hC_big : C ≤ L * C ^ D :=
    (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
  have h1_big : 1 ≤ L * C ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hC1)
  have hLC_big : (st.2.length + 1) * C ≤ L * C ^ D :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_add_right st.2.length (2 ^ st.1.1.1.2)) 1)
      (Nat.le_self_pow hD_pos _)
  have hflat_le : (encList encNat st.2).length ≤ 2 * ((st.2.length + 1) * C) :=
    (length_encList_le_listMax encNat st.2).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [C]; omega)))
  have hst_le : (encPair (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
      (encList encGate)) (encList encNat) st).length ≤
        2 * C + 2 * ((st.2.length + 1) * C) + 1 := by
    have h1 : (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length ≤ C := by dsimp only [C]; omega
    rw [length_encPair]; omega
  have hst_big : (encPair (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
      (encList encGate)) (encList encNat) st).length ≤ 5 * (L * C ^ D) := by linarith
  have hctrl_pow : ∀ e ≤ D,
      ((encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length + 1) ^ e ≤ L * C ^ D := fun e he =>
    ((Nat.pow_le_pow_left (by dsimp only [C]; omega) e).trans (hpowC e he)).trans
      (Nat.le_mul_of_pos_left _ hL1)
  have hctrl_le :
      st.1.1.1.2 + (encNat st.1.1.1.1).length + (encNat st.1.1.2.1).length +
        (encNat st.1.1.2.2).length ≤
      (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length := by
    rw [length_encPair, length_encPair, length_encPair, length_encPair,
      encUnary_apply, List.length_replicate]
    omega
  have hhead_le : (encGate (st.1.2.headD (.const 0, []))).length ≤
      (encList encGate st.1.2).length + (encGate (.const 0, [])).length :=
    length_enc_headD_le encGate (.const 0, []) st.1.2
  have hhead_c : (encGate (.const 0, [])).length ≤ 6 := by decide
  have hargs_le : (encList encNat (st.1.2.headD (.const 0, [])).2).length ≤
      (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length + 6 := by
    have h2 : (encGate (st.1.2.headD (.const 0, []))).length ≤
        (encList encGate st.1.2).length + 6 := hhead_le.trans (by omega)
    have h3 : (encList encGate st.1.2).length ≤
        (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
          (encList encGate) st.1).length := by rw [length_encPair]; omega
    have h4 : (encList encNat (st.1.2.headD (.const 0, [])).2).length ≤
        (encGate (st.1.2.headD (.const 0, []))).length := by
      dsimp only [encGate, Circuit.encGate]; rw [length_encPair]; omega
    omega
  have ha0_len : (encNat ((st.1.2.headD (.const 0, [])).2.headD 0)).length ≤ C + 6 := by
    have h0 : (encNat 0).length = 0 := rfl
    have h1 := length_enc_headD_le encNat 0 (st.1.2.headD (.const 0, [])).2
    rw [h0] at h1
    have hC_ge : (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length ≤ C := by dsimp only [C]; omega
    omega
  have ha1_len : (encNat ((st.1.2.headD (.const 0, [])).2.tail.headD 0)).length ≤ C + 6 := by
    have h0 : (encNat 0).length = 0 := rfl
    have h1 := length_enc_headD_le encNat 0 (st.1.2.headD (.const 0, [])).2.tail
    have h2 := length_encList_tail_le encNat (st.1.2.headD (.const 0, [])).2
    rw [h0] at h1
    have hC_ge : (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length ≤ C := by dsimp only [C]; omega
    omega
  have hconst_len :
      (encNat (arithOpConstMod st.1.1.1.1 (st.1.2.headD (.const 0, [])).1)).length ≤
        2 * C + 6 := by
    have h1 := length_encNat_arithOpConstMod_le st.1.1.1.1 (st.1.2.headD (.const 0, [])).1
    have h2 : (encArithOpInt (st.1.2.headD (.const 0, [])).1).length ≤
        (encGate (st.1.2.headD (.const 0, []))).length := by
      dsimp only [encGate, Circuit.encGate]; rw [length_encPair]; omega
    have h3 : (encList encGate st.1.2).length ≤
        (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
          (encList encGate) st.1).length := by rw [length_encPair]; omega
    have hC_ge : (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length ≤ C := by dsimp only [C]; omega
    omega
  have hbase_pow : ∀ (X e : ℕ), X ≤ 10 * C → e ≤ D → X ^ e ≤ 10 ^ D * C ^ D := fun X e hX he => by
    calc X ^ e ≤ (10 * C) ^ e := Nat.pow_le_pow_left hX e
      _ = 10 ^ e * C ^ e := Nat.mul_pow 10 C e
      _ ≤ 10 ^ D * C ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowC e he)
  have hC_ctrl_sum : st.1.1.1.2 + (encNat st.1.1.1.1).length + (encNat st.1.1.2.1).length +
      (encNat st.1.1.2.2).length + (encNat st.2.length).length +
      listMax (fun n => (encNat n).length) st.2 + 1 ≤ C := by
    have hC_def : C = (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
        (encList encGate) st.1).length + (encNat st.2.length).length +
        listMax (fun n => (encNat n).length) st.2 + 1 := rfl
    omega
  have hw0_big : L *
      (st.1.1.1.2 + (encNat st.1.1.2.1).length + (encNat st.1.1.2.2).length +
        (encNat ((st.1.2.headD (.const 0, [])).2.headD 0)).length +
        (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ dw ≤
      10 ^ D * (L * C ^ D) := by
    have hb : st.1.1.1.2 + (encNat st.1.1.2.1).length + (encNat st.1.1.2.2).length +
        (encNat ((st.1.2.headD (.const 0, [])).2.headD 0)).length +
        (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1 ≤ 10 * C := by
      omega
    have hp := hbase_pow _ dw hb (by dsimp only [D]; omega)
    calc _ ≤ L * (10 ^ D * C ^ D) := Nat.mul_le_mul le_rfl hp
      _ = 10 ^ D * (L * C ^ D) := by ring
  have hw1_big : L *
      (st.1.1.1.2 + (encNat st.1.1.2.1).length + (encNat st.1.1.2.2).length +
        (encNat ((st.1.2.headD (.const 0, [])).2.tail.headD 0)).length +
        (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ dw ≤
      10 ^ D * (L * C ^ D) := by
    have hb : st.1.1.1.2 + (encNat st.1.1.2.1).length + (encNat st.1.1.2.2).length +
        (encNat ((st.1.2.headD (.const 0, [])).2.tail.headD 0)).length +
        (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1 ≤ 10 * C := by
      omega
    have hp := hbase_pow _ dw hb (by dsimp only [D]; omega)
    calc _ ≤ L * (10 ^ D * C ^ D) := Nat.mul_le_mul le_rfl hp
      _ = 10 ^ D * (L * C ^ D) := by ring
  have hz_big : 2 ^ st.1.1.1.2 * (st.1.1.1.2 + 1) ^ dz ≤ L * C ^ D :=
    Nat.mul_le_mul ((Nat.le_add_left (2 ^ st.1.1.1.2) st.2.length).trans (Nat.le_add_right _ 1))
      ((Nat.pow_le_pow_left (show st.1.1.1.2 + 1 ≤ C by omega) dz).trans
        (hpowC dz (by dsimp only [D]; omega)))
  have hsc_big : 2 ^ st.1.1.1.2 *
      (st.1.1.1.2 + (encNat st.1.1.1.1).length +
        (encNat (arithOpConstMod st.1.1.1.1 (st.1.2.headD (.const 0, [])).1)).length + 1) ^ dsc ≤
      10 ^ D * (L * C ^ D) := by
    have hb : st.1.1.1.2 + (encNat st.1.1.1.1).length +
        (encNat (arithOpConstMod st.1.1.1.1 (st.1.2.headD (.const 0, [])).1)).length + 1 ≤
        10 * C := by omega
    have hp := hbase_pow _ dsc hb (by dsimp only [D]; omega)
    calc _ ≤ L * (10 ^ D * C ^ D) :=
          Nat.mul_le_mul
            ((Nat.le_add_left (2 ^ st.1.1.1.2) st.2.length).trans (Nat.le_add_right _ 1)) hp
      _ = 10 ^ D * (L * C ^ D) := by ring
  set a0 := if (st.1.2.headD (.const 0, [])).2.isEmpty = true then sqZero st.1.1.1.2
    else getWireTable st.1.1.1.2 st.1.1.2.1 st.1.1.2.2 st.2 ((st.1.2.headD (.const 0,
      [])).2.headD 0)
  set a1 := if (st.1.2.headD (.const 0, [])).2.tail.isEmpty = true then sqZero st.1.1.1.2
    else getWireTable st.1.1.1.2 st.1.1.2.1 st.1.1.2.2 st.2
      ((st.1.2.headD (.const 0, [])).2.tail.headD 0)
  have hb0 : a0.length ≤ st.2.length + 2 ^ st.1.1.1.2 ∧
      listMax (fun n => (encNat n).length) a0 ≤ listMax (fun n => (encNat n).length) st.2 + 1 := by
    have h := getArg0Table_bounds st.1.1.1.2 st.1.1.2.1 st.1.1.2.2 st.2
      (st.1.2.headD (.const 0, [])).2
    exact ⟨h.2.1, h.2.2.trans (Nat.le_add_right _ 1)⟩
  have hb1 : a1.length ≤ st.2.length + 2 ^ st.1.1.1.2 ∧
      listMax (fun n => (encNat n).length) a1 ≤ listMax (fun n => (encNat n).length) st.2 + 1 := by
    have h := getArg1Table_bounds st.1.1.1.2 st.1.1.2.1 st.1.1.2.2 st.2
      (st.1.2.headD (.const 0, [])).2
    exact ⟨h.2.1, h.2.2.trans (Nat.le_add_right _ 1)⟩
  have hadd_big : (a0.length + a1.length + 1) *
      (st.1.1.1.2 + (encNat st.1.1.1.1).length + listMax (fun n => (encNat n).length) a0 +
        listMax (fun n => (encNat n).length) a1 + 1) ^ da ≤ 2 * (10 ^ D * (L * C ^ D)) := by
    have hb : st.1.1.1.2 + (encNat st.1.1.1.1).length + listMax (fun n => (encNat n).length) a0 +
        listMax (fun n => (encNat n).length) a1 + 1 ≤ 10 * C := by omega
    have hp := hbase_pow _ da hb (by dsimp only [D]; omega)
    have hlen_a : a0.length + a1.length + 1 ≤ 2 * L := by dsimp only [L]; omega
    calc _ ≤ (2 * L) * (10 ^ D * C ^ D) := Nat.mul_le_mul hlen_a hp
      _ = 2 * (10 ^ D * (L * C ^ D)) := by ring
  have hmul_big : (a0.length + a1.length + 2 ^ st.1.1.1.2) *
      (st.1.1.1.2 + (encNat st.1.1.1.1).length + listMax (fun n => (encNat n).length) a0 +
        listMax (fun n => (encNat n).length) a1 + 1) ^ dm ≤ 3 * (10 ^ D * (L * C ^ D)) := by
    have hb : st.1.1.1.2 + (encNat st.1.1.1.1).length + listMax (fun n => (encNat n).length) a0 +
        listMax (fun n => (encNat n).length) a1 + 1 ≤ 10 * C := by omega
    have hp := hbase_pow _ dm hb (by dsimp only [D]; omega)
    have hlen_m : a0.length + a1.length + 2 ^ st.1.1.1.2 ≤ 3 * L := by dsimp only [L]; omega
    calc _ ≤ (3 * L) * (10 ^ D * C ^ D) := Nat.mul_le_mul hlen_m hp
      _ = 3 * (10 ^ D * (L * C ^ D)) := by ring
  have h10_big : L * C ^ D ≤ 10 ^ D * (L * C ^ D) := Nat.le_mul_of_pos_left _ h10D
  have hite : ∀ (b : Bool) (u v : ℕ), (if b = true then u else v) ≤ u + v := by
    intro b u v; cases b
    · exact Nat.le_add_left v u
    · exact Nat.le_add_right u v
  set sLen := (encPair (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
    (encList encGate)) (encList encNat) st).length
  set cLen := (encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
    (encList encGate) st.1).length
  have ha0_t :
      (if (st.1.2.headD (.const 0, [])).2.isEmpty = true then
          sLen + (cLen + 1) ^ dP + 2 ^ st.1.1.1.2 * (st.1.1.1.2 + 1) ^ dz
        else
          sLen + (cLen + 1) ^ dC0 + sLen +
            L * (st.1.1.1.2 + (encNat st.1.1.2.1).length + (encNat st.1.1.2.2).length +
              (encNat ((st.1.2.headD (.const 0, [])).2.headD 0)).length +
              (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ dw) ≤
      20 * (10 ^ D * (L * C ^ D)) :=
    (hite _ _ _).trans (by
      linarith only [h10_big, hst_big, hctrl_pow dP (by dsimp only [D]; omega), hz_big,
        hctrl_pow dC0 (by dsimp only [D]; omega), hw0_big])
  have ha1_t :
      (if (st.1.2.headD (.const 0, [])).2.tail.isEmpty = true then
          sLen + (cLen + 1) ^ dP + 2 ^ st.1.1.1.2 * (st.1.1.1.2 + 1) ^ dz
        else
          sLen + (cLen + 1) ^ dC1 + sLen +
            L * (st.1.1.1.2 + (encNat st.1.1.2.1).length + (encNat st.1.1.2.2).length +
              (encNat ((st.1.2.headD (.const 0, [])).2.tail.headD 0)).length +
              (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1) ^ dw) ≤
      20 * (10 ^ D * (L * C ^ D)) :=
    (hite _ _ _).trans (by
      linarith only [h10_big, hst_big, hctrl_pow dP (by dsimp only [D]; omega), hz_big,
        hctrl_pow dC1 (by dsimp only [D]; omega), hw1_big])
  have hrhs : (256 * 10 ^ D + 256) * (L * C ^ D + 1) =
      256 * (10 ^ D * (L * C ^ D)) + 256 * 10 ^ D + 256 * (L * C ^ D) + 256 := by ring
  rw [hrhs]
  have hE1 := hctrl_pow dE (by dsimp only [D]; omega)
  have hN1 := hctrl_pow dN (by dsimp only [D]; omega)
  have hK01 := hctrl_pow dK0 (by dsimp only [D]; omega)
  have hK11 := hctrl_pow dK1 (by dsimp only [D]; omega)
  have hC1' := hctrl_pow dC (by dsimp only [D]; omega)
  have hA01 := hctrl_pow dA0E (by dsimp only [D]; omega)
  have hA11 := hctrl_pow dA1E (by dsimp only [D]; omega)
  have hQP1 := hctrl_pow dQP (by dsimp only [D]; omega)
  by_cases hEmp : st.1.2.isEmpty = true
  · rw [ite_eq_left hEmp]
    linarith only [h10D, h1_big, h10_big, hst_big, hE1]
  · rw [ite_eq_right hEmp]
    by_cases hK0 : (arithOpKind (st.1.2.headD (.const 0, [])).1 == 0) = true
    · rw [ite_eq_left hK0]
      linarith only [h10D, h1_big, h10_big, hst_big, hadd_big, ha0_t, ha1_t,
        hE1, hN1, hK01, hA01, hA11, hQP1]
    · rw [ite_eq_right hK0]
      by_cases hK1 : (arithOpKind (st.1.2.headD (.const 0, [])).1 == 1) = true
      · rw [ite_eq_left hK1]
        linarith only [h10D, h1_big, h10_big, hst_big, hmul_big, ha0_t, ha1_t,
          hE1, hN1, hK01, hK11, hA01, hA11, hQP1]
      · rw [ite_eq_right hK1]
        linarith only [h10D, h1_big, h10_big, hst_big, hsc_big,
          hE1, hN1, hK01, hK11, hC1']

/-- `evalPfaffianTables` runs in `O((|flatMat| + 2^p) · poly(N, p, |encNat q|, listMax flatMat))`
time and space on a multi-tape Turing machine with zero `4^p` blowup. -/
theorem computableInO_evalPfaffianTables :
    ∃ d, ComputableInO
      (fun x : ((ℕ × ℕ) × ℕ) × List ℕ => evalPfaffianTables x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encNat encUnary) encUnary) (encList encNat)) (encList encNat)
      (fun x => (x.2.length + 2 ^ x.1.1.2 + 1) *
        (x.1.2 + x.1.1.2 + (encNat x.1.1.1).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 2 ^ x.1.1.2 + 1) *
        (x.1.2 + x.1.1.2 + (encNat x.1.1.1).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  let encGate := Circuit.encGate encArithOpInt
  let encCtrl := encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
    (encList encGate)
  let encSt := encPair encCtrl (encList encNat)
  let encParam := encPair (encPair encNat encUnary) encUnary
  let encIn := encPair encParam (encList encNat)
  let encCfg := encPair (encPair encUnary encNat) (encPair encNat encNat)
  have hq0_p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.1.1 == 0) encParam encBool := by
    have hlt := ComputableInPolyTime.binary_lt'
      ((fst encNat encUnary).comp (fst (encPair encNat encUnary) encUnary)) (const 1)
    convert hlt using 1
    funext ⟨⟨q, p⟩, N⟩; cases q <;> rfl
  have hcode_p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => pfaffianCode ℤ r.2)
      encParam (Circuit.encCode encArithOpInt) := polyTime_pfaffianCode.comp (snd _ _)
  have hnumGates_p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (pfaffianCode ℤ r.2).1.length)
      encParam encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encGate)).comp ((fst _ _).comp hcode_p))
  have hinitCtrl_p : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ => (((r.1, (2 ^ r.1.2, r.2 * r.2)), (pfaffianCode ℤ r.2).1)))
      encParam encCtrl := by
    have hqp : ComputableInPolyTime (Prod.fst : (ℕ × ℕ) × ℕ → ℕ × ℕ)
        encParam (encPair encNat encUnary) := fst (encPair encNat encUnary) encUnary
    have h2p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => 2 ^ r.1.2) encParam encNat :=
      polyTime_two_pow.comp ((snd encNat encUnary).comp hqp)
    have hN : ComputableInPolyTime (Prod.snd : (ℕ × ℕ) × ℕ → ℕ) encParam encUnary :=
      snd (encPair encNat encUnary) encUnary
    have hnn : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.2 * r.2) encParam encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul' hN hN)
    have hpair1 : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (2 ^ r.1.2, r.2 * r.2))
        encParam (encPair encNat encNat) := h2p.pair hnn
    have hpair2 : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (r.1, (2 ^ r.1.2, r.2 * r.2)))
        encParam (encPair (encPair encNat encUnary) (encPair encNat encNat)) := hqp.pair hpair1
    exact hpair2.pair ((fst (encList encGate) (encList encNat)).comp hcode_p)
  have houtIdx_p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (pfaffianCode ℤ r.2).2.headD 0)
      encParam encNat :=
    (ComputableInPolyTime.headD (encA := encNat) 0).comp ((snd _ _).comp hcode_p)
  have hP_p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.1.2) encParam encUnary :=
    (snd encNat encUnary).comp (fst _ _)
  have h2P_p : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => 2 ^ r.1.2) encParam encNat :=
    polyTime_two_pow.comp hP_p
  obtain ⟨d0, _, hd0⟩ := hq0_p.exists_degree
  obtain ⟨dg, _, hdg⟩ := hnumGates_p.exists_degree
  obtain ⟨di, _, hdi⟩ := hinitCtrl_p.exists_degree
  obtain ⟨do', _, hdo⟩ := houtIdx_p.exists_degree
  obtain ⟨dp', _, hdp'⟩ := hP_p.exists_degree
  obtain ⟨d2p, _, hd2p⟩ := h2P_p.exists_degree
  obtain ⟨cCode, dCode, hCode_len⟩ := polyTime_pfaffianCode.polyBounded_length.exists_le
  obtain ⟨ds, hstep⟩ := computableInO_evalFlatStep
  obtain ⟨dw, hwire⟩ := computableInO_getWireTable
  obtain ⟨dz, hzero⟩ := computableInO_sqZero
  have hparam := ComputableInO.fst encParam (encList encNat)
  have hflat := ComputableInO.snd encParam (encList encNat)
  -- Guarded step count: 0 when q = 0, else (pfaffianCode ℤ N).1.length.
  have hsteps_p : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ => if r.1.1 == 0 then 0 else (pfaffianCode ℤ r.2).1.length)
      encParam encNat :=
    ComputableInPolyTime.ite hq0_p (const 0) hnumGates_p
  obtain ⟨dSt, _, hdSt⟩ := hsteps_p.exists_degree
  have hinit_o : ComputableInO
      (fun x : ((ℕ × ℕ) × ℕ) × List ℕ =>
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2))
      encIn encSt
      (fun x => (encIn x).length + ((encParam x.1).length + 1) ^ di)
      (fun x => (encIn x).length + ((encParam x.1).length + 1) ^ di) :=
    ((hdi.inO.comp hparam).prod hflat).mono 4
      (fun _ => by dsimp only [encIn]; omega) (fun _ => by dsimp only [encIn]; omega)
  -- Bound the state size and cost across all k ≤ steps(x.1).
  have hcode_bd : ∀ N : ℕ, (Circuit.encCode encArithOpInt (pfaffianCode ℤ N)).length ≤
      cCode * (N + 1) ^ dCode := fun N => by
    simpa [encUnary_apply, List.length_replicate] using hCode_len N
  have hgates_len : ∀ N : ℕ, (pfaffianCode ℤ N).1.length ≤ cCode * (N + 1) ^ dCode := fun N => by
    have h1 := length_le_length_encList encGate (pfaffianCode ℤ N).1
    have h2 : (encList encGate (pfaffianCode ℤ N).1).length ≤
        (Circuit.encCode encArithOpInt (pfaffianCode ℤ N)).length := by
      dsimp only [Circuit.encCode, encGate]; rw [length_encPair]; omega
    exact (h1.trans h2).trans (hcode_bd N)
  have hinv : ∀ (x : ((ℕ × ℕ) × ℕ) × List ℕ) (k : ℕ),
      k ≤ (if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length) →
      let st := evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)
      st.1.1.1 = x.1.1 ∧ st.1.1.2.1 = 2 ^ x.1.1.2 ∧ st.1.1.2.2 = x.1.2 * x.1.2 + k ∧
        st.1.2 = (pfaffianCode ℤ x.1.2).1.drop k ∧
        st.2.length ≤ x.2.length + k * 2 ^ x.1.1.2 ∧
        listMax (fun n => (encNat n).length) st.2 ≤
          max (listMax (fun n => (encNat n).length) x.2) (encNat x.1.1.1).length := by
    intro x k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, by simp, by simp, le_max_left _ _⟩
    | succ k ih =>
      intro hk
      have hqne : x.1.1.1 ≠ 0 := by
        intro hq0; simp [hq0] at hk
      have hqpos : 0 < x.1.1.1 := Nat.pos_of_ne_zero hqne
      have hklt : k < (pfaffianCode ℤ x.1.2).1.length := by
        have hbf : (x.1.1.1 == 0) = false := beq_false_of_ne hqne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hk; omega
      obtain ⟨hqp, h2p, hnw, hrem, hlen, hmax⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)
      have hdrop : (pfaffianCode ℤ x.1.2).1.drop k =
          (pfaffianCode ℤ x.1.2).1[k] :: (pfaffianCode ℤ x.1.2).1.drop (k + 1) :=
        List.drop_eq_getElem_cons hklt
      have hstep_eq : evalFlatStep st =
          (((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2 + (k + 1))),
            (pfaffianCode ℤ x.1.2).1.drop (k + 1)),
            st.2 ++ evalFlatGate x.1.1.1 x.1.1.2 (2 ^ x.1.1.2) (x.1.2 * x.1.2 + k)
              st.2 (pfaffianCode ℤ x.1.2).1[k]) := by
        dsimp only [evalFlatStep]
        rw [hrem, hdrop]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, hqp, h2p, hnw, Nat.add_assoc]
      rw [hstep_eq]
      obtain ⟨hgl, hgmem⟩ := mem_evalFlatGate_lt hqpos st.2 (pfaffianCode ℤ x.1.2).1[k]
        (numWires := x.1.2 * x.1.2 + k) (p := x.1.1.2)
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · refine listMax_le fun y hy => ?_
        rcases List.mem_append.mp hy with hy | hy
        · exact (le_listMax (f := fun n => (encNat n).length) hy).trans hmax
        · exact (length_encNat_mono (hgmem y hy).le).trans (le_max_right _ _)
  let Mf : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    x.1.2 + x.1.1.2 + (encNat x.1.1.1).length + (encNat x.2.length).length +
      listMax (fun n => (encNat n).length) x.2 + 1
  let Lf : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x => x.2.length + 2 ^ x.1.1.2 + 1
  let C_ctrl : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    32 * (Mf x) ^ (dCode + 2) * (cCode + 1) + 32
  let R : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    ((cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x) * (2 * C_ctrl x + 2 * Mf x) ^ ds
  let B : ((ℕ × ℕ) × ℕ) × List ℕ → ℕ := fun x =>
    4 * ((cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x) * Mf x + 2 * C_ctrl x + 4
  have hinv_bounds : ∀ (x : ((ℕ × ℕ) × ℕ) × List ℕ) (k : ℕ),
      k ≤ (if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length) →
      let st := evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)
      (encCtrl st.1).length ≤ C_ctrl x ∧
        st.2.length + 2 ^ st.1.1.1.2 + 1 ≤ (cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x ∧
        (encNat st.2.length).length + listMax (fun n => (encNat n).length) st.2 + 1 ≤
          C_ctrl x + 2 * Mf x := by
    intro x k hk
    obtain ⟨hqp, h2p, hnw, hrem, hlen, hmax⟩ := hinv x k hk
    have hM1 : 1 ≤ Mf x := Nat.succ_pos _
    have hk_le : k ≤ cCode * (x.1.2 + 1) ^ dCode := by
      have h1 : (if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length) ≤
          (pfaffianCode ℤ x.1.2).1.length := by split_ifs <;> omega
      exact (hk.trans h1).trans (hgates_len x.1.2)
    have hpow_N : (x.1.2 + 1) ^ dCode ≤ (Mf x) ^ dCode :=
      Nat.pow_le_pow_left (by dsimp only [Mf]; omega) dCode
    have hk_M : k ≤ cCode * (Mf x) ^ dCode := hk_le.trans (Nat.mul_le_mul_left cCode hpow_N)
    have hnw_le : (encNat (x.1.2 * x.1.2 + k)).length ≤
        (Mf x) ^ 2 + cCode * (Mf x) ^ dCode := by
      refine (length_encNat_le_self _).trans ?_
      have hsq : x.1.2 * x.1.2 ≤ (Mf x) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by dsimp only [Mf]; omega) (by dsimp only [Mf]; omega)
      omega
    have hpow2 : (Mf x) ^ 2 ≤ (Mf x) ^ (dCode + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have hpowd : (Mf x) ^ dCode ≤ (Mf x) ^ (dCode + 2) := Nat.pow_le_pow_right hM1 (by omega)
    have hpow1 : Mf x ≤ (Mf x) ^ (dCode + 2) := Nat.le_self_pow (by omega) _
    have hrem_le : (encList encGate ((pfaffianCode ℤ x.1.2).1.drop k)).length ≤
        cCode * (Mf x) ^ (dCode + 2) := by
      have h1 := (length_encList_drop_le encGate (pfaffianCode ℤ x.1.2).1 k).trans
        (show (encList encGate (pfaffianCode ℤ x.1.2).1).length ≤
          (Circuit.encCode encArithOpInt (pfaffianCode ℤ x.1.2)).length by
            dsimp only [Circuit.encCode, encGate]; rw [length_encPair]; omega)
      exact (h1.trans (hcode_bd x.1.2)).trans
        (Nat.mul_le_mul_left cCode (hpow_N.trans hpowd))
    have hctrl_bd : (encCtrl (evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)).1).length ≤
        C_ctrl x := by
      dsimp only [encCtrl, C_ctrl]
      rw [length_encPair, length_encPair, length_encPair, length_encPair, hqp, h2p, hnw, hrem,
        encUnary_apply, List.length_replicate, length_encNat_two_pow]
      have hc1 : cCode * (Mf x) ^ dCode ≤ (Mf x) ^ (dCode + 2) * (cCode + 1) := by
        calc cCode * (Mf x) ^ dCode ≤ cCode * (Mf x) ^ (dCode + 2) :=
          Nat.mul_le_mul_left cCode hpowd
          _ = (Mf x) ^ (dCode + 2) * cCode := Nat.mul_comm _ _
          _ ≤ (Mf x) ^ (dCode + 2) * (cCode + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hc2 : (Mf x) ^ (dCode + 2) ≤ (Mf x) ^ (dCode + 2) * (cCode + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hc3 : cCode * (Mf x) ^ (dCode + 2) ≤ (Mf x) ^ (dCode + 2) * (cCode + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hM_lt : (encNat x.1.1.1).length + x.1.1.2 ≤ Mf x := by dsimp only [Mf]; omega
      linarith
    have hlen_bd : (evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)).2.length +
        2 ^ (evalFlatStep^[k]
          ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)).1.1.1.2 + 1 ≤
        (cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x := by
      have hp_eq : (evalFlatStep^[k]
          ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)).1.1.1.2 =
          x.1.1.2 := congrArg Prod.snd hqp
      rw [hp_eq]
      have hpow_d1 : (Mf x) ^ dCode ≤ (Mf x) ^ (dCode + 1) := Nat.pow_le_pow_right hM1 (by omega)
      have h1d1 : 1 ≤ (Mf x) ^ (dCode + 1) := Nat.one_le_pow _ _ hM1
      have h2p_le : 2 ^ x.1.1.2 ≤ Lf x := by dsimp only [Lf]; omega
      have hx2_le : x.2.length + 2 ^ x.1.1.2 + 1 = Lf x := rfl
      have hk2p : k * 2 ^ x.1.1.2 ≤ cCode * (Mf x) ^ (dCode + 1) * Lf x := by
        calc k * 2 ^ x.1.1.2 ≤ (cCode * (Mf x) ^ dCode) * Lf x := Nat.mul_le_mul hk_M h2p_le
          _ ≤ (cCode * (Mf x) ^ (dCode + 1)) * Lf x :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cCode hpow_d1)
      have hLf1 : Lf x ≤ (Mf x) ^ (dCode + 1) * Lf x := Nat.le_mul_of_pos_left _ h1d1
      have hmul_c : (cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x =
          cCode * (Mf x) ^ (dCode + 1) * Lf x + 2 * ((Mf x) ^ (dCode + 1) * Lf x) := by ring
      rw [hmul_c]
      linarith
    have hlog_bd : (encNat (evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)),
          x.2)).2.length).length ≤
        (encNat x.2.length).length + k + x.1.1.2 + 2 := by
      refine (length_encNat_mono hlen).trans ?_
      refine (length_encNat_add_le _ _).trans ?_
      have h1 := (length_encNat_mul_le k (2 ^ x.1.1.2)).trans
        (Nat.add_le_add (length_encNat_le_self k) (by rw [length_encNat_two_pow]))
      omega
    have hmax_bd : (encNat (evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)),
          x.2)).2.length).length +
        listMax (fun n => (encNat n).length) (evalFlatStep^[k]
          ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)).2 + 1 ≤
        C_ctrl x + 2 * Mf x := by
      have hc1 : cCode * (Mf x) ^ dCode ≤ (Mf x) ^ (dCode + 2) * (cCode + 1) := by
        calc cCode * (Mf x) ^ dCode ≤ cCode * (Mf x) ^ (dCode + 2) :=
          Nat.mul_le_mul_left cCode hpowd
          _ = (Mf x) ^ (dCode + 2) * cCode := Nat.mul_comm _ _
          _ ≤ (Mf x) ^ (dCode + 2) * (cCode + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have h1 : (encNat x.2.length).length + x.1.1.2 ≤ Mf x := by dsimp only [Mf]; omega
      have h2 : max (listMax (fun n => (encNat n).length) x.2) (encNat x.1.1.1).length + 1 ≤
          Mf x := by
        have hMdef : Mf x = x.1.2 + x.1.1.2 + (encNat x.1.1.1).length + (encNat x.2.length).length +
            listMax (fun n => (encNat n).length) x.2 + 1 := rfl
        omega
      have h32 : (Mf x) ^ (dCode + 2) * (cCode + 1) ≤ 32 * (Mf x) ^ (dCode + 2) * (cCode + 1) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
      dsimp only [C_ctrl]; omega
    exact ⟨hctrl_bd, hlen_bd, hmax_bd⟩
  have hround_bd : ∀ (x : ((ℕ × ℕ) × ℕ) × List ℕ) (k : ℕ),
      k ≤ (if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length) →
      let st := evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)
      (st.2.length + 2 ^ st.1.1.1.2 + 1) *
        ((encPair (encPair (encPair encNat encUnary) (encPair encNat encNat))
          (encList encGate) st.1).length + (encNat st.2.length).length +
          listMax (fun n => (encNat n).length) st.2 + 1) ^ ds ≤ R x := fun x k hk => by
    obtain ⟨h1, h2, h3⟩ := hinv_bounds x k hk
    dsimp only [encCtrl, encGate] at h1 ⊢
    dsimp only [R] at h1 h2 h3 ⊢
    exact Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by omega) ds)
  have hstate_bd : ∀ (x : ((ℕ × ℕ) × ℕ) × List ℕ) (k : ℕ),
      k ≤ (if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length) →
      (encSt (evalFlatStep^[k]
        ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2))).length ≤
        B x := fun x k hk => by
    obtain ⟨h1, h2, _⟩ := hinv_bounds x k hk
    obtain ⟨_, _, _, _, _, hmax⟩ := hinv x k hk
    dsimp only [encSt, B] at h1 h2 hmax ⊢
    rw [length_encPair]
    set stk := evalFlatStep^[k]
      ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)
    have hlen1 : stk.2.length + 1 ≤ (cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x :=
      (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans h2
    have hmaxM : listMax (fun n => (encNat n).length) stk.2 + 1 ≤ Mf x := by
      have hMdef : Mf x = x.1.2 + x.1.1.2 + (encNat x.1.1.1).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1 := rfl
      omega
    have hl_enc := (length_encList_le_listMax encNat stk.2).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hlen1 hmaxM))
    have h24 : 2 * ((cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x * Mf x) ≤
        4 * ((cCode + 2) * (Mf x) ^ (dCode + 1) * Lf x) * Mf x := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have hiter := ComputableInO.iterate (γ := ((ℕ × ℕ) × ℕ) × List ℕ) (β := FlatSt)
    (n := fun x => if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length)
    (init := fun x => ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2))
    (step := evalFlatStep) (R := R) (Q := R) (B := B)
    (hdSt.inO.comp hparam) hinit_o hstep hround_bd hround_bd hstate_bd
  have hnumWires_end : ComputableInO (fun st : FlatSt => st.1.1.2.2) encSt encNat
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.snd encNat encNat).comp
      ((ComputableInO.snd (encPair encNat encUnary) (encPair encNat encNat)).comp
        ((ComputableInO.fst (encPair (encPair encNat encUnary) (encPair encNat encNat))
            (encList encGate)).comp (ComputableInO.fst encCtrl (encList encNat))))) 16 fun st => by
      dsimp only [Function.comp_def, encSt, encCtrl]
      rw [length_encPair, length_encPair, length_encPair]; omega
  have hflat_end := (ComputableInO.snd encCtrl (encList encNat)).comp hiter
  have hnw_end := hnumWires_end.comp hiter
  have houtCfg := ((hdp'.inO.comp hparam).prod (hd2p.inO.comp hparam)).prod
    (hnw_end.prod (hdo.inO.comp hparam))
  have helse_o := hwire.comp (houtCfg.prod hflat_end)
  have hthen_o := hzero.comp (hdp'.inO.comp hparam)
  have hfull := (hd0.inO.comp hparam).ite hthen_o helse_o
  let E := d0 + dg + di + do' + dp' + d2p + dSt + dw + dz
  let D := (dCode + 3) * (max ds dw + 3) + E + 4
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  have hE_D : E ≤ D := (Nat.le_add_left E _).trans (Nat.le_add_right _ 4)
  let Kbig := 136 ^ (max ds dw + 1) * (cCode + 64) ^ (max ds dw + 3) * 128 ^ (E + 3)
  let Ctot := 1024 * Kbig + 2048
  refine ⟨D, (mono_of_space_le hfull (fun x => ?_) Ctot fun x => ?_).of_enc_eq fun x => by
    simp only [evalPfaffianTables, Function.comp_def]
    split_ifs with hq
    · rfl
    · rfl⟩
  · dsimp only [Function.comp_def]
    have hmul : ∀ a b : ℕ, b ≤ (a + 1) * b := fun a b => Nat.le_mul_of_pos_left b (Nat.succ_pos a)
    have hsq : ∀ n : ℕ, n ≤ (n + 1) ^ 2 := fun n =>
      (Nat.le_add_right n 1).trans (Nat.le_self_pow (by decide) _)
    split_ifs
    · exact le_rfl
    · have h1 := hmul (pfaffianCode ℤ x.1.2).1.length
        (R x + B x + ((encNat (pfaffianCode ℤ x.1.2).1.length).length + 1) ^ 2)
      have h2 := hsq (encNat (pfaffianCode ℤ x.1.2).1.length).length
      omega
  · dsimp only [Function.comp_def, encIn, encParam, R, B, C_ctrl, Mf, Lf]
    set M := x.1.2 + x.1.1.2 + (encNat x.1.1.1).length + (encNat x.2.length).length +
      listMax (fun n => (encNat n).length) x.2 + 1
    set L := x.2.length + 2 ^ x.1.1.2 + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have hparam_le : (encPair (encPair encNat encUnary) encUnary x.1).length + 1 ≤ 6 * M := by
      rw [length_encPair, length_encPair, encUnary_apply, List.length_replicate,
        encUnary_apply, List.length_replicate]
      dsimp only [M]; omega
    have hflat_le : (encList encNat x.2).length ≤ 2 * ((x.2.length + 1) * M) :=
      (length_encList_le_listMax encNat x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
    have hin_le : (encPair (encPair (encPair encNat encUnary) encUnary) (encList encNat) x).length ≤
        12 * M + 2 * ((x.2.length + 1) * M) + 2 := by
      rw [length_encPair]; omega
    have hin_big :
        (encPair (encPair (encPair encNat encUnary) encUnary) (encList encNat) x).length ≤
        16 * (L * M ^ D) := by
      have hM_b : M ≤ L * M ^ D :=
        (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
      have hLM_b : (x.2.length + 1) * M ≤ L * M ^ D :=
        Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_add_right x.2.length (2 ^ x.1.1.2)) 1)
          (Nat.le_self_pow hD_pos _)
      linarith
    have hparam_pow : ∀ e ≤ E, ((encPair (encPair encNat encUnary) encUnary x.1).length + 1) ^ e ≤
        6 ^ E * (L * M ^ D) := fun e he => by
      calc _ ≤ (6 * M) ^ e := Nat.pow_le_pow_left hparam_le e
        _ = 6 ^ e * M ^ e := Nat.mul_pow 6 M e
        _ ≤ 6 ^ E * M ^ D :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e (he.trans hE_D))
        _ ≤ 6 ^ E * (L * M ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1)
    set nSt := if x.1.1.1 == 0 then 0 else (pfaffianCode ℤ x.1.2).1.length
    have hnSt_le : nSt ≤ cCode * M ^ dCode := by
      have h1 : nSt ≤ (pfaffianCode ℤ x.1.2).1.length := by dsimp only [nSt]; split_ifs <;> omega
      exact (h1.trans (hgates_len x.1.2)).trans
        (Nat.mul_le_mul_left cCode (Nat.pow_le_pow_left (by dsimp only [M]; omega) dCode))
    have hnSt1 : nSt + 1 ≤ (cCode + 1) * M ^ dCode := by
      have h1 : 1 ≤ M ^ dCode := Nat.one_le_pow _ _ hM1
      calc nSt + 1 ≤ cCode * M ^ dCode + M ^ dCode := Nat.add_le_add hnSt_le h1
        _ = (cCode + 1) * M ^ dCode := by ring
    have hCctrl_le : 2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 2 * M ≤
        130 * (cCode + 1) * M ^ (dCode + 2) := by
      have h1 : 1 ≤ M ^ (dCode + 2) := Nat.one_le_pow _ _ hM1
      have h2 : M ≤ M ^ (dCode + 2) := Nat.le_self_pow (by omega) _
      have hc : 1 ≤ cCode + 1 := Nat.succ_pos _
      have h3 : M ^ (dCode + 2) ≤ (cCode + 1) * M ^ (dCode + 2) := Nat.le_mul_of_pos_left _ hc
      have h64 : 2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) =
          64 * ((cCode + 1) * M ^ (dCode + 2)) + 64 := by ring
      have h130 : 130 * (cCode + 1) * M ^ (dCode + 2) =
          130 * ((cCode + 1) * M ^ (dCode + 2)) := by ring
      rw [h64, h130]
      linarith
    have hR_le : ((cCode + 2) * M ^ (dCode + 1) * L) *
        (2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 2 * M) ^ ds ≤
        (cCode + 2) * (130 * (cCode + 1)) ^ ds * (L * M ^ ((dCode + 1) + (dCode + 2) * ds)) := by
      have hp : (2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 2 * M) ^ ds ≤
          (130 * (cCode + 1)) ^ ds * M ^ ((dCode + 2) * ds) := by
        calc _ ≤ (130 * (cCode + 1) * M ^ (dCode + 2)) ^ ds := Nat.pow_le_pow_left hCctrl_le ds
          _ = (130 * (cCode + 1)) ^ ds * (M ^ (dCode + 2)) ^ ds := Nat.mul_pow _ _ ds
          _ = (130 * (cCode + 1)) ^ ds * M ^ ((dCode + 2) * ds) := by rw [pow_mul]
      calc _ ≤ ((cCode + 2) * M ^ (dCode + 1) * L) *
              ((130 * (cCode + 1)) ^ ds * M ^ ((dCode + 2) * ds)) := Nat.mul_le_mul_left _ hp
        _ = (cCode + 2) * (130 * (cCode + 1)) ^ ds * (L * (M ^ (dCode + 1) * M ^ ((dCode +
          2) * ds))) := by
            ring
        _ = (cCode + 2) * (130 * (cCode + 1)) ^ ds *
              (L * M ^ ((dCode + 1) + (dCode + 2) * ds)) := by
            rw [← pow_add]
    set stEnd := evalFlatStep^[nSt]
      ((((x.1.1, (2 ^ x.1.1.2, x.1.2 * x.1.2)), (pfaffianCode ℤ x.1.2).1)), x.2)
    have hEnd := hinv_bounds x nSt le_rfl
    have hEnd_st := hinv x nSt le_rfl
    have hEnd_enc : (encSt stEnd).length ≤
        4 * ((cCode + 2) * M ^ (dCode + 1) * L) * M +
          2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 4 := hstate_bd x nSt le_rfl
    have hB_le : 4 * ((cCode + 2) * M ^ (dCode + 1) * L) * M +
        2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 4 ≤
        136 * (cCode + 2) * (L * M ^ (dCode + 2)) := by
      have h1 : 1 ≤ L := hL1
      have h2 : 1 ≤ M ^ (dCode + 2) := Nat.one_le_pow _ _ hM1
      have h3 : M ^ (dCode + 1) * M = M ^ (dCode + 2) := (pow_succ M (dCode + 1)).symm
      have h4 : (cCode + 1) * M ^ (dCode + 2) ≤ (cCode + 2) * (L * M ^ (dCode + 2)) :=
        (Nat.mul_le_mul_right _ (by omega)).trans
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h1))
      have h5 : 1 ≤ (cCode + 2) * (L * M ^ (dCode + 2)) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos h1 h2)
      have h6 : 4 * ((cCode + 2) * M ^ (dCode + 1) * L) * M =
          4 * ((cCode + 2) * (L * M ^ (dCode + 2))) := by rw [← h3]; ring
      have h64 : 2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) =
          64 * ((cCode + 1) * M ^ (dCode + 2)) + 64 := by ring
      have h136 : 136 * (cCode + 2) * (L * M ^ (dCode + 2)) =
          136 * ((cCode + 2) * (L * M ^ (dCode + 2))) := by ring
      rw [h6, h64, h136]
      linarith only [h4, h5]
    have hWire_end :
        (stEnd.2.length + 2 ^ x.1.1.2 + 1) *
        (x.1.1.2 + (encNat (2 ^ x.1.1.2)).length + (encNat stEnd.1.1.2.2).length +
          (encNat ((pfaffianCode ℤ x.1.2).2.headD 0)).length + (encNat stEnd.2.length).length +
          listMax (fun n => (encNat n).length) stEnd.2 + 1) ^ dw ≤
        (cCode + 2) * (136 * (cCode + 1)) ^ dw * (L * M ^ ((dCode + 1) + (dCode + 2) * dw)) := by
      have hout_len : (encNat ((pfaffianCode ℤ x.1.2).2.headD 0)).length ≤ cCode * M ^ dCode := by
        have h0 : (encNat 0).length = 0 := rfl
        have h1 := length_enc_headD_le encNat 0 (pfaffianCode ℤ x.1.2).2
        rw [h0, Nat.add_zero] at h1
        have h2 : (encList encNat (pfaffianCode ℤ x.1.2).2).length ≤
            (Circuit.encCode encArithOpInt (pfaffianCode ℤ x.1.2)).length := by
          dsimp only [Circuit.encCode]; rw [length_encPair]; omega
        exact ((h1.trans h2).trans (hcode_bd x.1.2)).trans
          (Nat.mul_le_mul_left cCode (Nat.pow_le_pow_left (by dsimp only [M]; omega) dCode))
      have hnw_len : (encNat stEnd.1.1.2.2).length ≤ M ^ 2 + cCode * M ^ dCode := by
        rw [hEnd_st.2.2.1]
        refine (length_encNat_le_self _).trans ?_
        have hsq : x.1.2 * x.1.2 ≤ M ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by dsimp only [M]; omega) (by dsimp only [M]; omega)
        omega
      have h3 : (encNat stEnd.2.length).length +
          listMax (fun n => (encNat n).length) stEnd.2 + 1 ≤
          32 * M ^ (dCode + 2) * (cCode + 1) + 32 + 2 * M := hEnd.2.2
      have hbase_w :
          x.1.1.2 + (encNat (2 ^ x.1.1.2)).length + (encNat stEnd.1.1.2.2).length +
            (encNat ((pfaffianCode ℤ x.1.2).2.headD 0)).length + (encNat stEnd.2.length).length +
            listMax (fun n => (encNat n).length) stEnd.2 + 1 ≤
          136 * (cCode + 1) * M ^ (dCode + 2) := by
        rw [length_encNat_two_pow]
        have hp1 : M ≤ M ^ (dCode + 2) := Nat.le_self_pow (by omega) _
        have hp2 : M ^ 2 ≤ M ^ (dCode + 2) := Nat.pow_le_pow_right hM1 (by omega)
        have hpd : M ^ dCode ≤ M ^ (dCode + 2) := Nat.pow_le_pow_right hM1 (by omega)
        have hc1 : cCode * M ^ dCode ≤ (cCode + 1) * M ^ (dCode + 2) :=
          Nat.mul_le_mul (by omega) hpd
        have hM_c : M ^ (dCode + 2) ≤ (cCode + 1) * M ^ (dCode + 2) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h1_c : 1 ≤ M ^ (dCode + 2) := Nat.one_le_pow _ _ hM1
        have hx2_M : x.1.1.2 ≤ M := by dsimp only [M]; omega
        have h32 : 32 * M ^ (dCode + 2) * (cCode + 1) =
            32 * ((cCode + 1) * M ^ (dCode + 2)) := by ring
        have h136 : 136 * (cCode + 1) * M ^ (dCode + 2) =
            136 * ((cCode + 1) * M ^ (dCode + 2)) := by ring
        rw [h32] at h3
        rw [h136]
        linarith
      have hlen_w : stEnd.2.length + 2 ^ x.1.1.2 + 1 ≤ (cCode + 2) * M ^ (dCode + 1) * L := by
        have h2 := hEnd.2.1
        have hp_eq : stEnd.1.1.1.2 = x.1.1.2 := congrArg Prod.snd hEnd_st.1
        rw [hp_eq] at h2; exact h2
      have hpw : _ ^ dw ≤ (136 * (cCode + 1)) ^ dw * M ^ ((dCode + 2) * dw) :=
        (Nat.pow_le_pow_left hbase_w dw).trans_eq
          ((Nat.mul_pow (136 * (cCode + 1)) (M ^ (dCode + 2)) dw).trans
            (congrArg ((136 * (cCode + 1)) ^ dw * ·) (pow_mul M (dCode + 2) dw).symm))
      calc _ ≤ ((cCode + 2) * M ^ (dCode + 1) * L) *
              ((136 * (cCode + 1)) ^ dw * M ^ ((dCode + 2) * dw)) := Nat.mul_le_mul hlen_w hpw
        _ = (cCode + 2) * (136 * (cCode + 1)) ^ dw * (L * (M ^ (dCode + 1) * M ^ ((dCode +
          2) * dw))) := by
            ring
        _ = (cCode + 2) * (136 * (cCode + 1)) ^ dw *
              (L * M ^ ((dCode + 1) + (dCode + 2) * dw)) := by
            rw [← pow_add]
    have hPow_cc : ∀ (k : ℕ), k ≤ max ds dw + 1 →
        (cCode + 1) * (cCode + 2) * (cCode + 1) ^ k ≤ (cCode + 64) ^ (max ds dw + 3) :=
          fun k hk => by
      calc (cCode + 1) * (cCode + 2) * (cCode + 1) ^ k
          ≤ (cCode + 64) * (cCode + 64) * (cCode + 64) ^ k :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) k)
        _ = (cCode + 64) ^ (k + 2) := by ring
        _ ≤ (cCode + 64) ^ (max ds dw + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have h136_le : ∀ (k : ℕ), k ≤ max ds dw + 1 →
        (136 * (cCode + 1)) ^ k * ((cCode + 1) * (cCode + 2)) ≤
          136 ^ (max ds dw + 1) * (cCode + 64) ^ (max ds dw + 3) := fun k hk => by
      rw [Nat.mul_pow]
      have h1 : 136 ^ k ≤ 136 ^ (max ds dw + 1) := Nat.pow_le_pow_right (by decide) hk
      have h2 := hPow_cc k hk
      calc 136 ^ k * (cCode + 1) ^ k * ((cCode + 1) * (cCode + 2))
          = 136 ^ k * ((cCode + 1) * (cCode + 2) * (cCode + 1) ^ k) := by ring
        _ ≤ 136 ^ (max ds dw + 1) * (cCode + 64) ^ (max ds dw + 3) := Nat.mul_le_mul h1 h2
    have hKbig_ge : ∀ (A B' : ℕ), A ≤ Kbig → B' ≤ D → A * (L * M ^ B') ≤ Kbig * (L * M ^ D) :=
      fun A B' hA hB' => Nat.mul_le_mul hA (Nat.mul_le_mul_left L (hpowM B' hB'))
    have h1_Kbig : 1 ≤ Kbig :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega)))
        (Nat.pow_pos (by decide))
    have hbase_K : L * M ^ D ≤ Kbig * (L * M ^ D) := Nat.le_mul_of_pos_left _ h1_Kbig
    have h6E_K : 6 ^ E ≤ Kbig := by
      have h6 : 6 ^ E ≤ 128 ^ (E + 3) :=
        (Nat.pow_le_pow_left (by decide) E).trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact h6.trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))))
    have hparam_K : ∀ e ≤ E, ((encPair (encPair encNat encUnary) encUnary x.1).length + 1) ^ e ≤
        Kbig * (L * M ^ D) := fun e he =>
      (hparam_pow e he).trans (Nat.mul_le_mul_right _ h6E_K)
    have hR_prod : (nSt + 1) * (((cCode + 2) * M ^ (dCode + 1) * L) *
        (2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 2 * M) ^ ds) ≤ Kbig * (L * M ^ D) := by
      have h1 := Nat.mul_le_mul hnSt1 hR_le
      have hcoef : (cCode + 1) * ((cCode + 2) * (130 * (cCode + 1)) ^ ds) ≤ Kbig := by
        have h130 : (130 * (cCode + 1)) ^ ds ≤ (136 * (cCode + 1)) ^ ds :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) ds
        have h70 := h136_le ds (by omega)
        have h128 : 1 ≤ 128 ^ (E + 3) := Nat.one_le_pow _ _ (by decide)
        calc (cCode + 1) * ((cCode + 2) * (130 * (cCode + 1)) ^ ds)
            = (130 * (cCode + 1)) ^ ds * ((cCode + 1) * (cCode + 2)) := by ring
          _ ≤ (136 * (cCode + 1)) ^ ds * ((cCode + 1) * (cCode + 2)) := Nat.mul_le_mul_right _ h130
          _ ≤ 136 ^ (max ds dw + 1) * (cCode + 64) ^ (max ds dw + 3) := h70
          _ ≤ Kbig := Nat.le_mul_of_pos_right _ h128
      have hexp : dCode + ((dCode + 1) + (dCode + 2) * ds) ≤ D := by
        have h1 : (dCode + 2) * ds ≤ (dCode + 3) * (max ds dw) :=
          Nat.mul_le_mul (by omega) (le_max_left _ _)
        have hD : D = (dCode + 3) * (max ds dw) + 3 * (dCode + 3) + E + 4 := by
          dsimp only [D]; ring
        omega
      refine h1.trans ?_
      calc ((cCode + 1) * M ^ dCode) *
              ((cCode + 2) * (130 * (cCode + 1)) ^ ds *
                (L * M ^ ((dCode + 1) + (dCode + 2) * ds)))
          = ((cCode + 1) * ((cCode + 2) * (130 * (cCode + 1)) ^ ds)) *
              (L * (M ^ dCode * M ^ ((dCode + 1) + (dCode + 2) * ds))) := by ring
        _ = ((cCode + 1) * ((cCode + 2) * (130 * (cCode + 1)) ^ ds)) *
              (L * M ^ (dCode + ((dCode + 1) + (dCode + 2) * ds))) := by rw [← pow_add]
        _ ≤ Kbig * (L * M ^ D) := hKbig_ge _ _ hcoef hexp
    have hB_prod : (nSt + 1) * (4 * ((cCode + 2) * M ^ (dCode + 1) * L) * M +
        2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 4) ≤ 136 * Kbig * (L * M ^ D) := by
      have h1 := Nat.mul_le_mul hnSt1 hB_le
      have hcoef : (cCode + 1) * (cCode + 2) ≤ Kbig := by
        have := hPow_cc 0 (by omega)
        simp only [pow_zero, mul_one] at this
        exact this.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
      have hexp : dCode + (dCode + 2) ≤ D := by
        have hD : D = (dCode + 3) * (max ds dw) + 3 * (dCode + 3) + E + 4 := by
          dsimp only [D]; ring
        omega
      refine h1.trans ?_
      calc ((cCode + 1) * M ^ dCode) * (136 * (cCode + 2) * (L * M ^ (dCode + 2)))
          = 136 * (((cCode + 1) * (cCode + 2)) * (L * (M ^ dCode * M ^ (dCode + 2)))) := by ring
        _ = 136 * (((cCode + 1) * (cCode + 2)) * (L * M ^ (dCode + (dCode + 2)))) := by
          rw [← pow_add]
        _ ≤ 136 * (Kbig * (L * M ^ D)) := Nat.mul_le_mul_left 136 (hKbig_ge _ _ hcoef hexp)
        _ = 136 * Kbig * (L * M ^ D) := (Nat.mul_assoc 136 Kbig (L * M ^ D)).symm
    have hsq_prod : (nSt + 1) * ((encNat nSt).length + 1) ^ 2 ≤ Kbig * (L * M ^ D) := by
      have hnat : (encNat nSt).length + 1 ≤ (cCode + 1) * M ^ dCode :=
        (Nat.add_le_add_right (length_encNat_le_self nSt) 1).trans hnSt1
      have hcoef : (cCode + 1) ^ 3 ≤ Kbig := by
        have h1 : (cCode + 1) ^ 3 ≤ (cCode + 64) ^ (max ds dw + 3) :=
          (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
      have hexp : 3 * dCode ≤ D := by
        have hD : D = (dCode + 3) * (max ds dw) + 3 * (dCode + 3) + E + 4 := by
          dsimp only [D]; ring
        omega
      calc (nSt + 1) * ((encNat nSt).length + 1) ^ 2
          ≤ ((cCode + 1) * M ^ dCode) * ((cCode + 1) * M ^ dCode) ^ 2 :=
            Nat.mul_le_mul hnSt1 (Nat.pow_le_pow_left hnat 2)
        _ = (cCode + 1) ^ 3 * M ^ (3 * dCode) := by rw [Nat.mul_pow, ← pow_mul]; ring
        _ ≤ (cCode + 1) ^ 3 * (L * M ^ (3 * dCode)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1)
        _ ≤ Kbig * (L * M ^ D) := hKbig_ge _ _ hcoef hexp
    have hWire_K :
        (stEnd.2.length + 2 ^ x.1.1.2 + 1) *
        (x.1.1.2 + (encNat (2 ^ x.1.1.2)).length + (encNat stEnd.1.1.2.2).length +
          (encNat ((pfaffianCode ℤ x.1.2).2.headD 0)).length + (encNat stEnd.2.length).length +
          listMax (fun n => (encNat n).length) stEnd.2 + 1) ^ dw ≤
        Kbig * (L * M ^ D) := by
      refine hWire_end.trans ?_
      have hcoef : (cCode + 2) * (136 * (cCode + 1)) ^ dw ≤ Kbig := by
        have h70 := h136_le dw (by omega)
        have h128 : 1 ≤ 128 ^ (E + 3) := Nat.one_le_pow _ _ (by decide)
        calc (cCode + 2) * (136 * (cCode + 1)) ^ dw
            ≤ (136 * (cCode + 1)) ^ dw * ((cCode + 1) * (cCode + 2)) := by
              rw [Nat.mul_comm]
              exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          _ ≤ 136 ^ (max ds dw + 1) * (cCode + 64) ^ (max ds dw + 3) := h70
          _ ≤ Kbig := Nat.le_mul_of_pos_right _ h128
      have hexp : (dCode + 1) + (dCode + 2) * dw ≤ D := by
        have h1 : (dCode + 2) * dw ≤ (dCode + 3) * (max ds dw) :=
          Nat.mul_le_mul (by omega) (le_max_right _ _)
        have hD : D = (dCode + 3) * (max ds dw) + 3 * (dCode + 3) + E + 4 := by
          dsimp only [D]; ring
        omega
      exact hKbig_ge _ _ hcoef hexp
    have hEnd_K : (encSt stEnd).length ≤ 136 * Kbig * (L * M ^ D) :=
      (hEnd_enc.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hB_prod
    have hR_one : ((cCode + 2) * M ^ (dCode + 1) * L) *
        (2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 2 * M) ^ ds ≤ Kbig * (L * M ^ D) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hR_prod
    have hB_one : 4 * ((cCode + 2) * M ^ (dCode + 1) * L) * M +
        2 * (32 * M ^ (dCode + 2) * (cCode + 1) + 32) + 4 ≤ 136 * Kbig * (L * M ^ D) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB_prod
    have hz_K : 2 ^ x.1.1.2 * (x.1.1.2 + 1) ^ dz ≤ Kbig * (L * M ^ D) :=
      (Nat.mul_le_mul ((Nat.le_add_left (2 ^ x.1.1.2) x.2.length).trans (Nat.le_add_right _ 1))
        ((Nat.pow_le_pow_left (by dsimp only [M]; omega) dz).trans
          (hpowM dz ((by dsimp only [E]; omega : dz ≤ E).trans hE_D)))).trans hbase_K
    have hnat_K : (encNat nSt).length ≤ Kbig * (L * M ^ D) :=
      ((Nat.le_add_right _ 1).trans ((Nat.le_self_pow (by decide) _).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))).trans hsq_prod
    have hsum_iter :
        (nSt + 1) * (R x + B x + ((encNat nSt).length + 1) ^ 2) =
          (nSt + 1) * R x + (nSt + 1) * B x + (nSt + 1) * ((encNat nSt).length + 1) ^ 2 := by
      rw [Nat.mul_add, Nat.mul_add]
    dsimp only [R, B, C_ctrl, Mf, Lf] at hsum_iter
    dsimp only [Ctot]
    have hrhs : (1024 * Kbig + 2048) * (L * M ^ D + 1) =
        1024 * (Kbig * (L * M ^ D)) + 1024 * Kbig + 2048 * (L * M ^ D) + 2048 :=
      (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
        a * (b * d) + a * b + c * d + c) 1024 Kbig 2048 (L * M ^ D)
    rw [Nat.mul_assoc 136 Kbig (L * M ^ D)] at hB_prod hEnd_K hB_one
    have hEnd_K' : (encPair encCtrl (encList encNat) stEnd).length ≤
        136 * (Kbig * (L * M ^ D)) := hEnd_K
    rw [hrhs]
    have hite_q : ∀ u v : ℕ, (if (x.1.1.1 == 0) = true then u else v) ≤ u + v := by
      cases (x.1.1.1 == 0) <;> intro u v
      · exact Nat.le_add_left v u
      · exact Nat.le_add_right u v
    refine (Nat.add_le_add_left (hite_q _ _) _).trans ?_
    linarith only [hin_big, hparam_K d0 (by dsimp only [E]; omega),
      hparam_K di (by dsimp only [E]; omega), hparam_K do' (by dsimp only [E]; omega),
      hparam_K dp' (by dsimp only [E]; omega), hparam_K d2p (by dsimp only [E]; omega),
      hparam_K dSt (by dsimp only [E]; omega), hR_prod, hB_prod, hsq_prod,
      hR_one, hB_one, hnat_K, hEnd_K, hEnd_K', hWire_K, hz_K, hsum_iter, hbase_K, h1MD]

end Papers.arxiv_2509_12347
