module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.Sync
public import Papers.arxiv_2504_07339.EncodedProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic

/-!
# Primitive-Recursive Synchronizer and Label/Bound Combinators

This module implements primitive-recursive table-level versions of the modulo-3
alpha-synchronizers (`prop:sync`), counting-bound lifting (`d` to `D`), and `ZMod 3 → SFLabel`
label pullback for Principato, Esparza, and Czerner (`arXiv:2504.07339`).

## Main definitions

* `EncodedMachine.syncStable`, `EncodedMachine.syncHalt`: primitive-recursive synchronizers.
* `DistributedMachine.liftSF`, `EncodedMachine.raiseBeta2`, `EncodedMachine.liftSF`.

## Main results

* `EncodedMachine.primrec_syncStable`, `syncStable_wellFormed`, `syncStable_iso`.
* `EncodedMachine.primrec_syncHalt`, `syncHalt_wellFormed`, `syncHalt_iso`.
* `EncodedMachine.primrec_raiseBeta2`, `raiseBeta2_wellFormed`, `raiseBeta2_iso`.
* `EncodedMachine.primrec_liftSF`, `liftSF_wellFormed`, `liftSF_iso`.
-/

public section

namespace Papers.arxiv_2504_07339

universe u

/-! ### Synchronizer State Bijections & Digit-Block Sums -/

/-- Equivalence `ZMod 3 × Fin n × Fin n ≃ Fin (3 * (n * n))`. -/
private def syncStableFinEquiv (n : ℕ) : ZMod 3 × Fin n × Fin n ≃ Fin (3 * (n * n)) where
  toFun s :=
    ⟨s.1.val * (n * n) + (prodFinEquiv n n s.2).val, by
      have hr : s.1.val + 1 ≤ 3 := ZMod.val_lt s.1
      have hp := (prodFinEquiv n n s.2).isLt
      have hmul : (s.1.val + 1) * (n * n) ≤ 3 * (n * n) := Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩
  invFun q :=
    have hnn : 0 < n * n := by
      by_contra h0
      have hq : q.val < 3 * (n * n) := q.isLt
      have hmul0 : 3 * (n * n) = 0 := by
        have : n * n = 0 := by omega
        rw [this, Nat.mul_zero]
      omega
    (((q.val / (n * n) : ℕ) : ZMod 3),
     (prodFinEquiv n n).symm ⟨q.val % (n * n), Nat.mod_lt _ hnn⟩)
  left_inv s := by
    rcases s with ⟨r, p, c⟩
    have hnn : 0 < n * n :=
      Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) p.isLt) (lt_of_le_of_lt (Nat.zero_le _) c.isLt)
    have hlt := (prodFinEquiv n n (p, c)).isLt
    apply Prod.ext
    · dsimp only []
      rw [mul_right_add_div hnn hlt, ZMod.natCast_zmod_val]
    · dsimp only []
      have hmod : (r.val * (n * n) + (prodFinEquiv n n (p, c)).val) % (n * n) =
          (prodFinEquiv n n (p, c)).val := mul_right_add_mod hlt
      simpa only [hmod, Fin.eta] using (prodFinEquiv n n).symm_apply_apply (p, c)
  right_inv q := by
    apply Fin.ext
    have hnn : 0 < n * n := by
      by_contra h0
      have hq : q.val < 3 * (n * n) := q.isLt
      have hmul0 : 3 * (n * n) = 0 := by
        have : n * n = 0 := by omega
        rw [this, Nat.mul_zero]
      omega
    have hrlt : q.val / (n * n) < 3 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (Nat.mul_comm 3 (n * n)))
    dsimp only []
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrlt, Equiv.apply_symm_apply]
    dsimp only []
    rw [Nat.mul_comm (q.val / (n * n)), Nat.div_add_mod]

/-- Equivalence `SyncHaltState (Fin n) ≃ Fin (3 * (n * n) + n)`. -/
private def syncHaltFinEquiv (n : ℕ) : SyncHaltState (Fin n) ≃ Fin (3 * (n * n) + n) where
  toFun
    | .running r p c =>
      ⟨(syncStableFinEquiv n (r, p, c)).val,
        Nat.lt_of_lt_of_le (syncStableFinEquiv n (r, p, c)).isLt (Nat.le_add_right _ _)⟩
    | .halted q => ⟨3 * (n * n) + q.val, Nat.add_lt_add_left q.isLt _⟩
  invFun q :=
    if h : q.val < 3 * (n * n) then
      let s := (syncStableFinEquiv n).symm ⟨q.val, h⟩
      .running s.1 s.2.1 s.2.2
    else
      .halted ⟨q.val - 3 * (n * n), by have := q.isLt; omega⟩
  left_inv s := by
    cases s with
    | running r p c =>
      have hlt := (syncStableFinEquiv n (r, p, c)).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    | halted q =>
      have hnot : ¬ (3 * (n * n) + q.val < 3 * (n * n)) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  right_inv q := by
    by_cases h : q.val < 3 * (n * n)
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only []
      simpa only [Prod.mk.eta] using congrArg Fin.val
        ((syncStableFinEquiv n).apply_symm_apply ⟨q.val, h⟩)
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only []; omega

private theorem syncStableFinEquiv_val (n : ℕ) (r : ZMod 3) (p c : Fin n) :
    (syncStableFinEquiv n (r, p, c)).val = r.val * (n * n) + (p.val * n + c.val) := by
  dsimp only [syncStableFinEquiv, Equiv.coe_fn_mk]
  rw [prodFinEquiv_val]

private theorem syncHaltFinEquiv_running_val (n : ℕ) (r : ZMod 3) (p c : Fin n) :
    (syncHaltFinEquiv n (.running r p c)).val = r.val * (n * n) + (p.val * n + c.val) :=
  syncStableFinEquiv_val n r p c

private theorem zmod3_sub_one_val (r : ZMod 3) : (r - 1).val = (r.val + 2) % 3 := by
  fin_cases r <;> decide

private theorem zmod3_add_one_val (r : ZMod 3) : (r + 1).val = (r.val + 1) % 3 := by
  fin_cases r <;> decide

/-- Sum of `nn` consecutive base-`(β + 1)` digits starting at offset `off`. -/
private def sumBlockDigits (β nc off nn : ℕ) : ℕ :=
  (List.range nn).foldl (fun acc j ↦ acc + nbhdDigit β nc (off + j)) 0

private theorem primrec_sumBlockDigits :
    Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ sumBlockDigits x.1.1 x.1.2 x.2.1 x.2.2 := by
  dsimp only [sumBlockDigits]
  let X := (ℕ × ℕ) × (ℕ × ℕ)
  have hstep : Primrec₂ fun (x : X) (aj : ℕ × ℕ) ↦ aj.1 + nbhdDigit x.1.1 x.1.2 (x.2.1 + aj.2) := by
    have hdig : Primrec fun y : X × ℕ × ℕ ↦ nbhdDigit y.1.1.1 y.1.1.2 (y.1.2.1 + y.2.2) :=
      primrec_nbhdDigit.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))
    exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) hdig).to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0) hstep

private theorem sumBlockDigits_pos_iff {β nQ off nn : ℕ} (hbound : off + nn ≤ nQ)
    (N : Fin nQ → Fin (β + 1)) :
    0 < sumBlockDigits β (encodeNbhd β N) off nn ↔
      ∃ j : Fin nn, 0 < (N ⟨off + j.val, by omega⟩).val := by
  dsimp only [sumBlockDigits]
  rw [foldl_range_add, Nat.zero_add, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨j, _, hj⟩
    rw [nbhdDigit_encodeNbhd β N ⟨off + j.val, by omega⟩] at hj
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rwa [nbhdDigit_encodeNbhd β N ⟨off + j.val, by omega⟩]

/-! ### Stable-Consensus Alpha-Synchronizer (`syncStable`) -/

private def syncStableTbl (nQ r : ℕ) : List ℕ :=
  let nn := nQ * nQ
  let rNext := (r + 1) % 3
  (List.range (3 * nn)).map fun q' ↦
    if q' / nn = r then q' % nQ + 1
    else if q' / nn = rNext then (q' % nn) / nQ + 1
    else 0

private def syncStableDelta (x : EncodedMachine) (qnc : ℕ × ℕ) : ℕ :=
  let nn := x.numQ * x.numQ
  let r := qnc.1 / nn
  let c := qnc.1 % x.numQ
  let rPrev := (r + 2) % 3
  let rNext := (r + 1) % 3
  if 0 < sumBlockDigits x.beta qnc.2 (rPrev * nn) nn then qnc.1
  else
    let nc' := projNbhdCode (syncStableTbl x.numQ r) x.numQ x.beta x.beta qnc.2
    rNext * nn + c * x.numQ + x.evalDelta c nc'

/-- Primitive-recursive stable-consensus modulo-3 alpha-synchronizer. -/
def EncodedMachine.syncStable (e : EncodedMachine) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun x : EncodedMachine ↦ 3 * (x.numQ * x.numQ))
    (fun x ↦ x.numΛ)
    (fun x ↦ x.beta)
    (fun x l ↦ let q0 := x.initTable.getD l 0; q0 * x.numQ + q0)
    (fun x q ↦ x.acceptTable.getD (q % x.numQ) false)
    (fun x q ↦ x.rejectTable.getD (q % x.numQ) false)
    syncStableDelta
    e

private theorem primrec_syncStableTbl : Primrec₂ syncStableTbl := by
  let P := ℕ × ℕ
  change Primrec fun p : P ↦
    (List.range (3 * (p.1 * p.1))).map fun q' ↦
      if q' / (p.1 * p.1) = p.2 then q' % p.1 + 1
      else if q' / (p.1 * p.1) = (p.2 + 1) % 3 then (q' % (p.1 * p.1)) / p.1 + 1
      else 0
  have hnn : Primrec fun p : P ↦ p.1 * p.1 := Primrec.nat_mul.comp Primrec.fst Primrec.fst
  have h3nn : Primrec fun p : P ↦ 3 * (p.1 * p.1) := Primrec.nat_mul.comp (Primrec.const 3) hnn
  have hrNext : Primrec fun p : P ↦ (p.2 + 1) % 3 :=
    Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 3)
  refine Primrec.list_map (Primrec.list_range.comp h3nn) ?_
  have hnnZ : Primrec fun z : P × ℕ ↦ z.1.1 * z.1.1 := hnn.comp Primrec.fst
  have hr' : Primrec fun z : P × ℕ ↦ z.2 / (z.1.1 * z.1.1) :=
    Primrec.nat_div.comp Primrec.snd hnnZ
  exact (Primrec.ite (Primrec.eq.comp hr' (Primrec.snd.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
    (Primrec.ite (Primrec.eq.comp hr' (hrNext.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.nat_div.comp (Primrec.nat_mod.comp Primrec.snd hnnZ)
        (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 0))).to₂

private theorem primrec_syncStableDelta : Primrec₂ syncStableDelta := by
  let Y := EncodedMachine × ℕ × ℕ
  change Primrec fun y : Y ↦
    if 0 < sumBlockDigits y.1.beta y.2.2
        (((y.2.1 / (y.1.numQ * y.1.numQ) + 2) % 3) * (y.1.numQ * y.1.numQ))
        (y.1.numQ * y.1.numQ) then y.2.1
    else
      (y.2.1 / (y.1.numQ * y.1.numQ) + 1) % 3 * (y.1.numQ * y.1.numQ) +
        (y.2.1 % y.1.numQ) * y.1.numQ +
        y.1.evalDelta (y.2.1 % y.1.numQ)
          (projNbhdCode (syncStableTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
            y.1.numQ y.1.beta y.1.beta y.2.2)
  have hQ : Primrec fun y : Y ↦ y.1.numQ := EncodedMachine.primrec_numQ.comp Primrec.fst
  have hβ : Primrec fun y : Y ↦ y.1.beta := EncodedMachine.primrec_beta.comp Primrec.fst
  have hnn : Primrec fun y : Y ↦ y.1.numQ * y.1.numQ := Primrec.nat_mul.comp hQ hQ
  have hr : Primrec fun y : Y ↦ y.2.1 / (y.1.numQ * y.1.numQ) :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) hnn
  have hc : Primrec fun y : Y ↦ y.2.1 % y.1.numQ :=
    Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) hQ
  have hrPrev : Primrec fun y : Y ↦ (y.2.1 / (y.1.numQ * y.1.numQ) + 2) % 3 :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp hr (Primrec.const 2)) (Primrec.const 3)
  have hrNext : Primrec fun y : Y ↦ (y.2.1 / (y.1.numQ * y.1.numQ) + 1) % 3 :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp hr (Primrec.const 1)) (Primrec.const 3)
  have hlag : PrimrecPred fun y : Y ↦
      0 < sumBlockDigits y.1.beta y.2.2
        (((y.2.1 / (y.1.numQ * y.1.numQ) + 2) % 3) * (y.1.numQ * y.1.numQ))
        (y.1.numQ * y.1.numQ) :=
    Primrec.nat_lt.comp (Primrec.const 0)
      ((primrec_sumBlockDigits.comp
        (Primrec.pair (Primrec.pair hβ (Primrec.snd.comp Primrec.snd))
          (Primrec.pair (Primrec.nat_mul.comp hrPrev hnn) hnn))).of_eq fun _ ↦ rfl)
  have htbl : Primrec fun y : Y ↦ syncStableTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)) :=
    (primrec_syncStableTbl.comp hQ hr).of_eq fun _ ↦ rfl
  have hnc' : Primrec fun y : Y ↦
      projNbhdCode (syncStableTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
        y.1.numQ y.1.beta y.1.beta y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair htbl hQ)
        (Primrec.pair (Primrec.pair hβ hβ) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  have hev : Primrec fun y : Y ↦
      y.1.evalDelta (y.2.1 % y.1.numQ)
        (projNbhdCode (syncStableTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
          y.1.numQ y.1.beta y.1.beta y.2.2) :=
    (EncodedMachine.primrec_evalDelta.comp
      (Primrec.pair Primrec.fst (Primrec.pair hc hnc'))).of_eq fun _ ↦ rfl
  have hstep : Primrec fun y : Y ↦
      (y.2.1 / (y.1.numQ * y.1.numQ) + 1) % 3 * (y.1.numQ * y.1.numQ) +
        (y.2.1 % y.1.numQ) * y.1.numQ +
        y.1.evalDelta (y.2.1 % y.1.numQ)
          (projNbhdCode (syncStableTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
            y.1.numQ y.1.beta y.1.beta y.2.2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hrNext hnn) (Primrec.nat_mul.comp hc hQ))
      hev).of_eq fun _ ↦ rfl
  exact (Primrec.ite hlag (Primrec.fst.comp Primrec.snd) hstep).of_eq fun _ ↦ rfl

/-- `EncodedMachine.syncStable` is primitive recursive. -/
theorem EncodedMachine.primrec_syncStable : Primrec EncodedMachine.syncStable := by
  have h3nn : Primrec fun x : EncodedMachine ↦ 3 * (x.numQ * x.numQ) :=
    Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp primrec_numQ primrec_numQ)
  refine EncodedMachine.primrec_mkFromFn h3nn primrec_numΛ primrec_beta ?_ ?_ ?_
    primrec_syncStableDelta
  · have hq0 : Primrec fun y : EncodedMachine × ℕ ↦ y.1.initTable.getD y.2 0 :=
      (Primrec.list_getD 0).comp (primrec_initTable.comp Primrec.fst) Primrec.snd
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 (primrec_numQ.comp Primrec.fst)) hq0).to₂
  · exact ((Primrec.list_getD false).comp (primrec_acceptTable.comp Primrec.fst)
      (Primrec.nat_mod.comp Primrec.snd (primrec_numQ.comp Primrec.fst))).to₂
  · exact ((Primrec.list_getD false).comp (primrec_rejectTable.comp Primrec.fst)
      (Primrec.nat_mod.comp Primrec.snd (primrec_numQ.comp Primrec.fst))).to₂

/-- Well-formedness of `EncodedMachine.syncStable`. -/
theorem EncodedMachine.syncStable_wellFormed {e : EncodedMachine} (h : e.WellFormed) :
    e.syncStable.WellFormed where
  numQ_pos := Nat.mul_pos (by omega) (Nat.mul_pos h.numQ_pos h.numQ_pos)
  beta_pos := h.beta_pos
  initTable_length := by simp only [syncStable, mkFromFn_initTable, mkFromFn_numΛ,
    List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [syncStable, mkFromFn_initTable, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩
    have ha := getD_initTable_lt h hl
    have hmul : (e.initTable.getD l 0 + 1) * e.numQ ≤ e.numQ * e.numQ :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change _ < 3 * (e.numQ * e.numQ); omega
  acceptTable_length := by simp only [syncStable, mkFromFn_acceptTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  rejectTable_length := by simp only [syncStable, mkFromFn_rejectTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let q' : Fin (3 * (e.numQ * e.numQ)) := q
    have hlt1 : q'.val < ((List.range (3 * (e.numQ * e.numQ))).map fun x ↦
        e.acceptTable.getD (x % e.numQ) false).length := by simp [q'.isLt]
    have hlt2 : q'.val < ((List.range (3 * (e.numQ * e.numQ))).map fun x ↦
        e.rejectTable.getD (x % e.numQ) false).length := by simp [q'.isLt]
    change ¬ (((List.range (3 * (e.numQ * e.numQ))).map fun x ↦
        e.acceptTable.getD (x % e.numQ) false).getD q'.val false = true ∧
      ((List.range (3 * (e.numQ * e.numQ))).map fun x ↦
        e.rejectTable.getD (x % e.numQ) false).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact h.disjoint_accept_reject ⟨q'.val % e.numQ, Nat.mod_lt _ h.numQ_pos⟩
  deltaTable_length := by simp only [syncStable, mkFromFn_deltaTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [syncStable, mkFromFn_deltaTable, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [syncStable, mkFromFn_numQ, mkFromFn_beta, List.length_map,
      List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    dsimp only [syncStableDelta]
    change _ < 3 * (e.numQ * e.numQ)
    split_ifs
    · exact hq
    · have hc : q % e.numQ < e.numQ := Nat.mod_lt _ h.numQ_pos
      have hd := evalDelta_lt h hc
        (projNbhdCode_lt (syncStableTbl e.numQ (q / (e.numQ * e.numQ))) e.numQ e.beta e.beta nc)
      have hr : (q / (e.numQ * e.numQ) + 1) % 3 + 1 ≤ 3 := Nat.mod_lt _ (by omega)
      have hmul1 : ((q / (e.numQ * e.numQ) + 1) % 3 + 1) * (e.numQ * e.numQ) ≤
          3 * (e.numQ * e.numQ) := Nat.mul_le_mul_right _ hr
      have hmul2 : (q % e.numQ + 1) * e.numQ ≤ e.numQ * e.numQ := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, Nat.one_mul] at hmul1 hmul2; omega

/-- Canonical isomorphism between `syncStableMachine M` and `e.syncStable.toMachine`. -/
noncomputable def EncodedMachine.syncStable_iso {Λ Q : Type*}
    {M : DistributedMachine Λ Q} {e : EncodedMachine} (h : e.WellFormed)
    (i : M.Iso (e.toMachine h)) :
    (syncStableMachine M).Iso (e.syncStable.toMachine (syncStable_wellFormed h)) where
  eΛ := i.eΛ
  eQ := (Equiv.prodCongr (Equiv.refl (ZMod 3)) (i.eQ.prodCongr i.eQ)).trans
    (syncStableFinEquiv e.numQ)
  map_beta := by rw [syncStableMachine_beta, i.map_beta]; rfl
  map_init l := by
    apply Fin.ext
    rw [syncStableMachine_init]
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (syncStable_wellFormed h) (i.eΛ l)).symm
    change (syncStableFinEquiv e.numQ (0, i.eQ (M.init l), i.eQ (M.init l))).val =
      e.initTable.getD (i.eΛ l).val 0 * e.numQ + e.initTable.getD (i.eΛ l).val 0
    rw [syncStableFinEquiv_val]
    have hi := congrArg Fin.val (i.map_init l)
    have hl : (i.eΛ l).val < e.initTable.length := by rw [h.initTable_length]; exact (i.eΛ l).isLt
    rw [toMachine_init_val] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hi,
      ZMod.val_zero, Nat.zero_mul, Nat.zero_add]
  map_delta s N₁ N₂ hN := by
    rcases s with ⟨r, p, c⟩
    set nn := e.numQ * e.numQ
    let eS : ZMod 3 × Q × Q ≃ Fin (3 * nn) :=
      (Equiv.prodCongr (Equiv.refl (ZMod 3)) (i.eQ.prodCongr i.eQ)).trans
        (syncStableFinEquiv e.numQ)
    have hnn : 0 < nn := Nat.mul_pos h.numQ_pos h.numQ_pos
    set qIdx := (eS (r, p, c)).val
    have hq_eq : qIdx = r.val * nn + ((i.eQ p).val * e.numQ + (i.eQ c).val) := by
      change (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).val = _
      exact syncStableFinEquiv_val e.numQ r (i.eQ p) (i.eQ c)
    have hpc_lt : (i.eQ p).val * e.numQ + (i.eQ c).val < nn := by
      rw [← prodFinEquiv_val e.numQ e.numQ (i.eQ p, i.eQ c)]
      exact (prodFinEquiv e.numQ e.numQ (i.eQ p, i.eQ c)).isLt
    have hr_div : qIdx / nn = r.val := by rw [hq_eq]; exact mul_right_add_div hnn hpc_lt
    have hc_mod : qIdx % e.numQ = (i.eQ c).val := by
      rw [hq_eq, show r.val * nn + ((i.eQ p).val * e.numQ + (i.eQ c).val) =
        (r.val * e.numQ + (i.eQ p).val) * e.numQ + (i.eQ c).val by
          dsimp only [nn]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
      exact mul_right_add_mod (i.eQ c).isLt
    have hbound : (r.val + 2) % 3 * nn + nn ≤ 3 * nn := by
      have hlt : (r.val + 2) % 3 + 1 ≤ 3 := Nat.mod_lt _ (by omega)
      have hmul := Nat.mul_le_mul_right nn hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
    let N₂' : Fin (3 * nn) → Fin (e.beta + 1) := N₂
    have hN' : ∀ x : ZMod 3 × Q × Q, (N₁ x).val = (N₂' (eS x)).val := hN
    have hlag_iff : (∃ p' c' : Q, 0 < (N₁ (r - 1, p', c')).val) ↔
        0 < sumBlockDigits e.beta (encodeNbhd e.beta N₂') ((r.val + 2) % 3 * nn) nn := by
      rw [sumBlockDigits_pos_iff hbound N₂']
      constructor
      · rintro ⟨p', c', hpos⟩
        refine ⟨prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c'), ?_⟩
        have hidx : (⟨(r.val + 2) % 3 * nn + (prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c')).val,
            by have := (prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c')).isLt; omega⟩ :
              Fin (3 * nn)) = eS (r - 1, p', c') := by
          apply Fin.ext
          change (r.val + 2) % 3 * nn + (prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c')).val =
            (syncStableFinEquiv e.numQ (r - 1, i.eQ p', i.eQ c')).val
          rw [syncStableFinEquiv_val, prodFinEquiv_val, zmod3_sub_one_val]
        rw [hidx, ← hN' (r - 1, p', c')]; exact hpos
      · rintro ⟨j, hj⟩
        let pc := (prodFinEquiv e.numQ e.numQ).symm j
        refine ⟨i.eQ.symm pc.1, i.eQ.symm pc.2, ?_⟩
        rw [hN']
        have hidx : eS (r - 1, i.eQ.symm pc.1, i.eQ.symm pc.2) =
            ⟨(r.val + 2) % 3 * nn + j.val, by omega⟩ := by
          apply Fin.ext
          change (syncStableFinEquiv e.numQ (r - 1, i.eQ (i.eQ.symm pc.1),
            i.eQ (i.eQ.symm pc.2))).val = (r.val + 2) % 3 * nn + j.val
          rw [syncStableFinEquiv_val, zmod3_sub_one_val, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, ← prodFinEquiv_val e.numQ e.numQ (pc.1, pc.2)]
          simpa only [Prod.mk.eta] using congrArg (fun x ↦ (r.val + 2) % 3 * nn + x.val)
            ((prodFinEquiv e.numQ e.numQ).apply_symm_apply j)
        rw [hidx]; exact hj
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (syncStable_wellFormed h) _ N₂).symm
    by_cases hlag : ∃ p' c' : Q, 0 < (N₁ (r - 1, p', c')).val
    · rw [syncStableMachine_delta_wait M (r, p, c) N₁ hlag]
      change qIdx = syncStableDelta e (qIdx, encodeNbhd e.beta N₂')
      dsimp only [syncStableDelta]
      rw [show e.numQ * e.numQ = nn from rfl, hr_div]; simp only [hlag_iff.mp hlag, ↓reduceIte]
    · rw [syncStableMachine_delta_step M (r, p, c) N₁ hlag]
      change (syncStableFinEquiv e.numQ (r + 1, i.eQ c, i.eQ _)).val =
        syncStableDelta e (qIdx, encodeNbhd e.beta N₂')
      rw [syncStableFinEquiv_val]
      dsimp only [syncStableDelta]
      have hnl : ¬ 0 < sumBlockDigits e.beta (encodeNbhd e.beta N₂') ((r.val + 2) % 3 * nn) nn :=
        mt hlag_iff.mpr hlag
      rw [show e.numQ * e.numQ = nn from rfl, hr_div, hc_mod, zmod3_add_one_val]
      simp only [hnl, ↓reduceIte]
      let f : Fin (3 * nn) → Option (Fin e.numQ) :=
        fun s ↦ syncStableProj r ((syncStableFinEquiv e.numQ).symm s)
      have hnc' : projNbhdCode (syncStableTbl e.numQ r.val) e.numQ e.beta e.beta
          (encodeNbhd e.beta N₂') =
          encodeNbhd e.beta (projNbhdCount inferInstance f e.beta e.beta N₂') := by
        refine projNbhdCode_eq_encodeNbhd f _ (by simp [syncStableTbl, nn]) (fun s ↦ ?_) N₂'
        rw [syncStableTbl, getD_map_range _ s.isLt]
        dsimp only [f, syncStableFinEquiv, Equiv.coe_fn_symm_mk]
        rw [syncStableProj_eq]
        have hsr : ((s.val / nn : ℕ) : ZMod 3).val = s.val / nn := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt
            (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.isLt (Nat.mul_comm 3 nn)))]
        have heq1 : ((s.val / nn : ℕ) : ZMod 3) = r ↔ s.val / nn = r.val := by
          constructor
          · intro h1; rw [← hsr, h1]
          · intro h1; rw [h1, ZMod.natCast_zmod_val]
        have heq2 : ((s.val / nn : ℕ) : ZMod 3) = r + 1 ↔ s.val / nn = (r.val + 1) % 3 := by
          constructor
          · intro h1; rw [← hsr, h1, zmod3_add_one_val]
          · intro h1; rw [← zmod3_add_one_val] at h1; rw [h1, ZMod.natCast_zmod_val]
        have hmod_eq : s.val % nn % e.numQ = s.val % e.numQ := by
          dsimp only [nn]; rw [Nat.mod_mul_left_mod]
        by_cases h1 : s.val / nn = r.val
        · have he1 : ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r := heq1.mpr h1
          have h1' : s.val / (e.numQ * e.numQ) = r.val := h1
          rw [he1]; simp only [h1', ↓reduceIte, prodFinEquiv_symm_snd_val]
          exact congrArg (· + 1) hmod_eq.symm
        · have hne1 : ¬ ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r := heq1.mp.mt h1
          have h1' : ¬ s.val / (e.numQ * e.numQ) = r.val := h1
          simp only [hne1, h1', ↓reduceIte]
          by_cases h2 : s.val / nn = (r.val + 1) % 3
          · have he2 : ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r + 1 := heq2.mpr h2
            have h2' : s.val / (e.numQ * e.numQ) = (r.val + 1) % 3 := h2
            rw [he2]; simp only [h2', ↓reduceIte, prodFinEquiv_symm_fst_val]
          · have hne2 : ¬ ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r + 1 := heq2.mp.mt h2
            have h2' : ¬ s.val / (e.numQ * e.numQ) = (r.val + 1) % 3 := h2
            simp only [hne2, h2', ↓reduceIte]
      rw [hnc', evalDelta_eq_toMachine h, Nat.add_assoc]
      congr 2
      refine congrArg Fin.val (i.map_delta c _ _ fun q' ↦ ?_)
      let _ : Fintype Q := Fintype.ofEquiv _ i.eQ.symm
      classical
      rw [projNbhdCount_val, projNbhdCount_val, i.map_beta]
      congr 1
      refine Finset.sum_bij (fun x _ ↦ eS x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases x with ⟨rx, px, cx⟩
        dsimp only [f, eS]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        change syncStableProj r (rx, i.eQ px, i.eQ cx) = some (i.eQ q')
        rw [syncStableProj_eq] at hx ⊢
        by_cases h1 : rx = r
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx ⊢; rw [hx]
        · simp only [h1, ↓reduceIte] at hx ⊢
          by_cases h2 : rx = r + 1
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hx ⊢; rw [hx]
          · simp only [h2, ↓reduceIte] at hx; cases hx
      · intro a _ b _ hab; exact eS.injective hab
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨eS.symm y, ?_, eS.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hsy : (syncStableFinEquiv e.numQ).symm y with ⟨ry, py, cy⟩
        dsimp only [f] at hy; rw [hsy, syncStableProj_eq] at hy
        dsimp only [eS]; rw [Equiv.symm_trans_apply, hsy]
        change syncStableProj r (ry, i.eQ.symm py, i.eQ.symm cy) = some q'
        rw [syncStableProj_eq]
        by_cases h1 : ry = r
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hy ⊢
          apply i.eQ.injective; rw [Equiv.apply_symm_apply, hy]
        · simp only [h1, ↓reduceIte] at hy ⊢
          by_cases h2 : ry = r + 1
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hy ⊢
            apply i.eQ.injective; rw [Equiv.apply_symm_apply, hy]
          · simp only [h2, ↓reduceIte] at hy; cases hy
      · intro x _; exact hN' x
  map_accept s := by
    rcases s with ⟨r, p, c⟩
    rw [syncStableMachine_mem_accept_iff, i.map_accept]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_accept_iff (syncStable_wellFormed h) _).symm
    change e.acceptTable.getD (i.eQ c).val false = true ↔
      e.acceptTable.getD ((syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).val % e.numQ) false =
        true
    rw [syncStableFinEquiv_val,
      show r.val * (e.numQ * e.numQ) + ((i.eQ p).val * e.numQ + (i.eQ c).val) =
        (r.val * e.numQ + (i.eQ p).val) * e.numQ + (i.eQ c).val by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc],
      mul_right_add_mod (i.eQ c).isLt]
  map_reject s := by
    rcases s with ⟨r, p, c⟩
    rw [syncStableMachine_mem_reject_iff, i.map_reject]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_reject_iff (syncStable_wellFormed h) _).symm
    change e.rejectTable.getD (i.eQ c).val false = true ↔
      e.rejectTable.getD ((syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).val % e.numQ) false =
        true
    rw [syncStableFinEquiv_val,
      show r.val * (e.numQ * e.numQ) + ((i.eQ p).val * e.numQ + (i.eQ c).val) =
        (r.val * e.numQ + (i.eQ p).val) * e.numQ + (i.eQ c).val by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc],
      mul_right_add_mod (i.eQ c).isLt]

/-! ### Halting-Preserving Alpha-Synchronizer (`syncHalt`) -/

private def syncHaltTbl (nQ r : ℕ) : List ℕ :=
  let nn := nQ * nQ
  let base := 3 * nn
  let rNext := (r + 1) % 3
  (List.range (base + nQ)).map fun q' ↦
    if base ≤ q' then q' - base + 1
    else if q' / nn = r then q' % nQ + 1
    else if q' / nn = rNext then (q' % nn) / nQ + 1
    else 0

private def syncHaltDelta (x : EncodedMachine) (qnc : ℕ × ℕ) : ℕ :=
  let nn := x.numQ * x.numQ
  let base := 3 * nn
  if base ≤ qnc.1 then qnc.1
  else
    let r := qnc.1 / nn
    let c := qnc.1 % x.numQ
    let rPrev := (r + 2) % 3
    let rNext := (r + 1) % 3
    if 0 < sumBlockDigits x.beta qnc.2 (rPrev * nn) nn then qnc.1
    else if x.acceptTable.getD c false || x.rejectTable.getD c false then base + c
    else
      let nc' := projNbhdCode (syncHaltTbl x.numQ r) x.numQ x.beta x.beta qnc.2
      rNext * nn + c * x.numQ + x.evalDelta c nc'

/-- Primitive-recursive halting-preserving modulo-3 alpha-synchronizer. -/
def EncodedMachine.syncHalt (e : EncodedMachine) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun x : EncodedMachine ↦ 3 * (x.numQ * x.numQ) + x.numQ)
    (fun x ↦ x.numΛ)
    (fun x ↦ x.beta)
    (fun x l ↦
      let q0 := x.initTable.getD l 0
      if x.acceptTable.getD q0 false || x.rejectTable.getD q0 false then
        3 * (x.numQ * x.numQ) + q0
      else q0 * x.numQ + q0)
    (fun x q ↦ decide (3 * (x.numQ * x.numQ) ≤ q) &&
      x.acceptTable.getD (q - 3 * (x.numQ * x.numQ)) false)
    (fun x q ↦ decide (3 * (x.numQ * x.numQ) ≤ q) &&
      x.rejectTable.getD (q - 3 * (x.numQ * x.numQ)) false)
    syncHaltDelta
    e

private theorem primrec_syncHaltTbl : Primrec₂ syncHaltTbl := by
  let P := ℕ × ℕ
  change Primrec fun p : P ↦
    (List.range (3 * (p.1 * p.1) + p.1)).map fun q' ↦
      if 3 * (p.1 * p.1) ≤ q' then q' - 3 * (p.1 * p.1) + 1
      else if q' / (p.1 * p.1) = p.2 then q' % p.1 + 1
      else if q' / (p.1 * p.1) = (p.2 + 1) % 3 then (q' % (p.1 * p.1)) / p.1 + 1
      else 0
  have hnn : Primrec fun p : P ↦ p.1 * p.1 := Primrec.nat_mul.comp Primrec.fst Primrec.fst
  have hbase : Primrec fun p : P ↦ 3 * (p.1 * p.1) := Primrec.nat_mul.comp (Primrec.const 3) hnn
  have htot : Primrec fun p : P ↦ 3 * (p.1 * p.1) + p.1 := Primrec.nat_add.comp hbase Primrec.fst
  have hrNext : Primrec fun p : P ↦ (p.2 + 1) % 3 :=
    Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 3)
  refine Primrec.list_map (Primrec.list_range.comp htot) ?_
  have hnnZ : Primrec fun z : P × ℕ ↦ z.1.1 * z.1.1 := hnn.comp Primrec.fst
  have hbaseZ : Primrec fun z : P × ℕ ↦ 3 * (z.1.1 * z.1.1) := hbase.comp Primrec.fst
  have hr' : Primrec fun z : P × ℕ ↦ z.2 / (z.1.1 * z.1.1) :=
    Primrec.nat_div.comp Primrec.snd hnnZ
  exact (Primrec.ite (Primrec.nat_le.comp hbaseZ Primrec.snd)
    (Primrec.succ.comp (Primrec.nat_sub.comp Primrec.snd hbaseZ))
    (Primrec.ite (Primrec.eq.comp hr' (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
      (Primrec.ite (Primrec.eq.comp hr' (hrNext.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_div.comp (Primrec.nat_mod.comp Primrec.snd hnnZ)
          (Primrec.fst.comp Primrec.fst)))
        (Primrec.const 0)))).to₂

private theorem primrec_syncHaltDelta : Primrec₂ syncHaltDelta := by
  let Y := EncodedMachine × ℕ × ℕ
  change Primrec fun y : Y ↦
    if 3 * (y.1.numQ * y.1.numQ) ≤ y.2.1 then y.2.1
    else if 0 < sumBlockDigits y.1.beta y.2.2
        (((y.2.1 / (y.1.numQ * y.1.numQ) + 2) % 3) * (y.1.numQ * y.1.numQ))
        (y.1.numQ * y.1.numQ) then y.2.1
    else if (y.1.acceptTable.getD (y.2.1 % y.1.numQ) false ||
        y.1.rejectTable.getD (y.2.1 % y.1.numQ) false) = true then
      3 * (y.1.numQ * y.1.numQ) + y.2.1 % y.1.numQ
    else
      (y.2.1 / (y.1.numQ * y.1.numQ) + 1) % 3 * (y.1.numQ * y.1.numQ) +
        (y.2.1 % y.1.numQ) * y.1.numQ +
        y.1.evalDelta (y.2.1 % y.1.numQ)
          (projNbhdCode (syncHaltTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
            y.1.numQ y.1.beta y.1.beta y.2.2)
  have hQ : Primrec fun y : Y ↦ y.1.numQ := EncodedMachine.primrec_numQ.comp Primrec.fst
  have hβ : Primrec fun y : Y ↦ y.1.beta := EncodedMachine.primrec_beta.comp Primrec.fst
  have hnn : Primrec fun y : Y ↦ y.1.numQ * y.1.numQ := Primrec.nat_mul.comp hQ hQ
  have hbase : Primrec fun y : Y ↦ 3 * (y.1.numQ * y.1.numQ) :=
    Primrec.nat_mul.comp (Primrec.const 3) hnn
  have hr : Primrec fun y : Y ↦ y.2.1 / (y.1.numQ * y.1.numQ) :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd) hnn
  have hc : Primrec fun y : Y ↦ y.2.1 % y.1.numQ :=
    Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) hQ
  have hrPrev : Primrec fun y : Y ↦ (y.2.1 / (y.1.numQ * y.1.numQ) + 2) % 3 :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp hr (Primrec.const 2)) (Primrec.const 3)
  have hrNext : Primrec fun y : Y ↦ (y.2.1 / (y.1.numQ * y.1.numQ) + 1) % 3 :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp hr (Primrec.const 1)) (Primrec.const 3)
  have hlag : PrimrecPred fun y : Y ↦
      0 < sumBlockDigits y.1.beta y.2.2
        (((y.2.1 / (y.1.numQ * y.1.numQ) + 2) % 3) * (y.1.numQ * y.1.numQ))
        (y.1.numQ * y.1.numQ) :=
    Primrec.nat_lt.comp (Primrec.const 0)
      ((primrec_sumBlockDigits.comp
        (Primrec.pair (Primrec.pair hβ (Primrec.snd.comp Primrec.snd))
          (Primrec.pair (Primrec.nat_mul.comp hrPrev hnn) hnn))).of_eq fun _ ↦ rfl)
  have hterm : Primrec fun y : Y ↦
      y.1.acceptTable.getD (y.2.1 % y.1.numQ) false ||
      y.1.rejectTable.getD (y.2.1 % y.1.numQ) false :=
    (Primrec.or.comp
      ((Primrec.list_getD false).comp (EncodedMachine.primrec_acceptTable.comp Primrec.fst) hc)
      ((Primrec.list_getD false).comp
        (EncodedMachine.primrec_rejectTable.comp Primrec.fst) hc)).of_eq
      fun _ ↦ rfl
  have htbl : Primrec fun y : Y ↦ syncHaltTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)) :=
    (primrec_syncHaltTbl.comp hQ hr).of_eq fun _ ↦ rfl
  have hnc' : Primrec fun y : Y ↦
      projNbhdCode (syncHaltTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
        y.1.numQ y.1.beta y.1.beta y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair htbl hQ)
        (Primrec.pair (Primrec.pair hβ hβ) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  have hev : Primrec fun y : Y ↦
      y.1.evalDelta (y.2.1 % y.1.numQ)
        (projNbhdCode (syncHaltTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
          y.1.numQ y.1.beta y.1.beta y.2.2) :=
    (EncodedMachine.primrec_evalDelta.comp
      (Primrec.pair Primrec.fst (Primrec.pair hc hnc'))).of_eq fun _ ↦ rfl
  have hstep : Primrec fun y : Y ↦
      (y.2.1 / (y.1.numQ * y.1.numQ) + 1) % 3 * (y.1.numQ * y.1.numQ) +
        (y.2.1 % y.1.numQ) * y.1.numQ +
        y.1.evalDelta (y.2.1 % y.1.numQ)
          (projNbhdCode (syncHaltTbl y.1.numQ (y.2.1 / (y.1.numQ * y.1.numQ)))
            y.1.numQ y.1.beta y.1.beta y.2.2) :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hrNext hnn) (Primrec.nat_mul.comp hc hQ))
      hev).of_eq fun _ ↦ rfl
  exact (Primrec.ite (Primrec.nat_le.comp hbase (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp Primrec.snd)
    (Primrec.ite hlag (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp hterm (Primrec.const true))
        (Primrec.nat_add.comp hbase hc) hstep))).of_eq fun _ ↦ rfl

/-- `EncodedMachine.syncHalt` is primitive recursive. -/
theorem EncodedMachine.primrec_syncHalt : Primrec EncodedMachine.syncHalt := by
  have hbase : Primrec fun x : EncodedMachine ↦ 3 * (x.numQ * x.numQ) :=
    Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp primrec_numQ primrec_numQ)
  have htot : Primrec fun x : EncodedMachine ↦ 3 * (x.numQ * x.numQ) + x.numQ :=
    Primrec.nat_add.comp hbase primrec_numQ
  refine EncodedMachine.primrec_mkFromFn htot primrec_numΛ primrec_beta ?_ ?_ ?_
    primrec_syncHaltDelta
  · have hq0 : Primrec fun y : EncodedMachine × ℕ ↦ y.1.initTable.getD y.2 0 :=
      (Primrec.list_getD 0).comp (primrec_initTable.comp Primrec.fst) Primrec.snd
    have hterm : Primrec fun y : EncodedMachine × ℕ ↦
        y.1.acceptTable.getD (y.1.initTable.getD y.2 0) false ||
        y.1.rejectTable.getD (y.1.initTable.getD y.2 0) false :=
      Primrec.or.comp
        ((Primrec.list_getD false).comp (primrec_acceptTable.comp Primrec.fst) hq0)
        ((Primrec.list_getD false).comp (primrec_rejectTable.comp Primrec.fst) hq0)
    exact (Primrec.ite (Primrec.eq.comp hterm (Primrec.const true))
      (Primrec.nat_add.comp (hbase.comp Primrec.fst) hq0)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 (primrec_numQ.comp Primrec.fst)) hq0)).to₂
  · exact (Primrec.and.comp
      ((Primrec.nat_le.comp (hbase.comp Primrec.fst) Primrec.snd).decide)
      ((Primrec.list_getD false).comp (primrec_acceptTable.comp Primrec.fst)
        (Primrec.nat_sub.comp Primrec.snd (hbase.comp Primrec.fst)))).to₂
  · exact (Primrec.and.comp
      ((Primrec.nat_le.comp (hbase.comp Primrec.fst) Primrec.snd).decide)
      ((Primrec.list_getD false).comp (primrec_rejectTable.comp Primrec.fst)
        (Primrec.nat_sub.comp Primrec.snd (hbase.comp Primrec.fst)))).to₂

/-- Well-formedness of `EncodedMachine.syncHalt`. -/
theorem EncodedMachine.syncHalt_wellFormed {e : EncodedMachine} (h : e.WellFormed) :
    e.syncHalt.WellFormed where
  numQ_pos := Nat.add_pos_right _ h.numQ_pos
  beta_pos := h.beta_pos
  initTable_length := by simp only [syncHalt, mkFromFn_initTable, mkFromFn_numΛ,
    List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [syncHalt, mkFromFn_initTable, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩
    have ha := getD_initTable_lt h hl
    change _ < 3 * (e.numQ * e.numQ) + e.numQ
    split_ifs
    · omega
    · have hmul : (e.initTable.getD l 0 + 1) * e.numQ ≤ e.numQ * e.numQ :=
        Nat.mul_le_mul_right _ ha
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  acceptTable_length := by simp only [syncHalt, mkFromFn_acceptTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  rejectTable_length := by simp only [syncHalt, mkFromFn_rejectTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let base := 3 * (e.numQ * e.numQ)
    let q' : Fin (base + e.numQ) := q
    have hlt1 : q'.val < ((List.range (base + e.numQ)).map fun x ↦
        decide (base ≤ x) && e.acceptTable.getD (x - base) false).length := by simp [q'.isLt]
    have hlt2 : q'.val < ((List.range (base + e.numQ)).map fun x ↦
        decide (base ≤ x) && e.rejectTable.getD (x - base) false).length := by simp [q'.isLt]
    change ¬ (((List.range (base + e.numQ)).map fun x ↦
        decide (base ≤ x) && e.acceptTable.getD (x - base) false).getD q'.val false = true ∧
      ((List.range (base + e.numQ)).map fun x ↦
        decide (base ≤ x) && e.rejectTable.getD (x - base) false).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    rintro ⟨⟨hle, ha⟩, ⟨_, hr⟩⟩
    exact h.disjoint_accept_reject ⟨q'.val - base, by have := q'.isLt; omega⟩ ⟨ha, hr⟩
  deltaTable_length := by simp only [syncHalt, mkFromFn_deltaTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [syncHalt, mkFromFn_deltaTable, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [syncHalt, mkFromFn_numQ, mkFromFn_beta, List.length_map,
      List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    dsimp only [syncHaltDelta]
    change _ < 3 * (e.numQ * e.numQ) + e.numQ
    split_ifs
    · exact hq
    · exact hq
    · have hc : q % e.numQ < e.numQ := Nat.mod_lt _ h.numQ_pos; omega
    · have hc : q % e.numQ < e.numQ := Nat.mod_lt _ h.numQ_pos
      have hd := evalDelta_lt h hc
        (projNbhdCode_lt (syncHaltTbl e.numQ (q / (e.numQ * e.numQ))) e.numQ e.beta e.beta nc)
      have hr : (q / (e.numQ * e.numQ) + 1) % 3 + 1 ≤ 3 := Nat.mod_lt _ (by omega)
      have hmul1 : ((q / (e.numQ * e.numQ) + 1) % 3 + 1) * (e.numQ * e.numQ) ≤
          3 * (e.numQ * e.numQ) := Nat.mul_le_mul_right _ hr
      have hmul2 : (q % e.numQ + 1) * e.numQ ≤ e.numQ * e.numQ := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, Nat.one_mul] at hmul1 hmul2; omega

/-- Helper equivalence on `SyncHaltState` induced by `eQ : Q₁ ≃ Q₂`. -/
private def syncHaltStateCongr {Q₁ Q₂ : Type*} (eQ : Q₁ ≃ Q₂) :
    SyncHaltState Q₁ ≃ SyncHaltState Q₂ where
  toFun
    | .running r p c => .running r (eQ p) (eQ c)
    | .halted q => .halted (eQ q)
  invFun
    | .running r p c => .running r (eQ.symm p) (eQ.symm c)
    | .halted q => .halted (eQ.symm q)
  left_inv s := by cases s <;> simp
  right_inv s := by cases s <;> simp

/-- Canonical isomorphism between `syncHaltMachine M` and `e.syncHalt.toMachine`. -/
noncomputable def EncodedMachine.syncHalt_iso {Λ Q : Type*}
    {M : DistributedMachine Λ Q} {e : EncodedMachine} (h : e.WellFormed)
    (i : M.Iso (e.toMachine h)) :
    (syncHaltMachine M).Iso (e.syncHalt.toMachine (syncHalt_wellFormed h)) where
  eΛ := i.eΛ
  eQ := (syncHaltStateCongr i.eQ).trans (syncHaltFinEquiv e.numQ)
  map_beta := by rw [syncHaltMachine_beta, i.map_beta]; rfl
  map_init l := by
    have hi := congrArg Fin.val (i.map_init l)
    have hl : (i.eΛ l).val < e.initTable.length := by rw [h.initTable_length]; exact (i.eΛ l).isLt
    rw [toMachine_init_val] at hi
    have hq0 : e.initTable.getD (i.eΛ l).val 0 = (i.eQ (M.init l)).val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hi]
    have hterm_iff : (M.init l ∈ M.accept ∪ M.reject) ↔
        (e.acceptTable.getD (i.eQ (M.init l)).val false ||
          e.rejectTable.getD (i.eQ (M.init l)).val false) = true := by
      rw [Set.mem_union, i.map_accept, i.map_reject, Bool.or_eq_true]; rfl
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (syncHalt_wellFormed h) (i.eΛ l)).symm
    by_cases hmem : M.init l ∈ M.accept ∪ M.reject
    · rw [syncHaltMachine_init_of_mem M hmem]
      change 3 * (e.numQ * e.numQ) + (i.eQ (M.init l)).val =
        (let q0 := e.initTable.getD (i.eΛ l).val 0
         if e.acceptTable.getD q0 false || e.rejectTable.getD q0 false then
           3 * (e.numQ * e.numQ) + q0
         else q0 * e.numQ + q0)
      dsimp only []; rw [hq0, hterm_iff.mp hmem]; rfl
    · rw [syncHaltMachine_init_of_not_mem M hmem]
      have hnt : (e.acceptTable.getD (i.eQ (M.init l)).val false ||
          e.rejectTable.getD (i.eQ (M.init l)).val false) = false :=
        Bool.eq_false_iff.mpr (mt hterm_iff.mpr hmem)
      change (syncHaltFinEquiv e.numQ (.running 0 (i.eQ (M.init l)) (i.eQ (M.init l)))).val =
        (let q0 := e.initTable.getD (i.eΛ l).val 0
         if e.acceptTable.getD q0 false || e.rejectTable.getD q0 false then
           3 * (e.numQ * e.numQ) + q0
         else q0 * e.numQ + q0)
      dsimp only []
      rw [syncHaltFinEquiv_running_val, hq0, hnt]
      simp only [Bool.false_eq_true, ↓reduceIte, ZMod.val_zero, Nat.zero_mul, Nat.zero_add]
  map_delta s N₁ N₂ hN := by
    set nn := e.numQ * e.numQ
    set base := 3 * nn
    let eS : SyncHaltState Q ≃ Fin (base + e.numQ) :=
      (syncHaltStateCongr i.eQ).trans (syncHaltFinEquiv e.numQ)
    have hnn : 0 < nn := Nat.mul_pos h.numQ_pos h.numQ_pos
    let N₂' : Fin (base + e.numQ) → Fin (e.beta + 1) := N₂
    have hN' : ∀ x : SyncHaltState Q, (N₁ x).val = (N₂' (eS x)).val := hN
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (syncHalt_wellFormed h) _ N₂).symm
    cases s with
    | halted q =>
      rw [syncHaltMachine_delta_halted]
      change base + (i.eQ q).val = syncHaltDelta e (base + (i.eQ q).val, encodeNbhd e.beta N₂')
      dsimp only [syncHaltDelta]
      have hle : base ≤ base + (i.eQ q).val := Nat.le_add_right _ _
      simp only [base, nn] at hle ⊢
      simp only [hle, ↓reduceIte]
    | running r p c =>
      set qIdx := (eS (.running r p c)).val
      have hq_lt : qIdx < base := by
        change (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).val < base
        exact (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).isLt
      have hnot_ge : ¬ base ≤ qIdx := by omega
      have hq_eq : qIdx = r.val * nn + ((i.eQ p).val * e.numQ + (i.eQ c).val) := by
        change (syncHaltFinEquiv e.numQ (.running r (i.eQ p) (i.eQ c))).val = _
        exact syncHaltFinEquiv_running_val e.numQ r (i.eQ p) (i.eQ c)
      have hpc_lt : (i.eQ p).val * e.numQ + (i.eQ c).val < nn := by
        rw [← prodFinEquiv_val e.numQ e.numQ (i.eQ p, i.eQ c)]
        exact (prodFinEquiv e.numQ e.numQ (i.eQ p, i.eQ c)).isLt
      have hr_div : qIdx / nn = r.val := by rw [hq_eq]; exact mul_right_add_div hnn hpc_lt
      have hc_mod : qIdx % e.numQ = (i.eQ c).val := by
        rw [hq_eq, show r.val * nn + ((i.eQ p).val * e.numQ + (i.eQ c).val) =
          (r.val * e.numQ + (i.eQ p).val) * e.numQ + (i.eQ c).val by
            dsimp only [nn]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]
        exact mul_right_add_mod (i.eQ c).isLt
      have hbound : (r.val + 2) % 3 * nn + nn ≤ base + e.numQ := by
        have hlt : (r.val + 2) % 3 + 1 ≤ 3 := Nat.mod_lt _ (by omega)
        have hmul := Nat.mul_le_mul_right nn hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hlag_iff : (∃ p' c' : Q, 0 < (N₁ (.running (r - 1) p' c')).val) ↔
          0 < sumBlockDigits e.beta (encodeNbhd e.beta N₂') ((r.val + 2) % 3 * nn) nn := by
        rw [sumBlockDigits_pos_iff hbound N₂']
        constructor
        · rintro ⟨p', c', hpos⟩
          refine ⟨prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c'), ?_⟩
          have hidx : (⟨(r.val + 2) % 3 * nn + (prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c')).val,
              by have := (prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c')).isLt; omega⟩ :
                Fin (base + e.numQ)) = eS (.running (r - 1) p' c') := by
            apply Fin.ext
            change (r.val + 2) % 3 * nn + (prodFinEquiv e.numQ e.numQ (i.eQ p', i.eQ c')).val =
              (syncHaltFinEquiv e.numQ (.running (r - 1) (i.eQ p') (i.eQ c'))).val
            rw [syncHaltFinEquiv_running_val, prodFinEquiv_val, zmod3_sub_one_val]
          rw [hidx, ← hN' (.running (r - 1) p' c')]; exact hpos
        · rintro ⟨j, hj⟩
          let pc := (prodFinEquiv e.numQ e.numQ).symm j
          refine ⟨i.eQ.symm pc.1, i.eQ.symm pc.2, ?_⟩
          rw [hN']
          have hidx : eS (.running (r - 1) (i.eQ.symm pc.1) (i.eQ.symm pc.2)) =
              ⟨(r.val + 2) % 3 * nn + j.val, by omega⟩ := by
            apply Fin.ext
            change (syncHaltFinEquiv e.numQ (.running (r - 1) (i.eQ (i.eQ.symm pc.1))
              (i.eQ (i.eQ.symm pc.2)))).val = (r.val + 2) % 3 * nn + j.val
            rw [syncHaltFinEquiv_running_val, zmod3_sub_one_val, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply, ← prodFinEquiv_val e.numQ e.numQ (pc.1, pc.2)]
            simpa only [Prod.mk.eta] using congrArg (fun x ↦ (r.val + 2) % 3 * nn + x.val)
              ((prodFinEquiv e.numQ e.numQ).apply_symm_apply j)
          rw [hidx]; exact hj
      have hterm_iff : (c ∈ M.accept ∪ M.reject) ↔
          (e.acceptTable.getD (i.eQ c).val false || e.rejectTable.getD (i.eQ c).val false) =
            true := by
        rw [Set.mem_union, i.map_accept, i.map_reject, Bool.or_eq_true]; rfl
      by_cases hlag : ∃ p' c' : Q, 0 < (N₁ (.running (r - 1) p' c')).val
      · rw [syncHaltMachine_delta_wait M r p c N₁ hlag]
        change qIdx = syncHaltDelta e (qIdx, encodeNbhd e.beta N₂')
        dsimp only [syncHaltDelta]
        rw [show 3 * (e.numQ * e.numQ) = base from rfl, show e.numQ * e.numQ = nn from rfl, hr_div]
        simp only [hnot_ge, ↓reduceIte, hlag_iff.mp hlag]
      · by_cases hterm : c ∈ M.accept ∪ M.reject
        · rw [syncHaltMachine_delta_halt M r p c N₁ hlag hterm]
          change base + (i.eQ c).val = syncHaltDelta e (qIdx, encodeNbhd e.beta N₂')
          dsimp only [syncHaltDelta]
          have hnl : ¬ 0 < sumBlockDigits e.beta (encodeNbhd e.beta N₂')
              ((r.val + 2) % 3 * nn) nn := mt hlag_iff.mpr hlag
          rw [show 3 * (e.numQ * e.numQ) = base from rfl, show e.numQ * e.numQ = nn from rfl,
            hr_div, hc_mod]
          simp only [hnot_ge, ↓reduceIte, hnl, hterm_iff.mp hterm]
        · rw [syncHaltMachine_delta_step M r p c N₁ hlag hterm]
          change (syncHaltFinEquiv e.numQ (.running (r + 1) (i.eQ c) (i.eQ _))).val =
            syncHaltDelta e (qIdx, encodeNbhd e.beta N₂')
          rw [syncHaltFinEquiv_running_val]
          dsimp only [syncHaltDelta]
          have hnl : ¬ 0 < sumBlockDigits e.beta (encodeNbhd e.beta N₂')
              ((r.val + 2) % 3 * nn) nn := mt hlag_iff.mpr hlag
          have hnt : ¬ (e.acceptTable.getD (i.eQ c).val false ||
              e.rejectTable.getD (i.eQ c).val false) = true := mt hterm_iff.mpr hterm
          rw [show 3 * (e.numQ * e.numQ) = base from rfl, show e.numQ * e.numQ = nn from rfl,
            hr_div, hc_mod, zmod3_add_one_val]
          simp only [hnot_ge, ↓reduceIte, hnl, hnt]
          let f : Fin (base + e.numQ) → Option (Fin e.numQ) :=
            fun s ↦ syncHaltProj r ((syncHaltFinEquiv e.numQ).symm s)
          have hnc' : projNbhdCode (syncHaltTbl e.numQ r.val) e.numQ e.beta e.beta
              (encodeNbhd e.beta N₂') =
              encodeNbhd e.beta (projNbhdCount inferInstance f e.beta e.beta N₂') := by
            refine projNbhdCode_eq_encodeNbhd f _ (by simp [syncHaltTbl, base, nn]) (fun s ↦ ?_) N₂'
            rw [syncHaltTbl, getD_map_range _ s.isLt]
            by_cases hs : base ≤ s.val
            · have hnotlt : ¬ s.val < base := by omega
              dsimp only [f, syncHaltFinEquiv, Equiv.coe_fn_symm_mk]
              simp only [base, nn] at hs hnotlt ⊢
              simp only [hs, ↓reduceIte, hnotlt, ↓reduceDIte, syncHaltProj_halted]
            · have hslt : s.val < base := by omega
              dsimp only [f, syncHaltFinEquiv, Equiv.coe_fn_symm_mk]
              simp only [base, nn] at hs hslt ⊢
              simp only [hs, ↓reduceIte, hslt, ↓reduceDIte]
              dsimp only [syncStableFinEquiv, Equiv.coe_fn_symm_mk]
              rw [syncHaltProj_running]
              have hsr : ((s.val / nn : ℕ) : ZMod 3).val = s.val / nn := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt
                  (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hslt (Nat.mul_comm 3 nn)))]
              have heq1 : ((s.val / nn : ℕ) : ZMod 3) = r ↔ s.val / nn = r.val := by
                constructor
                · intro h1; rw [← hsr, h1]
                · intro h1; rw [h1, ZMod.natCast_zmod_val]
              have heq2 : ((s.val / nn : ℕ) : ZMod 3) = r + 1 ↔ s.val / nn = (r.val + 1) % 3 := by
                constructor
                · intro h1; rw [← hsr, h1, zmod3_add_one_val]
                · intro h1; rw [← zmod3_add_one_val] at h1; rw [h1, ZMod.natCast_zmod_val]
              have hmod_eq : s.val % nn % e.numQ = s.val % e.numQ := by
                dsimp only [nn]; rw [Nat.mod_mul_left_mod]
              by_cases h1 : s.val / nn = r.val
              · have he1 : ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r := heq1.mpr h1
                have h1' : s.val / (e.numQ * e.numQ) = r.val := h1
                rw [he1]; simp only [h1', ↓reduceIte, prodFinEquiv_symm_snd_val]
                exact congrArg (· + 1) hmod_eq.symm
              · have hne1 : ¬ ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r := heq1.mp.mt h1
                have h1' : ¬ s.val / (e.numQ * e.numQ) = r.val := h1
                simp only [hne1, h1', ↓reduceIte]
                by_cases h2 : s.val / nn = (r.val + 1) % 3
                · have he2 : ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r + 1 := heq2.mpr h2
                  have h2' : s.val / (e.numQ * e.numQ) = (r.val + 1) % 3 := h2
                  rw [he2]; simp only [h2', ↓reduceIte, prodFinEquiv_symm_fst_val]
                · have hne2 : ¬ ((s.val / (e.numQ * e.numQ) : ℕ) : ZMod 3) = r + 1 := heq2.mp.mt h2
                  have h2' : ¬ s.val / (e.numQ * e.numQ) = (r.val + 1) % 3 := h2
                  simp only [hne2, h2', ↓reduceIte]
          rw [hnc', evalDelta_eq_toMachine h, Nat.add_assoc]
          congr 2
          refine congrArg Fin.val (i.map_delta c _ _ fun q' ↦ ?_)
          let _ : Fintype Q := Fintype.ofEquiv _ i.eQ.symm
          let _ : Fintype (SyncHaltState Q) := Fintype.ofEquiv _ eS.symm
          classical
          rw [projNbhdCount_val, projNbhdCount_val, i.map_beta]
          congr 1
          refine Finset.sum_bij (fun x _ ↦ eS x) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            dsimp only [f, eS]; rw [Equiv.trans_apply, Equiv.symm_apply_apply]
            cases x with
            | halted qx =>
              simp only [syncHaltStateCongr, Equiv.coe_fn_mk, syncHaltProj_halted,
                Option.some.injEq] at hx ⊢; rw [hx]
            | running rx px cx =>
              simp only [syncHaltStateCongr, Equiv.coe_fn_mk, syncHaltProj_running] at hx ⊢
              by_cases h1 : rx = r
              · simp only [h1, ↓reduceIte, Option.some.injEq] at hx ⊢; rw [hx]
              · simp only [h1, ↓reduceIte] at hx ⊢
                by_cases h2 : rx = r + 1
                · simp only [h2, ↓reduceIte, Option.some.injEq] at hx ⊢; rw [hx]
                · simp only [h2, ↓reduceIte] at hx; cases hx
          · intro a _ b _ hab; exact eS.injective hab
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨eS.symm y, ?_, eS.apply_symm_apply y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hsy : (syncHaltFinEquiv e.numQ).symm y with
            | halted qy =>
              dsimp only [f] at hy; rw [hsy, syncHaltProj_halted, Option.some.injEq] at hy
              dsimp only [eS]; rw [Equiv.symm_trans_apply, hsy]
              simp only [syncHaltStateCongr, Equiv.coe_fn_symm_mk, syncHaltProj_halted,
                Option.some.injEq]
              apply i.eQ.injective; rw [Equiv.apply_symm_apply, hy]
            | running ry py cy =>
              dsimp only [f] at hy; rw [hsy, syncHaltProj_running] at hy
              dsimp only [eS]; rw [Equiv.symm_trans_apply, hsy]
              simp only [syncHaltStateCongr, Equiv.coe_fn_symm_mk, syncHaltProj_running]
              by_cases h1 : ry = r
              · simp only [h1, ↓reduceIte, Option.some.injEq] at hy ⊢
                apply i.eQ.injective; rw [Equiv.apply_symm_apply, hy]
              · simp only [h1, ↓reduceIte] at hy ⊢
                by_cases h2 : ry = r + 1
                · simp only [h2, ↓reduceIte, Option.some.injEq] at hy ⊢
                  apply i.eQ.injective; rw [Equiv.apply_symm_apply, hy]
                · simp only [h2, ↓reduceIte] at hy; cases hy
          · intro x _; exact hN' x
  map_accept s := by
    rw [syncHaltMachine_mem_accept_iff]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_accept_iff (syncHalt_wellFormed h) _).symm
    let base := 3 * (e.numQ * e.numQ)
    cases s with
    | running r p c =>
      have hlt_b := (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).isLt
      change (∃ q ∈ M.accept, SyncHaltState.running r p c = .halted q) ↔
        (decide (base ≤ (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).val) && _) = true
      rw [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hc⟩; cases hc
      · rintro ⟨hle, _⟩; omega
    | halted q =>
      change (∃ q' ∈ M.accept, SyncHaltState.halted q = .halted q') ↔
        (decide (base ≤ base + (i.eQ q).val) &&
          e.acceptTable.getD (base + (i.eQ q).val - base) false) = true
      rw [Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel_left]
      constructor
      · rintro ⟨q', hq', hEq⟩
        injection hEq with hEq'; subst hEq'
        exact ⟨Nat.le_add_right _ _, (i.map_accept q).mp hq'⟩
      · rintro ⟨_, ha⟩
        exact ⟨q, (i.map_accept q).mpr ha, rfl⟩
  map_reject s := by
    rw [syncHaltMachine_mem_reject_iff]
    refine Iff.trans ?_ (mkFromFn_toMachine_mem_reject_iff (syncHalt_wellFormed h) _).symm
    let base := 3 * (e.numQ * e.numQ)
    cases s with
    | running r p c =>
      have hlt_b := (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).isLt
      change (∃ q ∈ M.reject, SyncHaltState.running r p c = .halted q) ↔
        (decide (base ≤ (syncStableFinEquiv e.numQ (r, i.eQ p, i.eQ c)).val) && _) = true
      rw [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hc⟩; cases hc
      · rintro ⟨hle, _⟩; omega
    | halted q =>
      change (∃ q' ∈ M.reject, SyncHaltState.halted q = .halted q') ↔
        (decide (base ≤ base + (i.eQ q).val) &&
          e.rejectTable.getD (base + (i.eQ q).val - base) false) = true
      rw [Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel_left]
      constructor
      · rintro ⟨q', hq', hEq⟩
        injection hEq with hEq'; subst hEq'
        exact ⟨Nat.le_add_right _ _, (i.map_reject q).mp hq'⟩
      · rintro ⟨_, hr⟩
        exact ⟨q, (i.map_reject q).mpr hr, rfl⟩

/-! ### Bound-Lifting (`raiseBeta2`) and Snowball Label Pullback (`liftSF`) -/

/-- Semantic counting-bound lift raising `M.beta` to `max M.beta 2` without altering runs. -/
def DistributedMachine.raiseBeta2 {Λ Q : Type*} (M : DistributedMachine Λ Q) :
    DistributedMachine Λ Q where
  beta := max M.beta 2
  beta_pos := lt_of_lt_of_le M.beta_pos (le_max_left _ _)
  finiteQ := M.finiteQ
  init := M.init
  delta q N := M.delta q fun q' ↦
    ⟨min (N q').val M.beta, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  accept := M.accept
  reject := M.reject
  disjoint_accept_reject := M.disjoint_accept_reject

/-- `M.raiseBeta2` produces the exact same induced run as `M` under every schedule. -/
theorem DistributedMachine.raiseBeta2_inducedRun {Λ Q : Type*} (M : DistributedMachine Λ Q)
    (G : LabelledGraph.{u} Λ) (σ : ℕ → Set G.V) (t : ℕ) (v : G.V) :
    inducedRun M.raiseBeta2 G σ t v = inducedRun M G σ t v := by
  induction t generalizing v with
  | zero => rw [inducedRun_zero, inducedRun_zero]; rfl
  | succ t ih =>
    have hs1 := congrFun (inducedRun_succ M.raiseBeta2 G σ t) v
    have hs2 := congrFun (inducedRun_succ M G σ t) v
    rw [hs1, hs2]
    by_cases hv : v ∈ σ t
    · rw [stepConfig_of_mem M.raiseBeta2 G hv, stepConfig_of_mem M G hv, ih v]
      change M.delta _ _ = M.delta _ _
      congr 1; funext q'; apply Fin.ext
      have hnb2 := nbhdCount_val M G (inducedRun M G σ t) v q'
      refine Eq.trans ?_ hnb2.symm
      change min (nbhdCount M.raiseBeta2 G (inducedRun M.raiseBeta2 G σ t) v q').val M.beta = _
      rw [nbhdCount_val]
      have hcard : Nat.card { w : G.V // G.graph.Adj v w ∧ inducedRun M.raiseBeta2 G σ t w = q' } =
          Nat.card { w : G.V // G.graph.Adj v w ∧ inducedRun M G σ t w = q' } := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
        rw [ih w]
      change min (min _ (max M.beta 2)) M.beta = min _ M.beta
      rw [hcard, min_assoc, min_eq_right (le_max_left M.beta 2)]
    · rw [stepConfig_of_not_mem M.raiseBeta2 G hv, stepConfig_of_not_mem M G hv]
      exact ih v

/-- `M.raiseBeta2` uses counting detection (`β ≥ 2`) and preserves acceptance mode. -/
theorem DistributedMachine.raiseBeta2_matchesClass {Λ Q : Type*} (M : DistributedMachine Λ Q)
    {acc : Acceptance} (hacc : MachineMatchesAcc M acc) :
    MachineMatchesClass M.raiseBeta2 .count acc := by
  rw [machineMatchesClass_iff, machineMatchesDet_count_iff]
  refine ⟨by change 1 < max M.beta 2; omega, ?_⟩
  cases acc with
  | stable => exact machineMatchesAcc_stable _
  | halt =>
    rw [machineMatchesAcc_halt_iff] at hacc ⊢
    intro q hq N; exact hacc q hq _

/-- Accepting states of `M.raiseBeta2` coincide with `M.accept`. -/
theorem DistributedMachine.raiseBeta2_mem_accept_iff {Λ Q : Type*} (M : DistributedMachine Λ Q)
    (q : Q) : q ∈ M.raiseBeta2.accept ↔ q ∈ M.accept := by rfl

/-- Rejecting states of `M.raiseBeta2` coincide with `M.reject`. -/
theorem DistributedMachine.raiseBeta2_mem_reject_iff {Λ Q : Type*} (M : DistributedMachine Λ Q)
    (q : Q) : q ∈ M.raiseBeta2.reject ↔ q ∈ M.reject := by rfl

/-- Semantic label pullback `ZMod 3 → SFLabel` with counting bound raised to `max M.beta 2`. -/
def DistributedMachine.liftSF {Q : Type*} (M : DistributedMachine (ZMod 3) Q) :
    DistributedMachine SFLabel Q where
  beta := max M.beta 2
  beta_pos := lt_of_lt_of_le M.beta_pos (le_max_left _ _)
  finiteQ := M.finiteQ
  init l := M.init l.1
  delta q N := M.delta q fun q' ↦
    ⟨min (N q').val M.beta, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  accept := M.accept
  reject := M.reject
  disjoint_accept_reject := M.disjoint_accept_reject

/-- `M.liftSF` simulates `M` on the `Prod.fst`-projected graph in lockstep. -/
theorem DistributedMachine.liftSF_syncRun {Q : Type*} (M : DistributedMachine (ZMod 3) Q)
    (G : LabelledGraph.{u} SFLabel) (t : ℕ) (v : G.V) :
    syncRun M.liftSF G t v = syncRun M (G.mapLabel Prod.fst) t v := by
  induction t generalizing v with
  | zero =>
    rw [syncRun_zero]
    have h0 : syncRun M (G.mapLabel Prod.fst) 0 v = M.init ((G.mapLabel Prod.fst).label v) :=
      syncRun_zero M (G.mapLabel Prod.fst) v
    rw [h0]; rfl
  | succ t ih =>
    have h1 := syncRun_succ M.liftSF G t v
    have h2 := syncRun_succ M (G.mapLabel Prod.fst) t v
    rw [h1, h2, ih v]
    change M.delta _ _ = M.delta _ _
    congr 1; funext q'; apply Fin.ext
    have hnb2 := nbhdCount_val M (G.mapLabel Prod.fst) (syncRun M (G.mapLabel Prod.fst) t) v q'
    refine Eq.trans ?_ hnb2.symm
    change min (nbhdCount M.liftSF G (syncRun M.liftSF G t) v q').val M.beta = _
    rw [nbhdCount_val]
    have hcard : Nat.card { w : G.V // G.graph.Adj v w ∧ syncRun M.liftSF G t w = q' } =
        Nat.card { w : (G.mapLabel Prod.fst).V //
          (G.mapLabel Prod.fst).graph.Adj v w ∧ syncRun M (G.mapLabel Prod.fst) t w = q' } := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
      rw [ih w]; rfl
    change min (min _ (max M.beta 2)) M.beta = min _ M.beta
    rw [hcard, min_assoc, min_eq_right (le_max_left M.beta 2)]

/-- `M.liftSF` preserves halting acceptance and uses counting detection (`β ≥ 2`). -/
theorem DistributedMachine.liftSF_matchesClass {Q : Type*} (M : DistributedMachine (ZMod 3) Q)
    (hacc : MachineMatchesAcc M .halt) :
    MachineMatchesClass M.liftSF .count .halt := by
  rw [machineMatchesClass_iff, machineMatchesDet_count_iff, machineMatchesAcc_halt_iff]
  refine ⟨by change 1 < max M.beta 2; omega, fun q hq N ↦ ?_⟩
  exact (machineMatchesAcc_halt_iff M).mp hacc q hq _

/-- Accepting states of `M.liftSF` coincide with `M.accept`. -/
theorem DistributedMachine.liftSF_mem_accept_iff {Q : Type*} (M : DistributedMachine (ZMod 3) Q)
    (q : Q) : q ∈ M.liftSF.accept ↔ q ∈ M.accept := by rfl

/-- Rejecting states of `M.liftSF` coincide with `M.reject`. -/
theorem DistributedMachine.liftSF_mem_reject_iff {Q : Type*} (M : DistributedMachine (ZMod 3) Q)
    (q : Q) : q ∈ M.liftSF.reject ↔ q ∈ M.reject := by rfl

private def idProjTbl (nQ : ℕ) : List ℕ := (List.range nQ).map (· + 1)

private def raiseBeta2Delta (x : EncodedMachine) (qnc : ℕ × ℕ) : ℕ :=
  x.evalDelta qnc.1 (projNbhdCode (idProjTbl x.numQ) x.numQ x.beta (max x.beta 2) qnc.2)

private theorem primrec_idProjTbl : Primrec idProjTbl :=
  Primrec.list_map Primrec.list_range (Primrec.succ.comp Primrec.snd).to₂

private theorem primrec_raiseBeta2Delta : Primrec₂ raiseBeta2Delta := by
  let Y := EncodedMachine × ℕ × ℕ
  change Primrec fun y : Y ↦
    y.1.evalDelta y.2.1
      (projNbhdCode (idProjTbl y.1.numQ) y.1.numQ y.1.beta (max y.1.beta 2) y.2.2)
  have hQ : Primrec fun y : Y ↦ y.1.numQ := EncodedMachine.primrec_numQ.comp Primrec.fst
  have hβ : Primrec fun y : Y ↦ y.1.beta := EncodedMachine.primrec_beta.comp Primrec.fst
  have hβ2 : Primrec fun y : Y ↦ max y.1.beta 2 := Primrec.nat_max.comp hβ (Primrec.const 2)
  have hnc' : Primrec fun y : Y ↦
      projNbhdCode (idProjTbl y.1.numQ) y.1.numQ y.1.beta (max y.1.beta 2) y.2.2 :=
    (primrec_projNbhdCode.comp
      (Primrec.pair (Primrec.pair (primrec_idProjTbl.comp hQ) hQ)
        (Primrec.pair (Primrec.pair hβ hβ2) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ ↦ rfl
  exact (EncodedMachine.primrec_evalDelta.comp (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.fst.comp Primrec.snd) hnc'))).of_eq fun _ ↦ rfl

/-- Primitive-recursive counting-bound lift raising `beta` to `max e.beta 2`. -/
def EncodedMachine.raiseBeta2 (e : EncodedMachine) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun x : EncodedMachine ↦ x.numQ)
    (fun x ↦ x.numΛ)
    (fun x ↦ max x.beta 2)
    (fun x l ↦ x.initTable.getD l 0)
    (fun x q ↦ x.acceptTable.getD q false)
    (fun x q ↦ x.rejectTable.getD q false)
    raiseBeta2Delta
    e

/-- `EncodedMachine.raiseBeta2` is primitive recursive. -/
theorem EncodedMachine.primrec_raiseBeta2 : Primrec EncodedMachine.raiseBeta2 :=
  EncodedMachine.primrec_mkFromFn primrec_numQ primrec_numΛ
    (Primrec.nat_max.comp primrec_beta (Primrec.const 2))
    ((Primrec.list_getD 0).comp (primrec_initTable.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD false).comp (primrec_acceptTable.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD false).comp (primrec_rejectTable.comp Primrec.fst) Primrec.snd).to₂
    primrec_raiseBeta2Delta

/-- Well-formedness of `EncodedMachine.raiseBeta2`. -/
theorem EncodedMachine.raiseBeta2_wellFormed {e : EncodedMachine} (h : e.WellFormed) :
    e.raiseBeta2.WellFormed where
  numQ_pos := h.numQ_pos
  beta_pos := lt_of_lt_of_le h.beta_pos (le_max_left _ _)
  initTable_length := by simp only [raiseBeta2, mkFromFn_initTable, mkFromFn_numΛ,
    List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [raiseBeta2, mkFromFn_initTable, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩; exact getD_initTable_lt h hl
  acceptTable_length := by simp only [raiseBeta2, mkFromFn_acceptTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  rejectTable_length := by simp only [raiseBeta2, mkFromFn_rejectTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let q' : Fin e.numQ := q
    have hlt1 : q'.val < ((List.range e.numQ).map fun x ↦ e.acceptTable.getD x false).length := by
      simp [q'.isLt]
    have hlt2 : q'.val < ((List.range e.numQ).map fun x ↦ e.rejectTable.getD x false).length := by
      simp [q'.isLt]
    change ¬ (((List.range e.numQ).map fun x ↦ e.acceptTable.getD x false).getD q'.val false =
        true ∧
      ((List.range e.numQ).map fun x ↦ e.rejectTable.getD x false).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact h.disjoint_accept_reject q'
  deltaTable_length := by simp only [raiseBeta2, mkFromFn_deltaTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [raiseBeta2, mkFromFn_deltaTable, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [raiseBeta2, mkFromFn_numQ, mkFromFn_beta, List.length_map,
      List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    exact evalDelta_lt h hq (projNbhdCode_lt (idProjTbl e.numQ) e.numQ e.beta (max e.beta 2) nc)

/-- Canonical isomorphism between `M.raiseBeta2` and `e.raiseBeta2.toMachine`. -/
noncomputable def EncodedMachine.raiseBeta2_iso {Λ Q : Type*}
    {M : DistributedMachine Λ Q} {e : EncodedMachine} (h : e.WellFormed)
    (i : M.Iso (e.toMachine h)) :
    M.raiseBeta2.Iso (e.raiseBeta2.toMachine (raiseBeta2_wellFormed h)) where
  eΛ := i.eΛ
  eQ := i.eQ
  map_beta := by
    have hβ_eq : M.beta = e.beta := i.map_beta
    change max M.beta 2 = max e.beta 2
    rw [hβ_eq]
  map_init l := by
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (raiseBeta2_wellFormed h) (i.eΛ l)).symm
    change (i.eQ (M.init l)).val = e.initTable.getD (i.eΛ l).val 0
    have hi := congrArg Fin.val (i.map_init l)
    have hl : (i.eΛ l).val < e.initTable.length := by rw [h.initTable_length]; exact (i.eΛ l).isLt
    rw [toMachine_init_val] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hi]
  map_delta q N₁ N₂ hN := by
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (raiseBeta2_wellFormed h) (i.eQ q) N₂).symm
    let β2 := max e.beta 2
    let N₂' : Fin e.numQ → Fin (β2 + 1) := N₂
    change (i.eQ (M.delta q _)).val = raiseBeta2Delta e ((i.eQ q).val, encodeNbhd β2 N₂')
    dsimp only [raiseBeta2Delta]
    have hnc : projNbhdCode (idProjTbl e.numQ) e.numQ e.beta β2 (encodeNbhd β2 N₂') =
        encodeNbhd e.beta (projNbhdCount inferInstance (fun s : Fin e.numQ ↦ some s) e.beta β2 N₂')
          :=
      projNbhdCode_eq_encodeNbhd _ _ (by simp [idProjTbl])
        (fun s ↦ by rw [idProjTbl, getD_map_range _ s.isLt]) N₂'
    rw [hnc, evalDelta_eq_toMachine h]
    refine congrArg Fin.val (i.map_delta q _ _ fun r ↦ ?_)
    have hβ_eq : M.beta = e.beta := i.map_beta
    rw [projNbhdCount_val]
    have hfilt : Finset.univ.filter (fun q' : Fin e.numQ ↦ some q' = some (i.eQ r)) = {i.eQ r} := by
      ext q'; simp
    rw [hfilt, Finset.sum_singleton]
    change min (N₁ r).val M.beta = min (N₂' (i.eQ r)).val e.beta
    rw [hβ_eq, hN r]; rfl
  map_accept q := by
    refine (i.map_accept q).trans ?_
    exact (mkFromFn_toMachine_mem_accept_iff (raiseBeta2_wellFormed h) (i.eQ q)).symm
  map_reject q := by
    refine (i.map_reject q).trans ?_
    exact (mkFromFn_toMachine_mem_reject_iff (raiseBeta2_wellFormed h) (i.eQ q)).symm

/-- Primitive-recursive label pullback `Fin 12 → Fin 3` (`l ↦ l / 4`) with counting bound
raised to `max e.beta 2`. -/
def EncodedMachine.liftSF (e : EncodedMachine) : EncodedMachine :=
  EncodedMachine.mkFromFn
    (fun x : EncodedMachine ↦ x.numQ)
    (fun _ ↦ 12)
    (fun x ↦ max x.beta 2)
    (fun x l ↦ x.initTable.getD (l / 4) 0)
    (fun x q ↦ x.acceptTable.getD q false)
    (fun x q ↦ x.rejectTable.getD q false)
    raiseBeta2Delta
    e

/-- `EncodedMachine.liftSF` is primitive recursive. -/
theorem EncodedMachine.primrec_liftSF : Primrec EncodedMachine.liftSF :=
  EncodedMachine.primrec_mkFromFn primrec_numQ (Primrec.const 12)
    (Primrec.nat_max.comp primrec_beta (Primrec.const 2))
    ((Primrec.list_getD 0).comp (primrec_initTable.comp Primrec.fst)
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))).to₂
    ((Primrec.list_getD false).comp (primrec_acceptTable.comp Primrec.fst) Primrec.snd).to₂
    ((Primrec.list_getD false).comp (primrec_rejectTable.comp Primrec.fst) Primrec.snd).to₂
    primrec_raiseBeta2Delta

/-- Well-formedness of `EncodedMachine.liftSF` when `e.numΛ = 3`. -/
theorem EncodedMachine.liftSF_wellFormed {e : EncodedMachine} (h : e.WellFormed)
    (hΛ : e.numΛ = 3) : e.liftSF.WellFormed where
  numQ_pos := h.numQ_pos
  beta_pos := lt_of_lt_of_le h.beta_pos (le_max_left _ _)
  initTable_length := by simp only [liftSF, mkFromFn_initTable, mkFromFn_numΛ,
    List.length_map, List.length_range]
  initTable_lt x hx := by
    simp only [liftSF, mkFromFn_initTable, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨l, hl, rfl⟩
    exact getD_initTable_lt h (by omega)
  acceptTable_length := by simp only [liftSF, mkFromFn_acceptTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  rejectTable_length := by simp only [liftSF, mkFromFn_rejectTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  disjoint_accept_reject q := by
    let q' : Fin e.numQ := q
    have hlt1 : q'.val < ((List.range e.numQ).map fun x ↦ e.acceptTable.getD x false).length := by
      simp [q'.isLt]
    have hlt2 : q'.val < ((List.range e.numQ).map fun x ↦ e.rejectTable.getD x false).length := by
      simp [q'.isLt]
    change ¬ (((List.range e.numQ).map fun x ↦ e.acceptTable.getD x false).getD q'.val false =
        true ∧
      ((List.range e.numQ).map fun x ↦ e.rejectTable.getD x false).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact h.disjoint_accept_reject q'
  deltaTable_length := by simp only [liftSF, mkFromFn_deltaTable, mkFromFn_numQ,
    List.length_map, List.length_range]
  deltaTable_spec row hrow := by
    simp only [liftSF, mkFromFn_deltaTable, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, hq, rfl⟩
    refine ⟨by simp only [liftSF, mkFromFn_numQ, mkFromFn_beta, List.length_map,
      List.length_range], fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨nc, _, rfl⟩
    exact evalDelta_lt h hq (projNbhdCode_lt (idProjTbl e.numQ) e.numQ e.beta (max e.beta 2) nc)

/-- Canonical isomorphism between `M.liftSF` and `e.liftSF.toMachine`. -/
noncomputable def EncodedMachine.liftSF_iso {Q : Type*}
    {M : DistributedMachine (ZMod 3) Q} {e : EncodedMachine} (h : e.WellFormed)
    (hΛ : e.numΛ = 3) (i : M.Iso (e.toMachine h))
    (hΛ_eq : ∀ z : ZMod 3, (i.eΛ z).val = (zmod3EquivFin3 z).val) :
    M.liftSF.Iso (e.liftSF.toMachine (liftSF_wellFormed h hΛ)) where
  eΛ := sfLabelEquivFin12
  eQ := i.eQ
  map_beta := by
    have hβ_eq : M.beta = e.beta := i.map_beta
    change max M.beta 2 = max e.beta 2
    rw [hβ_eq]
  map_init l := by
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_init_val (liftSF_wellFormed h hΛ)
      (sfLabelEquivFin12 l)).symm
    change (i.eQ (M.init l.1)).val = e.initTable.getD ((sfLabelEquivFin12 l).val / 4) 0
    rw [sfLabelEquivFin12_div_four, ← hΛ_eq l.1]
    have hi := congrArg Fin.val (i.map_init l.1)
    have hl : (i.eΛ l.1).val < e.initTable.length := by
      rw [h.initTable_length]; exact (i.eΛ l.1).isLt
    rw [toMachine_init_val] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hi]
  map_delta q N₁ N₂ hN := by
    apply Fin.ext
    refine Eq.trans ?_ (mkFromFn_toMachine_delta_val (liftSF_wellFormed h hΛ) (i.eQ q) N₂).symm
    let β2 := max e.beta 2
    let N₂' : Fin e.numQ → Fin (β2 + 1) := N₂
    change (i.eQ (M.delta q _)).val = raiseBeta2Delta e ((i.eQ q).val, encodeNbhd β2 N₂')
    dsimp only [raiseBeta2Delta]
    have hnc : projNbhdCode (idProjTbl e.numQ) e.numQ e.beta β2 (encodeNbhd β2 N₂') =
        encodeNbhd e.beta (projNbhdCount inferInstance (fun s : Fin e.numQ ↦ some s) e.beta β2 N₂')
          :=
      projNbhdCode_eq_encodeNbhd _ _ (by simp [idProjTbl])
        (fun s ↦ by rw [idProjTbl, getD_map_range _ s.isLt]) N₂'
    rw [hnc, evalDelta_eq_toMachine h]
    refine congrArg Fin.val (i.map_delta q _ _ fun r ↦ ?_)
    have hβ_eq : M.beta = e.beta := i.map_beta
    rw [projNbhdCount_val]
    have hfilt : Finset.univ.filter (fun q' : Fin e.numQ ↦ some q' = some (i.eQ r)) = {i.eQ r} := by
      ext q'; simp
    rw [hfilt, Finset.sum_singleton]
    change min (N₁ r).val M.beta = min (N₂' (i.eQ r)).val e.beta
    rw [hβ_eq, hN r]; rfl
  map_accept q := by
    refine (i.map_accept q).trans ?_
    exact (mkFromFn_toMachine_mem_accept_iff (liftSF_wellFormed h hΛ) (i.eQ q)).symm
  map_reject q := by
    refine (i.map_reject q).trans ?_
    exact (mkFromFn_toMachine_mem_reject_iff (liftSF_wellFormed h hΛ) (i.eQ q)).symm

/-- `e.raiseBeta2` preserves `numΛ`. -/
theorem EncodedMachine.raiseBeta2_numΛ (e : EncodedMachine) : e.raiseBeta2.numΛ = e.numΛ := by rfl

/-- `EncodedMachine.raiseBeta2_iso` preserves the label bijection `eΛ`. -/
theorem EncodedMachine.raiseBeta2_iso_eΛ {Λ Q : Type*} {M : DistributedMachine Λ Q}
    {e : EncodedMachine} (h : e.WellFormed) (i : M.Iso (e.toMachine h)) (l : Λ) :
    ((EncodedMachine.raiseBeta2_iso h i).eΛ l).val = (i.eΛ l).val := by rfl

/-- `e.liftSF` always has `numΛ = 12`. -/
theorem EncodedMachine.liftSF_numΛ (e : EncodedMachine) : e.liftSF.numΛ = 12 := by rfl

/-- `EncodedMachine.liftSF_iso` uses `sfLabelEquivFin12` as its label bijection. -/
theorem EncodedMachine.liftSF_iso_eΛ {Q : Type*} {M : DistributedMachine (ZMod 3) Q}
    {e : EncodedMachine} (h : e.WellFormed) (hΛ : e.numΛ = 3) (i : M.Iso (e.toMachine h))
    (hΛ_eq : ∀ z : ZMod 3, (i.eΛ z).val = (zmod3EquivFin3 z).val) (l : SFLabel) :
    ((EncodedMachine.liftSF_iso h hΛ i hΛ_eq).eΛ l).val = (sfLabelEquivFin12 l).val := by rfl

end Papers.arxiv_2504_07339
